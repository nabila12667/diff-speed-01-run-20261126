// Fast drop-in for makefun-diff 1.0.0: the same patch, for the same inputs, faster.
//
// The patch rule (as the bounty states it): a text is cut into lines after every
// "\n" (a "\r" stays part of its line; a last line with no "\n" is a line too),
// lines are equal only as the same code units, and the edit script is the common
// prefix, then the common suffix, then Myers's greedy search on what is left:
// for d = 0, 1, 2, ... and each diagonal k = x - y from -d to d in steps of 2,
// the furthest point a path of d edits reaches on k comes from diagonal k - 1
// (a deletion, one old line further) or diagonal k + 1 (an insertion, the same
// old line), whichever reaches further into the old text, the deletion winning
// a tie; a step past the end of either text is no candidate, no edge diagonal
// is pruned, and from the step the path follows every run of equal lines as
// far as it goes. The first path to reach both ends is the script. The patch
// then prints one header line and hunks of up to 3 kept lines around each run
// of changes, runs at most 6 kept lines apart sharing a hunk, deletions before
// insertions, and a "%" line after a line that ends its text with no newline.
//
// How this file is faster than the reference while returning its exact answer:
//   - Lines are interned once per case (one shared Map for both texts), so the
//     search compares small integer ids instead of strings, and the common
//     prefix / suffix are integer scans.
//   - The search keeps no path object per step. It keeps one flat Int32Array
//     of furthest-x snapshots, one row per d, row d starting at index d*d, so
//     the furthest point on diagonal k at depth d is a single array read.
//     Backtracking replays the same tie-break from those snapshots, which
//     reproduces the reference's script exactly, step for step.
//   - Tokenising slices lines out of the text (no split + re-glue), and the
//     patch is assembled from pieces with one final join (no per-line
//     concatenation).
//
// Dependency-free ES module: run(input) takes { old, new } and returns the
// patch as one string.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;

// Run kinds, as numbers (the patch writes them as '=', '-' and '+').
const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/** Cut a text into lines (each with its "\n", the last one without, when the text does not end in one). */
function tokenize(text, intern, lines, ids) {
  const n = text.length;
  let start = 0;
  while (start < n) {
    const nl = text.indexOf('\n', start);
    const end = nl === -1 ? n : nl + 1;
    const line = text.slice(start, end);
    lines.push(line);
    let id = intern.get(line);
    if (id === undefined) {
      id = intern.size;
      intern.set(line, id);
    }
    ids.push(id);
    if (nl === -1) break;
    start = nl + 1;
  }
}

/**
 * The edit runs of the middle region a[n0..n1) into b[m0..m1), after the
 * common prefix and suffix have been trimmed: [{ kind, count }] in order.
 * Runs the reference's greedy Myers search, then replays its choices to
 * recover the script.
 *
 * The search keeps only two rows of furthest-x values (one Int32Array each),
 * plus a checkpoint row every 64 depths. Backtracking replays the choices
 * segment by segment: the rows between checkpoints are recomputed on the
 * fly, inside the narrow band of diagonals the path can be in, which
 * reproduces the forward rows exactly where the walk reads them.
 */
function middleRuns(a, b, n0, m0, n1, m1) {
  const N = n1 - n0;
  const M = m1 - m0;
  if (N === 0 && M === 0) return [];
  if (N === 0) return [{ kind: INSERT, count: M }];
  if (M === 0) return [{ kind: DELETE, count: N }];
  const ax = a.subarray(n0, n1);
  const bx = b.subarray(m0, m1);
  const UNDEF = -1e9;
  const max = N + M;
  const off = max + 1;
  const W = 2 * max + 3;
  let vPrev = new Int32Array(W).fill(UNDEF);
  let vCurr = new Int32Array(W).fill(UNDEF);

  // Checkpoint rows: ckptRows[j] is the furthest-x row at depth j * CK,
  // indexed by diagonal + depth (row length 2 * depth + 1).
  const CK = 64;
  const ckptRows = [];

  // Depth 0: the snake from the start on diagonal 0 (y = x here).
  let x = -1;
  while (x + 1 < N && x + 1 < M && ax[x + 1] === bx[x + 1]) x++;
  const x0 = x;
  vPrev[off] = x;
  ckptRows.push(Int32Array.of(x));
  let D = 0;
  let kT = 0;
  let xT = x;
  if (x + 1 < N || x + 1 < M) {
    outer: for (let d = 1; ; d++) {
      // Edge diagonal k = -d: only the insertion candidate exists.
      {
        const k = -d;
        const vi = vPrev[off + k + 1];
        let xx = UNDEF;
        if (vi !== UNDEF && vi - k < M) xx = vi;
        if (xx !== UNDEF) {
          let y = xx - k;
          while (xx + 1 < N && y + 1 < M && ax[xx + 1] === bx[y + 1]) {
            xx++;
            y++;
          }
          vCurr[off + k] = xx;
          if (xx + 1 >= N && y + 1 >= M) {
            D = d;
            kT = k;
            xT = xx;
            break outer;
          }
        } else {
          vCurr[off + k] = UNDEF;
        }
      }
      // Interior diagonals: both candidates, deletion winning a tie.
      for (let k = -d + 2; k <= d - 2; k += 2) {
        const vd = vPrev[off + k - 1];
        const vi = vPrev[off + k + 1];
        let byDel = -2;
        let byIns = -2;
        if (vd !== UNDEF) {
          const xd = vd + 1;
          if (xd < N) byDel = xd;
        }
        if (vi !== UNDEF && vi - k < M) byIns = vi;
        if (byDel === -2 && byIns === -2) {
          vCurr[off + k] = UNDEF;
          continue;
        }
        let xx = byDel >= byIns ? byDel : byIns;
        let y = xx - k;
        while (xx + 1 < N && y + 1 < M && ax[xx + 1] === bx[y + 1]) {
          xx++;
          y++;
        }
        vCurr[off + k] = xx;
        if (xx + 1 >= N && y + 1 >= M) {
          D = d;
          kT = k;
          xT = xx;
          break outer;
        }
      }
      // Edge diagonal k = d: only the deletion candidate exists.
      {
        const k = d;
        const vd = vPrev[off + k - 1];
        let xx = UNDEF;
        if (vd !== UNDEF) {
          const xd = vd + 1;
          if (xd < N) xx = xd;
        }
        if (xx !== UNDEF) {
          let y = xx - k;
          while (xx + 1 < N && y + 1 < M && ax[xx + 1] === bx[y + 1]) {
            xx++;
            y++;
          }
          vCurr[off + k] = xx;
          if (xx + 1 >= N && y + 1 >= M) {
            D = d;
            kT = k;
            xT = xx;
            break outer;
          }
        } else {
          vCurr[off + k] = UNDEF;
        }
      }
      if (d % CK === 0) ckptRows.push(vCurr.slice(off - d, off + d + 1));
      const t = vPrev;
      vPrev = vCurr;
      vCurr = t;
    }
  }

  // Replay the script backwards from the first path that reached both ends.
  // rev holds [kind, count] segments in reverse order: at each depth the
  // snake the step ran into, then the step itself (a deletion or an insertion).
  const rev = [];
  if (D === 0) {
    if (N > 0) rev.push([KEEP, N]);
  } else {
    let cx = xT;
    let k = kT;
    let dTop = D;
    while (dTop > 0) {
      const c = Math.floor((dTop - 1) / CK) * CK;
      const ck = ckptRows[c / CK];
      // Recompute the rows c + 1 .. dTop - 1 inside the band of diagonals
      // the path can be in, anchored at the diagonal k of depth dTop.
      // win[j] is the row at depth c + 1 + j, indexed by diagonal - k + CK + 1.
      const win = [];
      for (let j = 0; j < dTop - c - 1; j++) win.push(new Int32Array(2 * CK + 3).fill(UNDEF));
      const kAnchor = k;
      const idxOf = (kk) => kk - kAnchor + CK + 1;
      for (let d2 = c + 1; d2 <= dTop - 1; d2++) {
        const row = win[d2 - (c + 1)];
        const prevIsCkpt = d2 === c + 1;
        const prevRow = prevIsCkpt ? null : win[d2 - 1 - (c + 1)];
        const lo = Math.max(-d2, kAnchor - (dTop - d2));
        const hi = Math.min(d2, kAnchor + (dTop - d2));
        for (let k2 = lo; k2 <= hi; k2 += 2) {
          let byDel = -2;
          let byIns = -2;
          if (prevIsCkpt) {
            const a1 = k2 - 1;
            const a2 = k2 + 1;
            if (a1 >= -c && a1 <= c) {
              const vd = ck[a1 + c];
              if (vd !== UNDEF) {
                const xd = vd + 1;
                if (xd < N) byDel = xd;
              }
            }
            if (a2 >= -c && a2 <= c) {
              const vi = ck[a2 + c];
              if (vi !== UNDEF && vi - k2 < M) byIns = vi;
            }
          } else {
            const vd = prevRow[idxOf(k2 - 1)];
            const vi = prevRow[idxOf(k2 + 1)];
            if (vd !== UNDEF) {
              const xd = vd + 1;
              if (xd < N) byDel = xd;
            }
            if (vi !== UNDEF && vi - k2 < M) byIns = vi;
          }
          if (byDel === -2 && byIns === -2) {
            row[idxOf(k2)] = UNDEF;
            continue;
          }
          let xx = byDel >= byIns ? byDel : byIns;
          let y = xx - k2;
          while (xx + 1 < N && y + 1 < M && ax[xx + 1] === bx[y + 1]) {
            xx++;
            y++;
          }
          row[idxOf(k2)] = xx;
        }
      }
      // Walk this segment down to the checkpoint depth.
      for (let d2 = dTop; d2 >= c + 1; d2--) {
        let prevK;
        if (k === -d2) prevK = k + 1;
        else if (k === d2) prevK = k - 1;
        else {
          let byDel = -2;
          let byIns = -2;
          let vd;
          let vi;
          if (d2 - 1 === c) {
            vd = k - 1 >= -c && k - 1 <= c ? ck[k - 1 + c] : UNDEF;
            vi = k + 1 >= -c && k + 1 <= c ? ck[k + 1 + c] : UNDEF;
          } else {
            const pr = win[d2 - 1 - (c + 1)];
            vd = pr[idxOf(k - 1)];
            vi = pr[idxOf(k + 1)];
          }
          if (vd !== UNDEF) {
            const xd = vd + 1;
            if (xd < N) byDel = xd;
          }
          if (vi !== UNDEF && vi - k < M) byIns = vi;
          prevK = byDel >= byIns ? k - 1 : k + 1;
        }
        const prevX = d2 - 1 === c ? ck[prevK + c] : win[d2 - 1 - (c + 1)][idxOf(prevK)];
        if (prevK === k - 1) {
          // Deletion: the step consumed old line prevX + 1, then the snake ran
          // from (prevX + 1, prevX + 1 - k) to (cx, cx - k).
          const snake = cx - (prevX + 1);
          if (snake > 0) rev.push([KEEP, snake]);
          rev.push([DELETE, 1]);
        } else {
          // Insertion: the step consumed new line prevX - k, then the snake ran
          // from (prevX, prevX - k) to (cx, cx - k).
          const snake = cx - prevX;
          if (snake > 0) rev.push([KEEP, snake]);
          rev.push([INSERT, 1]);
        }
        cx = prevX;
        k = prevK;
      }
      dTop = c;
    }
    if (x0 >= 0) rev.push([KEEP, x0 + 1]);
  }

  // Reverse the replay and merge neighbouring segments of one kind.
  const runs = [];
  for (let i = rev.length - 1; i >= 0; i--) {
    const seg = rev[i];
    const last = runs.length > 0 ? runs[runs.length - 1] : undefined;
    if (last !== undefined && last.kind === seg[0]) last.count += seg[1];
    else runs.push({ kind: seg[0], count: seg[1] });
  }
  return runs;
}

/** The patch of the old lines a into the new lines b, from the edit runs. */
function buildPatch(a, b, n, m, runs) {
  // The change runs: each a stretch of deletions and insertions between two
  // kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes.length > 0 ? changes[changes.length - 1] : undefined;
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks.length > 0 ? hunks[hunks.length - 1] : undefined;
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  // A line as the patch writes it: its op, the line, a newline, and "%" on a
  // line of its own when it had none. Pieces go into one array and join once,
  // so no per-line string is built.
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  const pushLine = (op, line) => {
    if (line.charCodeAt(line.length - 1) === 10) {
      out.push(op, line);
    } else {
      out.push(op, line, '\n%\n');
    }
  };
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) pushLine('=', a[at]);
      for (let i = 0; i < c.dels; i++) pushLine('-', a[c.o + i]);
      for (let i = 0; i < c.ins; i++) pushLine('+', b[c.p + i]);
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) pushLine('=', a[at]);
  }
  return out.join('');
}

/** makefun-diff 1.0.0's answer for one case's input: the patch, as one string. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const intern = new Map();
  const aLines = [];
  const bLines = [];
  const aIds = [];
  const bIds = [];
  tokenize(input.old, intern, aLines, aIds);
  tokenize(input.new, intern, bLines, bIds);
  const a = Int32Array.from(aIds);
  const b = Int32Array.from(bIds);
  const n = a.length;
  const m = b.length;
  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  runs.push(...middleRuns(a, b, prefix, prefix, n - suffix, m - suffix));
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });
  return buildPatch(aLines, bLines, n, m, runs);
}
