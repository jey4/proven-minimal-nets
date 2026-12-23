#!/usr/bin/env python3
"""Emit the Orig (subsequence) pipeline modules for one (task, n, w) certificate.

The LRAT check needs two facts about the database `db`:
  * checkTree  — every derived clause follows by unit propagation (Part modules,
                 handled by `check_certificate_chunk_task`), and
  * subseq     — every ORIGINAL clause, renamed through `tab`, occurs as a
                 subsequence of `encode n w f` (this pipeline).

`encode` is a flat list, but structurally it is a concatenation of BLOCKS:
`w` hidden-shape blocks, one output-shape block, one block per input `x`, and
the final `[trueLit]` unit clause. This script computes, in Python, the greedy
subsequence scan of the renamed original clauses over those blocks and emits:

  * `Tgt2_8_3OrigGxx.lean` (one per group) — each proves a slice of the steps
      c{t}_{n}_{w}.origStep{b} :
        Rup.subseqChunk tab ((db.origs []).drop k_in) BLOCK_b
          = some ((db.origs []).drop k_out)          (or `= none` at exhaustion)
    by kernel reflexivity (see `orig_step_task` in Net/CertsLoader.lean). The
    database itself is the imported, force-exposed constant, so the kernel
    flattens it once per step without any giant literal in the theorem types.
  * `Tgt2_8_3OrigCompose.lean` — defines the explicit block chain
      b₀ = BLOCK₀ :: b₁ ... b_last = [trueLit block]
    and stitches the imported steps with `Rup.scanBlocks_step` / `..._none`
    into  c{t}_{n}_{w}.orig : Rup.subseq tab (db.origs []) (encode n w f) = true.

The Python match plan is UNTRUSTED: every emitted step is individually checked
by the Lean kernel; a wrong plan simply fails to build.

usage: emit_orig_pipeline.py TASK N W [--groups G] [--prefix NAME]
                                  [--certs DIR] [--cnf DIR] [--out DIR]
"""
import argparse
import os

# ---------------------------------------------------------------- encode port

def vid(tag, args):
    v = tag
    for a in (list(args) + [0] * (4 - len(args))):
        v = v * 256 + a
    return v + 2

def pos(v): return 2 * v
def nlit(v): return 2 * v + 1
def neg(l): return l ^ 1
TRUE_LIT = pos(0)
FALSE_LIT = nlit(0)

def countClauses(lits, wire):
    out = []
    for idx in range(len(lits)):
        i = idx + 1
        l = lits[idx]
        for cidx in range(i):
            c = cidx + 1
            r = pos(wire(i, c))
            old = pos(wire(i - 1, c)) if c <= i - 1 else FALSE_LIT
            pr = pos(wire(i - 1, c - 1)) if 2 <= c else TRUE_LIT
            out += [[neg(old), r], [neg(pr), neg(l), r],
                    [neg(r), old, pr], [neg(r), old, l]]
    return out

def geLit(wireN, Ntot, t):
    if t <= 0:
        return TRUE_LIT
    if Ntot < t:
        return FALSE_LIT
    return pos(wireN(int(t)))

def activationClauses(lits, k, thetaAt, act, wire):
    Ntot = len(lits)
    Nactive = Ntot // 2
    # `geLit (wire Ntot) Ntot` in the Lean source: the counter wire fixed at i = Ntot
    wireN = lambda c: wire(Ntot, c)
    out = list(countClauses(lits, wire))
    for tt in range(2 * k + 2):
        treal = tt - k
        g = geLit(wireN, Ntot, treal + Nactive)
        out.append([nlit(act), nlit(thetaAt(tt)), g])
    for tt in range(2 * k + 2):
        treal = tt - k
        g = geLit(wireN, Ntot, treal + Nactive)
        tt1 = tt + 1
        if tt1 <= 2 * k + 1:
            out.append([pos(act), neg(g), pos(thetaAt(tt1))])
        else:
            out.append([pos(act), neg(g)])
    return out

def hiddenShape(n, j):
    out = []
    for i in range(n):
        out.append([nlit(vid(0, [j, i])), nlit(vid(1, [j, i]))])
    for t in range(2 * n + 1):
        out.append([nlit(vid(2, [j, t + 1])), pos(vid(2, [j, t]))])
    out.append([pos(vid(2, [j, 0]))])
    return out

def outputShape(w):
    out = []
    for j in range(w):
        out.append([nlit(vid(3, [j])), nlit(vid(4, [j]))])
    for t in range(2 * w + 1):
        out.append([nlit(vid(5, [t + 1])), pos(vid(5, [t]))])
    out.append([pos(vid(5, [0]))])
    return out

def hiddenActivation(n, j, x):
    active = [i for i in range(n) if (x >> i) & 1 == 1]
    lits = []
    for i in active:
        lits += [pos(vid(0, [j, i])), nlit(vid(1, [j, i]))]
    a = vid(9, [j, x])
    if lits == []:
        return [[nlit(a), nlit(vid(2, [j, n + 1]))],
                [pos(a), pos(vid(2, [j, n + 1]))]]
    return activationClauses(lits, n, lambda t: vid(2, [j, t]), a,
                             lambda i, c: vid(6, [j, x, i, c]))

def andGateClauses(u, p, a):
    return [[nlit(u), pos(p)], [nlit(u), pos(a)], [pos(u), nlit(p), nlit(a)]]

def outputActivation(w, x, fx):
    aux = []
    for j in range(w):
        aj = vid(9, [j, x]); u = vid(7, [j, x]); v = vid(8, [j, x])
        aux += andGateClauses(u, vid(3, [j]), aj)
        aux += andGateClauses(v, vid(4, [j]), aj)
    lits = []
    for j in range(w):
        lits += [pos(vid(7, [j, x])), nlit(vid(8, [j, x]))]
    b = vid(11, [x])
    return aux + activationClauses(lits, w, lambda t: vid(5, [t]), b,
                                   lambda i, c: vid(10, [x, i, c])) + \
        [[pos(b) if fx else nlit(b)]]

def inputBlock(n, w, f, x):
    out = []
    for j in range(w):
        out += hiddenActivation(n, j, x)
    return out + outputActivation(w, x, f(x))

# ---------------------------------------------------------------- task port

def gt2(k, x):
    return (x % 2 ** k) > ((x // 2 ** k) % 2 ** k)

TASKS = {
    "gt2": lambda n, x: gt2(n // 2, x),
    "parity": None,   # not needed by this pipeline; add if ever required
    "majority": None,
    "sumhigh": None,
}

# ---------------------------------------------------------------- scan plan

def load_cert(path):
    origs = []
    for line in open(path):
        parts = line.strip().split(";")
        if len(parts) != 3:
            continue
        key = int(parts[0])
        cls = [int(s) for s in parts[1].split()]
        hints = [int(s) for s in parts[2].split()]
        if not hints:
            origs.append(cls)
    return origs

def load_tab(path):
    tab = {}
    for line in open(path):
        parts = line.split()
        if len(parts) == 2 and parts[0].isdigit() and parts[1].isdigit():
            tab[int(parts[0])] = int(parts[1])
    return tab

def back(tab, l):
    return 2 * tab[l // 2] + l % 2

def blocks(task, n, w):
    """[(kind, arg, [clause...])] in encode order."""
    f = lambda x: TASKS[task](n, x)
    out = [("hidden", j, hiddenShape(n, j)) for j in range(w)]
    out.append(("output", None, outputShape(w)))
    for x in range(2 ** n):
        out.append(("input", x, inputBlock(n, w, f, x)))
    out.append(("truelit", None, [[TRUE_LIT]]))
    return out

def scan_plan(task, n, w, origs, tab):
    """Greedy subseqChunk scan of the renamed origs over the blocks.
    Returns [(b, kind, arg, k_in, k_out_or_None)]; k_out=None means the
    needle ran out inside this block (subseqChunk ... = none)."""
    needle = [[back(tab, l) for l in c] for c in origs]
    steps = []
    kin = 0
    for b, (kind, arg, clauses) in enumerate(blocks(task, n, w)):
        exhausted = False
        for d in clauses:
            if not needle:
                exhausted = True
                break
            if needle[0] == d:
                needle.pop(0)
                if not needle:
                    exhausted = True
                    break
        if exhausted:
            steps.append((b, kind, arg, kin, None))
            return steps
        kout = len(origs) - len(needle)
        steps.append((b, kind, arg, kin, kout))
        kin = kout
    raise SystemExit("needle never exhausted: subsequence check would fail")

def block_src(kind, arg):
    if kind == "hidden":
        return f"hiddenShape {{n}} {arg}", f"(hidden {arg})"
    if kind == "output":
        return f"outputShape {{w}}", "(output)"
    if kind == "input":
        return f"inputBlock {{n}} {{w}} (gt2 (Nat.div {{n}} 2)) {arg}", f"(input {arg})"
    return "[[Net.trueLit]]", "(truelit)"

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("task"); ap.add_argument("n", type=int); ap.add_argument("w", type=int)
    ap.add_argument("--groups", type=int, default=11)
    ap.add_argument("--certs", default="certs")
    ap.add_argument("--cnf", default="cnf")
    ap.add_argument("--out", default="Net/Certs")
    ap.add_argument("--data-module", default=None)
    ap.add_argument("--name-prefix", default=None,
                    help="stem for generated files (default: Tgt2_8_3Orig)")
    args = ap.parse_args()

    stem = args.name_prefix or f"T{args.task}_{args.n}_{args.w}Orig"
    data_mod = args.data_module or f"Net.Certs.T{args.task}_{args.n}_{args.w}_Data"
    pre = f"c{args.task}_{args.n}_{args.w}"

    origs = load_cert(os.path.join(args.certs, f"{args.task}_{args.n}_{args.w}.txt"))
    tab = load_tab(os.path.join(args.cnf, f"{args.task}_{args.n}_{args.w}.map"))
    steps = scan_plan(args.task, args.n, args.w, origs, tab)
    print(f"{pre}: {len(origs)} orig clauses matched over blocks "
          f"0..{steps[-1][0]} ({len(steps)} steps)")

    n, w = args.n, args.w
    os.makedirs(args.out, exist_ok=True)

    # ---- step group modules ----
    G = args.groups
    per = (len(steps) + G - 1) // G
    group_files = []
    for g in range(G):
        chunk = steps[g * per:(g + 1) * per]
        if not chunk:
            break
        fname = f"{stem}G{g:02d}"
        group_files.append(fname)
        lines = [f"module",
                 f"/- Orig (subsequence) steps {chunk[0][0]}..{chunk[-1][0]} for "
                 f"{pre}: kernel-checked block scans against the shared database. -/",
                 f"public import Net.CertsLoader",
                 f"public import {data_mod}",
                 "",
                 "@[expose] public section",
                 "",
                 "namespace Net",
                 ""]
        for (b, kind, arg, kin, kout) in chunk:
            _, cmd = block_src(kind, arg)
            rhs = "exhausted" if kout is None else f"to {kout}"
            lines.append(f"set_option maxRecDepth 1000000 in")
            lines.append(f"orig_step_task {args.task} {n} {w} {b} {cmd} {kin} {rhs}")
            lines.append("")
        lines.append("end Net")
        with open(os.path.join(args.out, fname + ".lean"), "w") as f:
            f.write("\n".join(lines) + "\n")

    # ---- compose module ----
    all_blocks = blocks(args.task, n, w)
    last_b = len(all_blocks) - 1
    exh_b = steps[-1][0]          # block where the needle runs out
    L = []
    L.append("module")
    L.append(f"/- Composes the block-wise Orig steps for {pre} into the full")
    L.append("subsequence fact. Every step theorem is imported by name; the")
    L.append("proof below only rewrites syntactically — the kernel never")
    L.append("reduces the database here. -/")
    L.append("public import Net.CertsLoader")
    L.append(f"public import {data_mod}")
    for fname in group_files:
        L.append(f"public import Net.Certs.{fname}")
    L.append("")
    L.append("@[expose] public section")
    L.append("")
    L.append("namespace Net")
    L.append("")
    L.append(f"namespace {pre}")
    L.append("")
    L.append(f"set_option maxHeartbeats 0 in")
    L.append(f"/- The explicit block chain of `encode {n} {w} (gt2 (Nat.div {n} 2))`. -/")
    for b in range(last_b, -1, -1):
        kind, arg, _ = all_blocks[b]
        src, _ = block_src(kind, arg)
        src = src.format(n=n, w=w)
        if b < last_b:
            L.append(f"def b{b} : List (List Rup.Clause) := {src} :: {pre}.b{b + 1}")
        else:
            L.append(f"def b{b} : List (List Rup.Clause) := [{src}]")
    L.append("")
    L.append(f"set_option maxHeartbeats 0 in")
    L.append(f"set_option maxRecDepth 1000000 in")
    L.append(f"theorem blocks_flatMap :")
    L.append(f"    {pre}.b0.flatMap id = encode {n} {w} (gt2 (Nat.div {n} 2)) := by")
    L.append("  rw [Net.encode_eq_blockChain]")
    L.append("  rfl")
    L.append("")
    L.append(f"set_option maxHeartbeats 0 in")
    L.append(f"set_option maxRecDepth 1000000 in")
    L.append(f"theorem origBlocks :")
    L.append(f"    Rup.scanBlocks {pre}.tab ({pre}.db.origs []) {pre}.b0 = none := by")
    L.append("  rw [")
    for (b, kind, arg, kin, kout) in steps:
        kindB, argB, _ = all_blocks[b]
        src, _ = block_src(kindB, argB)
        src = src.format(n=n, w=w)
        if b < last_b:
            L.append(f"    show {pre}.b{b} = {src} :: {pre}.b{b + 1} from rfl,")
        else:
            # the needle runs out inside the very last block: `b{b}` is the
            # singleton block chain, so `scanBlocks_none` matches on
            # `block :: []` directly (no `b{b+1}` exists).
            L.append(f"    show {pre}.b{b} = [{src}] from rfl,")
        if kout is None:
            L.append(f"    Rup.scanBlocks_none {pre}.origStep{b}]")
        else:
            L.append(f"    Rup.scanBlocks_step {pre}.origStep{b},")
    L.append("")
    L.append(f"theorem orig : Rup.subseq {pre}.tab ({pre}.db.origs [])")
    L.append(f"    (encode {n} {w} (gt2 (Nat.div {n} 2))) = true :=")
    L.append("  Rup.subseq_of_scanBlocks blocks_flatMap origBlocks")
    L.append("")
    L.append(f"end {pre}")
    L.append("end Net")
    with open(os.path.join(args.out, f"{stem}Compose.lean"), "w") as f:
        f.write("\n".join(L) + "\n")
    print(f"wrote {len(group_files)} group modules + {stem}Compose.lean")

if __name__ == "__main__":
    main()
