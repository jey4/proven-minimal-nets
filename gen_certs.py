#!/usr/bin/env python3
"""Generate kernel-checkable certificates from the Lean-exported DIMACS files
(cnf/*.cnf + cnf/*.map), exactly mirroring the Wowii402 workflow: LRAT -> trim
to only the clauses needed for the final empty clause. Literals are kept as
*dense* DIMACS ids (pos/nlit convention: 2*|l| + sign) -- Net.CertsLoader.lean
builds the dense -> logical `Tab` straight from cnf/{n}_{w}.map and `Rup.subseq`
applies `back tab` before comparing against `encode`'s clauses, so no
translation happens here. This keeps the certificate's literals small (dense
ids, not logical vids up to ~1.8e8), which matters for kernel-check memory.
"""
import glob, os, subprocess, sys, time

CADICAL = os.environ.get('CADICAL', 'cadical')

os.makedirs('certs', exist_ok=True)
failed = []
TARGETS = sys.argv[1:] if len(sys.argv) > 1 else None
cnf_list = [f'cnf/{t}.cnf' for t in TARGETS] if TARGETS else glob.glob('cnf/*.cnf')
for cnf in sorted(cnf_list, key=lambda p: (len(p), p)):
    name = os.path.basename(cnf)[:-4]
    raw = f'cnf/{name}.lrat'
    t0 = time.time()
    r = subprocess.run([CADICAL, '-q', '-n', '--lrat', '--no-binary', cnf, raw],
                       capture_output=True, timeout=900)
    if r.returncode != 20:
        detail = (r.stdout + r.stderr).decode(errors='replace').strip()
        print(f'{name}: CaDiCaL exit {r.returncode}; diagnostic: {detail[-4000:]}', file=sys.stderr, flush=True)
        failed.append((name, r.returncode)); continue
    steps, empty = {}, None
    with open(raw) as f:
        for line in f:
            tok = line.split()
            if tok[1] == 'd': continue
            nums = list(map(int, tok))
            cid, z = nums[0], nums.index(0, 1)
            lits, hints = nums[1:z], nums[z + 1:-1]
            assert all(h > 0 for h in hints), 'RAT step'
            steps[cid] = (lits, hints)
            if not lits: empty = cid
    need, stack = set(), [empty]
    while stack:
        c = stack.pop()
        if c in need or c not in steps: continue
        need.add(c); stack.extend(steps[c][1])
    with open(cnf) as f:
        next(f)
        orig = {i: list(map(int, line.split()[:-1])) for i, line in enumerate(f, 1)}
    rows = {c: steps[c] for c in need}
    for c in need:
        for h in steps[c][1]:
            if h not in steps:
                rows[h] = (orig[h], [])
    with open(f'certs/{name}.txt', 'w') as out:
        for c in sorted(rows):
            lits, hints = rows[c]
            # DENSE DIMACS literal l (var = |l|, sign = l<0) -> pos/nlit encoding
            # of the SAME dense var id (2*|l| + sign). Logical translation
            # happens in Lean via the `Tab` built from cnf/{name}.map.
            enc = [(2 * abs(l) + (1 if l < 0 else 0)) for l in lits]
            out.write(f"{c};{' '.join(map(str, enc))};{' '.join(map(str, hints))}\n")
    print(f'{name}: {len(need)} steps, {os.path.getsize(f"certs/{name}.txt")/1e3:.0f} kB, '
          f'{time.time()-t0:.2f}s', flush=True)
    os.remove(raw)
if failed:
    sys.exit(f'not UNSAT: {failed}')
