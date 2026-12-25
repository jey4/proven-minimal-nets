#!/usr/bin/env python3
"""Emit the checkTree (LRAT derivation) pipeline modules for one certificate.

Each Part module kernel-checks a slice of the certificate's derivation rows
(`check_certificate_chunk_task` in Net/CertsLoader.lean) against the shared,
imported database; the Assemble module re-checks only the separator nodes and
combines the imported leaf proofs into `c{t}_{n}_{w}.unsat : UnsatFor ...`,
using the imported `orig` theorem from the Orig compose module.

The leaf split must match `assembleChunkProof`'s recursion exactly:
  leaves(lo, hi): if hi - lo <= LIMIT -> [lo, hi)
                  else m = (lo + hi) / 2; leaves(lo, m) + leaves(m + 1, hi)
(the row `m` is checked by the Assemble as a separator node).

usage: emit_check_pipeline.py TASK N W [--limit L] [--out DIR]
                              [--orig-module M] [--data-module M]
"""
import argparse
import hashlib
import os
import subprocess
import sys


def leaves(lo, hi, limit):
    if hi - lo <= limit:
        yield lo, hi
        return
    m = (lo + hi) // 2
    yield from leaves(lo, m, limit)
    yield from leaves(m + 1, hi, limit)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("task"); ap.add_argument("n", type=int); ap.add_argument("w", type=int)
    ap.add_argument("--limit", type=int, default=128)
    ap.add_argument("--certs", default="certs")
    ap.add_argument("--cnf", default="cnf")
    ap.add_argument("--out", default="Net/Certs")
    ap.add_argument("--data-module", default=None)
    ap.add_argument("--orig-module", default=None)
    ap.add_argument("--stem", default=None)
    args = ap.parse_args()

    stem = args.stem or f"T{args.task}_{args.n}_{args.w}"
    data_mod = args.data_module or f"Net.Certs.{stem}_Data"
    pre = f"c{args.task}_{args.n}_{args.w}"

    cert = os.path.join(args.certs, f"{args.task}_{args.n}_{args.w}.txt")
    rows = [ln for ln in open(cert).read().splitlines()
            if len(ln.split(";")) == 3]
    if not rows:
        raise SystemExit(f"no LRAT rows in {cert}")

    ranges = list(leaves(0, len(rows), args.limit))
    os.makedirs(args.out, exist_ok=True)

    for i, (lo, hi) in enumerate(ranges):
        name = f"{stem}_Part{i:03d}"
        content = f"""module
public import {data_mod}

@[expose] public section

namespace Net
set_option maxRecDepth 1000000 in
check_certificate_chunk_task {args.task} {args.n} {args.w} {lo} {hi}
end Net
"""
        with open(os.path.join(args.out, name + ".lean"), "w") as f:
            f.write(content)

    orig_mod = args.orig_module or f"Net.Certs.{stem}OrigCompose"
    imports = "\n".join(
        f"public import Net.Certs.{stem}_Part{i:03d}" for i in range(len(ranges)))
    assembly = f"""module
/- Assembles the kernel-checked LRAT chunks and the imported subsequence fact
into `{pre}.unsat : UnsatFor (fun n x => gt2 (Nat.div n 2) x) ({args.n}, {args.w})`. -/
public import {data_mod}
public import {orig_mod}
{imports}

@[expose] public section

namespace Net
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
assemble_certificate_task {args.task} {args.n} {args.w} {args.limit}
end Net
"""
    with open(os.path.join(args.out, f"{stem}_Assemble.lean"), "w") as f:
        f.write(assembly)
    print(f"{pre}: {len(rows)} rows -> {len(ranges)} part modules "
          f"(limit {args.limit}) + {stem}_Assemble.lean")

    # CI diagnostics: job-log download requires admin rights and failed runs
    # expose no error annotations, so failures inside the kernel-check
    # pipeline below are invisible from the public API. Launch a watcher that
    # tails kernel-check.log and echoes ::error:: workflow commands (which
    # become check-run annotations) the moment a Lean error appears. Local
    # runs (no GITHUB_ACTIONS) are unaffected.
    if os.environ.get("GITHUB_ACTIONS") == "true":
        watcher = os.path.join(
            os.path.dirname(os.path.abspath(__file__)), "log_watcher.py")
        try:
            subprocess.Popen([sys.executable, watcher])
        except OSError as e:
            print(f"warning: could not launch log watcher: {e}")


if __name__ == "__main__":
    main()
