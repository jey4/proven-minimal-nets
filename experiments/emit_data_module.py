#!/usr/bin/env python3
"""Emit the Data module for one (task, n, w) certificate:
the shared, force-exposed db/tab/emptyKey constants via
`load_certificate_data_task`. The Orig pipeline's block terms come from
`Net.Encode.inputBlock`, so no local block def is needed anymore.

usage: emit_data_module.py TASK N W [--out DIR]
"""
import argparse
import hashlib
import os

TEMPLATE = """module
/- Certificate SHA-256: {sha}
The shared LRAT database for `{task}_{n}_{w}`: db/tab/emptyKey are defined via
a meta command and force-exported, so every importing module kernel-reduces
against the same constants instead of re-embedding the rows. -/
public import Net.CertsLoader

@[expose] public section

namespace Net
set_option maxRecDepth 1000000 in
load_certificate_data_task {task} {n} {w}
end Net
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("task"); ap.add_argument("n", type=int); ap.add_argument("w", type=int)
    ap.add_argument("--certs", default="certs")
    ap.add_argument("--out", default="Net/Certs")
    args = ap.parse_args()
    cert = os.path.join(args.certs, f"{args.task}_{args.n}_{args.w}.txt")
    sha = hashlib.sha256(open(cert, "rb").read()).hexdigest()
    os.makedirs(args.out, exist_ok=True)
    path = os.path.join(args.out, f"T{args.task}_{args.n}_{args.w}_Data.lean")
    with open(path, "w") as f:
        f.write(TEMPLATE.format(task=args.task, n=args.n, w=args.w, sha=sha))
    print(f"wrote {path} (sha {sha[:12]})")


if __name__ == "__main__":
    main()
