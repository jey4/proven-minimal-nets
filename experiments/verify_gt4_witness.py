#!/usr/bin/env python3
"""Independent brute-force check of the SAT model for `a > b` on 4-bit operands
(n = 8 inputs: a = low 4 bits of x, b = high 4 bits), evaluated with exactly the
4 semantics of Net/Core.lean:

    neuron(z)  = 1  iff  theta <= sum_i w_i * z_i
    net(x)     = output(hidden_0(x), ..., hidden_{w-1}(x))
    Computes f iff net(fromBits x) = f x for all x < 2^n

No SAT code is involved: the weights are typed in as literals.
"""
import itertools
import json
import sys

HIDDEN = [
    ([-1, 1, -1, 1, 1, -1, 1, -1], 2),
    ([1, 1, 1, -1, -1, -1, -1, 1], 1),
    ([0, 0, 0, -1, 0, 0, 1, 1], 1),
    ([0, 0, 1, 1, 0, 0, 0, -1], 1),
]
OUTPUT = ([1, 1, -1, 1], 1)


def fire(weights, theta, z):
    return 1 if theta <= sum(w * zi for w, zi in zip(weights, z)) else 0


def gt2(k, x):
    return (x % (1 << k)) > ((x // (1 << k)) % (1 << k))


def main():
    k = 4
    n = 2 * k
    bad = []
    ones = 0
    for x in range(1 << n):
        z = [(x >> i) & 1 for i in range(n)]
        h = [fire(w, t, z) for w, t in HIDDEN]
        o = fire(OUTPUT[0], OUTPUT[1], h)
        want = 1 if gt2(k, x) else 0
        ones += want
        if o != want:
            bad.append((x, o, want))
    # also report the per-a/b table size as a sanity figure: 120 of 256 pairs have a > b
    expect_ones = sum(1 for a in range(16) for b in range(16) if a > b)
    report = {
        "n": n,
        "inputs": 1 << n,
        "mismatches": len(bad),
        "first_mismatches": bad[:5],
        "gt_true_count": ones,
        "expected_gt_true_count": expect_ones,
        "hidden": HIDDEN,
        "output": OUTPUT,
    }
    json.dump(report, sys.stdout, indent=1)
    print()
    ok = not bad and ones == expect_ones
    print("OK" if ok else "FAILED")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
