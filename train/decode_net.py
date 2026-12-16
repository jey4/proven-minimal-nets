"""Decode CaDiCaL's dense DIMACS model into the ternary network encoded by Net.Encode.lean.

The Horner digit base MUST match Net.Encode.vid (currently 256).
Input model is read from /tmp/<name>.sol; map from cnf/<name>.map.
"""
import json
import sys

def vid(tag, args):
    args = list(args) + [0] * (4 - len(args))
    v = tag
    for a in args:
        v = v * 256 + a
    return v + 2

def load_map(path):
    dense_to_logical = {}
    with open(path) as f:
        for line in f:
            parts = line.split()
            if len(parts) == 2:
                d, logical = map(int, parts)
                dense_to_logical[d] = logical
    return dense_to_logical

def load_sol(path):
    assign = {}
    with open(path) as f:
        for line in f:
            if line.startswith("v"):
                for tok in line.split()[1:]:
                    v = int(tok)
                    if v:
                        assign[abs(v)] = v > 0
    return assign

def decode(name, n, w):
    dense_to_logical = load_map(f"cnf/{name}.map")
    sol = load_sol(f"/tmp/{name}.sol")
    logical_to_dense = {logical: dense for dense, logical in dense_to_logical.items()}

    def lit_true(logical_var):
        dense = logical_to_dense.get(logical_var)
        return None if dense is None else sol.get(dense)

    hidden = []
    for j in range(w):
        weights = []
        for i in range(n):
            pos = lit_true(vid(0, [j, i]))
            neg = lit_true(vid(1, [j, i]))
            weights.append(1 if pos else (-1 if neg else 0))
        tmax = 0
        for t in range(2 * n + 2):
            if lit_true(vid(2, [j, t])):
                tmax = t
        hidden.append({"weights": weights, "threshold": tmax - n})

    output_weights = []
    for j in range(w):
        pos = lit_true(vid(3, [j]))
        neg = lit_true(vid(4, [j]))
        output_weights.append(1 if pos else (-1 if neg else 0))
    tmax = 0
    for t in range(2 * w + 2):
        if lit_true(vid(5, [t])):
            tmax = t

    return {
        "n": n,
        "w": w,
        "hidden": hidden,
        "output": {"weights": output_weights, "threshold": tmax - w},
    }

if __name__ == "__main__":
    if len(sys.argv) not in (4, 5):
        raise SystemExit("usage: decode_net.py <name> <n> <w> [--json]")
    name, n, w = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    result = decode(name, n, w)
    if len(sys.argv) == 5:
        if sys.argv[4] != "--json":
            raise SystemExit("unknown option")
        print(json.dumps(result, indent=2))
    else:
        print("hidden weights:")
        for j, neuron in enumerate(result["hidden"]):
            print(f"  j={j}: w={neuron['weights']} theta={neuron['threshold']}")
        print("output:", result["output"])
