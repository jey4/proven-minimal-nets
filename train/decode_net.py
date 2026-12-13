"""Decode a SAT model (from CaDiCaL, dense DIMACS ids) back into an explicit ternary-weight
network (w1, theta1, w2, theta2), by inverting the `vid` Horner encoding from Net/Encode.lean
and using the cnf/{name}.map file (dense id -> logical vid)."""
import sys

def vid(tag, args):
    args = list(args) + [0] * (4 - len(args))
    v = tag
    for a in args:
        v = v * 64 + a
    return v + 2

def load_map(path):
    dense_to_logical = {}
    for line in open(path):
        parts = line.split()
        if len(parts) == 2:
            d, l = int(parts[0]), int(parts[1])
            dense_to_logical[d] = l
    return dense_to_logical

def load_sol(path):
    # returns dict: logical_var_number -> True/False  (positive dense lit true, negative false)
    assign = {}
    for line in open(path):
        if line.startswith('v'):
            for tok in line.split()[1:]:
                v = int(tok)
                if v == 0:
                    continue
                assign[abs(v)] = v > 0
    return assign

def decode(name, n, w):
    dense_to_logical = load_map(f"cnf/{name}.map")
    sol = load_sol(f"/tmp/{name}.sol")
    logical_to_dense = {}
    for d, l in dense_to_logical.items():
        logical_to_dense.setdefault(l, d)

    def lit_true(logical_var):
        d = logical_to_dense.get(logical_var)
        if d is None:
            return None  # variable not in cnf (irrelevant / don't-care)
        return sol.get(d, None)

    w1 = {}
    theta1 = {}
    for j in range(w):
        for i in range(n):
            pos = lit_true(vid(0, [j, i]))
            neg = lit_true(vid(1, [j, i]))
            w1[(j, i)] = 1 if pos else (-1 if neg else 0)
        # threshold ladder: find max t with thetaAt(t) true, t in 0..2n+1
        tmax = 0
        for t in range(0, 2 * n + 2):
            v = lit_true(vid(2, [j, t]))
            if v:
                tmax = t
        theta1[j] = tmax - n

    w2 = {}
    for j in range(w):
        pos = lit_true(vid(3, [j]))
        neg = lit_true(vid(4, [j]))
        w2[j] = 1 if pos else (-1 if neg else 0)
    tmax = 0
    for t in range(0, 2 * w + 2):
        v = lit_true(vid(5, [t]))
        if v:
            tmax = t
    theta2 = tmax - w

    return w1, theta1, w2, theta2

if __name__ == "__main__":
    name, n, w = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    w1, theta1, w2, theta2 = decode(name, n, w)
    print("hidden weights w1[j][i]:")
    for j in range(w):
        row = [w1[(j, i)] for i in range(n)]
        print(f"  j={j}: w={row}  theta1={theta1[j]}")
    print("output weights w2[j]:", [w2[j] for j in range(w)], " theta2 =", theta2)
