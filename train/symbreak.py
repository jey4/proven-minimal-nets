"""
Add lex-leq symmetry-breaking clauses between adjacent hidden neurons (0 <= j < w-1) to a CNF
produced by Export.lean, for faster *exploratory* SAT search only. Hidden neurons are
interchangeable (permuting them is a syntactic symmetry of `encode`), so this does not change
satisfiability: if the original is SAT, some permutation of any solution is "sorted" and
satisfies the extra constraints too; if the original is UNSAT, adding constraints keeps it UNSAT.
This is NOT used for the kernel-checked certificate pipeline (gen_certs.py / Net.CertsLoader
still read the *original*, un-broken CNF) -- only to decide, quickly, whether a given (n, w) is
worth pursuing further.

Usage: python3 symbreak.py <name> <n> <w>
  reads cnf/<name>.cnf + cnf/<name>.map, writes cnf/<name>_sb.cnf
"""
import sys


def vid(tag, args):
    args = list(args) + [0] * (4 - len(args))
    v = tag
    for a in args:
        v = v * 256 + a
    return v + 2


def load_map(path):
    dense_to_logical = {}
    for line in open(path):
        d, l = line.split()
        dense_to_logical[int(d)] = int(l)
    return dense_to_logical


def main():
    name, n, w = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    dense_to_logical = load_map(f"cnf/{name}.map")
    logical_to_dense = {}
    for d, l in dense_to_logical.items():
        logical_to_dense.setdefault(l, d)

    def dense_of(tag, args):
        return logical_to_dense.get(vid(tag, args))

    with open(f"cnf/{name}.cnf") as f:
        lines = f.readlines()
    header = lines[0].split()
    assert header[0] == "p" and header[1] == "cnf"
    num_vars = int(header[2])
    num_clauses = int(header[3])
    body = lines[1:]

    next_var = num_vars + 1
    extra_clauses = []

    for j in range(w - 1):
        # bit sequence for neuron j and j+1: P(j,i), Q(j,i) for i < n, then T(j,t) for t < 2n+2
        bits_a = []
        bits_b = []
        for i in range(n):
            for tag in (0, 1):  # P, Q
                da = dense_of(tag, [j, i])
                db = dense_of(tag, [j + 1, i])
                if da is not None and db is not None:
                    bits_a.append(da)
                    bits_b.append(db)
        for t in range(2 * n + 2):
            da = dense_of(2, [j, t])
            db = dense_of(2, [j + 1, t])
            if da is not None and db is not None:
                bits_a.append(da)
                bits_b.append(db)

        k = len(bits_a)
        if k == 0:
            continue
        e_prev = None  # None means "constant true" (e_0)
        for idx in range(k):
            x = bits_a[idx]
            y = bits_b[idx]
            is_last = idx == k - 1
            if is_last:
                e_cur = None
            else:
                e_cur = next_var
                next_var += 1
            if e_prev is None:
                # e_{i-1} is constant true: clauses simplify (drop the -e_prev literal)
                if e_cur is not None:
                    extra_clauses.append(f"{x} {y} {e_cur} 0\n")
                    extra_clauses.append(f"-{x} -{y} {e_cur} 0\n")
                extra_clauses.append(f"-{x} {y} 0\n")
            else:
                if e_cur is not None:
                    extra_clauses.append(f"-{e_prev} {x} {y} {e_cur} 0\n")
                    extra_clauses.append(f"-{e_prev} -{x} -{y} {e_cur} 0\n")
                extra_clauses.append(f"-{e_prev} -{x} {y} 0\n")
            e_prev = e_cur

    total_vars = next_var - 1
    total_clauses = num_clauses + len(extra_clauses)
    with open(f"cnf/{name}_sb.cnf", "w") as f:
        f.write(f"p cnf {total_vars} {total_clauses}\n")
        f.writelines(body)
        f.writelines(extra_clauses)
    print(f"wrote cnf/{name}_sb.cnf: {total_vars} vars ({next_var - 1 - num_vars} new), "
          f"{total_clauses} clauses ({len(extra_clauses)} new)")


if __name__ == "__main__":
    main()
