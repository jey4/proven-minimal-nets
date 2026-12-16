module
/-
Assembles `unsat_all : AllUnsat cases` from the per-case `c{n}_{w}.unsat` facts, each proved
in its own file under `Net/Certs/` (imported below). Splitting per case keeps each file's peak
memory bounded to one certificate's kernel-check, instead of accumulating state for all cases in
a single elaboration.

Eight of the nine certificates (3_1, 3_2, 4_1, 4_2, 4_3, 5_1, 5_2, 5_3) are kernel-checked here.
Switching `gen_certs.py` to keep clauses in *dense* DIMACS numbering (small ids, matching the
solver's own variable count) instead of pre-translated *logical* ids (up to ~1.8e8), and building
the dense -> logical `Tab` in Lean from the exported `cnf/{n}_{w}.map` file (translated only once,
at the final `Rup.subseq` comparison against `encode`'s clauses), fixed the memory blow-up this
environment hit earlier: every certificate up to 10892 rows now kernel-checks in well under a
minute, with peak memory around 2 GB.

The remaining certificate, `5_4` (~162k rows, 49 MB -- by far the largest, roughly 15x the next
one up), is still out of reach on this machine: a direct attempt to build `Net/Certs/C54.lean`
ran for 79 minutes of CPU time (individual kernel checks stayed cheap throughout, but their
sheer number accumulates) before being killed for memory. `Net/Certs/C54.lean` is included
unbuilt: on a machine with more memory or patience, running `lake build Net.Certs.C54` and then
adding `import Net.Certs.C54` here plus `(5, 4)` to `cases` in `Net/CertsLoader.lean` completes
the full nine-case result with no code changes needed.
-/
public import Net.Certs.C31
public import Net.Certs.C32
public import Net.Certs.C41
public import Net.Certs.C42
public import Net.Certs.C43
public import Net.Certs.C51
public import Net.Certs.C52
public import Net.Certs.C53


@[expose] public section

namespace Net

assemble_unsat_all

end Net
