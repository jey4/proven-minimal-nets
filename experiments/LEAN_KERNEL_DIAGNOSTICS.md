# Lean LRAT kernel-check diagnostics

## Confirmed failure mode (2026-12-17)

The original-CNF certificate generation succeeds. In Lean CI run
[ #67 ](https://github.com/jey4/proven-minimal-nets/actions/runs/50062354748),
the command `lake build Net.Certs.Tgt2_8_3` entered the kernel-check phase and
the runner was shut down before the command completed.

The resource heartbeat recorded the following for the single `lean` process:

| UTC time | Lean RSS | Host memory used | Swap used |
|---|---:|---:|---:|
| 13:36:25 | 7.7 GiB | 6.3 GiB | 76 KiB |
| 13:36:55 | 11.9 GiB | 11 GiB | 2.5 MiB |
| 13:37:25 | 14.6 GiB | 15 GiB | 1.1 GiB |
| 13:37:55 | 14.9 GiB | 15 GiB | 2.7 GiB |

At 13:38:24 UTC the runner reported a shutdown signal and the process exited
with code 143. This is consistent with the job exhausting its available memory;
the log does not identify the external shutdown mechanism more specifically.

The same run generated the width-3 original-CNF LRAT certificate successfully:
14,795 steps, approximately 2,826 KiB, in 4.84 seconds. Therefore the current
bottleneck is not SAT solving or certificate generation; it is Lean elaboration /
kernel checking of the certificate.

## Consequence

Do not interpret the current CI failure as an LRAT rejection or as evidence that
the certificate is invalid. The Lean check did not finish. Also do not claim the
width-4 minimum theorem until the Lean kernel check succeeds.

## Next engineering direction

The current loader creates and checks all certificate pieces in one Lean module.
Although the checker splits the tree into chunks of 25 rows, the same large
certificate database remains in the elaboration environment and is queried while
each chunk is reduced. The next implementation should isolate certificate
checking into independently compiled modules/processes, then assemble the
already-checked chunk theorems using the existing `Rup.checkTree_node` lemma.
This should bound peak memory per check instead of retaining all reduction state
in one process.

Acceptance test for that refactor:
1. each chunk module compiles and its `checkTree` fact is kernel-checked;
2. a separate assembly module combines all chunk facts;
3. the final `Rup.unsat` theorem and `Net.Compare8.gt2_8_min_width_proof`
   compile successfully;
4. CI records peak RSS and exits with status 0.

Until all four pass, the formal lower bound remains pending.
