# Comparison-width experiment protocol

## Exact model

The task is strict unsigned comparison of two packed k-bit operands:
- input width: n = 2k;
- a occupies bits 0 through k-1;
- b occupies bits k through 2k-1;
- output: a > b;
- architecture: one hidden layer of w threshold neurons and one threshold output neuron;
- every weight is in {-1, 0, 1}; thresholds are integers.

This is the exact class defined by `Net.Core` and `Net.Encode`. Do not mix operand width k with total network input width n.

## Current scope and known constraints

The current injective SAT-variable encoding and its Lean bounds support total input width n <= 8. Thus this first reproducible sweep covers k <= 4. Extending to k >= 5 requires a separately reviewed encoding/index-bound change before any SAT result is trusted.

The current encoder supports only ternary weights. A {-2,-1,0,1,2} model is a separate research extension and must not be compared as if it were already implemented.

## Run exploratory sweep

From the repository root, with Lean/Lake, Python, and CaDiCaL installed:

```bash
K_MIN=1 K_MAX=4 MAX_WIDTH=8 TIME_LIMIT=3600 bash experiments/run_comparison_sweep.sh
```

The script exports the original CNF, adds hidden-neuron permutation symmetry breaking for exploratory solving, and records SAT/UNSAT/TIMEOUT/UNKNOWN plus logs in `experiments/results/`.

**Interpretation:** a timeout or unknown result proves nothing. A SAT result is only a candidate until its model is decoded and checked against all 2^(2k) inputs. An UNSAT result from the symmetry-broken CNF is useful for exploration, but a formal lower-bound claim must be regenerated on the original symmetry-free CNF, converted to LRAT, and checked by the Lean kernel using the existing certificate pipeline.

## Exact-minimum acceptance rule

For a claimed minimum width w*:
1. obtain a SAT model at w*;
2. decode it using the same base-256 variable numbering as `Net.Encode.vid`;
3. independently validate every one of the 2^(2k) inputs;
4. prove UNSAT for each smaller width (or use the monotonicity/padding lemma after a certified UNSAT result at w*-1);
5. check the LRAT certificate in Lean against the original CNF;
6. record solver version, command line, runtime, memory, CNF hash, certificate hash, and witness.

Do not infer exact minima from a solver timeout, a single UNSAT result on a symmetry-broken CNF, or training accuracy.


## Four-bit comparator proof target

The branch now includes Lean certificate-loader modules for the original, symmetry-free
CNFs at `gt2_8_1`, `gt2_8_2`, and `gt2_8_3`, plus a width-4 witness transcribed
from the SAT model and checked by Lean's `decide`. The CI workflow generates LRAT
certificates with `gen_certs.py` and builds these modules and `Net.Compare`.
This target is not considered proved until that build completes successfully.
