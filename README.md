<p align="center">
  <img src="assets/banner.png" alt="netslean — proven-minimal neural networks, and how far training is from them" width="100%">
</p>

<p align="center">
  <img src="https://img.shields.io/badge/Lean-4.35.0--rc2-0969da?style=flat-square" alt="Lean 4.35.0-rc2">
  <img src="https://img.shields.io/badge/sorry-0-1a7f37?style=flat-square" alt="0 sorry">
  <img src="https://img.shields.io/badge/axioms-propext%20·%20choice%20·%20Quot.sound-8250df?style=flat-square" alt="standard axioms only">
  <img src="https://img.shields.io/badge/native__decide-none-8250df?style=flat-square" alt="no native_decide">
  <img src="https://img.shields.io/badge/SAT-CaDiCaL%20%2B%20LRAT-57606a?style=flat-square" alt="CaDiCaL + LRAT">
</p>

<p align="center">
  <b>Ivan Chupryna</b>
</p>

<p align="center">
  <a href="#results">Results</a> ·
  <a href="#the-4-neuron-comparator">The 4-neuron comparator</a> ·
  <a href="#how-it-works">How it works</a> ·
  <a href="#prior-work">Prior work</a> ·
  <a href="#reproduce">Reproduce</a>
</p>

---

How small can a neural network be and still solve a task exactly? And when we train one with
gradient descent, how close does it get to that minimum?

For small boolean tasks, this project answers the first question **with machine-checked proofs**:
the smallest hidden layer is found with a SAT solver and proved minimal in the Lean 4 kernel.
It then answers the second by training thousands of networks of the same class.

> [!IMPORTANT]
> **Main finding.** On majority, comparison and addition, training reliably finds networks of the
> proved-minimal width. On **parity** it needs **3×, 8× and 10×** the minimum for 3, 4 and 5 bits,
> and the gap grows with the input size.

> [!NOTE]
> **Largest proved minimum: comparing two 4-bit numbers takes exactly 4 hidden neurons.**
> The lower bound is a SAT refutation replayed in the Lean kernel, and an explicit width-4 network
> matches it ([see the network](#the-4-neuron-comparator)).

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/success_vs_width_dark.png">
    <img src="assets/success_vs_width_light.png" alt="Share of successful training runs against hidden width relative to the proved minimum" width="88%">
  </picture>
</p>

## Results

The network class: `n` binary inputs, one hidden layer of `w` threshold neurons, one threshold
output neuron; every weight is −1, 0 or +1, every threshold is an integer
(`Net.Network n w` in [`Net/Core.lean`](Net/Core.lean)). A network *computes* `f` if it is
correct on all `2ⁿ` inputs.

| task | inputs `n` | proved minimum `w_min` | training `w₅₀` | `w₅₀ / w_min` |
|:--|:-:|:-:|:-:|:-:|
| parity | 3 | **3** | 10 | **3.3** |
| parity | 4 | **4** | 32 | **8.0** |
| parity | 5 | ≥ 4 ‡ | 50 | **10** † |
| majority | any `n ≥ 1` | **1** | 1 | 1.0 |
| `a > b`, 2-bit operands | 4 | **2** | 2 | 1.0 |
| `a > b`, 3-bit operands | 6 | **3** | 4 | 1.33 |
| **`a > b`, 4-bit operands** | **8** | **4** | — †† | — |
| high bit of `a + b`, 2-bit operands | 4 | **2** | 2 | 1.0 |
| high bit of `a + b`, 3-bit operands | 6 | **3** | 3 | 1.0 |

`w₅₀` is the smallest width at which at least half of the training runs (50–100 runs per width: seeds × learning rates)
end with an exactly correct network. Majority was trained for `n = 3, 5, 7`.

‡ A width-5 network is proved correct and widths ≤ 3 are ruled out. Width 4 is ruled out by SAT,
but its 162k-step certificate has not been kernel-checked (it did not fit in 8 GB of memory).<br>
† Uses `w_min = 5` from SAT search.<br>
†† Training has not been run for the 8-input comparator.

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/gap_dark.png">
    <img src="assets/gap_light.png" alt="Width training needs for 50 % success divided by the proved minimum" width="80%">
  </picture>
</p>

### In Lean

| theorem | statement |
|:--|:--|
| `parity3_min_width`, `parity4_min_width` | minimum width for 3- and 4-bit parity is exactly 3 and 4 |
| `parity5_width_bounds` | a width-5 network computes 5-bit parity; none of width ≤ 3 does |
| `majority_min_width` | for every `n ≥ 1`, one hidden neuron suffices |
| `gt2_4_min_width`, `gt2_6_min_width` | `a > b`: minimum width 2 and 3 |
| `gt2_8_min_width` | **`a > b` on 4-bit operands (8 inputs): minimum width 4** |
| `sumhigh_4_min_width`, `sumhigh_6_min_width` | high bit of `a + b`: minimum width 2 and 3 |
| `no_net2_parity_everywhere`, `no_net3_parity_everywhere` | width ≤ 2 (≤ 3) fails for parity of **every** size ≥ 3 (≥ 4) |

The statements are collected in [`Challenge.lean`](Challenge.lean) and proved in
[`Solution.lean`](Solution.lean). Every theorem is `sorry`-free and depends only on
`propext`, `Classical.choice` and `Quot.sound`. The parity and majority witness networks are
proved correct for **all** `n`, not case by case.

## The 4-neuron comparator

Is `a > b` for two 4-bit numbers? Four hidden threshold neurons answer it on all 256 inputs, and
three cannot.

```mermaid
flowchart LR
    IN["8 input bits<br/>a₀ … a₃ , b₀ … b₃"] --> h0(("h₀<br/>θ = 2"))
    IN --> h1(("h₁<br/>θ = 1"))
    IN --> h2(("h₂<br/>θ = 1"))
    IN --> h3(("h₃<br/>θ = 1"))
    h0 -- "+1" --> OUT{{"a > b<br/>θ = 1"}}
    h1 -- "+1" --> OUT
    h2 -- "−1" --> OUT
    h3 -- "+1" --> OUT
```

🟦 weight +1 · 🟥 weight −1 · ⬜ weight 0. A neuron fires when its weighted sum reaches the threshold θ.

| neuron | a₀ | a₁ | a₂ | a₃ | b₀ | b₁ | b₂ | b₃ | θ | output weight |
|:--|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|
| h₀ | 🟥 | 🟦 | 🟥 | 🟦 | 🟦 | 🟥 | 🟦 | 🟥 | 2 | 🟦 |
| h₁ | 🟦 | 🟦 | 🟦 | 🟥 | 🟥 | 🟥 | 🟥 | 🟦 | 1 | 🟦 |
| h₂ | ⬜ | ⬜ | ⬜ | 🟥 | ⬜ | ⬜ | 🟦 | 🟦 | 1 | 🟥 |
| h₃ | ⬜ | ⬜ | 🟦 | 🟦 | ⬜ | ⬜ | ⬜ | 🟥 | 1 | 🟦 |

The output neuron fires when `h₀ + h₁ − h₂ + h₃ ≥ 1`. Here `a₀` and `b₀` are the low bits.

**The lower bound.** The width-3 formula is unsatisfiable. Its trimmed LRAT certificate has 27 368
rows and is checked by the kernel in pieces: 489 independently compiled `Part` modules and 11
block-wise `Orig` groups, assembled into `cgt2_8_3.unsat`. Zero-padding then excludes every width
≤ 3. The generators are `experiments/emit_{data_module,orig_pipeline,check_pipeline}.py`.

## How it works

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/pipeline_dark.png">
    <img src="assets/pipeline_light.png" alt="Network class, CNF encoding, CaDiCaL, RUP checker in the Lean kernel, theorem" width="92%">
  </picture>
</p>

1. **Encode.** `Net.encode n w f` ([`Net/Encode.lean`](Net/Encode.lean)) is a CNF formula that
   is satisfiable if a width-`w` network computes `f`.
2. **Solve.** CaDiCaL finds the smallest satisfiable `w`. The model is decoded into weights
   ([`train/decode_net.py`](train/decode_net.py)) and checked by brute force.
3. **Certify.** For every smaller `w`, CaDiCaL emits an LRAT proof of unsatisfiability.
   [`gen_certs.py`](gen_certs.py) trims it, and a reverse-unit-propagation checker
   ([`Net/Rup.lean`](Net/Rup.lean)), proved sound in Lean, replays it **in the kernel**.
   The solver is not trusted.
4. **Bridge.** `encode_sat` ([`Net/Sound.lean`](Net/Sound.lean)) proves that any network computing
   `f` gives a satisfying assignment. Only this direction is needed.
5. **Witness.** An explicit network of width `w_min` with a correctness proof.
6. **Train.** The same class is trained with a straight-through estimator ([`train/`](train/)) and
   compared with `w_min`.

<details>
<summary><b>An infinite family from finitely many checks</b></summary>
<br>

[`Net/Restrict.lean`](Net/Restrict.lean) proves a projection lemma: fixing some inputs to 0 turns a
width-`w` network for `n`-bit parity into a width-`w` network for `m`-bit parity, for any `m ≤ n`.
So one SAT fact "no width-`w` network computes `(w+1)`-bit parity" rules out width `w` for parity
of **every** larger size. This gives `no_net2_parity_everywhere` and `no_net3_parity_everywhere`.

</details>

<details>
<summary><b>Open conjecture: <code>w_min(parity, n) = n</code> for every <code>n</code></b></summary>
<br>

The pattern holds for `n ≤ 5` (kernel-checked up to the gap at `n = 5` noted above) and for
`n = 6` by SAT. For `n = 7`, widths 1–5 are unsatisfiable; width 6 did not resolve in over an hour
with CaDiCaL or Kissat. A uniform proof is not known. For general real-weight depth-2 threshold
circuits, exact gate-count lower bounds for parity are a known hard problem (Hajnal, Maass, Pudlák,
Szegedy and Turán 1987; Impagliazzo, Paturi and Saks 1997); the ternary-weight case studied here is a restricted special
case.

</details>

<details>
<summary><b>A bug we found and fixed</b></summary>
<br>

The SAT variable numbering (`vid` in [`Net/Encode.lean`](Net/Encode.lean)) packed each variable's
address in base 64, but the input index reaches `2ⁿ − 1 ≥ 64` once `n ≥ 7`. Two different
variables could then get the same number, silently changing the formula. It was caught by
plugging the known-correct `parityNet` into the generated CNF: it satisfied the formula for
`n ≤ 6` but not for `n = 7`, although `parityNet_computes` is a theorem. The base is now 256 and
the Lean bounds were raised to `n, w ≤ 8`. All certificates were regenerated and re-checked. The
results reported at the time (`n ≤ 6`) were never affected, and the 8-input result was computed
after the fix.

</details>

## Prior work

- **Fung and Li (2001)** proved that for one-hidden-layer networks with real weights and
  connections only between adjacent layers, the minimal hidden width for `n`-bit parity is `n`
  for `n ≤ 4`. Our results for 3 and 4 bits follow from theirs; what is new there is the
  machine-checked proof. *Minimal Feedforward Parity Networks Using Threshold Gates*, Neural
  Computation 13 (2001) 319–326, [doi:10.1162/089976601300014556](https://doi.org/10.1162/089976601300014556).
- **Stork and Allen (1992)**, *How to solve the N-bit parity problem with two hidden units*,
  Neural Networks 5: with other architectures, far fewer units suffice.
- **Arslanov, Amirgalieva and Kenshimov (2016)**, *N-bit parity neural networks with minimum
  number of threshold neurons*, Open Engineering 6,
  [doi:10.1515/eng-2016-0037](https://doi.org/10.1515/eng-2016-0037): ⌈log₂(N+1)⌉ elements in
  ordered networks.
- **Elser and Lal (2026)**, [arXiv:2602.17493](https://arxiv.org/abs/2602.17493): training networks
  of Boolean threshold functions; no SAT-proven minima.
- **SAT-based exact synthesis** of minimal Boolean circuits (Kojevnikov, Kulikov and
  Yaroslavtsev; Knuth; Haaswijk, Soeken and others).

- **[zane31415/Atlas](https://github.com/zane31415/Atlas)**: exact minimal integer-weight threshold
  circuits for every 4-input Boolean function, found and checked by computer. It covers functions of
  the size of our 4-input cases.

**What is new here**, as far as we know: these minimal widths proved in the Lean kernel; the
results for comparison and addition on 6 inputs and comparison on 8 inputs; the lower bound for
5-bit parity; and a direct comparison of gradient training with proved minima in the same network
class.

## Reproduce

```bash
lake exe cache get
lake build Solution            # all proofs; build Net.Certs.* one at a time if memory is tight
lake build export && ./.lake/build/bin/export && python3 gen_certs.py   # regenerate CNFs and certificates
cd train && bash run_grid.sh && python3 plot_success_vs_width.py        # training experiment
```

The heaviest single module is the 5-bit parity certificate `Net/Certs/C53.lean`, which needs about
7.5 GB of memory; the 4-bit comparator pipeline peaks at about 3.3 GB per step.
`Net/Certs/C54.lean` (5-bit parity, width 4) is included but not built. To see which axioms each
headline theorem uses, run `lake build Net.AxiomsCheck`.

<details>
<summary><b>Repository layout</b></summary>
<br>

| path | contents |
|:--|:--|
| `Net/Core.lean` | the network class and `Computes` |
| `Net/Tasks.lean` | the tasks: `parity`, `majority`, `gt2`, `sumHighBit` |
| `Net/Encode.lean` | the CNF encoding |
| `Net/Sound.lean`, `Net/*Sound.lean`, `Net/Idx.lean`, `Net/Lookup.lean`, `Net/GenCount.lean`, `Net/CountBridge.lean` | soundness of the encoding |
| `Net/Rup.lean`, `Net/CertsLoader.lean`, `Net/Certs/` | RUP checker, block-chain scanner and kernel-checked certificates |
| `experiments/emit_{data_module,orig_pipeline,check_pipeline}.py` | generators of the block-wise certificate pipeline |
| `Net/Main.lean`, `Net/Majority.lean`, `Net/Compare.lean` | witness networks and main theorems |
| `Net/Restrict.lean` | projection lemma |
| `Challenge.lean`, `Solution.lean`, `formalization.yaml`, `comparator.json` | statements and metadata |
| `Export.lean`, `gen_certs.py`, `cnf/`, `certs/` | CNF export and certificates |
| `train/` | training code, raw results (`results_*.csv`), figures |
| `assets/` | figures for this page |

</details>

## Author and credits

**Ivan Chupryna** is the author. The problem, the methods, the architecture, the SAT search and the
training experiments are his own work. AI (Claude, Anthropic) helped him with the Lean part: the
certificate checking and the proofs. The figures and the layout of this page were also made with
Claude's help.

Built on [Lean 4](https://lean-lang.org), [Mathlib](https://github.com/leanprover-community/mathlib4),
[CaDiCaL](https://github.com/arminbiere/cadical) and [PyTorch](https://pytorch.org).

## Citation

```bibtex
@misc{chupryna2026netslean,
  author = {Chupryna, Ivan},
  title  = {netslean: Proven-Minimal Threshold Networks and the Optimality Gap of Training},
  year   = {2026},
  url    = {https://github.com/jey4/proven-minimal-nets}
}
```
