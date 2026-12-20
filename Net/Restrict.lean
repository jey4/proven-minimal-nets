module
/-
The restriction (projection) lemma: a network of width `w` that computes `n`-bit parity, when
*restricted* to its first `m ≤ n` inputs (fixing the rest to `0`), still has width `w` and still
computes `m`-bit parity -- because `parity` restricted to inputs with the extra high bits all `0`
equals `parity` on the remaining bits exactly (no sign flip), and a hidden neuron's weighted sum
is unaffected by zeroing out some of its inputs regardless of their weight.

Consequence (`no_net_width_everywhere`): if NO width-`w` network computes `(w+1)`-bit parity (a
single, finite, SAT-checkable fact for each `w`), then no width-`w` network computes `n`-bit
parity for *any* `n ≥ w + 1` -- a width-`w` network for a larger `n` would restrict down to one
for `n = w + 1`, contradiction. This turns each of our existing finite "no small network computes
`k`-bit parity" facts (`no_net_le2_parity3`, `no_net_le3_parity4`, ...) into a genuine *infinite*
family: "width ≤ 2 never suffices for parity of any size ≥ 3", "width ≤ 3 never suffices for any
size ≥ 4", etc. It does **not** by itself give the general lower bound `w_min(parity, n) = n` for
*growing* width (that would need the single base fact "width `w` fails at `n = w + 1`" to hold for
*every* `w` uniformly, which remains an open, SAT-unverified-beyond-`n=6` conjecture) -- but it is
a genuine, unconditional strengthening of every base fact we *do* have.
-/
public import Net.Core
public import Net.CountBridge
public import Net.Main


@[expose] public section

namespace Net

/-- Restrict a neuron on `n` inputs to its first `m ≤ n` inputs: same weights, same threshold,
just a smaller "relevant range". -/
def Neuron.restrict {n m : Nat} (hm : m ≤ n) (nr : Neuron n) : Neuron m :=
  ⟨nr.w, fun i hi => nr.hw i (lt_of_lt_of_le hi hm), nr.theta⟩

/-- Restrict a network on `n` inputs to its first `m ≤ n` inputs: every hidden neuron is
restricted the same way, the output neuron (which only ever looks at the `w` hidden activations,
not at `n` directly) is untouched. -/
def Network.restrict {n w m : Nat} (hm : m ≤ n) (net : Network n w) : Network m w :=
  ⟨fun j => (net.hidden j).restrict hm, net.output⟩

/-- A restricted neuron, evaluated on any input that vanishes (is `false`) from index `m` on,
agrees with the original neuron on that same input: the extra terms `i ≥ m` contribute `0`
regardless of their weight, since the input there is `false`. -/
theorem Neuron.restrict_eval {n m : Nat} (hm : m ≤ n) (nr : Neuron n) (z : Nat → Bool)
    (hz : ∀ i, m ≤ i → z i = false) :
    (nr.restrict hm).eval z = nr.eval z := by
  unfold Neuron.eval Neuron.restrict
  rw [Finset.sum_subset
    (Finset.range_subset.mpr (fun i hi => Finset.mem_range.mpr (lt_of_lt_of_le hi hm)))
    (fun i _ hni => by
      simp only [Finset.mem_range, not_lt] at hni
      simp [hz i hni])]

/-- Same fact at the network level: output neuron is literally unchanged, so this follows from
`Neuron.restrict_eval` applied to each hidden neuron. -/
theorem Network.restrict_eval {n w m : Nat} (hm : m ≤ n) (net : Network n w) (z : Nat → Bool)
    (hz : ∀ i, m ≤ i → z i = false) :
    (net.restrict hm).eval z = net.eval z := by
  show Neuron.eval _ _ = Neuron.eval _ _
  unfold Network.restrict
  congr 1
  funext j
  exact Neuron.restrict_eval hm (net.hidden j) z hz

/-- `fromBits x` vanishes from bit `i` on whenever `x < 2 ^ i`: there's nothing left to set. -/
theorem fromBits_false_of_lt {x i : Nat} (hxi : x < 2 ^ i) : fromBits x i = false := by
  unfold fromBits
  simp [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.div_eq_of_lt hxi]

/-- `parity` doesn't see any bits above the ones that can actually be set: for `x < 2 ^ m` (so
bits `m, m+1, …` of `x` are all `0`), counting set bits among the first `n ≥ m` of them gives the
same count as among just the first `m`. -/
theorem parity_eq_of_lt {m n x : Nat} (hm : m ≤ n) (hx : x < 2 ^ m) :
    parity n x = parity m x := by
  unfold parity
  have hcount : (List.range n).countP (fun i => (x >>> i) &&& 1 = 1) =
      (List.range m).countP (fun i => (x >>> i) &&& 1 = 1) := by
    rw [countP_eq_sum_nat, countP_eq_sum_nat]
    exact (Finset.sum_subset
      (Finset.range_subset.mpr (fun i hi => Finset.mem_range.mpr (lt_of_lt_of_le hi hm)))
      (fun i _ hnim => by
        simp only [Finset.mem_range, not_lt] at hnim
        have hxi : x < 2 ^ i := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hnim)
        simp [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.div_eq_of_lt hxi])).symm
  rw [hcount]

/-- The key restriction fact: if `net` (on `n` inputs, width `w`) computes `n`-bit parity, then
`net` restricted to its first `m ≤ n` inputs computes `m`-bit parity -- still at width `w`. -/
theorem Network.restrict_computes_parity {n w m : Nat} (hm : m ≤ n) (net : Network n w)
    (hcomp : net.Computes (parity n)) : (net.restrict hm).Computes (parity m) := by
  intro x hx
  have hxn : x < 2 ^ n := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hm)
  have hz : ∀ i, m ≤ i → fromBits x i = false := fun i hi =>
    fromBits_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hi))
  rw [Network.restrict_eval hm net (fromBits x) hz, hcomp x hxn]
  exact parity_eq_of_lt hm hx

/-- **The projection theorem.** If no width-`w` network computes `(w+1)`-bit parity, then no
width-`w` network computes `n`-bit parity for *any* `n ≥ w + 1`: such a network would restrict
down to a width-`w` network computing `(w+1)`-bit parity, contradicting the hypothesis. This
reduces the whole two-parameter question "(does width `w` suffice for `n`-bit parity?)" to a
single diagonal check per `w` (`n = w + 1`, the tightest possible case), though it still takes a
*separate* base fact for each `w` to cover a growing lower bound -- it is not, by itself, the
general theorem `w_min(parity, n) = n` for every `n`. -/
theorem no_net_width_everywhere {w : Nat}
    (base : ∀ net : Network (w + 1) w, ¬ net.Computes (parity (w + 1))) :
    ∀ n, w + 1 ≤ n → ∀ net : Network n w, ¬ net.Computes (parity n) := by
  intro n hn net hcomp
  exact base (net.restrict hn) (net.restrict_computes_parity hn hcomp)

/-- Width `2` never suffices for parity of any size `≥ 3`, not just `n = 3`: a genuine
strengthening of `no_net_le2_parity3` from one `n` to every `n`, at no extra SAT cost. -/
theorem no_net2_parity_everywhere : ∀ n, 3 ≤ n → ∀ net : Network n 2, ¬ net.Computes (parity n) :=
  no_net_width_everywhere (fun net => no_net_le2_parity3 2 le_rfl net)

/-- Width `3` never suffices for parity of any size `≥ 4`, not just `n = 4, 5`: a genuine
strengthening of `no_net_le3_parity4` (and `no_net_le3_parity5`) from finitely many `n` to every
`n`, at no extra SAT cost. -/
theorem no_net3_parity_everywhere : ∀ n, 4 ≤ n → ∀ net : Network n 3, ¬ net.Computes (parity n) :=
  no_net_width_everywhere (fun net => no_net_le3_parity4 3 le_rfl net)

end Net
