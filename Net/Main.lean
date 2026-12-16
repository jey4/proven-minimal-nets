module
/-
The final assembly: combines the SAT-certified `Unsat` facts (`Net.Certs`, kernel-checked) with
the soundness theorem (`Net.Sound.encode_sat`) to get genuine "no small network computes parity
n" theorems, together with a padding lemma extending a width-minimality result down to every
smaller width, and an explicit width-`n` network (`parityNet`) witnessing that this lower bound
is tight: combined, `parityNn_min_width` below states both halves of "the minimal width for
n-bit parity is exactly n" (for n = 3, 4; for n = 5 only "≥ 4, ≤ 5" until `5_4` is checked).

Eight of the nine certificates are kernel-checked in `Net/Certs.lean` (see its module doc for
status on the ninth, `5_4`). Combined with the padding lemma below, this gives: no network of
width ≤ 2 computes 3-bit parity, none of width ≤ 3 computes 4-bit parity, and none of width ≤ 3
computes 5-bit parity (5_4, which would push this to ≤ 4, is not yet kernel-checked here) --
all fully kernel-checked, no `sorry`, only the standard `[propext, Classical.choice, Quot.sound]`
axioms.
-/
public import Net.Certs
public import Net.Core
public import Net.Sound
public import Net.CountBridge


@[expose] public section

namespace Net

/-- Extend a network of width `w'` to one of width `w ≥ w'` by padding with `w - w'` inert
hidden neurons (zero weights, so they can't affect the output) and giving the output neuron
weight `0` on every padding index. The padded network computes the same function. -/
def padNet {n w w' : Nat} (net : Network n w') (_h : w' ≤ w) : Network n w where
  hidden := fun j => if j < w' then net.hidden j else ⟨fun _ => 0, fun i _ => Or.inr (Or.inl rfl), 0⟩
  output :=
    { w := fun j => if j < w' then net.output.w j else 0
      hw := by
        intro i _
        by_cases hi : i < w'
        · simpa [hi] using net.output.hw i hi
        · simp [hi]
      theta := net.output.theta }

theorem padNet_eval {n w w' : Nat} (net : Network n w') (h : w' ≤ w) (x : Nat → Bool) :
    (padNet net h).eval x = net.eval x := by
  show Neuron.eval _ _ = Neuron.eval _ _
  unfold Neuron.eval padNet
  congr 1
  rw [← Finset.sum_subset
    (Finset.range_subset.mpr (fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le hx h)))
    (fun i _ hni => by
      simp only [Finset.mem_range, not_lt] at hni
      simp [Nat.not_lt.mpr hni])]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  simp [hi]

theorem padNet_computes {n w w' : Nat} (net : Network n w') (h : w' ≤ w) (f : Nat → Bool)
    (hc : net.Computes f) : (padNet net h).Computes f := by
  intro x hx
  rw [padNet_eval]
  exact hc x hx

/-- If no width-`w` network computes `parity n` (`Unsat (n, w)`, a SAT-certified fact), then no
network of *any* width `≤ w` computes it either: padding a smaller network up to width `w` would
give a width-`w` network computing `parity n`, contradicting `Unsat`. -/
theorem no_net_le_width {n w : Nat} (h : Unsat (n, w)) (hn : n ≤ 8) (hw : w ≤ 8) :
    ∀ w' ≤ w, ∀ net : Network n w', ¬ net.Computes (parity n) := by
  intro w' hw' net hc
  have hc2 : (padNet net hw').Computes (parity n) := padNet_computes net hw' (parity n) hc
  have hsat := encode_sat (padNet net hw') hn hw (parity n) hc2
  exact h (τOf (padNet net hw')) hsat

/-- No network of width ≤ 2 computes 3-bit parity. -/
theorem no_net_le2_parity3 : ∀ w' ≤ 2, ∀ net : Network 3 w', ¬ net.Computes (parity 3) :=
  no_net_le_width c3_2.unsat (by norm_num) (by norm_num)

/-- No network of width ≤ 3 computes 4-bit parity. -/
theorem no_net_le3_parity4 : ∀ w' ≤ 3, ∀ net : Network 4 w', ¬ net.Computes (parity 4) :=
  no_net_le_width c4_3.unsat (by norm_num) (by norm_num)

/-- No network of width ≤ 3 computes 5-bit parity. Once `5_4` is kernel-checked (see
`Net/Certs.lean`), replacing `c5_3.unsat` with `c5_4.unsat` here (and `3` with `4` throughout)
extends this to width ≤ 4, the full SAT-certified bound for n = 5. -/
theorem no_net_le3_parity5 : ∀ w' ≤ 3, ∀ net : Network 5 w', ¬ net.Computes (parity 5) :=
  no_net_le_width c5_3.unsat (by norm_num) (by norm_num)

/-! ### Existence: an explicit width-`n` network computing `n`-bit parity, for every `n`

The lower bounds above only say that no *small* network computes parity. To claim that the
*minimal* width equals `n` we also need a width-`n` network that actually does compute it, for
every `n` -- not just the `n = 3, 4, 5` the SAT certificates cover. The construction: hidden
neuron `k` (for `k = 0, …, n-1`) fires exactly when at least `k+1` of the `n` input bits are `1`;
the output neuron takes the alternating sum `+1, -1, +1, …` of the hidden activations with
threshold `1`. If `s` input bits are set, hidden neurons `0, …, s-1` fire and the rest don't, so
the output computes `decide (1 ≤ ∑_{i<s} (-1)^i)`, which is `1` exactly when `s` is odd -- i.e.
exactly `parity n`. The proof bridges `Network.eval`'s `Finset.sum` with `parity`'s
`List.countP` via `Net.CountBridge.countP_eq_sum`, then an alternating-sum lemma (`altSum_eq`,
proved by induction). -/

/-- Width-`n` network: hidden neuron `k` fires when at least `k+1` of the `n` inputs are set;
output neuron sums hidden activations with alternating `±1` weights and threshold `1`. -/
def parityNet (n : Nat) : Network n n where
  hidden := fun k => ⟨fun _ => 1, fun _ _ => Or.inr (Or.inr rfl), (k : Int) + 1⟩
  output :=
    { w := fun j => if j % 2 = 0 then 1 else -1
      hw := fun j _ => by by_cases h : j % 2 = 0 <;> simp [h]
      theta := 1 }

/-- `∑_{i<k} (-1)^i` (as a `±1`-valued alternating sum) is `0` when `k` is even and `1` when `k`
is odd. -/
theorem altSum_eq (k : Nat) :
    ∑ i ∈ Finset.range k, (if i % 2 = 0 then (1:Int) else -1) = if k % 2 = 0 then 0 else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk] <;> omega

/-- `parityNet n` computes `parity n`, for *every* `n`. -/
theorem parityNet_computes (n : Nat) : (parityNet n).Computes (parity n) := by
  intro x _
  show Network.eval _ _ = _
  unfold Network.eval Neuron.eval parityNet
  set popcount := (List.range n).countP (fun i => (x >>> i) &&& 1 = 1) with hpop
  have hSsum : ∑ i ∈ Finset.range n, (1 : Int) * (if fromBits x i then (1:Int) else 0) =
      (popcount : Int) := by
    simp only [one_mul]
    rw [hpop, countP_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [fromBits, Nat.testBit, Nat.and_one_is_mod]
  have hhidden : ∀ k : Nat, Neuron.eval (⟨fun _ => (1:Int), fun _ _ => Or.inr (Or.inr rfl),
      (k : Int) + 1⟩ : Neuron n) (fromBits x) = decide (k < popcount) := by
    intro k
    unfold Neuron.eval
    rw [hSsum]
    simp only [decide_eq_decide]
    omega
  have hpople : popcount ≤ n := by
    rw [hpop]
    simpa using (List.countP_le_length (p := fun i => (x >>> i) &&& 1 = 1) (l := List.range n))
  show decide (1 ≤ ∑ j ∈ Finset.range n,
      (if j % 2 = 0 then (1:Int) else -1) *
        (if (⟨fun _ => (1:Int), fun _ _ => Or.inr (Or.inr rfl), ((j:Int)) + 1⟩ : Neuron n).eval
            (fromBits x) then (1:Int) else 0)) = _
  simp only [hhidden]
  have hrw : ∑ j ∈ Finset.range n,
      (if j % 2 = 0 then (1:Int) else -1) * (if decide (j < popcount) then (1:Int) else 0) =
      ∑ j ∈ Finset.range n, (if j < popcount then (if j % 2 = 0 then (1:Int) else -1) else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j < popcount <;> simp [hj]
  rw [hrw, ← Finset.sum_subset
      (Finset.range_subset.mpr (fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le hx hpople)))
      (fun i _ hni => by
        simp only [Finset.mem_range, not_lt] at hni
        simp [Nat.not_lt.mpr hni])]
  have hfin : (∑ j ∈ Finset.range popcount,
      (if j < popcount then (if j % 2 = 0 then (1:Int) else -1) else 0)) =
      ∑ j ∈ Finset.range popcount, (if j % 2 = 0 then (1:Int) else -1) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Finset.mem_range.mp hj]
  rw [hfin, altSum_eq]
  unfold parity
  rw [← hpop]
  by_cases h : popcount % 2 = 0 <;> simp [h] ; omega

/-- The minimal width for 3-bit parity is exactly 3: some width-3 network computes it, and no
network of width ≤ 2 does. -/
theorem parity3_min_width_proof :
    (∃ net : Network 3 3, net.Computes (parity 3)) ∧
      ∀ w' ≤ 2, ∀ net : Network 3 w', ¬ net.Computes (parity 3) :=
  ⟨⟨parityNet 3, parityNet_computes 3⟩, no_net_le2_parity3⟩

/-- The minimal width for 4-bit parity is exactly 4: some width-4 network computes it, and no
network of width ≤ 3 does. -/
theorem parity4_min_width_proof :
    (∃ net : Network 4 4, net.Computes (parity 4)) ∧
      ∀ w' ≤ 3, ∀ net : Network 4 w', ¬ net.Computes (parity 4) :=
  ⟨⟨parityNet 4, parityNet_computes 4⟩, no_net_le3_parity4⟩

/-- For 5-bit parity: some width-5 network computes it, and no network of width ≤ 3 does, so the
minimal width is 4 or 5. Kernel-checking certificate `5_4` (see `Net/Certs.lean`) and replacing
`no_net_le3_parity5` with its width-≤4 analogue here would pin this down to exactly 4. -/
theorem parity5_width_bounds_proof :
    (∃ net : Network 5 5, net.Computes (parity 5)) ∧
      ∀ w' ≤ 3, ∀ net : Network 5 w', ¬ net.Computes (parity 5) :=
  ⟨⟨parityNet 5, parityNet_computes 5⟩, no_net_le3_parity5⟩

end Net
