module
/-
`majority` turns out to need only width 1: it's a single linear threshold function by itself
(weights all `1`, threshold `⌊n/2⌋ + 1`), so a width-1 network -- one hidden neuron computing
`majority` directly, one output neuron that just passes it through -- already computes it. This
makes the "no network of width < w_min computes majority" direction trivial: a width-0 network
has no hidden neurons, so its output neuron sums over an empty range and is *literally
independent of its input* (not merely equal on all inputs, but syntactically the same empty
sum), but `majority n` is not constant for any `n ≥ 1` (it's `false` at `x = 0` and `true` at
`x = 2^n - 1`). No SAT certificate is needed for either direction.
-/
public import Net.Core
public import Net.Encode
public import Net.CountBridge


@[expose] public section

namespace Net

/-- Width-1 network: the single hidden neuron computes `majority n` directly (sum of all `n`
inputs, threshold `⌊n/2⌋ + 1`, i.e. "more than half the bits are set"); the output neuron is the
identity on it. -/
def majorityNet (n : Nat) : Network n 1 where
  hidden := fun _ => ⟨fun _ => 1, fun _ _ => Or.inr (Or.inr rfl), (n : Int) / 2 + 1⟩
  output := { w := fun _ => 1, hw := fun _ _ => Or.inr (Or.inr rfl), theta := 1 }

theorem majorityNet_computes (n : Nat) : (majorityNet n).Computes (majority n) := by
  intro x _
  show Network.eval _ _ = _
  unfold Network.eval majorityNet majority
  set popcount := (List.range n).countP (fun i => (x >>> i) &&& 1 = 1) with hpop
  have hSsum : ∑ i ∈ Finset.range n, (1 : Int) * (if fromBits x i then (1:Int) else 0) =
      (popcount : Int) := by
    simp only [one_mul]
    rw [hpop, countP_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [fromBits, Nat.testBit, Nat.and_one_is_mod]
  have hhidden : Neuron.eval (⟨fun _ => (1:Int), fun _ _ => Or.inr (Or.inr rfl),
      (n:Int)/2+1⟩ : Neuron n) (fromBits x) = decide (n/2+1 ≤ popcount) := by
    unfold Neuron.eval
    rw [hSsum]
    simp only [decide_eq_decide]
    omega
  show decide (1 ≤ ∑ _j ∈ Finset.range 1, (1:Int) *
      (if (⟨fun _ => (1:Int), fun _ _ => Or.inr (Or.inr rfl), (n:Int)/2+1⟩ : Neuron n).eval
          (fromBits x) then (1:Int) else 0)) = decide (2 * popcount > n)
  rw [hhidden]
  simp only [Finset.sum_range_one, one_mul]
  by_cases h : n / 2 + 1 ≤ popcount <;> simp [h] <;> omega

/-- A width-0 network's output doesn't depend on its input at all (its single output neuron
sums over an empty hidden layer), so it cannot compute `majority n` for `n ≥ 1` (which takes
both `true` and `false` values, at `x = 2^n - 1` and `x = 0` respectively). -/
theorem no_net_width0_majority (n : Nat) (hn : 1 ≤ n) :
    ∀ net : Network n 0, ¬ net.Computes (majority n) := by
  intro net hc
  have hpow : 0 < 2 ^ n := by positivity
  have h0 := hc 0 hpow
  have h1 := hc (2 ^ n - 1) (by omega)
  have hconst : net.eval (fromBits 0) = net.eval (fromBits (2 ^ n - 1)) := by
    show Neuron.eval _ _ = Neuron.eval _ _
    unfold Neuron.eval
    simp
  rw [hconst, h1] at h0
  have h0f : majority n 0 = false := by unfold majority; simp
  have h1t : majority n (2 ^ n - 1) = true := by
    unfold majority
    have hbit : ∀ i, (((2:Nat) ^ n - 1) >>> i) &&& 1 = 1 ↔ i < n := by
      intro i
      have ht := Nat.testBit_two_pow_sub_one n i
      have heq : (((2:Nat) ^ n - 1).testBit i) =
          decide ((((2:Nat) ^ n - 1) >>> i) &&& 1 = 1) := by
        simp [Nat.testBit, Nat.and_one_is_mod]
      rw [heq] at ht
      exact decide_eq_decide.mp ht
    have hcount : (List.range n).countP (fun i => (((2:Nat) ^ n - 1) >>> i) &&& 1 = 1) = n := by
      rw [List.countP_eq_length_filter, List.filter_eq_self.mpr, List.length_range]
      intro i hi
      exact decide_eq_true ((hbit i).mpr (List.mem_range.mp hi))
    simp only [gt_iff_lt, decide_eq_true_eq]
    omega
  rw [h0f, h1t] at h0
  exact absurd h0 (by decide)

/-- The minimal width for `majority n` (`n ≥ 1`) is exactly 1: some width-1 network computes it,
and no width-0 network does. -/
theorem majority_min_width_proof (n : Nat) (hn : 1 ≤ n) :
    (∃ net : Network n 1, net.Computes (majority n)) ∧
      ∀ net : Network n 0, ¬ net.Computes (majority n) :=
  ⟨⟨majorityNet n, majorityNet_computes n⟩, no_net_width0_majority n hn⟩

end Net
