module
/-
Focused formalization of the 4-bit unsigned comparator lower bound.
This module intentionally imports only the width-3 LRAT certificate needed for the
lower bound: padding embeds every narrower network into width 3, so separate
UNSAT certificates for widths 1 and 2 are mathematically redundant.
-/
public import Net.Core
public import Net.CertsLoader
public import Net.Encode
public import Net.Sound
public import Net.Certs.Tgt2_8_3_Assemble

@[expose] public section

namespace Net.Compare8

open Net

/-- Pad a narrower network with zero-weight hidden neurons. -/
def padNet {n w w' : Nat} (net : Network n w') (_h : w' ≤ w) : Network n w where
  hidden := fun j => if j < w' then net.hidden j else
    ⟨fun _ => 0, fun _ _ => Or.inr (Or.inl rfl), 0⟩
  output :=
    { w := fun j => if j < w' then net.output.w j else 0
      hw := by
        intro i _
        by_cases hi : i < w'
        · simpa [hi] using net.output.hw i hi
        · simp [hi]
      theta := net.output.theta }

theorem padNet_eval {n w w' : Nat} (net : Network n w') (h : w' ≤ w)
    (x : Nat → Bool) : (padNet net h).eval x = net.eval x := by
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

theorem padNet_computes {n w w' : Nat} (net : Network n w') (h : w' ≤ w)
    (f : Nat → Bool) (hc : net.Computes f) :
    (padNet net h).Computes f := by
  intro x hx
  rw [padNet_eval]
  exact hc x hx

/-- A certificate for exact width w excludes every width at most w, by zero-padding. -/
theorem no_net_le_width_for {n w : Nat} (f : Nat → Nat → Bool)
    (h : UnsatFor f (n, w)) (hn : n ≤ 8) (hw : w ≤ 8) :
    ∀ w' ≤ w, ∀ net : Network n w', ¬ net.Computes (f n) := by
  intro w' hw' net hc
  have hc2 : (padNet net hw').Computes (f n) := padNet_computes net hw' (f n) hc
  have hsat := encode_sat (padNet net hw') hn hw (f n) hc2
  exact h (τOf (padNet net hw')) hsat

/-- Explicit width-4 network for strict unsigned comparison of two 4-bit operands.
Weights decoded from the SAT model and verified independently over all 256
inputs in Python (experiments/verify_gt4_witness.py, zero mismatches). -/
def gt2Net8_4 : Network 8 4 where
  hidden := fun j =>
    if j = 0 then
      ⟨fun i => if i = 0 then -1 else if i = 1 then 1 else if i = 2 then -1
          else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then -1
          else if i = 6 then 1 else -1,
        by decide, 2⟩
    else if j = 1 then
      ⟨fun i => if i = 3 then -1 else if i = 4 then -1 else if i = 5 then -1
          else if i = 6 then -1 else 1,
        by decide, 1⟩
    else if j = 2 then
      ⟨fun i => if i = 3 then -1 else if i = 6 then 1 else if i = 7 then 1 else 0,
        by decide, 1⟩
    else
      ⟨fun i => if i = 2 then 1 else if i = 3 then 1 else if i = 7 then -1 else 0,
        by decide, 1⟩
  output := ⟨fun j => if j = 2 then -1 else 1, by decide, 1⟩

theorem gt2Net8_4_computes :
    gt2Net8_4.Computes (fun x => gt2 4 x) := by
  unfold Network.Computes
  decide

theorem no_net_le3_gt2_8 :
    ∀ w' ≤ 3, ∀ net : Network 8 w', ¬ net.Computes (fun x => gt2 4 x) :=
  no_net_le_width_for (fun n x => gt2 (n / 2) x) cgt2_8_3.unsat
    (by norm_num) (by norm_num)

/-- Kernel-checked exact width-minimality statement for 4-bit unsigned comparison. -/
theorem gt2_8_min_width_proof :
    (∃ net : Network 8 4, net.Computes (fun x => gt2 4 x)) ∧
      ∀ w' ≤ 3, ∀ net : Network 8 w', ¬ net.Computes (fun x => gt2 4 x) :=
  ⟨⟨gt2Net8_4, gt2Net8_4_computes⟩, no_net_le3_gt2_8⟩

end Net.Compare8
