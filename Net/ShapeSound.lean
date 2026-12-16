module
/-
Direct (non-inductive) soundness facts for the "shape" clauses: the not-both-weight-bits
clauses, the ordinal-threshold monotonicity/base clauses (`hiddenShape`/`outputShape`), and the
"no active inputs" special case of `hiddenActivation`. Everything here is a one-line
consequence of `τ`'s intended meaning, no counting involved.
-/
public import Net.ActivationSound
public import Net.Core


@[expose] public section

namespace Net

open Rup (Clause)

theorem notBoth_sat (τ : Nat → Bool) (p q : Nat) (h : ¬ (τ p = true ∧ τ q = true)) :
    Rup.Sat τ [nlit p, nlit q] := by
  unfold Rup.Sat
  by_cases hp : τ p
  · refine ⟨nlit q, by simp, ?_⟩
    rw [litTrue_nlit]
    have : τ q = false := by by_contra hq; exact h ⟨hp, by simpa using hq⟩
    simp [this]
  · exact ⟨nlit p, by simp, by rw [litTrue_nlit]; simp [hp]⟩

theorem tmono_sat (τ : Nat → Bool) (T : Nat → Nat) (t : Nat)
    (hmono : τ (T (t + 1)) = true → τ (T t) = true) :
    Rup.Sat τ [nlit (T (t + 1)), pos (T t)] := by
  unfold Rup.Sat
  by_cases ht1 : τ (T (t + 1))
  · exact ⟨pos (T t), by simp, by rw [litTrue_pos]; exact hmono ht1⟩
  · exact ⟨nlit (T (t + 1)), by simp, by rw [litTrue_nlit]; simp [ht1]⟩

theorem tbase_sat (τ : Nat → Bool) (T0 : Nat) (hbase : τ T0 = true) :
    Rup.Sat τ [pos T0] :=
  ⟨pos T0, by simp, by rw [litTrue_pos]; exact hbase⟩

/-- `hiddenShape n j`'s clauses hold given: the weight bits are never both set (from `hw`), and
the ordinal-threshold family `T j t := decide (clampedTheta ≥ t - n)` is monotone decreasing and
based at `t = 0` (always true since `clampedTheta ≥ -n`). -/
theorem hiddenShape_sat (τ : Nat → Bool) (n j : Nat) (thetaVal : Int)
    (hPQ : ∀ i < n, ¬ (τ (vid 0 [j, i]) = true ∧ τ (vid 1 [j, i]) = true))
    (hT : ∀ t < 2 * n + 2, τ (vid 2 [j, t]) = decide ((t : Int) - n ≤ thetaVal))
    (hlo : -(n : Int) ≤ thetaVal) :
    ∀ cl ∈ hiddenShape n j, Rup.Sat τ cl := by
  intro cl hcl
  unfold hiddenShape at hcl
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hcl
  rcases hcl with (⟨i, hi, rfl⟩ | ⟨t, ht, rfl⟩) | rfl
  · exact notBoth_sat τ _ _ (hPQ i hi)
  · exact tmono_sat τ (fun t => vid 2 [j, t]) t (by
      intro h1
      rw [hT (t+1) (by omega)] at h1
      rw [hT t (by omega)]
      simp only [decide_eq_true_eq] at h1 ⊢
      omega)
  · exact tbase_sat τ _ (by rw [hT 0 (by omega)]; simp only [decide_eq_true_eq]; omega)

theorem outputShape_sat (τ : Nat → Bool) (w : Nat) (thetaVal : Int)
    (hPQ : ∀ j < w, ¬ (τ (vid 3 [j]) = true ∧ τ (vid 4 [j]) = true))
    (hT : ∀ t < 2 * w + 2, τ (vid 5 [t]) = decide ((t : Int) - w ≤ thetaVal))
    (hlo : -(w : Int) ≤ thetaVal) :
    ∀ cl ∈ outputShape w, Rup.Sat τ cl := by
  intro cl hcl
  unfold outputShape at hcl
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hcl
  rcases hcl with (⟨j, hj, rfl⟩ | ⟨t, ht, rfl⟩) | rfl
  · exact notBoth_sat τ _ _ (hPQ j hj)
  · exact tmono_sat τ (fun t => vid 5 [t]) t (by
      intro h1
      rw [hT (t+1) (by omega)] at h1
      rw [hT t (by omega)]
      simp only [decide_eq_true_eq] at h1 ⊢
      omega)
  · exact tbase_sat τ _ (by rw [hT 0 (by omega)]; simp only [decide_eq_true_eq]; omega)

/-- The "no active inputs" special case: `a ↔ ¬T(n+1)`, i.e. `a = decide (theta ≤ 0)` and
`T(n+1) = decide (1 ≤ theta)` — immediate from each other for integers. -/
theorem hiddenActivation_empty_sat (τ : Nat → Bool) (a Tn1 : Nat) (thetaVal : Int)
    (hA : τ a = decide (thetaVal ≤ 0)) (hT : τ Tn1 = decide ((1 : Int) ≤ thetaVal)) :
    ∀ cl ∈ ([[nlit a, nlit Tn1], [pos a, pos Tn1]] : List Clause), Rup.Sat τ cl := by
  intro cl hcl
  unfold Rup.Sat
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl
  · by_cases ht : τ Tn1
    · refine ⟨nlit a, by simp, ?_⟩
      rw [litTrue_nlit, hA]
      have := of_decide_eq_true (hT ▸ ht)
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
    · exact ⟨nlit Tn1, by simp, by rw [litTrue_nlit]; simp [ht]⟩
  · by_cases ha : τ a
    · exact ⟨pos a, by simp, by rw [litTrue_pos]; exact ha⟩
    · refine ⟨pos Tn1, by simp, ?_⟩
      rw [litTrue_pos, hT]
      have h2 : τ a = false := by revert ha; cases τ a <;> simp
      rw [h2] at hA
      have h1 : ¬ thetaVal ≤ 0 := decide_eq_false_iff_not.mp hA.symm
      simp only [decide_eq_true_eq]; omega

end Net
