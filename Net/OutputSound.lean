module
/-
Connects the output neuron's real weighted sum to the counter encoding, via the AND-gate
variables `U(j,x) = po(j) ∧ a(j,x)` and `V(j,x) = qo(j) ∧ a(j,x)`. Mirrors `HiddenSound.lean`,
but specializes `GenCount` to `vid 7`/`vid 8` over the full index list `range w` (every hidden
unit contributes, unconditionally — unlike the hidden case's active-input filter).
-/
public import Net.GenCount
public import Net.Idx
public import Net.Core


@[expose] public section

namespace Net

open Rup (Clause)

/-- The AND gate `andGateClauses u p a` (`u ↔ p ∧ a`) is sound whenever `τ u` is defined to be
exactly `τ p && τ a`. -/
theorem andGate_sat (τ : Nat → Bool) (u p a : Nat) (hu : τ u = (τ p && τ a)) :
    ∀ cl ∈ andGateClauses u p a, Rup.Sat τ cl := by
  intro cl hcl
  unfold andGateClauses at hcl
  unfold Rup.Sat
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl
  · by_cases hp : τ p
    · by_cases hau : τ u
      · exact ⟨pos p, by simp, by rw [litTrue_pos]; exact hp⟩
      · exact ⟨pos p, by simp, by rw [litTrue_pos]; exact hp⟩
    · refine ⟨nlit u, by simp, ?_⟩
      rw [litTrue_nlit, hu]
      revert hp; cases τ p <;> simp
  · by_cases ha : τ a
    · exact ⟨pos a, by simp, by rw [litTrue_pos]; exact ha⟩
    · refine ⟨nlit u, by simp, ?_⟩
      rw [litTrue_nlit, hu]
      revert ha; cases τ a <;> simp
  · by_cases hu' : τ u
    · exact ⟨pos u, by simp, by rw [litTrue_pos]; exact hu'⟩
    · by_cases hp : τ p
      · by_cases ha : τ a
        · exfalso; rw [hu, hp, ha] at hu'; simp at hu'
        · refine ⟨nlit a, by simp, ?_⟩
          rw [litTrue_nlit]; revert ha; cases τ a <;> simp
      · refine ⟨nlit p, by simp, ?_⟩
        rw [litTrue_nlit]; revert hp; cases τ p <;> simp

/-- The literal list `outputActivation` builds for the output neuron on input `x`. -/
def outLitsOf (w x : Nat) : List Nat :=
  litsOfKeys (fun j => vid 7 [j, x]) (fun j => vid 8 [j, x]) (List.range w)

theorem cnt_outLitsOf (τ : Nat → Bool) (w' : Nat → Int) (w x : Nat)
    (hU : ∀ j ∈ List.range w, τ (vid 7 [j, x]) = decide (w' j = 1))
    (hV : ∀ j ∈ List.range w, τ (vid 8 [j, x]) = decide (w' j = -1)) :
    ∀ i ≤ 2 * (List.range w).length,
      cnt τ (outLitsOf w x) i = genCount w' (List.range w) i :=
  cnt_litsOfKeys τ w' _ _ (List.range w) hU hV

/-- The real output sum, re-expressed as a sum over `j < w` of an "effective weight" that is
`+1`/`−1`/`0` according to whether hidden unit `j` is active and what the output weight on it
is — exactly what `U`/`V` compute. -/
theorem outSum_eq_range (outW : Nat → Int) (a : Nat → Bool) (w : Nat) :
    ∑ j ∈ Finset.range w, outW j * (if a j then (1 : Int) else 0) =
      ((List.range w).map (fun j => if a j then outW j else 0)).sum := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
    by_cases ha : a w <;> simp [ha]

end Net
