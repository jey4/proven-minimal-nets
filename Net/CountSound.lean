module
/-
The one piece of real mathematical content behind the SAT encoding: the standard sequential
unary counter is sound. This is decoupled entirely from the network/`vid` machinery — it is a
pure fact about an arbitrary literal list and an assignment that is *already* known to compute
the right running counts at the wire positions.
-/
public import Net.Encode


@[expose] public section

namespace Net

open Rup (Clause)

theorem litTrue_pos (τ : Nat → Bool) (v : Nat) : Rup.litTrue τ (pos v) = τ v := by
  simp [Rup.litTrue, pos]

theorem litTrue_nlit (τ : Nat → Bool) (v : Nat) : Rup.litTrue τ (nlit v) = !τ v := by
  have h1 : (2 * v + 1) / 2 = v := by omega
  have h2 : (2 * v + 1) % 2 = 1 := by omega
  simp only [Rup.litTrue, nlit, h1, h2]
  cases τ v <;> rfl

theorem litTrue_trueLit (τ : Nat → Bool) (h : τ 0 = true) : Rup.litTrue τ trueLit = true := by
  simp [trueLit, litTrue_pos, h]

theorem litTrue_falseLit (τ : Nat → Bool) (h : τ 0 = true) : Rup.litTrue τ falseLit = false := by
  simp [falseLit, litTrue_nlit, h]

theorem litTrue_neg_pos (τ : Nat → Bool) (v : Nat) (h : τ v = true) :
    Rup.litTrue τ (Rup.neg (pos v)) = false := by
  rw [Rup.litTrue_neg, litTrue_pos, h]; rfl

theorem litTrue_neg_pos' (τ : Nat → Bool) (v : Nat) (h : ¬ τ v = true) :
    Rup.litTrue τ (Rup.neg (pos v)) = true := by
  rw [Rup.litTrue_neg, litTrue_pos]
  revert h; cases τ v <;> simp

theorem litTrue_neg_lit (τ : Nat → Bool) (l : Nat) (h : ¬ Rup.litTrue τ l = true) :
    Rup.litTrue τ (Rup.neg l) = true := by
  rw [Rup.litTrue_neg]; revert h; cases Rup.litTrue τ l <;> simp

/-- Number of true literals among the first `i` entries of `lits`, under `τ`. -/
def cnt (τ : Nat → Bool) (lits : List Nat) (i : Nat) : Nat :=
  ((List.range i).map (fun idx => Rup.litTrue τ (lits.getD idx 0))).countP (· = true)

theorem cnt_succ (τ : Nat → Bool) (lits : List Nat) (i : Nat) :
    cnt τ lits (i + 1) = cnt τ lits i + (if Rup.litTrue τ (lits.getD i 0) then 1 else 0) := by
  simp only [cnt, List.range_succ, List.map_append, List.countP_append, List.map_cons,
    List.map_nil, List.countP_cons, List.countP_nil]
  rcases h : Rup.litTrue τ (lits.getD i 0) with _ | _ <;> simp_all

theorem cnt_le (τ : Nat → Bool) (lits : List Nat) (i : Nat) : cnt τ lits i ≤ i := by
  unfold cnt
  calc _ ≤ (List.map (fun idx => Rup.litTrue τ (lits.getD idx 0)) (List.range i)).length :=
        List.countP_le_length
    _ = (List.range i).length := List.length_map _
    _ = i := List.length_range

/-- Given `τ 0 = true` (the global "true" sentinel) and that `τ` already computes the right
running counts at every wire position, every clause of `countClauses lits wire` holds. -/
theorem count_sat (lits : List Nat) (τ : Nat → Bool) (wire : Nat → Nat → Nat) (h0 : τ 0 = true)
    (hwire : ∀ i, 1 ≤ i → i ≤ lits.length → ∀ c, 1 ≤ c → c ≤ i →
      τ (wire i c) = decide (c ≤ cnt τ lits i)) :
    ∀ cl ∈ countClauses lits wire, Rup.Sat τ cl := by
  intro cl hcl
  simp only [countClauses, List.mem_flatMap, List.mem_range, Nat.add_sub_cancel] at hcl
  obtain ⟨idx, hidx, cidx, hcidx, hcl⟩ := hcl
  have hi1 : 1 ≤ idx + 1 := by omega
  have hile : idx + 1 ≤ lits.length := by omega
  have hc1 : 1 ≤ cidx + 1 := by omega
  have hci : cidx + 1 ≤ idx + 1 := by omega
  have hstep := cnt_succ τ lits idx
  have hwi := hwire (idx + 1) hi1 hile (cidx + 1) hc1 hci
  have hcntle := cnt_le τ lits idx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  unfold Rup.Sat
  rcases hcl with rfl | rfl | rfl | rfl
  · -- [¬old, r]
    by_cases hc1' : cidx + 1 ≤ idx
    · have hwi' := hwire idx (by omega) (by omega) (cidx + 1) hc1 hc1'
      by_cases hv : τ (wire idx (cidx + 1))
      · refine ⟨pos (wire (idx + 1) (cidx + 1)), by simp, ?_⟩
        rw [litTrue_pos, hwi]
        rw [hwi'] at hv
        have : cidx + 1 ≤ cnt τ lits idx := of_decide_eq_true hv
        simp only [decide_eq_true_eq]; omega
      · refine ⟨Rup.neg (pos (wire idx (cidx + 1))), by simp [hc1'], ?_⟩
        exact litTrue_neg_pos' τ _ hv
    · have hceq : cidx + 1 = idx + 1 := by omega
      refine ⟨Rup.neg (if cidx + 1 ≤ idx then pos (wire idx (cidx + 1)) else falseLit),
        by simp, ?_⟩
      rw [if_neg hc1']
      exact litTrue_neg_lit τ _ (by simp [litTrue_falseLit τ h0])
  · -- [¬pr, ¬l, r]
    by_cases hc2 : 2 ≤ cidx + 1
    · have hwi' := hwire idx (by omega) (by omega) cidx (by omega) (by omega)
      by_cases hl' : Rup.litTrue τ (lits.getD idx 0)
      · by_cases hpr : τ (wire idx cidx)
        · refine ⟨pos (wire (idx + 1) (cidx + 1)), by simp, ?_⟩
          rw [litTrue_pos, hwi]
          rw [hwi'] at hpr
          have h1 : cidx ≤ cnt τ lits idx := of_decide_eq_true hpr
          simp only [decide_eq_true_eq]
          rw [hstep, hl']; simp; omega
        · refine ⟨Rup.neg (pos (wire idx cidx)), by simp [hc2], ?_⟩
          exact litTrue_neg_pos' τ _ hpr
      · refine ⟨Rup.neg (lits.getD idx 0), by simp, ?_⟩
        exact litTrue_neg_lit τ _ hl'
    · have hceq : cidx + 1 = 1 := by omega
      by_cases hl' : Rup.litTrue τ (lits.getD idx 0)
      · refine ⟨pos (wire (idx + 1) (cidx + 1)), by simp, ?_⟩
        rw [litTrue_pos, hwi]
        simp only [decide_eq_true_eq]
        rw [hstep, hl']; simp; omega
      · refine ⟨Rup.neg (lits.getD idx 0), by simp, ?_⟩
        exact litTrue_neg_lit τ _ hl'
  · -- [¬r, old, pr]
    by_cases hv : τ (wire (idx + 1) (cidx + 1))
    · have hcc : cidx + 1 ≤ cnt τ lits (idx + 1) := of_decide_eq_true (hwi ▸ hv)
      rw [hstep] at hcc
      by_cases hbs : Rup.litTrue τ (lits.getD idx 0)
      · simp only [hbs, if_true] at hcc
        by_cases hcntc : cidx + 1 ≤ cnt τ lits idx
        · have hc1' : cidx + 1 ≤ idx := Nat.le_trans hcntc (cnt_le τ lits idx)
          have hwi' := hwire idx (by omega) (by omega) (cidx + 1) hc1 hc1'
          refine ⟨pos (wire idx (cidx + 1)), by simp [hc1'], ?_⟩
          rw [litTrue_pos, hwi']; simpa using hcntc
        · have hceq : cnt τ lits idx = cidx := by omega
          by_cases hc2 : 2 ≤ cidx + 1
          · have hc1' : cidx ≤ idx := by have := cnt_le τ lits idx; omega
            have hwi' := hwire idx (by omega) (by omega) cidx (by omega) hc1'
            refine ⟨pos (wire idx cidx), by simp [hc2], ?_⟩
            rw [litTrue_pos, hwi']; simp [hceq]
          · refine ⟨trueLit, by simp [hc2], litTrue_trueLit τ h0⟩
      · simp only [hbs] at hcc
        have hc1' : cidx + 1 ≤ idx := Nat.le_trans hcc (cnt_le τ lits idx)
        have hwi' := hwire idx (by omega) (by omega) (cidx + 1) hc1 hc1'
        refine ⟨pos (wire idx (cidx + 1)), by simp [hc1'], ?_⟩
        rw [litTrue_pos, hwi']; simpa using hcc
    · refine ⟨Rup.neg (pos (wire (idx + 1) (cidx + 1))), by simp, ?_⟩
      exact litTrue_neg_pos' τ _ hv
  · -- [¬r, old, l]
    by_cases hv : τ (wire (idx + 1) (cidx + 1))
    · have hcc : cidx + 1 ≤ cnt τ lits (idx + 1) := of_decide_eq_true (hwi ▸ hv)
      rw [hstep] at hcc
      by_cases hbs : Rup.litTrue τ (lits.getD idx 0)
      · exact ⟨lits.getD idx 0, by simp, hbs⟩
      · have hc1' : cidx + 1 ≤ idx := by simp_all; omega
        have hwi' := hwire idx (by omega) (by omega) (cidx + 1) hc1 hc1'
        refine ⟨pos (wire idx (cidx + 1)), by simp [hc1'], ?_⟩
        rw [litTrue_pos, hwi']
        simp_all
    · refine ⟨Rup.neg (pos (wire (idx + 1) (cidx + 1))), by simp, ?_⟩
      exact litTrue_neg_pos' τ _ hv

end Net
