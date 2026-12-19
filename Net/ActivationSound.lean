module
/-
Soundness of the activation encoding, built on top of `count_sat`. Again fully decoupled from
`vid`/the network: a pure fact about a literal list, a threshold variable family, and an
assignment that already computes the right counts, ordinal threshold bits and activation bit.
-/
public import Net.CountSound


@[expose] public section

namespace Net

open Rup (Clause)

theorem geLit_eq (τ : Nat → Bool) (lits : List Nat) (wire : Nat → Nat → Nat) (h0 : τ 0 = true)
    (hwire : ∀ i, 1 ≤ i → i ≤ lits.length → ∀ c, 1 ≤ c → c ≤ i →
      τ (wire i c) = decide (c ≤ cnt τ lits i))
    (s : Int) :
    Rup.litTrue τ (geLit (wire lits.length) lits.length s) =
      decide (s ≤ (cnt τ lits lits.length : Int)) := by
  unfold geLit
  have hle := cnt_le τ lits lits.length
  by_cases h1 : s ≤ 0
  · rw [if_pos h1, litTrue_trueLit τ h0, eq_comm, decide_eq_true_eq]
    omega
  · rw [if_neg h1]
    by_cases h2 : (lits.length : Int) < s
    · rw [if_pos h2, litTrue_falseLit τ h0, eq_comm, decide_eq_false_iff_not]
      omega
    · rw [if_neg h2, litTrue_pos]
      have hsnn : 0 ≤ s := by omega
      have hwi := hwire lits.length (by omega) (Nat.le_refl _) s.toNat (by omega) (by omega)
      rw [hwi, decide_eq_decide]
      omega

/-- Given `τ` already computing the right counts (`hwire`), the right ordinal-threshold bits
for `thetaVal` clamped to `[-k, k+1]` (`hTheta`), and the right activation bit for
`thetaVal ≤ count(lits) - Nactive` (`hAct`), every clause of `activationClauses` holds. -/
theorem activation_sat (lits : List Nat) (k : Nat) (thetaAt : Nat → Nat) (act : Nat)
    (wire : Nat → Nat → Nat) (τ : Nat → Bool) (h0 : τ 0 = true) (thetaVal : Int)
    (hwire : ∀ i, 1 ≤ i → i ≤ lits.length → ∀ c, 1 ≤ c → c ≤ i →
      τ (wire i c) = decide (c ≤ cnt τ lits i))
    (hTheta : ∀ tt < 2 * k + 2, τ (thetaAt tt) = decide ((tt : Int) - k ≤ thetaVal))
    (hAct : τ act = decide (thetaVal ≤ (cnt τ lits lits.length : Int) - (lits.length / 2 : Nat)))
    (hNtot : lits.length ≤ 2 * k) :
    ∀ cl ∈ activationClauses lits k thetaAt act wire, Rup.Sat τ cl := by
  have hle := cnt_le τ lits lits.length
  intro cl hcl
  simp only [activationClauses, List.mem_append, List.mem_flatMap, List.mem_range] at hcl
  rcases hcl with (hcl | ⟨tt, htt, hcl⟩) | ⟨tt, htt, hcl⟩
  · exact count_sat lits τ wire h0 hwire cl hcl
  · simp only [List.mem_singleton] at hcl
    subst hcl
    have hge := geLit_eq τ lits wire h0 hwire ((tt : Int) - k + (lits.length / 2 : Nat))
    unfold Rup.Sat
    by_cases ha : τ act
    · by_cases hth : τ (thetaAt tt)
      · refine ⟨geLit (wire lits.length) lits.length ((tt : Int) - k + (lits.length / 2 : Nat)),
          by simp, ?_⟩
        rw [hge]
        have h1 := of_decide_eq_true (hAct ▸ ha)
        have h2 := of_decide_eq_true (hTheta tt htt ▸ hth)
        simp only [decide_eq_true_eq]; omega
      · refine ⟨nlit (thetaAt tt), by simp, ?_⟩
        rw [litTrue_nlit]; revert hth; cases τ (thetaAt tt) <;> simp
    · refine ⟨nlit act, by simp, ?_⟩
      rw [litTrue_nlit]; revert ha; cases τ act <;> simp
  · have hge := geLit_eq τ lits wire h0 hwire ((tt : Int) - k + (lits.length / 2 : Nat))
    unfold Rup.Sat
    by_cases hbound : tt + 1 ≤ 2 * k + 1
    · rw [if_pos hbound] at hcl
      simp only [List.mem_singleton] at hcl
      subst hcl
      by_cases ha : τ act
      · exact ⟨pos act, by simp, by rw [litTrue_pos]; exact ha⟩
      · by_cases hg : Rup.litTrue τ (geLit (wire lits.length) lits.length
            ((tt : Int) - k + (lits.length / 2 : Nat)))
        · refine ⟨pos (thetaAt (tt + 1)), by simp, ?_⟩
          rw [litTrue_pos]
          have h1 := (of_decide_eq_true (hge ▸ hg))
          have h2 : ¬ thetaVal ≤ (cnt τ lits lits.length : Int) - (lits.length / 2 : Nat) :=
            fun h => ha (hAct ▸ decide_eq_true h)
          have h3 : tt + 1 < 2 * k + 2 := by omega
          rw [hTheta (tt + 1) h3]; simp only [decide_eq_true_eq]; omega
        · exact ⟨Rup.neg (geLit (wire lits.length) lits.length
            ((tt : Int) - k + (lits.length / 2 : Nat))), by simp, litTrue_neg_lit τ _ hg⟩
    · rw [if_neg hbound] at hcl
      simp only [List.mem_singleton] at hcl
      subst hcl
      by_cases ha : τ act
      · exact ⟨pos act, by simp, by rw [litTrue_pos]; exact ha⟩
      · by_cases hg : Rup.litTrue τ (geLit (wire lits.length) lits.length
            ((tt : Int) - k + (lits.length / 2 : Nat)))
        · exfalso
          have h1 := (of_decide_eq_true (hge ▸ hg))
          have h2 : ¬ thetaVal ≤ (cnt τ lits lits.length : Int) - (lits.length / 2 : Nat) :=
            fun h => ha (hAct ▸ decide_eq_true h)
          have h3 : (lits.length : Int) ≤ 2 * (k : Int) := by exact_mod_cast hNtot
          omega
        · exact ⟨Rup.neg (geLit (wire lits.length) lits.length
            ((tt : Int) - k + (lits.length / 2 : Nat))), by simp, litTrue_neg_lit τ _ hg⟩

end Net
