module
/-
Connects a hidden neuron's *real* weighted sum (`Neuron.eval`, Mathlib `Finset.sum`) to the
*counter*-based quantity (`cnt`) that `activation_sat` talks about, by specializing `GenCount`'s
generic literal-list correspondence to the `p(j,i)`/`q(j,i)` variable family over the active
raw inputs.
-/
public import Net.GenCount
public import Net.Idx
public import Net.Core


@[expose] public section

namespace Net

open Rup (Clause)

/-- The raw-input indices that are "on" in `x`, exactly as `hiddenActivation` filters them. -/
def activeList (n x : Nat) : List Nat := (List.range n).filter fun i => (x >>> i) &&& 1 = 1

theorem mem_activeList {n x i : Nat} : i ∈ activeList n x ↔ i < n ∧ (x >>> i) &&& 1 = 1 := by
  unfold activeList
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]

/-- The literal list `hiddenActivation` builds for neuron `j` on input `x` (when nonempty). -/
def litsOf (j x n : Nat) : List Nat :=
  litsOfKeys (fun i => vid 0 [j, i]) (fun i => vid 1 [j, i]) (activeList n x)

theorem cnt_litsOf (τ : Nat → Bool) (w : Nat → Int) (j x n : Nat)
    (hP : ∀ i ∈ activeList n x, τ (vid 0 [j, i]) = decide (w i = 1))
    (hQ : ∀ i ∈ activeList n x, τ (vid 1 [j, i]) = decide (w i = -1)) :
    ∀ i ≤ 2 * (activeList n x).length,
      cnt τ (litsOf j x n) i = genCount w (activeList n x) i :=
  cnt_litsOfKeys τ w _ _ (activeList n x) hP hQ

/-- The real weighted sum (`Neuron.eval`'s inner `Finset.sum`), re-expressed over just the
active inputs. -/
theorem sum_eq_active (w : Nat → Int) (n x : Nat) :
    ∑ i ∈ Finset.range n, w i * (if (fromBits x) i then (1 : Int) else 0) =
      ((activeList n x).map w).sum := by
  induction n with
  | zero => simp [activeList]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold activeList
    rw [List.range_succ, List.filter_append]
    by_cases hb : (x >>> n) &&& 1 = 1
    · simp only [hb, List.filter_cons, List.filter_nil, decide_true, if_true,
        List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, fromBits]
      ring
    · simp only [hb, List.filter_cons, List.filter_nil, decide_false, if_false,
        List.map_append, List.sum_append, List.map_nil, List.sum_nil, fromBits,
        Bool.false_eq_true]
      ring

theorem hiddenCount_eq_sum (w : Nat → Int) (active : List Nat)
    (hw : ∀ i ∈ active, w i = -1 ∨ w i = 0 ∨ w i = 1) :
    (genCount w active (2 * active.length) : Int) = (active.map w).sum + active.length :=
  genCount_eq_sum w active hw

end Net
