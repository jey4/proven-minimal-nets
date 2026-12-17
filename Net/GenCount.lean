module
/-
Generic version of the "literal-list / counter" correspondence, parametrized by two abstract
key functions (`keyP`/`keyQ`) instead of hardcoded `vid` tags, and by an abstract index list
`active` instead of `activeList n x`. Instantiated twice: once for a hidden neuron's raw P/Q
variables over the active raw inputs (`HiddenSound.lean`), once for an output neuron's U/V
AND-gate outputs over all `j < w` (`OutputSound.lean`).
-/
public import Net.ActivationSound
public import Mathlib.Tactic.Omega
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum


@[expose] public section

namespace Net

open Rup (Clause)

theorem getD_append_right (l1 l2 : List Nat) (n : Nat) (h : l1.length ≤ n) :
    (l1 ++ l2).getD n 0 = l2.getD (n - l1.length) 0 := by
  induction l1 generalizing n with
  | nil => simp
  | cons a as ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons] at *
      rw [show n + 1 - (as.length + 1) = n - as.length from by omega]
      exact ih n (by omega)

/-- The "doubled" literal list: for each `i` in `active`, `[pos (keyP i), nlit (keyQ i)]`. -/
def litsOfKeys (keyP keyQ : Nat → Nat) (active : List Nat) : List Nat :=
  active.flatMap fun i => [pos (keyP i), nlit (keyQ i)]

theorem flatMap_take_length (f : Nat → List Nat) (hlen : ∀ i, (f i).length = 2) (l : List Nat)
    (k : Nat) (hk : k ≤ l.length) : ((l.take k).flatMap f).length = 2 * k := by
  induction l generalizing k with
  | nil => simp at hk; simp [hk]
  | cons a as ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]
      rw [ih k (by simp at hk; omega), hlen a]; ring

theorem litsOfKeys_split (keyP keyQ : Nat → Nat) (active : List Nat) (k : Nat)
    (hk : k < active.length) :
    litsOfKeys keyP keyQ active =
      (active.take k).flatMap (fun i => [pos (keyP i), nlit (keyQ i)]) ++
      (pos (keyP (active.getD k 0)) ::
       nlit (keyQ (active.getD k 0)) ::
       (active.drop (k + 1)).flatMap (fun i => [pos (keyP i), nlit (keyQ i)])) := by
  unfold litsOfKeys
  conv_lhs => rw [← List.take_append_drop k active, List.drop_eq_getElem_cons hk]
  have hget : active[k] = active.getD k 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  rw [hget, List.flatMap_append, List.flatMap_cons]
  rfl

theorem litsOfKeys_get_even (keyP keyQ : Nat → Nat) (active : List Nat) (k : Nat)
    (hk : k < active.length) :
    (litsOfKeys keyP keyQ active).getD (2 * k) 0 = pos (keyP (active.getD k 0)) := by
  have hlen := flatMap_take_length (fun i => [pos (keyP i), nlit (keyQ i)])
    (fun _ => rfl) active k hk.le
  rw [litsOfKeys_split keyP keyQ active k hk, getD_append_right _ _ (2 * k) (by rw [hlen]), hlen,
    show 2 * k - 2 * k = 0 from by omega]
  rfl

theorem litsOfKeys_get_odd (keyP keyQ : Nat → Nat) (active : List Nat) (k : Nat)
    (hk : k < active.length) :
    (litsOfKeys keyP keyQ active).getD (2 * k + 1) 0 = nlit (keyQ (active.getD k 0)) := by
  have hlen := flatMap_take_length (fun i => [pos (keyP i), nlit (keyQ i)])
    (fun _ => rfl) active k hk.le
  rw [litsOfKeys_split keyP keyQ active k hk,
    getD_append_right _ _ (2 * k + 1) (by rw [hlen]; omega), hlen,
    show 2 * k + 1 - 2 * k = 1 from by omega]
  rfl

/-- A pure `Nat` recursion counting true literals among the first `i` of
`litsOfKeys keyP keyQ active`, computed directly from an abstract "effective weight"
function `w` (no `τ` involved). -/
def genCount (w : Nat → Int) (active : List Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    genCount w active i +
      if i % 2 = 0 then (if w (active.getD (i / 2) 0) = 1 then 1 else 0)
      else (if w (active.getD (i / 2) 0) = -1 then 0 else 1)

theorem mem_getD_of_lt {active : List Nat} {k : Nat} (hk : k < active.length) :
    active.getD k 0 ∈ active := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  simp [List.getElem_mem]

theorem cnt_litsOfKeys (τ : Nat → Bool) (w : Nat → Int) (keyP keyQ : Nat → Nat)
    (active : List Nat)
    (hP : ∀ i ∈ active, τ (keyP i) = decide (w i = 1))
    (hQ : ∀ i ∈ active, τ (keyQ i) = decide (w i = -1)) :
    ∀ i ≤ 2 * active.length,
      cnt τ (litsOfKeys keyP keyQ active) i = genCount w active i := by
  intro i hi
  induction i with
  | zero => simp [cnt, genCount]
  | succ i ih =>
    rw [cnt_succ, ih (by omega), genCount]
    by_cases hpar : i % 2 = 0
    · have hk : i / 2 < active.length := by omega
      rw [show i = 2 * (i / 2) from by omega, litsOfKeys_get_even keyP keyQ active (i / 2) hk,
        if_pos (show (2 * (i / 2)) % 2 = 0 from by omega),
        show (2 * (i / 2)) / 2 = i / 2 from by omega]
      rw [litTrue_pos, hP _ (mem_getD_of_lt hk)]
      by_cases hw1 : w ((active).getD (i / 2) 0) = 1 <;> simp
    · have hk : i / 2 < active.length := by omega
      rw [show i = 2 * (i / 2) + 1 from by omega, litsOfKeys_get_odd keyP keyQ active (i / 2) hk,
        if_neg (show ¬ (2 * (i / 2) + 1) % 2 = 0 from by omega),
        show (2 * (i / 2) + 1) / 2 = i / 2 from by omega]
      rw [litTrue_nlit, hQ _ (mem_getD_of_lt hk)]
      by_cases hw1 : w ((active).getD (i / 2) 0) = -1 <;> simp

theorem genCount_step (w : Nat → Int) (active : List Nat) (k : Nat)
    (hw1 : w (active.getD k 0) = -1 ∨ w (active.getD k 0) = 0 ∨ w (active.getD k 0) = 1) :
    (genCount w active (2 * (k + 1)) : Int) =
      genCount w active (2 * k) + (w (active.getD k 0) + 1) := by
  have e : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
  rw [e, genCount, genCount]
  have e1 : (2 * k) % 2 = 0 := by omega
  have e2 : (2 * k) / 2 = k := by omega
  have e3 : (2 * k + 1) % 2 = 1 := by omega
  have e4 : (2 * k + 1) / 2 = k := by omega
  simp only [e1, e2, e3, e4, if_true]
  rcases hw1 with h | h | h <;> rw [h] <;> norm_num ; ring

theorem genCount_eq_take_sum (w : Nat → Int) (active : List Nat)
    (hw : ∀ i ∈ active, w i = -1 ∨ w i = 0 ∨ w i = 1) :
    ∀ k ≤ active.length,
      (genCount w active (2 * k) : Int) = ((active.take k).map w).sum + k := by
  intro k hk
  induction k with
  | zero => simp [genCount]
  | succ k ih =>
    have hk' : k ≤ active.length := by omega
    have hkmem : k < active.length := by omega
    have hmemk : active.getD k 0 ∈ active := mem_getD_of_lt hkmem
    rw [genCount_step w active k (hw _ hmemk), ih hk']
    have htake : active.take (k + 1) = active.take k ++ [active.getD k 0] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkmem]
      simp [List.take_add_one]
    rw [htake]
    push_cast
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    ring

theorem genCount_eq_sum (w : Nat → Int) (active : List Nat)
    (hw : ∀ i ∈ active, w i = -1 ∨ w i = 0 ∨ w i = 1) :
    (genCount w active (2 * active.length) : Int) = (active.map w).sum + active.length := by
  have := genCount_eq_take_sum w active hw active.length (le_refl _)
  simpa using this

end Net
