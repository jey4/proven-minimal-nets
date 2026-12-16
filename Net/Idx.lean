module
/-
The 12 SAT-variable families as one sum type, with its key function `keyOf` (via `vid`) and a
single global injectivity lemma on bounded indices. This is the one place that touches `vid`
directly; everywhere else (`Sound.lean`) only uses `keyOf_inj` + `lookup_map_eq`.
-/
public import Net.Encode


@[expose] public section

namespace Net

inductive Idx where
  | P (j i : Nat)        -- tag 0: p(j,i)
  | Q (j i : Nat)        -- tag 1: q(j,i)
  | T (j t : Nat)        -- tag 2: T(j,t)
  | Po (j : Nat)         -- tag 3: po(j)
  | Qo (j : Nat)         -- tag 4: qo(j)
  | To (t : Nat)         -- tag 5: To(t)
  | C (j x i c : Nat)    -- tag 6: C(j,x,i,c)
  | U (j x : Nat)        -- tag 7: U(j,x)
  | V (j x : Nat)        -- tag 8: V(j,x)
  | A (j x : Nat)        -- tag 9: A(j,x)
  | D (x i c : Nat)      -- tag 10: D(x,i,c)
  | Bx (x : Nat)         -- tag 11: B(x)
  deriving DecidableEq

def keyOf (idx : Idx) : Nat :=
  match idx with
  | .P j i => vid 0 [j, i]
  | .Q j i => vid 1 [j, i]
  | .T j t => vid 2 [j, t]
  | .Po j => vid 3 [j]
  | .Qo j => vid 4 [j]
  | .To t => vid 5 [t]
  | .C j x i c => vid 6 [j, x, i, c]
  | .U j x => vid 7 [j, x]
  | .V j x => vid 8 [j, x]
  | .A j x => vid 9 [j, x]
  | .D x i c => vid 10 [x, i, c]
  | .Bx x => vid 11 [x]

/-- Every field of an `Idx` we ever build is `< 256` (comfortably true for every instance this
project uses, `n, w ≤ 8`: every field is an input index `< 2^n`, a neuron index, a bit position,
an ordinal-threshold position, or a counter level, all `< 256` for `n ≤ 8`). This bound must
match `vid`'s own digit base (`Net/Encode.lean`) exactly: if any field reached the base, two
different `Idx`s could collide to the same key (this happened in practice for `n ≥ 7` when the
base was still `64`, since the input index `x` ranges up to `2^n - 1 ≥ 64` there). -/
def Idx.bounded (idx : Idx) : Prop :=
  match idx with
  | .P j i => j < 256 ∧ i < 256
  | .Q j i => j < 256 ∧ i < 256
  | .T j t => j < 256 ∧ t < 256
  | .Po j => j < 256
  | .Qo j => j < 256
  | .To t => t < 256
  | .C j x i c => j < 256 ∧ x < 256 ∧ i < 256 ∧ c < 256
  | .U j x => j < 256 ∧ x < 256
  | .V j x => j < 256 ∧ x < 256
  | .A j x => j < 256 ∧ x < 256
  | .D x i c => x < 256 ∧ i < 256 ∧ c < 256
  | .Bx x => x < 256

set_option maxRecDepth 1000000 in
theorem keyOf_inj : ∀ x y : Idx, Idx.bounded x → Idx.bounded y → keyOf x = keyOf y → x = y := by
  intro x y hx hy h
  cases x <;> cases y <;>
    simp_all [keyOf, vid, Idx.bounded] <;> omega

end Net
