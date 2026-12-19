module
/-
Bridges the `Finset.sum` used by `Network.eval` (`Core.lean`) with the `List.countP` used by the
Mathlib-free boolean task definitions in `Encode.lean` (`parity`, `majority`, ...): the number of
set bits among the low `n` bits of `x`, computed either way, agree. This is the missing piece
needed for general-`n` (not just concrete n = 3,4,5) existence proofs: it lets a sum over hidden
activations (`Finset.sum`) be rewritten as a bit count (`List.countP`), or vice versa.
-/
public import Mathlib
public import Net.Core
public import Net.Encode


@[expose] public section

namespace Net

/-- The number of set bits among bits `0, …, n-1` of `x`, as a `List.countP` (matching
`Encode.parity`/`Encode.majority`'s definition) or as a `Finset.sum` indicator (matching
`Neuron.eval`'s definition), agree (cast to `Int`). -/
theorem countP_eq_sum (n x : Nat) :
    (((List.range n).countP (fun i => (x >>> i) &&& 1 = 1) : Nat) : Int) =
      ∑ i ∈ Finset.range n, (if (x >>> i) &&& 1 = 1 then (1 : Int) else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, Finset.sum_range_succ, Nat.cast_add, ih]
    simp [List.countP, List.countP.go, Nat.shiftRight_eq_div_pow,
      Nat.and_one_is_mod, Bool.cond_decide, apply_ite (Nat.cast : Nat → Int)]

/-- Same fact, phrased as `Nat`s instead of casting to `Int`: the sum of `fromBits x i` over
`i < n` (as `0`/`1` naturals) equals the `List.countP` bit count. -/
theorem countP_eq_sum_nat (n x : Nat) :
    (List.range n).countP (fun i => (x >>> i) &&& 1 = 1) =
      ∑ i ∈ Finset.range n, (if (x >>> i) &&& 1 = 1 then 1 else 0) := by
  have h := countP_eq_sum n x
  exact_mod_cast h

end Net
