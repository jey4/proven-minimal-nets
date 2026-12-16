
@[expose] public section

module
/-
One reusable combinatorial fact: looking up a key built by an injective function, in an
association list built by mapping that same function over a list, always finds the expected
value. This is the only piece of "bookkeeping" infrastructure `Sound.lean` needs; all the
per-family injectivity side conditions it is applied with reduce to `simp [vid]; omega`.
-/
namespace Net

theorem lookup_map_eq {α : Type} (g : α → Nat) (h : α → Bool) (L : List α)
    (hg : ∀ x ∈ L, ∀ y ∈ L, g x = g y → x = y) {x0 : α} (hx0 : x0 ∈ L) :
    (L.map (fun x => (g x, h x))).lookup (g x0) = some (h x0) := by
  induction L with
  | nil => cases hx0
  | cons a as ih =>
    simp only [List.map_cons, List.lookup_cons]
    rcases List.mem_cons.mp hx0 with rfl | hmem
    · simp
    · by_cases hax0 : a = x0
      · simp [hax0]
      · have hne : g a ≠ g x0 := fun he =>
          hax0 (hg a (List.mem_cons_self ..) x0 (List.mem_cons_of_mem a hmem) he)
        split
        · next hbeq => exact absurd (of_decide_eq_true hbeq) hne.symm
        · exact ih (fun x hx y hy hxy =>
            hg x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy) hmem

end Net
