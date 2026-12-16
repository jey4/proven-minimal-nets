module
/-
The solution: discharges every `sorry` in `Challenge.lean` by appeal to the real proofs, which
live in `Net.Main` (parity), `Net.Majority` (majority), and `Net.Compare` (comparator/adder
tasks). Those files in turn rest on the SAT-certified `Unsat`/`UnsatFor` facts (`Net.Certs`,
`Net.CertsLoader`), kernel-checked against the `encode`/`encode_sat` CNF translation
(`Net.Encode`, `Net.Sound`), plus the explicit width-minimal witness networks and their
`Computes` proofs. See `Net/Main.lean`'s and `README.md`'s module docs for the full picture;
`#print axioms` on each theorem below confirms only the standard
`[propext, Classical.choice, Quot.sound]`, no `sorry`.
-/
public import Net.Main
public import Net.Majority
public import Net.Compare


@[expose] public section

namespace Net

theorem parity3_min_width' : (∃ net : Network 3 3, net.Computes (parity 3)) ∧
    ∀ w' ≤ 2, ∀ net : Network 3 w', ¬ net.Computes (parity 3) := parity3_min_width_proof

theorem parity4_min_width' : (∃ net : Network 4 4, net.Computes (parity 4)) ∧
    ∀ w' ≤ 3, ∀ net : Network 4 w', ¬ net.Computes (parity 4) := parity4_min_width_proof

theorem parity5_width_bounds' : (∃ net : Network 5 5, net.Computes (parity 5)) ∧
    ∀ w' ≤ 3, ∀ net : Network 5 w', ¬ net.Computes (parity 5) := parity5_width_bounds_proof

theorem majority_min_width' (n : Nat) (hn : 1 ≤ n) :
    (∃ net : Network n 1, net.Computes (majority n)) ∧
      ∀ net : Network n 0, ¬ net.Computes (majority n) := majority_min_width_proof n hn

theorem gt2_4_min_width' : (∃ net : Network 4 2, net.Computes (fun x => gt2 2 x)) ∧
    ∀ w' ≤ 1, ∀ net : Network 4 w', ¬ net.Computes (fun x => gt2 2 x) := gt2_4_min_width_proof

theorem sumhigh_4_min_width' : (∃ net : Network 4 2, net.Computes (fun x => sumHighBit 2 x)) ∧
    ∀ w' ≤ 1, ∀ net : Network 4 w', ¬ net.Computes (fun x => sumHighBit 2 x) :=
  sumhigh_4_min_width_proof

theorem gt2_6_min_width' : (∃ net : Network 6 3, net.Computes (fun x => gt2 3 x)) ∧
    ∀ w' ≤ 2, ∀ net : Network 6 w', ¬ net.Computes (fun x => gt2 3 x) := gt2_6_min_width_proof

theorem sumhigh_6_min_width' : (∃ net : Network 6 3, net.Computes (fun x => sumHighBit 3 x)) ∧
    ∀ w' ≤ 2, ∀ net : Network 6 w', ¬ net.Computes (fun x => sumHighBit 3 x) :=
  sumhigh_6_min_width_proof

end Net
