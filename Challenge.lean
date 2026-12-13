/-
The challenge statement, separate from its proof (`Solution.lean`). Only the task definitions
(`Net.Encode`) and the network/`Computes` machinery (`Net.Core`) are imported here -- none of
the SAT-certificate or soundness infrastructure that `Solution.lean` needs to actually prove
these. Each theorem below states that a specific hidden-layer width is *exactly* minimal for a
one-hidden-layer, ternary-weight ({-1,0,1}), integer-threshold network to compute the given
boolean task exactly on all `2^n` inputs: both that some network of that width works, and that
no strictly narrower network does.
-/
import Net.Core
import Net.Encode

namespace Net

/-- 3-bit parity: minimal width is exactly 3. -/
theorem parity3_min_width :
    (∃ net : Network 3 3, net.Computes (parity 3)) ∧
      ∀ w' ≤ 2, ∀ net : Network 3 w', ¬ net.Computes (parity 3) := by
  sorry

/-- 4-bit parity: minimal width is exactly 4. -/
theorem parity4_min_width :
    (∃ net : Network 4 4, net.Computes (parity 4)) ∧
      ∀ w' ≤ 3, ∀ net : Network 4 w', ¬ net.Computes (parity 4) := by
  sorry

/-- 5-bit parity: a width-5 network works, and no width ≤ 3 network does (the SAT search found
`w_min = 5`, but the UNSAT certificate for the last gap, width 4, is a ~162k-row certificate that
does not fit this environment's resources to kernel-check -- see `Net/Certs.lean`'s module doc --
so the width-4 case is left open here rather than asserted either way). -/
theorem parity5_width_bounds :
    (∃ net : Network 5 5, net.Computes (parity 5)) ∧
      ∀ w' ≤ 3, ∀ net : Network 5 w', ¬ net.Computes (parity 5) := by
  sorry

/-- `n`-bit majority, every `n ≥ 1`: minimal width is exactly 1. -/
theorem majority_min_width (n : Nat) (hn : 1 ≤ n) :
    (∃ net : Network n 1, net.Computes (majority n)) ∧
      ∀ net : Network n 0, ¬ net.Computes (majority n) := by
  sorry

/-- `a > b` on 2-bit operands (4 input bits): minimal width is exactly 2. -/
theorem gt2_4_min_width :
    (∃ net : Network 4 2, net.Computes (fun x => gt2 2 x)) ∧
      ∀ w' ≤ 1, ∀ net : Network 4 w', ¬ net.Computes (fun x => gt2 2 x) := by
  sorry

/-- High (carry) bit of `a + b` on 2-bit operands (4 input bits): minimal width is exactly 2. -/
theorem sumhigh_4_min_width :
    (∃ net : Network 4 2, net.Computes (fun x => sumHighBit 2 x)) ∧
      ∀ w' ≤ 1, ∀ net : Network 4 w', ¬ net.Computes (fun x => sumHighBit 2 x) := by
  sorry

/-- `a > b` on 3-bit operands (6 input bits): minimal width is exactly 3. -/
theorem gt2_6_min_width :
    (∃ net : Network 6 3, net.Computes (fun x => gt2 3 x)) ∧
      ∀ w' ≤ 2, ∀ net : Network 6 w', ¬ net.Computes (fun x => gt2 3 x) := by
  sorry

/-- High (carry) bit of `a + b` on 3-bit operands (6 input bits): minimal width is exactly 3. -/
theorem sumhigh_6_min_width :
    (∃ net : Network 6 3, net.Computes (fun x => sumHighBit 3 x)) ∧
      ∀ w' ≤ 2, ∀ net : Network 6 w', ¬ net.Computes (fun x => sumHighBit 3 x) := by
  sorry

end Net
