module
public import Mathlib

/-!
# Proven minimal threshold-network width bounds

The Challenge contains only mathematical definitions and theorem statements.
Its dependency closure is restricted to Mathlib; no project-local proof or SAT
certificate modules are imported.
-/

@[expose] public section

namespace Net

/-- A ternary-weight ({-1,0,1}) threshold neuron with k relevant inputs. -/
structure Neuron (k : Nat) where
  w : Nat → Int
  hw : ∀ i < k, w i = -1 ∨ w i = 0 ∨ w i = 1
  theta : Int

/-- The neuron's output on binary input z. -/
def Neuron.eval {k} (nr : Neuron k) (z : Nat → Bool) : Bool :=
  decide (nr.theta ≤ ∑ i ∈ Finset.range k, nr.w i * (if z i then (1 : Int) else 0))

/-- A one-hidden-layer network with n inputs and w hidden neurons. -/
structure Network (n w : Nat) where
  hidden : Nat → Neuron n
  output : Neuron w

def Network.eval {n w} (net : Network n w) (x : Nat → Bool) : Bool :=
  net.output.eval (fun j => (net.hidden j).eval x)

/-- Interpret the low n bits of a natural number as a Boolean input. -/
def fromBits (x : Nat) : Nat → Bool := fun i => (x >>> i) &&& 1 = 1

/-- net computes f on every n-bit input. -/
def Network.Computes {n w} (net : Network n w) (f : Nat → Bool) : Prop :=
  ∀ x < 2 ^ n, net.eval (fromBits x) = f x

/-- Parity of the low n bits of x. -/
def parity (n x : Nat) : Bool :=
  ((List.range n).countP (fun i => (x >>> i) &&& 1 = 1)) % 2 = 1

/-- Strict majority of the low n bits of x. -/
def majority (n x : Nat) : Bool :=
  2 * ((List.range n).countP (fun i => (x >>> i) &&& 1 = 1)) > n

/-- a > b, where x packs a into its low k bits and b into the next k. -/
def gt2 (k x : Nat) : Bool :=
  (x % Nat.pow 2 k) > ((x / Nat.pow 2 k) % Nat.pow 2 k)

/-- Carry-out bit of adding the two packed k-bit operands. -/
def sumHighBit (k x : Nat) : Bool :=
  (((x % Nat.pow 2 k) + (x / Nat.pow 2 k) % Nat.pow 2 k) >>> k) &&& 1 = 1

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

/-- 5-bit parity: width 5 works and widths at most 3 are excluded.
The width-4 exclusion is not yet kernel-checked and is deliberately not claimed. -/
theorem parity5_width_bounds :
    (∃ net : Network 5 5, net.Computes (parity 5)) ∧
      ∀ w' ≤ 3, ∀ net : Network 5 w', ¬ net.Computes (parity 5) := by
  sorry

/-- n-bit majority, every n ≥ 1: minimal width is exactly 1. -/
theorem majority_min_width (n : Nat) (hn : 1 ≤ n) :
    (∃ net : Network n 1, net.Computes (majority n)) ∧
      ∀ net : Network n 0, ¬ net.Computes (majority n) := by
  sorry

/-- a > b on 2-bit operands (4 input bits): minimal width is exactly 2. -/
theorem gt2_4_min_width :
    (∃ net : Network 4 2, net.Computes (fun x => gt2 2 x)) ∧
      ∀ w' ≤ 1, ∀ net : Network 4 w', ¬ net.Computes (fun x => gt2 2 x) := by
  sorry

/-- High (carry) bit of a + b on 2-bit operands: minimal width is exactly 2. -/
theorem sumhigh_4_min_width :
    (∃ net : Network 4 2, net.Computes (fun x => sumHighBit 2 x)) ∧
      ∀ w' ≤ 1, ∀ net : Network 4 w', ¬ net.Computes (fun x => sumHighBit 2 x) := by
  sorry

/-- a > b on 3-bit operands (6 input bits): minimal width is exactly 3. -/
theorem gt2_6_min_width :
    (∃ net : Network 6 3, net.Computes (fun x => gt2 3 x)) ∧
      ∀ w' ≤ 2, ∀ net : Network 6 w', ¬ net.Computes (fun x => gt2 3 x) := by
  sorry

/-- High (carry) bit of a + b on 3-bit operands: minimal width is exactly 3. -/
theorem sumhigh_6_min_width :
    (∃ net : Network 6 3, net.Computes (fun x => sumHighBit 3 x)) ∧
      ∀ w' ≤ 2, ∀ net : Network 6 w', ¬ net.Computes (fun x => sumHighBit 3 x) := by
  sorry

/-- a > b on 4-bit operands (8 input bits): minimal width is exactly 4. -/
theorem gt2_8_min_width :
    (∃ net : Network 8 4, net.Computes (fun x => gt2 4 x)) ∧
      ∀ w' ≤ 3, ∀ net : Network 8 w', ¬ net.Computes (fun x => gt2 4 x) := by
  sorry

end Net
