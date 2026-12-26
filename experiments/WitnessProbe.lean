module
/- Standalone check of the width-4 comparator witness: the network definitions
are copied verbatim from Net/Core.lean (they use only core `Finset`), the
weights are the Python-verified ones, and `decide` re-checks all 256 inputs. -/
public import Lean

@[expose] public section

namespace Net

structure Neuron (k : Nat) where
  w : Nat → Int
  hw : ∀ i < k, w i = -1 ∨ w i = 0 ∨ w i = 1
  theta : Int

/-- Plain recursive weighted sum (same math as Core's `Finset.range` sum). -/
def sumUpTo (w : Nat → Int) (z : Nat → Bool) : Nat → Nat → Int
  | 0, _ => 0
  | k+1, i => w i * (if z i then (1 : Int) else 0) + sumUpTo w z k (i + 1)

def Neuron.eval {k} (nr : Neuron k) (z : Nat → Bool) : Bool :=
  decide (nr.theta ≤ sumUpTo nr.w z k 0)

structure Network (n w : Nat) where
  hidden : Nat → Neuron n
  output : Neuron w

def Network.eval {n w} (net : Network n w) (x : Nat → Bool) : Bool :=
  net.output.eval (fun j => (net.hidden j).eval x)

def fromBits (x : Nat) : Nat → Bool := fun i => (x >>> i) &&& 1 = 1

def Network.Computes {n w} (net : Network n w) (f : Nat → Bool) : Prop :=
  ∀ x < 2 ^ n, net.eval (fromBits x) = f x

def gt2 (k x : Nat) : Bool :=
  (x % 2 ^ k) > ((x / 2 ^ k) % 2 ^ k)

/-- The Python-verified weights (experiments/verify_gt4_witness.py). -/
def gt2Net8_4 : Network 8 4 where
  hidden := fun j =>
    if j = 0 then
      ⟨fun i => if i = 0 then -1 else if i = 1 then 1 else if i = 2 then -1
          else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then -1
          else if i = 6 then 1 else -1,
        by decide, 2⟩
    else if j = 1 then
      ⟨fun i => if i = 3 then -1 else if i = 4 then -1 else if i = 5 then -1
          else if i = 6 then -1 else 1,
        by decide, 1⟩
    else if j = 2 then
      ⟨fun i => if i = 3 then -1 else if i = 6 then 1 else if i = 7 then 1 else 0,
        by decide, 1⟩
    else
      ⟨fun i => if i = 2 then 1 else if i = 3 then 1 else if i = 7 then -1 else 0,
        by decide, 1⟩
  output := ⟨fun j => if j = 2 then -1 else 1, by decide, 1⟩

set_option maxRecDepth 1000000 in
example : gt2Net8_4.Computes (fun x => gt2 4 x) := by
  unfold Network.Computes
  decide

end Net
