module
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Omega


@[expose] public section

namespace Net

/-- A ternary-weight ({-1,0,1}) threshold neuron with `k` (relevant) inputs. `w`/`theta` are
total `Nat`-indexed functions; only indices `< k` matter. -/
structure Neuron (k : Nat) where
  w : Nat → Int
  hw : ∀ i < k, w i = -1 ∨ w i = 0 ∨ w i = 1
  theta : Int

/-- The neuron's output on binary input `z` (only `z 0, …, z (k-1)` matter). -/
def Neuron.eval {k} (nr : Neuron k) (z : Nat → Bool) : Bool :=
  decide (nr.theta ≤ ∑ i ∈ Finset.range k, nr.w i * (if z i then (1 : Int) else 0))

/-- A one-hidden-layer network: `n` inputs, `w` hidden neurons, one output neuron. `hidden` is
a total `Nat → Neuron n`; only indices `< w` matter. -/
structure Network (n w : Nat) where
  hidden : Nat → Neuron n
  output : Neuron w

def Network.eval {n w} (net : Network n w) (x : Nat → Bool) : Bool :=
  net.output.eval (fun j => (net.hidden j).eval x)

/-- `net` computes `f` exactly, where `x < 2^n` ranges over all `n`-bit inputs and
`fromBits x i := bit i of x`. -/
def fromBits (x : Nat) : Nat → Bool := fun i => (x >>> i) &&& 1 = 1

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
  (x % 2 ^ k) > ((x / 2 ^ k) % 2 ^ k)

/-- Carry-out bit of adding the two packed k-bit operands. -/
def sumHighBit (k x : Nat) : Bool :=
  (((x % 2 ^ k) + (x / 2 ^ k) % 2 ^ k) >>> k) &&& 1 = 1

/-- The real weighted sum lies in `[-k, k]` (each term is in `{-1,0,1}`). -/
theorem Neuron.sum_bound {k} (nr : Neuron k) (z : Nat → Bool) :
    -(k : Int) ≤ ∑ i ∈ Finset.range k, nr.w i * (if z i then (1 : Int) else 0) ∧
    ∑ i ∈ Finset.range k, nr.w i * (if z i then (1 : Int) else 0) ≤ k := by
  have hterm : ∀ i ∈ Finset.range k,
      -(1 : Int) ≤ nr.w i * (if z i then (1 : Int) else 0) ∧
      nr.w i * (if z i then (1 : Int) else 0) ≤ 1 := by
    intro i hi
    rcases nr.hw i (Finset.mem_range.mp hi) with h | h | h <;>
      rcases z i with _ | _ <;> simp [h]
  constructor
  · calc -(k : Int) = ∑ _i ∈ Finset.range k, (-1 : Int) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i hi => (hterm i hi).1)
  · calc _ ≤ ∑ _i ∈ Finset.range k, (1 : Int) := Finset.sum_le_sum (fun i hi => (hterm i hi).2)
      _ = k := by simp

/-- Clamping `theta` to `[-k, k+1]` never changes the neuron's output: the real sum is always
in `[-k, k]`, so a threshold outside that range gives a constant (resp. `[-k,k+1]`-boundary)
comparison, which clamping preserves. -/
theorem Neuron.eval_clamp {k} (nr : Neuron k) (z : Nat → Bool) :
    nr.eval z = decide (max (-(k : Int)) (min (k + 1) nr.theta)
      ≤ ∑ i ∈ Finset.range k, nr.w i * (if z i then (1 : Int) else 0)) := by
  obtain ⟨hlo, hhi⟩ := nr.sum_bound z
  unfold Neuron.eval
  congr 1
  rw [eq_iff_iff]
  constructor <;> intro h <;> omega

end Net
