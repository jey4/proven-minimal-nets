module

@[expose] public section

namespace Net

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

end Net
