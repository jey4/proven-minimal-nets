module
/-
CNF for: "does a width-`w`, one-hidden-layer, {-1,0,1}-weight threshold network compute
`f : (Fin n → Bool) → Bool`?"  This is a pure Lean function (`List Rup.Clause`), used both to
generate the DIMACS file solved by CaDiCaL (`Export.lean`) and as the target of the soundness
proof (`Sound.lean`). The encoding algorithm was validated against 1000 random networks in
Python before this port (see the accompanying README).
-/
public import Net.Rup


@[expose] public section

namespace Net

open Rup (Clause)

/-- Deterministic variable numbering: a small Horner encoding, offset so variable `0` is free
for the dedicated "true" constant. `args` is padded with trailing zeros to a fixed length (the
max arity used, 4) before folding, so that every tag's range `[tag*256^4+2, (tag+1)*256^4+1]`
is disjoint from every other tag's range regardless of arity — this is what makes `vid` globally
injective across the whole 12-tag, mixed-arity variable scheme (see `Idx.lean`), *provided every
individual argument stays below the digit base, 256* (`Idx.bounded` is exactly this side
condition). The base must exceed every argument ever passed, in particular the input index `x`,
which ranges up to `2^n - 1`: an earlier base of `64` silently collided for `n ≥ 7` (e.g.
`vid 9 [0, 64, 0, 0] = vid 9 [1, 0, 0, 0]`), corrupting the CNF for any task with `n ≥ 7` without
either Lean or the SAT solver noticing (the collision just merges two unrelated variables). -/
def vid (tag : Nat) (args : List Nat) : Nat :=
  ((args ++ List.replicate (4 - args.length) 0).foldl (fun v a => v * 256 + a) tag) + 2

def pos (v : Nat) : Nat := 2 * v
def nlit (v : Nat) : Nat := 2 * v + 1

/-- Variable `0` is forced true by a unit clause at the end of `encode`. -/
def trueLit : Nat := pos 0
def falseLit : Nat := nlit 0

/-- Standard sequential unary counter. `wire i c` names "at least `c` of the first `i`
(1-indexed) literals of `lits` are true", for `1 ≤ c ≤ i ≤ lits.length`. -/
def countClauses (lits : List Nat) (wire : Nat → Nat → Nat) : List Clause :=
  (List.range lits.length).flatMap fun idx =>
    let i := idx + 1
    let l := lits.getD idx 0
    (List.range i).flatMap fun cidx =>
      let c := cidx + 1
      let r := pos (wire i c)
      let old := if c ≤ i - 1 then pos (wire (i - 1) c) else falseLit
      let pr := if 2 ≤ c then pos (wire (i - 1) (c - 1)) else trueLit
      [[Rup.neg old, r], [Rup.neg pr, Rup.neg l, r], [Rup.neg r, old, pr], [Rup.neg r, old, l]]

/-- Literal for "count (over `Ntot` literals) ≥ t", t : Int. -/
def geLit (wire : Nat → Nat) (Ntot : Nat) (t : Int) : Nat :=
  if t ≤ 0 then trueLit
  else if (Ntot : Int) < t then falseLit
  else pos (wire t.toNat)

/-- `lits`: `2 * Nactive` literals, two per "included" raw input. `thetaAt t` is the variable
for "theta ≥ t - k" (t in `0..2k+1`). Emits clauses for `act ↔ count(lits) - Nactive ≥ theta`. -/
def activationClauses (lits : List Nat) (k : Nat) (thetaAt : Nat → Nat) (act : Nat)
    (wire : Nat → Nat → Nat) : List Clause :=
  let Ntot := lits.length
  let Nactive : Int := (Ntot : Int) / 2
  let ge := geLit (wire Ntot) Ntot
  countClauses lits wire ++
    (List.range (2 * k + 2)).flatMap (fun (tt : Nat) =>
      let treal : Int := (tt : Int) - k
      let g := ge (treal + Nactive)
      [[nlit act, nlit (thetaAt tt), g]]) ++
    (List.range (2 * k + 2)).flatMap (fun (tt : Nat) =>
      let treal : Int := (tt : Int) - k
      let g := ge (treal + Nactive)
      let tt1 := tt + 1
      if tt1 ≤ 2 * k + 1 then [[pos act, Rup.neg g, pos (thetaAt tt1)]]
      else [[pos act, Rup.neg g]])

/-- Shape clauses for a hidden neuron `j` with `n` inputs: not both weight bits, and the
threshold's ordinal encoding is monotone with its base case forced true. -/
def hiddenShape (n j : Nat) : List Clause :=
  ((List.range n).map fun i => [nlit (vid 0 [j, i]), nlit (vid 1 [j, i])]) ++
  ((List.range (2 * n + 1)).map fun t => [nlit (vid 2 [j, t + 1]), pos (vid 2 [j, t])]) ++
  [[pos (vid 2 [j, 0])]]

def outputShape (w : Nat) : List Clause :=
  ((List.range w).map fun j => [nlit (vid 3 [j]), nlit (vid 4 [j])]) ++
  ((List.range (2 * w + 1)).map fun t => [nlit (vid 5 [t + 1]), pos (vid 5 [t])]) ++
  [[pos (vid 5 [0])]]

/-- Clauses computing hidden neuron `j`'s activation on input `x` (an `n`-bit number). -/
def hiddenActivation (n j x : Nat) : List Clause :=
  let active := (List.range n).filter fun i => (x >>> i) &&& 1 = 1
  let lits := active.flatMap fun i => [pos (vid 0 [j, i]), nlit (vid 1 [j, i])]
  let a := vid 9 [j, x]
  let wire := fun i c => vid 6 [j, x, i, c]
  if lits = [] then
    -- no active inputs: real sum is always 0, so a ↔ ¬(theta ≥ 1) ↔ ¬T(n+1)
    [[nlit a, nlit (vid 2 [j, n + 1])], [pos a, pos (vid 2 [j, n + 1])]]
  else
    activationClauses lits n (fun t => vid 2 [j, t]) a wire

def andGateClauses (u p a : Nat) : List Clause :=
  [[nlit u, pos p], [nlit u, pos a], [pos u, nlit p, nlit a]]

/-- Clauses computing the output neuron's activation on input `x`, from the `w` hidden
activations, and asserting it equals `f`'s value there. -/
def outputActivation (w x : Nat) (fx : Bool) : List Clause :=
  let aux := (List.range w).flatMap fun j =>
    let aj := vid 9 [j, x]
    let u := vid 7 [j, x]; let v := vid 8 [j, x]
    andGateClauses u (vid 3 [j]) aj ++ andGateClauses v (vid 4 [j]) aj
  let lits := (List.range w).flatMap fun j =>
    [pos (vid 7 [j, x]), nlit (vid 8 [j, x])]
  let b := vid 11 [x]
  let wire := fun i c => vid 10 [x, i, c]
  aux ++ activationClauses lits w (fun t => vid 5 [t]) b wire ++
    [[if fx then pos b else nlit b]]

/-- The whole formula: a width-`w`, `n`-input network computes `f` on every input. -/
def encode (n w : Nat) (f : Nat → Bool) : List Clause :=
  (List.range w).flatMap (hiddenShape n) ++
  outputShape w ++
  (List.range (2 ^ n)).flatMap (fun x =>
    (List.range w).flatMap (fun j => hiddenActivation n j x) ++
    outputActivation w x (f x)) ++
  [[trueLit]]

/-- One input block of `encode n w f`: the clauses describing every hidden
activation and the output activation on input `x`. Shared by the generated
Orig step modules, which scan the encoding block by block. -/
def inputBlock (n w : Nat) (f : Nat → Bool) (x : Nat) : List Clause :=
  (List.range w).flatMap (fun j => hiddenActivation n j x) ++ outputActivation w x (f x)

/-- The encoding as an explicit chain of blocks: `w` hidden-shape blocks, the
output-shape block, one block per input, and the final `[trueLit]` unit block.
This is the block-level view the Orig pipeline scans; `encode_eq_blockChain`
connects it to the flat clause list without ever flattening in a proof. -/
def blockChain (n w : Nat) (f : Nat → Bool) : List (List Clause) :=
  (List.range w).map (hiddenShape n) ++ [outputShape w] ++
  (List.range (2 ^ n)).map (fun x => inputBlock n w f x) ++ [[[trueLit]]]

/-- `encode` is the flattened block chain. -/
theorem encode_eq_blockChain (n w : Nat) (f : Nat → Bool) :
    encode n w f = (blockChain n w f).flatMap id := by
  simp [encode, inputBlock, blockChain, List.flatMap_append, List.flatMap]

end Net
