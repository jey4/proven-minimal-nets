import Lean
import Net.Rup

open Lean Elab Command Meta

private def checkProof (prop : Expr) : MetaM Expr := do
  let inst ← synthInstance (mkApp (mkConst ``Decidable) prop)
  let decideProp := mkAppN (mkConst ``decide) #[prop, inst]
  let decideTy ← inferType decideProp
  unless (← isDefEq decideTy (mkConst ``Bool)) do
    throwError "decide expression does not have type Bool: {decideTy}"
  let expectedH ← mkEq decideProp (mkConst ``Bool.true)
  let hdecide ← mkEqRefl (mkConst ``Bool.true)
  unless (← isDefEq (← inferType hdecide) expectedH) do
    throwError "rfl does not prove decide prop = true; inferred {← inferType hdecide}, expected {expectedH}"
  let proof := mkAppN (mkConst ``of_decide_eq_true) #[prop, inst, hdecide]
  unless (← isDefEq (← inferType proof) prop) do
    throwError "constructed proof has unexpected type {← inferType proof}; expected {prop}"
  pure proof

elab "#runDecideMRE" : command => do
  liftTermElabM do
    let p1 ← mkEq (mkNatLit 2) (mkNatLit 2)
    let pf1 ← liftMetaM <| checkProof p1
    addDecl <| .thmDecl
      { name := `Scratch.natEq, levelParams := [], type := p1, value := pf1 }
    logInfo m!"Nat equality passed: {← inferType pf1}"

    let beq ← mkAppM ``Nat.beq #[mkNatLit 2, mkNatLit 2]
    let p2 ← mkEq beq (mkConst ``Bool.true)
    let pf2 ← liftMetaM <| checkProof p2
    addDecl <| .thmDecl
      { name := `Scratch.boolEq, levelParams := [], type := p2, value := pf2 }
    logInfo m!"Bool equality passed: {← inferType pf2}"

    -- A nontrivial RUP node: the database contains the original unit clause [0].
    -- Under assumeNeg [0], that clause becomes empty, so propagation succeeds.
    let db := mkApp5 (mkConst ``Rup.Db.node)
      (mkNatLit 1) (toExpr ([0] : List Nat)) (toExpr ([] : List Nat))
      (mkConst ``Rup.Db.nil) (mkConst ``Rup.Db.nil)
    let nodeCheck := mkApp4 (mkConst ``Rup.checkNode)
      db (mkNatLit 2) (toExpr ([0] : List Nat)) (toExpr ([1] : List Nat))
    let p3 ← mkEq nodeCheck (mkConst ``Bool.true)
    let inst3 ← synthInstance (mkApp (mkConst ``Decidable) p3)
    logInfo m!"Rup.checkNode Decidable instance synthesized: {inst3}"
    let decide3 := mkAppN (mkConst ``decide) #[p3, inst3]
    logInfo m!"Rup.checkNode decide type: {← inferType decide3}"
    let pf3 ← liftMetaM <| checkProof p3
    addDecl <| .thmDecl
      { name := `Scratch.rupCheckNode, levelParams := [], type := p3, value := pf3 }
    logInfo m!"Rup.checkNode kernel declaration accepted: {← inferType pf3}"

#runDecideMRE
