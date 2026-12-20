import Lean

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
    let pf1 ← checkProof p1
    logInfo m!"Nat equality passed: {← inferType pf1}"
    let beq ← mkAppM ``Nat.beq #[mkNatLit 2, mkNatLit 2]
    let p2 ← mkEq beq (mkConst ``Bool.true)
    let pf2 ← checkProof p2
    logInfo m!"Bool equality passed: {← inferType pf2}"

#runDecideMRE
