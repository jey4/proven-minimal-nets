import Lean
import Net.Rup
import Net.Certs.ScratchRealNodeData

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

private def parseNatList (s : String) : List Nat :=
  (s.splitOn " ").filterMap String.toNat?

elab "#runRealNodeMRE" : command => do
  liftTermElabM do
    let lines := (← IO.FS.readFile "certs/gt2_8_3.txt").splitOn "\n"
    if lines.length < 12616 then
      throwError "certificate has only {lines.length} lines; expected at least 12616"
    let db := mkConst `Net.cgt2_8_3.db
    -- Part235 spans [12564, 12616). Its first row is an original clause;
    -- the first derived RUP row in that exact interval is index 12573.
    for (idx, label) in [(12564, "Part235 first row"), (12573, "Part235 first derived row")] do
      let fields := (lines[idx]!).splitOn ";"
      let (key, cls, hints) ←
        match fields with
        | [k, c, h] =>
          match k.toNat? with
          | some key => pure (key, parseNatList c, parseNatList h)
          | none => throwError "invalid key on certificate row {idx}"
        | _ => throwError "malformed certificate row {idx}"
      let metaStart ← IO.monoMsNow
      let prop ← mkEq
        (mkApp4 (mkConst ``Rup.checkNode) db (mkNatLit key) (toExpr cls) (toExpr hints))
        (mkConst ``Bool.true)
      let proof ← liftMetaM <| checkProof prop
      let metaEnd ← IO.monoMsNow
      IO.eprintln s!"{label}: rowIndex={idx}, id={key}, cls={cls}, hints={hints}"
      IO.eprintln s!"{label}: MetaM(prop + Decidable + proof) = {metaEnd - metaStart} ms"
      (← IO.getStderr).flush
      let addStart ← IO.monoMsNow
      addDecl <| .thmDecl
        { name := if idx == 12564 then `Scratch.realFirstRow else `Scratch.realFirstDerivedRow
          levelParams := [], type := prop, value := proof }
      let addEnd ← IO.monoMsNow
      IO.eprintln s!"{label}: addDecl(kernel check) = {addEnd - addStart} ms"
      (← IO.getStderr).flush
      logInfo m!"{label}: kernel declaration accepted for Rup.checkNode {key}"

set_option maxRecDepth 1000000 in
#runRealNodeMRE
