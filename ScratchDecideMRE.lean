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

private def currentRssKiB : IO String := do
  let status ← IO.FS.readFile "/proc/self/status"
  let line := (status.splitOn "\n").find? (·.startsWith "VmRSS:")
  pure (line.getD "VmRSS: unavailable").trimAscii.toString

elab "#runRealNodeMRE" : command => do
  liftTermElabM do
    let lines := (← IO.FS.readFile "certs/gt2_8_3.txt").splitOn "\n"
    if lines.length < 12616 then
      throwError "certificate has only {lines.length} lines; expected at least 12616"
    let db := mkConst `Net.cgt2_8_3.db
    IO.eprintln s!"RSS after imports/database availability: {← currentRssKiB}"
    -- Part235 spans [12564, 12616). Test the longest hint list and
    -- the two-hint row with the largest referenced hint number.
    let controls : List (Nat × String × Name) := [
      (12564, "Part235 original row", `Scratch.realFirstRow),
      (12573, "Part235 first derived row", `Scratch.realFirstDerivedRow),
      (12574, "Part235 maximum-hints row", `Scratch.realMaxHintsRow),
      (12615, "Part235 high-reference two-hint row", `Scratch.realHighReferenceRow)
    ]
    for (idx, label, declName) in controls do
      let fields := (lines[idx]!).splitOn ";"
      let (key, cls, hints) ←
        match fields with
        | [k, c, h] =>
          match k.toNat? with
          | some key => pure (key, parseNatList c, parseNatList h)
          | none => throwError "invalid key on certificate row {idx}"
        | _ => throwError "malformed certificate row {idx}"
      let metaStart ← IO.monoNanosNow
      let prop ← mkEq
        (mkApp4 (mkConst ``Rup.checkNode) db (mkNatLit key) (toExpr cls) (toExpr hints))
        (mkConst ``Bool.true)
      let proof ← liftMetaM <| checkProof prop
      let metaEnd ← IO.monoNanosNow
      IO.eprintln s!"{label}: rowIndex={idx}, id={key}, len(hints)={hints.length}, cls={cls}, hints={hints}"
      IO.eprintln s!"{label}: MetaM(prop + Decidable + proof) = {metaEnd - metaStart} ns"
      (← IO.getStderr).flush
      let addStart ← IO.monoNanosNow
      addDecl <| .thmDecl
        { name := declName, levelParams := [], type := prop, value := proof }
      let addEnd ← IO.monoNanosNow
      IO.eprintln s!"{label}: addDecl(kernel check) = {addEnd - addStart} ns"
      IO.eprintln s!"{label}: RSS after addDecl: {← currentRssKiB}"
      (← IO.getStderr).flush
      logInfo m!"{label}: kernel declaration accepted for Rup.checkNode {key}"

set_option maxRecDepth 1000000 in
#runRealNodeMRE
