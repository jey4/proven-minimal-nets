module
/-
Loads the certificates from `certs/` and lets the **kernel** check each of them.
No `native_decide`: every check is `Eq.refl true`, verified by kernel reduction.
Adapted from Wowii402's `Certs.lean` (same `Rup` kernel-checking machinery, reused verbatim) to
this project's `encode n w f` (parity instances only: `f := parity n`).

The meta code below is untrusted: it only builds literal data and states the facts to check.
-/
public meta import Lean
public import Net.Tasks
public import Net.Encode


@[expose] public section

open Lean Elab Command Meta

namespace Net

/-- The statement proved for every `(n, w)` pair: no width-`w` network (real or not) can satisfy
the encoding of "computes `parity n` exactly". -/
def Unsat (p : Nat × Nat) : Prop :=
  ∀ τ : Nat → Bool, ¬ ∀ c ∈ encode p.1 p.2 (parity p.1), Rup.Sat τ c

def AllUnsat (l : List (Nat × Nat)) : Prop := ∀ p ∈ l, Unsat p

theorem forall_mem_cons_of {α} {P : α → Prop} {a : α} {l : List α} (h : P a)
    (t : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x :=
  List.forall_mem_cons.mpr ⟨h, t⟩

/-- Every `(n, w)` pair with a regenerated UNSAT certificate in `certs/`: parity `n` for
`n = 3, 4, 5`, every width `w` from `1` up to (but not including) the width-minimal network. -/
def cases : List (Nat × Nat) :=
  [(3, 1), (3, 2), (4, 1), (4, 2), (4, 3), (5, 1), (5, 2), (5, 3)]

meta section

private structure Row where
  key : Nat
  cls : List Nat
  hints : List Nat
  deriving Inhabited

/-- Largest number of database nodes checked by a single theorem. -/
private meta def chunk : Nat := 25

private meta def natList (l : List Nat) : Expr := toExpr l

private meta def define (name : Name) (type value : Expr) : TermElabM Unit :=
  addDecl <| .defnDecl
    { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }

/-- Extract the proof directly from Lean 4.35's Bool-reflecting
    Decidable structure. This avoids constructing an equality proof for
    `decide prop = true` and avoids implicit theorem argument inference. -/
private meta def explicitDecideProof (prop : Expr) : MetaM Expr := do
  let rawProp := prop
  let rawPropHash := hash rawProp
  let prop ← instantiateMVars rawProp
  let instRaw ← synthInstance (mkApp (mkConst ``Decidable) prop)
  let rawInstHash := hash instRaw
  let inst ← instantiateMVars instRaw
  let rawInstType ← inferType instRaw
  let rawInstTypeHash := hash rawInstType
  let instType ← instantiateMVars (← inferType inst)
  let propHash := hash prop
  let instHash := hash inst
  let instTypeHash := hash instType
  let transparency ← getTransparency
  let config ← getConfig
  let lctx ← getLCtx
  if ((reprStr prop).splitOn "180982").length > 1 then
    IO.eprintln s!"PART235 FINGERPRINT rawProp={rawPropHash} prop={propHash} rawInst={rawInstHash} inst={instHash} rawInstType={rawInstTypeHash} instType={instTypeHash}"
    IO.eprintln s!"PART235 CONTEXT transparency={transparency} config={reprStr config} lctx.numIndices={lctx.numIndices} fvars={lctx.getFVarIds.size}"
    (← IO.getStderr).flush
  if ((reprStr prop).splitOn "180982").length > 1 then
    IO.eprintln s!"PART235 prop repr: {repr prop}"
    IO.eprintln s!"PART235 inst repr: {repr inst}"
    IO.eprintln s!"PART235 inst type: {repr (← inferType inst)}"
    (← IO.getStderr).flush
  -- Decidable.reflects_decide proves (decide prop).Reflects prop, but
  -- callers need prop itself. Use the standard reflection eliminator:
  -- of_decide_eq_true rfl : prop, with equality checked by the kernel.
  let decideProp := mkAppN (mkConst ``decide) #[prop, inst]
  -- Match the MRE's preliminary type check exactly: it can instantiate
  -- universe/metavariables before the final equality check.
  let decideTy ← inferType decideProp
  let decideTyIsBool ← isDefEq decideTy (mkConst ``Bool)
  if ((reprStr prop).splitOn "180982").length > 1 then
    IO.eprintln s!"PART235 TRACE decideTy={repr decideTy} decideTyIsBool={decideTyIsBool}"
    (← IO.getStderr).flush
  unless decideTyIsBool do
    throwError "decide expression does not have type Bool: {decideTy}"
  let hdecide ← mkEqRefl (mkConst ``Bool.true)
  let expected ← mkEq decideProp (mkConst ``Bool.true)
  let actualType ← inferType hdecide
  let opts ← getOptions
  if ((reprStr prop).splitOn "180982").length > 1 then
    IO.eprintln "PART235 TRACE before isDefEq; options snapshot captured (Lean.Options has no Repr instance)"
    IO.eprintln s!"PART235 TRACE actual proof type: {repr actualType}"
    IO.eprintln s!"PART235 TRACE expected type: {repr expected}"
    (← IO.getStderr).flush
  let reducibleResult ← withReducible <| isDefEq actualType expected
  let allResult ← withTransparency .all <| isDefEq actualType expected
  if ((reprStr prop).splitOn "180982").length > 1 then
    IO.eprintln s!"PART235 TRACE transparencyTests reducible={reducibleResult} all={allResult}"
    IO.eprintln s!"PART235 TRACE rawProp={repr rawProp}"
    IO.eprintln s!"PART235 TRACE rawInst={repr instRaw}"
    IO.eprintln s!"PART235 TRACE rawInstType={repr rawInstType}"
    (← IO.getStderr).flush
  let isDefEqResult ← isDefEq actualType expected
  if ((reprStr prop).splitOn "180982").length > 1 then
    IO.eprintln s!"PART235 TRACE after isDefEq: {isDefEqResult}"
    (← IO.getStderr).flush
  unless isDefEqResult do
    throwError "decide proposition did not reduce to true: {expected}"
  let proof := mkAppN (mkConst ``of_decide_eq_true) #[prop, inst, hdecide]
  if ((reprStr prop).splitOn "180982").length > 1 then
    IO.eprintln s!"PART235 TRACE proof constructed; type={repr (← inferType proof)}"
    (← IO.getStderr).flush
  pure proof

/-- Adds `name : lhs = rhs`, proved by computation and checked by the kernel. -/
private meta def kernelRefl (name : Name) (lhs rhs : Expr) : TermElabM Unit := do
  let ty ← mkEq lhs rhs
  let value ← liftMetaM <| explicitDecideProof ty
  addDecl <| .thmDecl
    { name, levelParams := [], type := ty, value }

private meta def kernelReflProof (lhs : Expr) : TermElabM Expr := do
  let target ← mkEq lhs (mkConst ``Bool.true)
  liftMetaM <| explicitDecideProof target

/-- A balanced literal tree over `rows[lo, hi)`. -/
private meta partial def dbExpr (rows : Array Row) (lo hi : Nat) : Expr :=
  if lo ≥ hi then mkConst ``Rup.Db.nil else
    let m := (lo + hi) / 2
    let r := rows[m]!
    mkApp5 (mkConst ``Rup.Db.node) (mkNatLit r.key) (natList r.cls) (natList r.hints)
      (dbExpr rows lo m) (dbExpr rows (m + 1) hi)

private meta partial def tabExpr (rows : Array (Nat × Nat)) (lo hi : Nat) : Expr :=
  if lo ≥ hi then mkConst ``Rup.Tab.nil else
    let m := (lo + hi) / 2
    mkApp4 (mkConst ``Rup.Tab.node) (mkNatLit rows[m]!.1) (mkNatLit rows[m]!.2)
      (tabExpr rows lo m) (tabExpr rows (m + 1) hi)

/-- Defines the tree over `rows[lo, hi)`, split into small constants, and proves
`checkTree db subtree = true` for each piece. Returns the constant and the proof. The full
database is not yet known while the pieces are built, so this is done in two passes. -/
private meta partial def pieces (pre : Name) (rows : Array Row) (lo hi : Nat) :
    StateT (Array Name) TermElabM Expr := do
  if hi - lo ≤ chunk then
    let name := pre.str s!"piece_{lo}"
    define name (mkConst ``Rup.Db) (dbExpr rows lo hi)
    modify (·.push name)
    return mkConst name
  let m := (lo + hi) / 2
  let r := rows[m]!
  let left ← pieces pre rows lo m
  let right ← pieces pre rows (m + 1) hi
  return mkApp5 (mkConst ``Rup.Db.node) (mkNatLit r.key) (natList r.cls) (natList r.hints)
    left right

/-- Proof of `checkTree db t = true`, following the shape of `t`. -/
private meta partial def glue (pre : Name) (db : Expr) (rows : Array Row) (lo hi : Nat) :
    TermElabM Expr := do
  let tru := mkConst ``Bool.true
  if hi - lo ≤ chunk then
    let t := mkConst (pre.str s!"piece_{lo}")
    let thm := pre.str s!"checked_{lo}"
    if (lo / chunk) % 20 == 0 then
      IO.eprintln s!"{pre}: checking certificate rows [{lo}, {hi})"
      (← IO.getStderr).flush
    kernelRefl thm (mkApp2 (mkConst ``Rup.checkTree) db t) tru
    if (lo / chunk) % 20 == 0 then
      IO.eprintln s!"{pre}: checked certificate rows [{lo}, {hi})"
      (← IO.getStderr).flush
    return mkConst thm
  let m := (lo + hi) / 2
  let r := rows[m]!
  let hl ← glue pre db rows lo m
  let hr ← glue pre db rows (m + 1) hi
  let thm := pre.str s!"node_{m}"
  let nodeCheck := mkApp4 (mkConst ``Rup.checkNode) db (mkNatLit r.key) (natList r.cls)
    (natList r.hints)
  kernelRefl thm nodeCheck tru
  mkAppM ``Rup.checkTree_node #[mkConst thm, hl, hr]

/-- Loads the rows of a certificate file (literals are *dense* DIMACS ids, pos/nlit-encoded)
together with the dense -> logical renaming table from the matching `cnf/{n}_{w}.map` file
(one `dense logical` pair per line, as written by `Net/Export.lean`). `Rup.subseq` applies
`back tab` to translate before comparing against `encode`'s (logical-id) clauses. -/
private meta def load (path mapPath : System.FilePath) : IO (Array Row × Array (Nat × Nat)) := do
  let mut rows := #[]
  for line in (← IO.FS.readFile path).splitOn "\n" do
    let nums (s : String) := (s.splitOn " ").filterMap String.toNat?
    match line.splitOn ";" with
    | [k, c, h] => rows := rows.push ⟨(nums k)[0]!, nums c, nums h⟩
    | _ => pure ()
  let mut tab := #[]
  for line in (← IO.FS.readFile mapPath).splitOn "\n" do
    match line.splitOn " " with
    | [d, log] =>
      match d.toNat?, log.toNat? with
      | some d, some log => tab := tab.push (d, log)
      | _, _ => pure ()
    | _ => pure ()
  return (rows, tab.qsort (·.1 < ·.1))

end

/-- `load_certificate n w` declares `c{n}_{w}.unsat : Unsat (n, w)` by loading and
kernel-checking `certs/{n}_{w}.txt`. Each case is elaborated in its *own* file (see
`Net/Certs/C{n}{w}.lean`) so that the heavy `Expr`/kernel-reduction state for one case is not
held in memory alongside every other case's -- this file only ever processes one case per
process, keeping peak memory bounded regardless of how many total cases there are. -/
elab "load_certificate " n:num w:num : command => do
  let n := n.getNat
  let w := w.getNat
  IO.eprintln s!"load_certificate {n} {w}: starting"
  (← IO.getStderr).flush
  let root := (System.FilePath.mk (← getFileName)).parent.getD "." / ".." / ".."
  let (rows, tab) ← load (root / "certs" / s!"{n}_{w}.txt") (root / "cnf" / s!"{n}_{w}.map")
  let some empty := rows.find? (·.cls.isEmpty) | throwError "no empty clause"
  liftTermElabM do
    IO.eprintln s!"{n}_{w}: loaded {rows.size} rows, {tab.size} tab entries" *> (IO.getStderr >>= fun h => h.flush)
    let pre := `Net ++ Name.mkSimple s!"c{n}_{w}"
    let (body, _) ← (pieces pre rows 0 rows.size).run #[]
    define (pre.str "db") (mkConst ``Rup.Db) body
    define (pre.str "tab") (mkConst ``Rup.Tab) (tabExpr tab 0 tab.size)
    let db := mkConst (pre.str "db")
    let tb := mkConst (pre.str "tab")
    let tru := mkConst ``Bool.true
    IO.eprintln s!"{n}_{w}: pieces defined, starting glue" *> (IO.getStderr >>= fun h => h.flush)
    let hcheck ← glue pre db rows 0 rows.size
    IO.eprintln s!"{n}_{w}: glue (checkTree db db = true) done" *> (IO.getStderr >>= fun h => h.flush)
    let cnf := mkApp3 (mkConst ``encode) (mkNatLit n) (mkNatLit w)
      (mkApp (mkConst ``parity) (mkNatLit n))
    let origs := mkApp2 (mkConst ``Rup.Db.origs) db (← mkListLit (mkConst ``Rup.Clause) [])
    kernelRefl (pre.str "orig") (mkApp3 (mkConst ``Rup.subseq) tb origs cnf) tru
    IO.eprintln s!"{n}_{w}: orig (subseq) check done" *> (IO.getStderr >>= fun h => h.flush)
    let get := mkApp2 (mkConst ``Rup.Db.get) db (mkNatLit empty.key)
    kernelRefl (pre.str "empty") get
      (← mkAppM ``Option.some #[← mkListLit (mkConst ``Nat) []])
    IO.eprintln s!"{n}_{w}: empty check done" *> (IO.getStderr >>= fun h => h.flush)
    let pf ← mkAppM ``Rup.unsat
      #[hcheck, mkConst (pre.str "orig"), mkConst (pre.str "empty")]
    let p := toExpr (n, w)
    addDecl <| .thmDecl
      { name := pre.str "unsat", levelParams := [], type := mkApp (mkConst ``Unsat) p,
        value := pf }
    IO.eprintln s!"{n}_{w}: unsat theorem added" *> (IO.getStderr >>= fun h => h.flush)

/-- Generalization of `Unsat` to any task function `f n : Nat → Bool`, not just `parity`. Kept
separate from `Unsat` (which stays exactly `parity`-specific, unchanged) so that the original
parity certificates and their already-checked `.unsat` facts need no rebuild. -/
def UnsatFor (f : Nat → Nat → Bool) (p : Nat × Nat) : Prop :=
  ∀ τ : Nat → Bool, ¬ ∀ c ∈ encode p.1 p.2 (f p.1), Rup.Sat τ c

/-- Looks up a task's boolean function by name, matching `Export.lean`'s `allTasks` (`gt2`,
`sumhigh` take `n`, the *total* bit width, and use `n / 2`-bit operands internally). -/
private meta def taskExpr (task : Name) (n : Expr) : Expr :=
  if task == `majority then mkApp (mkConst ``majority) n
  else if task == `gt2 then mkApp (mkConst ``gt2) (mkApp2 (mkConst ``Nat.div) n (mkNatLit 2))
  else if task == `sumhigh then
    mkApp (mkConst ``sumHighBit) (mkApp2 (mkConst ``Nat.div) n (mkNatLit 2))
  else mkApp (mkConst ``parity) n

/-- Like `load_certificate`, but for any task in `taskExpr` (not just `parity`): declares
`c{task}_{n}_{w}.unsat : UnsatFor (taskExpr task) (n, w)` from `certs/{task}_{n}_{w}.txt`. -/
elab "load_certificate_task " task:ident n:num w:num : command => do
  let task := task.getId
  let n := n.getNat
  let w := w.getNat
  IO.eprintln s!"load_certificate_task {task} {n} {w}: starting"
  (← IO.getStderr).flush
  let root := (System.FilePath.mk (← getFileName)).parent.getD "." / ".." / ".."
  let (rows, tab) ←
    load (root / "certs" / s!"{task}_{n}_{w}.txt") (root / "cnf" / s!"{task}_{n}_{w}.map")
  let some empty := rows.find? (·.cls.isEmpty) | throwError "no empty clause"
  liftTermElabM do
    IO.eprintln s!"{task}_{n}_{w}: loaded {rows.size} rows, {tab.size} tab entries" *>
      (IO.getStderr >>= fun h => h.flush)
    let pre := `Net ++ Name.mkSimple s!"c{task}_{n}_{w}"
    let (body, _) ← (pieces pre rows 0 rows.size).run #[]
    define (pre.str "db") (mkConst ``Rup.Db) body
    define (pre.str "tab") (mkConst ``Rup.Tab) (tabExpr tab 0 tab.size)
    let db := mkConst (pre.str "db")
    let tb := mkConst (pre.str "tab")
    let tru := mkConst ``Bool.true
    IO.eprintln s!"{task}_{n}_{w}: pieces defined, starting glue" *>
      (IO.getStderr >>= fun h => h.flush)
    let hcheck ← glue pre db rows 0 rows.size
    IO.eprintln s!"{task}_{n}_{w}: glue (checkTree db db = true) done" *>
      (IO.getStderr >>= fun h => h.flush)
    let cnf := mkApp3 (mkConst ``encode) (mkNatLit n) (mkNatLit w) (taskExpr task (mkNatLit n))
    let origs := mkApp2 (mkConst ``Rup.Db.origs) db (← mkListLit (mkConst ``Rup.Clause) [])
    kernelRefl (pre.str "orig") (mkApp3 (mkConst ``Rup.subseq) tb origs cnf) tru
    IO.eprintln s!"{task}_{n}_{w}: orig (subseq) check done" *> (IO.getStderr >>= fun h => h.flush)
    let get := mkApp2 (mkConst ``Rup.Db.get) db (mkNatLit empty.key)
    kernelRefl (pre.str "empty") get
      (← mkAppM ``Option.some #[← mkListLit (mkConst ``Nat) []])
    IO.eprintln s!"{task}_{n}_{w}: empty check done" *> (IO.getStderr >>= fun h => h.flush)
    let pf ← mkAppM ``Rup.unsat
      #[hcheck, mkConst (pre.str "orig"), mkConst (pre.str "empty")]
    let p := toExpr (n, w)
    let fExpr ← withLocalDecl `n .default (mkConst ``Nat) fun nFV =>
      withLocalDecl `x .default (mkConst ``Nat) fun xFV =>
        mkLambdaFVars #[nFV, xFV] (mkApp (taskExpr task nFV) xFV)
    addDecl <| .thmDecl
      { name := pre.str "unsat", levelParams := [],
        type := mkApp2 (mkConst ``UnsatFor) fExpr p, value := pf }
    IO.eprintln s!"{task}_{n}_{w}: unsat theorem added" *> (IO.getStderr >>= fun h => h.flush)

/-- `assemble_unsat_all` combines the already-defined `c{n}_{w}.unsat` facts (one per pair in
`cases`, each from its own already-imported file) into `unsat_all : AllUnsat cases`. Run once,
after every per-case file has been imported, so it's cheap (no kernel reduction, just assembling
already-checked facts). -/
elab "assemble_unsat_all" : command => do
  liftTermElabM do
    let ty := toTypeExpr (Nat × Nat)
    let motive := mkConst ``Unsat
    let mut list ← mkListLit ty []
    let mut pf ← mkAppM ``List.forall_mem_nil #[motive]
    for (n, w) in [(5, 3), (5, 2), (5, 1), (4, 3), (4, 2), (4, 1), (3, 2), (3, 1)] do
      let h := mkConst (`Net ++ Name.mkSimple s!"c{n}_{w}" ++ `unsat)
      pf ← mkAppM ``forall_mem_cons_of #[h, pf]
      list ← mkAppM ``List.cons #[toExpr (n, w), list]
    -- the kernel also checks that the explicit list is `cases`
    let type ← mkAppM ``AllUnsat #[mkConst ``cases]
    addDecl <| .thmDecl { name := `Net.unsat_all, levelParams := [], type, value := pf }


/-! ### Process-isolated LRAT checking

The legacy command above checks every chunk in one elaboration process.  The
commands below expose a data-only declaration and an independently compilable
subtree check, so CI can run each subtree in a fresh Lean process.
-/

elab "load_certificate_data_task " task:ident n:num w:num : command => do
  let task := task.getId
  let n := n.getNat
  let w := w.getNat
  let root := (System.FilePath.mk (← getFileName)).parent.getD "." / ".." / ".."
  let (rows, tab) ←
    load (root / "certs" / s!"{task}_{n}_{w}.txt") (root / "cnf" / s!"{task}_{n}_{w}.map")
  let some empty := rows.find? (·.cls.isEmpty) | throwError "no empty clause"
  liftTermElabM do
    let pre := `Net ++ Name.mkSimple s!"c{task}_{n}_{w}"
    define (pre.str "db") (mkConst ``Rup.Db) (dbExpr rows 0 rows.size)
    define (pre.str "tab") (mkConst ``Rup.Tab) (tabExpr tab 0 tab.size)
    define (pre.str "emptyKey") (mkConst ``Nat) (mkNatLit empty.key)

/-- Prove a subtree check by checking each LRAT node separately, then
compose the small facts with checkTree_node. This avoids reducing an entire
multi-row checkTree expression in one kernel conversion. -/
private meta partial def checkTreeProof (pre : Name) (db : Expr)
    (rows : Array Row) (lo hi : Nat) : TermElabM Expr := do
  if lo >= hi then
    let name := pre.str s!"chunk_nil_{lo}_{hi}"
    kernelRefl name (mkApp2 (mkConst ``Rup.checkTree) db (mkConst ``Rup.Db.nil))
      (mkConst ``Bool.true)
    return mkConst name
  let m := (lo + hi) / 2
  let r := rows[m]!
  let leftTree := dbExpr rows lo m
  let rightTree := dbExpr rows (m + 1) hi
  let left ← checkTreeProof pre db rows lo m
  let right ← checkTreeProof pre db rows (m + 1) hi
  let nodeCheck := mkApp4 (mkConst ``Rup.checkNode) db (mkNatLit r.key)
    (natList r.cls) (natList r.hints)
  let nodeName := pre.str s!"chunk_node_{lo}_{hi}"
  kernelRefl nodeName nodeCheck (mkConst ``Bool.true)
  -- Apply checkTree_node with all implicit parameters supplied explicitly.
  -- Inferring its dependent tree arguments from large proof types caused Lean
  -- to unfold the shared database while unifying the node-check theorem.
  let node := mkApp5 (mkConst ``Rup.Db.node) (mkNatLit r.key) (natList r.cls)
    (natList r.hints) leftTree rightTree
  return mkAppN (mkConst ``Rup.checkTree_node)
    #[db, mkNatLit r.key, natList r.cls, natList r.hints, leftTree, rightTree,
      mkConst nodeName, left, right]
/-- Check one exact subtree of the full LRAT database. Every LRAT row is
kernel-checked independently; the resulting facts are composed structurally. -/
elab "check_certificate_chunk_task " task:ident n:num w:num lo:num hi:num : command => do
  let task := task.getId
  let n := n.getNat
  let w := w.getNat
  let lo := lo.getNat
  let hi := hi.getNat
  let root := (System.FilePath.mk (← getFileName)).parent.getD "." / ".." / ".."
  let (rows, _) ←
    load (root / "certs" / s!"{task}_{n}_{w}.txt") (root / "cnf" / s!"{task}_{n}_{w}.map")
  if lo >= hi || hi > rows.size then
    throwError "invalid certificate chunk interval [{lo}, {hi}) for {rows.size} rows"
  liftTermElabM do
    let pre := `Net ++ Name.mkSimple s!"c{task}_{n}_{w}"
    -- Reuse the single database declaration emitted by the data module.
    -- Inlining the full 27k-row tree into every Part multiplies the elaborated
    -- expression/context by the number of checked nodes and causes enormous
    -- memory pressure. A shared constant keeps the database represented once
    -- in the environment; only the small checked subtree is local to this Part.
    let db := mkConst (pre.str "db")
    let checkedName := pre.str s!"checked_{lo}_{hi}"
    let proof ← checkTreeProof pre db rows lo hi
    let expected := mkApp2 (mkConst ``Rup.checkTree) db (dbExpr rows lo hi)
    let proofType ← inferType proof
    let theoremType ← mkEq expected (mkConst ``Bool.true)
    addDecl <| .thmDecl
      { name := checkedName, levelParams := [], type := theoremType, value := proof }
    IO.eprintln s!"{task}_{n}_{w}: independently checked rows [{lo}, {hi}) node-by-node"
    (← IO.getStderr).flush

/-! ### Assemble independently checked LRAT chunks

Every leaf theorem is imported from a separate Lean module/process.  This command
checks only the separator nodes and combines the imported leaf proofs.
-/

private meta partial def assembleChunkProof (pre : Name) (db : Expr)
    (rows : Array Row) (limit lo hi : Nat) : TermElabM Expr := do
  if hi - lo <= limit then
    return mkConst (pre.str s!"checked_{lo}_{hi}")
  let m := (lo + hi) / 2
  let r := rows[m]!
  let leftTree := dbExpr rows lo m
  let rightTree := dbExpr rows (m + 1) hi
  let hl ← assembleChunkProof pre db rows limit lo m
  let hr ← assembleChunkProof pre db rows limit (m + 1) hi
  let nodeThm := pre.str s!"assembled_node_{m}"
  let nodeCheck := mkApp4 (mkConst ``Rup.checkNode) db (mkNatLit r.key)
    (natList r.cls) (natList r.hints)
  kernelRefl nodeThm nodeCheck (mkConst ``Bool.true)
  -- As above, avoid dependent-argument synthesis over the full certificate.
  return mkAppN (mkConst ``Rup.checkTree_node)
    #[db, mkNatLit r.key, natList r.cls, natList r.hints, leftTree, rightTree,
      mkConst nodeThm, hl, hr]

/-- Combine independently checked leaves into the full UNSAT theorem.
The corresponding data module and every generated PartNNN module must be imported first. -/
elab "assemble_certificate_task " task:ident n:num w:num limit:num : command => do
  let task := task.getId
  let n := n.getNat
  let w := w.getNat
  let limit := limit.getNat
  let root := (System.FilePath.mk (← getFileName)).parent.getD "." / ".." / ".."
  let (rows, tab) ←
    load (root / "certs" / s!"{task}_{n}_{w}.txt") (root / "cnf" / s!"{task}_{n}_{w}.map")
  let some empty := rows.find? (·.cls.isEmpty) | throwError "no empty clause"
  liftTermElabM do
    let pre := `Net ++ Name.mkSimple s!"c{task}_{n}_{w}"
    -- Keep the assembled theorem on the same shared database constant as
    -- every independently checked Part. Reconstructing the 27k-row tree here
    -- would duplicate it once per separator node in the final proof expression.
    let db := mkConst (pre.str "db")
    let tb := mkConst (pre.str "tab")
    let hcheck ← assembleChunkProof pre db rows limit 0 rows.size
    let cnf := mkApp3 (mkConst ``encode) (mkNatLit n) (mkNatLit w)
      (taskExpr task (mkNatLit n))
    let origs := mkApp2 (mkConst ``Rup.Db.origs) db
      (← mkListLit (mkConst ``Rup.Clause) [])
    kernelRefl (pre.str "orig") (mkApp3 (mkConst ``Rup.subseq) tb origs cnf)
      (mkConst ``Bool.true)
    let get := mkApp2 (mkConst ``Rup.Db.get) db (mkNatLit empty.key)
    kernelRefl (pre.str "empty") get
      (← mkAppM ``Option.some #[← mkListLit (mkConst ``Nat) []])
    let pf ← mkAppM ``Rup.unsat
      #[hcheck, mkConst (pre.str "orig"), mkConst (pre.str "empty")]
    let p := toExpr (n, w)
    let fExpr ← withLocalDecl `n .default (mkConst ``Nat) fun nFV =>
      withLocalDecl `x .default (mkConst ``Nat) fun xFV =>
        mkLambdaFVars #[nFV, xFV] (mkApp (taskExpr task nFV) xFV)
    addDecl <| .thmDecl
      { name := pre.str "unsat", levelParams := [],
        type := mkApp2 (mkConst ``UnsatFor) fExpr p, value := pf }
    IO.eprintln s!"{task}_{n}_{w}: assembled and kernel-checked full UNSAT theorem"
    (← IO.getStderr).flush

end Net
