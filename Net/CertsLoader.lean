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

private meta def define (name : Name) (type value : Expr) : TermElabM Unit := do
  -- The module system strips the bodies of non-exported definitions from the
  -- olean. `addDecl` does not inherit the surrounding `@[expose] public
  -- section`, so without this flag importing modules cannot kernel-reduce the
  -- declared constant (e.g. `checkNode db …` with non-empty hints gets stuck at
  -- `Option.rec (db.get k)`) — the root cause of the CI Part failures on the
  -- first chunk that contains derived rows. `Environment.setExporting` marks
  -- the next `addDecl` as exported (verified by a two-module experiment:
  -- an `addDecl`-ed Nat reduces across the module border only with it).
  modifyEnv fun env => env.setExporting true
  addDecl <| .defnDecl
    { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  modifyEnv fun env => env.setExporting false

/-- Extract the proof directly from Lean 4.35's Bool-reflecting
    Decidable structure. This avoids constructing an equality proof for
    `decide prop = true` and avoids implicit theorem argument inference. -/
private meta def explicitDecideProof (prop : Expr) : MetaM Expr := do
  let inst ← synthInstance (mkApp (mkConst ``Decidable) prop)
  -- Decidable.reflects_decide proves (decide prop).Reflects prop, but
  -- callers need prop itself. Use the standard reflection eliminator:
  -- of_decide_eq_true rfl : prop, with equality checked by the kernel.
  let decideProp := mkAppN (mkConst ``decide) #[prop, inst]
  let hdecide ← mkEqRefl (mkConst ``Bool.true)
  let expected ← mkEq decideProp (mkConst ``Bool.true)
  unless (← isDefEq (← inferType hdecide) expected) do
    throwError "decide proposition did not reduce to true: {expected}"
  pure <| mkAppN (mkConst ``of_decide_eq_true) #[prop, inst, hdecide]

/-- Adds `name : lhs = rhs`, proved by computation and checked by the kernel. -/
private meta def kernelRefl (name : Name) (lhs rhs : Expr) : TermElabM Unit := do
  let ty ← mkEq lhs rhs
  let value ← liftMetaM <| explicitDecideProof ty
  addDecl <| .thmDecl
    { name, levelParams := [], type := ty, value }

/-- A kernel-checked `lhs = true` fact with NO elaborator reduction at all:
`Eq.refl true` hinted to the target type; the kernel alone performs the
conversion (C++ whnf, no defeq-cache growth). Used for the many separator
node checks of the assembly, where `reduce` in the elaborator accumulates
multi-GB whnf caches over the shared database constant. -/
private meta def kernelTrueFact (lhs : Expr) : TermElabM Expr := do
  let target ← mkEq lhs (mkConst ``Bool.true)
  let proof := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  -- Build `@id target proof` directly: `mkExpectedTypeHint` would run an
  -- elaborator `isDefEq` per fact, whose whnf cache over the shared database
  -- constant is the multi-GB memory bomb at 53k nodes. The raw application
  -- is never elaborator-checked; the kernel alone validates it at `addDecl`.
  return mkApp2 (mkConst ``id [0]) target proof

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

/-! ### Single-module full kernel check (V3)

The Part-module architecture (1024 independently compiled chunks) makes the
final Assemble import every Part theorem, whose types each inline their
subtree of the database — doubling the certificate data and OOMing the
assembly process at 4 GB. Instead, this command imports only the Data module
(shared db/tab constants, exposed) plus the Orig Compose theorem and checks
ALL rows in one process: each node fact is `Eq.refl true` hinted to
`checkNode db k c h = true` — no elaborator reduction, no per-node
declarations; the kernel alone performs every conversion in one `addDecl`.
-/

/-- checkTree db t = true for the balanced tree over rows[lo, hi). Ranges of at
most `chunkK` rows become ONE kernel-checked theorem (one addDecl per chunk:
a single addDecl over all 53k rows makes the kernel accumulate every
intermediate reduction inside one declaration check and OOM); above the chunk
size the proof composes subtree theorem constants with `checkTree_node`, which
the kernel only re-checks structurally. -/
private meta partial def checkTreeProofKernel (pre : Name) (db : Expr)
    (rows : Array Row) (lo hi : Nat) : TermElabM (Expr × Expr) := do
  if hi - lo ≤ 1024 then
    let mut (t, p) := (mkConst ``Rup.Db.nil, ← kernelTrueFact
      (mkApp2 (mkConst ``Rup.checkTree) db (mkConst ``Rup.Db.nil)))
    if lo < hi then
      for i in [lo:hi] do
        let r := rows[i]!
        let k := mkNatLit r.key
        let c := natList r.cls
        let h := natList r.hints
        let nc := mkApp4 (mkConst ``Rup.checkNode) db k c h
        let hn ← kernelTrueFact nc
        p := mkAppN (mkConst ``Rup.checkTree_node)
          #[db, k, c, h, t, mkConst ``Rup.Db.nil, hn, p,
            ← kernelTrueFact (mkApp2 (mkConst ``Rup.checkTree) db (mkConst ``Rup.Db.nil))]
        t := mkApp5 (mkConst ``Rup.Db.node) k c h t (mkConst ``Rup.Db.nil)
    let thm := pre.str s!"checkedK_{lo}_{hi}"
    let ty ← mkEq (mkApp2 (mkConst ``Rup.checkTree) db t) (mkConst ``Bool.true)
    addDecl <| .thmDecl { name := thm, levelParams := [], type := ty, value := p }
    return (t, mkConst thm)
  else
    let m := (lo + hi) / 2
    let r := rows[m]!
    let k := mkNatLit r.key
    let c := natList r.cls
    let h := natList r.hints
    let (lt, lp) ← checkTreeProofKernel pre db rows lo m
    let (rt, rp) ← checkTreeProofKernel pre db rows (m + 1) hi
    let nc := mkApp4 (mkConst ``Rup.checkNode) db k c h
    let hn ← kernelTrueFact nc
    let pf := mkAppN (mkConst ``Rup.checkTree_node)
      #[db, k, c, h, lt, rt, hn, lp, rp]
    return (mkApp5 (mkConst ``Rup.Db.node) k c h lt rt), pf)

elab "check_full_task " task:ident n:num w:num : command => do
  let task := task.getId
  let n := n.getNat
  let w := w.getNat
  IO.FS.writeFile "/tmp/fm0" "entered\n"
  let root := (System.FilePath.mk (← getFileName)).parent.getD "." / ".." / ".."
  IO.FS.writeFile "/tmp/fm0.5" "loading\n"
  let (rows, _) ←
    load (root / "certs" / s!"{task}_{n}_{w}.txt") (root / "cnf" / s!"{task}_{n}_{w}.map")
  IO.FS.writeFile "/tmp/fm1" s!"loaded {rows.size}\n"
  IO.eprintln s!"full: {rows.size} rows loaded" *> (← IO.getStderr).flush
  let some empty := rows.find? (·.cls.isEmpty) | throwError "no empty clause"
  liftTermElabM do
    let pre := `Net ++ Name.mkSimple s!"c{task}_{n}_{w}"
    let db := mkConst (pre.str "db")
    let tb := mkConst (pre.str "tab")
    IO.FS.writeFile "/tmp/fm1.5" "building\n"
    let (tree, hcheck) ← checkTreeProofKernel pre db rows 0 rows.size
    IO.FS.writeFile "/tmp/fm2" "built\n"
    let checkTy ← mkEq (mkApp2 (mkConst ``Rup.checkTree) db tree) (mkConst ``Bool.true)
    IO.FS.writeFile "/tmp/fm2.5" "adding checked_full\n"
    addDecl <| .thmDecl
      { name := pre.str "checked_full", levelParams := [], type := checkTy, value := hcheck }
    IO.FS.writeFile "/tmp/fm3" "checked_full added\n"
    IO.eprintln s!"{task}_{n}_{w}: all {rows.size} rows kernel-checked" *> (← IO.getStderr).flush
    let get := mkApp2 (mkConst ``Rup.Db.get) db (mkNatLit empty.key)
    IO.FS.writeFile "/tmp/fm3.5" "empty check\n"
    kernelRefl (pre.str "empty") get
      (← mkAppM ``Option.some #[← mkListLit (mkConst ``Nat) []])
    IO.FS.writeFile "/tmp/fm4" "empty done\n"
    let cnf := mkApp3 (mkConst ``encode) (mkNatLit n) (mkNatLit w)
      (taskExpr task (mkNatLit n))
    -- `orig` is the Compose theorem of the block-wise Orig pipeline; it lives
    -- inside the certificate's own namespace (c{task}_{n}_{w}.orig).
    let origName := pre.str "orig"
    unless (← getEnv).contains origName do
      throwError "import the Orig Compose module declaring {origName} first"
    let pf := mkAppN (mkConst ``Rup.unsat)
      #[cnf, db, tb, mkNatLit empty.key, mkConst (pre.str "checked_full"),
        mkConst origName, mkConst (pre.str "empty")]
    let p := toExpr (n, w)
    let fExpr ← withLocalDecl `n .default (mkConst ``Nat) fun nFV =>
      withLocalDecl `x .default (mkConst ``Nat) fun xFV =>
        mkLambdaFVars #[nFV, xFV] (mkApp (taskExpr task nFV) xFV)
    IO.FS.writeFile "/tmp/fm4.5" "adding unsat\n"
    addDecl <| .thmDecl
      { name := pre.str "unsat", levelParams := [],
        type := mkApp2 (mkConst ``UnsatFor) fExpr p, value := pf }
    IO.FS.writeFile "/tmp/fm5" "unsat added\n"
    IO.eprintln s!"{task}_{n}_{w}: full UNSAT theorem kernel-checked" *> (← IO.getStderr).flush

/-! ### Assemble independently checked LRAT chunks

Every leaf theorem is imported from a separate Lean module/process.  This command
checks only the separator nodes and combines the imported leaf proofs.
-/

private meta partial def assembleChunkProof (pre : Name) (db : Expr)
    (rows : Array Row) (limit lo hi : Nat) : TermElabM Expr := do
  if hi - lo <= limit then
    -- Leaf: its `checked_{lo}_{hi}` theorem is imported from the Part module.
    -- Materialize the leaf tree as a constant so that no parent ever inlines
    -- its rows into the assembled proof term.
    let leafTree := pre.str s!"tree_{lo}_{hi}"
    addDecl <| .defnDecl
      { name := leafTree, levelParams := [], type := mkConst ``Rup.Db,
        value := dbExpr rows lo hi, hints := .opaque, safety := .safe }
    return mkConst (pre.str s!"checked_{lo}_{hi}")
  let m := (lo + hi) / 2
  let r := rows[m]!
  let hl ← assembleChunkProof pre db rows limit lo m
  let hr ← assembleChunkProof pre db rows limit (m + 1) hi
  let leftTree := mkConst (pre.str s!"tree_{lo}_{m}")
  let rightTree := mkConst (pre.str s!"tree_{m + 1}_{hi}")
  let nodeCheck := mkApp4 (mkConst ``Rup.checkNode) db (mkNatLit r.key)
    (natList r.cls) (natList r.hints)
  -- Kernel-only separator check (no elaborator reduce, no per-node decl).
  let hn ← kernelTrueFact nodeCheck
  let pf := mkAppN (mkConst ``Rup.checkTree_node)
    #[db, mkNatLit r.key, natList r.cls, natList r.hints, leftTree, rightTree,
      hn, hl, hr]
  -- Materialize every separator level as tree_/proof_ constants. With 512
  -- leaves the fully inlined assembly term re-embeds the 53k-row database at
  -- every level, needs multi-GB at IR/olean-serialization time and OOM-kills
  -- the process *after* the kernel already accepted everything. Behind
  -- constants the `unsat` proof term is a DAG of ~1000 names, so both the
  -- in-memory term and the serialized module stay linear in the rows.
  let tr := pre.str s!"tree_{lo}_{hi}"
  addDecl <| .defnDecl
    { name := tr, levelParams := [], type := mkConst ``Rup.Db,
      value := mkApp5 (mkConst ``Rup.Db.node) (mkNatLit r.key) (natList r.cls)
        (natList r.hints) leftTree rightTree, hints := .opaque, safety := .safe }
  let pr := pre.str s!"proof_{lo}_{hi}"
  let pty ← mkEq (mkApp2 (mkConst ``Rup.checkTree) db (mkConst tr)) (mkConst ``Bool.true)
  addDecl <| .thmDecl { name := pr, levelParams := [], type := pty, value := pf }
  return mkConst pr

/-- Combine independently checked leaves into the full UNSAT theorem.
The corresponding data module and every generated PartNNN module must be imported first. -/
elab "assemble_certificate_task " task:ident n:num w:num limit:num : command => do
  let task := task.getId
  let n := n.getNat
  let w := w.getNat
  let limit := limit.getNat
  IO.eprintln "assemble: command entered" *> (← IO.getStderr).flush
  let root := (System.FilePath.mk (← getFileName)).parent.getD "." / ".." / ".."
  let (rows, tab) ←
    load (root / "certs" / s!"{task}_{n}_{w}.txt") (root / "cnf" / s!"{task}_{n}_{w}.map")
  IO.eprintln s!"assemble: loaded {rows.size} rows" *> (← IO.getStderr).flush
  let some empty := rows.find? (·.cls.isEmpty) | throwError "no empty clause"
  liftTermElabM do
    let pre := `Net ++ Name.mkSimple s!"c{task}_{n}_{w}"
    IO.eprintln "assemble: starting chunk proof" *> (← IO.getStderr).flush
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
    -- orig is imported from the block-wise Orig modules (the monolithic
    -- `subseq tb origs cnf` kernel check needs the whole CNF in one reduction
    -- and OOMs at n=8); `Net.orig{task}_{n}_{w}` is the Compose theorem that
    -- glues the per-block subseqChunk steps.
    -- `orig` is the Compose theorem of the block-wise Orig pipeline; it lives
    -- inside the certificate's own namespace (c{task}_{n}_{w}.orig).
    let origName := pre.str "orig"
    unless (← getEnv).contains origName do
      throwError "import the Orig Compose module declaring {origName} first"
    let get := mkApp2 (mkConst ``Rup.Db.get) db (mkNatLit empty.key)
    kernelRefl (pre.str "empty") get
      (← mkAppM ``Option.some #[← mkListLit (mkConst ``Nat) []])
    -- Supply every argument of `Rup.unsat` explicitly: `mkAppM` would unify
    -- `checkTree db dbExprFull =?= checkTree db db` in the elaborator with a
    -- defeq cache over the whole 53k-node database (multi-GB, OOM).
    let pf := mkAppN (mkConst ``Rup.unsat)
      #[cnf, db, tb, mkNatLit empty.key, hcheck, mkConst origName,
        mkConst (pre.str "empty")]
    let p := toExpr (n, w)
    let fExpr ← withLocalDecl `n .default (mkConst ``Nat) fun nFV =>
      withLocalDecl `x .default (mkConst ``Nat) fun xFV =>
        mkLambdaFVars #[nFV, xFV] (mkApp (taskExpr task nFV) xFV)
    addDecl <| .thmDecl
      { name := pre.str "unsat", levelParams := [],
        type := mkApp2 (mkConst ``UnsatFor) fExpr p, value := pf }
    IO.eprintln s!"{task}_{n}_{w}: assembled and kernel-checked full UNSAT theorem"
    (← IO.getStderr).flush

/-! ### Kernel-checked Orig steps

Each Orig step theorem states that scanning one block of `encode n w f`
consumes the needle down to a known drop offset (or exhausts it inside the
block). The Python match plan that picks the offsets is untrusted: the kernel
alone reduces `subseqChunk` against the shared, imported database constant. -/

/-- One block of `encode n w f`, as addressed by the Orig step commands.
The block tag is a plain identifier (`hidden`/`input`/`output`/`truelit`), not a
parser keyword: `syntax "hidden" num ...` registers `hidden` in the *global* token
table that every importing module inherits, which breaks all downstream uses of
`hidden` and `output` as identifiers — e.g. the `where` clauses of the `Network`
structure instances in `Net.Compare`/`Net.Compare8`. The surface syntax of the
Orig step commands is unchanged. -/
declare_syntax_cat origBlock
syntax ident num : origBlock
syntax ident : origBlock

/-- How one Orig step ends: the needle survives with a new drop offset, or it
runs out inside the block. Same identifier discipline as `origBlock`: `to` and
`exhausted` must not become global keywords either. -/
declare_syntax_cat origStepEnd
syntax ident num : origStepEnd
syntax ident : origStepEnd

elab "orig_step_task " task:ident n:num w:num b:num "(" blk:origBlock ")"
    kIn:num fin:origStepEnd : command => do
  let task := task.getId
  let n := n.getNat
  let w := w.getNat
  let b := b.getNat
  let kIn := kIn.getNat
  let kOut ←
    match fin with
    | `(origStepEnd| $e:ident $k:num) =>
        if e.getId == `to then pure (some k.getNat)
        else throwError "unknown step end"
    | `(origStepEnd| $e:ident) =>
        if e.getId == `exhausted then pure none
        else throwError "unknown step end"
    | _ => throwError "unknown step end"
  let nLit := mkNatLit n
  let wLit := mkNatLit w
  -- the block expression, mirroring emit_orig_pipeline.block_src
  let block : Expr ←
    match blk with
    | `(origBlock| $tag:ident $j:num) =>
        match tag.getId with
        | `hidden => pure <| mkApp2 (mkConst ``Net.hiddenShape) nLit (mkNatLit j.getNat)
        | `input =>
            pure <| mkApp4 (mkConst ``Net.inputBlock) nLit wLit (taskExpr task nLit)
              (mkNatLit j.getNat)
        | _ => throwError "unknown block"
    | `(origBlock| $tag:ident) =>
        match tag.getId with
        | `output => pure <| mkApp (mkConst ``Net.outputShape) wLit
        | `truelit =>
            liftTermElabM <| do
              let lit ← mkListLit (mkConst ``Nat) [mkConst ``Net.trueLit]
              mkListLit (mkConst ``Rup.Clause) [lit]
        | _ => throwError "unknown block"
    | _ => throwError "unknown block"
  liftTermElabM do
    let pre := `Net ++ Name.mkSimple s!"c{task}_{n}_{w}"
    let tab := mkConst (pre.str "tab")
    let origs := mkApp2 (mkConst ``Rup.Db.origs) (mkConst (pre.str "db"))
      (← mkListLit (mkConst ``Rup.Clause) [])
    let needle :=
      if kIn == 0 then origs
      else mkApp3 (mkConst ``List.drop [0]) (mkConst ``Rup.Clause) (mkNatLit kIn) origs
    -- all level parameters of List/Option are 0 here (Clause : Type 0);
    -- manual mkApp does not infer them like mkAppM would. `Option.some`'s
    -- implicit α is the ELEMENT type (List Clause), not the option type.
    let clTy := mkApp (mkConst ``List [0]) (mkConst ``Rup.Clause)
    let optTy := mkApp (mkConst ``Option [0]) clTy
    let rhs : Expr :=
      match kOut with
      | some k =>
        -- `drop 0` would not match the next step's un-dropped needle syntactically
        if k == 0 then mkApp2 (mkConst ``Option.some [0]) clTy origs
        else mkApp2 (mkConst ``Option.some [0]) clTy
          (mkApp3 (mkConst ``List.drop [0]) (mkConst ``Rup.Clause) (mkNatLit k) origs)
      | none => mkApp (mkConst ``Option.none [0]) clTy
    let lhs := mkApp3 (mkConst ``Rup.subseqChunk) tab needle block
    let ty ← mkEq lhs rhs
    -- raw `@id ty (Eq.refl _)`: the kernel alone performs the conversion, so
    -- no elaborator whnf cache is grown over the shared database constant.
    let pf := mkApp2 (mkConst ``Eq.refl [1]) optTy rhs
    addDecl <| .thmDecl
      { name := pre.str s!"origStep{b}", levelParams := [], type := ty,
        value := mkApp2 (mkConst ``id [0]) ty pf }
    IO.eprintln s!"{task}_{n}_{w}: orig step {b} kernel-checked"
    (← IO.getStderr).flush

end Net
