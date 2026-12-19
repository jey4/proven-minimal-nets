module
public import Net.Encode
public import Net.Tasks

@[expose] public section

open Net

def dimacs (n w : Nat) (f : Nat → Bool) : String × String := Id.run do
  let clauses := encode n w f
  -- Collect variables and assign a dense DIMACS numbering.
  let vars := (clauses.flatMap (fun c => c.map (fun l => l / 2))).eraseDups
  let idx := vars.zipIdx.map (fun (v, i) => (v, i + 1))
  let find (v : Nat) : Nat :=
    (idx.find? (fun p => p.1 == v)).map (fun p => p.2) |>.getD 0
  let denseLit (l : Nat) : Int :=
    if l % 2 == 0 then Int.ofNat (find (l / 2))
    else -(Int.ofNat (find (l / 2)))
  let header := s!"p cnf {vars.length} {clauses.length}\n"
  let body := String.join (clauses.map (fun c =>
    String.join (c.map (fun l => toString (denseLit l) ++ " ")) ++ "0\n"))
  let mapping := String.join (idx.map (fun (v, d) => s!"{d} {v}\n"))
  return (header ++ body, mapping)

def task (name : String) (n w : Nat) (f : Nat → Bool) : IO Unit := do
  let (cnf, mapping) := dimacs n w f
  IO.FS.writeFile s!"cnf/{name}.cnf" cnf
  IO.FS.writeFile s!"cnf/{name}.map" mapping
  IO.println s!"wrote {name}: n={n} w={w}"

/-- Each named task: a function `n ↦ (Nat → Bool)` (the Boolean function of `n` input bits). -/
def allTasks : List (String × (Nat → Nat → Bool)) :=
  [("parity", fun n x => parity n x),
   ("majority", fun n x => majority n x),
   ("gt2", fun n x => gt2 (n / 2) x),
   ("sumhigh", fun n x => sumHighBit (n / 2) x)]

/-- `lake exe export <taskname> <n> <w0> <w1> ...` writes DIMACS files for each width. -/
def main (args : List String) : IO Unit := do
  IO.FS.createDirAll "cnf"
  match args with
  | [] =>
    for n in [3, 4, 5] do
      for w in List.range n do
        if w ≥ 1 then
          task s!"{n}_{w}" n w (fun x => parity n x)
  | name :: nStr :: wStrs =>
    let some f := (allTasks.find? (fun p => p.1 == name)).map (fun p => p.2)
      | IO.eprintln s!"unknown task {name}"; return
    let some n := nStr.toNat?
      | IO.eprintln s!"bad n {nStr}"; return
    for wStr in wStrs do
      let some w := wStr.toNat?
        | IO.eprintln s!"bad w {wStr}"; continue
      task s!"{name}_{n}_{w}" n w (f n)
  | _ => IO.eprintln "usage: export [<taskname> <n> <w0> <w1> ...]"
