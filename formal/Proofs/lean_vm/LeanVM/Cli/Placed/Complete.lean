import LeanVM.Cli.Placed.Print
import LeanVM.Cli.Placed.Sound
import LeanVM.Compiler.Check.Complete.Check

/-!
# The completeness check of a large function, in pieces

`completePieces` gives the declarations that end in `complete{j} : CompleteE ...` for function `j`: one kernel check a
piece (`Check/Complete/Pieces.lean`), from a literal state to a literal state. The states are those of the walk `ckL`,
run here on each piece as the kernel runs it. Nothing written is trusted.
-/

open LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Compiler LeanVM.Guest.Compiled.GuestInput LeanVM.Cli
open LeanVM.Compiler.CheckC

namespace GuestPlaced

/-! ## The table of instructions -/

structure Defs where
  /-- How often each new cell is computed with each code. -/
  code : Std.HashMap Nat (List (Nat × Nat)) := {}
  words : Array Nat := #[]
  /-- The cells written on some path. -/
  written : Std.HashSet Nat := {}
  /-- How often each load is made, by its cell and its code. -/
  loads : Std.HashMap (Nat × Nat) Nat := {}

/-- `k` more computations of the cell `c` with the code `v`. -/
def Defs.add (d : Defs) (c v k : Nat) : Defs :=
  let l := d.code.getD c []
  let l := match l.lookup v with
    | some n => (v, n + k) :: l.filter (·.1 != v)
    | none => (v, k) :: l
  if v < 2 ^ 68 then { d with code := d.code.insert c l } else d

/-- The cell `c` is computed with the code `v`: its definition where no path has written it. -/
def Defs.put (d : Defs) (c v : Nat) : Defs :=
  if d.written.contains c then d else { d.add c v 1 with written := d.written.insert c }

/-- The weight of a load that only the table can have. -/
def tabled : Nat := 2 ^ 32

/-- The code the table has at the cell `c`: the most frequent, for the walk lists the others, or the mark that it lists
all (`Tabs.lists`), where two loads should be in the table. -/
def Defs.at (d : Defs) (c : Nat) : Nat :=
  let l := d.code.getD c []
  if 1 < l.countP (tabled ≤ ·.2) then 7 else (l.foldl (fun a b => if a.2 < b.2 then b else a) (0, 0)).1

/-- The definitions an instruction gives (`Tabs.dec`). -/
def Defs.op (d : Defs) (o : LOp) : Defs :=
  match o with
  | .set c (.const x 0 0) => d.put c (8 * x + 1)
  | .set c (.const x y z) =>
      let w := x + 2 ^ 64 * y + 2 ^ 128 * z
      let i := (d.words.idxOf? w).getD d.words.size
      let d := if i < d.words.size then d else { d with words := d.words.push w }
      d.put c (8 * i + 5)
  | .mul a b c => d.put c (enc 0 a b)
  | .xor a b c => d.put c (enc 2 a b)
  | .deref q _ _ .fp => (d.put q 6).put (q + 1) 3
  | .deref p o c .cell =>
      let v := enc 4 p o
      { d.put c v with loads := d.loads.insert (c, v) (d.loads.getD (c, v) 0 + 1) }
  | _ => d

mutual
partial def defsS (d : Defs) : PStmt → Defs
  | .op _ o => d.op o
  | .ite _ _ _ _ z _ _ _ n => defsArms d [z, n]
  | .chain _ _ _ _ _ _ _ st => st.foldl defsArms d
  | _ => d
partial def defsB (d : Defs) (b : List PStmt) : Defs := b.foldl defsS d
partial def defsArms (d : Defs) (as : List (List PStmt)) : Defs :=
  let (d1, w) := as.foldl (fun (d1, w) a =>
    let d1 := defsB { d1 with written := d.written } a
    (d1, d1.written.fold (·.insert ·) w)) (d, d.written)
  { d1 with written := w }
end

/-- A tree on the low bits of the leaf's number. -/
partial def treeOf : List Nat → T
  | [] => .leaf 0
  | [x] => .leaf x
  | l =>
      let l := l.zipIdx
      .node (treeOf ((l.filter (·.2 % 2 == 0)).map (·.1))) (treeOf ((l.filter (·.2 % 2 == 1)).map (·.1)))

/-- `n` entries of `w` bits, `q` a leaf. -/
def tableTree (get : Nat → Nat) (n w q : Nat) : T :=
  let leaves := (List.range (max 1 ((n + q - 1) / q))).map fun j =>
    (List.range q).foldl (fun a i => a + get (q * j + i) <<< (w * i)) 0
  let d := ((List.range 32).find? fun d => leaves.length ≤ 2 ^ d).getD 32
  treeOf (leaves ++ List.replicate (2 ^ d - leaves.length) 0)

mutual
/-- The loads of the core, each the cell it is placed in and its code. -/
partial def loadsS (P : PlaceTable) (acc : Array (Nat × Nat)) : Stmt → Array (Nat × Nat)
  | .atom (.load d p off) =>
      let y := P.code p.idx
      acc.push (P.code d.idx, enc 4 (base y) (shift y + off))
  | .ite _ z n => loadsB P (loadsB P acc z) n
  | .match_ _ arms => arms.foldl (loadsB P) acc
  | _ => acc
partial def loadsB (P : PlaceTable) (acc : Array (Nat × Nat)) (b : List Stmt) : Array (Nat × Nat) :=
  b.foldl (loadsS P) acc
end

/-- The table of the function's defining instructions, with a registered loop helper's own pointer. The walk lists
no load into a written cell it does not find marked: if a later core statement repeats it without an instruction, the
table has it. -/
def tabsOf (loops : Loops) (f : FnData) : Tabs := Id.run do
  let mut d := defsB {} f.pf.fn.body
  let mut left := d.loads
  for (c, v) in loadsB f.tab #[] f.tf.core.body do
    match left.getD (c, v) 0 with
    | 0 => if d.loads.contains (c, v) && ((d.code.getD c []).lookup v).isNone then d := d.add c v tabled
    | n + 1 => left := left.insert (c, v) n
  if (loops[f.tf.core.id]?).any (·.registered) then d := d.add (2 + f.tf.core.params.length) 3 1
  let d1 := d
  return ⟨tableTree (d1.at) f.pf.fn.frameSize 68 256,
    tableTree (fun i => d1.words.getD i 0) d1.words.size 192 32⟩

def pTree : T → String
  | .leaf n => s!"(.leaf ({nhex n}))"
  | .node l r => s!"(.node {pTree l} {pTree r})"

/-- `tD{j}`, the table of the function's defining instructions. -/
def pTabs (j : Nat) (t : Tabs) : String :=
  s!"noncomputable def tD{j} : CheckC.Tabs :=\n  ⟨data% {pTree t.c},\n    data% {pTree t.w}⟩\n\n"

/-! ## The pieces -/

def pDef : Def → String
  | .const a b c => s!".const {a} {b} {c}"
  | .mul a b => s!".mul {a} {b}"
  | .xor a b => s!".xor {a} {b}"
  | .load p o => s!".load {p} {o}"
  | .fpw => ".fpw"
  | .self => ".self"
def pSm : Sm → String
  | .ret => ".ret"
  | .fall W L K => s!"(.fall ({nhex W}) ({nhex L}) ({nhex K}))"
def pLeave : Leave → String
  | .fall => ".fall"
  | .join a b c => s!"(.join {a} {b} {c})"
  | .next x a b c => s!"(.next {pV x} {a} {b} {c})"
  | .exit ed => s!"(.exit {ed})"

/-- A function of more instructions is checked in pieces. -/
def maxWhole : Nat := 1500
/-- A piece of a block has about this many instructions. -/
def maxPiece : Nat := 2500
/-- A pass over the core reads statements placed as at most this many, but for a single statement. -/
def maxPass : Nat := 8000

/-- What is written: the literals, the checks with their weights, the glue, last declaration first. -/
structure PieceOut where
  states : String := ""
  checks : Array (Nat × String) := #[]
  glue : List String := []
  /-- The runs of the core's statements: the first, their number, their instructions. -/
  runs : Array (Nat × Nat × Nat) := #[]
  count : Nat := 0

abbrev PieceM := StateT PieceOut (Except String)

structure PieceCtx where
  j : Nat
  parts : List Part
  e : Env

def addCheck (n : Nat) (s : String) : PieceM Unit := modify fun o => { o with checks := o.checks.push (n, s) }
def addGlue (s : String) : PieceM Unit := modify fun o => { o with glue := s :: o.glue }
def addState (u : String) (W L K : Nat) (F D : String) : PieceM Unit := modify fun o =>
  { o with states := o.states ++ s!"noncomputable def u{u} : CSt := ⟨{nhex W}, {nhex L}, {nhex K}, {F}, {D}⟩\n\n" }
def addRun (x : Nat × Nat × Nat) : PieceM Unit := modify fun o => { o with runs := o.runs.push x }
def fresh (c : PieceCtx) : PieceM String :=
  modifyGet fun o => (s!"{c.j}_{o.count}", { o with count := o.count + 1 })
def newState (c : PieceCtx) (s : CSt) : PieceM String := do
  let u ← fresh c
  addState u s.W s.L s.K (nhex s.F) (pList (s.D.map fun (n, d) => s!"({n}, {pDef d})"))
  return u

/-- The selector of a `match`. -/
def selOf : Stmt → Option V
  | .match_ x _ => some x
  | _ => none

/-- The fewest statements the walk takes from `st`: a statement can read the ones after it, a chain spans several. -/
def nextStep (e : Env) (st : CSt) (ss : List Stmt) (ps : List PStmt) : Option (Nat × Res) :=
  (List.range ss.length).findSome? fun n => (ckL e (ss.take (n + 1)) st ps).map fun r => (n + 1, r)

/-- A run of arms: its proof. The names of the arms and of their blocks are `aT`, `bT`. -/
def runOf (c : PieceCtx) (s : CSt) (ex exl : Leave) (us nm aT bT : String) (arms : List (List Stmt))
    (blocks : List (List PStmt)) : PieceM String := do
  let some m := ckRun c.e ex exl arms blocks s | throw s!"{c.j}: arms {nm}"
  addCheck (armsSize blocks) s!"kernel_rfl r{nm} : \
    runB e{c.j} {pLeave ex} {pLeave exl} {aT} {bT} u{us} {pSm m} = true\n\n"
  return s!"(.of_check r{nm})"

/-- A chain to be cut in stages is next. -/
def isBig : List PStmt → Bool
  | s@(.chain ..) :: _ => maxSlice < stmtSize s
  | _ => false

/-- What follows a piece. -/
inductive Next where
  | piece
  | chain
  | done

/-- How many of the statements `ss`, from the drained state `st`, make the next piece, `n` of `w` instructions taken. -/
partial def pieceOf (e : Env) (n w : Nat) (st : CSt) (ss : List Stmt) (ps : List PStmt) :
    Except String (Nat × Next) := do
  if isBig ps && (ss.head?.bind selOf).isSome then return (n, .chain)
  let some (k, r) := nextStep e st ss ps | throw s!"no step after {n} statements"
  let left := match r with | .ret => [] | .fall _ ps1 => ps1
  let w1 := w + blockSize (ps.take (ps.length - left.length))
  match r with
  | .ret => return if n > 0 && maxPiece * 5 / 4 < w1 then (n, .piece) else (n + ss.length, .done)
  | .fall st ps1 =>
    if n > 0 && maxPiece < w1 then return (n, .piece)
    pieceOf e (n + k) w1 st (ss.drop k) ps1

mutual
/-- The body from the statement `i`, placed from the `A`th on, in the state `st` named `u`. -/
partial def bodyFrom (c : PieceCtx) (i A : Nat) (u : String) (st : CSt) (ss : List Stmt) (ps : List PStmt) :
    PieceM Unit := do
  let j := c.j
  let e := c.e
  let core (i : Nat) := s!"(cb{j}.drop {i})"
  let code (A : Nat) := s!"(body{j}.drop {A})"
  let d := drain e ps st
  let (n, next) ← match pieceOf e 0 0 d.1 ss d.2 with
    | .ok x => pure x
    | .error m => throw s!"{j}, statement {i}: {m}"
  if let .done := next then
    let w := blockSize ps
    addRun (i, n, w)
    addCheck w s!"kernel_rfl w{u} : retB (ckL e{j} {core i} u{u} {code A}) = true\n\n"
    addGlue s!"theorem en{u} : Walks e{j} {core i} u{u} {code A} .ret := Walks.last w{u}\n\n"
    return
  if n == 0 && d.2.length == ps.length then return ← chainFrom c i A u st ss ps
  let some (.fall st1 ps1) := ckL e (ss.take n) st ps | throw s!"{j}: the piece at statement {i}"
  let k := ps.length - ps1.length
  let w := blockSize (ps.take k)
  let u1 ← newState c st1
  addCheck w s!"theorem w{u} : leftAt u{u1} (ckL e{j} ({core i}.take {n}) u{u} {code A}) = some {code (A + k)} := by \
    kernel_rfl\n\n"
  if n > 0 then addRun (i, n, w)
  addGlue s!"theorem en{u} : Walks e{j} {core i} u{u} {code A} .ret := Walks.seg {n} w{u} en{u1}\n\n"
  bodyFrom c (i + n) (A + k) u1 st1 (ss.drop n) ps1

/-- The same where a chain is next, cut in its stages. -/
partial def chainFrom (c : PieceCtx) (i A : Nat) (u : String) (st : CSt) (ss : List Stmt) (ps : List PStmt) :
    PieceM Unit := do
  let j := c.j
  let e := c.e
  let .chain hs jn lx entry one sfp firsts Sg :: ps1 := ps | throw "chain"
  let mine : Part → Bool := fun p => match p with
    | .chain _ (.chain _ jn1 _ _ _ _ f1 _) _ _ => jn1 == jn && f1 == firsts
    | _ => false
  let some (.chain cn _ _ sts) := c.parts.find? mine | throw s!"{j}: a chain without its slices"
  let k := Sg.length
  let some x0 := ss.head?.bind selOf | throw "match"
  let some sh := headC e x0 st jn lx entry one sfp | throw s!"{j}: the head of the chain at {i}"
  addState s!"{u}_0" sh.W sh.L sh.K s!"u{u}.F" s!"u{u}.D"
  let gs := pList ((List.range k).map fun g => s!"g{cn}_{g}")
  let mut txt := s!"theorem hp{u} : body{j}.drop {A} = .chain {pHints hs} {jn} {lx} {entry} {one} {sfp} \
    {pNats firsts} {gs} :: body{j}.drop {A + 1} := by kernel_rfl\n\n" ++
    s!"theorem hh{u} : isSt u{u}_0 (headC e{j} {pV x0} u{u} {jn} {lx} {entry} {one} {sfp}) = true := by \
      kernel_rfl\n\n"
  let mut s := sh
  let mut rest := ss
  let mut un := s!"{u}_0"
  for (blocks, g) in Sg.zipIdx do
    let .match_ x arms :: rest1 := rest | throw "stage"
    let ig := i + g
    addRun (ig, 1, armsSize blocks)
    let nx := rest1.head?.bind selOf
    let (ex, exl) ← if g + 1 == k then pure (Leave.join jn one sfp, Leave.fall) else match nx with
      | some x1 => pure (Leave.next x1 (firsts.getD (g + 1) 0) one sfp, Leave.next x1 (firsts.getD (g + 1) 0) one sfp)
      | none => throw "next stage"
    let us := un
    let aT := s!"(armsAt cb{j} {ig})"
    let sl := sts.getD g []
    let mut c0 := 0
    let mut runs : List (Nat × Nat × String) := []
    for (p, q) in sl.zipIdx do
      let .arms _ _ bs := p.slice | throw "arms"
      let l := bs.length
      let end_ := q + 1 == sl.length
      let r ← runOf c s ex (if end_ then exl else ex) us p.name (if end_ then s!"({aT}.drop {c0})"
        else s!"(({aT}.drop {c0}).take {l})")
        s!"b{p.name}" (if end_ then arms.drop c0 else (arms.drop c0).take l) bs
      runs := (c0, l, r) :: runs
      c0 := c0 + l
    let some (.fall W L K) := ckRun e ex exl arms blocks s | throw "a stage that returns"
    let term := match runs with
      | [] => ""
      | (_, _, r) :: rs => rs.foldl (fun (t : String) ((a, l, r) : Nat × Nat × String) =>
          s!"(.seg (a := {a}) {l} {r} (by kernel_rfl) {t})") s!"(.flat {r})"
    un ← if g + 1 < k then pure s!"{u}_{g + 1}" else fresh c
    addState un W L K s!"u{us}.F" s!"u{us}.D"
    txt := txt ++ s!"theorem rn{us} : Runs e{j} {pLeave ex} {pLeave exl} {aT} g{cn}_{g} u{us} \
      (.fall u{un}.W u{un}.L u{un}.K) :=\n  Runs.cast (as := {aT}.drop 0) {term} (by kernel_rfl)\n\n" ++
      s!"theorem hd{j}_{ig} : cb{j}.drop {ig} = .match_ {pV x} {aT} :: cb{j}.drop {ig + 1} := by kernel_rfl\n\n"
    if g + 1 < k then
      if let some x1 := nx then
        txt := txt ++ s!"theorem nx{j}_{ig} : CheckC.nextSel (cb{j}.drop {ig + 1}) = some {pV x1} := by kernel_rfl\n\n"
    s := { s with W := W, L := L, K := K }
    rest := rest1
  let stages := String.join ((List.range (k - 1)).map fun g => s!"(.next hd{j}_{i + g} nx{j}_{i + g} rn{u}_{g} ") ++
    s!"(.last hd{j}_{i + k - 1} rn{u}_{k - 1} en{un})" ++ String.join (List.replicate (k - 1) ")")
  addGlue (txt ++ s!"theorem en{u} : Walks e{j} (cb{j}.drop {i}) u{u} (body{j}.drop {A}) .ret := by\n  rw [hp{u}]\n  \
    exact Walks.into hd{j}_{i} hh{u} (by kernel_rfl) {stages}\n\n")
  bodyFrom c (i + k) (A + 1) un s rest ps1
end

/-- The cells of the instructions, slice by slice: the proof for the body. -/
def cellsOf (c : PieceCtx) (size : Nat) : PieceM String := do
  let one (n s f : String) (w : Nat) : PieceM Unit :=
    addCheck (w / 8) s!"kernel_rfl bl{n} : {f} {size} {s} = true\n\n"
  if c.parts.isEmpty then
    one s!"{c.j}" s!"body{c.j}" "blB" maxSlice
    return s!"bl{c.j}"
  let mut t := s!"(blB_nil {size})"
  for p in c.parts.reverse do
    match p with
    | .block p => one p.name s!"b{p.name}" "blB" p.size; t := s!"(blB_cons _ bl{p.name} {t})"
    | .chain _ _ _ sts =>
      let mut q := s!"(sgB_nil {size})"
      for st in sts.reverse do
        let mut r := s!"(arB_nil {size})"
        for p in st.reverse do
          one p.name s!"b{p.name}" "arB" p.size
          r := s!"(arB_cons _ bl{p.name} {r})"
        q := s!"(sgB_cons _ {r} {q})"
      t := s!"(blB_cons _ (blB_chain _ (by decide +kernel) {q}) {t})"
  return t

/-- The passes over the core: the frame addresses, and the temporaries' cells, added to the header's. -/
def passesOf (c : PieceCtx) (body : List Stmt) : PieceM (String × String) := do
  let j := c.j
  let mut runs : Array (Nat × Nat × Nat) := #[]
  for (i, n, w) in (← get).runs do
    match runs.back? with
    | some (i0, n0, w0) => runs := if w0 + w ≤ maxPass then runs.pop.push (i0, n0 + n, w0 + w) else runs.push (i, n, w)
    | none => runs := runs.push (i, n, w)
  let mut W := header
  let mut stop := 0
  for (i, n, w) in runs do
    let some W1 := CheckC.tmpSet c.e (Stmt.tmpsList ((body.drop i).take n)) W | throw "temporaries"
    addCheck (w / 4) <|
      s!"kernel_rfl ad{j}_{i} : addrL e{j} ((cb{j}.drop {i}).take {n}) = true\n\n" ++
      s!"kernel_rfl tm{j}_{i} : setB ({nhex W1}) (tmpSet e{j} (Stmt.tmpsList ((cb{j}.drop {i}).take {n})) ({nhex W})) \
        = true\n\n"
    W := W1
    stop := i + n
  let mut ad := s!"(by kernel_rfl : addrL e{j} (cb{j}.drop {stop}) = true)"
  let mut tm := s!"(.last (by decide +kernel : setB ({nhex W}) (tmpSet e{j} (Stmt.tmpsList (cb{j}.drop {stop})) \
    ({nhex W})) = true))"
  for (i, n, _) in runs.reverse do
    ad := s!"(addrL_at (a := {i}) {n} ad{j}_{i} {ad})"
    tm := s!"(.seg (a := {i}) {n} tm{j}_{i} {tm})"
  return (ad, tm)

/-- `ta{j}`: the temporaries of the function have cells of their own. -/
def tmpsApartText (j : Nat) : String := s!"theorem ta{j} : Complete.tmpsApartB tf{j} pf{j} = true := ap{j}.apart\n\n"

/-- The declarations of the pieces are in their own namespace. -/
def inPieces (s : String) : String :=
  "namespace Pieces\n\nopen LeanVM.Core.Memory LeanVM.Compiler.CheckC\n\n" ++ s ++ "end Pieces\n\n"

/-- What the check of the function `f` is given (`Complete.givenOf`). -/
def givenOf (loops : Loops) (slots : List KVal) (shared : List (List FnId × Nat)) (f : FnData) (t : Tabs) : Given :=
  ⟨f.tab, t, fun i => (loops[i]?).any (·.registered), shared,
    (constsOf loops f.tf.core.id).map fun y => (y.1, limbsOf y.2), if f.tf.core.id == 1 then slots else []⟩

/-- The completeness checks of the function `f`, in pieces. -/
def completePieces (loops : Loops) (slots : List KVal) (shared : List (List FnId × Nat)) (f : FnData) (t : Tabs) :
    Except String (List Chunk) := do
  let j := f.j
  let fn := f.tf.core
  let c : PieceCtx := ⟨j, f.parts, envOf (givenOf loops slots shared f t) fn f.pf.fn⟩
  let e := c.e
  let some W := tmpSet e (Stmt.tmpsList fn.body) header | throw "temporaries"
  let some s := initC e fn.params W | throw "parameters"
  let all : PieceM String := do
    let u ← newState c s
    bodyFrom c 0 0 u s fn.body f.pf.fn.body
    let bl ← cellsOf c e.size
    let (ad, tm) ← passesOf c fn.body
    return (s!"theorem bl{j}_all : blB {e.size} body{j} = true :=\n  {bl}\n\n" ++
      s!"theorem ad{j}_all : addrL e{j} (cb{j}.drop 0) = true :=\n  {ad}\n\n" ++
      s!"theorem tm{j} : TmpsL e{j} (cb{j}.drop 0) header ({nhex W}) :=\n  {tm}\n\n" ++
      s!"theorem ck{j} : Checked G{j} tf{j}.core pf{j}.fn :=\n  check_of (e := e{j}) (by kernel_rfl) (by kernel_rfl) \
        bl{j}_all ad{j}_all tm{j} (by kernel_rfl) en{u}\n\n")
  let (fin, o) ← all.run {}
  let ctx := s!"/-! ## Function {j}, `{f.name}` -/\n\n" ++ pTabs j t ++
    inPieces (s!"/-- What the check of function {j} is given. -/\nnoncomputable def G{j} : Given :=\n  \
      Complete.givenOf loopsG slotsG.vals (tablesEnd outsG) tf{j}.core.id tab{j} tD{j}\n\n" ++
      s!"noncomputable def e{j} : CheckC.Env :=\n  \
        ⟨tab{j}, tD{j}, {e.size}, {e.id}, {e.nargs}, G{j}.reg, G{j}.shared, G{j}.kcs, G{j}.tabs⟩\n\n" ++
      s!"noncomputable def cb{j} : List Stmt := tf{j}.core.body\n\n" ++ o.states)
  let checks := o.checks.toList.map fun (n, s) => (⟨j, n, inPieces s, false⟩ : Chunk)
  return ⟨j, 0, ctx, false⟩ :: checks ++
    [⟨j, 0, tmpsApartText j ++ inPieces (String.join o.glue ++ fin) ++
      s!"theorem complete{j} : CompleteE ⟨{j}, tf{j}, pf{j}⟩ :=\n  \
        Complete.cplChecked_of ta{j} (by kernel_rfl) Pieces.ck{j}\n\n",
      true⟩]

/-- The completeness checks of the function `f`, run first under `run`. -/
def completeChunks (loops : Loops) (slots : List KVal) (shared : List (List FnId × Nat)) (run : Bool) (f : FnData) :
    Except String (List Chunk) :=
  let j := f.j
  let t := tabsOf loops f
  if maxWhole < f.size then completePieces loops slots shared f t else
  if run && !checkC (givenOf loops slots shared f t) f.tf.core f.pf.fn then
    .error s!"{f.name}: the completeness check of function {j}: `--one {j}` writes it, for explain-check.py" else
  .ok [⟨j, f.size, tmpsApartText j ++ pTabs j t ++
    s!"kernel_rfl ck{j} : CheckC.checkC (givenOf loopsG slotsG.vals (tablesEnd outsG) tf{j}.core.id tab{j} tD{j}) \
        tf{j}.core pf{j}.fn = true\n\n" ++
    s!"theorem complete{j} : CompleteE ⟨{j}, tf{j}, pf{j}⟩ :=\n  \
      cplChecked_of_check (tf := tf{j}) (pf := pf{j}) (tb := tD{j}) ta{j} rfl ck{j}\n\n", true⟩]

end GuestPlaced
