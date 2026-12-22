import LeanVM.Cli.Placed.Print
import LeanVM.Cli.Placed.Sound
import LeanVM.Compiler.Check.Complete.Check

/-!
# The completeness check of a large function, in pieces

`completePieces` gives the declarations that end in `complete{j} : CompleteE ...` for function `j`: one kernel check a
piece (`Check/Complete/Fast/Pieces.lean`), from a literal state to a literal state. The states are those of the walk of
`checkC`, run natively, as the fast check writes them on its table of instructions. Nothing written is trusted.
-/

open LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Compiler LeanVM.Guest.Compiled.GuestInput LeanVM.Cli
open LeanVM.Compiler.CheckC

namespace GuestPlaced

/-! ## The table of instructions -/

structure Defs where
  code : Std.HashMap Nat Nat := {}
  words : Array Nat := #[]

/-- The entry of the cell an instruction defines, the first in reading order (`Check/Complete/Fast/Tab.lean`). -/
def Defs.op (d : Defs) (o : LOp) : Defs :=
  let put (d : Defs) (c v : Nat) : Defs :=
    if v < 2 ^ 68 && !d.code.contains c then { d with code := d.code.insert c v } else d
  match o with
  | .set c (.const x 0 0) => put d c (8 * x + 1)
  | .set c (.const x y z) =>
      let d := { d with words := d.words.push (x + 2 ^ 64 * y + 2 ^ 128 * z) }
      put d c (8 * (d.words.size - 1) + 5)
  | .mul a b c => put d c (8 * (a + 2 ^ 20 * b))
  | .xor a b c => put d c (8 * (a + 2 ^ 20 * b) + 2)
  | .deref q _ _ .fp => put d (q + 1) 3
  | .deref p o c .cell => put d c (8 * (p + 2 ^ 20 * o) + 4)
  | _ => d

mutual
partial def defsS (d : Defs) : PStmt → Defs
  | .op _ o => d.op o
  | .ite _ _ _ _ z _ _ _ n => defsB (defsB d z) n
  | .chain _ _ _ _ _ _ _ st => st.foldl (fun d as => as.foldl defsB d) d
  | _ => d
partial def defsB (d : Defs) (b : List PStmt) : Defs := b.foldl defsS d
end

/-- A tree on the low bits of the leaf's number. -/
partial def pTree : List Nat → String
  | [] => "(.leaf 0)"
  | [x] => s!"(.leaf ({nhex x}))"
  | l =>
      let l := l.zipIdx
      s!"(.node {pTree ((l.filter (·.2 % 2 == 0)).map (·.1))} {pTree ((l.filter (·.2 % 2 == 1)).map (·.1))})"

/-- `n` entries of `w` bits, `q` a leaf. -/
def pTable (get : Nat → Nat) (n w q : Nat) : String :=
  let leaves := (List.range (max 1 ((n + q - 1) / q))).map fun j =>
    (List.range q).foldl (fun a i => a + get (q * j + i) <<< (w * i)) 0
  let d := ((List.range 32).find? fun d => leaves.length ≤ 2 ^ d).getD 32
  pTree (leaves ++ List.replicate (2 ^ d - leaves.length) 0)

/-- `tD{j}`, the table of the function's defining instructions. -/
def pDefs (f : FnData) (d : Defs) : String :=
  s!"noncomputable def tD{f.j} : CheckC.Fast.Tabs :=\n  \
    ⟨data% {pTable (fun i => d.code.getD i 0) f.pf.fn.frameSize 68 256},\n    \
    data% {pTable (fun i => d.words.getD i 0) d.words.size 192 32}⟩\n\n"

/-! ## The states, printed -/

/-- A set as a mask of the fast check, printed: its low bits only spread the hashes. -/
def lift (x : Nat) : String := nhex (x <<< 64 + x % 18446744073709551557)

def pDef : Def → String
  | .const a b c => s!"(.const {a} {b} {c})"
  | .mul a b => s!"(.mul {a} {b})"
  | .xor a b => s!"(.xor {a} {b})"
  | .fpw => ".fpw"
def pSm : Sm → String
  | .ret => ".ret"
  | .fall W L K => s!"(.fall {lift W} {lift L} {lift K})"
def pLeave : Leave → String
  | .fall => ".fall"
  | .join a b c => s!"(.join {a} {b} {c})"
  | .next x a b c => s!"(.next {pV x} {a} {b} {c})"

/-- The table has the definition `d` at the cell of code `c`. -/
def Defs.has (t : Defs) (c : Nat) (d : Def) : Bool :=
  let two (tag a b : Nat) := (a ||| b) < 2 ^ 20 && c == 8 * (a + 2 ^ 20 * b) + tag
  match d with
  | .const x 0 0 => c == 8 * x + 1
  | .const x y z => c % 8 == 5 && t.words[c / 8]? == some (x + 2 ^ 64 * y + 2 ^ 128 * z)
  | .xor a b => two 2 a b
  | .mul a b => two 0 a b
  | .fpw => c == 3

/-- The state `s` of `checkC` as one of the fast check, on the table `t`, named `tb`. -/
def pState (t : Defs) (size : Nat) (tb : String) (s : CSt) : String := Id.run do
  let mut F := 0
  let mut D : NMap Def := {}
  let mut R : NMap (List (Nat × Nat)) := {}
  for n in [0:size] do
    let c := t.code.getD n 0
    if let some d := s.D.get? n then
      if t.has c d then F := F ||| 1 <<< n else D := D.insert n d
    if let some l := s.R.get? n then
      let own := fun (p, o) => p < 2 ^ 20 && c == 8 * (p + 2 ^ 20 * o) + 4
      if l.any own then F := F ||| 1 <<< n
      let rest := l.filter fun x => !own x
      unless rest.isEmpty do R := R.insert n rest
  return s!"⟨{lift s.W}, {lift s.L}, {lift s.K}, {lift F}, ⟨data% {pTrie pDef D.t}⟩, ⟨data% {pTrie pFills R.t}⟩, {tb}⟩"

/-! ## Where a block can be cut (`segL`) -/

/-- `Fast.stopB`. -/
def stops : List Stmt → Bool
  | .atom _ :: _ => false
  | .call _ _ _ :: _ => false
  | _ => true

/-- `Fast.eqPD`. -/
def decided (z : Bool) (d : V) (p : V → Bool) : List Stmt → Bool
  | .atom a :: ss =>
    match a with
    | .assertEq x y | .copy x y => (x == d && p y) || (y == d && p x) || decided z d p ss
    | _ => decided z d p ss
  | .call _ _ _ :: ss => decided z d p ss
  | [] => z
  | _ => true

/-- An atom the drained instructions have computed: the short cut `stepD` takes it without reading further. -/
def short (e : Env) (st : CSt) (ps : List PStmt) : Stmt → Bool
  | .atom a =>
    match a with
    | .const _ _ | .add _ _ _ | .mul _ _ _ | .copy _ _ | .load _ _ _ => match atomC e st ps a with
      | some (_, ps1) => ps1.length == ps.length
      | none => false
    | _ => false
  | _ => false

/-- The walk of `t` from the drained state `st`, `ss` after it in its piece, reads nothing past `ss`. -/
def cutOk (z : Bool) (e : Env) (st : CSt) (ps : List PStmt) (t : Stmt) (ss : List Stmt) : Bool := Id.run do
  if short e st ps t then return true
  let close := match t, ss with
    | .callIf _ _ _, [] | .callIf _ _ _, [.ret _] => false
    | _, _ => true
  let mut s := st
  for d in defsOf t do
    if CheckC.canon d && !s.K.testBit d.idx then
      if let some c := CheckC.cellV e d then
        if s.L.testBit c && !decided z d (fun y => CheckC.atCell e s y c) ss then return false
    s := CheckC.joinV e s ss d
  return close

/-- A step of the walk: the statements `t` (one, or a whole chain), from the drained state `st` at `ps`; then the
drained state `st1`, after `i` statements and `A` placed ones, `w` instructions since the start. -/
structure Step where
  st : CSt
  ps : List PStmt
  t : List Stmt
  i : Nat
  A : Nat
  w : Nat
  st1 : CSt
  ss1 : List Stmt
  ps1 : List PStmt
  deriving Inhabited

def isBig : List PStmt → Bool
  | s@(.chain ..) :: _ => maxSlice < stmtSize s
  | _ => false

/-- The steps up to the next chain cut in stages (`false`), or to the end of the block (`true`). -/
partial def stepsOf (e : Env) (i A w : Nat) (st : CSt) (ss : List Stmt) (ps : List PStmt) (acc : Array Step) :
    Except String (Array Step × Bool) := do
  match ss with
  | [] => throw "the body does not return"
  | t :: ss1 =>
    if isBig ps && (match t with | .match_ .. => true | _ => false) then return (acc, false)
    let on (n : Nat) (st1 : CSt) (ps1 : List PStmt) := do
      let d := drain e st1 ps1
      let k := ps.length - d.2.length
      let x : Step := ⟨st, ps, ss.take n, i + n, A + k, w + blockSize (ps.take k), d.1, ss.drop n, d.2⟩
      stepsOf e x.i x.A x.w x.st1 x.ss1 x.ps1 (acc.push x)
    match closeS e t ss1 st ps with
    | some _ => return (acc, true)
    | none =>
      match openAt e t ss1 st ps with
      | some _ =>
        let .chain _ _ _ _ _ _ _ Sg :: _ := ps | throw "chain"
        match ckL e (ss.take Sg.length) st ps with
        | some (.fall st1 ps1) => on Sg.length st1 ps1
        | some .ret => return (acc, true)
        | none => throw s!"chain at {i}"
      | none =>
        match ckS e t (CheckC.joinVs e ss1 (defsOf t) st) ps with
        | some (.fall st1 ps1) => on 1 st1 ps1
        | some .ret => return (acc, true)
        | none => throw s!"statement {i}"

/-- The steps `a` to `b` can be a piece. -/
def pieceCut (e : Env) (xs : Array Step) (a b : Nat) : Bool := Id.run do
  let z := stops (xs[b - 1]!).ss1
  let mut after : List Stmt := []
  for k in (List.range (b - a)).reverse do
    let some x := xs[a + k]? | return false
    match x.t with
    | [t] => unless cutOk z e x.st x.ps t after do return false
    | _ => pure ()
    after := x.t ++ after
  return true

/-! ## The pieces -/

/-- A function of more instructions is checked in pieces. -/
def maxWhole : Nat := 1500
/-- A piece of a block has about this many instructions. -/
def maxPiece : Nat := 2500
/-- A run of arms has at most this many, but for a single arm. -/
def maxRun : Nat := 2000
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
  t : Defs
  frame : Nat
  parts : List Part
  e : Env

def addCheck (n : Nat) (s : String) : PieceM Unit := modify fun o => { o with checks := o.checks.push (n, s) }
def addGlue (s : String) : PieceM Unit := modify fun o => { o with glue := s :: o.glue }
def addState (s : String) : PieceM Unit := modify fun o => { o with states := o.states ++ s }
def addRun (x : Nat × Nat × Nat) : PieceM Unit := modify fun o => { o with runs := o.runs.push x }
def fresh : PieceM Nat := modifyGet fun o => (o.count, { o with count := o.count + 1 })
def newState (c : PieceCtx) (s : CSt) : PieceM String := do
  let u := s!"{c.j}_{← fresh}"
  addState s!"noncomputable def u{u} : FSt :=\n  {pState c.t c.frame s!"tD{c.j}" s}\n\n"
  return u

/-- A run of arms, cut in halves until each is at most `maxRun`: its proof and its summary. The names of the arms and of
their blocks are `aT`, `bT`. -/
partial def runOf (c : PieceCtx) (s : CSt) (ex exl : Leave) (us nm aT bT : String) (arms : List (List Stmt))
    (blocks : List (List PStmt)) : PieceM String := do
  let n := blocks.length
  if 1 < n && maxRun < armsSize blocks then
    let mut k := 0
    let mut acc := 0
    for b in blocks do
      if k > 0 && armsSize blocks < 2 * (acc + blockSize b) then break
      k := k + 1
      acc := acc + blockSize b
    let m := min k (n - 1)
    let a ← runOf c s ex ex us (nm ++ "a") s!"({aT}.take {m})" s!"({bT}.take {m})" (arms.take m) (blocks.take m)
    let b ← runOf c s ex exl us (nm ++ "b") s!"({aT}.drop {m})" s!"({bT}.drop {m})" (arms.drop m) (blocks.drop m)
    return s!"(.cut {m} {a} (by kernel_rfl) {b})"
  let some m := ckRun c.e ex exl arms blocks s | throw s!"{c.j}: arms {nm}"
  addCheck (armsSize blocks) s!"kernel_rfl r{nm} : \
    runB e{c.j} {pLeave ex} {pLeave exl} {aT} {bT} u{us} {pSm m} = true\n\n"
  return s!"(.of_check r{nm})"

/-- The body from the statement `i`, placed from the `A`th on, in the state `st` named `u`. -/
partial def bodyFrom (c : PieceCtx) (i A : Nat) (u : String) (st : CSt) (ss : List Stmt) (ps : List PStmt) :
    PieceM Unit := do
  let j := c.j
  let e := c.e
  let core (i : Nat) := s!"(cb{j}.drop {i})"
  let code (A : Nat) := s!"(body{j}.drop {A})"
  let seg (u u1 : String) (z : Bool) (i n A B w : Nat) : PieceM Unit := do
    addCheck w s!"theorem w{u} : leftAt u{u1} (segL {pBool z} e{j} ({core i}.take {n}) u{u} {code A}) = \
      some (u{u1}.tb, {code B}) := by kernel_rfl\n\n"
    if n > 0 then addRun (i, n, w)
    addGlue s!"theorem en{u} : Ends e{j} {core i} u{u} {code A} := Ends.seg {pBool z} {n} (by kernel_rfl) \
      w{u} en{u1}\n\n"
  let d := drain e st ps
  let A0 := A + (ps.length - d.2.length)
  let (xs, last) ← stepsOf e i A0 0 d.1 ss d.2 #[]
  let total := match xs.back? with
    | some x => x.w + (if last then blockSize x.ps1 else 0)
    | none => if last then blockSize ps else 0
  -- the pieces before the next chain cut in stages
  let mut a := 0
  let mut u := u
  let mut cur : Nat × Nat × Nat × CSt × List Stmt × List PStmt := (i, A, 0, d.1, ss, d.2)
  repeat
    let (i0, A1, w0, _) := cur
    if (last && total - w0 ≤ maxPiece * 5 / 4) || a == xs.size then break
    let mut b := a + 1
    while b < xs.size && (xs[b]!).w - w0 ≤ maxPiece do b := b + 1
    let want := b
    while a < b && !pieceCut e xs a b do b := b - 1
    if a == b then
      b := want + 1
      while b ≤ xs.size && !pieceCut e xs a b do b := b + 1
      if b > xs.size then throw s!"{j}: no cut after statement {i0}"
    let x := xs[b - 1]!
    let u1 ← newState c x.st1
    seg u u1 (stops x.ss1) i0 (x.i - i0) A1 x.A (x.w - w0)
    u := u1
    a := b
    cur := (x.i, x.A, x.w, x.st1, x.ss1, x.ps1)
  let (i0, A1, w0, st0, ss0, ps0) := cur
  if last then
    addRun (i0, ss0.length, total - w0)
    addCheck (total - w0) s!"kernel_rfl w{u} : retB (ckL e{j} {core i0} u{u} {code A1}) = true\n\n"
    addGlue s!"theorem en{u} : Ends e{j} {core i0} u{u} {code A1} := Ends.last w{u}\n\n"
    return
  let undrained := a == 0 && A0 != A
  if undrained then
    let u1 ← newState c st0
    seg u u1 true i0 0 A A0 0
    u := u1
  let A1 := if undrained then A0 else A1
  -- the chain, stage by stage
  let start := u
  let .chain hs jn lx entry one sfp firsts Sg :: ps1 := ps0 | throw "chain"
  let mine : Part → Bool := fun p => match p with
    | .chain _ (.chain _ jn1 _ _ _ _ f1 _) _ _ => jn1 == jn && f1 == firsts
    | _ => false
  let some (.chain cn _ _ sts) := c.parts.find? mine | throw s!"{j}: a chain without its slices"
  let k := Sg.length
  let sel : Stmt → Option V := fun t => match t with
    | .match_ x _ => some x
    | _ => none
  let some x0 := ss0.head?.bind sel | throw "match"
  let sh := (st0.wr jn).wr entry
  addState s!"noncomputable def u{start}_0 : FSt := ⟨{lift sh.W}, {lift sh.L}, {lift sh.K}, u{start}.F, u{start}.D, \
    u{start}.R, u{start}.tb⟩\n\n"
  let gs := pList ((List.range k).map fun g => s!"g{cn}_{g}")
  let mut txt := s!"theorem hp{start} : body{j}.drop {A1} = .chain {pHints hs} {jn} {lx} {entry} {one} {sfp} \
    {pNats firsts} {gs} :: body{j}.drop {A1 + 1} := by kernel_rfl\n\n" ++
    s!"theorem hh{start} : tabAt u{start}_0 (headF e{j} {pV x0} u{start} {jn} {lx} {entry} {one} {sfp}) = \
      some u{start}_0.tb := by kernel_rfl\n\n"
  let mut s := sh
  let mut rest := ss0
  for (blocks, g) in Sg.zipIdx do
    let .match_ x arms :: rest1 := rest | throw "stage"
    let ig := i0 + g
    addRun (ig, 1, armsSize blocks)
    let nx := rest1.head?.bind sel
    let (ex, exl) ← if g + 1 == k then pure (Leave.join jn one sfp, Leave.fall) else match nx with
      | some x1 => pure (Leave.next x1 (firsts.getD (g + 1) 0) one sfp, Leave.next x1 (firsts.getD (g + 1) 0) one sfp)
      | none => throw "next stage"
    let us := s!"{start}_{g}"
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
          s!"(.cons (a := {a}) {l} {r} (by kernel_rfl) {t})") s!"(.one {r})"
    txt := txt ++ s!"theorem rn{us} : RunOK e{j} {pLeave ex} {pLeave exl} {aT} g{cn}_{g} u{us} \
      {pSm (.fall W L K)} :=\n  RunOK.cast (as := {aT}.drop 0) {term} (by decide +kernel)\n\n" ++
      s!"theorem hd{j}_{ig} : cb{j}.drop {ig} = .match_ {pV x} {aT} :: cb{j}.drop {ig + 1} := by kernel_rfl\n\n"
    if g + 1 < k then
      if let some x1 := nx then
        txt := txt ++ s!"theorem nx{j}_{ig} : CheckC.nextSel (cb{j}.drop {ig + 1}) = some {pV x1} := by kernel_rfl\n\n"
    s := { s with W := W, L := L, K := K }
    let un ← if g + 1 < k then pure s!"{start}_{g + 1}" else do pure s!"{j}_{← fresh}"
    addState s!"noncomputable def u{un} : FSt := ⟨{lift W}, {lift L}, {lift K}, u{us}.F, u{us}.D, u{us}.R, \
      u{us}.tb⟩\n\n"
    rest := rest1
    u := un
  let whole := if k == 1 then s!"Ends.chain1 hd{j}_{i0} hh{start} rn{start}_0 en{u}"
    else s!"Ends.chain hd{j}_{i0} hh{start} (by kernel_rfl) " ++
      String.join ((List.range (k - 1)).map fun g => s!"(EndsO.next hd{j}_{i0 + g} nx{j}_{i0 + g} rn{start}_{g} ") ++
      s!"(EndsO.last hd{j}_{i0 + k - 1} rn{start}_{k - 1} en{u})" ++ String.join (List.replicate (k - 1) ")")
  addGlue (txt ++ s!"theorem en{start} : Ends e{j} {core i0} u{start} {code A1} := by\n  rw [hp{start}]\n  \
    exact {whole}\n\n")
  bodyFrom c (i0 + k) (A1 + 1) u s rest ps1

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
  let mask (W : Nat) := if W == 3 then toString (3 <<< 64) else lift W
  let mut W := 3
  let mut stop := 0
  for (i, n, w) in runs do
    let some W1 := CheckC.tmpSet c.e (Stmt.tmpsList ((body.drop i).take n)) W | throw "temporaries"
    addCheck (w / 4) <|
      s!"kernel_rfl ad{j}_{i} : addrL e{j} ((cb{j}.drop {i}).take {n}) = true\n\n" ++
      s!"kernel_rfl tm{j}_{i} : setB {lift W1} (tmpSet e{j} (Stmt.tmpsList ((cb{j}.drop {i}).take {n})) {mask W}) = \
        true\n\n"
    W := W1
    stop := i + n
  let mut ad := s!"(by kernel_rfl : addrL e{j} (cb{j}.drop {stop}) = true)"
  let mut tm := s!"(.last (by decide +kernel : setB {lift W} (tmpSet e{j} (Stmt.tmpsList (cb{j}.drop {stop})) \
    {lift W}) = true))"
  for (i, n, _) in runs.reverse do
    ad := s!"(addrL_at (a := {i}) {n} ad{j}_{i} {ad})"
    tm := s!"(.seg (a := {i}) {n} tm{j}_{i} {tm})"
  return (ad, tm)

/-- `ta{j}`: the temporaries of the function have cells of their own. -/
def tmpsApartText (j : Nat) : String := s!"theorem ta{j} : Complete.tmpsApartB tf{j} pf{j} = true := ap{j}.apart\n\n"

/-- The declarations of the pieces are in their own namespace. -/
def inPieces (s : String) : String :=
  "namespace Pieces\n\nopen LeanVM.Core.Memory LeanVM.Compiler.CheckC.Fast\n\n" ++ s ++ "end Pieces\n\n"

/-- The completeness checks of the function `f`, in pieces. -/
def completePieces (loops : Loops) (shared : List (List FnId × Nat)) (f : FnData) : Except String (List Chunk) := do
  let j := f.j
  let fn := f.tf.core
  let t := defsB {} f.pf.fn.body
  let G : Given := ⟨(f.pf.locs[·]?), fun i => (loops[i]?).any (·.registered), shared,
    (constsOf loops fn.id).map fun y => (y.1, limbsOf y.2)⟩
  let c : PieceCtx := ⟨j, t, f.pf.fn.frameSize, f.parts, CheckC.envOf G fn f.pf.fn⟩
  let e := c.e
  let some W := CheckC.tmpSet e (Stmt.tmpsList fn.body) 3 | throw "temporaries"
  let some s0 := CheckC.initP e fn.params 2 ⟨W, 0, 0, {}, {}⟩ | throw "parameters"
  let some s1 := CheckC.initSelf e s0 | throw "self"
  let all : PieceM String := do
    let u0 ← newState c s0
    let u1 ← newState c s1
    bodyFrom c 0 0 u1 s1 fn.body f.pf.fn.body
    let bl ← cellsOf c e.size
    let (ad, tm) ← passesOf c fn.body
    return (s!"theorem bl{j}_all : blB {e.size} body{j} = true :=\n  {bl}\n\n" ++
      s!"theorem ad{j}_all : addrL e{j} (cb{j}.drop 0) = true :=\n  {ad}\n\n" ++
      s!"theorem tm{j} : Tmps e{j} (cb{j}.drop 0) {3 <<< 64} {lift W} :=\n  {tm}\n\n" ++
      s!"theorem env{j} : CheckC.Fast.envOf G{j} tf{j}.core pf{j}.fn = e{j} := by kernel_rfl\n\n" ++
      s!"theorem ck{j} : CheckC.checkC (Complete.fgivenOf loopsG (tablesEnd outsG) tf{j}.core.id tab{j} tD{j}).slow \
        tf{j}.core pf{j}.fn = true :=\n  check_of (G := G{j}) (e := e{j}) (W := {lift W}) (f0 := u{u0}) (f1 := u{u1}) \
        env{j} (by kernel_rfl) bl{j}_all ad{j}_all tm{j}\n    (by kernel_rfl) (by kernel_rfl) en{u1}\n\n")
  let (fin, o) ← all.run {}
  let ctx := s!"/-! ## Function {j}, `{f.name}` -/\n\n" ++ pDefs f t ++
    inPieces (s!"/-- What the check of function {j} is given. -/\nnoncomputable def G{j} : FGiven :=\n  \
      Complete.fgivenOf loopsG (tablesEnd outsG) tf{j}.core.id tab{j} tD{j}\n\n" ++
      s!"noncomputable def e{j} : FEnv := ⟨tab{j}, {e.size}, {e.id}, {e.nargs}, G{j}.reg, G{j}.shared, G{j}.kcs⟩\n\n" ++
      s!"noncomputable def cb{j} : List Stmt := tf{j}.core.body\n\n" ++ o.states)
  let checks := o.checks.toList.map fun (n, s) => (⟨j, n, inPieces s, false⟩ : Chunk)
  return ⟨j, 0, ctx, false⟩ :: checks ++
    [⟨j, 0, tmpsApartText j ++ inPieces (String.join o.glue ++ fin) ++
      s!"theorem complete{j} : CompleteE ⟨{j}, tf{j}, pf{j}⟩ :=\n  \
        Complete.cplChecked_of_slow (tf := tf{j}) (pf := pf{j}) (t := tab{j}) (tb := tD{j}) ta{j} (by kernel_rfl) \
        Pieces.ck{j}\n\n", true⟩]

/-- The completeness checks of the function `f`. -/
def completeChunks (loops : Loops) (shared : List (List FnId × Nat)) (f : FnData) : Except String (List Chunk) :=
  let j := f.j
  if maxWhole < f.size then completePieces loops shared f else
  .ok [⟨j, f.size, tmpsApartText j ++ pDefs f (defsB {} f.pf.fn.body) ++
    s!"theorem complete{j} : CompleteE ⟨{j}, tf{j}, pf{j}⟩ :=\n  \
      cplChecked_of_checkF (tf := tf{j}) (pf := pf{j}) (tb := tD{j}) ta{j} rfl (by kernel_rfl)\n\n", true⟩]

end GuestPlaced
