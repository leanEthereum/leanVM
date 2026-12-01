module

public import X86.Auto.BornHint
public meta import X86.Auto.BornHint

/-!
# `Skel.autoBorn`: values a skeleton's templates drop and later walks read, named as `born`/`init` hints

A template keeps a register or frame word only when its value is a named value's form. A value the walk computes
(a lane, a pointer into an element region a call drops, a loop counter whose first value is a literal, a word read
through a carved element) is dropped, and a later walk then reads an unknown. `Skel.autoBorn sk g0` finds them: at
each call cut, the callee-saved registers and frame words, at each head and `.stop`, every register and frame word,
whose value at the source leaf the template drops and which some walk after it reads before writing it (through the
cuts the leaves reach: `liveAt`). Each is named by a fresh ghost from `g0` on (in cut order): `born` on a call,
`init` plus a `locs` hint on a head or `.stop`. A hint whose ghost the new template does not locate (a value the
callee may change, a counter the back edge cannot verify) is dropped again. Untrusted like the templates: a wrong
hint fails an edge decision. `auto_hints sk g0` prints the hints.
-/

namespace X86.Auto

open X86.Sym X86.Cfg

@[expose] public section

mutual

/-- Some atom of a term (a leaf: register, load, pointer, ...) satisfies `p`. -/
def Sym.anyAtom (p : Sym → Bool) : Sym → Bool
  | .loadx r o i n => p (.loadx r o i n) || Sym.anyAtom p i
  | .bin _ _ a b => Sym.anyAtom p a || Sym.anyAtom p b
  | .un _ _ a => Sym.anyAtom p a
  | .tern _ _ a b c => Sym.anyAtom p a || Sym.anyAtom p b || Sym.anyAtom p c
  | .ite c a b => SBool.anyAtom p c || Sym.anyAtom p a || Sym.anyAtom p b
  | .vlane v _ => p (.vlane v 0) || VSym.anyAtom p v
  | t => p t

/-- Some atom of a vector term satisfies `p`. -/
def VSym.anyAtom (p : Sym → Bool) : VSym → Bool
  | .reg _ => false
  | .lanes4 a b c d => Sym.anyAtom p a || Sym.anyAtom p b || Sym.anyAtom p c || Sym.anyAtom p d
  | .bin _ _ a b => VSym.anyAtom p a || VSym.anyAtom p b
  | .un _ _ a => VSym.anyAtom p a
  | .blendv _ a b m => VSym.anyAtom p a || VSym.anyAtom p b || VSym.anyAtom p m

/-- Some atom of a boolean term satisfies `p`. -/
def SBool.anyAtom (p : Sym → Bool) : SBool → Bool
  | .not b => SBool.anyAtom p b
  | .and b c => SBool.anyAtom p b || SBool.anyAtom p c
  | .or b c => SBool.anyAtom p b || SBool.anyAtom p c
  | .beq b c => SBool.anyAtom p b || SBool.anyAtom p c
  | .ite c a b => SBool.anyAtom p c || SBool.anyAtom p a || SBool.anyAtom p b
  | .cmp _ _ a b => Sym.anyAtom p a || Sym.anyAtom p b
  | .msb _ a => Sym.anyAtom p a
  | .vzero _ v => VSym.anyAtom p v
  | _ => false

end

/-- A location a template may keep: a register, or the frame's 8-byte word at an offset. -/
inductive BLoc where
  | reg (r : Reg64)
  | word (off : Nat)
  deriving DecidableEq, Repr

/-- The atom reading location `l` at a cut that does not keep it. -/
def BLoc.atom : BLoc → Sym → Bool
  | .reg r, .reg r' => r == r'
  | .word o, .load 0 o' n => decide (o' < o + 8) && decide (o < o' + n)
  | .word _, .loadx 0 .. => true
  | _, _ => false

/-- The template keeps `l`. -/
def BLoc.kept (c : Cut2H) : BLoc → Bool
  | .reg r => c.regs.any (·.1 == r)
  | .word o => c.words.any fun w => w.r == 0 && decide (w.off < o + 8) && decide (o < w.off + w.n)

/-- A leaf reads `l` (an atom of it anywhere but in `l` itself, unchanged). -/
def BLoc.reads (l : BLoc) (lf : Leaf) : Bool :=
  let a := fun (t : Sym) => Sym.anyAtom l.atom t
  let S := lf.S
  let fl := fun (o : Option SBool) => (o.map (SBool.anyAtom l.atom)).getD false
  lf.conds.any (fun c => SBool.anyAtom l.atom c.1) || S.mem.any (a ·.v) || S.aliases.any (a ·.1) ||
    S.bounds.any (a ·.1) || fl S.flags.cf || fl S.flags.zf || fl S.flags.sf || fl S.flags.of ||
    S.vregs.any (fun v => (v.map (VSym.anyAtom l.atom)).getD false) ||
    (match lf.stop with
      | .ret t => a t
      | _ => false) ||
    (allRegs.any fun r => match S.reg r with
      | some v => !(l == .reg r && v == .reg r) && a v
      | none => false)

/-- `l` reaches the leaf's target unchanged (a call keeps the callee-saved registers and the frame's words). -/
def BLoc.passes (l : BLoc) (lf : Leaf) : Bool :=
  let call := match lf.stop with
    | .call .. => true
    | _ => false
  match l with
  | .reg r => lf.S.reg r == some (.reg r) && (!call || savedRegs.contains r)
  | .word o => !(lf.S.mem.any fun w => w.r == 0 && decide (w.off < o + 8) && decide (o < w.off + w.n))

namespace Skel

variable (sk : Skel)

/-- The cuts (numbered from the entry's `0`) a leaf continues at: the heads and `.stop`s at its directive, the
calls returning to its return directive. -/
def targets (cs : List Cut2H) (lf : Leaf) : List Nat :=
  (List.range sk.cuts.length).filterMap fun q =>
    let c : Option CutKind := sk.cuts[q]?
    let ok : Bool := match lf.stop, c with
      | .at i, some (CutKind.head ..) | .at i, some (CutKind.stop ..) => (cs[q + 1]?.map (·.i == i)).getD false
      | .call _ i, some (CutKind.call ..) | .call _ i, some (CutKind.callRet ..)
      | .call _ i, some (CutKind.callFrom ..) => (cs[q + 1]?.map (·.i == i)).getD false
      | _, _ => false
    if ok then some (q + 1) else none

/-- The cuts made from cut `j` with no instruction run (a carve, a heap change). -/
def derived (j : Nat) : List Nat :=
  (sk.cuts.zipIdx.filter fun q => match q.1 with
    | .carve src .. | .carve2 src .. | .heapAdd src _ | .heapDrop src => src == j
    | _ => false).map (·.2 + 1)

/-- Some walk from the cuts `todo` (and the cuts their leaves reach with `l` unchanged and not kept) reads `l`
(`lvs`: each cut's leaves). -/
def liveFrom (cs : List Cut2H) (lvs : List (List Leaf)) (l : BLoc) : Nat → List Nat → List Nat → Bool
  | 0, _, _ => true
  | _, [], _ => false
  | fuel + 1, k :: todo, seen =>
    if !sk.walked k then
      let nx := (sk.derived k).filter fun t => !seen.contains t && !((cs[t]?.map (l.kept ·)).getD true)
      liveFrom cs lvs l fuel (todo ++ nx) (seen ++ nx)
    else
      let ls := lvs.getD k []
      if ls.any l.reads then true else
        let nx := ((ls.filter l.passes).flatMap (sk.targets cs)).eraseDups.filter fun t =>
          !seen.contains t && !((cs[t]?.map (l.kept ·)).getD true)
        liveFrom cs lvs l fuel (todo ++ nx) (seen ++ nx)

/-- A value can be named at a cut: no unknown register, frame word, return address or vector lane. -/
def nameOk (v : Sym) : Bool := !Sym.anyAtom (fun t => match t with
  | .reg _ | .retAddr | .load 0 .. | .loadx 0 .. | .vlane .. | .gotSlot _ => true
  | _ => false) v

/-- A leaf value over the source `A`'s environment as a term over the named values: a pointer into an element
region as the region's base ghost plus the offset. -/
def toNamed (A : Cut2H) : Sym → Sym
  | .ptr r o => if r == 0 then .ptr r o else match A.rs[r]? with
    | some (g, _) => if o == 0 then .var g else if 0 < o then .bin .add .W64 (.var g) (.lit o.toNat)
      else .bin .sub .W64 (.var g) (.lit (-o).toNat)
    | none => .ptr r o
  | .bin op w a b => .bin op w (toNamed A a) (toNamed A b)
  | .un op w a => .un op w (toNamed A a)
  | t => t

/-- The frame's whole 8-byte words a leaf holds (offset, value), from offset 8 on (below: a callee's return slot). -/
def leafWords (S : SState) : List (Nat × Sym) :=
  let ws := S.mem ++ S.known
  let offs := ((ws.filter fun w => w.r == 0 && w.n == 8 && decide (8 ≤ w.off)).map (·.off)).eraseDups
  offs.filterMap fun o => match findWrite 0 o ws with
    | some (v, 0) => if (List.range 8).all (fun i => findWrite 0 (o + i) ws == some (v, i)) then some (o, v) else none
    | _ => none

/-- The source of cut `j + 1` (the skeleton's `j`th) and its leaf: a call's call leaf, a head's defining edge. -/
def srcLeaf (cs : List Cut2H) (j : Nat) : Option (Nat × Leaf) := do
  let B ← cs[j + 1]?
  let c ← sk.cuts[j]?
  let s ← match c with
    | .call src .. => some src
    | .callRet i .. => (List.range (j + 1)).find? fun s => sk.walked s &&
      ((cs[s]?.map fun c => (sk.leaves c).any fun lf => match lf.stop with
        | .call _ i' => i' == i
        | _ => false).getD false)
    | .callFrom src .. => some src
    | .head .. | .stop .. => sk.defSrc cs j B.i
    | _ => none
  let A ← cs[s]?
  let lf ← match c with
    | .callFrom _ i _ _ _ _ nth => ((sk.leaves A).filter fun lf => match lf.stop with
      | .call _ i' => i == i'
      | _ => false)[nth]?
    | _ => (sk.leaves A).find? fun lf => match c, lf.stop with
      | .call .., .call .. => true
      | .callRet i .., .call _ i' => i == i'
      | .head .., .at i | .stop .., .at i => i == B.i
      | _, _ => false
  some (s, lf)

/-- At a head or `.stop` reached from several cuts (`Skel.joins`): the registers the sources' leaves give in different
forms (a join after a conditional assignment: `rbx` is `1` on one path, a block's pointer on the other), with the
defining source's value. The template holds the defining edge's form there; the others' edges would fail. -/
def joinRegs (cs : List Cut2H) (j : Nat) : List (BLoc × Sym) := Id.run do
  let some B := cs[j + 1]? | return []
  let isJoin := match sk.cuts[j]? with
    | some (.head ..) | some (.stop ..) => true
    | _ => false
  if !isJoin then return []
  let some (d, lfd) := sk.srcLeaf cs j | return []
  let some Ad := cs[d]? | return []
  let srcs := sk.reaching cs j B.i
  let un : List Reg64 := sk.unlocs.flatMap fun q => if q.1 == j then q.2 else []
  let nmOf := fun (s : Nat) => sk.initOf j ++ (if sk.isEntry s then sk.live else sk.kept)
  let form := fun (s : Nat) (r : Reg64) => (cs[s]?.bind fun A => ((sk.leaves A).find? (·.stop == .at B.i)).bind
    fun lf => (lf.S.reg r).bind (nameLin (nmOf s) (keptOf (nmOf s))))
  let rs := (regOrder.filter (· != .rsp)).filter (!un.contains ·)
  return rs.filterMap fun r =>
    let fd := form d r
    if fd.isNone || srcs.all (fun s => form s r == fd) then none else
    (lfd.S.reg r).bind fun v => if nameOk v then some (.reg r, toNamed Ad v) else none

/-- The values cut `j + 1`'s source leaf holds, its template drops and a later walk reads: `(location, term)`; with
`Skel.joins`, also a join's path-dependent registers (`joinRegs`). -/
def dropsAt (cs : List Cut2H) (lvs : List (List Leaf)) (j : Nat) : List (BLoc × Sym) := Id.run do
  let some B := cs[j + 1]? | return []
  let some (s, lf) := sk.srcLeaf cs j | return []
  let some A := cs[s]? | return []
  let call := match sk.cuts[j]? with
    | some (.call ..) | some (.callRet ..) | some (.callFrom ..) => true
    | _ => false
  let un : List Reg64 := sk.unlocs.flatMap fun q => if q.1 == j then q.2 else []
  let rs : List Reg64 := if call then savedRegs else (regOrder.filter (· != .rsp)).filter (!un.contains ·)
  let cands : List (BLoc × Sym) :=
    (rs.filterMap fun r => (lf.S.reg r).map (.reg r, ·)) ++ (leafWords lf.S).map fun q => (.word q.1, q.2)
  let fuel := 4 * cs.length + 4
  let js := if sk.joins then sk.joinRegs cs j else []
  return ((cands.filter fun q => !q.1.kept B && nameOk q.2 &&
    sk.liveFrom cs lvs q.1 fuel [j + 1] [j + 1]).map fun q => (q.1, toNamed A q.2)) ++
    js.filter fun q => !cands.any fun c => c.1 == q.1 && !c.1.kept B

end Skel

/-- A hint at a cut: a location holding a named value `g` born there with term `t` (`born` on a call, `init` and a
`locs` hint on a head or `.stop`), or a location holding a form over the named values (`locs` only). -/
inductive BHint where
  | ghost (l : BLoc) (g : Nat) (t : Sym)
  | form (l : BLoc) (t : Sym)
  deriving Repr

/-- What the template holds at a location. -/
def BLoc.holds (c : Cut2H) : BLoc → Option Sym
  | .reg r => c.regs.lookup r
  | .word o => (c.words.find? fun w => w.r == 0 && w.off == o && w.n == 8).map (·.v)

/-- The hint's location and the term the template should then hold there. -/
def BHint.want : BHint → BLoc × Sym
  | .ghost l g _ => (l, .var g)
  | .form l t => (l, t)

/-- The template holds what the hint names. -/
def BHint.ok (c : Cut2H) (h : BHint) : Bool := h.want.1.holds c == some h.want.2

namespace Skel

variable (sk : Skel)

/-- The skeleton with the hints `hs` at its `j`th cut. -/
def addHints (j : Nat) (hs : List BHint) : Skel :=
  let nm := hs.filterMap fun h => match h with
    | .ghost _ g t => some (g, t)
    | .form .. => none
  let regs := hs.filterMap fun h => match h.want with
    | (.reg r, t) => some (r, t)
    | _ => none
  let words := hs.filterMap fun h => match h.want with
    | (.word o, t) => some (⟨0, o, 8, t⟩ : Write)
    | _ => none
  let c' : Option CutKind := match sk.cuts[j]? with
    | some (.head k h i e f s st) => some (.head k h (i ++ nm) e f s st)
    | some (.stop k h i e f s st) => some (.stop k h (i ++ nm) e f s st)
    | some (.call s r h b m) => some (.call s r h (b ++ nm) m)
    | some (.callRet s r h b m) => some (.callRet s r h (b ++ nm) m)
    | some (.callFrom s i r h b m n) => some (.callFrom s i r h (b ++ nm) m n)
    | _ => none
  match c', sk.cuts[j]? with
  | some c, some (.call ..) | some c, some (.callRet ..) | some c, some (.callFrom ..) =>
    { sk with cuts := sk.cuts.set j c }
  | some c, _ => { sk with cuts := sk.cuts.set j c, locs := sk.locs ++ [(j, regs, words)] }
  | none, _ => sk

/-- The template of the skeleton's `j`th cut. -/
def cutAt (j : Nat) : Option Cut2H := (autoCuts sk)[j]?

/-- Forms a literal `c` at head `j` may be, over the head's named values born with a literal `c0`: `v + (c - c0)` and
`(c + c0) - v` (a counter stepped with one of them). -/
def litForms (j c : Nat) : List Sym :=
  (sk.initOf j).flatMap fun p => match p.2 with
    | .lit c0 => (if c0 < c then [Sym.bin .add .W64 (.var p.1) (.lit (c - c0))] else []) ++
        [.bin .sub .W64 (.lit (c + c0)) (.var p.1)]
    | _ => []

/-- The first form of `fs` the `j`th cut's template keeps at `l` (with the hint added). -/
def firstForm (j : Nat) (l : BLoc) : List Sym → Option (Skel × Sym)
  | [] => none
  | f :: fs =>
    let sk' := sk.addHints j [.form l f]
    if ((sk'.cutAt j).map fun B => BHint.ok B (.form l f)).getD false then some (sk', f) else firstForm j l fs

end Skel

/-- The skeleton's `j`th cut's dropped live values named: a literal at a head as a form of a named value it steps
with, a call's ghost of the source under its own number, any other by a fresh ghost from `g`; hints the new template
does not keep are dropped. The skeleton, the next fresh ghost and the hints added. -/
def autoBornAt (sk : Skel) (j g : Nat) : Skel × Nat × List BHint := Id.run do
  let cs := sk.entry :: autoCuts sk
  let ds := sk.dropsAt cs (cs.map sk.leaves) j
  if ds.isEmpty then return (sk, g, [])
  let call := match sk.cuts[j]? with
    | some (.call ..) | some (.callRet ..) | some (.callFrom ..) => true
    | _ => false
  let mut sk := sk
  let mut done : List BHint := []
  let mut rest : List (BLoc × Sym) := []
  for (l, t) in ds do
    match t with
    | .lit c =>
      if call then rest := rest ++ [(l, t)] else
      match sk.firstForm j l (sk.litForms j c) with
      | some (sk', f) =>
        sk := sk'
        done := done ++ [.form l f]
      | none => rest := rest ++ [(l, t)]
    | _ => rest := rest ++ [(l, t)]
  let fresh := fun (hs : List (BLoc × Sym)) (g : Nat) => (hs.foldl (fun (acc : List BHint × Nat) q =>
    match call, q.2 with
    | true, .var v => if 18 ≤ v then (acc.1 ++ [.ghost q.1 v q.2], acc.2) else
        (acc.1 ++ [.ghost q.1 acc.2 q.2], acc.2 + 1)
    | _, _ => (acc.1 ++ [.ghost q.1 acc.2 q.2], acc.2 + 1)) ([], g))
  let (hs, _) := fresh rest g
  let kept := match (sk.addHints j hs).cutAt j with
    | some B => rest.zip hs |>.filter (fun q => q.2.ok B) |>.map (·.1)
    | none => []
  let (hs, g') := fresh kept g
  if hs.isEmpty then return (sk, g, done)
  return (sk.addHints j hs, g', done ++ hs)

/-- `autoBornAt` at every cut from the `j`th on. -/
def autoBornGo : Nat → Skel → Nat → Nat → List (Nat × List BHint) → Skel × List (Nat × List BHint)
  | 0, sk, _, _, acc => (sk, acc)
  | fuel + 1, sk, j, g, acc =>
    if sk.cuts.length ≤ j then (sk, acc) else
    let (sk', g', hs) := autoBornAt sk j g
    autoBornGo fuel sk' (j + 1) g' (if hs.isEmpty then acc else acc ++ [(j, hs)])

/-- **The skeleton with its dropped live values named** (fresh ghosts from `g0`, in cut order). -/
def Skel.autoBorn (sk : Skel) (g0 : Nat) : Skel := (autoBornGo (sk.cuts.length + 1) sk 0 g0 []).1

/-- The hints `Skel.autoBorn` adds, per skeleton cut. -/
def Skel.autoBornHints (sk : Skel) (g0 : Nat) : List (Nat × List BHint) :=
  (autoBornGo (sk.cuts.length + 1) sk 0 g0 []).2

/-- The hints `Skel.autoBorn` adds, one line per skeleton cut. -/
def Skel.autoBornLines (sk : Skel) (g0 : Nat) : List String :=
  let loc : BLoc → String := fun l => match l with
    | .reg r => reprStr r
    | .word o => s!"frame word {o}"
  (sk.autoBornHints g0).map fun q => s!"cut {q.1}: " ++ ", ".intercalate (q.2.map fun h => match h with
    | .ghost l g t => s!"{loc l} := var {g} = {reprStr t}"
    | .form l t => s!"{loc l} := {reprStr t}")

open Lean Elab Command in
/-- Prints lines, or that there are none. -/
public meta def showLines (ls : List String) : CommandElabM Unit := do
  if ls.isEmpty then logInfo m!"no dropped live values"
  for l in ls do logInfo m!"{l}"

/-- `auto_hints sk g0`: the values `Skel.autoBorn sk g0` names, per skeleton cut (location, ghost, term). -/
syntax (name := autoHintsCmd) "auto_hints " term:max term:max : command

macro_rules
  | `(auto_hints $t $g) => `(#eval show Lean.Elab.Command.CommandElabM Unit from
      X86.Auto.showLines (X86.Auto.Skel.autoBornLines $t $g))

end

end X86.Auto
