import LeanVM.Cli.Functions
import LeanVM.Generated
import LeanVM.Guest.Compiled.Input
import LeanVM.Compiler.PlaceTable
import LeanVM.Compiler.Piece
import LeanVM.Compiler.Sound.Fills
import LeanVM.Guest.DecoderTables.GuestPlaces

/-!
# What `guest-placed` prints with

The terms, the slices and modules of the placed functions, and a generated file.
-/

open LeanVM.Semantics LeanVM.Core LeanVM.Compiler LeanVM.Guest.Compiled.GuestInput LeanVM.Cli

namespace GuestPlaced

/-- A slice, the unit of one kernel check, has at most this many instructions, but for a single statement or arm. -/
def maxSlice : Nat := 2000

/-- A module has at most this many instructions. -/
def maxModule : Nat := 8000

/-- A module of rows has at most this many values, but for a single function. -/
def maxRows : Nat := 40000

def dir : System.FilePath := "LeanVM/Guest/Compiled/Placed"

/-! ## Terms -/

def pList (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"

/-- The hexadecimal digits of `n`, split in halves: `Nat.toDigits` divides the whole number once a digit. -/
partial def hexDigits (n : Nat) : String :=
  if n < 2 ^ 64 then String.ofList (Nat.toDigits 16 n) else
  let k := n.log2 / 8
  let low := hexDigits (n % 16 ^ k)
  hexDigits (n / 16 ^ k) ++ "".pushn '0' (k - low.length) ++ low

def hex (n : Nat) : String := "0x" ++ hexDigits n
/-- For a large number: the elaborator of a plain numeral prints it again, a digit at a time. -/
def nhex (n : Nat) : String := "nat_hex% \"" ++ hexDigits n ++ "\""
def pNats (xs : List Nat) : String := pList (xs.map toString)
def pBool (b : Bool) : String := if b then "Bool.true" else "Bool.false"
def pOptNat : Option Nat → String
  | none => "none"
  | some x => s!"(some {x})"

def pDest : BitsDest → String
  | .stack b => s!"(.stack {b})"
  | .heap p => s!"(.heap {p})"

def pRHint : RHint → String
  | .frameAddress o => s!"(.frameAddress {o})"
  | .allocFrames a b c d e => s!"(.allocFrames {a} {b} {c} {d} {e})"
  | .alloc a b => s!"(.alloc {a} {b})"
  | .allocDyn a b => s!"(.allocDyn {a} {b})"
  | .allocSel a b s => s!"(.allocSel {a} {b} {pNats s})"
  | .witnessStack s b l => s!"(.witnessStack {s.quote} {b} {l})"
  | .witnessHeap s p lo l => s!"(.witnessHeap {s.quote} {p} {lo} {l})"
  | .log2Ceil b d n f => s!"(.log2Ceil {pDest b} {d} {n} {f})"
  | .bitDecompose v b n => s!"(.bitDecompose {v} {pDest b} {n})"
  | .bitDecomposeExp v b n => s!"(.bitDecomposeExp {v} {pDest b} {n})"
  | .digitDecomposeExp v d n m db s sc => s!"(.digitDecomposeExp {v} {pDest d} {n} {m} {db} {s} {pOptNat sc})"
  | .windowsExp v d a b c e => s!"(.windowsExp {v} {pDest d} {a} {b} {c} {e})"
  | .fieldLimbs v b l => s!"(.fieldLimbs {v} {b} {l})"
  | .inverse v d => s!"(.inverse {v} {d})"
  | .cellAddress p c => s!"(.cellAddress {p} {c})"

def pCount : LoopCount → String
  | .constant n => s!"(.constant {n})"
  | .bound c s => s!"(.bound {c} {s})"

def pHint : LHint → String
  | .nextFrameAddress => ".nextFrameAddress"
  | .allocLoopFrames p c n t => s!"(.allocLoopFrames {p} {c} {pCount n} {t})"
  | .allocFrame p c => s!"(.allocFrame {p} {c})"
  | .allocFrameSel p s cs => s!"(.allocFrameSel {p} {s} {pNats cs})"
  | .resolved h => s!"(.resolved {pRHint h})"

def pHints (hs : List LHint) : String := pList (hs.map pHint)

def pKVal : KVal → String
  | .frameSize => ".frameSize"
  | .const a b c => s!"(.const {a} {b} {c})"
  | .entry f => s!"(.entry {f})"
  | .endSentinel => ".endSentinel"
  | .local i => s!"(.local {i})"
  | .at f i => s!"(.at {f} {i})"

/-- The name of a flag word (`Flags.lean`): its bits, `odd` first, then `place` plus one. -/
def flagsName (f : KeccakFlags) : String :=
  let bit (b : Bool) (n : Nat) : Nat := if b then n else 0
  s!"kf{bit f.odd 1 + bit f.outOdd 2 + bit f.val 4 + bit f.state 8 + bit f.two 16}_{
    match f.place with | none => 0 | some c => c.val + 1}"

def pOp : LOp → String
  | .mulNextFrame a b c => s!"(.mulNextFrame {a} {b} {c})"
  | .setNextFrame c x y z => s!"(.setNextFrame {c} {x} {y} {z})"
  | .set o k => s!"(.set {o} {pKVal k})"
  | .xor a b c => s!"(.xor {a} {b} {c})"
  | .mul a b c => s!"(.mul {a} {b} {c})"
  | .deref a b c m => s!"(.deref {a} {b} {c} {match m with | .cell => ".cell" | .pc => ".pc" | .fp => ".fp"})"
  | .jump a b c => s!"(.jump {a} {b} {c})"
  | .slot x f d => s!"(.slot {x} {f} {d})"
  | .keccak a b c d e f g h i j fl => s!"(.keccak {a} {b} {c} {d} {e} {f} {g} {h} {i} {j} {flagsName fl})"

partial def pStmt : PStmt → String
  | .op h o => s!"(.op {pHints h} {pOp o})"
  | .ite h c b s z e ed one n =>
      s!"(.ite {pHints h} {c} {b} {s} {pList (z.map pStmt)} {pBool e} {ed} {one} {pList (n.map pStmt)})"
  | .chain h j x e one s fs st =>
      s!"(.chain {pHints h} {j} {x} {e} {one} {s} {pNats fs} \
        {pList (st.map fun a => pList (a.map fun b => pList (b.map pStmt)))})"
  | .call h c =>
      let loop := match c.loop with
        | none => "none"
        | some l => s!"(some {pCount l})"
      s!"(.call {pHints h} ⟨{c.callee}, {c.nfp}, {c.entry}, {c.oc}, {pNats c.args}, {pNats c.rets}, {loop}, \
        {pBool c.tail}⟩)"
  | .loopNext h c n e oc one a k =>
      s!"(.loopNext {pHints h} {c} {n} {e} {oc} {one} {pNats a} \
        {pList (k.map fun (p, x, y, z) => s!"({p}, {x}, {y}, {z})")})"
  | .dispatch h cs n j x e one f a r =>
      s!"(.dispatch {pHints h} {pNats cs} {n} {j} {x} {e} {one} {f} {pNats a} {pNats r})"
  | .ret h o => s!"(.ret {pHints h} {o})"
  | .halt h o d => s!"(.halt {pHints h} {o} {d})"

def pBlock (b : List PStmt) : String := pList (b.map pStmt)
def pArms (as : List (List PStmt)) : String := pList (as.map pBlock)

partial def pTrie {α : Type} (f : α → String) : Trie α → String
  | .nil => ".nil"
  | .node v l r => s!"(.node {match v with | none => "none" | some a => s!"(some {f a})"} {pTrie f l} {pTrie f r})"

def pFills (fl : List (Nat × Nat)) : String := pList (fl.map fun (a, b) => s!"({a}, {b})")

/-! ## The flags a function uses -/

mutual
partial def flagsS (acc : List (String × KeccakFlags)) : PStmt → List (String × KeccakFlags)
  | .op _ (.keccak _ _ _ _ _ _ _ _ _ _ fl) =>
      if acc.any (·.1 == flagsName fl) then acc else acc ++ [(flagsName fl, fl)]
  | .ite _ _ _ _ z _ _ _ n => flagsB (flagsB acc z) n
  | .chain _ _ _ _ _ _ _ st => st.foldl (fun acc as => as.foldl flagsB acc) acc
  | _ => acc
partial def flagsB (acc : List (String × KeccakFlags)) (b : List PStmt) : List (String × KeccakFlags) :=
  b.foldl flagsS acc
end

def pFlagsLit (f : KeccakFlags) : String :=
  let place := match f.place with
    | some c => s!"some {c.val}"
    | none => "none"
  s!"⟨\{ odd := {f.odd}, outOdd := {f.outOdd}, val := {f.val}, state := {f.state}, two := {f.two}, place := \
    {place} }, rfl⟩"

/-! ## The places, packed -/

partial def entries : Trie (List (V × Loc)) → List (V × Loc)
  | .nil => []
  | .node v l r => v.getD [] ++ entries l ++ entries r

def sameLoc : Option Loc → Loc → Bool
  | some (.cell a), .cell b => a == b
  | some (.shifted a d), .shifted b e => a == b && d == e
  | _, _ => false

/-- The packed table of a function's codes `row` (`PlaceTable.ofRow`), checked to say what the map of its places says.
-/
def tableOf (name : String) (m : VMap Loc) (row : List Nat) : Except String PlaceTable := do
  let mut words := Array.replicate ((row.length + 63) / 64) 0
  for (c, k) in row.zipIdx do
    words := words.modify (k / 64) (· + c <<< (40 * (k % 64)))
  let t : PlaceTable := words.toList.zipIdx.foldl (fun t (w, i) => t.set i w) .nil
  for (v, l) in entries m.t do
    unless v.path.isEmpty && v.tag == 0 && v.idx < row.length do throw s!"{name}: a value that is not numbered"
    unless (t.places v).map (fun l => packLoc (some l)) == some (packLoc (some l)) &&
      sameLoc (unpackLoc (packLoc (some l))) l do
      throw s!"{name}: value {v.idx} has another place in the decoder's table than {packLoc (some l)}"
  for (c, k) in row.zipIdx do
    unless packLoc m[(PlaceTable.val k)]? == c do throw s!"{name}: value {k} has code {c} in the decoder's table"
  return t

/-! ## A function's slices -/

/-- A run of statements or of a stage's arms, the unit of a check. -/
inductive Slice where
  | block (b : List PStmt)
  /-- Arms `j` on of the `match` whose table is at `first`. -/
  | arms (first j : Nat) (as : List (List PStmt))
  /-- The three first instructions of the chain, whose stages have `n` instructions. -/
  | head (join x entry one sfp first n : Nat)

/-- A slice with its name in its function and its first instruction. -/
structure Piece where
  name : String
  pos : Nat
  size : Nat
  slice : Slice

/-- A part of a body: a run of statements, or a chain of `match`es with its stages' slices. -/
inductive Part where
  | block (p : Piece)
  | chain (name : String) (s : PStmt) (head : Piece) (stages : List (List Piece))

def Part.pieces : Part → List Piece
  | .block p => [p]
  | .chain _ _ h ss => h :: ss.flatten

/-- `xs` cut in runs of total size at most `most`, or of one element. -/
def packBy {α : Type} (most : Nat) (size : α → Nat) (xs : List α) : List (List α) := Id.run do
  let mut out : Array (List α) := #[]
  let mut cur : Array α := #[]
  let mut acc := 0
  for x in xs do
    if !cur.isEmpty && most < acc + size x then
      out := out.push cur.toList
      cur := #[]
      acc := 0
    cur := cur.push x
    acc := acc + size x
  if !cur.isEmpty then out := out.push cur.toList
  return out.toList

/-- The runs of `packBy`, each with its first position. -/
def cuts {α : Type} (most : Nat) (size : α → Nat) (xs : List α) : List (Nat × List α) :=
  ((packBy most size xs).foldl (fun (a, out) r => (a + r.length, out.push (a, r))) (0, #[])).2.toList

/-- The parts of a body. -/
def partsOf (j : Nat) (body : List PStmt) : List Part := Id.run do
  let mut out : Array Part := #[]
  let mut pos := 0
  for r in packBy maxSlice stmtSize body do
    let name := s!"{j}_{out.size}"
    let size := blockSize r
    let mut part := Part.block ⟨name, pos, size, .block r⟩
    if let [s@(.chain _ join x entry one sfp firsts stages)] := r then
      if maxSlice < size then
        let mut q := pos + 3
        let mut sts : Array (List Piece) := #[]
        for (st, k) in stages.zipIdx do
          let mut ps : Array Piece := #[]
          for (a, as) in cuts maxSlice blockSize st do
            ps := ps.push ⟨s!"{name}_{k}_{ps.size}", q, armsSize as, .arms (firsts.getD k 0) a as⟩
            q := q + armsSize as
          sts := sts.push ps.toList
        part := .chain name s ⟨s!"{name}_h", pos, 3, .head join x entry one sfp (firsts.headD 0) (stagesSize stages)⟩
          sts.toList
    out := out.push part
    pos := pos + size
  return out.toList

/-! ## Modules -/

/-- A function as the generator reads it. -/
structure FnData where
  j : Nat
  tf : TracedFn
  name : String
  pf : Placed
  tab : PlaceTable
  size : Nat
  pc : Nat
  /-- The frame size its code is resolved with. -/
  frame : Nat
  fills : List (Nat × Nat)
  /-- The number of its values, the length of its row in the decoder's table. -/
  values : Nat
  /-- Its parts, none for a function checked whole. -/
  parts : List Part

/-- What a module holds: functions, each with slices of it and whether it ends there. A large function is alone, in one
module or several. -/
structure Mod where
  fns : List (FnData × List Piece × Bool)
  /-- The modules of the same function before it. -/
  prev : List Nat := []

/-- The functions that end in a module. -/
def Mod.ends (m : Mod) : List FnData := m.fns.filterMap fun (f, _, last) => if last then some f else none

def modules (fs : List FnData) : List Mod := Id.run do
  let pieces (f : FnData) := f.parts.flatMap Part.pieces
  let mut out : Array Mod := #[]
  for l in packBy maxModule (·.size) fs do
    match l with
    | [f] =>
      let runs := if maxModule < f.size then packBy maxModule (·.size) (pieces f) else [pieces f]
      let k := out.size
      for (ps, i) in runs.zipIdx do
        out := out.push ⟨[(f, ps, i + 1 == runs.length)], List.range' k i⟩
    | _ => out := out.push { fns := l.map fun f => (f, pieces f, true) }
  return out.toList

def modName (n : String) : String := s!"LeanVM.Guest.Compiled.Placed.{n}"

def imp (n : String) : String := s!"public import {modName n}"

/-- The imports of the data of the functions `js`, `data j` the module of function `j`'s. -/
def dataImps (data : Nat → Nat) (js : List Nat) : List String :=
  (js.map data).eraseDups.map fun k => imp s!"Data{k}"

/-- The import of the module of function `j`, among modules with their functions. -/
def importOf (mods : List (String × List Nat)) (j : Nat) : List String :=
  (mods.find? (·.2.contains j)).toList.map (imp ·.1)

def kernelLit : String := "meta import LeanVM.Guest.KernelLit"
def natLit : String := "public meta import LeanVM.Guest.Packed.NatLit"

/-- The functions `js` in a module's header. -/
def span (js : List Nat) : String :=
  if js.length ≤ 1 then s!"function {js.headD 0}" else s!"functions {js.headD 0} to {js.getLastD 0}"

def file (n what : String) (imports : List String) (opens body : String) : System.FilePath × String :=
  (dir / s!"{n}.lean", LeanVM.Generated.mark <|
    s!"/-\n  {modName n}\n\n  \
      Generated by `lake exe guest-placed` (Proofs/lean_vm/cli/GuestPlaced.lean); do not edit.\n  {what}\n-/\n\n" ++
    "module\n\n" ++ String.join (imports.map (· ++ "\n")) ++
    "\nset_option Elab.async false\nset_option maxRecDepth 100000\n\n" ++
    s!"namespace LeanVM.Guest.Compiled.GuestPlaced\n\nopen {opens}\n\n@[expose] public section\n\n" ++
    body ++ "end\nend LeanVM.Guest.Compiled.GuestPlaced\n")

end GuestPlaced
