import LeanVM.Cli.Placed.Print
import LeanVM.Cli.Placed.Sound
import LeanVM.Compiler.Check.Moded.Pieces

/-!
# The modedness check of a large function, in parts

The walk of `Check/Moded/Walk.lean` cut between the statements of the body, a chain of `match`es stage by stage: one
kernel check a part, from a literal state to a literal state, and `ModedWalk.flat_run`, `ModedWalk.flat_chain`,
`ModedWalk.flat_stage` glue them. The states are the walk's own, run natively. Nothing written is trusted.
-/

open LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Compiler LeanVM.Guest.Compiled.GuestInput LeanVM.Cli

namespace GuestPlaced

/-! ## The core's instructions, printed -/

def pVs (vs : List V) : String := pList (vs.map pV)

def pCoreDest : Dest → String
  | .stack cs => s!"(.stack {pVs cs})"
  | .heap p off len => s!"(.heap {pV p} {off} {len})"

def pCoreHint : LeanVM.Core.Hint → String
  | .witness s d => s!"(.witness {s.quote} {pCoreDest d})"
  | .bits v st n d => s!"(.bits {pV v} {st} {n} {pCoreDest d})"
  | .bitsExp v n d => s!"(.bitsExp {pV v} {n} {pCoreDest d})"
  | .digitsExp v nb nd db st sc d =>
      let c := match sc with | some c => s!"(some {pV c})" | none => "none"
      s!"(.digitsExp {pV v} {nb} {nd} {db} {st} {c} {pCoreDest d})"
  | .windowsExp v st w n d => s!"(.windowsExp {pV v} {st} {w} {n} {pCoreDest d})"
  | .limbs v d => s!"(.limbs {pV v} {pVs d})"
  | .log2Ceil b n fl dst => s!"(.log2Ceil {pCoreDest b} {n} {fl} {pV dst})"
  | .inverse x d => s!"(.inverse {pV x} {pV d})"
  | .alloc d n => s!"(.alloc {pV d} {n})"
  | .allocDyn d s => s!"(.allocDyn {pV d} {pV s})"

def pAtom : Atom → String
  | .const d k => let (a, b, c) := limbsOf k; s!"(.const {pV d} (LeanVM.Core.word {a} {b} {c}))"
  | .add d a b => s!"(.add {pV d} {pV a} {pV b})"
  | .mul d a b => s!"(.mul {pV d} {pV a} {pV b})"
  | .copy d s => s!"(.copy {pV d} {pV s})"
  | .load d p off => s!"(.load {pV d} {pV p} {off})"
  | .assertEq a b => s!"(.assertEq {pV a} {pV b})"
  | .assertNe x inv p => s!"(.assertNe {pV x} {pV inv} {pV p})"
  | .rangeCheck x y t1 t2 k => s!"(.rangeCheck {pV x} {pV y} {pV t1} {pV t2} {pV k})"
  | .assertInK a b => s!"(.assertInK {pV a} {pV b})"
  | .keccak ins outs f => s!"(.keccak {pVs ins} {pVs outs} {flagsName f})"
  | .frameAddr p run => s!"(.frameAddr {pV p} {pVs run})"
  | .hint h => s!"(.hint {pCoreHint h})"
  | .touch t p => s!"(.touch {pV t} {pV p})"

partial def pTrieOf {α : Type} (f : α → String) : Trie α → String
  | .nil => ".nil"
  | .node v l r => s!"(.node {match v with | none => "none" | some a => s!"(some {f a})"} {pTrieOf f l} {pTrieOf f r})"

/-! ## The parts -/

/-- A function of more instructions is checked in parts. -/
def maxModed : Nat := 3500

/-- What a statement costs the walk, about: a call reads its frame's hints. -/
def modedCost (b : List PStmt) : Nat :=
  blockSize b + 12 * (b.filter fun | .call .. | .loopNext .. | .dispatch .. => true | _ => false).length

def pSt (s : ModedWalk.St) : String :=
  let q := match s.q with
    | .e => ".e"
    | .mk h b c => s!"(.mk {pList (h.map pCoreHint)} {pList (b.map pRHint)} {pList (c.map pCoreHint)})"
  let cur := match s.cur with | none => "none" | some a => s!"(some {pAtom a})"
  s!"⟨{nhex s.S}, {nhex s.O}, {pTrie toString s.H}, .nil, {cur}, {q}, {pBool s.res}⟩"

/-- A step of the walk over the body, `rest` the names of the parts after it. -/
inductive MStep where
  | run (name : String) (b : List PStmt) (rest : List String)
  | head (name : String) (s : PStmt) (rest : List String)
  | stage (name : String) (as : List (List PStmt)) (next : List String) (rest : List String)
  | after

def mSteps : List Part → List MStep
  | [] => []
  | p :: ps =>
    let rest := ps.map fun | .block p => s!"b{p.name}" | .chain n .. => s!"c{n}"
    match p with
    | .block q => match q.slice with
      | .block b => .run s!"b{q.name}" b rest :: mSteps ps
      | _ => mSteps ps
    | .chain n s _ sts =>
      let names := (List.range sts.length).map fun k => s!"g{n}_{k}"
      let arms := match s with | .chain _ _ _ _ _ _ _ ss => ss | _ => []
      .head s!"c{n}" s rest :: (arms.zipIdx.map fun (as, k) => .stage (names.getD k "") as (names.drop (k + 1)) rest) ++
        .after :: mSteps ps

/-- `modedB` of the function `f` in parts: the context, the checks, and `mo{j}`. `hs` is the term of its hints by
position, `HS` their value. -/
def modedParts (f : FnData) (hs : String) (HS : List (Nat × List LHint)) : Except String (List Chunk) := do
  let j := f.j
  let core := f.tf.core.body
  let HM ← match ModedWalk.hintMask HS 0 fun HM => .ok ⟨HM, 0, .nil, .nil, none, .e, false⟩ [] 0 with
    | .ok s _ _ => pure s.S
    | .no => throw s!"{f.name}: the hints' mask"
  let HT := hintsTrieS HS
  let cells (a n L M F : Nat) : Except String (Nat × Nat × Nat) :=
    match ModedWalk.cellsR ⟨f.tab, 0, 0, 0, {}, fun _ _ => false⟩ ((core.drop a).take n) L M F with
    | .ok s _ F => .ok (s.S, s.O, F)
    | .no => throw s!"{f.name}: the core's cells"
  let N := core.length
  let (LC, MC, FC) ← cells 0 N 0 0 0
  let E : ModedWalk.Env := ⟨f.tab, LC, MC, HM, HT, constPow core⟩
  let n := f.size
  let cs (k : Nat) := s!"(cr{j}.drop {k})"
  -- the last run is checked with the end of the body
  let steps := mSteps f.parts
  let (steps, last) := match steps.reverse with
    | .run x b _ :: r => (r.reverse, some (x, b))
    | _ => (steps, none)
  let mut st : ModedWalk.St := ⟨ModedWalk.entryN f.tf, 0, .nil, .nil, none, .e, false⟩
  let mut states := s!"noncomputable def f{j}_0 : ModedWalk.St := {pSt st}\n\n"
  let mut checks : Array (Nat × String) := #[]
  let mut glue : Array String := #[]
  let mut i := 0
  let mut k := 0
  let mut pos := 0
  -- where the pass over the core is cut
  let mut cuts : Array Nat := #[0]
  let mut acc := 0
  for s in steps do
    if let .after := s then glue := glue.push "ModedWalk.good_after"; continue
    let here := s!"{pos} {cs k} f{j}_{i}"
    let (r, t, w) := match s with
      | .run x b _ => (ModedWalk.runT E b pos (core.drop k) st, s!"(ModedWalk.runT E{j} {x} {here})", modedCost b)
      | .head x s _ =>
        (ModedWalk.chainT0 E s pos (core.drop k) st, s!"(ModedWalk.chainT0 E{j} ({x}.headD default) {here})", 30)
      | .stage x as nx _ =>
        let (ex, exl) := if nx.isEmpty then (1, 0) else (2, 2)
        (ModedWalk.stageT E as (ModedWalk.armsHd (core.drop k)) pos ex exl st,
          s!"(ModedWalk.stageT E{j} {x} (ModedWalk.armsHd {cs k}) {pos} {ex} {exl} f{j}_{i})", (as.map modedCost).sum)
      | .after => (.no, "", 0)
    let .ok st' left pos' := ModedWalk.cut r | throw s!"{f.name}: the modedness walk stops in step {i}"
    let (k', left) := match s with
      | .stage .. => (k + 1, "[]")
      | _ => (N - left.length, cs (N - left.length))
    let e := s!"e{j}_{i + 1}"
    let mut txt := s!"kernel_rfl {e} : ModedWalk.cut {t} = .ok f{j}_{i + 1} {left} {pos'}\n\n"
    match s with
    | .run x _ rest => glue := glue.push s!"ModedWalk.flat_run (c := {x}) (rest := {pList rest}) {e}"
    | .head x _ rest => glue := glue.push s!"ModedWalk.flat_chain (c := {x}) (rest := {pList rest}) rfl rfl {e}"
    | .stage x _ nx rest =>
      txt := s!"kernel_rfl m{j}_{i + 1} : ModedWalk.isNil (ModedWalk.armsHd {cs k}) = false\n\n" ++ txt
      glue := glue.push s!"ModedWalk.flat_stage (pas := {x}) (sts := {pList nx}) (rest := flatR {pList rest}) \
        (k := {k}) (k' := {k'}) rfl rfl rfl rfl m{j}_{i + 1} {e}"
    | .after => pure ()
    states := states ++ s!"noncomputable def f{j}_{i + 1} : ModedWalk.St := {pSt st'}\n\n"
    checks := checks.push (w, txt)
    st := st'; pos := pos'; k := k'; i := i + 1; acc := acc + w
    if 30000 ≤ acc then cuts := cuts.push k; acc := 0
  let (lastName, lastBody) := last.getD ("", [])
  unless ModedWalk.isOk (ModedWalk.wL E lastBody 0 pos (core.drop k) st) n do
    throw s!"{f.name}: the modedness walk's end"
  checks := checks.push (modedCost lastBody,
    s!"kernel_rfl e{j}_end : \
      ModedWalk.isOk (ModedWalk.wL E{j} (flatR {if last.isSome then s!"[{lastName}]" else "[]"}) 0 {pos} \
      {cs k} f{j}_{i}) {n} = true\n\n")
  glue := glue.push s!"ModedWalk.good_end e{j}_end"
  -- the pass over the core
  let mut c := (0, 0, 0)
  let mut cglue : Array String := #[]
  for (a, q) in cuts.toList.zipIdx do
    let b := cuts[q + 1]?
    let c' ← cells a ((b.getD N) - a) c.1 c.2.1 c.2.2
    let ss := match b with | some b => s!"({cs a}.take {b - a})" | none => cs a
    checks := checks.push ((b.getD N) - a, s!"kernel_rfl z{j}_{q} : ModedWalk.cellsR E{j} {ss} {nhex c.1} {nhex c.2.1} \
      {nhex c.2.2} = ModedWalk.retC {nhex c'.1} {nhex c'.2.1} {nhex c'.2.2}\n\n")
    cglue := cglue.push (if b.isSome then s!"ModedWalk.cells_at z{j}_{q} rfl" else s!"z{j}_{q}")
    c := c'
  let ctx := s!"noncomputable def cr{j} : List Stmt := tf{j}.core.body\n\n" ++
    s!"noncomputable def HM{j} : ℕ := {nhex HM}\n\n" ++
    s!"noncomputable def HT{j} : NMap (List LHint) := ⟨data% {pTrieOf pHints HT.t}⟩\n\n" ++
    s!"noncomputable def LC{j} : ℕ := {nhex LC}\n\nnoncomputable def MC{j} : ℕ := {nhex MC}\n\n\
      noncomputable def FC{j} : ℕ := {nhex FC}\n\n" ++
    s!"noncomputable def E{j} : ModedWalk.Env := ⟨tab{j}, LC{j}, MC{j}, HM{j}, HT{j}, constPow cr{j}⟩\n\n" ++ states
  let start (HM : String) := s!".ok ⟨{HM}, 0, .nil, .nil, none, .e, false⟩ [] 0"
  let head := [s!"kernel_rfl hM{j} : ModedWalk.hintMask {hs} 0 (fun HM => {start "HM"}) = {start s!"HM{j}"}\n\n",
    s!"kernel_rfl hT{j} : hintsTrieS {hs} = HT{j}\n\n"]
  let fin := s!"kernel_rfl lc{j} : pf{j}.locs = tab{j}.locs\n\n" ++
    s!"kernel_rfl hE{j} : E{j} = ⟨tab{j}, LC{j}, MC{j}, HM{j}, HT{j}, constPow tf{j}.core.body⟩\n\n" ++
    s!"theorem goodC{j} : ModedWalk.Cells E{j} (cr{j}.drop 0) 0 0 0 LC{j} MC{j} FC{j} :=\n  \
      {" <|\n  ".intercalate cglue.toList}\n\n" ++
    s!"theorem good{j} : ModedWalk.GoodL E{j} {n} \
      (flatR {pList (f.parts.map fun | .block p => s!"b{p.name}" | .chain n .. => s!"c{n}")}) 0 \
      (cr{j}.drop 0) f{j}_0 :=\n  {" <|\n  ".intercalate glue.toList}\n\n" ++
    s!"kernel_rfl hD{j} : ModedWalk.Cells E{j} (cr{j}.drop 0) 0 0 0 LC{j} MC{j} FC{j} = \
      ModedWalk.Cells E{j} tf{j}.core.body 0 0 0 \
      LC{j} MC{j} FC{j}\n\n" ++
    s!"kernel_rfl hG{j} : ModedWalk.GoodL E{j} {n} \
      (flatR {pList (f.parts.map fun | .block p => s!"b{p.name}" | .chain n .. => s!"c{n}")}) 0 \
      (cr{j}.drop 0) f{j}_0 =\n    ModedWalk.GoodL E{j} {n} pf{j}.fn.body 0 tf{j}.core.body \
      ⟨ModedWalk.entryN tf{j}, 0, .nil, .nil, none, .e, false⟩\n\n" ++
    s!"theorem mo{j} : modedB tf{j} pf{j} (hintsOf (hintsTrieS {hs})) = true :=\n  \
      ModedWalk.modedB_of_good hT{j} lc{j} hM{j} hE{j} (hD{j}.mp goodC{j}) (hG{j}.mp good{j})\n\n"
  return ⟨j, 0, ctx, false⟩ :: head.map (fun s => ⟨j, n / 8, s, false⟩) ++
    checks.toList.map (fun (w, s) => ⟨j, w, s, false⟩) ++ [⟨j, 0, fin, true⟩]

end GuestPlaced
