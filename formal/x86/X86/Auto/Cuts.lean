module

public import X86.Auto.Cmd

/-!
# `auto_cuts`: a function's cuts from its skeleton

A skeleton (`Skel`) names the cuts a proof needs by what they are in the Rust, never by directive, register or
offset: the `k`th loop head, the return from the call a walk from another cut reaches, an element carved from a
heap range at another cut. `autoCuts` infers every template (`inferAt`, `inferCall`, the carve's aliases by
`aliasCands`) and prunes each loop head by every edge into it (`prune`, with `solveσ` solving a named value kept only
inside a pointer), round after round until nothing changes. `auto_cuts [c₁, …] := sk` adds the templates as
definitions. Untrusted: every edge is decided in the proof.
-/

namespace X86.Auto

open X86.Sym X86.Cfg

@[expose] public section

/-- A cut of the skeleton; cut `0` is the entry, the skeleton's `j`th is cut `j + 1`. -/
inductive CutKind where
  /-- The `k`th loop head (back edges' targets, by address); its heap ranges (`none`: the skeleton's), the named
  values born here with their values at the first edge, element regions `(g, sz, h)` placed here (base ghost `g` a
  named value, heap range `h`), affine forms over the named values the loop steps (`q + 24 j`), preferred as
  locations (at the first edge they may coincide with a named value, `j = 0`), the cuts whose edges into it are
  feasible (the first defines it; `[]`: every walked cut). -/
  | head (k : Nat) (heap : Option (List (Sym × Sym)) := none) (init : List (Nat × Sym) := [])
      (elems : List (Nat × Nat × Nat) := []) (forms : List Sym := []) (srcs : List Nat := [])
  /-- Back from the call the walk from cut `src` reaches, its results `res`, its heap ranges (`none`: `src`'s). -/
  | call (src : Nat) (res : List (Reg64 × Nat)) (heap : Option (List (Sym × Sym)) := none)
  /-- Cut `src` with an element region of `sz` bytes carved from heap range `h`, its base ghost `g` at address `x`
  (over the named values); walks start here, not at `src`. -/
  | carve (src : Nat) (g : Nat) (x : Sym) (sz : Nat) (h : Nat)

/-- A function's skeleton: its code, the entry's cut, the named values with their values at the entry, the heap
ranges over the named values (from the first loop head on), the cuts. -/
structure Skel where
  code : List Directive
  jumps : List (Nat × Nat)
  fsz : Nat
  entry : Cut2H
  named : List (Nat × Sym)
  heap : List (Sym × Sym) := []
  /-- Regions every cut after the entry keeps, by base ghost (a caller's buffer), reached by their ghost's value. -/
  regions : List (Nat × Nat) := []
  cuts : List CutKind

/-- `x` in an increasing list without repetition. -/
def insertN (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertN x ys

/-- A trap's block: `ud2` after the label. -/
def trapAt (code : List Directive) (t : Nat) : Bool := match code[t + 1]? with
  | some (.instr (.regular _ _ .ud2)) => true
  | _ => false

/-- The loop heads: back edges' targets that are not traps, by address. -/
def heads (code : List Directive) (jumps : List (Nat × Nat)) : List Nat :=
  (jumps.filter fun p => p.2 ≤ p.1 && !trapAt code p.2).foldr (fun p acc => insertN p.2 acc) []

/-- The named values kept as they are. -/
def keepNamed (named : List (Nat × Sym)) : List (Nat × Sym) := named.map fun p => (p.1, .var p.1)

namespace Skel

variable (sk : Skel)

/-- The directives walks stop at. -/
def stops : List Nat := heads sk.code sk.jumps

/-- Cut `j`'s walk is run (not the source of a carve). -/
def walked (j : Nat) : Bool := !(sk.cuts.any fun c => match c with
  | .carve src _ _ _ _ => src == j
  | _ => false)

/-- The leaves of the walk from a cut. -/
def leaves (c : Cut2H) : List Leaf := (run sk.code sk.jumps sk.stops c.i c.toCut2.S).getD []

/-- Every heap range the skeleton names. -/
def heaps : List (Sym × Sym) := sk.heap ++ sk.cuts.flatMap fun c => match c with
  | .head _ (some h) _ _ _ _ => h
  | .call _ _ (some h) => h
  | _ => []

/-- The named values that are locations' candidates: not a heap range's ghost whose entry value is a compound
affine form (the slots' base `base + 8 s` is no register's value, though at the entry a pointer has it). -/
def live : List (Nat × Sym) := sk.named.filter fun p =>
  !(sk.heaps.any fun h => h.1 == .var p.1 || h.2 == .var p.1) || (lin p.2).ts.length ≤ 1 && (lin p.2).c == 0

/-- Every named value a cut after the entry keeps: the live entry ones, those born at a head, the results. -/
def kept : List (Nat × Sym) := keepNamed (sk.live ++ sk.cuts.flatMap fun c => match c with
  | .head _ _ init _ _ _ => init
  | .call _ res _ => res.map fun q => (q.2, Sym.var q.2)
  | .carve _ g x _ _ => [(g, x)])

/-- The regions every cut keeps and element regions, each reached through its base ghost. -/
def withRegions (c : Cut2H) (elems : List (Nat × Nat × Nat)) : Cut2H :=
  let rs := c.rs ++ sk.regions ++ elems.map fun e => (e.1, e.2.1)
  let r0 := c.rs.length + sk.regions.length
  let hregs := elems.zipIdx.map fun q => (r0 + q.2, q.1.2.2)
  let al : List (Sym × Nat × Int) :=
    (sk.regions ++ elems.map fun e => (e.1, e.2.1)).zipIdx.map fun q => (.var q.1.1, c.rs.length + q.2, 0)
  { c with rs, hregs, aliases := al }

/-- The named values at an edge from cut `j`: their values at the entry, else kept. -/
def σE (j : Nat) : List (Nat × Sym) := if j == 0 then sk.named else []

/-- `t` with the named values `σ` gives replaced. -/
def substV (σ : List (Nat × Sym)) : Sym → Sym
  | .var j => (σ.lookup j).getD (.var j)
  | .bin op w a b => .bin op w (substV σ a) (substV σ b)
  | .un op w a => .un op w (substV σ a)
  | t => t

/-- Each register whose leaf value is a form's at the first edge holds that form. -/
def withForms (nm : List (Nat × Sym)) (forms : List Sym) (S : SState) (c : Cut2H) : Cut2H :=
  let pick := fun r => (S.reg r).bind fun v => forms.find? fun f => linEq (substV nm f) v
  { c with regs := (regOrder.filter (· != .rsp)).foldl (fun regs r => match pick r with
      | some f => regs.filter (·.1 != r) ++ [(r, f)]
      | none => regs) c.regs }

/-- Registers and frame words a leaf of a walk from `A` holds as pointers into a region `c` keeps (by base ghost), as
`c`'s. -/
def fixPtrs (A : Cut2H) (S : SState) (c : Cut2H) : Cut2H :=
  let tr : Sym → Option Sym := fun v => match v with
    | .ptr ra o => if ra == 0 then none else (A.rs[ra]?).bind fun q =>
        (c.rs.findIdx? (·.1 == q.1)).map fun rb => Sym.ptr rb o
    | _ => none
  let extra := regOrder.filterMap fun r =>
    if c.regs.any (·.1 == r) then none else (S.reg r).bind fun v => (tr v).map (r, ·)
  let ws := S.mem ++ S.known
  let offs := ((ws.filter fun w => w.r == 0 && w.n == 8).map (·.off)).eraseDups
  let words := offs.filterMap fun o => if c.words.any (·.off == o) then none else match findWrite 0 o ws with
    | some (v, 0) => if (List.range 8).all (fun i => findWrite 0 (o + i) ws == some (v, i)) then
        (tr v).map fun t => (⟨0, o, 8, t⟩ : Write) else none
    | _ => none
  { c with regs := c.regs ++ extra, words := c.words ++ words }

/-- Cut `j + 1`'s template from the current ones `cs` (entry first). -/
def infer1 (cs : List Cut2H) (j : Nat) : CutKind → Option Cut2H
  | .head k heap init elems forms srcs => do
    let hd ← (heads sk.code sk.jumps)[k]?
    let (src, S) ← (srcs ++ List.range (j + 1)).findSome? fun s =>
      if !sk.walked s || !(srcs.isEmpty || srcs.contains s) then none else
      (cs[s]?.bind fun c => (sk.leaves c).find? (·.stop == .at hd)).map fun lf => (s, lf.S)
    let nm := init ++ (if src == 0 then sk.live else sk.kept)
    let c := sk.withRegions (inferAt hd sk.fsz nm S (heap := heap.getD sk.heap)) elems
    let c := match cs[src]? with
      | some A => fixPtrs A S c
      | none => c
    let c := withForms nm forms S c
    some { c with ret := retOf sk.code sk.jumps sk.stops c }
  | .call src res heap => do
    let A ← cs[src]?
    let lf ← (sk.leaves A).find? fun lf => match lf.stop with
      | .call _ _ => true
      | _ => false
    let i ← match lf.stop with
      | .call _ i => some i
      | _ => none
    let nm := if src == 0 then sk.live else sk.kept
    let c := fixPtrs A lf.S (sk.withRegions (inferCall i sk.fsz nm lf.S res (heap.getD A.heap)) [])
    let S' := relinE (if src == 0 then sk.named else []) A.toCut c.toCut lf.S
    let σ := infer (if src == 0 then sk.named else []) (exOf res []) A.toCut c.toCut S'
    let c := { c with words := c.words.filter (wordOk σ (exOf res []) A.toCut c.toCut S') }
    some { c with ret := retOf sk.code sk.jumps sk.stops c }
  | .carve src g x sz h => do
    let A ← cs[src]?
    let r := A.rs.length
    let al : List (Sym × Nat × Int) := (aliasCands A.toCut2.S x).map fun t => (t, r, 0)
    some { A with rs := A.rs ++ [(g, sz)], hregs := [(r, h)], aliases := al }

/-- The named values born at the loop head at `i`. -/
def initOf (i : Nat) : List (Nat × Sym) := (sk.cuts.findSome? fun c => match c with
  | .head k _ init _ _ _ => if (heads sk.code sk.jumps)[k]? == some i then some init else none
  | _ => none).getD []

/-- The cuts whose edges into the loop head at `i` are feasible (`[]`: all). -/
def srcsOf (i : Nat) : List Nat := (sk.cuts.findSome? fun c => match c with
  | .head k _ _ _ _ srcs => if (heads sk.code sk.jumps)[k]? == some i then some srcs else none
  | _ => none).getD []

/-- An edge from cut `s` into the loop head at `i` is one the proof takes. -/
def feasible (i s : Nat) : Bool := sk.walked s && ((sk.srcsOf i).isEmpty || (sk.srcsOf i).contains s)

/-- The first walked cut before `j + 1` whose walk reaches directive `i`: a head's defining edge. -/
def defSrc (cs : List Cut2H) (j i : Nat) : Option Nat := (sk.srcsOf i ++ List.range (j + 1)).find? fun s =>
  sk.feasible i s && ((cs[s]?.map fun c => (sk.leaves c).any (·.stop == .at i)).getD false)

/-- A loop head pruned by every edge into it from a walked cut. -/
def prune1 (cs : List Cut2H) (j : Nat) (B : Cut2H) : Cut2H :=
  let d := sk.defSrc cs j B.i
  (List.range cs.length).foldl (fun B s =>
    if !sk.feasible B.i s then B else match cs[s]? with
      | some A => (sk.leaves A).foldl (fun B lf =>
        if lf.stop == .at B.i then
          prune (sk.σE s ++ if d == some s then sk.initOf B.i else []) A B lf.S else B) B
      | none => B) B

/-- Two templates agree. -/
def cutEq (a b : Cut2H) : Bool :=
  a.i == b.i && a.rs == b.rs && a.regs == b.regs && a.words == b.words && a.aliases == b.aliases && a.ret == b.ret &&
    a.heap == b.heap && a.hregs == b.hregs && a.dirty == b.dirty

/-- One round: each cut inferred from the templates before it, each loop head pruned by its edges, the other cuts
inferred again from the pruned heads. -/
def round (cs : List Cut2H) : List Cut2H :=
  let cs1 := sk.cuts.zipIdx.foldl (fun acc q => acc.set (q.2 + 1) ((sk.infer1 acc q.2 q.1).getD sk.entry)) cs
  let cs2 := sk.cuts.zipIdx.foldl (fun acc q => match q.1 with
    | .head .. => acc.set (q.2 + 1) (sk.prune1 cs1 q.2 (acc[q.2 + 1]?.getD sk.entry))
    | _ => acc) cs1
  sk.cuts.zipIdx.foldl (fun acc q => match q.1 with
    | .head .. => acc
    | _ => acc.set (q.2 + 1) ((sk.infer1 acc q.2 q.1).getD sk.entry)) cs2

/-- Rounds until nothing changes. -/
def fix : Nat → List Cut2H → List Cut2H
  | 0, cs => cs
  | n + 1, cs => let cs' := sk.round cs; if (cs'.zip cs).all fun p => cutEq p.1 p.2 then cs else fix n cs'

end Skel

/-- **The cuts of a skeleton**, the entry's excluded. -/
def autoCuts (sk : Skel) : List Cut2H :=
  (sk.fix 8 (sk.entry :: sk.cuts.map fun _ => sk.entry)).drop 1

end

open Lean Elab Command

/-- Adds each cut of `cs` under its name. -/
public meta def addCuts (names : List Name) (cs : List Cut2H) : CommandElabM Unit := do
  unless names.length == cs.length do throwError "auto_cuts: {names.length} names for {cs.length} cuts"
  for (n, c) in names.zip cs do addCut n c

/-- `auto_cuts [c₁, …, cₙ] := sk`: the templates of the skeleton `sk`'s cuts, as the definitions `c₁ … cₙ`. -/
syntax (name := autoCutsCmd) "auto_cuts " "[" ident,* "]" " := " term : command

macro_rules
  | `(auto_cuts [$ns,*] := $t) => do
    let names := ns.getElems.toList.map (·.getId)
    `(#eval show Lean.Elab.Command.CommandElabM Unit from X86.Auto.addCuts $(quote names) (X86.Auto.autoCuts $t))

end X86.Auto
