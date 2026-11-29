module

public import X86.Pilot.DropCallSeq

/-!
# Pilot: `<Vec<T> as Drop>::drop` whose elements call drop glue

The slice drop (pointer in RDI, count in RSI) of elements of a fixed size, each element's steps (`DropCallSeq.Step`,
offsets in the element) run in order: a vector freed, or a call to a drop callee whose arguments are words or
addresses of the element. As `DropLoop`, a boundary is before the loop (`pre`), in an element (`loop`, the element a
region of its own at its index) or after it (`post`); a register a boundary knows is an affine form (`DropLoop.Aff`,
read back by `DropLoop.rd`) or a word of the current element (`KV.ew`, a pointer kept across a call). One decided
check (`allOk`) covers every turn.
-/

namespace X86.Pilot.DropCallLoop

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall
open X86.Pilot.DropFields (cs6 memR memR_iff allOf_of callRet)
open X86.Pilot.DropLoop (Aff Ph lenA cntA rd condK symOf vl)
open X86.Pilot.DropCallSeq (Step)

@[expose] public section

/-- A slice drop's shape: the pushes and saves, the stack its callees use beyond `free`'s, the element's size and
steps. -/
structure Shape where
  P : Nat
  saves : List (Reg64 × Nat)
  D : Nat
  esz : Nat
  steps : List Step

/-- As a `DropLoop` slice shape, for its readers. -/
def lsh (sh : Shape) : DropLoop.Shape := ⟨0, sh.P, sh.saves, [], sh.esz, [], none⟩

/-- A known register: an affine form, or a word of the current element. -/
inductive KV where
  | aff (a : Aff)
  | ew (o : Nat)

/-- A boundary between walks: its directive, phase, steps done in the element, registers known. -/
structure Bnd where
  j : Nat
  ph : Ph
  v : Nat
  rv : List (Reg64 × KV)

def bget (bs : List Bnd) (i : Nat) : Bnd := bs.getD i ⟨0, .post, 0, []⟩
def stepAt (sh : Shape) (v : Nat) : Step := sh.steps.getD v (.vec 0 0)

/-- The affine registers. -/
def affs (rv : List (Reg64 × KV)) : List (Reg64 × Aff) :=
  rv.filterMap fun p => match p.2 with
    | .aff a => some (p.1, a)
    | .ew _ => none

/-- An element's capacity zero. -/
def zeroE (c : Nat) : SBool := .cmp .eq .W64 (.load 2 c 8) (.lit 0)

/-- A count test: before the loop the count, at an element's end the remaining count. -/
def advK (sh : Shape) (B : Bnd) (c : SBool) (b : Bool) : Option (Ph × Nat × Bool × Bool) :=
  match condK (lsh sh) (B.ph == .loop) (affs B.rv) c with
  | some (d, f) =>
    if B.ph == .pre && (d.eqb lenA || d.eqb lenA.neg) then some (if b != f then .post else .loop, 0, false, false)
    else if B.ph == .loop && B.v == sh.steps.length && (d.eqb cntA || d.eqb cntA.neg) then
      some (if b != f then .post else .loop, 0, true, false)
    else none
  | none => none

/-- Where a leaf's conditions lead from `B`: the phase and steps done, whether the index steps, whether the current
capacity was found nonzero. -/
def adv (sh : Shape) (B : Bnd) (cs : List (SBool × Bool)) : Option (Ph × Nat × Bool × Bool) :=
  match cs with
  | [] => some (B.ph, B.v, false, false)
  | [(c, b)] =>
    match B.ph, stepAt sh B.v with
    | .loop, .vec c0 _ =>
      if decide (B.v < sh.steps.length) && c == zeroE c0 then some (.loop, if b then B.v + 1 else B.v, false, !b)
      else advK sh B c b
    | _, _ => advK sh B c b
  | _ => none

/-- A target's form as the source reads it. -/
def trOf (B : Bnd) (st : Bool) (a : Aff) : Aff := if B.ph = .pre then a.at0 else if st then a.nx else a

/-- A target register read from `S`: its affine form through `tr`, or (in the same element) the element's word. -/
def kvOk (sh : Shape) (lp : Bool) (S : SState) (src : List (Reg64 × Aff)) (tr : Aff → Aff) (same : Bool)
    (p : Reg64 × KV) : Bool :=
  decide (p.1 ≠ .rsp) && match p.2 with
  | .aff a => (match S.reg p.1 with
    | some s => (match rd (lsh sh) lp src 8 s with | some a' => a'.eqb (tr a) | none => false)
    | none => false)
  | .ew o => same && decide (o + 8 ≤ sh.esz) && S.reg p.1 == some (.load 2 o 8)

/-- `S`'s registers read as `rv`'s; every other callee-saved register saved, or untouched and unknown to `B`. -/
def regsOk (sh : Shape) (S : SState) (B : Bnd) (tr : Aff → Aff) (same : Bool) (rv : List (Reg64 × KV)) : Bool :=
  rv.all (kvOk sh (B.ph == .loop) S (affs B.rv) tr same) &&
  cs6.all fun q => memR q rv || memR q sh.saves || (S.reg q == some (.reg q) && !memR q B.rv)

/-- The first boundary (after `b` if `fwd`) at directive `j` with phase `ph` and `v` steps done. -/
def tgt (bs : List Bnd) (b j : Nat) (ph : Ph) (v : Nat) (fwd : Bool) : Option Nat :=
  (List.range bs.length).find? fun i =>
    (!fwd || decide (b < i)) && (bget bs i).j == j && decide ((bget bs i).ph = ph) && (bget bs i).v == v

def tgtOk (sh : Shape) (bs : List Bnd) (b j : Nat) (ph : Ph) (v : Nat) (fwd : Bool) (B : Bnd) (S : SState)
    (st call : Bool) : Bool :=
  match tgt bs b j ph v fwd with
  | some i => regsOk sh S B (trOf B st) (B.ph == .loop && ph == .loop && !st) (bget bs i).rv &&
      (!call || (bget bs i).rv.all fun p => calleeSaved p.1)
  | none => false

def exitOk (sh : Shape) (S : SState) (B : Bnd) : Bool :=
  popsOk S 1 sh.saves && cs6.all fun q => memR q sh.saves || !memR q B.rv

/-- A callee's argument: a word or an address of the element. -/
def argOk (sh : Shape) (S : SState) (a : Reg64 × Sym) : Bool :=
  S.reg a.1 == some a.2 && match a.2 with
  | .load 2 o 8 => decide (o + 8 ≤ sh.esz)
  | .ptr 2 _ => true
  | _ => false

/-- A leaf's stop, its conditions leading to `ph'`, `v'`. -/
def stopOk (sh : Shape) (bs : List Bnd) (b jc : Nat) (lf : Leaf) (ph' : Ph) (v' : Nat) (st nz : Bool) : Bool :=
  let B := bget bs b
  match lf.stop with
  | .at j => !nz && lf.S.reg .rsp == some (.ptr 1 8) &&
      tgtOk sh bs b j ph' v' (decide (ph' = B.ph) && v' == B.v && !st) B lf.S st false
  | .call l j => j == jc && decide (B.ph = .loop) && decide (B.v < sh.steps.length) && decide (ph' = .loop) &&
      v' == B.v && !st && lf.S.reg .rsp == some (.ptr 1 0) &&
      tgtOk sh bs b j .loop (B.v + 1) false B lf.S false true &&
      (match stepAt sh B.v with
       | .vec _ p => nz && l == "free" && lf.S.reg .rdi == some (.load 2 p 8)
       | .call l' as => !nz && l == l' && as.all (argOk sh lf.S))
  | .ret a => !nz && a == .load 1 (sh.P + 8) 8 && lf.S.reg .rsp == some (.ptr 1 ((sh.P + 16 : Nat) : Int)) &&
      exitOk sh lf.S B && decide (ph' = .post)
  | _ => false

def leafOk (sh : Shape) (bs : List Bnd) (b jc : Nat) (lf : Leaf) : Bool :=
  lf.S.regions == DropLoop.regsOf (lsh sh) (bget bs b).ph && writesWithin lf.S [(1, 0, 8)] &&
  match adv sh (bget bs b) lf.conds with
  | some (ph', v', st, nz) => stopOk sh bs b jc lf ph' v' st nz
  | none => false

/-- A known register's symbolic value at a walk's start. -/
def symK (sh : Shape) (lp : Bool) (r : Reg64) : KV → Sym
  | .aff a => symOf (lsh sh) lp r a
  | .ew o => .load 2 o 8

def B0 : Bnd := ⟨0, .pre, 0, [(.rdi, .aff DropLoop.ptrA), (.rsi, .aff lenA)]⟩

def bS (sh : Shape) (B : Bnd) : SState :=
  init (DropLoop.regsOf (lsh sh) B.ph) ((.rsp, .ptr 1 8) :: B.rv.map fun p => (p.1, symK sh (B.ph == .loop) p.1 p.2))

def eS (sh : Shape) : SState := init (DropLoop.regsOf (lsh sh) .pre) [(.rsp, .ptr 1 ((sh.P + 8 : Nat) : Int))]

/-- A leaf of the entry's walk: the pushes, then a boundary; or the return, nothing to free. -/
def entryOk (sh : Shape) (bs : List Bnd) (lf : Leaf) : Bool :=
  lf.S.regions == DropLoop.regsOf (lsh sh) .pre &&
  match adv sh B0 lf.conds with
  | some (ph', v', st, nz) => !nz && match lf.stop with
    | .at j => writesWithin lf.S [(1, 8, sh.P + 8)] && lf.S.reg .rsp == some (.ptr 1 8) &&
        (sh.saves.all fun p => loadSym lf.S.mem 1 p.2 8 == .reg p.1) && tgtOk sh bs 0 j ph' v' false B0 lf.S st false
    | .ret a => lf.S.mem == [] && a == .load 1 (sh.P + 8) 8 &&
        lf.S.reg .rsp == some (.ptr 1 ((sh.P + 16 : Nat) : Int)) && popsOk lf.S 1 [] &&
        decide (ph' = .post)
    | _ => false
  | none => false

def offOk (sh : Shape) : Bool :=
  (sh.steps.all fun s => match s with
    | .vec c p => decide (c + 8 ≤ sh.esz) && decide (p + 8 ≤ sh.esz)
    | .call _ _ => true) &&
  sh.saves.all fun p => decide (8 ≤ p.2) && decide (p.2 + 8 ≤ sh.P + 8)

def bndOk (sh : Shape) (B : Bnd) : Bool :=
  (match B.ph with
   | .pre => B.v == 0
   | .loop => decide (B.v ≤ sh.steps.length)
   | .post => B.v == 0) &&
  B.rv.all fun p => match p.2 with
    | .aff _ => true
    | .ew o => decide (B.ph = .loop) && decide (o + 8 ≤ sh.esz)

/-- **The decided check**: the offsets in range, the boundaries' positions, the entry's walk and each boundary's. -/
def allOk (sh : Shape) (c : List Directive) (jt : List (Nat × Nat)) (bs : List Bnd) : Bool :=
  offOk sh && bs.all (bndOk sh) &&
  (match run c jt (bs.map (·.j)) 0 (eS sh) with
   | some lv => lv.all (entryOk sh bs)
   | none => false) &&
  (List.range bs.length).all fun b =>
    match run c jt (bs.map (·.j)) (bget bs b).j (bS sh (bget bs b)) with
    | some lv => lv.all (leafOk sh bs b (callRet lv))
    | none => false

end

end X86.Pilot.DropCallLoop
