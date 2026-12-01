module

public import X86.Pilot.DropKit
public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Ptr_drop_glue_72617f71
public import X86.Code.F.Ptr_drop_glue_e10e0473
public meta import X86.Code.F.Ptr_drop_glue_72617f71
public meta import X86.Code.F.Ptr_drop_glue_e10e0473
public meta import X86.Sym

/-!
# Pilot: the drop glue of a struct of vectors

Dropping a value whose fields are vectors (a capacity and a pointer at fixed offsets) frees each nonzero capacity's
buffer in turn, the last by a call or a tail jump to `free`. One proof (`spec`) over a `Shape` (the value's size, the
pushes, the vectors) and a list of boundaries between walks (a directive, the vectors done, the registers known there):
a decided check (`allOk`) runs the entry's walk and each boundary's walk and reads each leaf as a capacity tested zero,
a call to `free`, or the exit. A loop of constant trip count is a boundary per turn. Copies: `Trace` (seven vectors,
a loop), `[Region; 2]` (eight, two turns of four).
-/

namespace X86.Pilot.DropFields

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit

@[expose] public section

/-- A drop glue's shape: `self`'s size, the bytes it pushes, each saved register's offset in region 1 (which starts
at a call's return address slot), the vectors (capacity offset, pointer offset). -/
structure Shape where
  sz : Nat
  P : Nat
  saves : List (Reg64 × Nat)
  vecs : List (Nat × Nat)

/-- A boundary between walks: its directive, the vectors done, the registers it knows. -/
abbrev Bnd := Nat × Nat × List (Reg64 × Sym)

def cs6 : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- `q` a first component of `l`. -/
def memR {α : Type} (q : Reg64) (l : List (Reg64 × α)) : Bool := l.any fun p => decide (p.1 = q)

/-- A known register's value: an address in `self` or a literal. -/
def simple : Sym → Bool
  | .ptr 0 _ => true
  | .lit _ => true
  | _ => false

/-- A capacity zero. -/
def zeroAt (o : Nat) : SBool := .cmp .eq .W64 (.load 0 o 8) (.lit 0)

/-- `S` has the registers `rv`; every other callee-saved register untouched and unknown to `src`. -/
def regsOk (S : SState) (src rv : List (Reg64 × Sym)) : Bool :=
  rv.all (fun p => S.reg p.1 == some p.2 && simple p.2 && decide (p.1 ≠ .rsp)) &&
    cs6.all fun q => memR q rv || (S.reg q == some (.reg q) && !memR q src)

def bget (bs : List Bnd) (i : Nat) : Bnd := bs.getD i (0, 0, [])

/-- The first boundary after `b` at directive `j` with `v` vectors done. -/
def tgt (bs : List Bnd) (b j v : Nat) : Option Nat :=
  (List.range bs.length).find? fun i => decide (b < i) && (bget bs i).1 == j && (bget bs i).2.1 == v

def tgtOk (bs : List Bnd) (b j v : Nat) (src : List (Reg64 × Sym)) (S : SState) (call : Bool) : Bool :=
  match tgt bs b j v with
  | some i => regsOk S src (bget bs i).2.2 && (!call || (bget bs i).2.2.all fun p => calleeSaved p.1)
  | none => false

/-- At the exit: the saved registers popped, the others the caller's. -/
def exitOk (sh : Shape) (S : SState) (src : List (Reg64 × Sym)) : Bool :=
  popsOk S 1 sh.saves && cs6.all fun q => memR q sh.saves || !memR q src

/-- A leaf of the walk from boundary `b`: a capacity zero or nothing tested to a boundary, `free` called back at a
boundary, or the exit, by `ret` or a tail jump to `free`. -/
def leafOk (sh : Shape) (bs : List Bnd) (b jc : Nat) (lf : Leaf) : Bool :=
  let v := (bget bs b).2.1
  let rv := (bget bs b).2.2
  let o := sh.vecs.getD v (0, 0)
  lf.S.regions == [sh.sz, sh.P + 16] && writesWithin lf.S [(1, 0, 8)] &&
  match lf.stop with
  | .at j => lf.S.reg .rsp == some (.ptr 1 8) &&
    ((lf.conds == [(zeroAt o.1, true)] && decide (v < sh.vecs.length) && tgtOk bs b j (v + 1) rv lf.S false) ||
      (lf.conds == [] && tgtOk bs b j v rv lf.S false))
  | .call l j => l == "free" && j == jc && lf.conds == [(zeroAt o.1, false)] && decide (v < sh.vecs.length) &&
    lf.S.reg .rsp == some (.ptr 1 0) && lf.S.reg .rdi == some (.load 0 o.2 8) && tgtOk bs b j (v + 1) rv lf.S true
  | .ret a => a == .load 1 (sh.P + 8) 8 && lf.S.reg .rsp == some (.ptr 1 ((sh.P + 16 : Nat) : Int)) &&
    exitOk sh lf.S rv &&
    ((lf.conds == [] && v == sh.vecs.length) || (lf.conds == [(zeroAt o.1, true)] && v + 1 == sh.vecs.length))
  | .out l => l == "free" && lf.conds == [(zeroAt o.1, false)] && v + 1 == sh.vecs.length &&
    lf.S.reg .rsp == some (.ptr 1 ((sh.P + 8 : Nat) : Int)) && lf.S.reg .rdi == some (.load 0 o.2 8) &&
    exitOk sh lf.S rv
  | .stuck _ => false

/-- A walk's return index from `free`. -/
def callRet (lv : List Leaf) : Nat :=
  (lv.findSome? fun lf => match lf.stop with | .call _ i => some i | _ => none).getD 0

/-- `self` (region 0); the frame from a call's return address slot to the return address (region 1). -/
def bS (sh : Shape) (rv : List (Reg64 × Sym)) : SState := init [sh.sz, sh.P + 16] ((.rsp, .ptr 1 8) :: rv)
def eS (sh : Shape) : SState := init [sh.sz, sh.P + 16] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 ((sh.P + 8 : Nat) : Int))]

/-- The entry's walk: the pushes, to the first boundary. -/
def entryOk (sh : Shape) (bs : List Bnd) (lf : Leaf) : Bool :=
  lf.conds == [] && lf.stop == .at (bget bs 0).1 && (bget bs 0).2.1 == 0 && lf.S.regions == [sh.sz, sh.P + 16] &&
    writesWithin lf.S [(1, 8, sh.P + 8)] && lf.S.reg .rsp == some (.ptr 1 8) && regsOk lf.S [] (bget bs 0).2.2 &&
    sh.saves.all fun p => loadSym lf.S.mem 1 p.2 8 == .reg p.1

/-- **The decided check**: the offsets in range, the entry's walk and each boundary's walk. -/
def allOk (sh : Shape) (c : List Directive) (jt : List (Nat × Nat)) (bs : List Bnd) : Bool :=
  (sh.vecs.all fun p => decide (p.1 + 8 ≤ sh.sz) && decide (p.2 + 8 ≤ sh.sz)) &&
  (sh.saves.all fun p => decide (8 ≤ p.2) && decide (p.2 + 8 ≤ sh.P + 8)) && decide (0 < bs.length) &&
  (match run c jt (bs.map (·.1)) 0 (eS sh) with
   | some [lf] => entryOk sh bs lf
   | _ => false) &&
  (List.range bs.length).all fun b =>
    match run c jt (bs.map (·.1)) (bget bs b).1 (bS sh (bget bs b).2.2) with
    | some lv => lv.all (leafOk sh bs b (callRet lv))
    | none => false

/-! ## Reading the check -/

theorem memR_iff {α : Type} {q : Reg64} {l : List (Reg64 × α)} : memR q l = true ↔ q ∈ l.map Prod.fst := by
  simp only [memR, List.any_eq_true, List.mem_map, decide_eq_true_eq]

theorem regsOk_spec {S : SState} {src rv : List (Reg64 × Sym)} (h : regsOk S src rv = true) :
    (∀ p ∈ rv, S.reg p.1 = some p.2 ∧ simple p.2 = true) ∧
    ∀ q, calleeSaved q = true → q ∉ rv.map Prod.fst → S.reg q = some (.reg q) ∧ q ∉ src.map Prod.fst := by
  simp only [regsOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun p hp => ?_, fun q hq hn => ?_⟩
  · have h3 := h1 p hp
    simp only [beq_iff_eq] at h3
    exact ⟨h3.1.1, h3.1.2⟩
  · have h3 := h2 q (calleeSaved_mem hq)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h3
    rcases h3 with h3 | ⟨h3, h4⟩
    · exact absurd (memR_iff.mp h3) hn
    · refine ⟨h3, fun hm => ?_⟩
      rw [memR_iff.mpr hm] at h4
      exact absurd h4 (by decide)

theorem tgtOk_spec {bs : List Bnd} {b j v : Nat} {src : List (Reg64 × Sym)} {S : SState} {call : Bool}
    (h : tgtOk bs b j v src S call = true) :
    ∃ i, b < i ∧ i < bs.length ∧ (bget bs i).1 = j ∧ (bget bs i).2.1 = v ∧ regsOk S src (bget bs i).2.2 = true ∧
      (call = true → ∀ p ∈ (bget bs i).2.2, calleeSaved p.1 = true) := by
  unfold tgtOk at h
  split at h
  · rename_i i hi
    have hm := List.mem_of_find?_eq_some hi
    have hp := List.find?_some hi
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    refine ⟨i, hp.1.1, List.mem_range.mp hm, hp.1.2, hp.2, h.1, fun hc p hq => ?_⟩
    rcases h.2 with h5 | h5
    · rw [hc] at h5; exact absurd h5 (by decide)
    · exact h5 p hq
  · exact absurd h (by decide)

theorem exitOk_spec {sh : Shape} {S : SState} {src : List (Reg64 × Sym)} (h : exitOk sh S src = true) :
    popsOk S 1 sh.saves = true ∧ ∀ q, calleeSaved q = true → q ∉ sh.saves.map Prod.fst → q ∉ src.map Prod.fst := by
  simp only [exitOk, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1, fun q hq hn hm => ?_⟩
  have h3 := h.2 q (calleeSaved_mem hq)
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h3
  rcases h3 with h3 | h3
  · exact hn (memR_iff.mp h3)
  · rw [memR_iff.mpr hm] at h3; exact absurd h3 (by decide)

section
variable {sh : Shape} {bs : List Bnd} {b jc : Nat} {lf : Leaf}

theorem leafOk_base (h : leafOk sh bs b jc lf = true) :
    lf.S.regions = [sh.sz, sh.P + 16] ∧ writesWithin lf.S [(1, 0, 8)] = true := by
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem leafOk_at {j : Nat} (h : leafOk sh bs b jc lf = true) (hs : lf.stop = .at j) :
    lf.S.reg .rsp = some (.ptr 1 8) ∧
    ((lf.conds = [(zeroAt (sh.vecs.getD (bget bs b).2.1 (0, 0)).1, true)] ∧ (bget bs b).2.1 < sh.vecs.length ∧
      tgtOk bs b j ((bget bs b).2.1 + 1) (bget bs b).2.2 lf.S false = true) ∨
     (lf.conds = [] ∧ tgtOk bs b j (bget bs b).2.1 (bget bs b).2.2 lf.S false = true)) := by
  simp only [leafOk, hs, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨h.2.1, ?_⟩
  rcases h.2.2 with ⟨⟨h1, h2⟩, h3⟩ | h4
  · exact .inl ⟨h1, h2, h3⟩
  · exact .inr h4

theorem leafOk_call {l : Label} {j : Nat} (h : leafOk sh bs b jc lf = true) (hs : lf.stop = .call l j) :
    l = "free" ∧ j = jc ∧ lf.conds = [(zeroAt (sh.vecs.getD (bget bs b).2.1 (0, 0)).1, false)] ∧
    (bget bs b).2.1 < sh.vecs.length ∧ lf.S.reg .rsp = some (.ptr 1 0) ∧
    lf.S.reg .rdi = some (.load 0 (sh.vecs.getD (bget bs b).2.1 (0, 0)).2 8) ∧
    tgtOk bs b j ((bget bs b).2.1 + 1) (bget bs b).2.2 lf.S true = true := by
  simp only [leafOk, hs, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨-, ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem leafOk_ret {a : Sym} (h : leafOk sh bs b jc lf = true) (hs : lf.stop = .ret a) :
    a = .load 1 (sh.P + 8) 8 ∧ lf.S.reg .rsp = some (.ptr 1 ((sh.P + 16 : Nat) : Int)) ∧
    exitOk sh lf.S (bget bs b).2.2 = true ∧
    ((lf.conds = [] ∧ (bget bs b).2.1 = sh.vecs.length) ∨
     (lf.conds = [(zeroAt (sh.vecs.getD (bget bs b).2.1 (0, 0)).1, true)] ∧
      (bget bs b).2.1 + 1 = sh.vecs.length)) := by
  simp only [leafOk, hs, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨-, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩ := h
  exact ⟨h1, h2, h3, h4⟩

theorem leafOk_out {l : Label} (h : leafOk sh bs b jc lf = true) (hs : lf.stop = .out l) :
    l = "free" ∧ lf.conds = [(zeroAt (sh.vecs.getD (bget bs b).2.1 (0, 0)).1, false)] ∧
    (bget bs b).2.1 + 1 = sh.vecs.length ∧ lf.S.reg .rsp = some (.ptr 1 ((sh.P + 8 : Nat) : Int)) ∧
    lf.S.reg .rdi = some (.load 0 (sh.vecs.getD (bget bs b).2.1 (0, 0)).2 8) ∧
    exitOk sh lf.S (bget bs b).2.2 = true := by
  simp only [leafOk, hs, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨-, ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem leafOk_stuck {i : Nat} (h : leafOk sh bs b jc lf = true) (hs : lf.stop = .stuck i) : False := by
  simp only [leafOk, hs, Bool.and_false] at h
  exact absurd h (by decide)

end

/-- The parts of the decided check. -/
theorem allOk_spec {sh : Shape} {c : List Directive} {jt : List (Nat × Nat)} {bs : List Bnd}
    (h : allOk sh c jt bs = true) :
    (∀ p ∈ sh.vecs, p.1 + 8 ≤ sh.sz ∧ p.2 + 8 ≤ sh.sz) ∧ (∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8) ∧
    0 < bs.length ∧ (∃ lf, run c jt (bs.map (·.1)) 0 (eS sh) = some [lf] ∧ entryOk sh bs lf = true) ∧
    ∀ b < bs.length, ∃ lv, run c jt (bs.map (·.1)) (bget bs b).1 (bS sh (bget bs b).2.2) = some lv ∧
      ∀ lf ∈ lv, leafOk sh bs b (callRet lv) lf = true := by
  simp only [allOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h0⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h0, ?_, fun b hb => ?_⟩
  · split at h3
    · rename_i lf hr; exact ⟨lf, hr, h3⟩
    · exact absurd h3 (by decide)
  · have h5 := h4 b (List.mem_range.mpr hb)
    split at h5
    · rename_i lv hr; exact ⟨lv, hr, fun lf hl => List.all_eq_true.mp h5 lf hl⟩
    · exact absurd h5 (by decide)

/-- A call leaf returns to the walk's `callRet`. -/
theorem callRet_of {sh : Shape} {bs : List Bnd} {b : Nat} {lv : List Leaf}
    (h : ∀ lf ∈ lv, leafOk sh bs b (callRet lv) lf = true) : ∀ lf ∈ lv, ∀ l i, lf.stop = .call l i → i = callRet lv :=
  fun lf hl _ _ hs => (leafOk_call (h lf hl) hs).2.1

/-! ## The contract -/

section
variable [AllocModel] (sh : Shape)

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def wOf (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 o)
/-- A call's return address slot, region 1's base. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (sh.P + 8)
/-- The stack the function and its `free` calls use. -/
def W (m : MachineData) : BitVec 64 := F sh m - BitVec.ofNat 64 stack
/-- A block's registered size. -/
def sz (m : MachineData) (p : BitVec 64) : Nat := (live m.dmem p).getD 0
def capAt (m : MachineData) (v : Nat) : BitVec 64 := wOf m (sh.vecs.getD v (0, 0)).1
def ptrAt (m : MachineData) (v : Nat) : BitVec 64 := wOf m (sh.vecs.getD v (0, 0)).2
/-- Vector `v`'s block, if its capacity is nonzero. -/
def blk (m : MachineData) (v : Nat) : List (BitVec 64 × Nat) :=
  if capAt sh m v = 0 then [] else [(ptrAt sh m v, sz m (ptrAt sh m v))]
/-- The blocks of the first `v` vectors. -/
def done (m : MachineData) (v : Nat) : List (BitVec 64 × Nat) := ((List.range v).map (blk sh m)).flatten
def blocks (m : MachineData) : List (BitVec 64 × Nat) := done sh m sh.vecs.length

/-- A block the value owns: nonnull, live, data memory, apart from the registry, the stack and `self`. -/
def OwnB (m : MachineData) (b : BitVec 64 × Nat) : Prop :=
  b.1 ≠ 0 ∧ live m.dmem b.1 = some b.2 ∧ Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ Apart b.1 b.2 base size ∧
    Apart b.1 b.2 (W sh m) (stack + sh.P + 16) ∧ Apart b.1 b.2 (selfOf m) sh.sz

/-- The precondition: `self` and the stack data memory, not wrapping, apart from each other and the registry; DF
clear; each nonzero capacity's buffer owned (a live block), the buffers distinct and apart. -/
structure Pre (m : MachineData) : Prop where
  sMap : Mapped m.dmem (selfOf m) sh.sz
  sNw : NoWrap (selfOf m) sh.sz
  sp : stack + sh.P + 8 ≤ (rspOf m).toNat
  wMap : Mapped m.dmem (W sh m) (stack + sh.P + 16)
  wNw : NoWrap (W sh m) (stack + sh.P + 16)
  wG : Apart (W sh m) (stack + sh.P + 16) base size
  sW : Apart (selfOf m) sh.sz (W sh m) (stack + sh.P + 16)
  sG : Apart (selfOf m) sh.sz base size
  df : m.df = false
  own : ∀ v < sh.vecs.length, capAt sh m v ≠ 0 → ptrAt sh m v ≠ 0 ∧ ∃ n, live m.dmem (ptrAt sh m v) = some n ∧
    Mapped m.dmem (ptrAt sh m v) n ∧ NoWrap (ptrAt sh m v) n ∧ Apart (ptrAt sh m v) n base size ∧
    Apart (ptrAt sh m v) n (W sh m) (stack + sh.P + 16) ∧ Apart (ptrAt sh m v) n (selfOf m) sh.sz
  dist : ∀ i j, i < j → j < sh.vecs.length → capAt sh m i ≠ 0 → capAt sh m j ≠ 0 →
    ptrAt sh m i ≠ ptrAt sh m j ∧ Apart (ptrAt sh m i) (sz m (ptrAt sh m i)) (ptrAt sh m j) (sz m (ptrAt sh m j))

/-- The postcondition: the owned buffers freed (`Eff`), the function's stack below RSP the only other change; the
callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  Eff m m' (blocks sh m) (W sh m) (stack + sh.P + 8) ∧ ∀ r, calleeSaved r = true → reg m' r = reg m r

/-- A known register's value. -/
def rvVal (m : MachineData) : Sym → BitVec 64
  | .ptr _ off => selfOf m + BitVec.ofInt 64 off
  | .lit n => BitVec.ofNat 64 n
  | _ => 0

/-- A walk's regions. -/
def R (m : MachineData) : List (BitVec 64 × Nat) := [(selfOf m, sh.sz), (F sh m, sh.P + 16)]

/-- **At a boundary** `B`: RSP after the pushes, the known registers, the other callee-saved registers the caller's,
the saves, the return address and `self` kept, the first vectors' blocks freed. -/
structure At (m : MachineData) (B : Bnd) (d : MachineData) : Prop where
  rsp : rspOf d = F sh m + BitVec.ofNat 64 8
  regs : ∀ p ∈ B.2.2, reg d p.1 = rvVal m p.2
  simp : ∀ p ∈ B.2.2, simple p.2 = true
  keep : ∀ q, calleeSaved q = true → q ∉ B.2.2.map Prod.fst → reg d q = reg m q
  saves : ∀ p ∈ sh.saves, word d.dmem (F sh m + BitVec.ofNat 64 p.2) = reg m p.1
  ret : ∀ i < 8, d.dmem.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i)
  self : ∀ i < sh.sz, d.dmem.get? (selfOf m + BitVec.ofNat 64 i) = m.dmem.get? (selfOf m + BitVec.ofNat 64 i)
  eff : Eff m d (done sh m B.2.1) (W sh m) (stack + sh.P + 8)

variable {sh}

theorem done_succ (m : MachineData) (v : Nat) : done sh m (v + 1) = done sh m v ++ blk sh m v := by
  simp only [done, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil]

theorem done_zero (m : MachineData) : done sh m 0 = [] := rfl

theorem mem_done {m : MachineData} {v : Nat} {b : BitVec 64 × Nat} (h : b ∈ done sh m v) :
    ∃ i < v, capAt sh m i ≠ 0 ∧ b = (ptrAt sh m i, sz m (ptrAt sh m i)) := by
  simp only [done, List.mem_flatten, List.mem_map, List.mem_range] at h
  obtain ⟨l, ⟨i, hi, rfl⟩, hb⟩ := h
  unfold blk at hb
  split at hb
  · exact absurd hb List.not_mem_nil
  · rename_i hc; exact ⟨i, hi, hc, List.mem_singleton.mp hb⟩

theorem own_blk {m : MachineData} (hpre : Pre sh m) {v : Nat} (hv : v < sh.vecs.length) (hc : capAt sh m v ≠ 0) :
    OwnB sh m (ptrAt sh m v, sz m (ptrAt sh m v)) := by
  obtain ⟨h0, n, hl, h1, h2, h3, h4, h5⟩ := hpre.own v hv hc
  have hs : sz m (ptrAt sh m v) = n := by unfold sz; rw [hl]; rfl
  rw [hs]
  exact ⟨h0, hl, h1, h2, h3, h4, h5⟩

theorem own_done {m : MachineData} (hpre : Pre sh m) {v : Nat} (hv : v ≤ sh.vecs.length) {b : BitVec 64 × Nat}
    (hb : b ∈ done sh m v) : OwnB sh m b := by
  obtain ⟨i, hi, hc, rfl⟩ := mem_done hb
  exact own_blk hpre (by omega) hc

theorem dist_done {m : MachineData} (hpre : Pre sh m) {v : Nat} (hv : v < sh.vecs.length) (hc : capAt sh m v ≠ 0)
    {b : BitVec 64 × Nat} (hb : b ∈ done sh m v) :
    b.1 ≠ ptrAt sh m v ∧ Apart b.1 b.2 (ptrAt sh m v) (sz m (ptrAt sh m v)) := by
  obtain ⟨i, hi, hci, rfl⟩ := mem_done hb
  exact hpre.dist i v hi hv hci hc

theorem clear_of {m : MachineData} {b : BitVec 64 × Nat} (h : OwnB sh m b) : Clear b (W sh m) (stack + sh.P + 8) :=
  ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1.mono (Nat.le_refl _) (by omega)⟩

theorem nat_of {m : MachineData} (hpre : Pre sh m) :
    (F sh m).toNat = (rspOf m).toNat - (sh.P + 8) ∧ (W sh m).toNat = (rspOf m).toNat - (sh.P + 8) - stack := by
  have h := hpre.sp
  have hl := (rspOf m).isLt
  constructor
  · unfold F; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · unfold W F; rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

omit [AllocModel] in
theorem rsp_eq (m : MachineData) : F sh m + BitVec.ofNat 64 (sh.P + 8) = rspOf m := BitVec.sub_add_cancel _ _
theorem wF (m : MachineData) : W sh m + BitVec.ofNat 64 stack = F sh m := BitVec.sub_add_cancel _ _

omit [AllocModel] in
theorem eval_simple [Labels] {m d : MachineData} {s : Sym} (hs : simple s = true) {R' : List (BitVec 64 × Nat)}
    {n : Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} :
    s.eval (Env.ofMachine d ((selfOf m, n) :: R') vars ret) = rvVal m s := by
  cases s with
  | lit n => rfl
  | ptr r off =>
    cases r with
    | zero => rfl
    | succ r => simp [simple] at hs
  | _ => simp [simple] at hs

omit [AllocModel] in
theorem allOf_of {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ a ∈ l, P a) → AllOf P l
  | [], _ => trivial
  | a :: _, h => ⟨h a (List.mem_cons_self ..), allOf_of fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

/-- Effects carried through a step that writes only the stack range. -/
theorem Eff.keep {m d d' : MachineData} {bs : List (BitVec 64 × Nat)} {WB : BitVec 64} {WN : Nat}
    (h : Eff m d bs WB WN) (hs : SameOutside d.dmem d'.dmem (InRange WB WN)) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df) (hw : NoWrap WB WN) (hg : Apart WB WN base size) (hc : ∀ b ∈ bs, Clear b WB WN) :
    Eff m d' bs WB WN := by
  have h' := h.trans (Eff.none hw hg hs hk hdf) hw hc fun _ _ _ hb2 => absurd hb2 List.not_mem_nil
  rwa [List.append_nil] at h'

end

/-! ## The steps -/

section
variable [AllocModel] {sh : Shape}

omit [AllocModel] in
theorem vec_mem {v : Nat} (hv : v < sh.vecs.length) : sh.vecs.getD v (0, 0) ∈ sh.vecs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]; exact List.getElem_mem hv

/-- The stack still data memory. -/
theorem win_mapped {m d : MachineData} (hpre : Pre sh m) {v : Nat} (hv : v ≤ sh.vecs.length)
    (he : Eff m d (done sh m v) (W sh m) (stack + sh.P + 8)) : Mapped d.dmem (W sh m) (stack + sh.P + 16) :=
  he.mapped hpre.wMap hpre.wNw fun b hb => by
    obtain ⟨-, -, -, hn, -, hw, -⟩ := own_done hpre hv hb
    exact ⟨hn, hw.symm⟩

theorem frame_ok {m d : MachineData} (hpre : Pre sh m) {v : Nat} (hv : v ≤ sh.vecs.length)
    (he : Eff m d (done sh m v) (W sh m) (stack + sh.P + 8)) :
    Mapped d.dmem (F sh m) (sh.P + 16) ∧ NoWrap (F sh m) (sh.P + 16) := by
  have w0 := hpre.wNw
  unfold NoWrap at w0
  rw [← wF]
  exact ⟨(win_mapped hpre hv he).shift (by omega), hpre.wNw.shift (by omega) (by omega)⟩

theorem env_ok [Labels] {m d : MachineData} (hpre : Pre sh m) {B : Bnd} (hB : B.2.1 ≤ sh.vecs.length)
    (hat : At sh m B d) (ret : BitVec 64) :
    (Env.ofMachine d (R sh m) (fun _ => 0) ret).WF ∧
      Match (Env.ofMachine d (R sh m) (fun _ => 0) ret) (bS sh B.2.2) d := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have sW := hpre.sW
  unfold Apart at sW
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hB hat.eff
  have hsm : Mapped d.dmem (selfOf m) sh.sz := fun i hi => by rw [hat.self i hi]; exact hpre.sMap i hi
  have hsF : Apart (selfOf m) sh.sz (F sh m) (sh.P + 16) := by unfold Apart; rw [hF]; rw [hW] at sW; omega
  refine ⟨Env.wf_of ⟨⟨hsm, hpre.sNw⟩, ⟨hFm, hFn⟩, trivial⟩ (by simp [R, hsF]),
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, ?_⟩ trivial trivial trivial⟩
  · exact hat.rsp.trans (eval_ptr rfl 8).symm
  · exact allOf_of fun p hp => (hat.regs p hp).trans (eval_simple (hat.simp p hp)).symm

theorem load_self [Labels] {m d : MachineData} (hpre : Pre sh m) {B : Bnd} (hat : At sh m B d) {ret : BitVec 64}
    {o : Nat} (ho : o + 8 ≤ sh.sz) : (Sym.load 0 o 8).eval (Env.ofMachine d (R sh m) (fun _ => 0) ret) = wOf m o := by
  have hsm : Mapped d.dmem (selfOf m) sh.sz := fun i hi => by rw [hat.self i hi]; exact hpre.sMap i hi
  show (Env.ofMachine d (R sh m) (fun _ => 0) ret).load 0 o 8 = _
  rw [load_eq (r := 0) rfl hsm ho]
  exact word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hat.self _ (by omega)

theorem zero_iff [Labels] {m d : MachineData} (hpre : Pre sh m) {B : Bnd} (hat : At sh m B d) {ret : BitVec 64}
    {o : Nat} (ho : o + 8 ≤ sh.sz) {bb : Bool}
    (h : (zeroAt o).eval (Env.ofMachine d (R sh m) (fun _ => 0) ret) = bb) : (bb = true ↔ wOf m o = 0) := by
  simp only [zeroAt, SBool.eval, CmpOp.apply, low_W64] at h
  rw [load_self hpre hat ho] at h
  rw [← h, beq_iff_eq]
  rfl

/-- A walk writes only a call's return address slot. -/
theorem walk_same [Labels] {m d d' : MachineData} (hpre : Pre sh m) {B : Bnd} (hB : B.2.1 ≤ sh.vecs.length)
    (hat : At sh m B d) {ret : BitVec 64} {S : SState} (hm : Match (Env.ofMachine d (R sh m) (fun _ => 0) ret) S d')
    (hww : writesWithin S [(1, 0, 8)] = true) : SameOutside d.dmem d'.dmem (InRange (F sh m) 8) := by
  obtain ⟨hwf, -⟩ := env_ok hpre hB hat ret
  have h := hm.sameOutside_range hwf hww (r := 1) (sz := sh.P + 16) (lo := 0) (hi := 8) rfl
    ((frame_ok hpre hB hat.eff).2.mono (by omega)) (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at h
  exact h

omit [AllocModel] in
/-- The saves, the return address and `self`, outside a change's range. -/
theorem fields_keep {m d d' : MachineData} {X : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem X)
    (hsv : ∀ p ∈ sh.saves, ∀ i < 8, ¬X (F sh m + BitVec.ofNat 64 p.2 + BitVec.ofNat 64 i))
    (hr : ∀ i < 8, ¬X (rspOf m + BitVec.ofNat 64 i)) (hself : ∀ i < sh.sz, ¬X (selfOf m + BitVec.ofNat 64 i))
    (h1 : ∀ p ∈ sh.saves, word d.dmem (F sh m + BitVec.ofNat 64 p.2) = reg m p.1)
    (h2 : ∀ i < 8, d.dmem.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i))
    (h3 : ∀ i < sh.sz, d.dmem.get? (selfOf m + BitVec.ofNat 64 i) = m.dmem.get? (selfOf m + BitVec.ofNat 64 i)) :
    (∀ p ∈ sh.saves, word d'.dmem (F sh m + BitVec.ofNat 64 p.2) = reg m p.1) ∧
    (∀ i < 8, d'.dmem.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i)) ∧
    (∀ i < sh.sz, d'.dmem.get? (selfOf m + BitVec.ofNat 64 i) = m.dmem.get? (selfOf m + BitVec.ofNat 64 i)) :=
  ⟨fun p hp => (hs.word (hsv p hp)).trans (h1 p hp), fun i hi => (hs _ (hr i hi)).trans (h2 i hi),
    fun i hi => (hs _ (hself i hi)).trans (h3 i hi)⟩

theorem excl_walk {m : MachineData} (hpre : Pre sh m) (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8) :
    (∀ p ∈ sh.saves, ∀ i < 8, ¬InRange (F sh m) 8 (F sh m + BitVec.ofNat 64 p.2 + BitVec.ofNat 64 i)) ∧
    (∀ i < 8, ¬InRange (F sh m) 8 (rspOf m + BitVec.ofNat 64 i)) ∧
    (∀ i < sh.sz, ¬InRange (F sh m) 8 (selfOf m + BitVec.ofNat 64 i)) := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have s0 := hpre.sNw; have w0 := hpre.wNw; have sW := hpre.sW; have hsp := hpre.sp
  have hl := (rspOf m).isLt
  unfold NoWrap at s0 w0; unfold Apart at sW
  refine ⟨fun p hp i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have := hsv p hp
    range_omega
  · range_omega
  · range_omega

theorem excl_free {m : MachineData} (hpre : Pre sh m) (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8)
    {p : BitVec 64} {n : Nat} (hpn : NoWrap p n) (hpw : Apart p n (W sh m) (stack + sh.P + 16))
    (hps : Apart p n (selfOf m) sh.sz) :
    (∀ q ∈ sh.saves, ∀ i < 8, ¬(InRange p n (F sh m + BitVec.ofNat 64 q.2 + BitVec.ofNat 64 i) ∨
      InRange base size (F sh m + BitVec.ofNat 64 q.2 + BitVec.ofNat 64 i) ∨
      InRange (W sh m) stack (F sh m + BitVec.ofNat 64 q.2 + BitVec.ofNat 64 i))) ∧
    (∀ i < 8, ¬(InRange p n (rspOf m + BitVec.ofNat 64 i) ∨ InRange base size (rspOf m + BitVec.ofNat 64 i) ∨
      InRange (W sh m) stack (rspOf m + BitVec.ofNat 64 i))) ∧
    (∀ i < sh.sz, ¬(InRange p n (selfOf m + BitVec.ofNat 64 i) ∨ InRange base size (selfOf m + BitVec.ofNat 64 i) ∨
      InRange (W sh m) stack (selfOf m + BitVec.ofNat 64 i))) := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have s0 := hpre.sNw; have w0 := hpre.wNw; have sW := hpre.sW; have hsp := hpre.sp; have sG := hpre.sG
  have wG := hpre.wG; have b0 := base_nw (self := ‹AllocModel›)
  have hl := (rspOf m).isLt
  unfold NoWrap at s0 w0 hpn b0; unfold Apart at sW sG wG hpw hps
  refine ⟨fun q hq i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have := hsv q hq
    range_omega
  · range_omega
  · range_omega

end

section
variable [AllocModel] {sh : Shape}

/-- The window's part from a call's return address slot. -/
theorem in_win {m : MachineData} (hpre : Pre sh m) {q : BitVec 64} (h : InRange (F sh m) 8 q) :
    InRange (W sh m) (stack + sh.P + 8) q := by
  have w0 := hpre.wNw
  unfold NoWrap at w0
  rw [← wF] at h
  exact h.widen (by omega) (hpre.wNw.mono (by omega)) (by decide)

/-- Through a walk, the effects kept. -/
theorem eff_walk [Labels] {m d d' : MachineData} (hpre : Pre sh m) {B : Bnd} (hB : B.2.1 ≤ sh.vecs.length)
    (hat : At sh m B d) {ret : BitVec 64} {S : SState} (hm : Match (Env.ofMachine d (R sh m) (fun _ => 0) ret) S d')
    (hww : writesWithin S [(1, 0, 8)] = true) : Eff m d' (done sh m B.2.1) (W sh m) (stack + sh.P + 8) := by
  obtain ⟨hwf, -⟩ := env_ok hpre hB hat ret
  have w0 := hpre.wNw
  unfold NoWrap at w0
  exact Eff.keep hat.eff ((walk_same hpre hB hat hm hww).mono fun q h => in_win hpre h) (hm.kept hwf) hm.df
    (hpre.wNw.mono (by omega)) (hpre.wG.mono (by omega) (Nat.le_refl _)) fun b hb => clear_of (own_done hpre hB hb)

/-- **A cut leaf**: the next boundary, as many vectors' blocks freed. -/
theorem at_cut [Labels] {m d d' : MachineData} (hpre : Pre sh m) (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8)
    {B : Bnd} (hB : B.2.1 ≤ sh.vecs.length) (hat : At sh m B d) {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine d (R sh m) (fun _ => 0) ret) S d') (hww : writesWithin S [(1, 0, 8)] = true)
    (hsp : S.reg .rsp = some (.ptr 1 8)) {B' : Bnd} (hr : regsOk S B.2.2 B'.2.2 = true)
    (hd : done sh m B'.2.1 = done sh m B.2.1) : At sh m B' d' := by
  obtain ⟨e1, e2, e3⟩ := excl_walk hpre hsv
  obtain ⟨k1, k2, k3⟩ := fields_keep (walk_same hpre hB hat hm hww) e1 e2 e3 hat.saves hat.ret hat.self
  obtain ⟨r1, r2⟩ := regsOk_spec hr
  refine ⟨(hm.regs .rsp _ hsp).trans (eval_ptr rfl 8), fun p hp => ?_, fun p hp => (r1 p hp).2, fun q hq hn => ?_,
    k1, k2, k3, hd ▸ eff_walk hpre hB hat hm hww⟩
  · exact (hm.regs p.1 _ (r1 p hp).1).trans (eval_simple (r1 p hp).2)
  · obtain ⟨h1, h2⟩ := r2 q hq hn
    exact (hm.regs q _ h1).trans (hat.keep q hq h2)

/-- The block of vector `v` at a machine the effects so far reach: still live and data memory. -/
theorem blk_live {m d : MachineData} (hpre : Pre sh m) {v : Nat} (hv : v < sh.vecs.length) (hc : capAt sh m v ≠ 0)
    (he : Eff m d (done sh m v) (W sh m) (stack + sh.P + 8)) :
    live d.dmem (ptrAt sh m v) = some (sz m (ptrAt sh m v)) ∧ Mapped d.dmem (ptrAt sh m v) (sz m (ptrAt sh m v)) := by
  obtain ⟨-, hl, hmap, hnw, -, -, -⟩ := own_blk hpre hv hc
  exact ⟨(he.2.1 _ fun b hb => Ne.symm (dist_done hpre hv hc hb).1).trans hl, fun i hi =>
    he.2.2.2.1 _ (notIn_any hnw (fun b hb => ⟨(own_done hpre (Nat.le_of_lt hv) hb).2.2.2.1,
      (dist_done hpre hv hc hb).2.symm⟩) hi)
      (hmap i hi)⟩

/-- The effects so far and vector `v`'s block freed by `free` (with the stack at `win`): the first `v + 1`. -/
theorem eff_free {m d d' : MachineData} (hpre : Pre sh m) {v : Nat} (hv : v < sh.vecs.length) (hc : capAt sh m v ≠ 0)
    (he : Eff m d (done sh m v) (W sh m) (stack + sh.P + 8)) {WB : BitVec 64}
    (hf : Eff d d' [(ptrAt sh m v, sz m (ptrAt sh m v))] WB stack)
    (hw : ∀ q, InRange WB stack q → InRange (W sh m) (stack + sh.P + 8) q) :
    Eff m d' (done sh m (v + 1)) (W sh m) (stack + sh.P + 8) := by
  have w0 := hpre.wNw
  unfold NoWrap at w0
  obtain ⟨-, -, -, hnw, -, -, -⟩ := own_blk hpre hv hc
  rw [done_succ]; simp only [blk, hc, ↓reduceIte]
  exact he.trans (hf.widen hw) (hpre.wNw.mono (by omega)) (fun b hb => clear_of (own_done hpre (Nat.le_of_lt hv) hb))
    fun b hb b2 hb2 => by
      rw [List.mem_singleton] at hb2; subst hb2
      exact ⟨(dist_done hpre hv hc hb).1, hnw, (dist_done hpre hv hc hb).2⟩

/-- **A call leaf**: `free` on vector `v`'s buffer, then the next boundary. -/
theorem at_call [XHostV] (hfree : Spec (Labels.label "free") FreePre FreePost) {m d : MachineData} (hpre : Pre sh m)
    (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8) (hvo : ∀ p ∈ sh.vecs, p.1 + 8 ≤ sh.sz ∧ p.2 + 8 ≤ sh.sz)
    {B : Bnd} (hv : B.2.1 < sh.vecs.length) (hat : At sh m B d) {k jr : Nat} {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine d (R sh m) (fun _ => 0) (Host.addrOf (k + jr)).toBitVec) S st.data)
    (hpc : Stop.Ok (Env.ofMachine d (R sh m) (fun _ => 0) (Host.addrOf (k + jr)).toBitVec) k st (.call "free" jr))
    (hww : writesWithin S [(1, 0, 8)] = true) (hsp : S.reg .rsp = some (.ptr 1 0))
    (hdi : S.reg .rdi = some (.load 0 (sh.vecs.getD B.2.1 (0, 0)).2 8)) (hc : capAt sh m B.2.1 ≠ 0) {B' : Bnd}
    (hv' : B'.2.1 = B.2.1 + 1) (hr : regsOk S B.2.2 B'.2.2 = true) (hcs : ∀ p ∈ B'.2.2, calleeSaved p.1 = true)
    {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + jr) → At sh m B' st'.data → Eventually (stepX) Q st') :
    Eventually (stepX) Q st := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have w0 := hpre.wNw; have hsp0 := hpre.sp
  unfold NoWrap at w0
  obtain ⟨e1, e2, e3⟩ := excl_walk hpre hsv
  obtain ⟨k1, k2, k3⟩ := fields_keep (walk_same hpre (Nat.le_of_lt hv) hat hm hww) e1 e2 e3 hat.saves hat.ret hat.self
  have he := eff_walk hpre (Nat.le_of_lt hv) hat hm hww
  have hdi' : reg st.data .rdi = ptrAt sh m B.2.1 :=
    (hm.regs .rdi _ hdi).trans (load_self hpre hat (hvo _ (vec_mem hv)).2)
  have hsp' : rspOf st.data = F sh m := (hm.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  obtain ⟨hp0, -, -, hnw, hg, hwp, hps⟩ := own_blk hpre hv hc
  obtain ⟨hl', hmap'⟩ := blk_live hpre hv hc he
  have hwin : win st.data = W sh m := by unfold win; rw [hsp']; rfl
  have hwm : Mapped st.data.dmem (W sh m) (stack + sh.P + 16) := win_mapped hpre (Nat.le_of_lt hv) he
  have hpreF : FreePre st.data := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, .inr ⟨sz m (ptrAt sh m B.2.1), ?_⟩⟩
    · rw [hsp', hF]; omega
    · rw [hwin]; exact hwm.mono (by omega)
    · rw [hwin]; exact hpre.wNw.mono (by omega)
    · rw [hwin]; exact hpre.wG.mono (by omega) (Nat.le_refl _)
    · rw [hm.df]; exact hat.eff.2.2.2.2.trans hpre.df
    · rw [hdi']; exact ⟨hl', hmap', hnw, hg, by rw [hwin]; exact hwp.mono (Nat.le_refl _) (by omega)⟩
  refine call_leaf hpc hfree hpreF fun st2 hpc2 hsp2 hq => cont st2 hpc2 ?_
  have h0 : reg st.data .rdi ≠ 0 := by rw [hdi']; exact hp0
  have hl'' := hl'
  rw [← hdi'] at hl''
  obtain ⟨-, -, -, haf, ⟨hcsF, -, -⟩⟩ := hq.2 _ hl'' h0
  have hef := Eff.ofFree hq hl'' h0
  rw [hwin, hdi'] at hef
  rw [hdi'] at haf
  unfold AFrame at haf
  rw [hwin] at haf
  obtain ⟨f1, f2, f3⟩ := excl_free hpre hsv hnw hwp hps
  obtain ⟨g1, g2, g3⟩ := fields_keep haf f1 f2 f3 k1 k2 k3
  obtain ⟨r1, r2⟩ := regsOk_spec hr
  refine ⟨hsp2.trans (by rw [hsp']), fun p hp => ?_, fun p hp => (r1 p hp).2, fun q hq hn => ?_, g1, g2, g3,
    hv' ▸ eff_free hpre hv hc he hef fun q hq => hq.mono (by omega)⟩
  · exact (hcsF p.1 (hcs p hp)).trans ((hm.regs p.1 _ (r1 p hp).1).trans (eval_simple (r1 p hp).2))
  · obtain ⟨h1, h2⟩ := r2 q hq hn
    exact (hcsF q hq).trans ((hm.regs q _ h1).trans (hat.keep q hq h2))

end

section
variable [AllocModel] {sh : Shape}

variable (sh) in
/-- The return. -/
def Ret [XHostV] (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post sh m st.data

/-- The callee-saved registers at the exit. -/
theorem exit_cs [Labels] {m d : MachineData} (hpre : Pre sh m) (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8)
    {B : Bnd} (hB : B.2.1 ≤ sh.vecs.length) (hat : At sh m B d) {ret : BitVec 64} {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine d (R sh m) (fun _ => 0) ret) S st.data) (hex : exitOk sh S B.2.2 = true) :
    ∀ q, calleeSaved q = true → reg st.data q = reg m q := by
  obtain ⟨hpop, hk⟩ := exitOk_spec hex
  exact exit_saved hm (r := 1) rfl (frame_ok hpre hB hat.eff).1 hpop
    (fun p hp => ⟨by have := hsv p hp; omega, hat.saves p hp⟩) fun q hq hn => hat.keep q hq (hk q hq hn)

/-- **A `ret` leaf**: the return, every block freed. -/
theorem ret_exit [XHostV] {m d : MachineData} (hpre : Pre sh m) (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8)
    {B : Bnd} (hB : B.2.1 ≤ sh.vecs.length) (hat : At sh m B d) {ret : BitVec 64} {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine d (R sh m) (fun _ => 0) ret) S st.data) (hww : writesWithin S [(1, 0, 8)] = true)
    (hsp : S.reg .rsp = some (.ptr 1 ((sh.P + 16 : Nat) : Int)))
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 1 (sh.P + 8) 8).eval (Env.ofMachine d (R sh m) (fun _ => 0) ret)))
    (hex : exitOk sh S B.2.2 = true) (hd : blocks sh m = done sh m B.2.1) : Ret sh m st := by
  refine ⟨exit_ret (r := 1) rfl (frame_ok hpre hB hat.eff).1 (by omega) ?_ hpc, exit_rsp hm rfl hsp ?_,
    hd ▸ eff_walk hpre hB hat hm hww, exit_cs hpre hsv hB hat hm hex⟩
  · rw [rsp_eq]; exact word_congr hat.ret
  · rw [show sh.P + 16 = sh.P + 8 + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc, rsp_eq]

/-- **A tail jump to `free`** on the last vector's buffer. -/
theorem tail_exit [XHostV] (hfree : Spec (Labels.label "free") FreePre FreePost) {m d : MachineData} (hpre : Pre sh m)
    (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8) (hvo : ∀ p ∈ sh.vecs, p.1 + 8 ≤ sh.sz ∧ p.2 + 8 ≤ sh.sz)
    {B : Bnd} (hv1 : B.2.1 + 1 = sh.vecs.length) (hat : At sh m B d) {ret : BitVec 64} {S : SState}
    {st : MachineState} (hm : Match (Env.ofMachine d (R sh m) (fun _ => 0) ret) S st.data)
    (hww : writesWithin S [(1, 0, 8)] = true) (hsp : S.reg .rsp = some (.ptr 1 ((sh.P + 8 : Nat) : Int)))
    (hpc : st.pc = Labels.label "free") (hdi : S.reg .rdi = some (.load 0 (sh.vecs.getD B.2.1 (0, 0)).2 8))
    (hc : capAt sh m B.2.1 ≠ 0) (hex : exitOk sh S B.2.2 = true) : Eventually (stepX) (Ret sh m) st := by
  obtain ⟨d', pc⟩ := st
  simp only at hpc
  subst hpc
  have hv : B.2.1 < sh.vecs.length := by omega
  obtain ⟨hF, hW⟩ := nat_of hpre
  have w0 := hpre.wNw; have hsp0 := hpre.sp; have wG := hpre.wG
  unfold NoWrap at w0; unfold Apart at wG
  obtain ⟨e1, e2, e3⟩ := excl_walk hpre hsv
  obtain ⟨-, k2, -⟩ := fields_keep (walk_same hpre (Nat.le_of_lt hv) hat hm hww) e1 e2 e3 hat.saves hat.ret hat.self
  have he := eff_walk hpre (Nat.le_of_lt hv) hat hm hww
  have hcs := exit_cs hpre hsv (Nat.le_of_lt hv) hat hm hex
  have hdi' : reg d' .rdi = ptrAt sh m B.2.1 := (hm.regs .rdi _ hdi).trans (load_self hpre hat (hvo _ (vec_mem hv)).2)
  have hsp' : rspOf d' = rspOf m := (hm.regs .rsp _ hsp).trans ((eval_ptr rfl (sh.P + 8)).trans (rsp_eq m))
  obtain ⟨hp0, -, -, hnw, hg, hwp, -⟩ := own_blk hpre hv hc
  obtain ⟨hl', hmap'⟩ := blk_live hpre hv hc he
  dsimp only at hnw hg hwp
  unfold Apart at hwp
  have hwin : win d' = W sh m + BitVec.ofNat 64 (sh.P + 8) := by
    apply BitVec.eq_of_toNat_eq
    have hl64 := (rspOf m).isLt
    unfold win
    rw [hsp', BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega), hW]
    simp only [BitVec.toNat_ofNat]
    omega
  have hwm : Mapped d'.dmem (W sh m) (stack + sh.P + 16) := win_mapped hpre (Nat.le_of_lt hv) he
  have hpreF : FreePre d' := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, .inr ⟨sz m (ptrAt sh m B.2.1), ?_⟩⟩
    · rw [hsp']; omega
    · rw [hwin]; exact hwm.shift (by omega)
    · rw [hwin]; exact hpre.wNw.shift (by omega) (by omega)
    · rw [hwin]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hm.df]; exact hat.eff.2.2.2.2.trans hpre.df
    · rw [hdi']
      exact ⟨hl', hmap', hnw, hg, by rw [hwin]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
  refine Eventually.bind (hfree d' hpreF) fun st3 ⟨hpc3, hsp3, hq⟩ => .done _ ⟨?_, ?_, ?_, ?_⟩
  · rw [hpc3]; unfold retOf; rw [hsp', loadInt_congr k2]
  · rw [hsp3, hsp']
  · have h0 : reg d' .rdi ≠ 0 := by rw [hdi']; exact hp0
    have hl'' := hl'
    rw [← hdi'] at hl''
    have hef := Eff.ofFree hq hl'' h0
    rw [hwin, hdi'] at hef
    unfold blocks
    rw [← hv1]
    refine eff_free hpre hv hc he hef fun q hq => ?_
    rcases Nat.eq_zero_or_pos stack with hs0 | hpos
    · unfold InRange at hq; omega
    · exact hq.widen (by omega) (hpre.wNw.mono (by omega)) hpos
  · intro r hr
    have h0 : reg d' .rdi ≠ 0 := by rw [hdi']; exact hp0
    have hl'' := hl'
    rw [← hdi'] at hl''
    exact (hq.2 _ hl'' h0).2.2.2.2.1 r hr |>.trans (hcs r hr)

/-- **The entry's walk**: the first boundary, nothing freed. -/
theorem entry_at [Labels] {m d : MachineData} (hpre : Pre sh m) (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8)
    {B : Bnd} (h0 : B.2.1 = 0) {S : SState} (hm : Match (Env.ofMachine m (R sh m) (fun _ => 0) 0) S d)
    (hwf : (Env.ofMachine m (R sh m) (fun _ => 0) 0).WF) (hreg : S.regions = [sh.sz, sh.P + 16])
    (hww : writesWithin S [(1, 8, sh.P + 8)] = true) (hsp : S.reg .rsp = some (.ptr 1 8))
    (hr : regsOk S [] B.2.2 = true) (hsa : ∀ p ∈ sh.saves, loadSym S.mem 1 p.2 8 = .reg p.1) : At sh m B d := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have s0 := hpre.sNw; have w0 := hpre.wNw; have sW := hpre.sW; have hsp0 := hpre.sp
  have hl := (rspOf m).isLt
  unfold NoWrap at s0 w0; unfold Apart at sW
  have hFn : NoWrap (F sh m) (sh.P + 16) := by rw [← wF]; exact hpre.wNw.shift (by omega) (by omega)
  have hs := hm.sameOutside_range hwf hww (r := 1) (sz := sh.P + 16) (lo := 8) (hi := sh.P + 8) rfl
    (hFn.mono (by omega)) (by simp)
  simp only [Nat.add_sub_cancel] at hs
  obtain ⟨r1, r2⟩ := regsOk_spec hr
  refine ⟨(hm.regs .rsp _ hsp).trans (eval_ptr rfl 8), fun p hp => (hm.regs p.1 _ (r1 p hp).1).trans
    (eval_simple (r1 p hp).2), fun p hp => (r1 p hp).2, fun q hq hn => (hm.regs q _ (r2 q hq hn).1), fun p hp => ?_,
    fun i hi => hs _ ?_, fun i hi => hs _ ?_, ?_⟩
  · have := hsv p hp
    rw [hm.word hwf (r := 1) (sz := sh.P + 16) (by rw [hreg]; rfl) rfl (by omega), hsa p hp]
    rfl
  · range_omega
  · range_omega
  · rw [h0, done_zero]
    refine Eff.none (hpre.wNw.mono (by omega)) (hpre.wG.mono (by omega) (Nat.le_refl _)) (hs.mono fun q h => ?_)
      (hm.kept hwf) hm.df
    rw [← wF, BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rcases Nat.eq_zero_or_pos sh.P with hp0 | hpos
    · unfold InRange at h; omega
    · exact h.widen (by omega) (hpre.wNw.mono (by omega)) hpos

end

section
variable [AllocModel] {sh : Shape}

/-- The leaf's capacity test, read. -/
theorem cap_of [Labels] {m d : MachineData} (hpre : Pre sh m) (hvo : ∀ p ∈ sh.vecs, p.1 + 8 ≤ sh.sz ∧ p.2 + 8 ≤ sh.sz)
    {B : Bnd} (hat : At sh m B d) (hv : B.2.1 < sh.vecs.length) {ret : BitVec 64} {bb : Bool}
    {cs : List (SBool × Bool)} (hcd : CondsOk (Env.ofMachine d (R sh m) (fun _ => 0) ret) cs)
    (hcs : cs = [(zeroAt (sh.vecs.getD B.2.1 (0, 0)).1, bb)]) : (bb = true ↔ capAt sh m B.2.1 = 0) := by
  subst hcs
  exact zero_iff hpre hat (hvo _ (vec_mem hv)).1 hcd.1

/-- **The contract**: placed anywhere, a code whose walks pass the check frees each owned buffer. -/
theorem spec [XHostV] {c : List Directive} {jt : List (Nat × Nat)} {k : Nat} {bs : List Bnd} (hp : Placed c k)
    (hok : allOk sh c jt bs = true) (hfree : Spec (Labels.label "free") FreePre FreePost) :
    Spec (Host.addrOf k) (Pre sh) (Post sh) := by
  intro m hpre
  obtain ⟨hvo, hsv, hlen, ⟨lf0, hrun0, he0⟩, hbs⟩ := allOk_spec hok
  have main : ∀ n b, bs.length - b = n → b < bs.length → (bget bs b).2.1 ≤ sh.vecs.length → ∀ st : MachineState,
      st.pc = Host.addrOf (k + (bget bs b).1) → At sh m (bget bs b) st.data →
      Eventually (stepX) (Ret sh m) st := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih b hn hbl hvl st hpc hat
    obtain ⟨lv, hrun, hlv⟩ := hbs b hbl
    obtain ⟨hwf, hm⟩ := env_ok hpre hvl hat (Host.addrOf (k + callRet lv)).toBitVec
    refine walk_cases hp hrun hwf (fun lf hl => ?_) hpc hm fun lf hl st' ⟨hm', hcd, hst⟩ => ?_
    · cases hs : lf.stop with
      | call l i => simp only [Stop.RetOk, Env.ofMachine_ret]; rw [callRet_of hlv lf hl l i hs]
      | _ => simp only [Stop.RetOk]
    · have hlok := hlv lf hl
      have hww := (leafOk_base hlok).2
      cases hs : lf.stop with
      | «at» j =>
        obtain ⟨hsp, hcase⟩ := leafOk_at hlok hs
        rw [hs] at hst
        rcases hcase with ⟨hcd', hvlt, ht⟩ | ⟨-, ht⟩
        · obtain ⟨i, hbi, hil, hij, hiv, hri, -⟩ := tgtOk_spec ht
          have hz := (cap_of hpre hvo hat hvlt hcd hcd').mp rfl
          refine ih (bs.length - i) (by omega) i rfl hil (by omega) st' (by rw [hij]; exact hst)
            (at_cut hpre hsv hvl hat hm' hww hsp hri ?_)
          rw [hiv, done_succ]; simp only [blk, hz, ↓reduceIte, List.append_nil]
        · obtain ⟨i, hbi, hil, hij, hiv, hri, -⟩ := tgtOk_spec ht
          exact ih (bs.length - i) (by omega) i rfl hil (by rw [hiv]; exact hvl) st' (by rw [hij]; exact hst)
            (at_cut hpre hsv hvl hat hm' hww hsp hri (by rw [hiv]))
      | call l i =>
        obtain ⟨hl', hi', hcd', hvlt, hsp, hdi, ht⟩ := leafOk_call hlok hs
        obtain ⟨i', hbi, hil, hij, hiv, hri, hcs⟩ := tgtOk_spec ht
        have hc : capAt sh m (bget bs b).2.1 ≠ 0 := fun h =>
          absurd ((cap_of hpre hvo hat hvlt hcd hcd').mpr h) (by decide)
        rw [hs, hl', hi'] at hst
        exact at_call hfree hpre hsv hvo hvlt hat hm' hst hww hsp hdi hc hiv hri (hcs rfl) fun st2 hpc2 hat2 =>
          ih (bs.length - i') (by omega) i' rfl hil (by omega) st2 (by rw [hij, hi']; exact hpc2) hat2
      | ret a =>
        obtain ⟨ha, hsp, hex, hcase⟩ := leafOk_ret hlok hs
        rw [hs, ha] at hst
        refine .done _ (ret_exit hpre hsv hvl hat hm' hww hsp hst hex ?_)
        rcases hcase with ⟨-, hv⟩ | ⟨hcd', hv⟩
        · unfold blocks; rw [hv]
        · have hz := (cap_of hpre hvo hat (by omega) hcd hcd').mp rfl
          unfold blocks; rw [← hv, done_succ]; simp only [blk, hz, ↓reduceIte, List.append_nil]
      | out l =>
        obtain ⟨hl', hcd', hv, hsp, hdi, hex⟩ := leafOk_out hlok hs
        rw [hs, hl'] at hst
        have hc : capAt sh m (bget bs b).2.1 ≠ 0 := fun h =>
          absurd ((cap_of hpre hvo hat (by omega) hcd hcd').mpr h) (by decide)
        exact tail_exit hfree hpre hsv hvo hv hat hm' hww hsp hst hdi hc hex
      | stuck i => exact (leafOk_stuck hlok hs).elim
  -- The entry.
  simp only [entryOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at he0
  obtain ⟨⟨⟨⟨⟨⟨⟨hc0, hst0⟩, h0⟩, hreg0⟩, hww0⟩, hsp0⟩, hr0⟩, hsa0⟩ := he0
  obtain ⟨hF, hW⟩ := nat_of hpre
  have s0 := hpre.sNw; have w0 := hpre.wNw; have sW := hpre.sW
  unfold NoWrap at s0 w0; unfold Apart at sW
  have hFm : Mapped m.dmem (F sh m) (sh.P + 16) := by rw [← wF]; exact hpre.wMap.shift (by omega)
  have hFn : NoWrap (F sh m) (sh.P + 16) := by rw [← wF]; exact hpre.wNw.shift (by omega) (by omega)
  have hsF : Apart (selfOf m) sh.sz (F sh m) (sh.P + 16) := by unfold Apart; rw [hF]; rw [hW] at sW; omega
  have hwf : (Env.ofMachine m (R sh m) (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨hpre.sMap, hpre.sNw⟩, ⟨hFm, hFn⟩, trivial⟩ (by simp [R, hsF])
  have hm : Match (Env.ofMachine m (R sh m) (fun _ => 0) 0) (eS sh) m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      ((eval_ptr rfl (sh.P + 8)).trans (rsp_eq m)).symm, trivial⟩ trivial trivial trivial
  refine walk_then hp hrun0 hwf ⟨(by simp only [hst0, Stop.RetOk]), trivial⟩ rfl hm
    ⟨fun st ⟨hm', _, hst⟩ => ?_, trivial⟩
  rw [hst0] at hst
  exact main _ 0 rfl hlen (by rw [h0]; omega) st hst
    (entry_at hpre hsv h0 hm' hwf hreg0 hww0 hsp0 hr0 fun p hp => (hsa0 p hp))

end

/-! ## The copies -/

/-- `stable_lean_vm_core::cpu::trace::Trace`: seven vectors, six by a loop. -/
def trace : Shape := ⟨160, 24, [(.r14, 24), (.rbx, 16)], (List.range 7).map fun t => (24 * t, 24 * t + 8)⟩

/-- The loop's head and the point after its `free`, each turn; the last vector's test. -/
def traceB : List Bnd :=
  ((List.range 6).flatMap fun t => [(6, t, [(.rbx, .ptr 0 0), (.r14, .lit (8 + 24 * t))]),
    (11, t + 1, [(.rbx, .ptr 0 0), (.r14, .lit (8 + 24 * t))])]) ++ [(15, 6, [(.rbx, .ptr 0 0), (.r14, .lit 152)])]

theorem trace_ok :
    allOk trace X86.Code.F.Ptr_drop_glue_72617f71.code X86.Code.F.Ptr_drop_glue_72617f71.jumps traceB = true := by
  decide +kernel

/-- `[aggregation::coverage::Region; 2]`: eight vectors, two turns of four. -/
def regions : Shape :=
  ⟨192, 24, [(.r15, 24), (.r14, 16), (.rbx, 8)], (List.range 8).map fun t => (24 * t, 24 * t + 8)⟩

/-- Each turn's head, then the point after each vector's test. -/
def regionsB : List Bnd :=
  (List.range 2).flatMap fun h =>
    (7, 4 * h, [(.rbx, .ptr 0 0), (.r14, .lit h), (.rax, .lit h)] ++ (if h = 0 then [] else [(.r15, .ptr 0 0)])) ::
    (List.range 4).map fun t => ([15, 20, 25, 30].getD t 0, 4 * h + t + 1,
      [(.rbx, .ptr 0 0), (.r14, .lit h), (.r15, .ptr 0 (96 * h))])

theorem regions_ok :
    allOk regions X86.Code.F.Ptr_drop_glue_e10e0473.code X86.Code.F.Ptr_drop_glue_e10e0473.jumps regionsB = true := by
  decide +kernel

end

end X86.Pilot.DropFields
