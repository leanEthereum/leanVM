module

public import X86.Pilot.DropCall
public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Spec.Kit
public import X86.Spec.CallFrame

/-!
# Pilot: the drop glue of a struct whose fields call drop glue

As `DropFields`, a drop glue over `self`'s fields in steps, each a vector freed (capacity tested, then `free` called or
jumped to) or a call to a drop callee (`DropCall.Callee`, its arguments words or addresses of `self`, unconditional).
The callee's blocks follow the blocks before it; its stack lies below the call's RSP, so the function's stack range
reaches `D` bytes further down than `DropFields`'. One proof (`spec`) over a `Shape` and the boundaries between walks,
decided by `allOk`; a boundary's known registers may also hold words of `self` (a pointer loaded before a call).
-/

namespace X86.Pilot.DropCallSeq

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall
open X86.Pilot.DropFields (cs6 memR memR_iff allOf_of bget tgt zeroAt callRet)

@[expose] public section

/-- A step: a vector (capacity, pointer offsets) freed, or a call to a drop callee with registers `args`. -/
inductive Step where
  | vec (c p : Nat)
  | call (l : Label) (args : List (Reg64 × Sym))

/-- A drop glue's shape: `self`'s size, the bytes it pushes, the saves (offsets in region 1), the stack its callees
use beyond `free`'s, the steps. -/
structure Shape where
  sz : Nat
  P : Nat
  saves : List (Reg64 × Nat)
  D : Nat
  steps : List Step

/-- A boundary between walks: its directive, the steps done, the registers it knows. -/
abbrev Bnd := Nat × Nat × List (Reg64 × Sym)

def stepAt (sh : Shape) (v : Nat) : Step := sh.steps.getD v (.vec 0 0)

/-- A known register's value: an address in `self`, a literal, a word of `self`. -/
def simple (sz : Nat) : Sym → Bool
  | .ptr 0 _ => true
  | .lit _ => true
  | .load 0 o 8 => decide (o + 8 ≤ sz)
  | _ => false

def regsOk (sz : Nat) (S : SState) (src rv : List (Reg64 × Sym)) : Bool :=
  rv.all (fun p => S.reg p.1 == some p.2 && simple sz p.2 && decide (p.1 ≠ .rsp)) &&
    cs6.all fun q => memR q rv || (S.reg q == some (.reg q) && !memR q src)

def tgtOk (sz : Nat) (bs : List Bnd) (b j v : Nat) (src : List (Reg64 × Sym)) (S : SState) (call : Bool) : Bool :=
  match tgt bs b j v with
  | some i => regsOk sz S src (bget bs i).2.2 && (!call || (bget bs i).2.2.all fun p => calleeSaved p.1)
  | none => false

def exitOk (sh : Shape) (S : SState) (src : List (Reg64 × Sym)) : Bool :=
  popsOk S 1 sh.saves && cs6.all fun q => memR q sh.saves || !memR q src

def argsOk (sz : Nat) (S : SState) (as : List (Reg64 × Sym)) : Bool :=
  as.all fun a => S.reg a.1 == some a.2 && simple sz a.2

/-- A leaf of the walk from boundary `b`: a vector's capacity zero or nothing tested to a boundary, a call (`free`
or the step's callee) back at a boundary, or the exit, by `ret` or a tail jump to `free`. -/
def leafOk (sh : Shape) (bs : List Bnd) (b jc : Nat) (lf : Leaf) : Bool :=
  let v := (bget bs b).2.1
  let rv := (bget bs b).2.2
  lf.S.regions == [sh.sz, sh.P + 16] && writesWithin lf.S [(1, 0, 8)] &&
  match lf.stop with
  | .at j => lf.S.reg .rsp == some (.ptr 1 8) &&
    ((match stepAt sh v with
      | .vec c _ => lf.conds == [(zeroAt c, true)] && decide (v < sh.steps.length) &&
          tgtOk sh.sz bs b j (v + 1) rv lf.S false
      | .call _ _ => false) ||
     (lf.conds == [] && tgtOk sh.sz bs b j v rv lf.S false))
  | .call l j => j == jc && decide (v < sh.steps.length) && lf.S.reg .rsp == some (.ptr 1 0) &&
    tgtOk sh.sz bs b j (v + 1) rv lf.S true &&
    (match stepAt sh v with
     | .vec c p => l == "free" && lf.conds == [(zeroAt c, false)] && lf.S.reg .rdi == some (.load 0 p 8)
     | .call l' as => l == l' && lf.conds == [] && argsOk sh.sz lf.S as)
  | .ret a => a == .load 1 (sh.P + 8) 8 && lf.S.reg .rsp == some (.ptr 1 ((sh.P + 16 : Nat) : Int)) &&
    exitOk sh lf.S rv &&
    ((lf.conds == [] && v == sh.steps.length) ||
     (match stepAt sh v with
      | .vec c _ => lf.conds == [(zeroAt c, true)] && v + 1 == sh.steps.length
      | .call _ _ => false))
  | .out l => l == "free" && v + 1 == sh.steps.length &&
    lf.S.reg .rsp == some (.ptr 1 ((sh.P + 8 : Nat) : Int)) && exitOk sh lf.S rv &&
    (match stepAt sh v with
     | .vec c p => lf.conds == [(zeroAt c, false)] && lf.S.reg .rdi == some (.load 0 p 8)
     | .call _ _ => false)
  | .stuck _ => false

def bS (sh : Shape) (rv : List (Reg64 × Sym)) : SState := init [sh.sz, sh.P + 16] ((.rsp, .ptr 1 8) :: rv)
def eS (sh : Shape) : SState := init [sh.sz, sh.P + 16] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 ((sh.P + 8 : Nat) : Int))]

def entryOk (sh : Shape) (bs : List Bnd) (lf : Leaf) : Bool :=
  lf.conds == [] && lf.stop == .at (bget bs 0).1 && (bget bs 0).2.1 == 0 && lf.S.regions == [sh.sz, sh.P + 16] &&
    writesWithin lf.S [(1, 8, sh.P + 8)] && lf.S.reg .rsp == some (.ptr 1 8) &&
    regsOk sh.sz lf.S [] (bget bs 0).2.2 && sh.saves.all fun p => loadSym lf.S.mem 1 p.2 8 == .reg p.1

/-- The offsets in range. -/
def offOk (sh : Shape) : Bool :=
  (sh.steps.all fun s => match s with
    | .vec c p => decide (c + 8 ≤ sh.sz) && decide (p + 8 ≤ sh.sz)
    | .call _ _ => true) &&
  sh.saves.all fun p => decide (8 ≤ p.2) && decide (p.2 + 8 ≤ sh.P + 8)

/-- **The decided check**: the offsets in range, the entry's walk and each boundary's walk. -/
def allOk (sh : Shape) (c : List Directive) (jt : List (Nat × Nat)) (bs : List Bnd) : Bool :=
  offOk sh && decide (0 < bs.length) &&
  (match run c jt (bs.map (·.1)) 0 (eS sh) with
   | some [lf] => entryOk sh bs lf
   | _ => false) &&
  (List.range bs.length).all fun b =>
    match run c jt (bs.map (·.1)) (bget bs b).1 (bS sh (bget bs b).2.2) with
    | some lv => lv.all (leafOk sh bs b (callRet lv))
    | none => false

/-! ## Reading the check -/

theorem regsOk_spec {sz : Nat} {S : SState} {src rv : List (Reg64 × Sym)} (h : regsOk sz S src rv = true) :
    (∀ p ∈ rv, S.reg p.1 = some p.2 ∧ simple sz p.2 = true) ∧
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

theorem tgtOk_spec {sz : Nat} {bs : List Bnd} {b j v : Nat} {src : List (Reg64 × Sym)} {S : SState} {call : Bool}
    (h : tgtOk sz bs b j v src S call = true) :
    ∃ i, b < i ∧ i < bs.length ∧ (bget bs i).1 = j ∧ (bget bs i).2.1 = v ∧ regsOk sz S src (bget bs i).2.2 = true ∧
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

theorem argsOk_spec {sz : Nat} {S : SState} {as : List (Reg64 × Sym)} (h : argsOk sz S as = true) :
    ∀ a ∈ as, S.reg a.1 = some a.2 ∧ simple sz a.2 = true := fun a ha => by
  simp only [argsOk, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  exact h a ha

theorem offOk_spec {sh : Shape} (h : offOk sh = true) :
    (∀ v < sh.steps.length, ∀ c p, stepAt sh v = .vec c p → c + 8 ≤ sh.sz ∧ p + 8 ≤ sh.sz) ∧
    (∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8) := by
  simp only [offOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨fun v hv c p hs => ?_, h.2⟩
  have hm := DropCall.getD_mem (a := Step.vec 0 0) hv
  have h1 := h.1 _ hm
  unfold stepAt at hs
  rw [hs] at h1
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using h1

theorem allOk_spec {sh : Shape} {c : List Directive} {jt : List (Nat × Nat)} {bs : List Bnd}
    (h : allOk sh c jt bs = true) :
    offOk sh = true ∧ 0 < bs.length ∧ (∃ lf, run c jt (bs.map (·.1)) 0 (eS sh) = some [lf] ∧ entryOk sh bs lf = true) ∧
    ∀ b < bs.length, ∃ lv, run c jt (bs.map (·.1)) (bget bs b).1 (bS sh (bget bs b).2.2) = some lv ∧
      ∀ lf ∈ lv, leafOk sh bs b (callRet lv) lf = true := by
  simp only [allOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h0⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h0, ?_, fun b hb => ?_⟩
  · split at h3
    · rename_i lf hr; exact ⟨lf, hr, h3⟩
    · exact absurd h3 (by decide)
  · have h5 := h4 b (List.mem_range.mpr hb)
    split at h5
    · rename_i lv hr; exact ⟨lv, hr, fun lf hl => List.all_eq_true.mp h5 lf hl⟩
    · exact absurd h5 (by decide)


section
variable {sh : Shape} {bs : List Bnd} {b jc : Nat} {lf : Leaf}

theorem leaf_base (h : leafOk sh bs b jc lf = true) :
    lf.S.regions = [sh.sz, sh.P + 16] ∧ writesWithin lf.S [(1, 0, 8)] = true := by
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem leaf_at_vec {c p j : Nat} (h : leafOk sh bs b jc lf = true) (hst : stepAt sh (bget bs b).2.1 = .vec c p)
    (hs : lf.stop = .at j) : lf.S.reg .rsp = some (.ptr 1 8) ∧
    ((lf.conds = [(zeroAt c, true)] ∧ (bget bs b).2.1 < sh.steps.length ∧
      tgtOk sh.sz bs b j ((bget bs b).2.1 + 1) (bget bs b).2.2 lf.S false = true) ∨
     (lf.conds = [] ∧ tgtOk sh.sz bs b j (bget bs b).2.1 (bget bs b).2.2 lf.S false = true)) := by
  simp only [leafOk, hs, hst, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨-, hr, hx⟩ := h
  refine ⟨hr, ?_⟩
  rcases hx with ⟨⟨h1, h2⟩, h3⟩ | hy
  · exact .inl ⟨h1, h2, h3⟩
  · exact .inr hy

theorem leaf_at_call {l : Label} {as : List (Reg64 × Sym)} {j : Nat} (h : leafOk sh bs b jc lf = true)
    (hst : stepAt sh (bget bs b).2.1 = .call l as) (hs : lf.stop = .at j) :
    lf.S.reg .rsp = some (.ptr 1 8) ∧ lf.conds = [] ∧
      tgtOk sh.sz bs b j (bget bs b).2.1 (bget bs b).2.2 lf.S false = true := by
  simp only [leafOk, hs, hst, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

theorem leaf_call_vec {c p j : Nat} {l : Label} (h : leafOk sh bs b jc lf = true)
    (hst : stepAt sh (bget bs b).2.1 = .vec c p) (hs : lf.stop = .call l j) :
    j = jc ∧ (bget bs b).2.1 < sh.steps.length ∧ lf.S.reg .rsp = some (.ptr 1 0) ∧
      tgtOk sh.sz bs b j ((bget bs b).2.1 + 1) (bget bs b).2.2 lf.S true = true ∧ l = "free" ∧
      lf.conds = [(zeroAt c, false)] ∧ lf.S.reg .rdi = some (.load 0 p 8) := by
  simp only [leafOk, hs, hst, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨-, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨h5, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem leaf_call_call {l l' : Label} {as : List (Reg64 × Sym)} {j : Nat} (h : leafOk sh bs b jc lf = true)
    (hst : stepAt sh (bget bs b).2.1 = .call l' as) (hs : lf.stop = .call l j) :
    j = jc ∧ (bget bs b).2.1 < sh.steps.length ∧ lf.S.reg .rsp = some (.ptr 1 0) ∧
      tgtOk sh.sz bs b j ((bget bs b).2.1 + 1) (bget bs b).2.2 lf.S true = true ∧ l = l' ∧
      lf.conds = [] ∧ argsOk sh.sz lf.S as = true := by
  simp only [leafOk, hs, hst, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨-, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨h5, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem leaf_ret_vec {c p : Nat} {a : Sym} (h : leafOk sh bs b jc lf = true)
    (hst : stepAt sh (bget bs b).2.1 = .vec c p) (hs : lf.stop = .ret a) :
    a = .load 1 (sh.P + 8) 8 ∧ lf.S.reg .rsp = some (.ptr 1 ((sh.P + 16 : Nat) : Int)) ∧
      exitOk sh lf.S (bget bs b).2.2 = true ∧
      ((lf.conds = [] ∧ (bget bs b).2.1 = sh.steps.length) ∨
       (lf.conds = [(zeroAt c, true)] ∧ (bget bs b).2.1 + 1 = sh.steps.length)) := by
  simp only [leafOk, hs, hst, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨-, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

theorem leaf_ret_call {l : Label} {as : List (Reg64 × Sym)} {a : Sym} (h : leafOk sh bs b jc lf = true)
    (hst : stepAt sh (bget bs b).2.1 = .call l as) (hs : lf.stop = .ret a) :
    a = .load 1 (sh.P + 8) 8 ∧ lf.S.reg .rsp = some (.ptr 1 ((sh.P + 16 : Nat) : Int)) ∧
      exitOk sh lf.S (bget bs b).2.2 = true ∧ lf.conds = [] ∧ (bget bs b).2.1 = sh.steps.length := by
  simp only [leafOk, hs, hst, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨-, ⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

theorem leaf_out_vec {c p : Nat} {l : Label} (h : leafOk sh bs b jc lf = true)
    (hst : stepAt sh (bget bs b).2.1 = .vec c p) (hs : lf.stop = .out l) :
    l = "free" ∧ (bget bs b).2.1 + 1 = sh.steps.length ∧
      lf.S.reg .rsp = some (.ptr 1 ((sh.P + 8 : Nat) : Int)) ∧ exitOk sh lf.S (bget bs b).2.2 = true ∧
      lf.conds = [(zeroAt c, false)] ∧ lf.S.reg .rdi = some (.load 0 p 8) := by
  simp only [leafOk, hs, hst, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨-, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem leaf_out_call {l l' : Label} {as : List (Reg64 × Sym)} (h : leafOk sh bs b jc lf = true)
    (hst : stepAt sh (bget bs b).2.1 = .call l' as) (hs : lf.stop = .out l) : False := by
  simp only [leafOk, hs, hst, Bool.and_false, Bool.false_eq_true] at h

theorem leaf_stuck {i : Nat} (h : leafOk sh bs b jc lf = true) (hs : lf.stop = .stuck i) : False := by
  simp only [leafOk, hs, Bool.and_false, Bool.false_eq_true] at h

/-- A call leaf returns to the walk's `callRet`. -/
theorem callRet_of {lv : List Leaf} (h : ∀ lf ∈ lv, leafOk sh bs b (callRet lv) lf = true) :
    ∀ lf ∈ lv, ∀ l i, lf.stop = .call l i → i = callRet lv := by
  intro lf hl l i hs
  have hlok := h lf hl
  cases hst : stepAt sh (bget bs b).2.1 with
  | vec c p => exact (leaf_call_vec hlok hst hs).1
  | call l' as => exact (leaf_call_call hlok hst hs).1

end

/-! ## The contract -/

section
variable [AllocModel] (sh : Shape) (C : Nat → Callee)

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def wOf (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 o)
/-- A call's return address slot, region 1's base. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (sh.P + 8)
/-- The stack the function and its callees use. -/
def W (m : MachineData) : BitVec 64 := F sh m - BitVec.ofNat 64 (stack + sh.D)
def sz (m : MachineData) (p : BitVec 64) : Nat := (live m.dmem p).getD 0

/-- A known register's value. -/
def rvVal (m : MachineData) : Sym → BitVec 64
  | .ptr _ off => selfOf m + BitVec.ofInt 64 off
  | .lit n => BitVec.ofNat 64 n
  | .load _ o _ => wOf m o
  | _ => 0

/-- The callee's machine: the caller's entry, RSP at the call, the arguments set. -/
def callIn (m : MachineData) (as : List (Reg64 × Sym)) : MachineData :=
  setRegs m ((.rsp, F sh m) :: as.map fun a => (a.1, rvVal m a.2))

/-- A vector's block, if its capacity is nonzero. -/
def vblk (m : MachineData) (c p : Nat) : List (BitVec 64 × Nat) :=
  if wOf m c = 0 then [] else [(wOf m p, sz m (wOf m p))]

/-- Step `v`'s blocks: its vector's, or its callee's. -/
def sblk (m : MachineData) (v : Nat) : List (BitVec 64 × Nat) :=
  match stepAt sh v with
  | .vec c p => vblk m c p
  | .call _ as => (C v).blk (callIn sh m as)

def done (m : MachineData) (v : Nat) : List (BitVec 64 × Nat) := ((List.range v).map (sblk sh C m)).flatten
def blocks (m : MachineData) : List (BitVec 64 × Nat) := done sh C m sh.steps.length

/-- A block the value owns: nonnull, live, data memory, apart from the registry, the stack and `self`. -/
def OwnB (m : MachineData) (b : BitVec 64 × Nat) : Prop :=
  b.1 ≠ 0 ∧ live m.dmem b.1 = some b.2 ∧ Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ Apart b.1 b.2 base size ∧
    Apart b.1 b.2 (W sh m) (stack + sh.D + sh.P + 16) ∧ Apart b.1 b.2 (selfOf m) sh.sz

/-- The precondition: `self` and the stack data memory, not wrapping, apart from each other and the registry; DF
clear; every block owned, the blocks distinct and apart; each callee's precondition at the callee's machine, its
footprint apart from the registry, the stack and the blocks before it. -/
structure Pre (m : MachineData) : Prop where
  sMap : Mapped m.dmem (selfOf m) sh.sz
  sNw : NoWrap (selfOf m) sh.sz
  sp : stack + sh.D + sh.P + 8 ≤ (rspOf m).toNat
  wMap : Mapped m.dmem (W sh m) (stack + sh.D + sh.P + 16)
  wNw : NoWrap (W sh m) (stack + sh.D + sh.P + 16)
  wG : Apart (W sh m) (stack + sh.D + sh.P + 16) base size
  sW : Apart (selfOf m) sh.sz (W sh m) (stack + sh.D + sh.P + 16)
  sG : Apart (selfOf m) sh.sz base size
  df : m.df = false
  own : ∀ b ∈ blocks sh C m, OwnB sh m b
  dist : (blocks sh C m).Pairwise fun b b' => b.1 ≠ b'.1 ∧ Apart b.1 b.2 b'.1 b'.2
  cq : ∀ v < sh.steps.length, ∀ l as, stepAt sh v = .call l as → (C v).Q (callIn sh m as)
  cfoot : ∀ v < sh.steps.length, ∀ l as, stepAt sh v = .call l as → ∀ x ∈ (C v).foot (callIn sh m as),
    NoWrap x.1 x.2 ∧ Apart x.1 x.2 base size ∧ Apart x.1 x.2 (W sh m) (stack + sh.D + sh.P + 16) ∧
      ∀ b ∈ done sh C m v, Apart b.1 b.2 x.1 x.2

/-- The postcondition: every block freed (`Eff`), the stack below RSP the only other change; the callee-saved
registers kept. -/
def Post (m m' : MachineData) : Prop :=
  Eff m m' (blocks sh C m) (W sh m) (stack + sh.D + sh.P + 8) ∧ ∀ r, calleeSaved r = true → reg m' r = reg m r

def R (m : MachineData) : List (BitVec 64 × Nat) := [(selfOf m, sh.sz), (F sh m, sh.P + 16)]

/-- **At a boundary** `B`: RSP after the pushes, the known registers, the other callee-saved registers the caller's,
the saves, the return address and `self` kept, the first steps' blocks freed. -/
structure At (m : MachineData) (B : Bnd) (d : MachineData) : Prop where
  rsp : rspOf d = F sh m + BitVec.ofNat 64 8
  regs : ∀ p ∈ B.2.2, reg d p.1 = rvVal m p.2
  simp : ∀ p ∈ B.2.2, simple sh.sz p.2 = true
  keep : ∀ q, calleeSaved q = true → q ∉ B.2.2.map Prod.fst → reg d q = reg m q
  saves : ∀ p ∈ sh.saves, word d.dmem (F sh m + BitVec.ofNat 64 p.2) = reg m p.1
  ret : ∀ i < 8, d.dmem.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i)
  self : ∀ i < sh.sz, d.dmem.get? (selfOf m + BitVec.ofNat 64 i) = m.dmem.get? (selfOf m + BitVec.ofNat 64 i)
  eff : Eff m d (done sh C m B.2.1) (W sh m) (stack + sh.D + sh.P + 8)

variable {sh C}

theorem done_succ (m : MachineData) (v : Nat) : done sh C m (v + 1) = done sh C m v ++ sblk sh C m v := by
  simp only [done, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil]

theorem done_zero (m : MachineData) : done sh C m 0 = [] := rfl

theorem done_le (m : MachineData) {n n' : Nat} (h : n ≤ n') : ∃ r, done sh C m n' = done sh C m n ++ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact ⟨[], by rw [Nat.add_zero, List.append_nil]⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih (by omega)
    exact ⟨r ++ sblk sh C m (n + k), by rw [← Nat.add_assoc, done_succ, hr, List.append_assoc]⟩

theorem blocks_split (m : MachineData) {v : Nat} (hv : v < sh.steps.length) :
    ∃ r, blocks sh C m = (done sh C m v ++ sblk sh C m v) ++ r := by
  obtain ⟨r, hr⟩ := done_le (sh := sh) (C := C) m (Nat.succ_le_of_lt hv)
  exact ⟨r, by rw [blocks, hr, done_succ]⟩

theorem own_done {m : MachineData} (hpre : Pre sh C m) {v : Nat} (hv : v ≤ sh.steps.length)
    {b : BitVec 64 × Nat} (hb : b ∈ done sh C m v) : OwnB sh m b := by
  obtain ⟨r, hr⟩ := done_le (sh := sh) (C := C) m hv
  exact hpre.own b (by rw [blocks, hr]; exact List.mem_append_left _ hb)

theorem own_step {m : MachineData} (hpre : Pre sh C m) {v : Nat} (hv : v < sh.steps.length)
    {b : BitVec 64 × Nat} (hb : b ∈ sblk sh C m v) : OwnB sh m b :=
  own_done hpre (Nat.succ_le_of_lt hv) (by rw [done_succ]; exact List.mem_append_right _ hb)

theorem dist_step {m : MachineData} (hpre : Pre sh C m) {v : Nat} (hv : v < sh.steps.length)
    {b b' : BitVec 64 × Nat} (hb : b ∈ done sh C m v) (hb' : b' ∈ sblk sh C m v) :
    b.1 ≠ b'.1 ∧ Apart b.1 b.2 b'.1 b'.2 := by
  obtain ⟨r, hr⟩ := blocks_split (sh := sh) (C := C) m hv
  have h := hpre.dist
  rw [hr, List.pairwise_append, List.pairwise_append] at h
  exact h.1.2.2 b hb b' hb'

theorem clear_of {m : MachineData} {b : BitVec 64 × Nat} (h : OwnB sh m b) :
    Clear b (W sh m) (stack + sh.D + sh.P + 8) :=
  ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1.mono (Nat.le_refl _) (by omega)⟩

theorem nat_of {m : MachineData} (hpre : Pre sh C m) :
    (F sh m).toNat = (rspOf m).toNat - (sh.P + 8) ∧
      (W sh m).toNat = (rspOf m).toNat - (sh.P + 8) - (stack + sh.D) := by
  have h := hpre.sp
  have hl := (rspOf m).isLt
  constructor
  · unfold F; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · unfold W F; rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

omit [AllocModel] in
theorem rsp_eq (m : MachineData) : F sh m + BitVec.ofNat 64 (sh.P + 8) = rspOf m := BitVec.sub_add_cancel _ _
theorem wF (m : MachineData) : W sh m + BitVec.ofNat 64 (stack + sh.D) = F sh m := BitVec.sub_add_cancel _ _

/-- A point of the stack range as an offset from its base. -/
theorem w_off {m : MachineData} (hpre : Pre sh C m) {a : BitVec 64} {o : Nat}
    (ha : a.toNat = (W sh m).toNat + o) (ho : o ≤ stack + sh.D + sh.P + 8) : a = W sh m + BitVec.ofNat 64 o := by
  have w0 := hpre.wNw
  unfold NoWrap at w0
  have := ho
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega), ha]

/-- A call's stack, `K` below its RSP, inside the stack range. -/
theorem sub_off {m : MachineData} (hpre : Pre sh C m) {K : Nat} (hK : K ≤ stack + sh.D) :
    F sh m - BitVec.ofNat 64 K = W sh m + BitVec.ofNat 64 (stack + sh.D - K) := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have hsp := hpre.sp
  refine w_off hpre ?_ (by omega)
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hF, hW]
  have hl := (rspOf m).isLt
  rw [Nat.mod_eq_of_lt (by omega : K < 2 ^ 64)]
  omega

theorem win_in {m : MachineData} (hpre : Pre sh C m) {K : Nat} (hK : K ≤ stack + sh.D) :
    ∀ q, InRange (F sh m - BitVec.ofNat 64 K) K q → InRange (W sh m) (stack + sh.D + sh.P + 8) q := by
  intro q hq
  have w0 := hpre.wNw
  unfold NoWrap at w0
  rw [sub_off hpre hK] at hq
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · subst h0; unfold InRange at hq; omega
  · exact hq.widen (by omega) (hpre.wNw.mono (by omega)) hpos

omit [AllocModel] in
theorem eval_simple [Labels] {m d : MachineData} {s : Sym} {n : Nat} (hs : simple n s = true)
    (hsm : Mapped d.dmem (selfOf m) n)
    (hself : ∀ i < n, d.dmem.get? (selfOf m + BitVec.ofNat 64 i) = m.dmem.get? (selfOf m + BitVec.ofNat 64 i))
    {R' : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} :
    s.eval (Env.ofMachine d ((selfOf m, n) :: R') vars ret) = rvVal m s := by
  cases s with
  | lit n => rfl
  | ptr r off =>
    cases r with
    | zero => rfl
    | succ r => simp [simple] at hs
  | load r o w =>
    cases r with
    | zero =>
      have hw : w = 8 ∧ o + 8 ≤ n := by
        unfold simple at hs
        split at hs <;> simp_all
      obtain ⟨rfl, ho⟩ := hw
      show (Env.ofMachine d ((selfOf m, n) :: R') vars ret).load 0 o 8 = _
      rw [load_eq (r := 0) rfl hsm ho]
      exact word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hself _ (by omega)
    | succ r => simp [simple] at hs
  | _ => simp [simple] at hs

end

/-! ## The steps -/

section
variable [AllocModel] {sh : Shape} {C : Nat → Callee}

theorem win_mapped {m d : MachineData} (hpre : Pre sh C m) {v : Nat} (hv : v ≤ sh.steps.length)
    (he : Eff m d (done sh C m v) (W sh m) (stack + sh.D + sh.P + 8)) :
    Mapped d.dmem (W sh m) (stack + sh.D + sh.P + 16) :=
  he.mapped hpre.wMap hpre.wNw fun b hb => by
    obtain ⟨-, -, -, hn, -, hw, -⟩ := own_done hpre hv hb
    exact ⟨hn, hw.symm⟩

theorem frame_ok {m d : MachineData} (hpre : Pre sh C m) {v : Nat} (hv : v ≤ sh.steps.length)
    (he : Eff m d (done sh C m v) (W sh m) (stack + sh.D + sh.P + 8)) :
    Mapped d.dmem (F sh m) (sh.P + 16) ∧ NoWrap (F sh m) (sh.P + 16) := by
  have w0 := hpre.wNw
  unfold NoWrap at w0
  rw [← wF]
  exact ⟨(win_mapped hpre hv he).shift (by omega), hpre.wNw.shift (by omega) (by omega)⟩

theorem self_mapped {m d : MachineData} (hpre : Pre sh C m) {B : Bnd} (hat : At sh C m B d) :
    Mapped d.dmem (selfOf m) sh.sz := fun i hi => by rw [hat.self i hi]; exact hpre.sMap i hi

theorem env_ok [Labels] {m d : MachineData} (hpre : Pre sh C m) {B : Bnd} (hB : B.2.1 ≤ sh.steps.length)
    (hat : At sh C m B d) (ret : BitVec 64) :
    (Env.ofMachine d (R sh m) (fun _ => 0) ret).WF ∧
      Match (Env.ofMachine d (R sh m) (fun _ => 0) ret) (bS sh B.2.2) d := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have sW := hpre.sW
  unfold Apart at sW
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hB hat.eff
  have hsF : Apart (selfOf m) sh.sz (F sh m) (sh.P + 16) := by unfold Apart; rw [hF]; rw [hW] at sW; omega
  refine ⟨Env.wf_of ⟨⟨self_mapped hpre hat, hpre.sNw⟩, ⟨hFm, hFn⟩, trivial⟩ (by simp [R, hsF]),
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, ?_⟩ trivial trivial trivial⟩
  · exact hat.rsp.trans (eval_ptr rfl 8).symm
  · exact allOf_of fun p hp => (hat.regs p hp).trans (eval_simple (hat.simp p hp) (self_mapped hpre hat) hat.self).symm

theorem zero_iff [Labels] {m d : MachineData} (hpre : Pre sh C m) {B : Bnd} (hat : At sh C m B d) {ret : BitVec 64}
    {o : Nat} (ho : o + 8 ≤ sh.sz) {bb : Bool}
    (h : (zeroAt o).eval (Env.ofMachine d (R sh m) (fun _ => 0) ret) = bb) : (bb = true ↔ wOf m o = 0) := by
  simp only [zeroAt, SBool.eval, CmpOp.apply, low_W64] at h
  have hl : (Sym.load 0 o 8).eval (Env.ofMachine d (R sh m) (fun _ => 0) ret) = wOf m o :=
    eval_simple (s := .load 0 o 8) (by simp [simple, ho]) (self_mapped hpre hat) hat.self
  rw [hl] at h
  rw [← h, beq_iff_eq]
  rfl

theorem walk_same [Labels] {m d d' : MachineData} (hpre : Pre sh C m) {B : Bnd} (hB : B.2.1 ≤ sh.steps.length)
    (hat : At sh C m B d) {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine d (R sh m) (fun _ => 0) ret) S d')
    (hww : writesWithin S [(1, 0, 8)] = true) : SameOutside d.dmem d'.dmem (InRange (F sh m) 8) := by
  obtain ⟨hwf, -⟩ := env_ok hpre hB hat ret
  have h := hm.sameOutside_range hwf hww (r := 1) (sz := sh.P + 16) (lo := 0) (hi := 8) rfl
    ((frame_ok hpre hB hat.eff).2.mono (by omega)) (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at h
  exact h

omit [AllocModel] in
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

theorem excl_walk {m : MachineData} (hpre : Pre sh C m) (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8) :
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

/-- The saves, the return address and `self` outside a call's blocks, the registry and its stack. -/
theorem excl_call {m : MachineData} (hpre : Pre sh C m) (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8)
    {bs : List (BitVec 64 × Nat)} (hb : ∀ b ∈ bs, OwnB sh m b) {K : Nat} (hK : K ≤ stack + sh.D) :
    (∀ q ∈ sh.saves, ∀ i < 8, ¬((∃ b ∈ bs, InRange b.1 b.2 (F sh m + BitVec.ofNat 64 q.2 + BitVec.ofNat 64 i)) ∨
      InRange base size (F sh m + BitVec.ofNat 64 q.2 + BitVec.ofNat 64 i) ∨
      InRange (F sh m - BitVec.ofNat 64 K) K (F sh m + BitVec.ofNat 64 q.2 + BitVec.ofNat 64 i))) ∧
    (∀ i < 8, ¬((∃ b ∈ bs, InRange b.1 b.2 (rspOf m + BitVec.ofNat 64 i)) ∨
      InRange base size (rspOf m + BitVec.ofNat 64 i) ∨
      InRange (F sh m - BitVec.ofNat 64 K) K (rspOf m + BitVec.ofNat 64 i))) ∧
    (∀ i < sh.sz, ¬((∃ b ∈ bs, InRange b.1 b.2 (selfOf m + BitVec.ofNat 64 i)) ∨
      InRange base size (selfOf m + BitVec.ofNat 64 i) ∨
      InRange (F sh m - BitVec.ofNat 64 K) K (selfOf m + BitVec.ofNat 64 i))) := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have s0 := hpre.sNw; have w0 := hpre.wNw; have sW := hpre.sW; have hsp := hpre.sp; have sG := hpre.sG
  have wG := hpre.wG; have b0 := base_nw (self := ‹AllocModel›)
  have hl := (rspOf m).isLt
  have hFK : (F sh m - BitVec.ofNat 64 K).toNat = (F sh m).toNat - K := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : K < 2 ^ 64)]; omega
  unfold NoWrap at s0 w0 b0; unfold Apart at sW sG wG
  refine ⟨fun q hq i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have := hsv q hq
    rintro (⟨b, hbm, h⟩ | h | h)
    · obtain ⟨-, -, -, hn, -, hw, -⟩ := hb b hbm
      unfold NoWrap at hn; unfold Apart at hw
      revert h; range_omega
    · revert h; range_omega
    · revert h; range_omega
  · rintro (⟨b, hbm, h⟩ | h | h)
    · obtain ⟨-, -, -, hn, -, hw, -⟩ := hb b hbm
      unfold NoWrap at hn; unfold Apart at hw
      revert h; range_omega
    · revert h; range_omega
    · revert h; range_omega
  · rintro (⟨b, hbm, h⟩ | h | h)
    · obtain ⟨-, -, -, hn, -, -, hs⟩ := hb b hbm
      unfold NoWrap at hn; unfold Apart at hs
      revert h; range_omega
    · revert h; range_omega
    · revert h; range_omega

theorem in_win {m : MachineData} (hpre : Pre sh C m) {q : BitVec 64} (h : InRange (F sh m) 8 q) :
    InRange (W sh m) (stack + sh.D + sh.P + 8) q := by
  have w0 := hpre.wNw
  unfold NoWrap at w0
  rw [← wF] at h
  exact h.widen (by omega) (hpre.wNw.mono (by omega)) (by decide)

theorem eff_walk [Labels] {m d d' : MachineData} (hpre : Pre sh C m) {B : Bnd} (hB : B.2.1 ≤ sh.steps.length)
    (hat : At sh C m B d) {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine d (R sh m) (fun _ => 0) ret) S d') (hww : writesWithin S [(1, 0, 8)] = true) :
    Eff m d' (done sh C m B.2.1) (W sh m) (stack + sh.D + sh.P + 8) := by
  obtain ⟨hwf, -⟩ := env_ok hpre hB hat ret
  have w0 := hpre.wNw
  unfold NoWrap at w0
  exact DropFields.Eff.keep hat.eff ((walk_same hpre hB hat hm hww).mono fun q h => in_win hpre h) (hm.kept hwf)
    hm.df (hpre.wNw.mono (by omega)) (hpre.wG.mono (by omega) (Nat.le_refl _))
    fun b hb => clear_of (own_done hpre hB hb)

/-- **A cut leaf**: the next boundary. -/
theorem at_cut [Labels] {m d d' : MachineData} (hpre : Pre sh C m)
    (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8) {B : Bnd} (hB : B.2.1 ≤ sh.steps.length)
    (hat : At sh C m B d) {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine d (R sh m) (fun _ => 0) ret) S d') (hww : writesWithin S [(1, 0, 8)] = true)
    (hsp : S.reg .rsp = some (.ptr 1 8)) {B' : Bnd} (hr : regsOk sh.sz S B.2.2 B'.2.2 = true)
    (hd : done sh C m B'.2.1 = done sh C m B.2.1) : At sh C m B' d' := by
  obtain ⟨e1, e2, e3⟩ := excl_walk hpre hsv
  obtain ⟨k1, k2, k3⟩ := fields_keep (walk_same hpre hB hat hm hww) e1 e2 e3 hat.saves hat.ret hat.self
  obtain ⟨r1, r2⟩ := regsOk_spec hr
  refine ⟨(hm.regs .rsp _ hsp).trans (eval_ptr rfl 8), fun p hp => ?_, fun p hp => (r1 p hp).2, fun q hq hn => ?_,
    k1, k2, k3, hd ▸ eff_walk hpre hB hat hm hww⟩
  · exact (hm.regs p.1 _ (r1 p hp).1).trans (eval_simple (r1 p hp).2 (self_mapped hpre hat) hat.self)
  · obtain ⟨h1, h2⟩ := r2 q hq hn
    exact (hm.regs q _ h1).trans (hat.keep q hq h2)

/-- **After a call** (to `free` or a callee) at RSP `F`, whose effect frees step `v`'s blocks: the next boundary. -/
theorem after_call {m d d' : MachineData} (hpre : Pre sh C m) (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8)
    {v : Nat} (hv : v < sh.steps.length) (he : Eff m d (done sh C m v) (W sh m) (stack + sh.D + sh.P + 8))
    (hk1 : ∀ p ∈ sh.saves, word d.dmem (F sh m + BitVec.ofNat 64 p.2) = reg m p.1)
    (hk2 : ∀ i < 8, d.dmem.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i))
    (hk3 : ∀ i < sh.sz, d.dmem.get? (selfOf m + BitVec.ofNat 64 i) = m.dmem.get? (selfOf m + BitVec.ofNat 64 i))
    {K : Nat} (hK : K ≤ stack + sh.D) (hc : Eff d d' (sblk sh C m v) (F sh m - BitVec.ofNat 64 K) K)
    (hcs : ∀ r, calleeSaved r = true → reg d' r = reg d r) (hsp' : rspOf d' = F sh m + BitVec.ofNat 64 8)
    {B' : Bnd} (hv' : B'.2.1 = v + 1) (hreg : ∀ p ∈ B'.2.2, reg d p.1 = rvVal m p.2)
    (hsimp : ∀ p ∈ B'.2.2, simple sh.sz p.2 = true)
    (hkeep : ∀ q, calleeSaved q = true → q ∉ B'.2.2.map Prod.fst → reg d q = reg m q)
    (hcsB : ∀ p ∈ B'.2.2, calleeSaved p.1 = true) : At sh C m B' d' := by
  have w0 := hpre.wNw
  unfold NoWrap at w0
  obtain ⟨f1, f2, f3⟩ := excl_call hpre hsv (fun b hb => own_step hpre hv hb) hK
  obtain ⟨g1, g2, g3⟩ := fields_keep hc.2.2.1 f1 f2 f3 hk1 hk2 hk3
  refine ⟨hsp', fun p hp => (hcs p.1 (hcsB p hp)).trans (hreg p hp), hsimp, fun q hq hn => (hcs q hq).trans
    (hkeep q hq hn), g1, g2, g3, ?_⟩
  rw [hv', done_succ]
  exact he.trans (hc.widen (win_in hpre hK)) (hpre.wNw.mono (by omega))
    (fun b hb => clear_of (own_done hpre (Nat.le_of_lt hv) hb))
    fun b hb b2 hb2 => ⟨(dist_step hpre hv hb hb2).1, (own_step hpre hv hb2).2.2.2.1, (dist_step hpre hv hb hb2).2⟩

/-- `free`'s precondition at RSP `W + stack + o`, on a block the value owns, still live and data memory. -/
theorem freePre {m d : MachineData} (hpre : Pre sh C m) {o : Nat} (ho : o ≤ sh.D + sh.P + 8)
    (hr : rspOf d = W sh m + BitVec.ofNat 64 (stack + o)) (hwm : Mapped d.dmem (W sh m) (stack + sh.D + sh.P + 16))
    (hdf : d.df = false) {n : Nat} (hl : live d.dmem (reg d .rdi) = some n) (hmap : Mapped d.dmem (reg d .rdi) n)
    (hnw : NoWrap (reg d .rdi) n) (hg : Apart (reg d .rdi) n base size)
    (hw : Apart (reg d .rdi) n (W sh m) (stack + sh.D + sh.P + 16)) :
    FreePre d ∧ win d = W sh m + BitVec.ofNat 64 o := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have w0 := hpre.wNw; have wg := hpre.wG; have hsp := hpre.sp
  have hl64 := (rspOf m).isLt
  unfold NoWrap at w0
  unfold Apart at wg hw
  have hrn : (rspOf d).toNat = (W sh m).toNat + stack + o := by rw [hr, toNat_add_ofNat _ _ (by omega)]; omega
  have hwin : win d = W sh m + BitVec.ofNat 64 o := by
    refine w_off hpre ?_ (by omega)
    unfold win
    rw [BitVec.toNat_sub, hrn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : stack < 2 ^ 64)]
    omega
  refine ⟨⟨⟨?_, ?_, ?_, ?_, hdf⟩, .inr ⟨n, hl, hmap, hnw, hg, ?_⟩⟩, hwin⟩
  · rw [hrn]; omega
  · rw [hwin]; exact hwm.shift (by omega)
  · rw [hwin]; exact hpre.wNw.shift (by omega) (by omega)
  · rw [hwin]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hwin]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega

/-- A vector's block at a machine the effects so far reach: still live and data memory. -/
theorem blk_live {m d : MachineData} (hpre : Pre sh C m) {v : Nat} (hv : v < sh.steps.length)
    {b : BitVec 64 × Nat} (hb : b ∈ sblk sh C m v) (he : Eff m d (done sh C m v) (W sh m) (stack + sh.D + sh.P + 8)) :
    live d.dmem b.1 = some b.2 ∧ Mapped d.dmem b.1 b.2 := by
  obtain ⟨-, hl, hmap, hnw, -, -, -⟩ := own_step hpre hv hb
  exact ⟨(he.2.1 _ fun b' hb' => Ne.symm (dist_step hpre hv hb' hb).1).trans hl, fun i hi =>
    he.2.2.2.1 _ (notIn_any hnw (fun b' hb' => ⟨(own_done hpre (Nat.le_of_lt hv) hb').2.2.2.1,
      (dist_step hpre hv hb' hb).2.symm⟩) hi) (hmap i hi)⟩

theorem vblk_ne {m : MachineData} {c p : Nat} (hc : wOf m c ≠ 0) : vblk m c p = [(wOf m p, sz m (wOf m p))] := by
  unfold vblk; simp only [hc, ↓reduceIte]

theorem vblk_zero {m : MachineData} {c p : Nat} (hc : wOf m c = 0) : vblk m c p = [] := by
  unfold vblk; simp only [hc, ↓reduceIte]

/-- **A `free` call leaf** on step `v`'s vector, then the next boundary. -/
theorem at_free [Host] (hfree : Spec (Labels.label "free") FreePre FreePost) {m d : MachineData}
    (hpre : Pre sh C m) (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8) {B : Bnd}
    (hv : B.2.1 < sh.steps.length) {c p : Nat} (hst : stepAt sh B.2.1 = .vec c p) (hpo : p + 8 ≤ sh.sz)
    (hat : At sh C m B d) {k jr : Nat} {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine d (R sh m) (fun _ => 0) (Host.addrOf (k + jr)).toBitVec) S st.data)
    (hpc : Stop.Ok (Env.ofMachine d (R sh m) (fun _ => 0) (Host.addrOf (k + jr)).toBitVec) k st (.call "free" jr))
    (hww : writesWithin S [(1, 0, 8)] = true) (hsp : S.reg .rsp = some (.ptr 1 0))
    (hdi : S.reg .rdi = some (.load 0 p 8)) (hc : wOf m c ≠ 0) {B' : Bnd}
    (hv' : B'.2.1 = B.2.1 + 1) (hr : regsOk sh.sz S B.2.2 B'.2.2 = true) (hcs : ∀ p ∈ B'.2.2, calleeSaved p.1 = true)
    {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + jr) → At sh C m B' st'.data → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have w0 := hpre.wNw; have hsp0 := hpre.sp
  unfold NoWrap at w0
  obtain ⟨e1, e2, e3⟩ := excl_walk hpre hsv
  obtain ⟨k1, k2, k3⟩ := fields_keep (walk_same hpre (Nat.le_of_lt hv) hat hm hww) e1 e2 e3 hat.saves hat.ret hat.self
  have he := eff_walk hpre (Nat.le_of_lt hv) hat hm hww
  have hsb : sblk sh C m B.2.1 = [(wOf m p, sz m (wOf m p))] := by unfold sblk; rw [hst]; exact vblk_ne hc
  have hdi' : reg st.data .rdi = wOf m p :=
    (hm.regs .rdi _ hdi).trans (eval_simple (s := .load 0 p 8) (by simp [simple, hpo]) (self_mapped hpre hat) hat.self)
  have hsp' : rspOf st.data = F sh m := (hm.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hmem : (wOf m p, sz m (wOf m p)) ∈ sblk sh C m B.2.1 := by rw [hsb]; exact List.mem_singleton_self _
  obtain ⟨hp0, -, -, hnw, hg, hwp, -⟩ := own_step hpre hv hmem
  obtain ⟨hl', hmap'⟩ := blk_live hpre hv hmem he
  dsimp only at hl' hmap' hnw hg hwp
  rw [← hdi'] at hl' hmap' hnw hg hwp
  obtain ⟨hpreF, hwin⟩ := freePre hpre (o := sh.D) (by omega) (by rw [hsp', ← wF])
    (win_mapped hpre (Nat.le_of_lt hv) he) (by rw [hm.df]; exact hat.eff.2.2.2.2.trans hpre.df) hl' hmap' hnw hg hwp
  refine call_leaf hpc hfree hpreF fun st2 hpc2 hsp2 hq => cont st2 hpc2 ?_
  have h0 : reg st.data .rdi ≠ 0 := by rw [hdi']; exact hp0
  obtain ⟨-, -, -, -, ⟨hcsF, -, -⟩⟩ := hq.2 _ hl' h0
  have hef := Eff.ofFree hq hl' h0
  rw [hwin, hdi'] at hef
  have hWD : W sh m + BitVec.ofNat 64 sh.D = F sh m - BitVec.ofNat 64 stack := by
    rw [sub_off hpre (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rw [← hsb, hWD] at hef
  obtain ⟨r1, r2⟩ := regsOk_spec hr
  exact after_call hpre hsv hv he k1 k2 k3 (Nat.le_add_right _ _) hef
    hcsF (hsp2.trans (by rw [hsp'])) hv'
    (fun p hp => (hm.regs p.1 _ (r1 p hp).1).trans (eval_simple (r1 p hp).2 (self_mapped hpre hat) hat.self))
    (fun p hp => (r1 p hp).2) (fun q hq hn => (hm.regs q _ (r2 q hq hn).1).trans (hat.keep q hq (r2 q hq hn).2))
    hcs

omit [AllocModel] in
theorem rsp_callIn (m : MachineData) (as : List (Reg64 × Sym)) : rspOf (callIn sh m as) = F sh m := by
  show reg (callIn sh m as) .rsp = _
  unfold callIn
  rw [reg_setRegs]
  simp

omit [AllocModel] in
theorem reg_callIn {m d : MachineData} {as : List (Reg64 × Sym)} {r : Reg64} (hr : r ∈ as.map Prod.fst)
    (hrsp : rspOf d = F sh m) (ha : ∀ a ∈ as, reg d a.1 = rvVal m a.2) : reg d r = reg (callIn sh m as) r := by
  by_cases h : Reg64.rsp = r
  · subst h; exact hrsp.trans (rsp_callIn m as).symm
  · unfold callIn
    rw [reg_setRegs]
    simp only [List.find?_cons, h, decide_false]
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hr
    have hs : (List.find? (fun p => decide (p.1 = a.1)) (as.map fun a => (a.1, rvVal m a.2))).isSome :=
      List.find?_isSome.mpr ⟨(a.1, rvVal m a.2), List.mem_map.mpr ⟨a, ha', rfl⟩, by simp⟩
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
    rw [hq]
    have hqm := List.mem_of_find?_eq_some hq
    have hqe := List.find?_some hq
    obtain ⟨a', ha'', rfl⟩ := List.mem_map.mp hqm
    simp only [decide_eq_true_eq] at hqe
    simp only [Option.map_some, Option.getD_some]
    rw [← hqe]; exact ha a' ha''

/-- **A callee call leaf** on step `v`, then the next boundary. -/
theorem at_callee [Host] {m d : MachineData} (hpre : Pre sh C m)
    (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8) {B : Bnd}
    (hv : B.2.1 < sh.steps.length) {l : Label} {as : List (Reg64 × Sym)} (hst : stepAt sh B.2.1 = .call l as)
    (hspec : Spec (Labels.label l) (C B.2.1).Q (CPost (C B.2.1).K (C B.2.1).blk)) (hK : (C B.2.1).K ≤ stack + sh.D)
    (hargs : ∀ r ∈ (C B.2.1).args, r ∈ as.map Prod.fst)
    (hat : At sh C m B d) {k jr : Nat} {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine d (R sh m) (fun _ => 0) (Host.addrOf (k + jr)).toBitVec) S st.data)
    (hpc : Stop.Ok (Env.ofMachine d (R sh m) (fun _ => 0) (Host.addrOf (k + jr)).toBitVec) k st (.call l jr))
    (hww : writesWithin S [(1, 0, 8)] = true) (hsp : S.reg .rsp = some (.ptr 1 0))
    (hao : argsOk sh.sz S as = true) {B' : Bnd}
    (hv' : B'.2.1 = B.2.1 + 1) (hr : regsOk sh.sz S B.2.2 B'.2.2 = true) (hcs : ∀ p ∈ B'.2.2, calleeSaved p.1 = true)
    {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + jr) → At sh C m B' st'.data → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have w0 := hpre.wNw; have hsp0 := hpre.sp
  unfold NoWrap at w0
  obtain ⟨e1, e2, e3⟩ := excl_walk hpre hsv
  obtain ⟨k1, k2, k3⟩ := fields_keep (walk_same hpre (Nat.le_of_lt hv) hat hm hww) e1 e2 e3 hat.saves hat.ret hat.self
  have he := eff_walk hpre (Nat.le_of_lt hv) hat hm hww
  have hsb : sblk sh C m B.2.1 = (C B.2.1).blk (callIn sh m as) := by unfold sblk; rw [hst]
  have hsp' : rspOf st.data = F sh m := (hm.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hav : ∀ a ∈ as, reg st.data a.1 = rvVal m a.2 := fun a ha =>
    (hm.regs a.1 _ (argsOk_spec hao a ha).1).trans
      (eval_simple (argsOk_spec hao a ha).2 (self_mapped hpre hat) hat.self)
  have hcf := hpre.cfoot _ hv l as hst
  have hwm := win_mapped hpre (Nat.le_of_lt hv) he
  obtain ⟨hQ, hblk, -⟩ := (C B.2.1).stable (hpre.cq _ hv l as hst) (d' := st.data)
    (hsp'.trans (rsp_callIn m as).symm) (fun r hr => reg_callIn (hargs r hr) hsp' hav)
    (by show st.data.df = (setRegs m _).df; rw [setRegs_df, hm.df]; exact hat.eff.2.2.2.2)
    (fun x hx i hi => by
      rw [show (callIn sh m as).dmem = m.dmem from setRegs_dmem _ _]
      obtain ⟨hxn, hxg, hxw, hxb⟩ := hcf x hx
      refine he.2.2.1 _ ?_
      rintro (⟨b, hb, h⟩ | h | h)
      · exact notIn_of_apart (hxb b hb).symm hxn (own_done hpre (Nat.le_of_lt hv) hb).2.2.2.1 hi h
      · exact notIn_of_apart hxg hxn base_nw hi h
      · exact notIn_of_apart (hxw.mono (Nat.le_refl _) (by omega)) hxn (hpre.wNw.mono (by omega)) hi h)
    (fun b hb => by
      rw [show (callIn sh m as).dmem = m.dmem from setRegs_dmem _ _]
      rw [← hsb] at hb
      exact he.2.1 _ fun b' hb' => (dist_step hpre hv hb' hb).1.symm)
    (by rw [rsp_callIn, sub_off hpre hK]; exact hwm.shift (by omega))
  refine call_leaf hpc hspec hQ fun st2 hpc2 hsp2 ⟨hq, hcsF⟩ => cont st2 hpc2 ?_
  rw [hblk, ← hsb, hsp'] at hq
  obtain ⟨r1, r2⟩ := regsOk_spec hr
  exact after_call hpre hsv hv he k1 k2 k3 hK hq hcsF (hsp2.trans (by rw [hsp'])) hv'
    (fun p hp => (hm.regs p.1 _ (r1 p hp).1).trans (eval_simple (r1 p hp).2 (self_mapped hpre hat) hat.self))
    (fun p hp => (r1 p hp).2) (fun q hq hn => (hm.regs q _ (r2 q hq hn).1).trans (hat.keep q hq (r2 q hq hn).2))
    hcs

end

section
variable [AllocModel] {sh : Shape} {C : Nat → Callee}

variable (sh C) in
/-- The return. -/
def Ret [Host] (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post sh C m st.data

theorem exit_cs [Labels] {m d : MachineData} (hpre : Pre sh C m) (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8)
    {B : Bnd} (hB : B.2.1 ≤ sh.steps.length) (hat : At sh C m B d) {ret : BitVec 64} {S : SState}
    {st : MachineState} (hm : Match (Env.ofMachine d (R sh m) (fun _ => 0) ret) S st.data)
    (hex : exitOk sh S B.2.2 = true) : ∀ q, calleeSaved q = true → reg st.data q = reg m q := by
  obtain ⟨hpop, hk⟩ := exitOk_spec hex
  exact exit_saved hm (r := 1) rfl (frame_ok hpre hB hat.eff).1 hpop
    (fun p hp => ⟨by have := hsv p hp; omega, hat.saves p hp⟩) fun q hq hn => hat.keep q hq (hk q hq hn)

theorem ret_exit [Host] {m d : MachineData} (hpre : Pre sh C m) (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8)
    {B : Bnd} (hB : B.2.1 ≤ sh.steps.length) (hat : At sh C m B d) {ret : BitVec 64} {S : SState}
    {st : MachineState} (hm : Match (Env.ofMachine d (R sh m) (fun _ => 0) ret) S st.data)
    (hww : writesWithin S [(1, 0, 8)] = true) (hsp : S.reg .rsp = some (.ptr 1 ((sh.P + 16 : Nat) : Int)))
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 1 (sh.P + 8) 8).eval (Env.ofMachine d (R sh m) (fun _ => 0) ret)))
    (hex : exitOk sh S B.2.2 = true) (hd : blocks sh C m = done sh C m B.2.1) : Ret sh C m st := by
  refine ⟨exit_ret (r := 1) rfl (frame_ok hpre hB hat.eff).1 (by omega) ?_ hpc, exit_rsp hm rfl hsp ?_,
    hd ▸ eff_walk hpre hB hat hm hww, exit_cs hpre hsv hB hat hm hex⟩
  · rw [rsp_eq]; exact word_congr hat.ret
  · rw [show sh.P + 16 = sh.P + 8 + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc, rsp_eq]

/-- **A tail jump to `free`** on the last step's vector. -/
theorem tail_exit [Host] (hfree : Spec (Labels.label "free") FreePre FreePost) {m d : MachineData}
    (hpre : Pre sh C m) (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8) {B : Bnd}
    (hv1 : B.2.1 + 1 = sh.steps.length) {c p : Nat} (hst : stepAt sh B.2.1 = .vec c p) (hpo : p + 8 ≤ sh.sz)
    (hat : At sh C m B d) {ret : BitVec 64} {S : SState}
    {st : MachineState} (hm : Match (Env.ofMachine d (R sh m) (fun _ => 0) ret) S st.data)
    (hww : writesWithin S [(1, 0, 8)] = true) (hsp : S.reg .rsp = some (.ptr 1 ((sh.P + 8 : Nat) : Int)))
    (hpc : st.pc = Labels.label "free") (hdi : S.reg .rdi = some (.load 0 p 8)) (hc : wOf m c ≠ 0)
    (hex : exitOk sh S B.2.2 = true) : Eventually (step1 Host.exe) (Ret sh C m) st := by
  obtain ⟨d', pc⟩ := st
  simp only at hpc
  subst hpc
  have hv : B.2.1 < sh.steps.length := by omega
  obtain ⟨hF, hW⟩ := nat_of hpre
  have w0 := hpre.wNw; have hsp0 := hpre.sp
  unfold NoWrap at w0
  obtain ⟨e1, e2, e3⟩ := excl_walk hpre hsv
  obtain ⟨-, k2, -⟩ := fields_keep (walk_same hpre (Nat.le_of_lt hv) hat hm hww) e1 e2 e3 hat.saves hat.ret hat.self
  have he := eff_walk hpre (Nat.le_of_lt hv) hat hm hww
  have hcs := exit_cs hpre hsv (Nat.le_of_lt hv) hat hm hex
  have hsb : sblk sh C m B.2.1 = [(wOf m p, sz m (wOf m p))] := by unfold sblk; rw [hst]; exact vblk_ne hc
  have hdi' : reg d' .rdi = wOf m p :=
    (hm.regs .rdi _ hdi).trans (eval_simple (s := .load 0 p 8) (by simp [simple, hpo]) (self_mapped hpre hat) hat.self)
  have hsp' : rspOf d' = rspOf m := (hm.regs .rsp _ hsp).trans ((eval_ptr rfl (sh.P + 8)).trans (rsp_eq m))
  have hmem : (wOf m p, sz m (wOf m p)) ∈ sblk sh C m B.2.1 := by rw [hsb]; exact List.mem_singleton_self _
  obtain ⟨hp0, -, -, hnw, hg, hwp, -⟩ := own_step hpre hv hmem
  obtain ⟨hl', hmap'⟩ := blk_live hpre hv hmem he
  dsimp only at hl' hmap' hnw hg hwp
  rw [← hdi'] at hl' hmap' hnw hg hwp
  have hrW : rspOf d' = W sh m + BitVec.ofNat 64 (stack + (sh.D + sh.P + 8)) := by
    rw [hsp', ← rsp_eq, ← wF, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  obtain ⟨hpreF, hwin⟩ := freePre hpre (o := sh.D + sh.P + 8) (Nat.le_refl _) hrW
    (win_mapped hpre (Nat.le_of_lt hv) he) (by rw [hm.df]; exact hat.eff.2.2.2.2.trans hpre.df) hl' hmap' hnw hg hwp
  refine Eventually.bind (hfree d' hpreF) fun st3 ⟨hpc3, hsp3, hq⟩ => .done _ ⟨?_, ?_, ?_, ?_⟩
  · rw [hpc3]; unfold retOf; rw [hsp', loadInt_congr k2]
  · rw [hsp3, hsp']
  · have h0 : reg d' .rdi ≠ 0 := by rw [hdi']; exact hp0
    have hef := Eff.ofFree hq hl' h0
    rw [hwin, hdi', ← hsb] at hef
    unfold blocks
    rw [← hv1, done_succ]
    refine he.trans (hef.widen fun q hq => ?_) (hpre.wNw.mono (by omega))
      (fun b hb => clear_of (own_done hpre (Nat.le_of_lt hv) hb))
      fun b hb b2 hb2 => ⟨(dist_step hpre hv hb hb2).1, (own_step hpre hv hb2).2.2.2.1, (dist_step hpre hv hb hb2).2⟩
    rcases Nat.eq_zero_or_pos stack with hs0 | hpos
    · unfold InRange at hq; omega
    · exact hq.widen (by omega) (hpre.wNw.mono (by omega)) hpos
  · intro r hr
    have h0 : reg d' .rdi ≠ 0 := by rw [hdi']; exact hp0
    exact (hq.2 _ hl' h0).2.2.2.2.1 r hr |>.trans (hcs r hr)

theorem entry_at [Labels] {m d : MachineData} (hpre : Pre sh C m)
    (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8)
    {B : Bnd} (h0 : B.2.1 = 0) {S : SState} (hm : Match (Env.ofMachine m (R sh m) (fun _ => 0) 0) S d)
    (hwf : (Env.ofMachine m (R sh m) (fun _ => 0) 0).WF) (hreg : S.regions = [sh.sz, sh.P + 16])
    (hww : writesWithin S [(1, 8, sh.P + 8)] = true) (hsp : S.reg .rsp = some (.ptr 1 8))
    (hr : regsOk sh.sz S [] B.2.2 = true) (hsa : ∀ p ∈ sh.saves, loadSym S.mem 1 p.2 8 = .reg p.1) :
    At sh C m B d := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have s0 := hpre.sNw; have w0 := hpre.wNw; have sW := hpre.sW; have hsp0 := hpre.sp
  have hl := (rspOf m).isLt
  unfold NoWrap at s0 w0; unfold Apart at sW
  have hFn : NoWrap (F sh m) (sh.P + 16) := by rw [← wF]; exact hpre.wNw.shift (by omega) (by omega)
  have hs := hm.sameOutside_range hwf hww (r := 1) (sz := sh.P + 16) (lo := 8) (hi := sh.P + 8) rfl
    (hFn.mono (by omega)) (by simp)
  simp only [Nat.add_sub_cancel] at hs
  obtain ⟨r1, r2⟩ := regsOk_spec hr
  have hself : ∀ i < sh.sz, d.dmem.get? (selfOf m + BitVec.ofNat 64 i) = m.dmem.get? (selfOf m + BitVec.ofNat 64 i) :=
    fun i hi => hs _ (by range_omega)
  have hsm : Mapped d.dmem (selfOf m) sh.sz := fun i hi => by rw [hself i hi]; exact hpre.sMap i hi
  refine ⟨(hm.regs .rsp _ hsp).trans (eval_ptr rfl 8), fun p hp => ?_, fun p hp => (r1 p hp).2,
    fun q hq hn => (hm.regs q _ (r2 q hq hn).1), fun p hp => ?_, fun i hi => hs _ ?_, hself, ?_⟩
  · refine (hm.regs p.1 _ (r1 p hp).1).trans ?_
    cases hs' : p.2 with
    | load r o w =>
      have hsim := (r1 p hp).2
      rw [hs'] at hsim
      cases r with
      | zero =>
        have hw : w = 8 ∧ o + 8 ≤ sh.sz := by
          unfold simple at hsim
          split at hsim <;> simp_all
        obtain ⟨rfl, ho⟩ := hw
        show (Env.ofMachine m (R sh m) (fun _ => 0) 0).load 0 o 8 = _
        rw [load_eq (r := 0) rfl hpre.sMap ho]; rfl
      | succ r => simp [simple] at hsim
    | _ =>
      have hsim := (r1 p hp).2
      rw [hs'] at hsim
      rw [← hs']
      exact eval_simple (n := sh.sz) (hs' ▸ hsim) hpre.sMap (fun _ _ => rfl)
  · have := hsv p hp
    rw [hm.word hwf (r := 1) (sz := sh.P + 16) (by rw [hreg]; rfl) rfl (by omega), hsa p hp]
    rfl
  · range_omega
  · rw [h0, done_zero]
    refine Eff.none (hpre.wNw.mono (by omega)) (hpre.wG.mono (by omega) (Nat.le_refl _)) (hs.mono fun q h => ?_)
      (hm.kept hwf) hm.df
    rw [← wF, BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rcases Nat.eq_zero_or_pos sh.P with hp0 | hpos
    · unfold InRange at h; omega
    · exact h.widen (by omega) (hpre.wNw.mono (by omega)) hpos

theorem cap_of [Labels] {m d : MachineData} (hpre : Pre sh C m) {B : Bnd} (hat : At sh C m B d) {c : Nat}
    (hco : c + 8 ≤ sh.sz) {ret : BitVec 64} {bb : Bool} {cs : List (SBool × Bool)}
    (hcd : CondsOk (Env.ofMachine d (R sh m) (fun _ => 0) ret) cs) (hcs : cs = [(zeroAt c, bb)]) :
    (bb = true ↔ wOf m c = 0) := by
  subst hcs
  exact zero_iff hpre hat hco hcd.1


/-- **The contract**: placed anywhere, a code whose walks pass the check frees every block, each callee's by its
contract (`free` and the callees' contracts as hypotheses). -/
theorem spec [Host] {c : List Directive} {jt : List (Nat × Nat)} {k : Nat} {bs : List Bnd} (hp : Placed c k)
    (hok : allOk sh c jt bs = true) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hC : ∀ v < sh.steps.length, ∀ l as, stepAt sh v = .call l as →
      Spec (Labels.label l) (C v).Q (CPost (C v).K (C v).blk) ∧ (C v).K ≤ stack + sh.D ∧
        ∀ r ∈ (C v).args, r ∈ as.map Prod.fst) :
    Spec (Host.addrOf k) (Pre sh C) (Post sh C) := by
  intro m hpre
  obtain ⟨hoff, hlen, ⟨lf0, hrun0, he0⟩, hbs⟩ := allOk_spec hok
  obtain ⟨hvo, hsv⟩ := offOk_spec hoff
  have main : ∀ n b, bs.length - b = n → b < bs.length → (bget bs b).2.1 ≤ sh.steps.length → ∀ st : MachineState,
      st.pc = Host.addrOf (k + (bget bs b).1) → At sh C m (bget bs b) st.data →
      Eventually (step1 Host.exe) (Ret sh C m) st := by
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
      have hww := (leaf_base hlok).2
      have next : ∀ i, b < i → i < bs.length → (bget bs i).2.1 ≤ sh.steps.length → ∀ st2 : MachineState,
          st2.pc = Host.addrOf (k + (bget bs i).1) → At sh C m (bget bs i) st2.data →
          Eventually (step1 Host.exe) (Ret sh C m) st2 :=
        fun i hbi hil hv2 st2 hpc2 hat2 => ih (bs.length - i) (by omega) i rfl hil hv2 st2 hpc2 hat2
      cases hstp : stepAt sh (bget bs b).2.1 with
      | vec c p =>
        cases hs : lf.stop with
        | «at» j =>
          obtain ⟨hsp, hcase⟩ := leaf_at_vec hlok hstp hs
          rw [hs] at hst
          rcases hcase with ⟨hcd', hvlt, ht⟩ | ⟨-, ht⟩
          · obtain ⟨i, hbi, hil, hij, hiv, hri, -⟩ := tgtOk_spec ht
            have hz := (cap_of hpre hat (hvo _ hvlt c p hstp).1 hcd hcd').mp rfl
            refine next i hbi hil (by omega) st' (by rw [hij]; exact hst)
              (at_cut hpre hsv hvl hat hm' hww hsp hri ?_)
            rw [hiv, done_succ]; simp only [sblk, hstp, vblk_zero hz, List.append_nil]
          · obtain ⟨i, hbi, hil, hij, hiv, hri, -⟩ := tgtOk_spec ht
            exact next i hbi hil (by rw [hiv]; exact hvl) st' (by rw [hij]; exact hst)
              (at_cut hpre hsv hvl hat hm' hww hsp hri (by rw [hiv]))
        | call l i =>
          obtain ⟨hi', hvlt, hsp, ht, hl', hcd', hdi⟩ := leaf_call_vec hlok hstp hs
          obtain ⟨i', hbi, hil, hij, hiv, hri, hcs⟩ := tgtOk_spec ht
          have hc : wOf m c ≠ 0 := fun h =>
            absurd ((cap_of hpre hat (hvo _ hvlt c p hstp).1 hcd hcd').mpr h) (by decide)
          rw [hs, hl', hi'] at hst
          exact at_free hfree hpre hsv hvlt hstp (hvo _ hvlt c p hstp).2 hat hm' hst hww hsp hdi hc hiv hri
            (hcs rfl) fun st2 hpc2 hat2 => next i' hbi hil (by omega) st2 (by rw [hij, hi']; exact hpc2) hat2
        | ret a =>
          obtain ⟨ha, hsp, hex, hcase⟩ := leaf_ret_vec hlok hstp hs
          rw [hs, ha] at hst
          refine .done _ (ret_exit hpre hsv hvl hat hm' hww hsp hst hex ?_)
          rcases hcase with ⟨-, hv⟩ | ⟨hcd', hv⟩
          · unfold blocks; rw [hv]
          · have hz := (cap_of hpre hat (hvo _ (by omega) c p hstp).1 hcd hcd').mp rfl
            unfold blocks; rw [← hv, done_succ]; simp only [sblk, hstp, vblk_zero hz, List.append_nil]
        | out l =>
          obtain ⟨hl', hv, hsp, hex, hcd', hdi⟩ := leaf_out_vec hlok hstp hs
          rw [hs, hl'] at hst
          have hc : wOf m c ≠ 0 := fun h =>
            absurd ((cap_of hpre hat (hvo _ (by omega) c p hstp).1 hcd hcd').mpr h) (by decide)
          exact tail_exit hfree hpre hsv hv hstp (hvo _ (by omega) c p hstp).2 hat hm' hww hsp hst hdi hc hex
        | stuck i => exact (leaf_stuck hlok hs).elim
      | call l' as =>
        cases hs : lf.stop with
        | «at» j =>
          obtain ⟨hsp, -, ht⟩ := leaf_at_call hlok hstp hs
          rw [hs] at hst
          obtain ⟨i, hbi, hil, hij, hiv, hri, -⟩ := tgtOk_spec ht
          exact next i hbi hil (by rw [hiv]; exact hvl) st' (by rw [hij]; exact hst)
            (at_cut hpre hsv hvl hat hm' hww hsp hri (by rw [hiv]))
        | call l i =>
          obtain ⟨hi', hvlt, hsp, ht, hl', -, hao⟩ := leaf_call_call hlok hstp hs
          obtain ⟨i', hbi, hil, hij, hiv, hri, hcs⟩ := tgtOk_spec ht
          obtain ⟨hsc, hK, hargs⟩ := hC _ hvlt l' as hstp
          rw [hs, hl', hi'] at hst
          exact at_callee hpre hsv hvlt hstp hsc hK hargs hat hm' hst hww hsp hao hiv hri (hcs rfl)
            fun st2 hpc2 hat2 => next i' hbi hil (by omega) st2 (by rw [hij, hi']; exact hpc2) hat2
        | ret a =>
          obtain ⟨ha, hsp, hex, -, hv⟩ := leaf_ret_call hlok hstp hs
          rw [hs, ha] at hst
          exact .done _ (ret_exit hpre hsv hvl hat hm' hww hsp hst hex (by unfold blocks; rw [hv]))
        | out l => exact (leaf_out_call hlok hstp hs).elim
        | stuck i => exact (leaf_stuck hlok hs).elim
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

end

end X86.Pilot.DropCallSeq
