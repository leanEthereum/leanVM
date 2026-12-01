module

public import X86.Pilot.GrowKit
public import X86.Pilot.Realloc
public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Spec.CallStep
public import X86.Code.F.Finish_grow_db4c5be0
public import X86.Code.F.Finish_grow_e8932da2
public meta import X86.Code.F.Finish_grow_db4c5be0
public meta import X86.Code.F.Finish_grow_e8932da2
public meta import X86.Sym

/-!
# Pilot: `RawVecInner::finish_grow`, the generic copy

`finish_grow(out, cap, ptr, new_cap, align, elem_size)` writes `Result<NonNull<[u8]>, TryReserveError>` to `out`: the
new layout `new_cap * elem_size` bytes at `align` invalid (the product overflows or passes `isize::MAX - (align - 1)`)
gives `Err(CapacityOverflow)` (tag 1, then 0); else `__rust_realloc(ptr, cap * elem_size, align, size)` when `cap` is
nonzero, `__rust_alloc(size, align)` otherwise, and `Ok` with the block and its size, or `Err(AllocError)` with the
layout when the allocator returns null. Two copies in the binary (`lean_xmss`'s and `verifier`'s) have the same code
up to their labels: one proof (`spec`) over any code whose walks are the reference copy's.

The walks: from the entry to the two calls (cut before each, as each call pushes its own return address), each call,
and back from either call (the same walk). The frame (region 1, from 48 below RSP): the callees' return slot, five
pushes, the return address; the callees' stacks lie below it in the window `W`.
-/

namespace X86.Pilot.FinishGrow

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GrowKit

@[expose] public section

/-- The reference copy. -/
abbrev rc := X86.Code.F.Finish_grow_db4c5be0.code
abbrev rj := X86.Code.F.Finish_grow_db4c5be0.jumps

/-- `out` (region 0) and the frame (region 1). -/
def SA : SState := init [24, 56] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 48)]
/-- Before a call, the pushes done. -/
def SC : SState := init [24, 56] [(.rsp, .ptr 1 8)]
/-- Back from a call. -/
def SB : SState := init [24, 56] [(.rbx, .ptr 0 0), (.r12, .lit 1), (.rsp, .ptr 1 8)]

sym_walk wA := run rc rj [30, 37] 0 SA
sym_walk wC := run rc rj [] 30 SC
sym_walk wD := run rc rj [] 37 SC
sym_walk wB := run rc rj [] 38 SB

/-- The new size, `elem_size * new_cap` wrapped. -/
def mulS : Sym := .bin .mul .W64 (.reg .r9) (.reg .rcx)
/-- `isize::MAX + 1 - align`. -/
def limS : Sym := .bin .sub .W64 (.lit 9223372036854775808) (.reg .r8)
/-- The size above the limit, unsigned. -/
def gtC : SBool := .and (.not (.cmp .ult .W64 mulS limS)) (.not (.cmp .eq .W64 mulS limS))
/-- Neither flag set: the layout valid. -/
def okC : SBool := .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 limS (.ite gtC (.lit 1) (.lit 0)))
  (.bin .merge .W8 mulS (.ite (.cmp .mulC .W64 (.reg .r9) (.reg .rcx)) (.lit 1) (.lit 0)))) (.lit 0)

def pops : List (Reg64 × Nat) := [(.rbx, 16), (.r12, 24), (.r14, 32), (.r15, 40)]
def regs10 : List Reg64 := [.rdi, .rsi, .rdx, .rcx, .rbx, .rbp, .r12, .r13, .r14, .r15]

/-- At a call's cut: the pushes, the callee-saved registers' new values. -/
def cutOk (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 1 8) && S.reg .rbx == some (.ptr 0 0) && S.reg .r12 == some (.lit 1) &&
    S.reg .r14 == some mulS && S.reg .r15 == some (.reg .r8) && S.reg .rbp == some (.reg .rbp) &&
    S.reg .r13 == some (.reg .r13) && loadSym S.mem 1 16 8 == .reg .rbx && loadSym S.mem 1 24 8 == .reg .r12 &&
    loadSym S.mem 1 32 8 == .reg .r14 && loadSym S.mem 1 40 8 == .reg .r15 && writesWithin S [(1, 8, 48)] &&
    S.regions == [24, 56]

theorem wA_ok : (cutOk wA.S1 && wA.S1.reg .rdi == some mulS && wA.S1.reg .rsi == some (.reg .r8) &&
    cutOk wA.S2 && wA.S2.reg .rdi == some (.reg .rdx) &&
    wA.S2.reg .rsi == some (.bin .mul .W64 (.reg .rsi) (.reg .r9)) &&
    wA.S2.reg .rdx == some (.reg .r8) && wA.S2.reg .rcx == some mulS &&
    wA.S3.reg .rsp == some (.ptr 1 56) && csOk wA.S3 && loadSym wA.S3.mem 0 0 8 == .lit 1 &&
    loadSym wA.S3.mem 0 8 8 == .lit 0 && writesWithin wA.S3 [(0, 0, 16), (1, 8, 48)] && wA.S3.regions == [24, 56]) =
    true := by decide +kernel

/-- A call: the return address pushed, nothing else. -/
def callOk (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 1 0) && regs10.all (fun q => S.reg q == some (.reg q)) && writesWithin S [(1, 0, 8)] &&
    S.regions == [24, 56]

theorem wC_ok : callOk wC.S0 = true := by decide +kernel
theorem wD_ok : callOk wD.S0 = true := by decide +kernel

/-- Back: the result written, the pushes popped. -/
def backOk (S : SState) (tag : Nat) (v : Sym) : Bool :=
  S.reg .rsp == some (.ptr 1 56) && popsOk S 1 pops && loadSym S.mem 0 0 8 == .lit tag && loadSym S.mem 0 8 8 == v &&
    loadSym S.mem 0 16 8 == .reg .r14 && writesWithin S [(0, 0, 24)] && S.regions == [24, 56]

theorem wB_ok : (backOk wB.S0 0 (.reg .rax) && backOk wB.S1 1 (.reg .r15)) = true := by decide +kernel

theorem b31 : run rc rj [] 31 SB = run rc rj [] 38 SB := by decide +kernel

/-! The other copy's walks. -/

theorem a6 : run X86.Code.F.Finish_grow_e8932da2.code X86.Code.F.Finish_grow_e8932da2.jumps [30, 37] 0 SA =
    run rc rj [30, 37] 0 SA := by
  decide +kernel
theorem c6 : run X86.Code.F.Finish_grow_e8932da2.code X86.Code.F.Finish_grow_e8932da2.jumps [] 30 SC = run rc rj [] 30 SC := by
  decide +kernel
theorem d6 : run X86.Code.F.Finish_grow_e8932da2.code X86.Code.F.Finish_grow_e8932da2.jumps [] 37 SC = run rc rj [] 37 SC := by
  decide +kernel
theorem b6 : run X86.Code.F.Finish_grow_e8932da2.code X86.Code.F.Finish_grow_e8932da2.jumps [] 38 SB = run rc rj [] 38 SB := by
  decide +kernel
theorem b6' : run X86.Code.F.Finish_grow_e8932da2.code X86.Code.F.Finish_grow_e8932da2.jumps [] 31 SB = run rc rj [] 38 SB := by
  decide +kernel

/-! ## Arithmetic -/

theorem flags2 (x y : BitVec 64) (u v : Bool) :
    CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 x (if u then BitVec.ofNat 64 1 else
      BitVec.ofNat 64 0)) (BinOp.apply .merge .W8 y (if v then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0) = !(u || v) := by
  cases u <;> cases v <;> simp only [CmpOp.apply, BinOp.apply, Gf2.low8_replaceLow] <;> decide

theorem mulC_iff (x y : BitVec 64) : CmpOp.apply .mulC .W64 x y = decide (2 ^ 64 ≤ x.toNat * y.toNat) := by
  simp only [CmpOp.apply, low_W64, BitVec.unsigned, BitVec.toNat_mul]
  rw [← Int.natCast_mul]
  generalize x.toNat * y.toNat = P
  rcases Nat.lt_or_ge P (2 ^ 64) with h | h
  · rw [Nat.mod_eq_of_lt h]; simp; omega
  · simp [h]; omega

theorem gt_iff (x y : BitVec 64) : (!(x.ult y) && !(x == y)) = decide (y.toNat < x.toNat) := by
  rcases Nat.lt_or_ge y.toNat x.toNat with h | h
  · have h1 : x.ult y = false := by simp [BitVec.ult]; omega
    have h2 : (x == y) = false := by simp; intro e; subst e; omega
    simp [h1, h2, h]
  · simp only [show ¬ y.toNat < x.toNat by omega, decide_false]
    rcases Nat.lt_or_ge x.toNat y.toNat with h' | h'
    · have : x.ult y = true := by simp [BitVec.ult]; omega
      simp [this]
    · have : x = y := BitVec.eq_of_toNat_eq (by omega)
      simp [this]

theorem okC_eval [Labels] (E : Env) : okC.eval E = !(decide ((limS.eval E).toNat < (mulS.eval E).toNat) ||
    decide (2 ^ 64 ≤ (E.regs .r9).toNat * (E.regs .rcx).toNat)) := by
  have e : gtC.eval E = decide ((limS.eval E).toNat < (mulS.eval E).toNat) := by
    simp only [gtC, SBool.eval, CmpOp.apply, low_W64]; exact gt_iff _ _
  have e0 : okC.eval E = CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 (limS.eval E)
      (if gtC.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BinOp.apply .merge .W8 (mulS.eval E)
      (if CmpOp.apply .mulC .W64 (E.regs .r9) (E.regs .rcx) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0) := rfl
  rw [e0, flags2, e, mulC_iff]

/-- A power of two below `2 ^ 64` is at most `2 ^ 63`. -/
theorem pow2_le {a : Nat} (ha : a = 2 ^ a.log2) (hl : a < 2 ^ 64) : 1 ≤ a ∧ a ≤ 2 ^ 63 := by
  obtain ⟨k, hk⟩ : ∃ k, a = 2 ^ k := ⟨_, ha⟩
  subst hk
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hl
  exact ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by decide) (by omega)⟩

/-- RAX tested nonzero. -/
def raxC : SBool := .not (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0))

theorem raxC_eval [Labels] (E : Env) : raxC.eval E = true ↔ E.regs .rax ≠ 0 := by
  show (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .rax) (E.regs .rax)) (BitVec.ofNat 64 0))) = true ↔ _
  by_cases hx : E.regs .rax = 0 <;> simp [CmpOp.apply, BinOp.apply, hx]

/-! ## The contract -/

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def capOf (m : MachineData) : Nat := (reg m .rsi).toNat
def ptrOf (m : MachineData) : BitVec 64 := reg m .rdx
def ncOf (m : MachineData) : Nat := (reg m .rcx).toNat
def alignOf (m : MachineData) : Nat := (reg m .r8).toNat
def elemOf (m : MachineData) : Nat := (reg m .r9).toNat
/-- The new size. -/
def nsz (m : MachineData) : Nat := elemOf m * ncOf m
/-- The old block's size, zero for none. -/
def osz (m : MachineData) : Nat := if capOf m = 0 then 0 else capOf m * elemOf m
/-- The new layout valid: its size at most `isize::MAX - (align - 1)`. -/
def fits (m : MachineData) : Prop := nsz m ≤ 2 ^ 63 - alignOf m
/-- The frame: the callees' return slot, five pushes, the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48

theorem fits_arith {a P : Nat} (ha : 1 ≤ a ∧ a ≤ 2 ^ 63) :
    (!(decide (2 ^ 63 - a < P % 2 ^ 64) || decide (2 ^ 64 ≤ P))) = true ↔ P ≤ 2 ^ 63 - a := by
  have e : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have e' : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
  rw [e, e'] at *
  simp only [Bool.not_or, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  rcases Nat.lt_or_ge P 18446744073709551616 with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · omega

theorem lim_toNat {x : BitVec 64} (h : x.toNat ≤ 2 ^ 63) :
    (BitVec.ofNat 64 9223372036854775808 - x).toNat = 2 ^ 63 - x.toNat := by
  have e : (BitVec.ofNat 64 9223372036854775808).toNat = 9223372036854775808 := rfl
  have e' : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
  rw [BitVec.toNat_sub, e, e']
  rw [e'] at h
  omega

theorem ok_eval [Labels] {m : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hal : 1 ≤ alignOf m ∧ alignOf m ≤ 2 ^ 63) : okC.eval (Env.ofMachine m R vars ret) = true ↔ fits m := by
  rw [okC_eval]
  have hl : (limS.eval (Env.ofMachine m R vars ret)).toNat = 2 ^ 63 - alignOf m := by
    show (BinOp.apply .sub .W64 (BitVec.ofNat 64 9223372036854775808) (reg m .r8)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    exact lim_toNat hal.2
  have hm : (mulS.eval (Env.ofMachine m R vars ret)).toNat = (elemOf m * ncOf m) % 2 ^ 64 := by
    show (BinOp.apply .mul .W64 (reg m .r9) (reg m .rcx)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, elemOf, ncOf]
  rw [hl, hm, Env.ofMachine_regs, Env.ofMachine_regs]
  exact fits_arith hal

section
variable [AllocModel]

/-- The window: the callees' stacks, the frame, the return address; `stack + 136` bytes below RSP. -/
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 136)

/-- The precondition: `align` a power of two, `elem_size` and `new_cap` nonzero (the callers', the link-time optimizer
dropping the checks); `out`'s 24 bytes and the window (with the return address) data memory, not wrapping, apart from
each other and the registry; the old block, when `cap` is nonzero, live with `cap * elem_size` bytes, data memory,
apart from the registry, the window and `out`; the stack aligned and DF clear, as at a call. -/
structure Pre (m : MachineData) : Prop where
  al2 : alignOf m = 2 ^ (alignOf m).log2
  e0 : elemOf m ≠ 0
  c0 : ncOf m ≠ 0
  sp : stack + 136 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W m) (stack + 144)
  wNw : NoWrap (W m) (stack + 144)
  wG : Apart (W m) (stack + 144) base size
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oG : Apart (outOf m) 24 base size
  oW : Apart (outOf m) 24 (W m) (stack + 144)
  own : capOf m ≠ 0 → ptrOf m ≠ 0 ∧ live m.dmem (ptrOf m) = some (capOf m * elemOf m) ∧
    Mapped m.dmem (ptrOf m) (capOf m * elemOf m) ∧ NoWrap (ptrOf m) (capOf m * elemOf m) ∧
    Apart (ptrOf m) (capOf m * elemOf m) base size ∧ Apart (ptrOf m) (capOf m * elemOf m) (W m) (stack + 144) ∧
    Apart (ptrOf m) (capOf m * elemOf m) (outOf m) 24
  df : m.df = false

/-- The postcondition: an invalid layout gives `Err(CapacityOverflow)`; else the size at 16 and either
`Err(AllocError)` with `align` and nothing allocated, or `Ok` with the old block moved to the pointer at 8 (`Moved`);
every byte outside `out`, the blocks, the registry and the window as it was; the callee-saved registers kept, every
data byte outside the old block still data memory. -/
def Post (m m' : MachineData) : Prop :=
  (¬fits m → word m'.dmem (outOf m) = 1 ∧ word m'.dmem (outOf m + BitVec.ofNat 64 8) = 0 ∧ Same m.dmem m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 16 q ∨ InRange (W m) (stack + 136) q)) ∧
  (fits m → word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nsz m) ∧
    ((word m'.dmem (outOf m) = 1 ∧ word m'.dmem (outOf m + BitVec.ofNat 64 8) = reg m .r8 ∧ Same m.dmem m'.dmem ∧
      SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange base size q ∨
        InRange (W m) (stack + 136) q)) ∨
     (word m'.dmem (outOf m) = 0 ∧
      Moved m.dmem m'.dmem (ptrOf m) (osz m) (word m'.dmem (outOf m + BitVec.ofNat 64 8)) (nsz m) (alignOf m) ∧
      SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (ptrOf m) (osz m) q ∨
        InRange (word m'.dmem (outOf m + BitVec.ofNat 64 8)) (nsz m) q ∨ InRange base size q ∨
        InRange (W m) (stack + 136) q)))) ∧
  SavedOut m m' (InRange (ptrOf m) (osz m))

omit [AllocModel] in
theorem f56 (m : MachineData) : F m + BitVec.ofNat 64 56 = rspOf m + 8#64 := by
  unfold F
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [AllocModel] in
theorem f48 (m : MachineData) : F m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

theorem geo {m : MachineData} (hpre : Pre m) :
    (W m).toNat = (rspOf m).toNat - (stack + 136) ∧ (F m).toNat = (rspOf m).toNat - 48 ∧
      (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have h := hpre.sp
  have hw := hpre.wNw
  unfold NoWrap at hw
  have e : (W m).toNat = (rspOf m).toNat - (stack + 136) := by
    unfold W; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := (rspOf m).isLt; omega
  refine ⟨e, ?_, by omega⟩
  unfold F; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := (rspOf m).isLt; omega

/-! ## Back from a call -/

/-- Back from a call: the frame's words and the result's registers. -/
structure AtB (m d : MachineData) : Prop where
  sp : rspOf d = F m + BitVec.ofNat 64 8
  bx : reg d .rbx = outOf m
  r12 : reg d .r12 = BitVec.ofNat 64 1
  bp : reg d .rbp = reg m .rbp
  r13 : reg d .r13 = reg m .r13
  wds : ∀ p ∈ pops, word d.dmem (F m + BitVec.ofNat 64 p.2) = reg m p.1
  ret : word d.dmem (F m + BitVec.ofNat 64 48) = word m.dmem (rspOf m)
  fMap : Mapped d.dmem (F m) 56
  fNw : NoWrap (F m) 56
  oMap : Mapped d.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oF : Apart (outOf m) 24 (F m) 56

/-- The return, from `d` back from a call: the result written from RAX, R14 and R15. -/
def Back (m d : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ (∀ r, calleeSaved r = true → reg st.data r = reg m r) ∧
    st.data.df = d.df ∧ SameOutside d.dmem st.data.dmem (InRange (outOf m) 24) ∧ Kept d.dmem st.data.dmem ∧
    word st.data.dmem (outOf m + BitVec.ofNat 64 16) = reg d .r14 ∧
    (reg d .rax ≠ 0 → word st.data.dmem (outOf m) = 0 ∧
      word st.data.dmem (outOf m + BitVec.ofNat 64 8) = reg d .rax) ∧
    (reg d .rax = 0 → word st.data.dmem (outOf m) = 1 ∧
      word st.data.dmem (outOf m + BitVec.ofNat 64 8) = reg d .r15)

omit [AllocModel] in
theorem backOk_spec {S : SState} {tag : Nat} {v : Sym} (h : backOk S tag v = true) :
    S.reg .rsp = some (.ptr 1 56) ∧ popsOk S 1 pops = true ∧ loadSym S.mem 0 0 8 = .lit tag ∧
      loadSym S.mem 0 8 8 = v ∧ loadSym S.mem 0 16 8 = .reg .r14 ∧ writesWithin S [(0, 0, 24)] = true ∧
      S.regions = [24, 56] := by
  simp only [backOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

omit [AllocModel] in
/-- A leaf of the walk back. -/
theorem leafB [XHostV] {m : MachineData} {st st' : MachineState} (h : AtB m st.data) {S : SState} {tag : Nat} {v : Sym}
    (hok : backOk S tag v = true)
    (hm : Match (Env.ofMachine st.data [(outOf m, 24), (F m, 56)] (fun _ => 0) 0) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.load 1 48 8).eval
      (Env.ofMachine st.data [(outOf m, 24), (F m, 56)] (fun _ => 0) 0))) :
    st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg m r) ∧
      st'.data.df = st.data.df ∧ SameOutside st.data.dmem st'.data.dmem (InRange (outOf m) 24) ∧
      Kept st.data.dmem st'.data.dmem ∧ word st'.data.dmem (outOf m + BitVec.ofNat 64 16) = reg st.data .r14 ∧
      word st'.data.dmem (outOf m) = BitVec.ofNat 64 tag ∧
      word st'.data.dmem (outOf m + BitVec.ofNat 64 8) = v.eval
        (Env.ofMachine st.data [(outOf m, 24), (F m, 56)] (fun _ => 0) 0) := by
  have hwf : (Env.ofMachine st.data [(outOf m, 24), (F m, 56)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨h.oMap, h.oNw⟩, ⟨h.fMap, h.fNw⟩, trivial⟩ (by simp [h.oF])
  obtain ⟨hsp, hpops, h0, h8, h16, hww, hr⟩ := backOk_spec hok
  have hw : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 o 8).eval (Env.ofMachine st.data [(outOf m, 24), (F m, 56)] (fun _ => 0) 0) :=
    fun o ho => hm.word hwf (r := 0) (sz := 24) (by rw [hr]; rfl) rfl ho
  refine ⟨exit_ret (r := 1) (o := 48) rfl h.fMap (by decide) h.ret hpc, exit_rsp hm (r := 1) (k := 56) rfl hsp (f56 m),
    exit_saved hm (r := 1) rfl h.fMap hpops (fun p hp => ⟨?_, h.wds p hp⟩) ?_, hm.df, ?_, hm.kept hwf, ?_, ?_, ?_⟩
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  · intro q hq hn
    have hq' : q = .rbp ∨ q = .r13 ∨ q ∈ pops.map Prod.fst := by cases q <;> simp_all [calleeSaved, pops]
    rcases hq' with rfl | rfl | h'
    · exact h.bp
    · exact h.r13
    · exact (hn h').elim
  · have e := hm.sameOutside_range hwf hww (r := 0) (sz := 24) (lo := 0) (hi := 24) rfl h.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at e
    exact e
  · rw [hw 16 (by decide), h16]; rfl
  · have e := hw 0 (by decide)
    simp only [BitVec.add_zero] at e
    rw [e, h0]; rfl
  · rw [hw 8 (by decide), h8]

omit [AllocModel] in
/-- **The walk back**, from either call. -/
theorem fromB [XHostV] {c : List Directive} {jt : List (Nat × Nat)} {k i : Nat} (hp : Placed c k)
    (hB : run c jt [] i SB = run rc rj [] 38 SB) {m : MachineData} {st : MachineState} (h : AtB m st.data)
    (hpc : st.pc = Host.addrOf (k + i)) : Eventually (stepX) (Back m st.data) st := by
  have hwf : (Env.ofMachine st.data [(outOf m, 24), (F m, 56)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨h.oMap, h.oNw⟩, ⟨h.fMap, h.fNw⟩, trivial⟩ (by simp [h.oF])
  have hm : Match (Env.ofMachine st.data [(outOf m, 24), (F m, 56)] (fun _ => 0) 0) SB st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.bx.trans (ptr0 rfl).symm, h.r12, h.sp.trans (eval_ptr rfl 8).symm,
      trivial⟩ trivial trivial trivial
  have hok := wB_ok
  simp only [Bool.and_eq_true] at hok
  refine walk_then hp (hB.trans wB) hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, trivial⟩
  · have hc1 : raxC.eval (Env.ofMachine st.data [(outOf m, 24), (F m, 56)] (fun _ => 0) 0) = true := hc.1
    have hax : reg st.data .rax ≠ 0 := (raxC_eval _).mp hc1
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := leafB h hok.1 hm' hpc'
    exact ⟨a1, a2, a3, a4, a5, a6, a7, fun _ => ⟨a8, a9⟩, fun h0 => absurd h0 hax⟩
  · have hc1 : raxC.eval (Env.ofMachine st.data [(outOf m, 24), (F m, 56)] (fun _ => 0) 0) = false := hc.1
    have hax : reg st.data .rax = 0 := by
      by_cases h0 : reg st.data .rax = 0
      · exact h0
      · have hne := h0
        rw [(raxC_eval _).mpr hne] at hc1
        exact absurd hc1 (by decide)
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := leafB h hok.2 hm' hpc'
    exact ⟨a1, a2, a3, a4, a5, a6, a7, fun h0 => absurd hax h0, fun _ => ⟨a8, a9⟩⟩

/-! ## After a call -/

/-- What either allocator call did, from `d1` to `d2`: null with the registry kept and nothing freed, or the old block
moved; its other writes in the registry and the window below the frame. -/
def Outcome (m d1 d2 : MachineData) : Prop :=
  (reg d2 .rax = 0 → Same d1.dmem d2.dmem ∧
    SameOutside d1.dmem d2.dmem (fun q => InRange base size q ∨ InRange (W m) (stack + 88) q) ∧
    Kept d1.dmem d2.dmem) ∧
  (reg d2 .rax ≠ 0 → Moved d1.dmem d2.dmem (ptrOf m) (osz m) (reg d2 .rax) (nsz m) (alignOf m) ∧
    SameOutside d1.dmem d2.dmem (fun q => InRange (ptrOf m) (osz m) q ∨ InRange (reg d2 .rax) (nsz m) q ∨
      InRange base size q ∨ InRange (W m) (stack + 88) q) ∧
    (∀ q, ¬InRange (ptrOf m) (osz m) q → (d1.dmem.get? q).isSome → (d2.dmem.get? q).isSome))

/-- At a callee's entry: the walks' registers and pushes, their writes in the frame. -/
structure AtCall (m d : MachineData) : Prop where
  sp : rspOf d = F m
  bx : reg d .rbx = outOf m
  r12 : reg d .r12 = BitVec.ofNat 64 1
  r14 : reg d .r14 = BitVec.ofNat 64 (nsz m)
  r15 : reg d .r15 = reg m .r8
  bp : reg d .rbp = reg m .rbp
  r13 : reg d .r13 = reg m .r13
  wds : ∀ p ∈ pops, word d.dmem (F m + BitVec.ofNat 64 p.2) = reg m p.1
  fr : SameOutside m.dmem d.dmem (InRange (F m) 48)
  kept : Kept m.dmem d.dmem
  df : d.df = m.df

/-- The old block misses the window, `out` and the registry. -/
theorem not_old {m : MachineData} (hpre : Pre m) {q : BitVec 64}
    (hq : InRange (W m) (stack + 144) q ∨ InRange (outOf m) 24 q ∨ InRange base size q) :
    ¬InRange (ptrOf m) (osz m) q := by
  unfold osz
  split
  · exact Nat.not_lt_zero _
  · rename_i hc
    obtain ⟨-, -, -, hnw, hg, hw, ho⟩ := hpre.own hc
    have w0 := hpre.wNw; have o0 := hpre.oNw; have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap Apart at *
    rcases hq with h | h | h <;> revert h <;> range_omega

/-- A byte of the frame's top or `out`. -/
def Top (m : MachineData) (q : BitVec 64) : Prop := InRange (F m + BitVec.ofNat 64 8) 48 q ∨ InRange (outOf m) 24 q

theorem top_win {m : MachineData} (hpre : Pre m) {q : BitVec 64} (hq : Top m q) :
    InRange (W m) (stack + 144) q ∨ InRange (outOf m) 24 q := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  rcases hq with h | h
  · left
    have w0 := hpre.wNw
    unfold NoWrap at w0
    revert h; range_omega
  · exact .inr h

theorem top_mapped {m : MachineData} (hpre : Pre m) {q : BitVec 64} (hq : Top m q) : (m.dmem.get? q).isSome := by
  rcases top_win hpre hq with h | h
  · have w0 := hpre.wNw
    unfold NoWrap at w0
    rw [inRange_iff w0] at h
    have := hpre.wMap (q.toNat - (W m).toNat) (by omega)
    rwa [show W m + BitVec.ofNat 64 (q.toNat - (W m).toNat) = q from by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
  · have o0 := hpre.oNw
    unfold NoWrap at o0
    rw [inRange_iff o0] at h
    have := hpre.oMap (q.toNat - (outOf m).toNat) (by omega)
    rwa [show outOf m + BitVec.ofNat 64 (q.toNat - (outOf m).toNat) = q from by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this

/-- The top misses the registry and the window below the frame. -/
theorem top_out {m : MachineData} (hpre : Pre m) {q : BitVec 64} (hq : Top m q) :
    ¬InRange base size q ∧ ¬InRange (W m) (stack + 88) q := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  have w0 := hpre.wNw; have o0 := hpre.oNw; have b0 := base_nw (self := ‹AllocModel›)
  have g := hpre.wG; have og := hpre.oG; have ow := hpre.oW
  unfold NoWrap Apart at *
  rcases hq with h | h <;> revert h <;> range_omega

/-- **The top survives either call.** -/
theorem top_keep {m d1 d2 : MachineData} (hpre : Pre m) (hA : AtCall m d1) (ho : Outcome m d1 d2) {q : BitVec 64}
    (hq : Top m q) : d2.dmem.get? q = d1.dmem.get? q ∧ (d2.dmem.get? q).isSome := by
  have hs1 : (d1.dmem.get? q).isSome := hA.kept _ (top_mapped hpre hq)
  obtain ⟨hb, hw⟩ := top_out hpre hq
  have hold : ¬InRange (ptrOf m) (osz m) q := not_old hpre ((top_win hpre hq).elim .inl (.inr ∘ .inl))
  by_cases h0 : reg d2 .rax = 0
  · obtain ⟨-, hf, hk⟩ := ho.1 h0
    exact ⟨hf q (fun h => h.elim hb hw), hk _ hs1⟩
  · obtain ⟨hmv, hf, hk⟩ := ho.2 h0
    have hn := hmv.not_new hs1 hold
    exact ⟨hf q (fun h => h.elim hold fun h => h.elim hn fun h => h.elim hb hw), hk _ hold hs1⟩

theorem atB_of {m d1 d2 : MachineData} (hpre : Pre m) (hA : AtCall m d1) (ho : Outcome m d1 d2)
    (hcs : ∀ r, calleeSaved r = true → reg d2 r = reg d1 r) (hsp : rspOf d2 = rspOf d1 + 8#64) : AtB m d2 := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  have w0 := hpre.wNw; have ow := hpre.oW
  unfold NoWrap at w0
  unfold Apart at ow
  have hFn : NoWrap (F m) 56 := by unfold NoWrap; omega
  have hk := fun q hq => top_keep hpre hA ho (q := q) hq
  have hmapF : Mapped d2.dmem (F m) 56 := by
    intro i hi
    rcases Nat.lt_or_ge i 8 with h8 | h8
    · -- The callee's return slot: data memory before, not in the old block.
      have hq : InRange (W m) (stack + 144) (F m + BitVec.ofNat 64 i) := by range_omega
      have hs0 : (m.dmem.get? (F m + BitVec.ofNat 64 i)).isSome := by
        rw [inRange_iff (by omega)] at hq
        have := hpre.wMap ((F m + BitVec.ofNat 64 i).toNat - (W m).toNat) (by omega)
        rwa [show W m + BitVec.ofNat 64 ((F m + BitVec.ofNat 64 i).toNat - (W m).toNat) = F m + BitVec.ofNat 64 i
          from by apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
      have hs1 := hA.kept _ hs0
      have hold := not_old hpre (.inl hq)
      by_cases h0 : reg d2 .rax = 0
      · exact (ho.1 h0).2.2 _ hs1
      · exact (ho.2 h0).2.2 _ hold hs1
    · exact (hk _ (.inl (by range_omega))).2
  refine ⟨hsp.trans (by rw [hA.sp]), (hcs .rbx rfl).trans hA.bx, (hcs .r12 rfl).trans hA.r12,
    (hcs .rbp rfl).trans hA.bp, (hcs .r13 rfl).trans hA.r13, fun p hp => ?_, ?_, hmapF, hFn,
    fun i hi => (hk _ (.inr (inRange_add hpre.oNw hi))).2, hpre.oNw, ?_⟩
  · have hp' : 16 ≤ p.2 ∧ p.2 ≤ 40 := by
      simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> decide
    rw [word_congr fun i hi => (hk _ (.inl (by range_omega))).1]
    exact hA.wds p hp
  · rw [word_congr fun i hi => (hk _ (.inl (by range_omega))).1,
      hA.fr.word fun i hi h => by revert h; range_omega, f48]
  · unfold Apart; omega

theorem win_mapped {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (W m) (stack + 144) q) :
    (m.dmem.get? q).isSome := by
  have w0 := hpre.wNw
  unfold NoWrap at w0
  rw [inRange_iff w0] at h
  have := hpre.wMap (q.toNat - (W m).toNat) (by omega)
  rwa [show W m + BitVec.ofNat 64 (q.toNat - (W m).toNat) = q from by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this

theorem old_byte {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < osz m) :
    InRange (ptrOf m) (osz m) (ptrOf m + BitVec.ofNat 64 i) := by
  unfold osz at hi ⊢
  split
  · rename_i hc; simp only [hc, ↓reduceIte] at hi; exact absurd hi (Nat.not_lt_zero _)
  · rename_i hc
    simp only [hc, ↓reduceIte] at hi
    exact inRange_add (hpre.own hc).2.2.2.1 hi

/-- **From a callee's return to the exit**: the walk back, then the postcondition from the call's outcome. -/
theorem finish [XHostV] {c : List Directive} {jt : List (Nat × Nat)} {k i : Nat} (hp : Placed c k)
    (hB : run c jt [] i SB = run rc rj [] 38 SB) {m d1 : MachineData} {st2 : MachineState} (hpre : Pre m)
    (hfit : fits m) (hA : AtCall m d1) (ho : Outcome m d1 st2.data)
    (hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg d1 r) (hdf : st2.data.df = d1.df)
    (hsp : rspOf st2.data = rspOf d1 + 8#64) (hpc : st2.pc = Host.addrOf (k + i)) :
    Eventually (stepX) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data) st2 := by
  have hB2 := atB_of hpre hA ho hcs hsp
  refine Eventually.mono (fromB hp hB hB2 hpc) fun st3 ⟨hpc3, hsp3, hcs3, hdf3, hfr3, hk3, h16, hok, hnull⟩ =>
    ⟨hpc3, hsp3, ?_⟩
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  have w0 := hpre.wNw; have o0 := hpre.oNw; have b0 := base_nw (self := ‹AllocModel›)
  have g := hpre.wG; have og := hpre.oG; have ow := hpre.oW
  unfold NoWrap at w0 o0 b0
  unfold Apart at g og ow
  have hl1 : ∀ q, live d1.dmem q = live m.dmem q := live_of_same hA.fr fun i hi h => by revert h; range_omega
  have hl3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_of_same hfr3 fun i hi h => by
    revert h; range_omega
  have hF48 : ∀ q, InRange (F m) 48 q → InRange (W m) (stack + 136) q := fun q h => by revert h; range_omega
  have hF48' : ∀ q, InRange (F m) 48 q → InRange (W m) (stack + 144) q := fun q h => (hF48 q h).mono (by omega)
  have hW88 : ∀ q, InRange (W m) (stack + 88) q → InRange (W m) (stack + 136) q := fun q h => h.mono (by omega)
  have h16' : word st3.data.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nsz m) :=
    h16.trans ((hcs .r14 rfl).trans hA.r14)
  refine ⟨fun h => absurd hfit h, fun _ => ⟨h16', ?_⟩, ⟨hcs3, fun q hq hs => ?_, hdf3.trans (hdf.trans hA.df)⟩⟩
  · by_cases h0 : reg st2.data .rax = 0
    · obtain ⟨hsame, hf2, -⟩ := ho.1 h0
      obtain ⟨w0', w8⟩ := hnull h0
      refine .inl ⟨w0', w8.trans ((hcs .r15 rfl).trans hA.r15), fun q => by rw [hl3, hsame, hl1], ?_⟩
      refine ((hA.fr.trans hf2).trans hfr3).mono fun q h => ?_
      rcases h with (h | h | h) | h
      · exact .inr (.inr (hF48 q h))
      · exact .inr (.inl h)
      · exact .inr (.inr (hW88 q h))
      · exact .inl h
    · obtain ⟨hmv, hf2, -⟩ := ho.2 h0
      obtain ⟨w0', w8⟩ := hok h0
      rw [w8]
      refine .inr ⟨w0', ?_, ?_⟩
      · exact (hmv.pre hA.fr (fun q h => win_mapped hpre (hF48' q h)) hA.kept hl1
          fun i hi h => not_old hpre (.inl (hF48' _ h)) (old_byte hpre hi)).post hfr3
          (fun q h => ⟨top_mapped hpre (.inr h), not_old hpre (.inr (.inl h))⟩)
          (fun q h => (top_keep hpre hA ho (.inr h)).2) hk3 hl3
      · refine ((hA.fr.trans hf2).trans hfr3).mono fun q h => ?_
        rcases h with (h | h | h | h | h) | h
        · exact .inr (.inr (.inr (.inr (hF48 q h))))
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr (hW88 q h))))
        · exact .inl h
  · have hs1 := hA.kept q hs
    refine hk3 q ?_
    by_cases h0 : reg st2.data .rax = 0
    · exact (ho.1 h0).2.2 q hs1
    · exact (ho.2 h0).2.2 q hq hs1

/-! ## The walks to the calls -/

omit [AllocModel] in
theorem cutOk_spec {S : SState} (h : cutOk S = true) :
    S.reg .rsp = some (.ptr 1 8) ∧ S.reg .rbx = some (.ptr 0 0) ∧ S.reg .r12 = some (.lit 1) ∧
      S.reg .r14 = some mulS ∧ S.reg .r15 = some (.reg .r8) ∧ S.reg .rbp = some (.reg .rbp) ∧
      S.reg .r13 = some (.reg .r13) ∧ (∀ p ∈ pops, loadSym S.mem 1 p.2 8 = .reg p.1) ∧
      writesWithin S [(1, 8, 48)] = true ∧ S.regions = [24, 56] := by
  simp only [cutOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun p hp => ?_, h12, h13⟩
  simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

omit [AllocModel] in
theorem callOk_spec {S : SState} (h : callOk S = true) :
    S.reg .rsp = some (.ptr 1 0) ∧ (∀ q ∈ regs10, S.reg q = some (.reg q)) ∧ writesWithin S [(1, 0, 8)] = true ∧
      S.regions = [24, 56] := by
  simp only [callOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, fun q hq => beq_iff_eq.mp (List.all_eq_true.mp h2 q hq), h3, h4⟩

omit [AllocModel] in
theorem zS_eval [Labels] (E : Env) (x : Sym) :
    (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval E = true ↔ x.eval E = 0 := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (x.eval E) (x.eval E)) (BitVec.ofNat 64 0) = true ↔ _
  simp [CmpOp.apply, BinOp.apply]

omit [AllocModel] in
theorem mulS_eval [Labels] {m : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} : mulS.eval (Env.ofMachine m R vars ret) = BitVec.ofNat 64 (nsz m) := by
  show reg m .r9 * reg m .rcx = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, nsz, elemOf, ncOf]

/-- The walks' environment at the entry. -/
abbrev EA (m : MachineData) : Env := Env.ofMachine m [(outOf m, 24), (F m, 56)] (fun _ => 0) 0

theorem frame_ok {m : MachineData} (hpre : Pre m) : Mapped m.dmem (F m) 56 ∧ NoWrap (F m) 56 ∧
    Apart (outOf m) 24 (F m) 56 ∧ (∀ q, InRange (F m) 56 q → InRange (W m) (stack + 144) q) := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  have w0 := hpre.wNw; have ow := hpre.oW
  unfold NoWrap at w0
  unfold Apart at ow
  obtain ⟨h1, h2⟩ := part_ok hpre.wMap hpre.wNw (Kept.refl _) (b := F m) (n := 56) (by omega) (by omega)
  exact ⟨h1, h2, by unfold Apart; omega, fun q h => by revert h; range_omega⟩

theorem wfA {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) (vars : Nat → BitVec 64)
    (ret : BitVec 64) : (Env.ofMachine d [(outOf m, 24), (F m, 56)] vars ret).WF := by
  obtain ⟨h1, h2, h3, -⟩ := frame_ok hpre
  exact Env.wf_of ⟨⟨hpre.oMap.of_kept hk, hpre.oNw⟩, ⟨h1.of_kept hk, h2⟩, trivial⟩ (by simp [h3])

/-- **The walk from a cut to its call**, and the facts at the callee's entry. -/
theorem toCall [XHostV] {c : List Directive} {jt : List (Nat × Nat)} {k i : Nat} (hp : Placed c k) {m : MachineData}
    (hpre : Pre m) {S : SState} (hcut : cutOk S = true) {st : MachineState} (hm : Match (EA m) S st.data)
    (hpc : st.pc = Host.addrOf (k + i)) {l : Label} {S' : SState}
    (hw : run c jt [] i SC = some [⟨[], S', .call l (i + 1)⟩]) (hS' : callOk S' = true) {R : MachineState → Prop}
    (cont : ∀ st1 : MachineState, st1.pc = Labels.label l ∧ retOf st1.data = Host.addrOf (k + (i + 1)) →
      AtCall m st1.data → (∀ q ∈ regs10, reg st1.data q = reg st.data q) → Eventually (stepX) R st1) :
    Eventually (stepX) R st := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  obtain ⟨hFm, hFn, hoF, hFW⟩ := frame_ok hpre
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := cutOk_spec hcut
  obtain ⟨d1, d2, d3, d4⟩ := callOk_spec hS'
  have hwf := wfA hpre (Kept.refl m.dmem) (fun _ => 0) 0
  have hk : Kept m.dmem st.data.dmem := hm.kept hwf
  have hfr : SameOutside m.dmem st.data.dmem (InRange (F m + BitVec.ofNat 64 8) 40) :=
    hm.sameOutside_range hwf c9 (r := 1) (sz := 56) (lo := 8) (hi := 48) rfl (hFn.mono (by decide)) (by decide)
  have hwfC := wfA hpre hk (fun _ => 0) (Host.addrOf (k + (i + 1))).toBitVec
  have hsp : reg st.data .rsp = F m + BitVec.ofNat 64 8 := (hm.regs .rsp _ c1).trans (eval_ptr rfl 8)
  have hmC : Match (Env.ofMachine st.data [(outOf m, 24), (F m, 56)] (fun _ => 0)
      (Host.addrOf (k + (i + 1))).toBitVec) SC st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  refine walk_then hp hw hwfC (by walk_ret) hpc hmC ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwfC
  have hfr1 : SameOutside st.data.dmem st1.data.dmem (InRange (F m) 8) := by
    have e := hm1.sameOutside_range hwfC d3 (r := 1) (sz := 56) (lo := 0) (hi := 8) rfl (hFn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at e
    exact e
  have hr : ∀ q ∈ regs10, reg st1.data q = reg st.data q := fun q hq => hm1.regs q _ (d2 q hq)
  have hwd : ∀ p ∈ pops, word st1.data.dmem (F m + BitVec.ofNat 64 p.2) = reg m p.1 := by
    intro p hp
    have hp' : 16 ≤ p.2 ∧ p.2 ≤ 40 := by
      simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> decide
    rw [hfr1.word fun j hj h => by unfold NoWrap at hFn; revert h; range_omega,
      hm.word hwf (r := 1) (o := p.2) (sz := 56) (by rw [c10]; rfl) rfl (by omega), c8 p hp]
    rfl
  refine cont st1 hpc1 ⟨(hm1.regs .rsp _ d1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
    (hr .rbx (by simp [regs10])).trans ((hm.regs .rbx _ c2).trans (ptr0 rfl)),
    (hr .r12 (by simp [regs10])).trans (hm.regs .r12 _ c3),
    (hr .r14 (by simp [regs10])).trans ((hm.regs .r14 _ c4).trans mulS_eval),
    (hr .r15 (by simp [regs10])).trans (hm.regs .r15 _ c5),
    (hr .rbp (by simp [regs10])).trans (hm.regs .rbp _ c6),
    (hr .r13 (by simp [regs10])).trans (hm.regs .r13 _ c7), hwd, ?_,
    hk.trans hk1, hm1.df.trans hm.df⟩ hr
  refine (hfr.trans hfr1).mono fun q h => ?_
  unfold NoWrap at hFn
  rcases h with h | h <;> revert h <;> range_omega

omit [AllocModel] in
/-- A size `fits` bounds. -/
theorem nsz_lt {m : MachineData} (hfit : fits m) : nsz m < 2 ^ 64 := by
  unfold fits at hfit
  have : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  omega

/-- **The `__rust_alloc` path**: no old block. -/
theorem allocPath [XHostV] {c : List Directive} {jt : List (Nat × Nat)} {k : Nat} (hp : Placed c k)
    (hD : run c jt [] 37 SC = run rc rj [] 37 SC) (hB : run c jt [] 38 SB = run rc rj [] 38 SB)
    (hal : Spec (Labels.label "_RNvCseLJZi906U4A_7___rustc12___rust_alloc") RustAlloc.Pre RustAlloc.Post)
    {m : MachineData} (hpre : Pre m) (hfit : fits m) (hc0 : capOf m = 0) {st : MachineState}
    (hm : Match (EA m) wA.S1 st.data) (hpc : st.pc = Host.addrOf (k + 37)) :
    Eventually (stepX) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data) st := by
  ok_split wA_ok with hcut1 hdi1 hsi1 hcut2 hdi2 hsi2 hdx2 hcx2 hsp3 hcs3 hl30 hl38 hww3 hr3
  refine toCall hp hpre hcut1 hm hpc (hD.trans wD) wD_ok fun st1 hpc1 hA hr => ?_
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  have w0 := hpre.wNw; have g := hpre.wG
  unfold NoWrap at w0
  unfold Apart at g
  have hrsi : reg st1.data .rsi = reg m .r8 := (hr .rsi (by simp [regs10])).trans (hm.regs .rsi _ hsi1)
  have hrdi : (reg st1.data .rdi).toNat = nsz m := by
    rw [show reg st1.data .rdi = BitVec.ofNat 64 (nsz m) from
      ((hr .rdi (by simp [regs10])).trans (hm.regs .rdi _ hdi1)).trans mulS_eval, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (nsz_lt hfit)
  have hRW : (RustAlloc.W st1.data).toNat = (rspOf m).toNat - 48 - (stack + 32) := by
    unfold RustAlloc.W; rw [hA.sp, toNat_below (by omega), hF]
  obtain ⟨hRm, hRn⟩ := part_ok hpre.wMap hpre.wNw hA.kept (b := RustAlloc.W st1.data) (n := stack + 40)
    (by omega) (by omega)
  have hpreA : RustAlloc.Pre st1.data :=
    ⟨by show (reg st1.data .rsi).toNat = 2 ^ (reg st1.data .rsi).toNat.log2; rw [hrsi]; exact hpre.al2,
      by rw [hA.sp, hF]; omega, hRm, hRn, by unfold Apart; omega, hA.df.trans hpre.df⟩
  refine call_leaf (env := EA m) hpc1 hal hpreA fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hnull, hok, hsv⟩ := hQ
  have hRW' : ∀ q, InRange (RustAlloc.W st1.data) (stack + 32) q → InRange (W m) (stack + 88) q := fun q h => by
    revert h; range_omega
  have ho0 : osz m = 0 := by simp [osz, hc0]
  have ho : Outcome m st1.data st2.data := by
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · obtain ⟨hs, hf⟩ := hnull h0
      exact ⟨hs, hf.mono fun q h => h.elim .inl (.inr ∘ hRW' q), hsv.2.1⟩
    · obtain ⟨hF', hal', hA', hf⟩ := hok h0
      rw [RustAlloc.sizeOf, hrdi] at hF' hA' hf
      rw [RustAlloc.alignOf, hrsi] at hal'
      rw [ho0]
      exact ⟨moved_of_fresh h0 hF' hal' hA', hf.mono fun q h => h.elim (.inr ∘ .inl) fun h =>
        h.elim (.inr ∘ .inr ∘ .inl) (.inr ∘ .inr ∘ .inr ∘ hRW' q), fun q _ hq => hsv.2.1 q hq⟩
  exact finish (i := 38) hp hB hpre hfit hA ho hsv.1 hsv.2.2 hsp2 hpc2

/-- **The `__rust_realloc` path**: the old block moved. -/
theorem reallocPath [XHostV] {c : List Directive} {jt : List (Nat × Nat)} {k : Nat} (hp : Placed c k)
    (hC : run c jt [] 30 SC = run rc rj [] 30 SC) (hB : run c jt [] 31 SB = run rc rj [] 38 SB)
    (hrl : Spec (Labels.label "_RNvCseLJZi906U4A_7___rustc14___rust_realloc") Realloc.Pre Realloc.Post)
    {m : MachineData} (hpre : Pre m) (hfit : fits m) (hc0 : capOf m ≠ 0) {st : MachineState}
    (hm : Match (EA m) wA.S2 st.data) (hpc : st.pc = Host.addrOf (k + 30)) :
    Eventually (stepX) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data) st := by
  ok_split wA_ok with hcut1 hdi1 hsi1 hcut2 hdi2 hsi2 hdx2 hcx2 hsp3 hcs3 hl30 hl38 hww3 hr3
  refine toCall hp hpre hcut2 hm hpc (hC.trans wC) wC_ok fun st1 hpc1 hA hr => ?_
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  have hal := hpre.al
  have w0 := hpre.wNw; have g := hpre.wG
  unfold NoWrap at w0
  unfold Apart at g
  obtain ⟨hp0, hlive, hmap, hnw, hg, hw, -⟩ := hpre.own hc0
  have hpn : 1 ≤ (ptrOf m).toNat := by
    rcases Nat.eq_zero_or_pos (ptrOf m).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) hp0
    · exact h
  have hnw' := hnw
  unfold NoWrap at hnw'
  unfold Apart at hw
  have hn0 : capOf m * elemOf m ≠ 0 := Nat.mul_ne_zero hc0 hpre.e0
  have ho : osz m = capOf m * elemOf m := by simp [osz, hc0]
  have hrdi : reg st1.data .rdi = ptrOf m := (hr .rdi (by simp [regs10])).trans (hm.regs .rdi _ hdi2)
  have hrdx : reg st1.data .rdx = reg m .r8 := (hr .rdx (by simp [regs10])).trans (hm.regs .rdx _ hdx2)
  have hrsi : (reg st1.data .rsi).toNat = osz m := by
    rw [show reg st1.data .rsi = reg m .rsi * reg m .r9 from (hr .rsi (by simp [regs10])).trans (hm.regs .rsi _ hsi2),
      BitVec.toNat_mul, ho]
    exact Nat.mod_eq_of_lt (by unfold capOf elemOf at hnw'; omega)
  have hrcx : (reg st1.data .rcx).toNat = nsz m := by
    rw [show reg st1.data .rcx = BitVec.ofNat 64 (nsz m) from
      ((hr .rcx (by simp [regs10])).trans (hm.regs .rcx _ hcx2)).trans mulS_eval, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (nsz_lt hfit)
  have hRW : (Realloc.W st1.data).toNat = (rspOf m).toNat - 48 - (stack + 48) := by
    unfold Realloc.W; rw [hA.sp, toNat_below (by omega), hF]
  have hRZ : (Realloc.Z st1.data).toNat = (rspOf m).toNat - 48 - 88 := by
    unfold Realloc.Z; rw [hA.sp, toNat_below (by omega), hF]
  obtain ⟨hRm, hRn⟩ := part_ok hpre.wMap hpre.wNw hA.kept (b := Realloc.W st1.data) (n := stack + 56)
    (by omega) (by omega)
  obtain ⟨hZm, hZn⟩ := part_ok hpre.wMap hpre.wNw hA.kept (b := Realloc.Z st1.data) (n := 48) (by omega) (by omega)
  have hl1 : ∀ q, live st1.data.dmem q = live m.dmem q := live_of_same hA.fr fun i hi h => by
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b0
    revert h; range_omega
  have hold : Realloc.oldOf st1.data = capOf m * elemOf m := hrsi.trans ho
  have hptr : Realloc.ptrOf st1.data = ptrOf m := hrdi
  have hpreR : Realloc.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hRm, hRn, ?_, hZm, hZn, ?_, ?_, hA.df.trans hpre.df⟩
    · show (reg st1.data .rdx).toNat = 2 ^ (reg st1.data .rdx).toNat.log2; rw [hrdx]; exact hpre.al2
    · show (reg st1.data .rcx).toNat ≠ 0; rw [hrcx]; exact Nat.mul_ne_zero hpre.e0 hpre.c0
    · rw [hold]; exact hn0
    · rw [hptr]; exact hp0
    · rw [hptr, hold, hl1]; exact hlive
    · rw [hptr, hold]; exact hmap.of_kept hA.kept
    · rw [hptr, hold]; exact hnw
    · rw [hptr, hold]; exact hg
    · rw [hptr, hold]; unfold Apart; omega
    · rw [hptr, hold]; unfold Apart; omega
    · rw [hA.sp, hF]; omega
    · rw [hA.sp, hF]; omega
    · unfold Apart; omega
    · unfold Apart; omega
    · rw [hA.sp, hF]; omega
  refine call_leaf (env := EA m) hpc1 hrl hpreR fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hnull, hok⟩ := hQ
  simp only [Realloc.ptrOf, Realloc.oldOf, Realloc.newOf, Realloc.alignOf] at hnull hok
  rw [hrdi, hrsi, hrcx, hrdx] at hok
  have hRW' : ∀ q, InRange (Realloc.W st1.data) (stack + 48) q → InRange (W m) (stack + 88) q := fun q h => by
    revert h; range_omega
  have hRZ' : ∀ q, InRange (Realloc.Z st1.data) 40 q → InRange (W m) (stack + 88) q := fun q h => by
    revert h; range_omega
  have hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := by
    intro r hr'
    by_cases h0 : reg st2.data .rax = 0
    · exact (hnull h0).2.2.1 r hr'
    · exact (hok h0).2.2.2.2.2.2.2.2.2.2.2.1 r hr'
  have hdf : st2.data.df = st1.data.df := by
    by_cases h0 : reg st2.data .rax = 0
    · exact (hnull h0).2.2.2.2
    · exact (hok h0).2.2.2.2.2.2.2.2.2.2.2.2.2
  have hout : Outcome m st1.data st2.data := by
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · obtain ⟨hs, hf, hsv⟩ := hnull h0
      exact ⟨hs, hf.mono fun q h => h.elim .inl (.inr ∘ hRW' q), hsv.2.1⟩
    · obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := hok h0
      refine ⟨⟨h0, n1, n2, n3, n4, n5, n6, n7, n8, fun _ => n9, fun q hq hq' => n10 q (hq (by rw [ho]; exact hn0))
        hq'⟩, n11.mono fun q h => ?_, n12.2.1⟩
      rcases h with h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (hRW' q h)))
      · exact .inr (.inr (.inr (hRZ' q h)))
  exact finish (i := 31) hp hB hpre hfit hA hout hcs hdf hsp2 hpc2

/-- **The contract**: placed anywhere, a code whose walks are the reference copy's writes `finish_grow`'s result. -/
theorem spec [XHostV] {c : List Directive} {jt : List (Nat × Nat)} {k : Nat} (hp : Placed c k)
    (hA : run c jt [30, 37] 0 SA = run rc rj [30, 37] 0 SA) (hC : run c jt [] 30 SC = run rc rj [] 30 SC)
    (hD : run c jt [] 37 SC = run rc rj [] 37 SC) (hB : run c jt [] 38 SB = run rc rj [] 38 SB)
    (hB' : run c jt [] 31 SB = run rc rj [] 38 SB)
    (hal : Spec (Labels.label "_RNvCseLJZi906U4A_7___rustc12___rust_alloc") RustAlloc.Pre RustAlloc.Post)
    (hrl : Spec (Labels.label "_RNvCseLJZi906U4A_7___rustc14___rust_realloc") Realloc.Pre Realloc.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  obtain ⟨hFm, hFn, hoF, hFW⟩ := frame_ok hpre
  have hwf := wfA hpre (Kept.refl m.dmem) (fun _ => 0) 0
  have hm : Match (EA m) SA m := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨(ptr0 rfl).symm, ((eval_ptr rfl 48).trans (f48 m)).symm, trivial⟩ trivial trivial trivial
  have hal' := pow2_le hpre.al2 (reg m .r8).isLt
  ok_split wA_ok with hcut1 hdi1 hsi1 hcut2 hdi2 hsi2 hdx2 hcx2 hsp3 hcs3 hl30 hl38 hww3 hr3
  refine walk_then hp (hA.trans wA) hwf (by walk_ret) rfl hm ⟨fun st ⟨_, hc, _⟩ => ?_,
    fun st ⟨hm1, hc, hpc⟩ => ?_, fun st ⟨hm2, hc, hpc⟩ => ?_, fun st ⟨hm3, hc, hpc⟩ => .done _ ?_, trivial⟩
  · -- `new_cap * elem_size` zero: excluded.
    have hok : okC.eval (EA m) = true := hc.2.2.1
    have hfit := (ok_eval hal').mp hok
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 mulS mulS) (.lit 0)).eval (EA m) = true := hc.1
    rw [zS_eval, mulS_eval] at h1
    have h2 := congrArg BitVec.toNat h1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nsz_lt hfit)] at h2
    exact absurd h2 (Nat.mul_ne_zero hpre.e0 hpre.c0)
  · -- No old block: `__rust_alloc`.
    have hok : okC.eval (EA m) = true := hc.2.2.1
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval (EA m) = true := hc.2.1
    rw [zS_eval] at h1
    exact allocPath hp hD hB hal hpre ((ok_eval hal').mp hok)
      (show (reg m .rsi).toNat = 0 by rw [show reg m .rsi = 0 from h1]; rfl) hm1 hpc
  · -- The old block: `__rust_realloc`.
    have hok : okC.eval (EA m) = true := hc.2.1
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval (EA m) = false := hc.1
    have hc0 : capOf m ≠ 0 := fun h => by
      have e : reg m .rsi = 0 := BitVec.eq_of_toNat_eq (by rw [show (reg m .rsi).toNat = 0 from h]; rfl)
      rw [(zS_eval (EA m) (.reg .rsi)).mpr e] at h1
      exact absurd h1 (by decide)
    exact reallocPath hp hC hB' hrl hpre ((ok_eval hal').mp hok) hc0 hm2 hpc
  · -- An invalid layout: `Err(CapacityOverflow)`.
    have hok : okC.eval (EA m) = false := hc.1
    have hnf : ¬fits m := fun h => by rw [(ok_eval hal').mpr h] at hok; exact absurd hok (by decide)
    have w0 := hpre.wNw; have o0 := hpre.oNw; have b0 := base_nw (self := ‹AllocModel›)
    have g := hpre.wG; have og := hpre.oG
    unfold NoWrap at w0 o0 b0
    unfold Apart at g og
    have hw : ∀ o, o + 8 ≤ 24 → word st.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym wA.S3.mem 0 o 8).eval (EA m) :=
      fun o ho => hm3.word hwf (r := 0) (sz := 24) (by rw [hr3]; rfl) rfl ho
    have hfr : SameOutside m.dmem st.data.dmem (fun q => InRange (outOf m) 16 q ∨ InRange (W m) (stack + 136) q) := by
      refine (hm3.sameOutside_within hwf hww3).mono fun q hq => ?_
      obtain ⟨p, hp', b, sz, hb, h1, h2⟩ := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl <;> dsimp only at h1 h2
      · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        left; rw [inRange_iff (by omega)]; omega
      · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        right; rw [inRange_iff (by omega)]; omega
    refine ⟨exit_ret (r := 1) (o := 48) rfl hFm (by decide) (by rw [f48]) hpc,
      exit_rsp hm3 (r := 1) (k := 56) rfl hsp3 (f56 m), fun _ => ⟨?_, ?_, ?_, hfr⟩, fun h => absurd h hnf,
      ⟨hm3.calleeSaved hcs3, fun q _ hs => hm3.kept hwf q hs, hm3.df⟩⟩
    · have e := hw 0 (by decide)
      simp only [BitVec.add_zero] at e
      rw [e, hl30]; rfl
    · rw [hw 8 (by decide), hl38]; rfl
    · exact live_of_same hfr fun i hi h => by revert h; range_omega

end

end

end X86.Pilot.FinishGrow
