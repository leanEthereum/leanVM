module

public import X86.Pilot.FromElemF128Walks
public import X86.Pilot.SpecExtendWithDefs
public import X86.Pilot.FromElemUsize

/-!
# `<F128 as SpecFromElem>::from_elem`: the contract

`vec![F128::ZERO; n]` (`stable_pcs`): a trap when `16 n` exceeds `isize::MAX - 7`; the vector `Vec { cap: n, ptr,
len: 0 }` on the stack, `ptr` dangling (8) for `n = 0`, else `__rust_alloc(16 n, 8)` (a trap on null); then
`spec_extend_with(&v, n, 0)` and `v` moved to `out`. `spec_extend_with`'s contract does not say it leaves a full buffer
alone, so the result is stated as its room: a capacity of at least `n`, a fresh buffer.
-/

namespace X86.Pilot.FromElemF128

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit X86.Pilot.RustAllocKit

@[expose] public section

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def nOf (m : MachineData) : Nat := (reg m .rsi).toNat
/-- The vector built on the stack. -/
def slot (m : MachineData) : BitVec 64 := R 64 m + BitVec.ofNat 64 16

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(40, reg m .rbx), (48, reg m .r14), (56, reg m .r15), (64, word m.dmem (rspOf m))]

section
variable [AllocModel]

/-- The stack: `spec_extend_with`'s window, then the frame, `stack + 296` bytes below RSP, then the return address. -/
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 296)

/-- The precondition: `16 n ≤ isize::MAX - 7` (the Rust panics otherwise); the stack data memory, not wrapping, apart
from the registry, aligned as at a call; `out`'s 24 bytes data memory, not wrapping, apart from the stack and the
registry; DF clear. -/
structure Pre (m : MachineData) : Prop where
  sp : stack + 296 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W m) (stack + 304)
  wNw : NoWrap (W m) (stack + 304)
  wG : Apart (W m) (stack + 304) base size
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W m) (stack + 304)
  oG : Apart (outOf m) 24 base size
  n16 : 16 * nOf m ≤ 9223372036854775800
  df : m.df = false

/-- The result's capacity and pointer. -/
def capO (m m' : MachineData) : Nat := capW m'.dmem (outOf m)
def ptrO (m m' : MachineData) : BitVec 64 := ptrW m'.dmem (outOf m)

/-- The postcondition: `out` is a vector of length `n` and capacity at least `n`, its buffer (for a nonzero capacity)
fresh and live, its first `n` elements zero; the registry kept but at the buffer and at the dangling 8; every data byte
outside `out`, the registry and the stack as it was; the callee-saved registers and the data memory kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m + BitVec.ofNat 64 16) = reg m .rsi ∧ nOf m ≤ capO m m' ∧ capO m m' * 16 < 2 ^ 63 ∧
    (capO m m' ≠ 0 → ptrO m m' ≠ 0 ∧ Fresh m.dmem m'.dmem (ptrO m m') (capO m m' * 16) ∧
      live m'.dmem (ptrO m m') = some (capO m m' * 16)) ∧
    (∀ t < nOf m, word m'.dmem (ptrO m m' + BitVec.ofNat 64 (16 * t)) = 0 ∧
      word m'.dmem (ptrO m m' + BitVec.ofNat 64 (16 * t + 8)) = 0) ∧
    (∀ q, q ≠ ptrO m m' → q ≠ 8#64 → (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange base size q ∨
      InRange (W m) (stack + 296) q ∨ m.dmem.get? q = none) ∧ Saved m m'

/-- The numbers of the stack. -/
theorem fz {m : MachineData} (h : Pre m) :
    (W m).toNat = (rspOf m).toNat - (stack + 296) ∧ (R 64 m).toNat = (rspOf m).toNat - 64 ∧
      (slot m).toNat = (rspOf m).toNat - 48 ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have h0 := h.sp
  have h1 := h.wNw
  unfold NoWrap at h1
  have e1 : (W m).toNat = (rspOf m).toNat - (stack + 296) := toNat_below h0
  have e2 : (R 64 m).toNat = (rspOf m).toNat - 64 := toNat_below (by omega)
  refine ⟨e1, e2, ?_, by omega⟩
  unfold slot
  rw [toNat_add_ofNat _ _ (by omega), e2]
  omega

/-- A range within the stack: data memory, not wrapping, apart from the registry and `out`. -/
theorem sub {m : MachineData} (h : Pre m) {b : BitVec 64} {k : Nat} (h1 : (W m).toNat ≤ b.toNat)
    (h2 : b.toNat + k ≤ (W m).toNat + (stack + 304)) :
    Mapped m.dmem b k ∧ NoWrap b k ∧ Apart b k base size ∧ Apart b k (outOf m) 24 :=
  ⟨mapped_sub h.wMap h.wNw h1 h2, SpecExtend.nw_in h.wNw h2, SpecExtend.apart_in h.wG h1 h2,
    SpecExtend.apart_in h.oW.symm h1 h2⟩

/-- `__rust_alloc`'s stack. -/
theorem Pre.stk {m : MachineData} (h : Pre m) : RStk 64 m := by
  obtain ⟨hW, hR, hs, hE⟩ := fz h
  have h0 := h.sp
  have e : (WR 64 m).toNat = (rspOf m).toNat - (stack + 96) := toNat_below (by omega)
  obtain ⟨a, b, c, -⟩ := sub h (b := WR 64 m) (k := stack + 104) (by omega) (by omega)
  exact ⟨by omega, a, b, c, h.df⟩

/-- The frame: data memory, not wrapping, apart from the registry and `out`. -/
theorem Pre.frame {m : MachineData} (h : Pre m) : Mapped m.dmem (R 64 m) 72 ∧ NoWrap (R 64 m) 72 ∧
    Apart (R 64 m) 72 base size ∧ Apart (R 64 m) 72 (outOf m) 24 := by
  obtain ⟨hW, hR, hs, hE⟩ := fz h
  exact sub h (by omega) (by omega)

omit [AllocModel] in
/-- `16 n`'s zero test. -/
theorem s16_zero [Labels] {E : Env} {b : Bool} (h : (SBool.cmp .eq .W64 (.bin .and .W64 s16 s16) (.lit 0)).eval E = b) :
    b = true ↔ 16 * (E.regs .rsi).toNat % 2 ^ 64 = 0 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, s16, BinOp.apply, ext_W64, BitVec.and_self] at h
  rw [← h, beq_iff_eq, ← BitVec.toNat_inj]
  simp only [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, Width.bits]
  omega

omit [AllocModel] in
/-- `16 n` as the binary computes it. -/
theorem s16_eval [Labels] {E : Env} (h : 16 * (E.regs .rsi).toNat ≤ 9223372036854775800) :
    (s16.eval E).toNat = 16 * (E.regs .rsi).toNat := by
  simp only [s16, Sym.eval, BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

omit [AllocModel] in
/-- The overflow test passes for `16 n ≤ isize::MAX - 7`. -/
theorem ovf_true [Labels] {env : Env} (h : 16 * (env.regs .rsi).toNat ≤ 9223372036854775800) :
    ovf.eval env = true := by
  have hc : (BitVec.ofNat 64 9223372036854775800).toNat = 9223372036854775800 := rfl
  have hx : (BinOp.apply .shl .W64 (env.regs .rsi) (BitVec.ofNat 64 4)).toNat = 16 * (env.regs .rsi).toNat := by
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hu : (!CmpOp.apply .ult .W64 (BinOp.apply .shl .W64 (env.regs .rsi) (BitVec.ofNat 64 4))
      (BitVec.ofNat 64 9223372036854775800) && !CmpOp.apply .eq .W64 (BinOp.apply .shl .W64 (env.regs .rsi)
      (BitVec.ofNat 64 4)) (BitVec.ofNat 64 9223372036854775800)) = false := by
    rcases Nat.lt_or_eq_of_le h with hlt | heq
    · have e : CmpOp.apply .ult .W64 (BinOp.apply .shl .W64 (env.regs .rsi) (BitVec.ofNat 64 4))
          (BitVec.ofNat 64 9223372036854775800) = true := by
        simp only [CmpOp.apply, low_W64, BitVec.ult, hx, hc, decide_eq_true_eq]
        exact hlt
      rw [e]
      rfl
    · have e : CmpOp.apply .eq .W64 (BinOp.apply .shl .W64 (env.regs .rsi) (BitVec.ofNat 64 4))
          (BitVec.ofNat 64 9223372036854775800) = true := by
        simp only [CmpOp.apply, low_W64, beq_iff_eq]
        exact BitVec.eq_of_toNat_eq (by rw [hx, hc]; exact heq)
      rw [e, Bool.not_true, Bool.and_false]
  have hv : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (env.regs .rsi) (BitVec.ofNat 64 60))
      (BitVec.ofNat 64 0) = true := by
    simp only [CmpOp.apply, low_W64, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl]
    rw [show (env.regs .rsi).ushiftRight 60 = env.regs .rsi >>> 60 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  simp only [ovf, s16, SBool.eval, Sym.eval]
  refine (AllocZeroed.orflags _ _ _ _).trans ?_
  rw [hu, hv]
  rfl

end

end

end X86.Pilot.FromElemF128
