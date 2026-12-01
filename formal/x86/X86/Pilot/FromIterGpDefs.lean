module

public import X86.Pilot.FromIterGpWalks
public import X86.Pilot.GPow
public import X86.Pilot.GrowNNReserve
public import X86.Pilot.AllocZeroed
public import X86.Pilot.SpecExtendTail
public import X86.Pilot.FromElemUsize

/-!
# `Vec<F128>::from_iter` over bytes by `g_pow`: the contract

`bytes.iter().map(|&b| F128::from(g_pow(b as u32))).collect()` (`stable_primitives::field`): a trap when `16 n` exceeds
`isize::MAX - 7`; `Vec { cap: n, ptr, len: 0 }` on the stack, `ptr` dangling (8) for `n = 0`, else
`__rust_alloc(16 n, 8)` (a trap on null); `reserve(&v, n)` (no growth: `cap - len = n`); a loop calling `g_pow` on
each byte; `v` moved to `out`. The precondition, the postcondition, the numbers of the stack.
-/

namespace X86.Pilot.FromIterGp

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit

@[expose] public section

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def srcOf (m : MachineData) : BitVec 64 := reg m .rsi
/-- The byte count. -/
def lenOf (m : MachineData) : Nat := (reg m .rdx - reg m .rsi).toNat
/-- The vector built on the stack. -/
def slot (m : MachineData) : BitVec 64 := R 80 m + BitVec.ofNat 64 8
/-- Byte `t` of the slice. -/
def bAt (m : MachineData) (t : Nat) : Nat := (wordN m.dmem (srcOf m + BitVec.ofNat 64 t) 1).toNat % 256
/-- The vector's pointer, as `out` holds it at the return. -/
def blk (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(32, reg m .rbx), (40, reg m .r12), (48, reg m .r13), (56, reg m .r14), (64, reg m .r15), (72, reg m .rbp),
    (80, word m.dmem (rspOf m))]

section
variable [AllocModel] [XHostV]

/-- The stack: `reserve`'s window, then the frame, `stack + 296` bytes below RSP, then the return address. -/
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 296)

/-- The precondition: the stack data memory, not wrapping, apart from the registry, aligned as at a call; the slice
from RSI to RDX, `16 n ≤ isize::MAX - 7` (the Rust panics otherwise), data memory, apart from the stack, the registry
and `out`; `out`'s 24 bytes data memory, not wrapping, apart from the stack and the registry; `g_pow`'s tables data
memory, not wrapping, apart from each other, the stack and the registry; DF clear. -/
structure Pre (m : MachineData) : Prop where
  sp : stack + 296 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W m) (stack + 304)
  wNw : NoWrap (W m) (stack + 304)
  wG : Apart (W m) (stack + 304) base size
  le : (srcOf m).toNat ≤ (reg m .rdx).toNat
  n16 : 16 * lenOf m ≤ 9223372036854775800
  sMap : Mapped m.dmem (srcOf m) (lenOf m)
  sW : Apart (srcOf m) (lenOf m) (W m) (stack + 304)
  sG : Apart (srcOf m) (lenOf m) base size
  sO : Apart (srcOf m) (lenOf m) (outOf m) 24
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W m) (stack + 304)
  oG : Apart (outOf m) 24 base size
  lMap : Mapped m.dmem GPow.loT 524288
  lNw : NoWrap GPow.loT 524288
  hMap : Mapped m.dmem GPow.hiT 524288
  hNw : NoWrap GPow.hiT 524288
  mAt : BytesAt m.dmem GPow.mT GPow.mBytes
  mNw : NoWrap GPow.mT 8
  lh : Apart GPow.loT 524288 GPow.hiT 524288
  lW : Apart GPow.loT 524288 (W m) (stack + 304)
  hW : Apart GPow.hiT 524288 (W m) (stack + 304)
  mW : Apart GPow.mT 8 (W m) (stack + 304)
  lG : Apart GPow.loT 524288 base size
  hG : Apart GPow.hiT 524288 base size
  mG : Apart GPow.mT 8 base size
  df : m.df = false

/-- The postcondition: `out` is `Vec { cap: n, ptr, len: n }`, `ptr` dangling (8) for `n = 0` with the registry the
same, else a fresh block of `16 n` bytes in the registry, element `t` `(g_pow(b_t), 0)` with `g_pow(e) = G_LOW[e]` for
`e < 2^16` (`GPow.gpowM`); every byte outside `out`, the block, the registry and the stack below the return address as
it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = BitVec.ofNat 64 (lenOf m) ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenOf m) ∧
    (lenOf m = 0 → blk m m' = 8#64 ∧ Same m.dmem m'.dmem) ∧
    (lenOf m ≠ 0 → blk m m' ≠ 0 ∧ Fresh m.dmem m'.dmem (blk m m') (16 * lenOf m) ∧
      Adds m.dmem m'.dmem (blk m m') (16 * lenOf m) ∧ ∀ t < lenOf m,
        word m'.dmem (blk m m' + BitVec.ofNat 64 (16 * t)) = GPow.gLo m (bAt m t) ∧
        word m'.dmem (blk m m' + BitVec.ofNat 64 (16 * t + 8)) = 0) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (blk m m') (16 * lenOf m) q ∨
      InRange base size q ∨ InRange (W m) (stack + 296) q) ∧ Saved m m'

theorem lenOf_eq {m : MachineData} (h : Pre m) : lenOf m = (reg m .rdx).toNat - (srcOf m).toNat := by
  unfold lenOf
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h.le)]
  rfl

/-- The numbers of the stack and the slice. -/
theorem fz {m : MachineData} (h : Pre m) :
    (W m).toNat = (rspOf m).toNat - (stack + 296) ∧ (R 80 m).toNat = (rspOf m).toNat - 80 ∧
      (slot m).toNat = (rspOf m).toNat - 72 ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧
      (srcOf m).toNat + lenOf m ≤ 2 ^ 64 := by
  have h0 := h.sp
  have h1 := h.wNw
  have hl := lenOf_eq h
  have hd := (reg m .rdx).isLt
  have := h.n16
  unfold NoWrap at h1
  have e1 : (W m).toNat = (rspOf m).toNat - (stack + 296) := toNat_below h0
  have e2 : (R 80 m).toNat = (rspOf m).toNat - 80 := toNat_below (by omega)
  refine ⟨e1, e2, ?_, by omega, by omega⟩
  unfold slot
  rw [toNat_add_ofNat _ _ (by omega), e2]
  omega

/-- A range within the stack: data memory, not wrapping, apart from the registry, `out` and the slice. -/
theorem sub {m : MachineData} (h : Pre m) {b : BitVec 64} {k : Nat} (h1 : (W m).toNat ≤ b.toNat)
    (h2 : b.toNat + k ≤ (W m).toNat + (stack + 304)) :
    Mapped m.dmem b k ∧ NoWrap b k ∧ Apart b k base size ∧ Apart b k (outOf m) 24 ∧
      Apart b k (srcOf m) (lenOf m) :=
  ⟨mapped_sub h.wMap h.wNw h1 h2, SpecExtend.nw_in h.wNw h2, SpecExtend.apart_in h.wG h1 h2,
    SpecExtend.apart_in h.oW.symm h1 h2, SpecExtend.apart_in h.sW.symm h1 h2⟩

/-- `__rust_alloc`'s stack. -/
theorem Pre.stk {m : MachineData} (h : Pre m) : RStk 80 m := by
  obtain ⟨hW, hR, hs, hE, -⟩ := fz h
  have h0 := h.sp
  have e : (WR 80 m).toNat = (rspOf m).toNat - (stack + 112) := toNat_below (by omega)
  obtain ⟨a, b, c, -⟩ := sub h (b := WR 80 m) (k := stack + 120) (by omega) (by omega)
  exact ⟨by omega, a, b, c, h.df⟩

/-- The frame: data memory, not wrapping, apart from the registry, `out` and the slice. -/
theorem Pre.frame {m : MachineData} (h : Pre m) : Mapped m.dmem (R 80 m) 88 ∧ NoWrap (R 80 m) 88 ∧
    Apart (R 80 m) 88 base size ∧ Apart (R 80 m) 88 (outOf m) 24 ∧ Apart (R 80 m) 88 (srcOf m) (lenOf m) := by
  obtain ⟨hW, hR, hs, hE, -⟩ := fz h
  exact sub h (by omega) (by omega)

theorem sNw {m : MachineData} (h : Pre m) : NoWrap (srcOf m) (lenOf m) := (fz h).2.2.2.2

omit [AllocModel] [XHostV] in
theorem r88 (m : MachineData) : R 80 m + BitVec.ofNat 64 88 = rspOf m + 8#64 := by
  unfold R
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [AllocModel] [XHostV] in
theorem hsl (m : MachineData) (o : Nat) : R 80 m + BitVec.ofNat 64 (8 + o) = slot m + BitVec.ofNat 64 o := by
  unfold slot; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [AllocModel] [XHostV] in
theorem lenS_eval [Labels] {E : Env} : (lenS.eval E) = E.regs .rdx - E.regs .rsi := by
  simp only [lenS, Sym.eval, BinOp.apply, low_W64, ext_W64]

omit [AllocModel] [XHostV] in
theorem lenS_nat [Labels] {m : MachineData} {R : List (BitVec 64 × Nat)} {v : Nat → BitVec 64} {r : BitVec 64} :
    lenS.eval (Env.ofMachine m R v r) = BitVec.ofNat 64 (lenOf m) := by
  rw [lenS_eval]
  unfold lenOf
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

/-- The overflow test (`n >> 60 != 0` or `16 n > isize::MAX - 7`), as the binary computes it. -/
def ovf : SBool :=
  .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.lit 9223372036854775800) (.ite (.and
    (.not (.cmp .ult .W64 s16 (.lit 9223372036854775800))) (.not (.cmp .eq .W64 s16 (.lit 9223372036854775800))))
    (.lit 1) (.lit 0))) (.bin .merge .W8 (.bin .shr .W64 lenS (.lit 60))
    (.ite (.not (.cmp .eq .W64 (.bin .shr .W64 lenS (.lit 60)) (.lit 0))) (.lit 1) (.lit 0)))) (.lit 0)

omit [AllocModel] [XHostV] in
/-- `16 n`'s zero test. -/
theorem s16_zero [Labels] {E : Env} {b : Bool} (h : (SBool.cmp .eq .W64 (.bin .and .W64 s16 s16) (.lit 0)).eval E = b) :
    b = true ↔ 16 * (lenS.eval E).toNat % 2 ^ 64 = 0 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, s16, BinOp.apply, ext_W64, BitVec.and_self] at h
  rw [← h, beq_iff_eq, ← BitVec.toNat_inj]
  simp only [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, Width.bits]
  omega

omit [AllocModel] [XHostV] in
/-- `16 n` as the binary computes it. -/
theorem s16_eval [Labels] {E : Env} (h : 16 * (lenS.eval E).toNat ≤ 9223372036854775800) :
    (s16.eval E).toNat = 16 * (lenS.eval E).toNat := by
  simp only [s16, Sym.eval, BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

omit [AllocModel] [XHostV] in
/-- The overflow test passes for `16 n ≤ isize::MAX - 7`. -/
theorem ovf_true [Labels] {env : Env} (h : 16 * (lenS.eval env).toNat ≤ 9223372036854775800) :
    ovf.eval env = true := by
  have hc : (BitVec.ofNat 64 9223372036854775800).toNat = 9223372036854775800 := rfl
  have hx : (BinOp.apply .shl .W64 (lenS.eval env) (BitVec.ofNat 64 4)).toNat = 16 * (lenS.eval env).toNat := by
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hu : (!CmpOp.apply .ult .W64 (BinOp.apply .shl .W64 (lenS.eval env) (BitVec.ofNat 64 4))
      (BitVec.ofNat 64 9223372036854775800) && !CmpOp.apply .eq .W64 (BinOp.apply .shl .W64 (lenS.eval env)
      (BitVec.ofNat 64 4)) (BitVec.ofNat 64 9223372036854775800)) = false := by
    rcases Nat.lt_or_eq_of_le h with hlt | heq
    · have e : CmpOp.apply .ult .W64 (BinOp.apply .shl .W64 (lenS.eval env) (BitVec.ofNat 64 4))
          (BitVec.ofNat 64 9223372036854775800) = true := by
        simp only [CmpOp.apply, low_W64, BitVec.ult, hx, hc, decide_eq_true_eq]
        exact hlt
      rw [e]
      rfl
    · have e : CmpOp.apply .eq .W64 (BinOp.apply .shl .W64 (lenS.eval env) (BitVec.ofNat 64 4))
          (BitVec.ofNat 64 9223372036854775800) = true := by
        simp only [CmpOp.apply, low_W64, beq_iff_eq]
        exact BitVec.eq_of_toNat_eq (by rw [hx, hc]; exact heq)
      rw [e, Bool.not_true, Bool.and_false]
  have hv : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (lenS.eval env) (BitVec.ofNat 64 60))
      (BitVec.ofNat 64 0) = true := by
    simp only [CmpOp.apply, low_W64, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl]
    rw [show (lenS.eval env).ushiftRight 60 = lenS.eval env >>> 60 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  simp only [ovf, s16, SBool.eval, Sym.eval]
  refine (AllocZeroed.orflags _ _ _ _).trans ?_
  rw [hu, hv]
  rfl


def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- What every point from the join to the loop keeps: the block `p` (dangling for an empty slice, else fresh and
live), every other byte outside the registry and the stack as at the entry, the caller's frame words. -/
structure Own (m : MachineData) (p : BitVec 64) (d : MachineData) : Prop where
  own : lenOf m ≠ 0 → p ≠ 0 ∧ Fresh m.dmem d.dmem p (16 * lenOf m) ∧ Adds m.dmem d.dmem p (16 * lenOf m)
  z : lenOf m = 0 → p = 8#64 ∧ Same m.dmem d.dmem
  f : SameOutside m.dmem d.dmem (fun q => InRange p (16 * lenOf m) q ∨ InRange base size q ∨
    InRange (W m) (stack + 296) q)
  cf : CallFrame m (R 80 m) (ws m) d

end

end

end X86.Pilot.FromIterGp
