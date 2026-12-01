module

public import X86.Pilot.FromIter4Walks
public import X86.Pilot.GrowNNReserve
public import X86.Pilot.AllocZeroed
public import X86.Pilot.SpecExtendTail
public import X86.Pilot.FromElemUsize

/-!
# `Vec<E>::from_iter` over a slice of `F128`: the contract

`slice.iter().map(to_scalar).collect()` (`stable_lean_vm_core::cpu`, `to_scalar` a copy of the 16 bytes): a trap when
the slice's byte length exceeds `isize::MAX - 7`; `Vec { cap: n, ptr, len: 0 }` on the stack, `ptr` dangling (8) for
an empty slice, else `__rust_alloc(16 n, 8)` (a trap on null); `reserve(&v, n)` (no growth: `cap - len = n`); a loop
moving each element; `v` moved to `out`. The precondition, the postcondition, the numbers of the stack.
-/

namespace X86.Pilot.FromIter4

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit

@[expose] public section

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def srcOf (m : MachineData) : BitVec 64 := reg m .rsi
/-- The slice's byte length. -/
def lenOf (m : MachineData) : Nat := (reg m .rdx - reg m .rsi).toNat
def cntOf (m : MachineData) : Nat := lenOf m / 16
/-- The vector built on the stack. -/
def slot (m : MachineData) : BitVec 64 := R 80 m + BitVec.ofNat 64 16
/-- The vector's pointer, as `out` holds it at the return. -/
def blk (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(40, reg m .rbx), (48, reg m .r12), (56, reg m .r13), (64, reg m .r14), (72, reg m .r15),
    (80, word m.dmem (rspOf m))]

/-- Both words of element `t` of `d`'s buffer at `p` are those of element `t` of the slice at `s` in `d0`. -/
def Moved (d0 d : DataMem) (s p : BitVec 64) (t : Nat) : Prop :=
  ∀ j < 2, word d (p + BitVec.ofNat 64 (16 * t + 8 * j)) = word d0 (s + BitVec.ofNat 64 (16 * t + 8 * j))

section
variable [AllocModel]

/-- The stack: `reserve`'s window, then the frame, `stack + 296` bytes below RSP, then the return address. -/
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 296)

/-- The precondition: the stack data memory, not wrapping, apart from the registry, aligned as at a call; the slice
from RSI to RDX, at most `isize::MAX` bytes (a Rust slice), whole 16-byte elements, data memory, apart from the stack,
the registry and `out`; `out`'s 24 bytes data memory, not wrapping, apart from the stack and the registry; DF clear. -/
structure Pre (m : MachineData) : Prop where
  sp : stack + 296 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W m) (stack + 304)
  wNw : NoWrap (W m) (stack + 304)
  wG : Apart (W m) (stack + 304) base size
  le : (srcOf m).toNat ≤ (reg m .rdx).toNat
  l63 : lenOf m < 2 ^ 63
  l16 : lenOf m % 16 = 0
  sMap : Mapped m.dmem (srcOf m) (lenOf m)
  sW : Apart (srcOf m) (lenOf m) (W m) (stack + 304)
  sG : Apart (srcOf m) (lenOf m) base size
  sO : Apart (srcOf m) (lenOf m) (outOf m) 24
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W m) (stack + 304)
  oG : Apart (outOf m) 24 base size
  df : m.df = false

/-- The postcondition: `out` is `Vec { cap: n, ptr, len: n }`, `ptr` dangling (8) for an empty slice with the registry
the same, else a fresh block of `16 n` bytes in the registry holding the slice's elements; every byte outside `out`,
the block, the registry and the stack below the return address as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = BitVec.ofNat 64 (cntOf m) ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (cntOf m) ∧
    (lenOf m = 0 → blk m m' = 8#64 ∧ Same m.dmem m'.dmem) ∧
    (lenOf m ≠ 0 → blk m m' ≠ 0 ∧ Fresh m.dmem m'.dmem (blk m m') (lenOf m) ∧
      Adds m.dmem m'.dmem (blk m m') (lenOf m) ∧ ∀ t < cntOf m, Moved m.dmem m'.dmem (srcOf m) (blk m m') t) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (blk m m') (lenOf m) q ∨
      InRange base size q ∨ InRange (W m) (stack + 296) q) ∧ Saved m m'

theorem lenOf_eq {m : MachineData} (h : Pre m) : lenOf m = (reg m .rdx).toNat - (srcOf m).toNat := by
  unfold lenOf
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h.le)]
  rfl

/-- The numbers of the stack and the slice. -/
theorem fz {m : MachineData} (h : Pre m) :
    (W m).toNat = (rspOf m).toNat - (stack + 296) ∧ (R 80 m).toNat = (rspOf m).toNat - 80 ∧
      (slot m).toNat = (rspOf m).toNat - 64 ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧
      (srcOf m).toNat + lenOf m ≤ 2 ^ 64 := by
  have h0 := h.sp
  have h1 := h.wNw
  have hl := lenOf_eq h
  have hd := (reg m .rdx).isLt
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

omit [AllocModel] in
theorem r88 (m : MachineData) : R 80 m + BitVec.ofNat 64 88 = rspOf m + 8#64 := by
  unfold R
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [AllocModel] in
theorem hsl (m : MachineData) (o : Nat) : R 80 m + BitVec.ofNat 64 (16 + o) = slot m + BitVec.ofNat 64 o := by
  unfold slot; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [AllocModel] in
theorem lenS_eval [Labels] {E : Env} : (lenS.eval E) = E.regs .rdx - E.regs .rsi := by
  simp only [lenS, Sym.eval, BinOp.apply, low_W64, ext_W64]

omit [AllocModel] in
theorem shr4 (x : BitVec 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 4) = BitVec.ofNat 64 (x.toNat / 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  rw [show x.ushiftRight 4 = x >>> 4 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]
  have := x.isLt
  omega

omit [AllocModel] in
theorem cntS_eval [Labels] {m : MachineData} {R : List (BitVec 64 × Nat)} {v : Nat → BitVec 64} {r : BitVec 64} :
    cntS.eval (Env.ofMachine m R v r) = BitVec.ofNat 64 (cntOf m) := by
  show BinOp.apply .shr .W64 (lenS.eval (Env.ofMachine m R v r)) (BitVec.ofNat 64 4) = _
  rw [shr4, lenS_eval]
  rfl

variable [XHostV]

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- What every point from the join to the loop keeps: the block `p` (dangling for an empty slice, else fresh and
live), every other byte outside the registry and the stack as at the entry, the caller's frame words. -/
structure Own (m : MachineData) (p : BitVec 64) (d : MachineData) : Prop where
  own : lenOf m ≠ 0 → p ≠ 0 ∧ Fresh m.dmem d.dmem p (lenOf m) ∧ Adds m.dmem d.dmem p (lenOf m)
  z : lenOf m = 0 → p = 8#64 ∧ Same m.dmem d.dmem
  f : SameOutside m.dmem d.dmem (fun q => InRange p (lenOf m) q ∨ InRange base size q ∨
    InRange (W m) (stack + 296) q)
  cf : CallFrame m (R 80 m) (ws m) d

end

end

end X86.Pilot.FromIter4
