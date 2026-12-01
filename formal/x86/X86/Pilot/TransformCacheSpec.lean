module

public import X86.Pilot.TransformCacheModel
public import X86.Pilot.TransformCacheWalks

/-!
# `transform_in_cache`, the contract

LTO passes `self` in RDI, the block in RSI:RDX, `num_ntts` in RCX, `layer` in R8, `index` in R9. The block is
`num_ntts * 2^r` words, `num_ntts ≥ 1` (as every caller has it), so each half is `num_ntts * 2^(r - 1)` words and the
recursion is `r` deep. Each level's frame is 80 bytes; the precondition maps `80 r + 96` bytes below the return
address and 8 above (`F`). The twiddle rows of layers `layer..layer + r` (`TwRow`), `self`'s fields and `butterfly`'s
table are apart from the block and the stack, so the twiddles stay as they were.
-/

namespace X86.Pilot.TransformCache

open X86.Sym X86.Code.F.Transform_in_cache_c61cfb78
open X86.Pilot.NttButterfly (fwdU fwdV)

@[expose] public section

def selfOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def blkOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def lenOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
def nnOf (m : MachineData) : Nat := (m.regs.get64 .rcx).toNat
def layOf (m : MachineData) : Nat := (m.regs.get64 .r8).toNat
def idxOf (m : MachineData) : BitVec 64 := m.regs.get64 .r9
/-- The depth: the block is `nnOf m * 2 ^ rOf m` words. -/
def rOf (m : MachineData) : Nat := Nat.log2 (lenOf m / nnOf m)
/-- Word `i` of the block. -/
def blkAt (m : MachineData) (i : Nat) : BitVec 64 := blkOf m + BitVec.ofNat 64 (8 * i)
/-- The stack: `80 r + 88` bytes below the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (80 * rOf m + 88)
/-- This level's frame, 88 below the return address. -/
def Bm (m : MachineData) : BitVec 64 := F m + BitVec.ofNat 64 (80 * rOf m)
/-- What the function may write. -/
def Xm (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (blkOf m) (8 * lenOf m) p ∨ InRange (F m) (80 * rOf m + 88) p
/-- The twiddles. -/
def tw (m : MachineData) : Nat → BitVec 64 → BitVec 64 := twv m.dmem (selfOf m)
/-- The block's words at the end. -/
def T (m : MachineData) : Nat → BitVec 64 :=
  tic (tw m) (nnOf m) (rOf m) (layOf m) (idxOf m) (fun i => word m.dmem (blkAt m i))
/-- The caller's words: `num_ntts`, the pushes, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(24, m.regs.get64 .rcx), (40, m.regs.get64 .rbx), (48, m.regs.get64 .r12), (56, m.regs.get64 .r13),
    (64, m.regs.get64 .r14), (72, m.regs.get64 .r15), (80, m.regs.get64 .rbp), (88, word m.dmem (rspOf m))]

/-- Layer `L`'s twiddle row: `twiddle`'s precondition on it, apart from the block and the stack. -/
structure TwRow (d : DataMem) (self : BitVec 64) (L : Nat) (b : BitVec 64) (nb : Nat) (f : BitVec 64) (nf : Nat) :
    Prop where
  st : (startAt d self L).toNat ≤ (word d (self + BitVec.ofNat 64 16)).toNat
  ly : L ≤ (word d (self + BitVec.ofNat 64 16) - startAt d self L).toNat
  rMap : Mapped d (rowAt d self L) (8 * L)
  rNw : NoWrap (rowAt d self L) (8 * L)
  rb : Apart (rowAt d self L) (8 * L) b nb
  rk : Apart (rowAt d self L) (8 * L) f nf

section
variable [XHostV]

/-- `butterfly`'s table. -/
abbrev tbl : BitVec 64 := NttButterfly.tbl

/-- The precondition. -/
structure Pre (m : MachineData) : Prop where
  nn1 : 1 ≤ nnOf m
  shape : lenOf m = nnOf m * 2 ^ rOf m
  lenLt : lenOf m < 2 ^ 60
  bMap : Mapped m.dmem (blkOf m) (8 * lenOf m)
  bNw : NoWrap (blkOf m) (8 * lenOf m)
  kLo : 80 * rOf m + 88 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (F m) (80 * rOf m + 96)
  kNw : NoWrap (F m) (80 * rOf m + 96)
  bk : Apart (blkOf m) (8 * lenOf m) (F m) (80 * rOf m + 96)
  sMap : Mapped m.dmem (selfOf m) 32
  sNw : NoWrap (selfOf m) 32
  sb : Apart (selfOf m) 32 (blkOf m) (8 * lenOf m)
  sk : Apart (selfOf m) 32 (F m) (80 * rOf m + 96)
  rows : ∀ j < rOf m, TwRow m.dmem (selfOf m) (layOf m + j) (blkOf m) (8 * lenOf m) (F m) (80 * rOf m + 96)
  gMap : Mapped m.dmem tbl 16
  gNw : NoWrap tbl 16
  g0 : word m.dmem tbl = BitVec.ofNat 64 VecLanes.G0
  g1 : word m.dmem (tbl + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1
  gb : Apart tbl 16 (blkOf m) (8 * lenOf m)
  gk : Apart tbl 16 (F m) (80 * rOf m + 96)

/-- The postcondition: the block is `transform_in_cache`'s output; every byte but the block's and the stack's below
the return address as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ i < lenOf m, word m'.dmem (blkAt m i) = T m i) ∧ SameOutside m.dmem m'.dmem (Xm m) ∧ Saved m m'

end

/-! ## Numbers -/

theorem rOf_shape {nn s : Nat} (h : 1 ≤ nn) : Nat.log2 (nn * 2 ^ s / nn) = s := by
  rw [Nat.mul_div_cancel_left _ (by omega), Nat.log2_two_pow]

theorem pow_le_mul {nn a b : Nat} (h : a ≤ b) : nn * 2 ^ a ≤ nn * 2 ^ b :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

theorem lt_mul_pow {nn a : Nat} (h : 1 ≤ nn) (ha : 1 ≤ a) : nn < nn * 2 ^ a := by
  have : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
  exact (Nat.lt_mul_iff_one_lt_right (by omega)).mpr (by omega)

theorem fk (m : MachineData) :
    Bm m + BitVec.ofNat 64 88 = rspOf m := by
  rw [Bm, F, BitVec.add_assoc, ← BitVec.ofNat_add, show 80 * rOf m + 88 = 80 * rOf m + 88 from rfl]
  exact below_add _ _

theorem f_nat {m : MachineData} (h : 80 * rOf m + 88 ≤ (rspOf m).toNat) :
    (F m).toNat = (rspOf m).toNat - (80 * rOf m + 88) := toNat_below h

end

end X86.Pilot.TransformCache
