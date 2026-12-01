module

public import X86.Pilot.IsaFromSteps
public import X86.Pilot.FromElemU64
public import X86.Pilot.FromElemUsize

/-!
# `Program::from`: the entry to `vec![0u64; 16 n]` and back

`w0` from the entry (the `popcnt` assert refuted from `n = 2 ^ k`) to the call `vec![0u64; 16 n]` into the frame at
256 (`preFE`), back at 19 (`AtF`): the caller's words, `stacked`'s header, its block `P` fresh, in the registry, zero.
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.MallocKit
open X86.Pilot.ZeroedKit
open X86.Code.F.From_3aa22174

@[expose] public section

/-- `popcnt(2 ^ j) = 1`. -/
theorem pop2 : ∀ j < 64, CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 (BitVec.ofNat 64 (2 ^ j)))
    (BitVec.ofNat 64 1) = true := by decide +kernel

/-- `n << 4`. -/
theorem shl4 (n : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  show n % 2 ^ 64 * 2 ^ 4 % 2 ^ 64 = 16 * n % 2 ^ 64
  omega_only []

section
variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem word_n (m : MachineData) :
    _root_.X86.word m.dmem (compOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nOf m) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm

theorem n_pos {m : MachineData} (hpre : Pre m) : 0 < nOf m := by
  obtain ⟨j, hj⟩ := hpre.pow2
  rw [hj]
  exact Nat.two_pow_pos _

/-- **Back from `vec![0u64; 16 n]`** (19). -/
structure AtF (k : Nat) (m : MachineData) (P : BitVec 64) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 19)
  rsp : rspOf st.data = B G m + BitVec.ofNat 64 16
  rbx : reg st.data .rbx = compOf m
  r12 : reg st.data .r12 = BitVec.ofNat 64 (nOf m)
  r15 : reg st.data .r15 = B G m + BitVec.ofNat 64 256
  cf : CallFrame m (B G m) (pushW m ++ [(72, outOf m)] ++ hdrW m P) st.data
  fr : SameOutside m.dmem st.data.dmem (Xk m)
  p0 : P ≠ 0
  fresh : Fresh m.dmem st.data.dmem P (128 * nOf m)
  lvP : live st.data.dmem P = some (128 * nOf m)
  zero : ∀ i < 16 * nOf m, _root_.X86.word st.data.dmem (P + BitVec.ofNat 64 (8 * i)) = 0
  lv : ∀ q, (m.dmem.get? q).isSome → live st.data.dmem q = live m.dmem q

end

end

end X86.Pilot.IsaFrom
