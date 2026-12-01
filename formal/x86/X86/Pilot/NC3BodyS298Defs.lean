module

public import X86.Pilot.NC3BodyIface
public import X86.Pilot.NC3BodyKit2
public import X86.Pilot.NC3Block
public import X86.Pilot.NC3Zero

/-!
# `product::polynomial`'s pool task (`New_call_3`): the `map_sums`' precondition and their return point

`BPS298`: the part of the body's precondition the `map_sums` steps read (the closure, `tasks` with every task of a
block inside it, the maps, `transpose_bytes`' tables; data memory at the entry apart from the stack, the slots and the
registry). `C312`: back from `map_sums` number `v`. `rdIB`: a read-only byte, as `NC3Block.rdI` a word.
-/

namespace X86.Pilot.NC3BodyS298Defs

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC3Model X86.Pilot.NC3Kit X86.Pilot.NC3Entry
open X86.Pilot.NC3BodyModel X86.Pilot.NC3BodyCuts

@[expose] public section

variable [AllocModel] [XHostV]

/-- A read-only range at the entry: data memory, not wrapping, apart from the stack, the slots and the registry. -/
structure RO (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem a n
  nw : NoWrap a n
  k : Apart a n (T0 m) (KN + 8)
  o : Apart a n (outS m) (oN m)
  g : Apart base size a n

/-- What the `map_sums` steps read. -/
structure BPS298 (m : MachineData) : Prop where
  clo : RO m (fcP m) 32
  tks : RO m (tkP m) (16 * (tkN m).toNat)
  tC : Apart (tkP m) (16 * (tkN m).toNat) (fcP m) 32
  tLen : ∀ i, sOf m ≤ i → i < eOf m → hiN m i ≤ (tkN m).toNat
  mPos : 0 < (mN m).toNat
  mLe : (mN m).toNat ≤ 200
  maps : RO m (mpP m) (128 * (mN m).toNat)
  t1 : RO m TransposeBytes.T1 32
  t1At : BytesAt m.dmem TransposeBytes.T1 TransposeBytes.t1Bytes
  t1Al : TransposeBytes.T1.toNat % 32 = 0
  t2 : RO m TransposeBytes.T2 8
  t2At : BytesAt m.dmem TransposeBytes.T2 TransposeBytes.t2Bytes
  t12 : Apart TransposeBytes.T1 32 TransposeBytes.T2 8

/-- Back from `map_sums` number `v` (312). -/
structure C312 (k : Nat) (c : Cf) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bp : BitVec 64) (v : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 312)
  kt : Kt c m i j d0 sp bp st
  acc : Acc c m i (j - loN m i) st.data.dmem sp
  lv : v < 24
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (1024 * (v + 1))
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (38400 - 8 * (v + 1))
  w224 : fw m st.data.dmem 224 = bp + BitVec.ofNat 64 (64 * (v + 1))
  bits : BitsT m j st.data.dmem bp 200 0
  blk : BlkD m j st.data.dmem (v + 1)

/-- **A read-only byte**: a range data memory at the entry, apart from the stack, the slots and the registry, keeps
its bytes through the item. -/
theorem rdIB {c : Cf} {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {st : MachineState}
    (hI : It c m i d0 st) {a : BitVec 64} {n : Nat} (h : RO m a n) {o : Nat} (hon : o < n) :
    st.data.dmem.get? (a + BitVec.ofNat 64 o) = m.dmem.get? (a + BitVec.ofNat 64 o) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  have o0 := hpre.oNw
  have bw := base_nw (self := ‹AllocModel›)
  have hna := h.nw
  have hk := h.k
  have ho := h.o
  have hg := h.g
  unfold NoWrap at o0 hna bw
  unfold Apart KN at hk
  unfold Apart at ho hg
  unfold oN at ho o0
  have hle : 48 * (i - sOf m) ≤ 48 * (eOf m - sOf m) := Nat.mul_le_mul_left _ (by have := hI.lt; omega)
  have ha : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_ofNat _ _ (by omega)
  have hsome : (m.dmem.get? (a + BitVec.ofNat 64 o)).isSome := h.map o hon
  rw [hI.fr _ fun hy => ?_]
  · refine hI.dn.frame _ fun hw => ?_
    rcases hw with hw | hw | hw | hw
    · rw [inRange_iff (by omega), ha] at hw; omega
    · rw [inRange_iff (by unfold KN; omega_only [h5]), ha] at hw; unfold KN at hw; omega
    · rw [inRange_iff bw, ha] at hw; omega
    · rw [hw] at hsome; exact absurd hsome (by decide)
  · rcases hy with hy | hy | hy
    · rw [inRange_iff (by unfold KN; omega_only [h5]), ha] at hy; unfold KN at hy; omega
    · rw [inRange_iff bw, ha] at hy; omega
    · have := hI.k0 _ hsome; rw [hy] at this; exact absurd this (by decide)

/-- A read-only word, by `NC3Block.rdI`. -/
theorem rdIW {c : Cf} {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {st : MachineState}
    (hI : It c m i d0 st) {a : BitVec 64} {n : Nat} (h : RO m a n) {o : Nat} (hon : o + 8 ≤ n) :
    word st.data.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
  NC3Block.rdI hpre hI h.map h.nw h.k h.o h.g hon

end

end X86.Pilot.NC3BodyS298Defs
