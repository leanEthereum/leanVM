module

public import X86.Pilot.ADGrind1
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s grind: the clone, its zero nonce, the search's head

The clone at 720 (the lanes copied, the held challenge's word, the count: `fs_clone`), `(0, 0)` absorbed into it with
tag four (`step168`), the search's registers (`step183`): the head `L187` of the batches' loop.
-/

namespace X86.Pilot.ADGrind

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.SampleVecModel
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

theorem fa_off (m : MachineData) (o x : Nat) : fa m o + BitVec.ofNat 64 x = fa m (o + x) := by
  unfold fa; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **A copy of a transcript**: the lanes, the count, a zero held challenge's word. -/
theorem fs_clone {m : MachineData} {d : DataMem} {f : Fs} {o o' : Nat} (hf : FsAtO m d o f)
    (hM : Mapped d (fa m o) 8) (hM' : Mapped d (fa m o') 8) (h0 : word d (fa m o') = 0)
    (hl : ∀ j < 25, word d (fa m (o' + 24 + 8 * j)) = word d (fa m (o + 24 + 8 * j)))
    (hp : word d (fa m (o' + 224)) = word d (fa m (o + 224))) : FsAtO m d o' f := by
  obtain ⟨h1, h2⟩ := hf
  have hg : f.ground = none := by
    rw [← h1]
    show (if ((d.get? (fa m o)).getD 0).toNat % 2 = 1 then _ else none) = none
    exact ite_eq_right (by have := SpongeModel.byte_even_of_word hM h2; omega)
  refine ⟨(fsOf_mk (S := f.state) (n := f.pend) (fun j hj => ?_) (SpongeModel.byte_even_of_word hM' h0) ?_).trans
    (Fs.ext rfl hg.symm rfl), h0⟩
  · have e := ADAbsorb.lane_lanesAt d (fa m o + BitVec.ofNat 64 24) hj
    rw [fa_off, ← Nat.add_assoc, hl j hj, show fa m (o + 24 + 8 * j) =
      fa m o + BitVec.ofNat 64 24 + BitVec.ofNat 64 (8 * j) by rw [fa_off, fa_off], ← e, ← h1]
    rfl
  · rw [fa_off, hp, show fa m (o + 224) = fa m o + BitVec.ofNat 64 224 from (fa_off m o 224).symm, ← h1]
    rfl

/-- The nonce's lane as the binary computes it, `4 n - 4`. -/
theorem lane_eval {p : BitVec 64} (h1 : 1 ≤ p.toNat) (h5 : p.toNat ≤ 5) :
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 p (BitVec.ofNat 64 4)) (BitVec.ofNat 64 18446744073709551612) =
      BitVec.ofNat 64 (4 * p.toNat - 4) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  generalize p.toNat = x at h1 h5
  rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl <;> decide

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- The grind's base: the transcript with `(0, 0)` absorbed, tag four. -/
def fB (m : MachineData) : Fs := ADModel.fsAbsorb (f1 (inOf m)) 0 0 4

/-- The nonce's lane. -/
def lnB (m : MachineData) : Nat := 4 * (fB m).pend.toNat - 4

omit [AllocModel] in
theorem f1_pend (m : MachineData) : (f1 (inOf m)).pend.toNat ≤ 4 := pend_ok m (cells (inOf m))

omit [AllocModel] in
theorem fB_pend (m : MachineData) : 1 ≤ (fB m).pend.toNat ∧ (fB m).pend.toNat ≤ 5 := by
  unfold fB
  rw [pend_fsA (f1_pend m)]
  have := f1_pend m
  split <;> omega

/-- After `absorb` on the clone (183). -/
structure A183 (k K : Nat) (m : MachineData) (st : MachineState) : Prop extends GB K m st where
  pc : st.pc = Host.addrOf (k + 183)
  fs : FsAt m st.data.dmem (f1 (inOf m))
  cl : FsAtO m st.data.dmem 720 (fB m)
  rbx : st.data.regs.get64 .rbx = fa m 512
  r12 : st.data.regs.get64 .r12 = fa m 720
  r13 : st.data.regs.get64 .r13 = fa m 744
  r14 : st.data.regs.get64 .r14 = 0

/-- **The batches' loop** (187) at batch `b`, below the nonce `n`'s. -/
structure L187 (k K : Nat) (m : MachineData) (n b : Nat) (st : MachineState) : Prop extends GB K m st where
  pc : st.pc = Host.addrOf (k + 187)
  fs : FsAt m st.data.dmem (f1 (inOf m))
  cl : FsAtO m st.data.dmem 720 (fB m)
  le : b ≤ n / 64
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (lnB m)
  r13 : st.data.regs.get64 .r13 = fa m 744
  r15 : st.data.regs.get64 .r15 = BitVec.allOnes 64
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (64 * b)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (64 * b)

end

end

end X86.Pilot.ADGrind
