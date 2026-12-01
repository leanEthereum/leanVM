module

public import X86.Pilot.DRdAcc
public import X86.Pilot.DRdAbs
public import X86.Pilot.Reserve
public import X86.Pilot.GrowOne
public import X86.Code.F.Absorb_b294ecf2
public import X86.Code.F.Reserve_7affa5a9
public import X86.Code.F.Grow_one_24935e26
public import X86.Code.F.Multilinear_fold_85cb3a14
public import X86.Code.F.Keccak256_keccak_f_eceb2b89
import all X86.Pilot.DRdWalks
public meta import X86.Code.F.Deferred_round_58de4d22
public meta import X86.Sym

/-!
# `round`'s loop: a turn, and `absorb(g1)` after the last

`turn`: from the head with pairs `0..i` summed, the next head, or after the last pair `absorb(g1)` (tag 1) returned at
124 (`A124`). The bounds checks' traps are excluded by `m`'s length.
-/

namespace X86.Pilot.DRd

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)
open X86.Pilot.DRdWalks X86.Code.F.Deferred_round_58de4d22
open X86.Pilot.LayerMulAdd (tV tVal tV_val)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The callees' contracts. -/
structure Calls : Prop where
  ab : Spec (Labels.label X86.Code.F.Absorb_b294ecf2.sym) FsAbsorb.Pre FsAbsorb.Post
  kf : Spec (Labels.label X86.Code.F.Keccak256_keccak_f_eceb2b89.sym) Permute.Pre Permute.Post
  rs : Spec (Labels.label X86.Code.F.Reserve_7affa5a9.sym) (Reserve.PreNN 8 16) (Reserve.Post 8 16)
  go : Spec (Labels.label X86.Code.F.Grow_one_24935e26.sym) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16)
  fo : Spec (Labels.label X86.Code.F.Multilinear_fold_85cb3a14.sym) MlFold.Pre MlFold.Post
  fr : Spec (Labels.label "free") FreePre FreePost

/-- After `absorb(g1)`, at 124. -/
structure A124 (k K : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 124)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  cf : CallFrame m (B m) (ws m) st.data
  p1 : P1 K m st.data.dmem
  r13 : reg st.data .r13 = selfOf m
  r15 : reg st.data .r15 = ADModel.lo (msg m).1
  rbx : reg st.data .rbx = ADModel.hi (msg m).1
  r14 : reg st.data .r14 = ADModel.lo (msg m).2
  r12 : reg st.data .r12 = ADModel.hi (msg m).2
  fs : fsOf st.data.dmem (selfOf m) = obs (fsOf m.dmem (selfOf m)) (msg m).1
  g0 : word st.data.dmem (selfOf m) = 0

variable {K : Nat} {m : MachineData}

/-- `u`'s and `m`'s blocks. -/
theorem um_blk (hpre : Pre K m) :
    blkR m.dmem (uOf m) 16 = (ptrAt m.dmem (uOf m), capAt m.dmem (uOf m) * 16) ∧
      blkR m.dmem (mOf m) 16 = (ptrAt m.dmem (mOf m), capAt m.dmem (mOf m) * 16) ∧
      2 ≤ lenAt m.dmem (uOf m) ∧ lenAt m.dmem (uOf m) ≤ capAt m.dmem (uOf m) ∧
      2 * (lenAt m.dmem (uOf m) / 2) ≤ lenAt m.dmem (mOf m) ∧ lenAt m.dmem (mOf m) ≤ capAt m.dmem (mOf m) ∧
      capAt m.dmem (uOf m) * 16 < 2 ^ 63 ∧ capAt m.dmem (mOf m) * 16 < 2 ^ 63 := by
  have hu := hpre.rd.vec (uOf m) (by simp [hdrs])
  have hm := hpre.rd.vec (mOf m) (by simp [hdrs])
  have h2 := hpre.u2
  have hl := hpre.rd.len
  have e1 := hu.le
  have e2 := hm.le
  refine ⟨?_, ?_, h2, e1, hl, e2, hu.capOk, hm.capOk⟩
  · unfold blkR blkAt; rw [ite_eq_right (show ¬capAt m.dmem (uOf m) = 0 by omega)]
  · unfold blkR blkAt; rw [ite_eq_right (show ¬capAt m.dmem (mOf m) = 0 by omega)]

end

end

end X86.Pilot.DRd
