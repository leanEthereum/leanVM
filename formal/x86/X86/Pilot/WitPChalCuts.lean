module

public import X86.Pilot.WitPChal0

/-!
# `Witness::prove`'s challenges: the cuts between the calls, `ChalOk` from three steps

`ChalOk` (0 to 84) is the prologue (`toA10`), then three steps: **`GrindOk`** (walk `w10` from cut 10: the stack
probe, the assertions, the grind's bits, then `grind`, to 74), **`Smp1Ok`** (walk `w74`, `sample_vec(seg_log)`, to
79), **`Smp2Ok`** (walk `w79`, `sample_vec(LANE_BITS)`, to 84). `chalOk_of` composes them.
-/

namespace X86.Pilot.WitPChal

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.WitPModel
  X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' vecE)
open X86.Pilot.StackOpenModel (Mv)

@[expose] public section

/-- The frame words the challenges write for later: `&self` at 336, `depth` at 184, `segments` at 136, the
instance's pointer at 160, `committed`'s pointer at 208 and length at 192, `64 - slot_log` at 552. -/
structure W74 (m : MachineData) (d : DataMem) : Prop where
  self : fw m d 336 = selfP m
  depth : fw m d 184 = word m.dmem (at' (selfP m) 32)
  seg : fw m d 136 = word m.dmem (at' (selfP m) 40)
  inst : fw m d 160 = instP m
  cmp : fw m d 208 = cmP m
  cmn : fw m d 192 = reg m .r8
  sl : fw m d 552 = BitVec.ofNat 64 (64 - (shapeOf m).slotLog)

variable (C : Callees) (R : Rep C)

section
variable [XHost] [AllocModel]

/-- **Cut 74**, back from the grind: the rest the two challenge vectors on; `ps` in R14, `seg_log` in R15. -/
structure At74 (K k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 74)
  bd : Body K m st
  sep : ∃ dg, Sep K m dg st.data.dmem
  tr : TrW C R m ((Mv.sampleN (shapeOf m).segLog).bind fun seg => (Mv.sampleN laneBits).bind fun rl =>
    fromFirst C (wtE C R m) (shapeOf m) (cmOf m) (instOf m) seg rl) st
  wd : W74 m st.data.dmem
  r14 : reg st.data .r14 = psP m
  r15 : reg st.data .r15 = BitVec.ofNat 64 (shapeOf m).segLog
  rbx : reg st.data .rbx = outP m
  r13 : reg st.data .r13 = word m.dmem (at' (rspOf m) 8)
  rbp : reg st.data .rbp = at' (PB m) 40
  sf : SFr m st.data.dmem
  mks : MkS m st.data.dmem

/-- **Cut 79**, back from `sample_vec(seg_log)`: the segment's challenges `seg` at frame 784, `seg_log` at 32; the
rest the lane's challenges on; the vector's block apart from the transcript. -/
structure At79 (K k : Nat) (m : MachineData) (seg : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 79)
  bd : Body K m st
  sep : ∃ dg, Sep K m dg st.data.dmem
  tr : TrW C R m ((Mv.sampleN laneBits).bind fun rl =>
    fromFirst C (wtE C R m) (shapeOf m) (cmOf m) (instOf m) seg rl) st
  wd : W74 m st.data.dmem
  sv : VecAt st.data.dmem (at' (B m) 784) 16 ∧ vecE st.data.dmem (at' (B m) 784) = seg ∧
    FreshV m st.data.dmem (at' (B m) 784)
  sg : fw m st.data.dmem 32 = BitVec.ofNat 64 (shapeOf m).segLog
  r14 : reg st.data .r14 = psP m
  rbx : reg st.data .rbx = outP m
  r13 : reg st.data .r13 = word m.dmem (at' (rspOf m) 8)
  rbp : reg st.data .rbp = at' (PB m) 40
  sgL : seg.length = (shapeOf m).segLog
  sf : SFr m st.data.dmem
  snp : WitPHead.NPs m st.data.dmem (WitPHead.vb st.data.dmem (at' (B m) 784)).1
    (WitPHead.vb st.data.dmem (at' (B m) 784)).2
  mks : MkS m st.data.dmem

/-- **The probe, the assertions and the grind** (10 to 74). -/
def GrindOk (K k : Nat) : Prop :=
  ∀ m, Pre C R K m → ∀ st, At10 k m st → Eventually stepX (At74 C R K k m) st

/-- **`sample_vec(seg_log)`** (74 to 79). -/
def Smp1Ok (K k : Nat) : Prop :=
  ∀ m, Pre C R K m → ∀ st, At74 C R K k m st → Eventually stepX (fun st' => ∃ seg, At79 C R K k m seg st') st

/-- **`sample_vec(LANE_BITS)`** (79 to 84). -/
def Smp2Ok (K k : Nat) : Prop :=
  ∀ m, Pre C R K m → ∀ seg st, At79 C R K k m seg st →
    Eventually stepX (fun st' => ∃ rl, At84 C R K k m seg rl st') st

/-- **`ChalOk` from its steps.** -/
theorem chalOk_of {K k : Nat} (hp : Placed X86.Code.F.Prove.code k) (hK : 32 ≤ K) (hg : GrindOk C R K k)
    (h1 : Smp1Ok C R K k) (h2 : Smp2Ok C R K k) : ChalOk C R K k := by
  intro m hpre
  refine Eventually.bind (toA10 hp hK hpre) fun st h10 => ?_
  refine Eventually.bind (hg m hpre st h10) fun st h74 => ?_
  refine Eventually.bind (h1 m hpre st h74) fun st ⟨seg, h79⟩ => ?_
  refine Eventually.bind (h2 m hpre seg st h79) fun st ⟨rl, h84⟩ => ?_
  exact .done _ ⟨seg, rl, h84⟩

end

end

end X86.Pilot.WitPChal
