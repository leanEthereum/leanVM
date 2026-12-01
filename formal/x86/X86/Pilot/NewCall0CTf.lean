module

public import X86.Pilot.NewCall0CTq

/-!
# `New_call`: past the replay

`smOf`: the replay's summary at the bus's point. `TF`: what `gen_verify`'s cuts keep of the replay (its result, the
point at frame 480 with its capacity in R14, its pointer at 56 and its length in RBP, the rows' block in RBX, the
announced `log_memory` and rate at 64 and 72); the heights' block is gone.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel X86.Pilot.PushKit

@[expose] public section

/-- The replay's summary with the point `pt`. -/
def smOf (m : MachineData) (i : Nat) (pt : List E) : Sm :=
  ⟨annLo (cIn m i).z 0, (List.range 6).map fun k => annLo (cIn m i).z (k + 1), annLo (cIn m i).z 7, pt⟩

variable [AllocModel] [XHostV]

/-- **Past the replay**: its summary at the point `pt`, the point at 480 (capacity in R14, pointer also at 56,
length in RBP), the rows' block in RBX, `log_memory` and the rate at 64 and 72. -/
structure TF (m : MachineData) (i : Nat) (d0 : DataMem) (pt : List E) (st : MachineState) : Prop where
  rp : rpl (cIn m i) (s0 m i) = some (smOf m i pt)
  vf : VF m d0 480 pt st
  r14 : st.data.regs.get64 .r14 = word st.data.dmem (R m + BitVec.ofNat 64 480)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 pt.length
  w56 : word st.data.dmem (R m + BitVec.ofNat 64 56) = word st.data.dmem (R m + BitVec.ofNat 64 488)
  rw : ∀ k < 6, word st.data.dmem (st.data.regs.get64 .rbx + BitVec.ofNat 64 (8 * k)) = RVKc.c0 (cIn m i).z (k + 1)
  blk : FB d0 st.data.dmem (st.data.regs.get64 .rbx) 48
  w64 : word st.data.dmem (R m + BitVec.ofNat 64 64) = RVKc.c0 (cIn m i).z 0
  w72 : word st.data.dmem (R m + BitVec.ofNat 64 72) = RVKc.c0 (cIn m i).z 7
  w40 : word st.data.dmem (R m + BitVec.ofNat 64 40) = chA m i

/-- **A finished tail is the replay's summary**. -/
theorem rpl_tf {m : MachineData} {i : Nat} {d0 : DataMem} {st : MachineState} {r : List E × WS} {v z : WS}
    (h : TQ m i d0 r v st) (hz : tq6 m i v = some z) (hF : tqF m i z) :
    rpl (cIn m i) (s0 m i) = some (smOf m i r.1) := by
  rw [rpl_tq h, hz, Option.bind_some]
  simp only [hF, ↓reduceIte, smOf]

/-- **A tail failing `finish`'s checks fails the replay**. -/
theorem nr_tf {m : MachineData} {i : Nat} {d0 : DataMem} {st : MachineState} {r : List E × WS} {v z : WS}
    (h : TQ m i d0 r v st) (hz : tq6 m i v = some z) (hF : ¬tqF m i z) : chRes m i = none := by
  refine chRes_none ?_
  rw [rpl_tq h, hz, Option.bind_some]
  simp only [hF, ↓reduceIte]

end

end X86.Pilot.NewCall0CCuts
