module

public import X86.Pilot.NewCall0XKit
import all X86.Pilot.NewCall0W4
import all X86.Pilot.NewCall0W5
public meta import X86.Code.F.New_call_8b9d0ddb
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's register-only steps

`s1522`: to the chain values' loop (R14 the layer's values, R15 zero). `s1184`: the error's store.
-/

namespace X86.Pilot.NewCall0XSteps1

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_8b9d0ddb X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0W4 X86.Pilot.NewCall0W5

@[expose] public section

theorem add256 (T : BitVec 64) (a : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 256) (T + BitVec.ofNat 64 a) = T + BitVec.ofNat 64 (a + 256) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem chP_zero (d : DataMem) (T : BitVec 64) (l : Nat) (hs : List ADCallees.Strm) : chP d T l hs 0 = hs := by
  simp only [chP, List.range_zero, List.foldl_nil]

variable [AllocModel]

/-- The frame's environment: region 0 the frame. -/
theorem env0 {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) (ret : BitVec 64) :
    (Env.ofMachine d [(R m, 3392)] (fun _ => 0) ret).WF := by
  obtain ⟨hmR, hnR⟩ := mapR hpre hk
  exact Env.wf_of ⟨⟨hmR, hnR⟩, trivial⟩ (List.pairwise_singleton _ _)

variable [XHostV]

end

end X86.Pilot.NewCall0XSteps1
