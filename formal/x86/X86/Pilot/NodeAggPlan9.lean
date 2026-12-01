module

public import X86.Pilot.NodeAggPlan8
import all X86.Pilot.NodeAggWalksPlan2
public meta import X86.Code.F.Node_aggregate_with_457a6d33
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: 398 to the second `Region::plan`'s return (432)

Walk `wQ398`: the leanXMSS region's capacity is no `-1` (the error at 492 refuted), its words to RBP, R13 and the frame,
the arguments; `after_plan2`.
-/

namespace X86.Pilot.NodeAggPlan

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with_457a6d33

@[expose] public section

variable [XHostV] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- The walks' environment from 398 on: the frame. -/
abbrev E398 (k : Nat) (m : MachineData) (st : MachineState) : Env :=
  Env.ofMachine st.data [(R0 m, 1424)] (fun _ => 0) (Host.addrOf (k + 432)).toBitVec

theorem env398 (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) : (E398 k m st).WF := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hR := r0_map hpre hB.ko
  env_with [hR] [h1, h2, h3, hw, hr, h8]

omit [XHostV] in
/-- A vector's capacity word is no `-1`. -/
theorem cap_ne {d : DataMem} {v : BitVec 64} {e : Nat} (h : PushKit.VecAt d v e) (he : 0 < e) :
    CmpOp.apply .eq .W64 (word d v) (BitVec.ofNat 64 18446744073709551615) = false := by
  have hc := h.capOk
  unfold PushKit.capAt at hc
  rw [eqN]
  simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]
  intro e'
  rw [e'] at hc
  have : 18446744073709551615 % 2 ^ 64 * e ≥ 18446744073709551615 := by
    rw [show 18446744073709551615 % 2 ^ 64 = 18446744073709551615 by decide]
    exact Nat.le_mul_of_pos_right _ he
  omega

end

end X86.Pilot.NodeAggPlan
