module

public import X86.Pilot.NodeAggPlan3
import all X86.Pilot.NodeAggWalksPlan
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the leanXMSS region (383 to 398), `Plan1Ok`

Walk `wP383` (the leanSPHINCS claims' length and capacity to 72 and 160, the arguments) to `Region::plan`'s call;
`after_plan1`.
-/

namespace X86.Pilot.NodeAggPlan

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- The walk's frame is safe. -/
theorem limP_safe (hpre : Pre K Kc F m) {d : DataMem} : SafeP m d (InLim m limP) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  intro q hx
  obtain ⟨p, hp, a, b⟩ := hx
  simp only [limP, List.mem_cons, List.not_mem_nil, or_false] at hp
  have : (R0 m).toNat + 24 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 200 := by
    rcases hp with rfl | rfl | rfl <;> (dsimp only at a b; omega)
  refine .inl ⟨win_some hpre (by omega) (by omega), ?_⟩
  unfold OkP
  rcases hp with rfl | rfl | rfl <;> (dsimp only at a b; omega)

/-- Walk `wP383`'s environment: the frame. -/
abbrev E383 (k : Nat) (m : MachineData) (st : MachineState) : Env :=
  Env.ofMachine st.data [(R0 m, 1424)] (fun _ => 0) (Host.addrOf (k + 398)).toBitVec

theorem env383 (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) : (E383 k m st).WF := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hR := r0_map hpre hB.ko
  env_with [hR] [h1, h2, h3, hw, hr, h8]

/-- **The leanXMSS region** (383 to 398). -/
theorem plan1Ok : Plan1Ok F k K Kc D := by
  intro hp hc m hpre st hA
  have hB := hA.bd
  have hL := hA.inv.2
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hal := hpre.al
  have hwf := env383 (k := k) hpre hB
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have hm : Match (E383 k m st) P383 st.data := by match_with using [P383] [hrsp] [hr, hal, h1, h2]
  have hR := r0_map hpre hB.ko
  have hM := hL.mem
  have hl960 : (E383 k m st).load 0 960 8 = BitVec.ofNat 64 (nRs m) := by
    rw [load_eq (r := 0) rfl hR.1 (by omega), r0_fa]
    have := hM.cap
    unfold PushKit.capAt at this
    rw [← this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hl40 : (E383 k m st).load 0 40 8 = word st.data.dmem (fa m 312) := by
    rw [load_eq (r := 0) rfl hR.1 (by omega), r0_fa]
    exact hM.ws (8, word st.data.dmem (fa m 312)) (by simp)
  have hl48 : (E383 k m st).load 0 48 8 = reg m .rcx := by
    rw [load_eq (r := 0) rfl hR.1 (by omega), r0_fa]
    exact hM.ws (16, reg m .rcx) (by simp)
  ok_split wP383_ok with k0 ax0 bx0 cx0 dx0 si0 di0 sp0 r80 r90 r140 r150 l24 l104 l192 ww0 rg0
  refine walk_then hp wP383 hwf ?_ hA.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  intro st1 hl
  have hm1 := hl.1
  have hpc1 := hl.2.2
  clear hl
  dsimp -failIfUnchanged only at hm1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m limP) := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hS := limP_safe (d := st.data.dmem) hpre
  have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_lim hpre hf1 (by decide)
  have h312 : word st1.data.dmem (fa m 312) = word st.data.dmem (fa m 312) :=
    fwordP hpre hB.ko hS hf1 (by omega) (by omega)
  have hbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := reg_all hm1 k0 (q := .rbp) (by simp)
  refine after_plan1 hc hpre ⟨hB, hf1, hk1, (reg_of hm1 sp0).trans (eval_ptr rfl 24), hm1.df,
    (reg_of hm1 di0).trans ((eval_ptr rfl 416).trans (r0_fa m 384)), (reg_of hm1 si0).trans rfl,
    (reg_of hm1 dx0).trans hbp.symm, (reg_of hm1 cx0).trans hL.rbx, (reg_of hm1 r80).trans (hl40.trans h312.symm),
    (reg_of hm1 r90).trans hl48, (reg_of hm1 bx0).trans hl48, (reg_all hm1 k0 (q := .r12) (by simp)).trans hL.r12,
    (reg_of hm1 r140).trans ((eval_ptr rfl 416).trans (r0_fa m 384)), (reg_of hm1 r150).trans (hl40.trans h312.symm),
    hA.inv.1, ?_⟩ hpc1
  rw [hbp]
  refine ⟨m362_keepP hpre hM hB.ko hS hf1 hk1 fun q _ => hlv q, rawS_keepP hpre hM hB.ko hS hf1 hL.raw, ?_, ?_⟩
  · rw [← r0_fa m 72, hm1.word hwf (r := 0) (sz' := 1424) (by rw [rg0]; rfl) rfl (by omega), l104]
    exact hL.r8
  · rw [← r0_fa m 160, hm1.word hwf (r := 0) (sz' := 1424) (by rw [rg0]; rfl) rfl (by omega), l192]
    exact hl960

end

end X86.Pilot.NodeAggPlan
