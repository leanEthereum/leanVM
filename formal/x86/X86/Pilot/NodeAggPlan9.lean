module

public import X86.Pilot.NodeAggPlan8
import all X86.Pilot.NodeAggWalksPlan2
public meta import X86.Code.F.Node_aggregate_with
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
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- The walks' environment from 398 on: the frame. -/
abbrev E398 (k : Nat) (m : MachineData) (st : MachineState) : Env :=
  Env.ofMachine st.data [(R0 m, 1424)] (fun _ => 0) (Host.addrOf (k + 432)).toBitVec

theorem env398 (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) : (E398 k m st).WF := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hR := r0_map hpre hB.ko
  env_with [hR] [h1, h2, h3, hw, hr, h8]

omit [XHost] in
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

/-- **From 398 to the second plan's return.** -/
theorem from398 (hp : Placed code k) (hc : Calls F Kc D) (hpre : Pre K Kc F m) {st : MachineState}
    (hA : At k K m 398 (IPlan1 F m) st) {Q : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 432) →
      A432 (F := F) K m st.data.dmem (st.data.regs.get64 .rbp) st2 → Eventually stepX Q st2) :
    Eventually stepX Q st := by
  have hB := hA.bd
  have hL := hA.inv.2
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hal := hpre.al
  have hwf := env398 (k := k) hpre hB
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have hr14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 416 := hL.r14.trans (r0_fa m 384).symm
  have hm : Match (E398 k m st) Q398 st.data := by match_with using [Q398] [hrsp, hr14] [hr, hal, h1, h2]
  have hR := r0_map hpre hB.ko
  have hM := hL.mem
  have ld : ∀ o x : Nat, x = o + 32 → o + 40 ≤ 1424 →
      (E398 k m st).load 0 x 8 = word st.data.dmem (fa m o) := fun o x hx ho => by
    rw [load_eq (r := 0) rfl hR.1 (by omega), hx, r0_fa]
  ok_split wQ398_ok with k1 ax1 cx1 dx1 si1 di1 bp1 sp1 r81 r91 r131 r141 l24 l72 l96 l144 l200 l248 l256 l264
    l592 l648 l656 l664 ww1 rg1
  refine walk_then hp wQ398 hwf ?_ hA.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  repeat' apply And.intro
  all_goals
    intro st1 hl
    have hm1 := hl.1
    have hc1 := hl.2.1
    have hpc1 := hl.2.2
    clear hl
    dsimp -failIfUnchanged only at hm1 hc1 hpc1
  · exfalso
    have h : SBool.eval (E398 k m st) (.cmp .eq .W64 (.load 0 416 8) (.lit 18446744073709551615)) = true := hc1.1
    have hv := reg_vec hL.rx.reg (0, 64) (by decide)
    simp only [BitVec.add_zero] at hv
    simp only [SBool.eval, Sym.eval] at h
    rw [ld 384 416 rfl (by omega), cap_ne hv (by decide)] at h
    exact absurd h (by decide)
  · have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m limQ) := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hS := limQ_safe (d := st.data.dmem) hpre
    have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_lim hpre hf1 (by decide)
    have h312 : word st1.data.dmem (fa m 312) = word st.data.dmem (fa m 312) :=
      fwordQ hpre hB.ko hS hf1 (by omega) (by decide)
    have hP : PushKit.ptrAt st1.data.dmem (fa m 928) = PushKit.ptrAt st.data.dmem (fa m 928) := by
      unfold PushKit.ptrAt; rw [fa_add]; exact fwordQ hpre hB.ko hS hf1 (by omega) (by decide)
    have wr : ∀ (o x : Nat) (s : Sym), x = o + 32 → o + 40 ≤ 1424 → loadSym wQ398.S1.mem 0 x 8 = s →
        word st1.data.dmem (fa m o) = s.eval (E398 k m st) := fun o x s hx ho e => by
      rw [← r0_fa m o, ← hx, hm1.word hwf (r := 0) (sz' := 1424) (by rw [rg1]; rfl) rfl (by omega), e]
    refine after_plan2 hc hpre ⟨hB, hf1, hk1, (reg_of hm1 sp1).trans (eval_ptr rfl 24), hm1.df,
      (reg_of hm1 di1).trans ((eval_ptr rfl 416).trans (r0_fa m 384)), (reg_of hm1 si1).trans rfl,
      (reg_of hm1 dx1).trans ((ld 104 136 rfl (by omega)).trans
        ((hM.mem.ws (104, PushKit.ptrAt st.data.dmem (fa m 928)) (by simp)).trans hP.symm)),
      (reg_of hm1 cx1).trans ((ld 72 104 rfl (by omega)).trans hM.w72),
      (reg_of hm1 r81).trans (hL.r15.trans h312.symm), (reg_of hm1 r91).trans hL.rbx,
      (reg_all hm1 k1 (q := .rbx) (by simp)).trans hL.rbx, (reg_all hm1 k1 (q := .r12) (by simp)).trans hL.r12,
      (reg_of hm1 r131).trans (ld 400 432 rfl (by omega)),
      (reg_of hm1 r141).trans ((eval_ptr rfl 416).trans (r0_fa m 384)),
      (reg_all hm1 k1 (q := .r15) (by simp)).trans (hL.r15.trans h312.symm),
      (reg_of hm1 bp1).trans (ld 384 416 rfl (by omega)), ?_, hA.inv.1,
      mp_keepQ hpre hM hB.ko hS hf1 hk1 (fun q _ => hlv q), hL.rx⟩ hpc1 cont
    intro p hp
    simp only [xws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (wr 40 72 _ rfl (by omega) l72).trans (ld 464 496 rfl (by omega))
    · exact (wr 64 96 _ rfl (by omega) l96).trans (ld 408 440 rfl (by omega))
    · exact (wr 112 144 _ rfl (by omega) l144).trans (ld 432 464 rfl (by omega))
    · exact (wr 168 200 _ rfl (by omega) l200).trans (ld 440 472 rfl (by omega))
    · exact (wr 216 248 _ rfl (by omega) l248).trans (ld 392 424 rfl (by omega))
    · exact (wr 224 256 _ rfl (by omega) l256).trans (ld 416 448 rfl (by omega))
    · exact (wr 232 264 _ rfl (by omega) l264).trans (ld 456 488 rfl (by omega))
    · exact wr 560 592 _ rfl (by omega) l592
    · exact (wr 616 648 _ rfl (by omega) l648).trans (ld 472 504 rfl (by omega))
    · exact (wr 624 656 _ rfl (by omega) l656).trans (ld 448 480 rfl (by omega))
    · exact (wr 632 664 _ rfl (by omega) l664).trans (ld 424 456 rfl (by omega))

end

end X86.Pilot.NodeAggPlan
