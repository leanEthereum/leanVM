module

public import X86.Pilot.NodeAggXDone3
import all X86.Pilot.NodeAggWalksRaw
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the raw leanXMSS claims copied (311 to 349), `XDoneOk`

Walk `wR311` (the leanXMSS claims' capacity to 120, the leanSPHINCS count): the layout `ud2` refuted (`nS < 2^57`);
with `nS = 0` to 337 (`from337`), else `__rust_alloc` (`after_allocS`).
-/

namespace X86.Pilot.NodeAggRaw

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- Walk `wR311`'s environment: the frame, the raw leanSPHINCS header. -/
abbrev E311 (k : Nat) (m : MachineData) (st : MachineState) : Env :=
  Env.ofMachine st.data [(R0 m, 1424), (rsH m, 24)] (fun _ => 0) (Host.addrOf (k + 332)).toBitVec

theorem env311 (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) : (E311 k m st).WF := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hR := r0_map hpre hB.ko
  have hx : (rsH m, 24) ∈ roL m := by simp [roL]
  have hX : Mapped st.data.dmem (rsH m) 24 ∧ NoWrap (rsH m) 24 := ⟨ro_kept hpre hB hx, (hpre.roMap _ hx).2⟩
  have aX := (ro_ap hpre hx (by simp)).2.1
  have aY := (ro_ap hpre hx (by simp)).2.2
  unfold Apart at aX aY
  env_with [hR, hX] [h1, h2, h3, hw, hr, h8, aX, aY]

/-- A walk from 311 writing the frame at 120 (and the return address) is safe. -/
theorem safeX_lim (hpre : Pre K Kc F m) {d : DataMem} {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun p => (decide (24 ≤ p.2.1) && decide (p.2.2 ≤ 32)) ||
      (decide (152 ≤ p.2.1) && decide (p.2.2 ≤ 160))) = true) : SafeX m d (InLim m lim) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  intro q hx
  obtain ⟨p, hp, a, b⟩ := hx
  have hq := List.all_eq_true.mp hl p hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq
  refine .inl ⟨win_some hpre (by omega) (by omega), ?_⟩
  unfold OkX
  omega

/-- **The raw leanXMSS claims copied** (311 to 349). -/
theorem xDoneOk : XDoneOk F k K Kc D := by
  intro hp hc m hpre st hA
  have hB := hA.bd
  have hs := hA.inv.1
  have hL := hA.inv.2
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hns := nrs_lt hpre
  have hns' : nRs m < 2 ^ 57 := by omega
  have hnx := nrx_lt hpre
  have hal := hpre.al
  have hwf := env311 (k := k) hpre hB
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have h8' := hL.r8
  have hm : Match (E311 k m st) R311 st.data := by match_with using [R311] [hrsp, h8'] [hr, hal, h1, h2]
  have hX : Mapped st.data.dmem (rsH m) 24 := ro_kept hpre hB (r := (rsH m, 24)) (by simp [roL])
  have hR := r0_map hpre hB.ko
  have hls : (E311 k m st).load 1 16 8 = BitVec.ofNat 64 (nRs m) :=
    (load_eq (r := 1) rfl hX (by decide)).trans (rs_n hpre hB)
  have hlp : (E311 k m st).load 1 8 8 = PushKit.ptrAt m.dmem (rsH m) :=
    (load_eq (r := 1) rfl hX (by decide)).trans (rs_p hpre hB)
  have hlc : (E311 k m st).load 0 960 8 = BitVec.ofNat 64 (nRx m) := by
    rw [load_eq (r := 0) rfl hR.1 (by omega), r0_fa]
    have := hL.mem.cap
    unfold PushKit.capAt at this
    rw [← this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlt : ((E311 k m st).load 1 16 8).toNat < 2 ^ 57 := by
    rw [hls, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hns'
  have h13 : (E311 k m st).regs .r13 = BitVec.ofNat 64 288230376151711743 := hL.r13
  have hz : SBool.eval (E311 k m st) (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 1 16 8) (.lit 6))
      (.bin .shl .W64 (.load 1 16 8) (.lit 6))) (.lit 0)) = decide (nRs m = 0) := by
    simp only [SBool.eval, Sym.eval]
    rw [hls, shl6' hns', andZ, z_iff _ (by omega)]
  have hM0 := m311_of hL
  ok_split wR311_ok with k0 ax0 di0 sp0 r140 r150 l152 ww0 rg0 k1 ax1 si1 di1 sp1 r141 r151 l24 l152' ww1 rg1
  refine walk_then hp wR311 hwf ?_ hA.pc hm ?_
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
  · have hn0 : nRs m = 0 := by
      have h := hc1.1
      dsimp only at h
      rw [hz] at h
      exact of_decide_eq_true h
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 152, 160)]) :=
      frR hm1 hwf ww0 (r := 0) rfl (by decide)
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp0).trans ((eval_ptr rfl 32).trans (r0_g m))
    have hB1 : Body K m st1 := body_r0 hpre hB hf1 (by decide) (hm1.kept hwf) hm1.df hsp1
    have M1 := m311_keep hpre hM0 hB.ko (safeX_lim hpre (by decide)) hf1 (hm1.kept hwf)
      fun q _ => live_lim hpre hf1 (by decide) q
    have w120 : word st1.data.dmem (fa m 120) = BitVec.ofNat 64 (nRx m) := by
      rw [← r0_fa m 120, hm1.word hwf (r := 0) (sz' := 1424) (by rw [rg0]; rfl) rfl (by omega), l152]
      exact hlc
    exact from337 hp hc hpre hpc1 hB1 hs M1 w120 hn0 ((reg_all hm1 k0 (q := .rbx) (by simp)).trans hL.rbx)
      (reg_all hm1 k0 (q := .rbp) (by simp)) ((reg_all hm1 k0 (q := .r12) (by simp)).trans hL.r12)
      ((reg_of hm1 r140).trans hls) ((reg_of hm1 r150).trans hlp)
  · have hn : nRs m ≠ 0 := by
      have h := hc1.1
      dsimp only at h
      rw [hz] at h
      exact of_decide_eq_false h
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 24, 32), (0, 152, 160)]) :=
      frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have M1 := m311_keep hpre hM0 hB.ko (safeX_lim hpre (by decide)) hf1 (hm1.kept hwf)
      fun q _ => live_lim hpre hf1 (by decide) q
    have w120 : word st1.data.dmem (fa m 120) = BitVec.ofNat 64 (nRx m) := by
      rw [← r0_fa m 120, hm1.word hwf (r := 0) (sz' := 1424) (by rw [rg1]; rfl) rfl (by omega), l152']
      exact hlc
    exact after_allocS hp hc hpre hB hpc1 hs M1 hf1 (hm1.kept hwf) hm1.df
      ((reg_of hm1 sp1).trans (eval_ptr rfl 24)) ((reg_of hm1 di1).trans (by
        show BinOp.apply .shl .W64 ((E311 k m st).load 1 16 8) (BitVec.ofNat 64 6) = _
        rw [hls, shl6' hns'])) ((reg_of hm1 si1).trans rfl)
      ((reg_all hm1 k1 (q := .rbx) (by simp)).trans hL.rbx) (reg_all hm1 k1 (q := .rbp) (by simp))
      ((reg_all hm1 k1 (q := .r12) (by simp)).trans hL.r12) ((reg_of hm1 r141).trans hls)
      ((reg_of hm1 r151).trans hlp) w120 hn
  · have h : ovfS.eval (E311 k m st) = false := hc1.1
    rw [ovfS_true hlt h13] at h
    exact absurd h (by decide)

end

end X86.Pilot.NodeAggRaw
