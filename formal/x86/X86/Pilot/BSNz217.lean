module

public import X86.Pilot.BSNzWalkKit

/-!
# `deferred::bytecode_sums`: `try_map`, an element's reduction

The walk `w217`, `try_map(B + 112, a + 32 t)` by its contract (`ReduceMap`): slot `t`'s two limbs reduced into the
frame's 112..128, i.e. `sumW m t` (`nz217`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

variable [XHost] [AllocModel]

omit [XHost] [AllocModel] in
theorem addr2 (x : BitVec 64) {a b c : Nat} (h : a + b = c) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

/-- **`try_map`, element `t`**: to `A221`. -/
theorem nz217 {k D : Nat} : Nz217 k D := fun ⟨hp, hc⟩ m hpre w a r t st h => by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.tf.rf.nf.cf.kept
  have hk0 : stack + 1248 ≤ Kw D + 224 := by unfold Kw; omega
  have hlt := h.lt
  have hab := h.tf.rf.bk
  have han := hab.fresh.1
  have haB := fresh_apart hab.fresh (by decide) hBm (by decide) hBn
  have haW := hab.apW hpre (by decide)
  have wn := hpre.wNw
  unfold NoWrap at han wn
  unfold Apart at haB haW
  let E := Env.ofMachine st.data [(B m, 240)] (fun _ => 0) (Host.addrOf (k + 221)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.tf.rf.nf.rsp
  have hm : Match E S217 st.data := by match_with using [S217] [hrsp, h.tf.r13] [hal]
  ok_split w217_ok with c0kp c0di c0sp c0r13 c0r14 c0ra c0ww c0rg
  walk_open hp w217 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm : Kept m.dmem st1.data.dmem := hk.trans hk1
  have hBn' := hBn
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 8) 8) :=
    hm1.sameOutside_range hwf c0ww (r := 0) (sz := 240) (lo := 8) (hi := 16) rfl (hBn'.mono (by decide)) (by decide)
  have hcf1 : CallFrame m (B m) (ws m) st1.data :=
    X86.Cfg.CallFrame.walk1 h.tf.rf.nf.cf hm1 hwf c0ww (r := 0) (sz := 240) rfl (ws_av8 m) rfl
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := (reg_of hm1 c0sp).trans (eval_ptr rfl 8)
  have hdi1 : ReduceMap.outOf st1.data = B m + BitVec.ofNat 64 112 := (reg_of hm1 c0di).trans (eval_ptr rfl 112)
  have hsi1 : ReduceMap.inOf st1.data = a + BitVec.ofNat 64 (32 * t) :=
    (reg_all hm1 c0kp (by simp)).trans h.rsi
  have e8 := fa0 hpre (o := 8) (by decide)
  have hf1W1 : SameOutside st.data.dmem st1.data.dmem (InRange (W D m) (Kw D + 224)) := hf1.mono fun q hq => by
    rw [inRange_iff (by omega_only [wn]), hW]
    rw [inRange_iff (by rw [e8]; omega_only [h0, h1, hk0]), e8] at hq
    omega_only [hq, h0, hk0]
  have hz1 : (ReduceMap.zOf st1.data).toNat = (rspOf m).toNat - 240 := by
    unfold ReduceMap.zOf
    rw [toNat_below (by rw [hsp1, e8]; omega_only [h0, hk0]), hsp1, e8]
    omega_only [h0, hk0]
  have ea : (a + BitVec.ofNat 64 (32 * t)).toNat = a.toNat + 32 * t := toNat_add_ofNat _ _ (by omega_only [han, hlt])
  have e112 := fa0 hpre (o := 112) (by decide)
  have hP : ReduceMap.Pre st1.data := by
    obtain ⟨om, onw⟩ := part_ok hBm hBn hkm (b := B m + BitVec.ofNat 64 112) (n := 16) (by rw [e112, hB]; omega_only [])
      (by rw [e112, hB]; omega_only [])
    obtain ⟨im, inw⟩ := part_ok hab.fresh.2.2.1 hab.fresh.1 hk1 (b := a + BitVec.ofNat 64 (32 * t)) (n := 32)
      (by rw [ea]; omega_only []) (by rw [ea]; omega_only [hlt])
    obtain ⟨zm, znw⟩ := part_ok hpre.wMap hpre.wNw hkm (b := ReduceMap.zOf st1.data) (n := 24)
      (by rw [hz1, hW]; omega_only [h0, hk0]) (by rw [hz1, hW]; omega_only [h0, hk0])
    refine ⟨by rw [hdi1]; exact om, by rw [hdi1]; exact onw, by rw [hsi1]; exact im, by rw [hsi1]; exact inw,
      by rw [hsp1, e8]; omega_only [h0, hk0], zm, znw, ?_, ?_, ?_⟩
    · rw [hdi1, hsi1]; unfold Apart; rw [e112, ea, ← hB]; omega_only [haB, hlt]
    · rw [hdi1]; unfold Apart; rw [e112, hz1]; omega_only [h0, hk0]
    · rw [hsi1]; unfold Apart; rw [ea, hz1]; omega_only [haW, hW, h0, hk0, hlt]
  have hQ : ∀ d', ReduceMap.Post st1.data d' → SameOutside st1.data.dmem d'.dmem (fun p =>
      InRange (ReduceMap.outOf st1.data) 16 p ∨ InRange (ReduceMap.zOf st1.data) 16 p) ∧ Saved st1.data d' :=
    fun d' hq => ⟨hq.2.1, hq.2.2⟩
  have hzn : (ReduceMap.zOf st1.data).toNat + 16 ≤ 2 ^ 64 := by rw [hz1]; omega_only [h0, h1, hk0]
  refine CallFrame.step hcf1 hpc1 hc.tm hP hQ ?_ fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · intro q hq' j hj hin
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq'
    obtain ⟨hl1, hl2⟩ : 184 ≤ q.1 ∧ q.1 ≤ 232 := by
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hdi1] at hin
    rcases hin with hin | hin
    · rw [inRange_iff (by rw [e112]; omega_only [h0, h1, hk0]), e112, fa hpre (by omega_only [hl2, hj])] at hin
      omega_only [hin, hl1, h0, hk0]
    · rw [inRange_iff hzn, hz1, fa hpre (by omega_only [hl2, hj])] at hin
      omega_only [hin, hl1, h0, hk0]
  -- What the walk and `try_map` wrote: the frame's 8..16 and 112..128, the red zone below the frame.
  have hf2 := hq.2.1
  rw [hdi1] at hf2
  have hfW : SameOutside st.data.dmem st2.data.dmem (InRange (W D m) (Kw D + 224)) := (hf1.trans hf2).mono
    fun q hq => by
      rw [inRange_iff (by omega_only [wn]), hW]
      rcases hq with hq | hq | hq
      · rw [inRange_iff (by rw [e8]; omega_only [h0, h1, hk0]), e8] at hq; omega_only [hq, h0, hk0]
      · rw [inRange_iff (by rw [e112]; omega_only [h0, h1, hk0]), e112] at hq; omega_only [hq, h0, hk0]
      · rw [inRange_iff hzn, hz1] at hq; omega_only [hq, h0, hk0]
  have hfo : ∀ o, (16 ≤ o ∧ o + 8 ≤ 112 ∨ 128 ≤ o ∧ o + 8 ≤ 240) →
      word st2.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho => by
    have e1 := fa0 hpre (o := o) (by omega_only [ho])
    refine keepW (hf1.trans hf2) (by omega_only [e1, h0, h1, ho, hk0]) fun q hq => ?_
    rw [e1]
    rcases hq with hq | hq | hq
    · rw [inRange_iff (by rw [e8]; omega_only [h0, h1, hk0]), e8] at hq; omega_only [hq, ho, h0, hk0]
    · rw [inRange_iff (by rw [e112]; omega_only [h0, h1, hk0]), e112] at hq; omega_only [hq, ho, h0, hk0]
    · rw [inRange_iff hzn, hz1] at hq; omega_only [hq, ho, h0, hk0]
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hq.2.2.2.1
  have hsp2' := rsp_back hsp1 hsp2
  refine ⟨hpc2, ⟨h.tf.rf.walk hpre hfW hk2 hsp2' hcf2 fun o ho => hfo o (by omega_only [ho]),
    h.tf.rb.walk hpre hfW hk2, ⟨(hfo 16 (by decide)).trans h.tf.hd.1, (hfo 24 (by decide)).trans h.tf.hd.2.1,
      (hfo 32 (by decide)).trans h.tf.hd.2.2⟩, (hfo 56 (by decide)).trans h.tf.s56,
    (hfo 64 (by decide)).trans h.tf.s64, ?_, ?_, ?_⟩, hlt, fun t' ht' j hj =>
      (h.tf.rb.bk.walkW hpre (by decide) hfW (by omega_only [ht', hlt, hj])).trans (h.res t' ht' j hj),
    fun j hj => ?_, ?_, ?_, ?_⟩
  · rw [hcs2 _ rfl, reg_all hm1 c0kp (by simp)]; exact h.tf.rbp
  · rw [hcs2 _ rfl, reg_of hm1 c0r13]; exact eval_ptr rfl 112
  · rw [hcs2 _ rfl, reg_all hm1 c0kp (by simp)]; exact h.tf.r15
  · have e := hq.1 j hj
    rw [hdi1, hsi1, addr2 _ (show 112 + 8 * j = 112 + 8 * j from rfl),
      addr2 _ (show 32 * t + 16 * j = 32 * t + 8 * (2 * j) by omega),
      addr2 _ (show 32 * t + (16 * j + 8) = 32 * t + 8 * (2 * j + 1) by omega)] at e
    rw [e, sumW, hab.walkW hpre (by decide) hf1W1 (i := 32 * t + 8 * (2 * j)) (by omega_only [hlt, hj]),
      hab.walkW hpre (by decide) hf1W1 (i := 32 * t + 8 * (2 * j + 1)) (by omega_only [hlt, hj]),
      h.tf.rf.av t hlt _ (by omega_only [hj]), h.tf.rf.av t hlt _ (by omega_only [hj])]
  · rw [hcs2 _ rfl, reg_of hm1 c0r14]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 32) = _
    rw [h.rsi]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add_one]
  · rw [hcs2 _ rfl, reg_all hm1 c0kp (by simp)]; exact h.rbx
  · rw [hcs2 _ rfl, reg_all hm1 c0kp (by simp)]; exact h.r12

end

end X86.Pilot.BS
