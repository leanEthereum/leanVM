module

public import X86.Pilot.BSZero1

/-!
# `deferred::bytecode_sums`: the zero point's branch, `reserve`

`z159`: walk `w159` (`malloc`'s null refuted, `Vec { cap: 1024, ptr, len: 0 }` at the frame's 16), `reserve(1024)`
(`Reserve_2`, no growth) by its contract, to `A169`.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

variable [XHost] [AllocModel]

omit [XHost] [AllocModel] in
theorem ws_av40 (m : MachineData) : wordsAvoid (ws m) 0 240 [(0, 8, 40)] = true := rfl

/-- `reserve`'s window from the frame's base plus 8 lies in the stack. -/
theorem rwin_ok {D : Nat} {m d : MachineData} (hpre : Pre D m) (hk : Kept m.dmem d.dmem)
    (hsp : rspOf d = B m + BitVec.ofNat 64 8) :
    (Reserve.W d).toNat = (rspOf m).toNat - 224 - (stack + 216) ∧ Mapped m.dmem (Reserve.W d) (stack + 224) ∧
      Mapped d.dmem (Reserve.W d) (stack + 224) ∧ NoWrap (Reserve.W d) (stack + 224) ∧
      Apart (Reserve.W d) (stack + 224) base size := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  have hk0 : stack + 448 ≤ Kw D + 224 := by unfold Kw; omega
  have hs : (rspOf d).toNat = (rspOf m).toNat - 224 := by rw [hsp, fa0 hpre (by decide)]; omega_only [h0, hk0]
  have hwn : (Reserve.W d).toNat = (rspOf m).toNat - 224 - (stack + 216) := by
    unfold Reserve.W; rw [toNat_below (by omega_only [hs, h0, hk0]), hs]
  obtain ⟨hm0, hn⟩ := part_ok hpre.wMap hpre.wNw (Kept.refl _) (b := Reserve.W d) (n := stack + 224)
    (by omega_only [hwn, hW, h0, hk0]) (by omega_only [hwn, hW, h0, hk0])
  refine ⟨hwn, hm0, hm0.of_kept hk, hn, ?_⟩
  have g := hpre.wG
  unfold Apart at g ⊢
  omega_only [g, hwn, hW, h0, hk0]

/-- **`reserve(1024)`**: to `A169`. -/
theorem z159 {k D : Nat} (hp : Placed code k) (hc : Calls D) {m : MachineData} (hpre : Pre D m) {p : BitVec 64}
    (st : MachineState) (h : A159 k D m p st) : Eventually stepX (A169 k D m p) st := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.zf.cf.kept
  have hk0 : stack + 448 ≤ Kw D + 224 := by unfold Kw; omega
  let E := Env.ofMachine st.data [(B m, 240)] (fun _ => 0) (Host.addrOf (k + 169)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.zf.rsp
  have hm : Match E S159 st.data := by match_with using [S159] [hrsp] [hal]
  ok_split w159_ok with a0cs a0kp a0sp a0mem a0rg a1kp a1bx a1si a1di a1sp a1r14 a1ra l32 l24 l16 a1ww a1rg
  walk_open hp w159 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
        (BitVec.ofNat 64 0) = true := hc1.1
    rw [andZ, eqN, h.rax] at hc
    exact h.bk.ne (BitVec.eq_of_toNat_eq (by simpa using hc))
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm : Kept m.dmem st1.data.dmem := hk.trans hk1
  have hfr1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 232) := by
    have hf1 := hm1.sameOutside_range hwf a1ww (r := 0) (sz := 240) (lo := 8) (hi := 40) rfl
      (hBn.mono (by decide)) (by decide)
    refine hf1.mono fun q hq => ?_
    rw [inRange_iff (by rw [fa0 hpre (by decide)]; omega_only [h0, h1, hk0]), fa0 hpre (by decide)] at hq
    rw [inRange_iff (by omega_only [hB, h0, h1, hk0]), hB]
    omega_only [hq]
  have hcf1 : CallFrame m (B m) (ws m) st1.data :=
    X86.Cfg.CallFrame.walk1 h.zf.cf hm1 hwf a1ww (r := 0) (sz := 240) rfl (ws_av40 m) rfl
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := (reg_of hm1 a1sp).trans (eval_ptr rfl 8)
  have hdi1 : reg st1.data .rdi = B m + BitVec.ofNat 64 16 := (reg_of hm1 a1di).trans (eval_ptr rfl 16)
  have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 1024 := reg_of hm1 a1si
  have hw : ∀ o, o + 8 ≤ 240 → word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym w159.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 240) (by rw [a1rg]; rfl) rfl ho
  have w16 : word st1.data.dmem (B m + BitVec.ofNat 64 16) = BitVec.ofNat 64 1024 := by rw [hw 16 (by decide), l16]; rfl
  have w24 : word st1.data.dmem (B m + BitVec.ofNat 64 24) = p := by rw [hw 24 (by decide), l24]; exact h.rax
  have w32 : word st1.data.dmem (B m + BitVec.ofNat 64 32) = 0 := by rw [hw 32 (by decide), l32]; rfl
  obtain ⟨hwn, hwm0, hwm, hwnw, hwg⟩ := rwin_ok hpre hkm hsp1
  have hF := h.bk.fresh
  have hFn := hF.1
  unfold NoWrap at hFn
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_frame hpre hfr1
  have hSm : Mapped m.dmem (B m + BitVec.ofNat 64 16) 24 := (part_ok hBm hBn (Kept.refl _) (b := B m +
    BitVec.ofNat 64 16) (n := 24) (by rw [fa0 hpre (by decide)]; omega_only [hB, h0, hk0])
    (by rw [fa0 hpre (by decide)]; omega_only [hB, h0, hk0])).1
  have hSn : NoWrap (B m + BitVec.ofNat 64 16) 24 := by
    unfold NoWrap; rw [fa0 hpre (by decide)]; omega_only [h0, h1, hk0]
  have hsw : Apart (B m + BitVec.ofNat 64 16) 24 (Reserve.W st1.data) (stack + 224) := by
    unfold Apart; rw [fa0 hpre (by decide), hwn]; omega_only [h0, hk0]
  have hsg : Apart (B m + BitVec.ofNat 64 16) 24 base size := by
    have g := hBg
    unfold Apart at g ⊢
    rw [fa0 hpre (by decide)]
    rw [hB] at g
    omega_only [g, h0, hk0]
  have hself : Reserve.selfOf st1.data = B m + BitVec.ofNat 64 16 := hdi1
  have hP : Reserve.PreNN 8 16 st1.data := by
    refine ⟨⟨?_, ?_, ?_, hwm, hwnw, hwg, ?_, hself ▸ hSn, hself ▸ hsg, hself ▸ hsw, ?_, ?_⟩, ?_⟩
    · unfold Reserve.capOf Reserve.selfOf; rw [hdi1, w16]; decide
    · rw [hsp1, fa0 hpre (by decide)]; omega_only [h0, hk0]
    · rw [hsp1, fa0 hpre (by decide)]; have := hpre.al; omega_only [this, h0, hk0]
    · unfold Reserve.selfOf; rw [hdi1]; exact hSm.of_kept hkm
    · intro _
      unfold Reserve.capOf Reserve.ptrOf Reserve.selfOf
      rw [hdi1, w16, BitVec.add_assoc, ← BitVec.ofNat_add, w24]
      refine ⟨h.bk.ne, by rw [hl1]; exact h.bk.lv, (hF.2.2.1).of_kept hk1, hF.1, hF.2.2.2,
        fresh_apart hF (by decide) hwm0 (by omega) hwnw, fresh_apart hF (by decide) hSm (by decide) hSn⟩
    · exact hcf1.df.trans hpre.df
    · intro hg
      exfalso
      unfold Reserve.grows Reserve.addOf Reserve.selfOf at hg
      rw [hdi1, w16, BitVec.add_assoc, ← BitVec.ofNat_add, w32, hsi1] at hg
      exact absurd hg (by decide)
  have hng : ¬Reserve.grows st1.data := fun hg => by
    unfold Reserve.grows Reserve.addOf Reserve.selfOf at hg
    rw [hdi1, w16, BitVec.add_assoc, ← BitVec.ofNat_add, w32, hsi1] at hg
    exact absurd hg (by decide)
  have hwn' : (Reserve.W st1.data).toNat + (stack + 216) ≤ 2 ^ 64 := by
    have := hwnw; unfold NoWrap at this; omega_only [this]
  have hQ : ∀ d', Reserve.Post 8 16 st1.data d' → SameOutside st1.data.dmem d'.dmem
      (InRange (Reserve.W st1.data) (stack + 216)) ∧ Saved st1.data d' := by
    intro d' hq
    obtain ⟨hn, -, hso⟩ := hq
    obtain ⟨-, hf⟩ := hn hng
    refine ⟨hf, hso.1, fun q hq => ?_, hso.2.2⟩
    by_cases hin : InRange (Reserve.ptrOf st1.data) (Reserve.osz 16 st1.data) q
    · rw [hf q fun hw' => ?_]
      · exact hq
      · unfold Reserve.osz Reserve.capOf Reserve.ptrOf Reserve.selfOf at hin
        rw [hdi1, w16, BitVec.add_assoc, ← BitVec.ofNat_add, w24] at hin
        have e : (if (BitVec.ofNat 64 1024).toNat = 0 then 0 else (BitVec.ofNat 64 1024).toNat * 16) = 16384 := by
          decide
        rw [e] at hin
        obtain ⟨i, hi, rfl⟩ := DispatchAlloc.inRange_rep hin
        have ha := fresh_apart hF (by decide) hwm0 (by omega) hwnw
        unfold Apart at ha
        rw [inRange_iff hwn', toNat_add_ofNat _ _ (by omega_only [hFn, hi])] at hw'
        omega_only [hw', ha, hi]
    · exact hso.2.1 q hin hq
  have hwk : ∀ o, 16 ≤ o → o + 8 ≤ 240 → ∀ q, InRange (Reserve.W st1.data) (stack + 216) q →
      q.toNat < (B m + BitVec.ofNat 64 o).toNat ∨ (B m + BitVec.ofNat 64 o).toNat + 8 ≤ q.toNat := by
    intro o ho1 ho2 q hq
    rw [inRange_iff hwn', hwn] at hq
    rw [fa0 hpre (by omega_only [ho2])]
    omega_only [hq, ho1, h0, hk0]
  refine CallFrame.step (X := InRange (Reserve.W st1.data) (stack + 216)) hcf1 hpc1 hc.rs2 hP hQ ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · intro q hq' j hj hin
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq'
    obtain ⟨hl1, hl2⟩ : 184 ≤ q.1 ∧ q.1 ≤ 232 := by
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [inRange_iff hwn', hwn, fa hpre (by omega_only [hl2, hj])] at hin
    omega_only [hin, hl1, h0, hk0]
  · obtain ⟨hf2, hsv2⟩ := hQ _ hq
    obtain ⟨hsame, -⟩ := hq.1 hng
    have hk12 := hsv2.2.1
    have hkw : ∀ o, 16 ≤ o → o + 8 ≤ 240 → word st2.data.dmem (B m + BitVec.ofNat 64 o) =
        word st1.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho1 ho2 =>
      keepW hf2 (by rw [fa0 hpre (by omega_only [ho2])]; omega_only [h0, h1, ho2, hk0]) (hwk o ho1 ho2)
    refine ⟨hpc2, ⟨rsp_back hsp1 hsp2, hcf2, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨h.bk.ne, ⟨hF.1, hF.2.1, (hF.2.2.1.of_kept hk1).of_kept hk12, hF.2.2.2⟩,
        by rw [hsame, hl1]; exact h.bk.lv⟩,
      ⟨by rw [hkw 16 (by decide) (by decide)]; exact w16, by rw [hkw 24 (by decide) (by decide)]; exact w24,
        by rw [hkw 32 (by decide) (by decide)]; exact w32⟩, ?_, ?_, h.z⟩
    · refine (h.zf.fr.trans (hfr1.trans hf2)).mono fun q hq => ?_
      rcases hq with hq | hq | hq
      · exact hq
      · exact .inl (frame_in hpre hq)
      · refine .inl ?_
        rw [inRange_iff hwn', hwn] at hq
        rw [inRange_iff (by omega_only [hW, h0, h1, hk0]), hW]
        omega_only [hq, h0, hk0]
    · intro q hq
      rw [hsame, hl1]
      exact h.zf.lv q hq
    · rw [hcs2 _ rfl, reg_all hm1 a1kp (by simp)]; exact h.zf.r12
    · rw [hcs2 _ rfl, reg_all hm1 a1kp (by simp)]; exact h.zf.r13
    · rw [hcs2 _ rfl, reg_all hm1 a1kp (by simp)]; exact h.zf.r15
    · rw [hcs2 _ rfl, reg_of hm1 a1bx]; rfl
    · rw [hcs2 _ rfl, reg_of hm1 a1r14]; exact eval_ptr rfl 16

end

end X86.Pilot.BS
