module

public import X86.Pilot.BSZeroDefs

/-!
# `deferred::bytecode_sums`: the zero point's branch, `malloc`

`z154`: walk `w154` (`table.len() > 1023`, else the slice's panic), `malloc(16384)` by its contract, to `A159`.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

variable [XHost] [AllocModel]

omit [XHost] [AllocModel] in
theorem ws_av8 (m : MachineData) : wordsAvoid (ws m) 0 240 [(0, 8, 16)] = true := rfl

/-- A frame word misses a callee's frame: data memory, apart from the registry, above its window at 16. -/
theorem word_miss {D : Nat} {m d : MachineData} (hpre : Pre D m) (hk : Kept m.dmem d.dmem) {o j : Nat}
    (ho1 : 16 ≤ o) (h2 : o + j < 240) {lo : BitVec 64} {n : Nat} (hlo : lo.toNat + n ≤ (B m).toNat + 16) :
    ¬(d.dmem.get? (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) = none ∨
      InRange base size (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange lo n (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hk0 : 232 ≤ Kw D + 224 := by unfold Kw; omega
  have e := fa hpre h2
  rintro (hq | hq | hq)
  · have := (hBm.of_kept hk) (o + j) h2
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hq
    rw [hq] at this
    exact absurd this (by decide)
  · have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b0
    unfold Apart at hBg
    rw [inRange_iff b0, e] at hq
    rw [hB] at hBg
    omega_only [hq, hBg, h2, h0, hk0]
  · rw [hB] at hlo
    rw [inRange_iff (by omega_only [hlo, h0, h1, hk0]), e] at hq
    omega_only [hq, hlo, ho1, h2, h0, hk0]

/-- `malloc`'s window from the frame's base plus 8 lies in the stack. -/
theorem win_ok {D : Nat} {m d : MachineData} (hpre : Pre D m) (hk : Kept m.dmem d.dmem)
    (hsp : rspOf d = B m + BitVec.ofNat 64 8) :
    (win d).toNat = (rspOf m).toNat - 224 - stack ∧ Mapped d.dmem (win d) (stack + 8) ∧ NoWrap (win d) (stack + 8) ∧
      Apart (win d) (stack + 8) base size := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  have hk0 : stack + 232 ≤ Kw D + 224 := by unfold Kw; omega
  have hs : (rspOf d).toNat = (rspOf m).toNat - 224 := by rw [hsp, fa0 hpre (by decide)]; omega_only [h0, hk0]
  have hwn : (win d).toNat = (rspOf m).toNat - 224 - stack := by
    unfold win; rw [toNat_below (by omega_only [hs, h0, hk0]), hs]
  obtain ⟨hm, hn⟩ := part_ok hpre.wMap hpre.wNw hk (b := win d) (n := stack + 8) (by omega_only [hwn, hW, h0, hk0])
    (by omega_only [hwn, hW, h0, hk0])
  refine ⟨hwn, hm, hn, ?_⟩
  have g := hpre.wG
  unfold Apart at g ⊢
  omega_only [g, hwn, hW, h0, hk0]

/-- **`malloc(16384)`**: to `A159`. -/
theorem z154 {k D : Nat} (hp : Placed code k) (hc : Calls D) {m : MachineData} (hpre : Pre D m) (st : MachineState)
    (h : Z154 k m st) : Eventually stepX (fun st' => ∃ p, A159 k D m p st') st := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.fx.cf.kept
  have hk0 : stack + 232 ≤ Kw D + 224 := by unfold Kw; omega
  have hbig := hpre.big
  have ht60 := hpre.t60
  let E := Env.ofMachine st.data [(B m, 240)] (fun _ => 0) (Host.addrOf (k + 159)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.fx.rsp
  have hm : Match E S154 st.data := by match_with using [S154] [hrsp] [hal]
  have hr12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (tN m) := h.fx.r12.trans (EqTableSerial.ofNatTo _)
  ok_split w154_ok with a0cs a0kp a0sp a0mem a0rg a1cs a1kp a1di a1sp a1ra a1ww a1rg
  walk_open hp w154 hwf h.pc hm [hr12] [hbig, ht60] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm : Kept m.dmem st1.data.dmem := hk.trans hk1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 8) (16 - 8)) :=
    hm1.sameOutside_range hwf a1ww (r := 0) (sz := 240) (lo := 8) (hi := 16) rfl (hBn.mono (by decide)) (by decide)
  have hfr1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 232) := hf1.mono fun q hq => by
    rw [inRange_iff (by rw [fa0 hpre (by decide)]; omega_only [h0, h1, hk0]), fa0 hpre (by decide)] at hq
    rw [inRange_iff (by omega_only [hB, h0, h1, hk0]), hB]
    omega_only [hq]
  have hcf1 : CallFrame m (B m) (ws m) st1.data :=
    X86.Cfg.CallFrame.walk1 h.fx.cf hm1 hwf a1ww (r := 0) (sz := 240) rfl (ws_av8 m) rfl
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := (reg_of hm1 a1sp).trans (eval_ptr rfl 8)
  have hdi1 : reg st1.data .rdi = BitVec.ofNat 64 16384 := reg_of hm1 a1di
  have hdf1 : st1.data.df = m.df := hcf1.df
  obtain ⟨hwn, hwm, hwnw, hwg⟩ := win_ok hpre hkm hsp1
  have hP : MallocPre st1.data :=
    ⟨by rw [hsp1, fa0 hpre (by decide)]; omega_only [h0, hk0], hwm, hwnw, hwg, hdf1.trans hpre.df⟩
  refine CallFrame.step (X := fun q => st1.data.dmem.get? q = none ∨ InRange base size q ∨
      InRange (win st1.data) stack q) hcf1 hpc1 hc.mal hP ?_ ?_ fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · rintro d' ⟨⟨-, hok, hsv⟩, h0'⟩
    obtain ⟨hF, -, -, hfr⟩ := hok h0'
    refine ⟨hfr.mono fun q hq => ?_, hsv⟩
    rcases hq with hq | hq | hq
    · obtain ⟨i, hi, rfl⟩ := DispatchAlloc.inRange_rep hq
      exact .inl (hF.2.1 i hi)
    · exact .inr (.inl hq)
    · exact .inr (.inr hq)
  · intro p hp' j hj
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp'
    obtain ⟨hl1, hl2⟩ : 184 ≤ p.1 ∧ p.1 ≤ 232 := by
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact word_miss hpre hkm (by omega_only [hl1]) (by omega_only [hl2, hj])
      (by rw [hwn, hB]; omega_only [h0, hk0])
  · obtain ⟨⟨-, hok, hsv⟩, h0'⟩ := hq
    obtain ⟨hF, -, hadd, hfr⟩ := hok h0'
    have hn : (BitVec.ofNat 64 16384).toNat = 16384 := rfl
    have hfr2 : SameOutside st1.data.dmem st2.data.dmem (fun q => InRange (reg st2.data .rax) 16384 q ∨
        InRange base size q ∨ InRange (win st1.data) stack q) := by
      have := hfr
      unfold AFrame at this
      rw [hdi1, hn] at this
      exact this
    rw [hdi1, hn] at hF hadd
    have hfm : SameOutside st.data.dmem st2.data.dmem (fun q => InRange (B m) 232 q ∨
        (InRange (reg st2.data .rax) 16384 q ∨ InRange base size q ∨ InRange (win st1.data) stack q)) :=
      hfr1.trans hfr2
    have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_frame hpre hfr1
    refine ⟨reg st2.data .rax, hpc2, ⟨(rsp_back hsp1 hsp2), hcf2, ?_, ?_, ?_, ?_, ?_⟩, rfl,
      ⟨h0', ⟨hF.1, fun i hi => born_of hkm (hF.2.1 i hi), hF.2.2.1, hF.2.2.2⟩, hadd.1⟩, h.z⟩
    · refine (h.fx.fr.trans hfm).mono fun q hq => ?_
      rcases hq with hq | hq | hq | hq | hq
      · exact .inl (frame_in hpre hq)
      · exact .inl (frame_in hpre hq)
      · obtain ⟨i, hi, rfl⟩ := DispatchAlloc.inRange_rep hq
        exact .inr (.inr (born_of hkm (hF.2.1 i hi)))
      · exact .inr (.inl hq)
      · refine .inl ?_
        rw [inRange_iff (by omega_only [hwn, h0, h1, hk0]), hwn] at hq
        rw [inRange_iff (by omega_only [hW, h0, h1, hk0]), hW]
        omega_only [hq, h0, hk0]
    · intro q hq
      have hq1 : (st1.data.dmem.get? q).isSome := hkm q hq
      have hne : q ≠ reg st2.data .rax := fun he => by
        have := hF.2.1 0 (by decide)
        rw [BitVec.add_zero, ← he] at this
        rw [born_of hkm this] at hq
        exact absurd hq (by decide)
      rw [hadd.2 q hne, hl1 q, live_frame hpre h.fx.fr q]
    · rw [hcs2 _ rfl, reg_cs hm1 a1cs rfl]; exact h.fx.r12
    · rw [hcs2 _ rfl, reg_cs hm1 a1cs rfl]; exact h.fx.r13
    · rw [hcs2 _ rfl, reg_cs hm1 a1cs rfl]; exact h.fx.r15

end

end X86.Pilot.BS
