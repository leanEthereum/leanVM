module

public import X86.Pilot.BSNz22a
public import X86.Pilot.NC15Steps7

/-!
# `deferred::bytecode_sums`: `eq_table_serial(point[10..])`

The walk `w22` (the `bytecode_rows` assert and `point[10..]`'s bound refuted by `NZ`), the call, its contract: to `A38`
(`nz22`), the table read as the model's (`eqT_congr`: `eq_table_serial` reads `point[10..]`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

variable [XHost] [AllocModel]

omit [XHost] [AllocModel] in
theorem ws_av22 (m : MachineData) : wordsAvoid (ws m) 0 240 [(0, 8, 16), (0, 80, 88)] = true := rfl

omit [XHost] [AllocModel] in
theorem add160 (x : BitVec 64) : BinOp.apply .add .W64 (BitVec.ofNat 64 160) x = BitVec.ofNat 64 160 + x := by
  simp only [BinOp.apply, low_W64, ext_W64]

/-- **`eq_table_serial(point[10..])`**: to `A38`. -/
theorem nz22 {k D : Nat} : Nz22 k D := fun ⟨hp, hc⟩ m hpre st h => by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.fx.cf.kept
  have hk0 : stack + 1248 ≤ Kw D + 224 := by unfold Kw; omega
  have hz := hpre.nz h.nz
  have hs8 : tN m / 2 ^ 14 % 8 = 0 := hz.s8
  have hp10 := hz.p10
  have hp68 := hz.p68
  have ht60 := hpre.t60
  have hp16 := p16 hpre
  let E := Env.ofMachine st.data [(B m, 240)] (fun _ => 0) (Host.addrOf (k + 38)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.fx.rsp
  have hm : Match E S22 st.data := by match_with using [S22] [hrsp] [hal]
  have hr12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (tN m) := h.fx.r12.trans (EqTableSerial.ofNatTo _)
  have hr8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 (pN m) := h.fx.r8.trans (EqTableSerial.ofNatTo _)
  ok_split w22_ok with a0cs a0kp a0sp a0mem a0rg a1cs a1kp a1sp a1m80 a1ww a1rg a2kp a2cx a2dx a2si a2di a2bp a2sp
    a2r8 a2r13 a2r14 a2ret a2m80 a2ww a2rg
  walk_open hp w22 hwf h.pc hm [hr12, hr8] [hp10, hp16] as st1 hm1 hc1 hpc1
  · have hc : (!(CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (st.data.regs.get64 .r12) (BitVec.ofNat 64 114688))
        (BitVec.ofNat 64 0))) = true := hc1.1
    rw [hr12, tst8 (by omega_only [ht60]) hs8] at hc
    exact absurd hc (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm : Kept m.dmem st1.data.dmem := hk.trans hk1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 232) :=
    (hm1.sameOutside_within hwf a2ww).mono fun q ⟨w, hw', b', sz', hbq, hq1, hq2⟩ => by
      have hw0 : w.1 = 0 ∧ w.2.2 ≤ 88 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl <;> simp
      rw [hw0.1] at hbq
      simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      try simp only at hq1 hq2
      rw [inRange_iff (by omega_only [hB, h0, h1, hk0])]
      omega_only [hq1, hq2, hw0.2]
  have hfm1 : SameOutside m.dmem st1.data.dmem (InRange (B m) 232) :=
    (h.fx.fr.trans hf1).mono fun q hq => hq.elim id id
  have hcf1 : CallFrame m (B m) (ws m) st1.data :=
    X86.Cfg.CallFrame.walk1 h.fx.cf hm1 hwf a2ww (r := 0) (sz := 240) rfl (ws_av22 m) rfl
  have hs1 : (rspOf st1.data).toNat = (rspOf m).toNat - 224 := by
    rw [show rspOf st1.data = B m + BitVec.ofNat 64 8 from (reg_of hm1 a2sp).trans (eval_ptr rfl 8),
      fa0 hpre (by decide)]
    omega_only [h0, hk0]
  have hdi1 : reg st1.data .rdi = B m + BitVec.ofNat 64 16 := (reg_of hm1 a2di).trans (eval_ptr rfl 16)
  have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 160 + pP m := by
    rw [show reg st1.data .rsi = _ from reg_of hm1 a2si]
    exact (add160 _).trans (congrArg (BitVec.ofNat 64 160 + ·) h.fx.rcx)
  have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 (nv m) := by
    rw [show reg st1.data .rdx = _ from reg_of hm1 a2dx]
    exact (show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551606) (st.data.regs.get64 .r8) = _ from
      by rw [hr8]; exact sub10 (by omega_only [hp16]) hp10)
  have hn1 : EqTableSerial.nOf st1.data = nv m := by
    unfold EqTableSerial.nOf; rw [hdx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold nv; omega_only [hp16])]
  have hv : nv m ≤ 58 := by unfold nv; omega_only [hp68]
  have hsi1n : (reg st1.data .rsi).toNat = ((pP m).toNat + 160) % 2 ^ 64 := by
    rw [hsi1, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have pn := hpre.pNw
  have pa := hpre.pW
  have pg := hpre.pG
  have gn := hpre.gNw
  have ga := hpre.gW
  have gg := hpre.gG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at pn gn b0
  unfold Apart at pa pg ga gg hBg
  have hw48 : (MallocKit.W 48 st1.data).toNat = (rspOf m).toNat - 224 - (stack + 48) := by
    unfold MallocKit.W; rw [toNat_below (by omega_only [hs1, h0, hk0]), hs1]
  have hbo : (B m + BitVec.ofNat 64 16).toNat = (rspOf m).toNat - 216 := by
    rw [fa0 hpre (by decide)]; omega_only [h0, hk0]
  have hP : EqTableSerial.Pre st1.data := by
    refine ⟨⟨by omega_only [hs1, h0, hk0], ?_, ?_, ?_, hcf1.df.trans hpre.df⟩, by rw [hn1]; exact hv,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hpre.gMap.of_kept hkm, hpre.gNw, hpre.gAl, ?_, ?_, ?_, hpre.gG, ?_⟩
    all_goals try simp only [EqTableSerial.outOf, EqTableSerial.rP, hn1, hdi1]
    · exact (part_ok hpre.wMap hpre.wNw hkm (by omega_only [hw48, hW, h0, hk0])
        (by omega_only [hw48, hW, h0, hk0])).1
    · unfold NoWrap; omega_only [hw48, h0, h1, hk0]
    · unfold Apart; have := hpre.wG; unfold Apart at this; omega_only [this, hw48, hW, h0, hk0]
    · exact (part_ok hBm hBn hkm (by omega_only [hbo, hB, h0, hk0]) (by omega_only [hbo, hB, h0, hk0])).1
    · unfold NoWrap; omega_only [hbo, h0, h1, hk0]
    · unfold Apart; omega_only [hbo, hw48, h0, hk0]
    · unfold Apart; omega_only [hbo, hBg, hB, h0, hk0]
    · rcases Nat.eq_zero_or_pos (nv m) with hz0 | hz0
      · intro i hi; omega_only [hi, hz0]
      · refine (mapped_sub hpre.pMap hpre.pNw ?_ ?_).of_kept hkm
        · rw [hsi1n]; unfold nv at hz0; omega_only [pn, hz0]
        · rw [hsi1n]; unfold nv at hz0 ⊢; omega_only [pn, hz0]
    · unfold NoWrap; rw [hsi1n]; unfold nv; omega_only [pn, hp10]
    · unfold Apart; rw [hsi1n]; unfold nv; omega_only [pn, pa, hw48, hW, h0, h1, hk0, hp10]
    · unfold Apart; rw [hsi1n]; unfold nv; omega_only [pn, pg, b0, hp10]
    · unfold Apart; rw [hsi1n, hbo]; unfold nv; omega_only [pn, pa, hW, h0, h1, hk0, hp10]
    · rw [← hpre.g0]
      exact keepW hfm1 (by omega_only [gn]) fun q hq => by
        rw [inRange_iff (by omega_only [hB, h0, h1, hk0]), hB] at hq; omega_only [hq, ga, hW, h0, hk0]
    · rw [← hpre.g1]
      have e8 : (EqTableSerial.T + BitVec.ofNat 64 8).toNat = EqTableSerial.T.toNat + 8 :=
        toNat_add_ofNat _ _ (by omega_only [gn])
      exact keepW hfm1 (by omega_only [gn, e8]) fun q hq => by
        rw [inRange_iff (by omega_only [hB, h0, h1, hk0]), hB] at hq; rw [e8]; omega_only [hq, ga, hW, h0, hk0]
    · unfold Apart; omega_only [ga, hw48, hW, h0, hk0]
    · unfold Apart; omega_only [ga, hbo, hW, h0, h1, hk0]
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := (reg_of hm1 a2sp).trans (eval_ptr rfl 8)
  have hX : ∀ q, (InRange (EqTableSerial.outOf st1.data) 24 q ∨ InRange base size q ∨
      InRange (MallocKit.W 48 st1.data) (stack + 48) q) → InRange (MallocKit.W 48 st1.data) (stack + 80) q ∨
      InRange base size q := fun q hq => by
    rcases hq with hq | hq | hq
    · unfold EqTableSerial.outOf at hq
      rw [hdi1, inRange_iff (by omega_only [hbo, h0, h1, hk0]), hbo] at hq
      exact .inl (by rw [inRange_iff (by omega_only [hw48, h0, h1, hk0]), hw48]; omega_only [hq, h0, hk0])
    · exact .inr hq
    · rw [inRange_iff (by omega_only [hw48, h0, h1, hk0]), hw48] at hq
      exact .inl (by rw [inRange_iff (by omega_only [hw48, h0, h1, hk0]), hw48]; omega_only [hq, h0, hk0])
  refine CallFrame.step (X := fun q => st1.data.dmem.get? q = none ∨ InRange base size q ∨
      InRange (MallocKit.W 48 st1.data) (stack + 80) q) hcf1 hpc1 hc.eq hP ?_ ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · intro d' hq
    obtain ⟨-, -, -, -, hF, -, -, hfr, hsv⟩ := hq
    refine ⟨hfr.mono fun q hq => ?_, hsv⟩
    rcases hq with hq | hq | hq | hq
    · exact (hX q (.inl hq)).elim (fun h => .inr (.inr h)) fun h => .inr (.inl h)
    · obtain ⟨i, hi, rfl⟩ := DispatchAlloc.inRange_rep hq
      exact .inl (hF.2.1 i hi)
    · exact .inr (.inl hq)
    · exact (hX q (.inr (.inr hq))).elim (fun h => .inr (.inr h)) fun h => .inr (.inl h)
  · intro p hp' j hj
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp'
    obtain ⟨hl1, hl2⟩ : 184 ≤ p.1 ∧ p.1 ≤ 232 := by
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact word_miss2 hpre hkm (by omega_only [hl2, hj]) (by rw [hw48, hB]; omega_only [h0, hk0, hl1])
  obtain ⟨hcap, hlen, hne, -, hF, hadd, htbl, hfr, -⟩ := hq
  have hb1 : EqTableSerial.blk st1.data st2.data = word st2.data.dmem (B m + BitVec.ofNat 64 24) := by
    unfold EqTableSerial.blk EqTableSerial.outOf; rw [hdi1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hl1 : EqTableSerial.lenOf st1.data = 2 ^ nv m := by unfold EqTableSerial.lenOf; rw [hn1]
  have hz1 : EqTableSerial.szOf st1.data = 16 * 2 ^ nv m := by unfold EqTableSerial.szOf; rw [hl1]
  unfold EqTableSerial.outOf at hcap hlen
  rw [hdi1, hl1] at hcap
  rw [hdi1, hl1, BitVec.add_assoc, ← BitVec.ofNat_add] at hlen
  rw [hb1] at hne hF hadd htbl hfr
  rw [hz1] at hF hadd
  have hbF : ∀ i < 16 * 2 ^ nv m, m.dmem.get? (word st2.data.dmem (B m + BitVec.ofNat 64 24) + BitVec.ofNat 64 i) =
      none := fun i hi => born_of hkm (hF.2.1 i hi)
  have hfr2 : SameOutside st1.data.dmem st2.data.dmem (fun q => st1.data.dmem.get? q = none ∨ InRange base size q ∨
      InRange (MallocKit.W 48 st1.data) (stack + 80) q) := hfr.mono fun q hq => by
    rcases hq with hq | hq | hq | hq
    · exact (hX q (.inl hq)).elim (fun h => .inr (.inr h)) fun h => .inr (.inl h)
    · obtain ⟨i, hi, rfl⟩ := DispatchAlloc.inRange_rep hq
      rw [hz1] at hi
      exact .inl (hF.2.1 i hi)
    · exact .inr (.inl hq)
    · exact (hX q (.inr (.inr hq))).elim (fun h => .inr (.inr h)) fun h => .inr (.inl h)
  have hw80 : word st2.data.dmem (B m + BitVec.ofNat 64 80) = word st1.data.dmem (B m + BitVec.ofNat 64 80) :=
    hfr2.word fun i hi hx => by
      rcases hx with hx | hx | hx
      · have := (hBm.of_kept hkm) (80 + i) (by omega_only [hi])
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        rw [hx] at this
        exact absurd this (by decide)
      · exact word_miss2 hpre hkm (o := 80) (j := i) (by omega_only [hi]) (n := 0) (lo := B m)
          (by omega_only []) (.inr (.inl hx))
      · exact word_miss2 hpre hkm (o := 80) (j := i) (by omega_only [hi])
          (by rw [hw48, hB]; omega_only [h0, hk0]) (.inr (.inr hx))
  have hrv : ∀ i < nv m, rhi m i = EqTableSerial.rV st1.data i := fun i hi => by
    have ea : ∀ j, EqTableSerial.rP st1.data + BitVec.ofNat 64 j = pP m + BitVec.ofNat 64 (160 + j) := fun j => by
      unfold EqTableSerial.rP
      rw [hsi1, BitVec.add_comm (BitVec.ofNat 64 160), BitVec.add_assoc, ← BitVec.ofNat_add]
    have hi' : 10 + i < pN m := by unfold nv at hi; omega_only [hi, hp10]
    show (pw m (10 + i) 0, pw m (10 + i) 1) = (word st1.data.dmem (EqTableSerial.rP st1.data +
      BitVec.ofNat 64 (16 * i)), word st1.data.dmem (EqTableSerial.rP st1.data + BitVec.ofNat 64 (16 * i) +
      BitVec.ofNat 64 8))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ea, ea, ← pwF hpre hfm1 hi' (by decide : 0 < 2),
      ← pwF hpre hfm1 hi' (by decide : 1 < 2), show 160 + 16 * i = 16 * (10 + i) + 8 * 0 by omega,
      show 160 + (16 * i + 8) = 16 * (10 + i) + 8 * 1 by omega]
  refine ⟨word st2.data.dmem (B m + BitVec.ofNat 64 24), hpc2, ⟨rsp_back hsp1 hsp2, hcf2, ?_, ?_, ?_⟩, h.nz,
    ⟨⟨hcap, hb1 ▸ rfl, hlen⟩, ⟨hne, ⟨hF.1, hbF, hF.2.2.1, hF.2.2.2⟩, hadd.1⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ((h.fx.fr.trans hf1).trans hfr2).mono fun q hq => ?_
    rcases hq with ((hq | hq) | hq | hq | hq)
    · exact .inl (frame_in hpre hq)
    · exact .inl (frame_in hpre hq)
    · exact .inr (.inr (born_of hkm hq))
    · exact .inr (.inl hq)
    · refine .inl ?_
      rw [inRange_iff (by omega_only [hw48, h0, h1, hk0]), hw48] at hq
      rw [inRange_iff (by omega_only [hW, h0, h1, hk0]), hW]
      omega_only [hq, h0, hk0]
  · intro q hq
    have hq1 : (st1.data.dmem.get? q).isSome := hkm q hq
    have hne' : q ≠ word st2.data.dmem (B m + BitVec.ofNat 64 24) := fun he => by
      have := hF.2.1 0 (by omega_only [Nat.two_pow_pos (nv m)])
      rw [BitVec.add_zero, ← he] at this
      rw [this] at hq1
      exact absurd hq1 (by decide)
    rw [hadd.2 q hne', live_frame hpre hf1 q, live_frame hpre h.fx.fr q]
  · rw [hw80, hm1.word hwf (r := 0) (o := 80) (sz := 240) (by rw [a2rg]; rfl) rfl (by decide),
      a2m80]
    exact h.fx.r13
  · intro j hj
    rw [← hl1] at hj
    have e := htbl j hj
    rwa [hn1, ← X86.Pilot.EqTab.eqT_congr hrv j] at e
  · rw [hcs2 _ rfl, reg_all hm1 a2kp (by simp)]; exact h.fx.r12
  · rw [hcs2 _ rfl, reg_of hm1 a2r13]; exact eval_ptr rfl 16
  · rw [hcs2 _ rfl, reg_of hm1 a2r14]
    show BinOp.apply .shl .W64 (BinOp.apply .shr .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 14))
      (BitVec.ofNat 64 4) = _
    rw [hr12, shr14, X86.Pilot.NC15Steps7.shl4, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega_only [ht60]), Nat.mod_eq_of_lt (by omega_only [ht60])]
    rfl
  · rw [hcs2 _ rfl, reg_all hm1 a2kp (by simp)]; exact h.fx.r15
  · rw [hcs2 _ rfl, reg_of hm1 a2bp]
    show BinOp.apply .shr .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 14) = _
    rw [hr12, shr14, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [ht60])]
    rfl

end

end X86.Pilot.BS
