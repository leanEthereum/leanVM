module

public import X86.Pilot.BSNzFree

/-!
# `deferred::bytecode_sums`: `free` of the eq block

The walk `w50` (the eq `Vec`'s capacity `2^nv` is nonzero), `free(e)` by `free_step`: to `A54` (`nz50`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

variable [XHost] [AllocModel]

/-- **`free` of the eq block**: to `A54`. -/
theorem nz50 {k D : Nat} : Nz50 k D := fun ⟨hp, hc⟩ m hpre e w st h => by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.nf.cf.kept
  have hk0 : stack + 1248 ≤ Kw D + 224 := by unfold Kw; omega
  have hz := hpre.nz h.nz
  have hv : nv m ≤ 58 := by unfold nv; omega_only [hz.p68]
  have hv2 : 2 ^ nv m ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) hv
  have hpos : 0 < 2 ^ nv m := Nat.two_pow_pos _
  have hbk := h.eq.bk
  have hbn : 0 < 16 * 2 ^ nv m := by omega_only [hpos]
  have hnw : 0 < 16 * nW m := by have := hz.ps0; unfold nW; omega_only [this]
  have hap := hbk.apW hpre hbn
  have hwk := h.wts.bk
  have hapw := hwk.apW hpre hnw
  have hen := hbk.fresh.1
  have hwn := hwk.fresh.1
  have hwg := hwk.fresh.2.2.2
  have hew := h.ap
  unfold NoWrap at hen hwn
  unfold Apart at hap hapw hwg hew hBg
  let E := Env.ofMachine st.data [(B m, 240)] (fun _ => 0) (Host.addrOf (k + 54)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.nf.rsp
  have hm : Match E S50 st.data := by match_with using [S50] [hrsp] [hal]
  have hl16 : E.load 0 16 8 = BitVec.ofNat 64 (2 ^ nv m) :=
    (load_eq rfl (hBm.of_kept hk) (by decide)).trans h.eq.hd.1
  ok_split w50_ok with b0cs b0kp b0cx b0sp b0mem b0rg b1kp b1cx b1dx b1si b1di b1bp b1sp b1mem b1rg a2cs a2kp a2di
    a2sp a2ra a2ww a2rg
  walk_open hp w50 hwf h.pc hm [hl16] [hpos, hv2] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm : Kept m.dmem st1.data.dmem := hk.trans hk1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 8) 8) :=
    hm1.sameOutside_range hwf a2ww (r := 0) (sz := 240) (lo := 8) (hi := 16) rfl (hBn.mono (by decide)) (by decide)
  have hf1B : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 232) := hf1.mono fun q hq => by
    rw [inRange_iff (by rw [fa0 hpre (by decide)]; omega_only [h0, h1, hk0]), fa0 hpre (by decide)] at hq
    rw [inRange_iff (by omega_only [hB, h0, h1, hk0]), hB]
    omega_only [hq]
  have hcf1 : CallFrame m (B m) (ws m) st1.data :=
    X86.Cfg.CallFrame.walk1 h.nf.cf hm1 hwf a2ww (r := 0) (sz := 240) rfl (ws_av8 m) rfl
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := (reg_of hm1 a2sp).trans (eval_ptr rfl 8)
  have hdi1 : reg st1.data .rdi = e := (reg_of hm1 a2di).trans h.r13
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_frame hpre hf1B
  have hb1 : NBlk m e (16 * 2 ^ nv m) st1.data.dmem := hbk.keep hk1 (hl1 e)
  -- A word outside `B + 8 .. B + 16` through the walk.
  have hw1 : ∀ a : BitVec 64, a.toNat + 8 ≤ 2 ^ 64 → (a.toNat + 8 ≤ (rspOf m).toNat - 224 ∨
      (rspOf m).toNat - 216 ≤ a.toNat) → word st1.data.dmem a = word st.data.dmem a := fun a ha ha' =>
    keepW hf1 ha fun q hq => by
      rw [inRange_iff (by rw [fa0 hpre (by decide)]; omega_only [h0, h1, hk0]), fa0 hpre (by decide)] at hq
      omega_only [hq, ha', h0, hk0]
  refine free_step hpre hc.fr hcf1 hpc1 hsp1 hdi1 hb1 hbn
    fun st2 hpc2 hsp2 hcf2 hcs2 hfr2 hlv2 hko2 => .done _ (.inl ?_)
  have hw2 : ∀ a : BitVec 64, a.toNat + 8 ≤ 2 ^ 64 → (a.toNat + 8 ≤ e.toNat ∨ e.toNat + 16 * 2 ^ nv m ≤ a.toNat) →
      (a.toNat + 8 ≤ base.toNat ∨ base.toNat + size ≤ a.toNat) →
      (a.toNat + 8 ≤ (rspOf m).toNat - 224 - stack ∨ (rspOf m).toNat - 216 ≤ a.toNat) →
      word st2.data.dmem a = word st.data.dmem a := fun a ha h1' h2' h3' =>
    (free_keepW hpre hsp1 hbk.fresh.1 hfr2 ha h1' h2' (by omega_only [h3'])).trans
      (hw1 a ha (by omega_only [h3']))
  have hfw : ∀ o, 16 ≤ o → o + 8 ≤ 240 →
      word st2.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho1 ho2 => by
    have e1 := fa0 hpre (o := o) (by omega_only [ho2])
    refine hw2 _ (by omega_only [e1, h0, h1, ho2, hk0]) ?_ ?_ ?_
    · rw [e1]; omega_only [hap, hW, h0, hk0, ho2]
    · rw [e1]; rw [hB] at hBg; omega_only [hBg, h0, hk0, ho2]
    · rw [e1]; omega_only [h0, hk0, ho1]
  have hne : ∀ q, (m.dmem.get? q).isSome → q ≠ e := fun q hq he => by
    have := hbk.fresh.2.1 0 hbn
    rw [BitVec.add_zero, ← he] at this
    rw [this] at hq
    exact absurd hq (by decide)
  have hwe : w ≠ e := fun he => by rw [he] at hew; omega_only [hew, hbn, hnw]
  have hwm : Mapped st2.data.dmem w (16 * nW m) := fun i hi => hko2 _
    (fun hq => by
      rw [inRange_iff hen, toNat_add_ofNat _ _ (by omega_only [hwn, hi])] at hq
      omega_only [hq, hew, hi])
    (hwk.fresh.2.2.1.of_kept hk1 i hi)
  refine ⟨hpc2, ⟨hsp2, hcf2, ?_, ?_, (hfw 80 (by decide) (by decide)).trans h.nf.out⟩, h.nz,
    ⟨⟨(hfw 152 (by decide) (by decide)).trans h.wts.hd.1, (hfw 160 (by decide) (by decide)).trans h.wts.hd.2.1,
      (hfw 168 (by decide) (by decide)).trans h.wts.hd.2.2⟩,
      ⟨hwk.ne, ⟨hwk.fresh.1, hwk.fresh.2.1, hwm, hwk.fresh.2.2.2⟩, (hlv2 w hwe).trans ((hl1 w).trans hwk.lv)⟩, ?_⟩,
    ?_, ?_, ?_⟩
  · refine ((h.nf.fr.trans hf1B).trans hfr2).mono fun q hq => ?_
    rcases hq with ((hq | hq) | hq | hq | hq)
    · exact hq
    · exact .inl (frame_in hpre hq)
    · exact .inr (.inr (fresh_in hbk.fresh hq))
    · exact .inr (.inl hq)
    · obtain ⟨hwn', -, -, -⟩ := win_ok hpre hkm hsp1
      refine .inl ?_
      rw [inRange_iff (by omega_only [hwn', h0, h1, hk0]), hwn'] at hq
      rw [inRange_iff (by omega_only [hW, h0, h1, hk0]), hW]
      omega_only [hq, h0, hk0]
  · intro q hq
    rw [hlv2 q (hne q hq), hl1 q]
    exact h.nf.lv q hq
  · intro i hi j hj
    have ea : (w + BitVec.ofNat 64 (16 * i + 8 * j)).toNat = w.toNat + (16 * i + 8 * j) :=
      toNat_add_ofNat _ _ (by omega_only [hwn, hi, hj])
    rw [hw2 _ (by omega_only [ea, hwn, hi, hj]) (by rw [ea]; omega_only [hew, hi, hj])
      (by rw [ea]; omega_only [hwg, hi, hj]) (by rw [ea]; omega_only [hapw, hW, h0, hk0, hi, hj])]
    exact h.wts.val i hi j hj
  · rw [hcs2 _ rfl, reg_cs hm1 a2cs rfl]; exact h.r12
  · rw [hcs2 _ rfl, reg_cs hm1 a2cs rfl]; exact h.r15
  · rw [hcs2 _ rfl, reg_cs hm1 a2cs rfl]; exact h.rbp

end

end X86.Pilot.BS
