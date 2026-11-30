module

public import X86.Pilot.PairValuesEntryDefs
public import X86.Pilot.AccReduce

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): a `Table` turn's `reduce` (200 to 203)

`s200`: `Acc8::reduce` of the accumulators at frame 1504 into frame 288, `G_SPILL` from the precondition.
-/

namespace X86.Pilot.PairValuesRed

open X86.Sym X86.Code.F.Table_pair_values X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks X86.Pilot.PairValuesKit
open X86.Pilot.PairValuesCongr (word_keepW rows_el Xo)

@[expose] public section

/-- `Acc8::reduce`'s label. -/
def redL : Label := "_RNvMs0_NtNtNtCskB3gjX9qNab_17stable_primitives5field5lanes3x86NtB5_4Acc86reduce"

variable [XHost]

theorem s200 {k : Nat} (hp : Placed code k) (hrd : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) :
    S200 k := by
  intro m hpre r i st hB
  have hb := hB.base
  have tb := hB.tb
  have hk := hb.fix.kept
  have hfr0 := hb.frame
  obtain ⟨g1, g2, -, g4, -⟩ := geo hpre
  have hsp' := hpre.sp
  obtain ⟨m0, n0⟩ := f0_map hpre hk
  let E := Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 203)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, trivial⟩ (List.pairwise_singleton _ _)
  obtain ⟨hr0, hal⟩ := match0 (R := [(F0 m, 5664)]) (ret := (Host.addrOf (k + 203)).toBitVec) hpre hb.rsp rfl
  have hm0 : Match E (init [5664] [(.r12, .ptr 0 1536), (.rbx, .ptr 0 448), (.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨tb.r12.trans ((f0_ptr m 1504).symm.trans (eval_ptr rfl 1536).symm),
      tb.rbx.trans ((f0_ptr m 416).symm.trans (eval_ptr rfl 448).symm), hr0, trivial⟩ trivial trivial trivial
  have hm : Match E S200 st.data := hm0.withAlign hal
  ok_split w200_ok with hsp hkp h12 hbx hdi hsi hww hrg
  refine walk_then hp w200 hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => ?_, trivial⟩
  have hw := f0_same hpre hm' hwf rfl hww (by decide)
  have hw24 := hm'.sameOutside_range hwf hww (r := 0) (lo := 24) (hi := 32) rfl (n0.mono (by decide)) (by decide)
  have hk1 : Kept m.dmem st'.data.dmem := fun p h => hm'.kept hwf p (hk p h)
  have hfr1 : SameOutside m.dmem st'.data.dmem (Wr m) :=
    (hfr0.trans hw).mono fun _ h => h.elim id fun h => wf_wr hpre (.inl h)
  have hsp1 : rspOf st'.data = F0 m + BitVec.ofNat 64 24 := (X86.Cfg.reg_of hm' hsp).trans (eval_ptr rfl 24)
  have h24 : (F0 m + BitVec.ofNat 64 24).toNat = (F0 m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  have hfb : ∀ o, o ≤ 5632 → (FB m + BitVec.ofNat 64 o).toNat = (F0 m).toNat + 32 + o := fun o ho => by
    rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hdi' : AccReduce.outOf st'.data = FB m + BitVec.ofNat 64 288 :=
    (X86.Cfg.reg_of hm' hdi).trans ((eval_ptr rfl 320).trans (f0_ptr m 288))
  have hsi' : AccReduce.accOf st'.data = FB m + BitVec.ofNat 64 1504 :=
    (X86.Cfg.reg_of hm' hsi).trans ((eval_ptr rfl 1536).trans (f0_ptr m 1504))
  have hf0 := f0_map hpre hk1
  have hfp : ∀ o n, 32 + o + n ≤ 5664 → 0 < n → Mapped st'.data.dmem (FB m + BitVec.ofNat 64 o) n ∧
      NoWrap (FB m + BitVec.ofNat 64 o) n := fun o n ho hn => by
    rw [← f0_ptr]
    exact ⟨hf0.1.shift ho, hf0.2.shift ho hn⟩
  have htg := hpre.tg.part0 hk1 (n' := 16) (by decide) (by decide)
  have htf := hpre.tg.f0 hpre (n' := 16) (by decide)
  unfold Apart at htf
  have hT : AccReduce.T = TG := rfl
  have hP : AccReduce.Pre st'.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, htg.1, htg.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsi']; exact (hfp 1504 256 (by decide) (by decide)).1
    · rw [hsi']; exact (hfp 1504 256 (by decide) (by decide)).2
    · rw [hdi']; exact (hfp 288 128 (by decide) (by decide)).1
    · rw [hdi']; exact (hfp 288 128 (by decide) (by decide)).2
    · rw [hsp1]; exact hf0.1.shift (by decide)
    · rw [hsp1]; exact hf0.2.shift (by decide) (by decide)
    · have := word_keepW hfr1 hpre hpre.tg (a := 0) (by decide)
      rw [BitVec.add_zero] at this
      exact this.trans hpre.tg0
    · exact (word_keepW hfr1 hpre hpre.tg (a := 8) (by decide)).trans hpre.tg1
    · rw [hsi', hfb 1504 (by decide)]; have := f0_al hpre; omega
    · rw [hdi', hfb 288 (by decide)]; have := f0_al hpre; omega
    · rw [hsi', hdi']; unfold Apart; rw [hfb 1504 (by decide), hfb 288 (by decide)]; omega
    · rw [hsi', hsp1]; unfold Apart; rw [hfb 1504 (by decide), h24]; omega
    · rw [hsi', hT]; unfold Apart; rw [hfb 1504 (by decide)]; omega
    · rw [hdi', hsp1]; unfold Apart; rw [hfb 288 (by decide), h24]; omega
    · rw [hdi', hT]; unfold Apart; rw [hfb 288 (by decide)]; omega
    · rw [hsp1, hT]; unfold Apart; rw [h24]; omega
  refine call_leaf (env := E) hpc' hrd hP fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hred, hf2, hsv2⟩ := hq
  rw [hdi'] at hred hf2
  have hcs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st'.data.regs.get64 r := hsv2.1
  have hsp3 : rspOf st2.data = FB m := by
    rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact f0_add m
  have hw2 : SameOutside st.data.dmem st2.data.dmem (Wl m) :=
    (hw.trans hf2).mono fun p h => h.elim id (range_wl hpre (by decide))
  have hxo : SameOutside st.data.dmem st2.data.dmem (Xo m) := hw2.mono fun _ h => .inr (wl_wb hpre h)
  have kp : ∀ o, o + 8 ≤ 288 → fwd m st2.data.dmem o = fwd m st.data.dmem o := fun o ho =>
    (range_keep hpre (by decide) hf2 (.inl ho) (by omega)).trans (ret_keep hpre hw24 (by omega))
  refine ⟨hpc2, Base.step hpre hb (hw2.mono fun _ h => .inl h) hsp3
    ((hcs .rbp rfl).trans (X86.Cfg.reg_all hm' hkp (by simp))) (fun p h => hsv2.2.1 p (hm'.kept hwf p h))
    (hsv2.2.2.trans hm'.df) (kp 0 (by decide)) (kp 32 (by decide)),
    ⟨tb.tab, tb.rlt, tb.ilt, (kp 8 (by decide)).trans tb.c8, (kp 24 (by decide)).trans tb.c24,
      (kp 40 (by decide)).trans tb.c40, (kp 48 (by decide)).trans tb.c48, (kp 56 (by decide)).trans tb.c56,
      (hcs .r12 rfl).trans ((X86.Cfg.reg_of hm' h12).trans ((eval_ptr rfl 1536).trans (f0_ptr m 1504))),
      (hcs .rbx rfl).trans ((X86.Cfg.reg_of hm' hbx).trans ((eval_ptr rfl 448).trans (f0_ptr m 416))),
      (hcs .r13 rfl).trans ((X86.Cfg.reg_all hm' hkp (by simp)).trans tb.r13),
      (hcs .r14 rfl).trans ((X86.Cfg.reg_all hm' hkp (by simp)).trans tb.r14),
      (hcs .r15 rfl).trans ((X86.Cfg.reg_all hm' hkp (by simp)).trans tb.r15),
      fun j hj h hh => (rows_el hpre hxo (by have h1 := tb.rlt; have h2 := tb.ilt; unfold nch at h1; omega)).trans
        (tb.rows j hj h hh)⟩,
    (kp 16 (by decide)).trans hB.c16, fun e he h hh => ?_, fun e he c hc => ?_⟩
  · have hle : lOff e ≤ 208 := by
      unfold lOff
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 := by omega
      all_goals decide
    exact (kp _ (by omega)).trans (hB.lsp e he h hh)
  · unfold fwd
    rw [show FB m + BitVec.ofNat 64 (288 + 16 * e + 8 * c) = FB m + BitVec.ofNat 64 288 +
      BitVec.ofNat 64 (16 * e + 8 * c) by rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc], hred e he c hc]
    unfold AccReduce.accW
    rw [hsi']
    have ha : ∀ h < 2, word st'.data.dmem (FB m + BitVec.ofNat 64 1504 +
        BitVec.ofNat 64 (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * h)) = tabAcc m (1600 * r + 8 * i + e) c h :=
      fun h hh => by
        have h1 := ret_keep hpre hw24 (o := 1504 + 64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * h) (by omega)
        have h2 := hB.acc e he c hc h hh
        unfold fwd at h1 h2
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 1504 + (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * h) =
          1504 + 64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * h by omega, h1]
        exact h2
    rw [ha 0 (by decide), ha 1 (by decide)]

end

end X86.Pilot.PairValuesRed
