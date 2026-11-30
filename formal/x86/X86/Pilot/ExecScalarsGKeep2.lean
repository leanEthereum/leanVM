module

public import X86.Pilot.ExecScalarsGKeep

/-!
# `cpu::execute::execute_scalars`: `Body` through a `GPow` callee (the representation and `keep_g`)
-/

namespace X86.Pilot.ExecScalarsGKeep

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsKeep X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemKeep X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsGSpec X86.Pilot.ExecScalarsLiveKit

@[expose] public section

theorem ws_ge728 (m : MachineData) : ∀ p ∈ ws m, 728 ≤ p.1 := by
  have h : ∀ o ∈ (ws m).map Prod.fst, 728 ≤ o := by
    show ∀ o ∈ [1688, 1696, 1704, 1712, 1720, 1728, 1736], 728 ≤ o
    decide
  exact fun p hp => h p.1 (List.mem_map_of_mem hp)

variable [AllocModel]

section
variable {S : Sem} {GR : GRep S} {m : MachineData} {st st' : MachineState} {gw : S.G}
  (bd : Body GR m st) (he : GEff GR st.data.dmem st'.data.dmem (at' (Fr m) 640) (Scr m) gw)
include bd he

omit [AllocModel] bd he in
theorem nonB {b : BitVec 64 × Nat} (hb : b ∈ nonG st.data.dmem (Fr m) (ctx m).nops) :
    b ∈ blocks GR st.data.dmem (Fr m) (ctx m).nops := by
  rw [blocks_split]; exact List.mem_append_left _ hb

/-- **`Rep` through a `GPow` callee.** -/
theorem rep_g : Rep GR m (Wn m) nWn st'.data.dmem (Fr m) (ctx m).nops (nStreams m) := by
  have hr := bd.rep
  have hs := bd.stk
  obtain ⟨hpg, -, hlen, -⟩ := pages_g bd he
  have eB : blocks GR st'.data.dmem (Fr m) (ctx m).nops =
      nonG st.data.dmem (Fr m) (ctx m).nops ++ GR.blk st'.data.dmem (at' (Fr m) 640) := by
    rw [blocks_split, nonG_eq bd he]
  have v := fun (o : Nat) (h1 : o + 24 ≤ 1744) (h2 : avoid o 24 = true) (h3 : o + 24 ≤ 640 ∨ 728 ≤ o) =>
    fr_agreeG bd he h1 h2 h3
  have hh := fr_agreeG bd he (o := 296) (n := 32) (by decide) (by decide) (by decide)
  have eN : GPowX.mN st'.data.dmem (at' (Fr m) 296) = GPowX.mN st.data.dmem (at' (Fr m) 296) := by
    unfold GPowX.mN
    rw [hh.atR (o := 16) (by decide)]
  have eL : GPowX.mL st'.data.dmem (at' (Fr m) 296) = GPowX.mL st.data.dmem (at' (Fr m) 296) := by
    unfold GPowX.mL
    rw [hh.atR (o := 24) (by decide)]
  have hw0 : word st'.data.dmem (Fr m) = word st.data.dmem (Fr m) := by
    have e := (fr_agreeG bd he (o := 0) (n := 8) (by decide) (by decide) (by decide)).wd (Nat.le_refl 8)
    rwa [at0] at e
  have hT : (GPowX.mP st.data.dmem (at' (Fr m) 296), 24 * GPowX.mN st.data.dmem (at' (Fr m) 296)) ∈
      nonG st.data.dmem (Fr m) (ctx m).nops := by
    have h := ng_M5 st.data.dmem (Fr m) (ctx m).nops (b := (GPowX.mP st.data.dmem (at' (at' (Fr m) 272) 24),
      24 * GPowX.mN st.data.dmem (at' (at' (Fr m) 272) 24))) (by simp)
    rwa [e296] at h
  have hv5 : ∀ o, o = 56 ∨ o = 80 ∨ o = 104 → ∀ e, vblk st.data.dmem (at' (at' (Fr m) 272) o) e ∈
      [vblk st.data.dmem (at' (Fr m) 272) 24, (GPowX.mP st.data.dmem (at' (at' (Fr m) 272) 24),
        24 * GPowX.mN st.data.dmem (at' (at' (Fr m) 272) 24)), vblk st.data.dmem (at' (at' (Fr m) 272) 56) 8,
        vblk st.data.dmem (at' (at' (Fr m) 272) 80) 8, vblk st.data.dmem (at' (at' (Fr m) 272) 104) 4] →
      vblk st.data.dmem (at' (Fr m) (272 + o)) e ∈ nonG st.data.dmem (Fr m) (ctx m).nops := fun o _ e h => by
    rw [← at_add]; exact ng_M5 _ _ _ h
  refine ⟨hpg, ?_, ?_, vec_g bd he (by decide) hr.chains (v 328 (by decide) (by decide) (by decide))
      (hv5 56 (.inl rfl) 8 (by simp)),
    vec_g bd he (by decide) hr.edges (v 352 (by decide) (by decide) (by decide)) (hv5 80 (.inr (.inl rfl)) 8 (by simp)),
    vec_g bd he (by decide) hr.unread (v 376 (by decide) (by decide) (by decide))
      (hv5 104 (.inr (.inr rfl)) 4 (by simp)), he.inv.ok,
    vec_g bd he (by decide) hr.next (v 912 (by decide) (by decide) (by decide)) (ng_O _ _ _ (by simp)),
    by rw [(vec_hdr (v 912 (by decide) (by decide) (by decide))).2.2]; exact hr.nextLen,
    fun t ht => vec_g bd he (by decide) (hr.rows t ht) (v _ (rows_ok t ht).1 (rows_ok t ht).2 (.inr (by omega)))
      (ng_row _ _ _ ht),
    vec_g bd he (by decide) hr.bc (v 880 (by decide) (by decide) (by decide)) (ng_O _ _ _ (by simp)),
    by rw [(vec_hdr (v 880 (by decide) (by decide) (by decide))).2.2]; exact hr.bcLen, ?_, ?_, ?_, ?_, ?_,
    by rw [eN, eL]; exact hr.half, ?_, he.inv.live,
    rcap_of (fun t ht => v _ (rows_ok t ht).1 (rows_ok t ht).2 (.inr (by omega))) hr.rcap⟩
  · unfold UsedOk usedAt
    rw [hlen, (fr_agreeG bd he (o := 272) (n := 144) (by decide) (by decide) (by decide)).atR (o := 128) (by decide)]
    exact hr.used
  · refine (hr.links.keep he.same (fun q hq => ⟨fun hin => ?_, fun _ hin => ?_⟩) fun h0 => ?_).1
    · obtain ⟨hk, hq'⟩ := inRange_eq hin
      exact fr_notX bd (o := 296) (n := 32) (by decide) (by decide) (by decide) hk (by rw [hq']; exact hq)
    · obtain ⟨hk, hq'⟩ := inRange_eq hin
      exact non_notX bd hT hk (by rw [hq']; exact hq)
    · exact non_live bd he hT (by omega) (hr.links.tbl h0).2.2.2.2.1
  · rw [(fr_agreeG bd he (o := 440) (n := 8) (by decide) (by decide) (by decide)).wd (Nat.le_refl 8), hw0]
    obtain ⟨h1, h2, h3, h4⟩ := hr.hints
    have hb := ng_O st.data.dmem (Fr m) (ctx m).nops (b := (word st.data.dmem (Fr m), 16 * (ctx m).nops)) (by simp)
    have h0 : 16 * (ctx m).nops ≠ 0 := by have := bd.pos; omega
    exact ⟨h1, by rw [non_live bd he hb h0 h2]; exact h2, Agree.mapped (non_agree bd he hb) h3, h4⟩
  · rw [eB]
    have hap := hr.apart
    rw [blocks_split] at hap
    refine List.pairwise_append.mpr ⟨(List.pairwise_append.mp hap).1, he.inv.apart, fun a ha b hb ha0 hb0 => ?_⟩
    refine apart_of_out (hr.own a (nonB ha) ha0).2 (Nat.pos_of_ne_zero ha0) (Nat.pos_of_ne_zero hb0)
      fun i hi hin => ?_
    obtain ⟨hj, hq⟩ := inRange_eq hin
    rcases he.new b hb i hi with h | h
    · exact non_notX bd ha hj (by rw [hq]; exact .inr (.inl h))
    · have := (hr.own a (nonB ha) ha0).1 _ hj
      rw [hq, h] at this
      exact absurd this (by decide)
  · intro b hb hb0
    rw [eB] at hb
    rcases List.mem_append.mp hb with ha | hg
    · exact hr.win b (nonB ha) hb0
    · refine apart_symm (apart_of_out (win_facts hs).1 (by unfold nWn; omega) (Nat.pos_of_ne_zero hb0)
        fun i hi hin => ?_)
      have := win_some bd hin
      rw [gnew_fresh bd he hg hi] at this
      exact absurd this (by decide)
  · intro b hb i hi
    rw [eB] at hb
    rcases List.mem_append.mp hb with ha | hg
    · exact hr.fresh b (nonB ha) i hi
    · exact gnew_fresh bd he hg hi
  · intro b hb hb0
    rw [eB] at hb
    rcases List.mem_append.mp hb with ha | hg
    · exact ⟨Agree.mapped (non_agree bd he ha) (hr.own b (nonB ha) hb0).1, (hr.own b (nonB ha) hb0).2⟩
    · exact GR.own _ _ he.inv.ok b hg
  · intro b hb hb0
    rw [eB] at hb
    rcases List.mem_append.mp hb with ha | hg
    · exact hr.gh b (nonB ha) hb0
    · exact he.inv.gh b hg hb0

/-- **`Body` and the decoded structures through a `GPow` callee**, the `GPow` its effect's, DF and RSP unchanged. -/
theorem keep_g {x : MemW × S.G × AdvW} {tr : TrW} (hd : DecAt GR m st.data.dmem x tr)
    (hdf : st'.data.df = st.data.df) (hrsp : rspOf st'.data = rspOf st.data) :
    Body GR m st' ∧ DecAt GR m st'.data.dmem (x.1, gw, x.2.2) tr := by
  have hs := bd.stk
  have hr := bd.rep
  have fw' := fun (o : Nat) (h1 : o + 8 ≤ 1744) (h2 : avoid o 8 = true) (h3 : o + 8 ≤ 640 ∨ 728 ≤ o) =>
    (fr_agreeG bd he h1 h2 h3).wd (Nat.le_refl 8)
  have hnot : ∀ q, (m.dmem.get? q).isSome → ¬InG GR st.data.dmem (at' (Fr m) 640) q := fun q hq h => by
    rw [inG_fresh bd h] at hq
    exact absurd hq (by decide)
  have hw0 : word st'.data.dmem (Fr m) = word st.data.dmem (Fr m) := by
    have e := fw' 0 (by decide) (by decide) (.inl (by decide))
    rwa [at0] at e
  have hT := non_agree bd he (ng_O _ _ _ (b := (word st.data.dmem (Fr m), 16 * (ctx m).nops)) (by simp))
  refine ⟨⟨hs, hrsp.trans bd.rsp, ⟨fun p hp => (fw' p.1 (ws_ok m p hp).1 (ws_ok m p hp).2
      (.inr (ws_ge728 m p hp))).trans (bd.cf.words p hp), hdf.trans bd.cf.df,
      fun q hq => he.kept q (hnot q hq) (bd.cf.kept q hq)⟩,
    fun q hq hb hq' => (he.same q fun h => ?_).trans (bd.keep q hq hb hq'), rep_g bd he, bd.pos, bd.hlen,
    by rw [fw' 24 (by decide) (by decide) (.inl (by decide))]; exact bd.w24,
    by rw [fw' 32 (by decide) (by decide) (.inl (by decide))]; exact bd.w32, ?_,
    by rw [fw' 496 (by decide) (by decide) (.inl (by decide))]; exact bd.w496, bd.prog, fun pc hpc => ?_, bd.al⟩,
    ?_⟩
  · rcases h with h | h | h | h | h
    · exact hq (ghdr_win bd h)
    · exact hnot q hq' h
    · exact hq (scr_win hs h)
    · have := bd.keep q hq hb hq'
      rw [h] at this
      rw [← this] at hq'
      exact absurd hq' (by decide)
    · exact hb h
  · have e : u32 st'.data.dmem (at' (Fr m) 40) = u32 st.data.dmem (at' (Fr m) 40) := by
      unfold u32
      rw [(fr_agreeG bd he (o := 40) (n := 4) (by decide) (by decide) (.inl (by decide))).wdN (Nat.le_refl 4)]
    rw [e]
    exact bd.w40
  · rw [hw0, hT.at (o := 16 * pc) (by omega), hT.at (o := 16 * pc + 8) (by omega)]
    exact bd.tbl pc hpc
  have hM : MemFoot st.data.dmem st'.data.dmem (at' (Fr m) 272) := by
    have hc : VecAt st.data.dmem (at' (at' (Fr m) 272) 56) 8 := by rw [at_add]; exact hr.chains
    have he' : VecAt st.data.dmem (at' (at' (Fr m) 272) 80) 8 := by rw [at_add]; exact hr.edges
    have hu : VecAt st.data.dmem (at' (at' (Fr m) 272) 104) 4 := by rw [at_add]; exact hr.unread
    exact ⟨fr_agreeG bd he (by decide) (by decide) (by decide),
      agree_mono (non_agree bd he (ng_arr _ _ _)) (vec_part hr.pages.vec),
      fun j hj => non_agree bd he (ng_page _ _ _ hj),
      non_agree bd he (ng_M5 _ _ _ (b := (GPowX.mP st.data.dmem (at' (at' (Fr m) 272) 24),
        24 * GPowX.mN st.data.dmem (at' (at' (Fr m) 272) 24))) (by simp)),
      agree_mono (non_agree bd he (ng_M5 _ _ _ (b := vblk st.data.dmem (at' (at' (Fr m) 272) 56) 8) (by simp)))
        (vec_part hc),
      agree_mono (non_agree bd he (ng_M5 _ _ _ (b := vblk st.data.dmem (at' (at' (Fr m) 272) 80) 8) (by simp)))
        (vec_part he'),
      agree_mono (non_agree bd he (ng_M5 _ _ _ (b := vblk st.data.dmem (at' (at' (Fr m) 272) 104) 4) (by simp)))
        (vec_part hu)⟩
  refine ⟨by rw [memOf_congr hM]; exact hd.1, he.dec, ?_, ?_⟩
  · rw [advOf_congr (fr_agreeG bd he (o := 912) (n := 48) (by decide) (by decide) (by decide))
      (agree_mono (non_agree bd he (ng_O _ _ _ (b := vblk st.data.dmem (at' (Fr m) 912) 8) (by simp)))
        (vec_part hr.next))]
    exact hd.2.2.1
  · have hb : VecAt st.data.dmem (at' (at' (Fr m) 736) 144) 4 := by rw [at_add]; exact hr.bc
    rw [trOf_congr (fr_agreeG bd he (o := 736) (n := 168) (by decide) (by decide) (by decide)) (fun t ht => by
        have hv : VecAt st.data.dmem (at' (at' (Fr m) 736) (24 * t)) 4 := by rw [at_add]; exact hr.rows t ht
        have hm := ng_row st.data.dmem (Fr m) (ctx m).nops ht
        rw [← at_add] at hm
        exact agree_mono (non_agree bd he hm) (vec_part hv))
      (by
        have hm := ng_O st.data.dmem (Fr m) (ctx m).nops (b := vblk st.data.dmem (at' (Fr m) 880) 4) (by simp)
        rw [show at' (Fr m) 880 = at' (at' (Fr m) 736) 144 from (at_add _ 736 144).symm] at hm
        exact agree_mono (non_agree bd he hm) (vec_part hb))]
    exact hd.2.2.2

end

/-- **A `GPow` callee's entry facts** from `Body`, at a call from the loop (RSP `F8 m`). -/
theorem gCallAt_of {S : Sem} {GR : GRep S} {m : MachineData} {st : MachineState} (bd : Body GR m st)
    {d1 : MachineData} (hd : d1.dmem = st.data.dmem) (hdf : d1.df = st.data.df) (hr : rspOf d1 = F8 m) :
    GCallAt GR d1 (at' (Fr m) 640) := by
  have hs := bd.stk
  have hrep := bd.rep
  have hw := w_call hs hr
  have e1 := fr_nat hs
  have e2 := wn_nat hs
  have e3 := f8_nat hs
  have hsp := hs.sp
  have hF := fr_nw hs
  have hc : cStk = 4096 := rfl
  obtain ⟨hWn, hWg⟩ := win_facts hs
  unfold NoWrap nWn at hWn
  unfold Apart nWn at hWg
  have hfm : Mapped st.data.dmem (Fr m) 1744 := (fr_map hs).1.of_kept bd.cf.kept
  have eM : (at' (Fr m) 640).toNat = (Fr m).toNat + 640 := X86.Sym.toNat_add_ofNat _ _ (by omega)
  have hgB : ∀ b ∈ GR.blk st.data.dmem (at' (Fr m) 640), b ∈ blocks GR st.data.dmem (Fr m) (ctx m).nops :=
    fun b hb => mem_g GR _ _ _ hb
  have hap := hrep.apart
  rw [blocks_split] at hap
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr, e3]; omega_only [hsp, hc]
  · rw [hw, hd]; exact (hs.wMap.mono (by omega_only [hc])).of_kept bd.cf.kept
  · rw [hw]; unfold NoWrap; omega_only [hWn, hc]
  · rw [hw]; unfold Apart; omega_only [hWg, hc]
  · rw [hdf, bd.cf.df]; exact hs.df
  · rw [hd]; exact hrep.g
  · rw [hd]; exact (List.pairwise_append.mp hap).2.1
  · rw [hd]; exact fun b hb h0 => hrep.gh b (hgB b hb) h0
  · rw [hd]
    intro b hb h0
    refine apart_of_out (hrep.own b (hgB b hb) h0).2 (Nat.pos_of_ne_zero h0) (by decide) fun i hi hin => ?_
    obtain ⟨hj, hq⟩ := inRange_eq hin
    have h1 := win_some bd (fr_win hs (o := 640) (n := 88) (by decide) hi)
    rw [← hq, hrep.fresh b (hgB b hb) _ hj] at h1
    exact absurd h1 (by decide)
  · rw [hd]; exact hrep.glive
  · rw [hd]; exact hfm.shift (by decide)
  · unfold NoWrap; rw [eM]; omega_only [hF]
  · rw [hw]; unfold Apart; rw [eM]; omega_only [e1, e2, hsp, hc]
  · unfold Apart; rw [eM]; omega_only [e1, e2, hsp, hc, hWg, hF]
  · rw [hw, hd]
    intro b hb h0
    exact (hrep.win b (hgB b hb) h0).mono (Nat.le_refl _) (by unfold nWn; omega_only [hc])
  · rw [hr, e3]
    have := bd.al
    omega_only [this, hsp, hc]

end

end X86.Pilot.ExecScalarsGKeep
