module

public import X86.Pilot.ExecScalarsVecKeep2

/-!
# `cpu::execute::execute_scalars`: `keep_vec`, the representation and `Body`
-/

namespace X86.Pilot.ExecScalarsVecKeep

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsKeep X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemKeep X86.Pilot.ExecScalarsMemAt
open X86.Pilot.ExecScalarsGKeep

@[expose] public section

variable [AllocModel]

section
variable {S : Sem} {GR : GRep S} {m : MachineData} {st st' : MachineState} {t : Nat}
  (bd : Body GR m st) (ht : t < 7) (hf : SameOutside st.data.dmem st'.data.dmem (VX m st.data.dmem t))
  (hk : Kept st.data.dmem st'.data.dmem)
include bd ht hf

theorem oa_mem {b : BitVec 64 × Nat} (hb : b ∈ memBlocks st.data.dmem (at' (Fr m) 272)) :
    Agree st.data.dmem st'.data.dmem b.1 b.2 := oa bd ht hf (.mem hb)

theorem g_vec : GR.dec st'.data.dmem (at' (Fr m) 640) = GR.dec st.data.dmem (at' (Fr m) 640) ∧
    (GR.ok st'.data.dmem (at' (Fr m) 640) ↔ GR.ok st.data.dmem (at' (Fr m) 640)) ∧
      GR.blk st'.data.dmem (at' (Fr m) 640) = GR.blk st.data.dmem (at' (Fr m) 640) :=
  GR.congr _ _ _ (fa bd ht hf (o := 640) (n := 96) (by decide) (by decide) (.inl (by omega)))
    fun b hb => oa bd ht hf (.g hb)

include hk

theorem pages_vec : PagesAt st'.data.dmem (at' (Fr m) 272) ∧
    lenAt st'.data.dmem (at' (Fr m) 272) = lenAt st.data.dmem (at' (Fr m) 272) ∧
    ∀ j < lenAt st.data.dmem (at' (Fr m) 272),
      pptr st'.data.dmem (at' (Fr m) 272) j = pptr st.data.dmem (at' (Fr m) 272) j := by
  have hX : Outside st.data.dmem (at' (Fr m) 272) (VX m st.data.dmem t) :=
    ⟨fun _ hi => notVX_fr bd ht (o := 272) (n := 24) (by decide) (by decide) (.inl (by omega)) hi,
      fun _ hi => notVX_oth bd ht (.mem (b := vblk st.data.dmem (at' (Fr m) 272) 24)
        (List.mem_append_right _ (by simp))) hi,
      fun j hj _ hi => notVX_oth bd ht (.mem (b := (pptr st.data.dmem (at' (Fr m) 272) j, 1572864))
        (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))) hi⟩
  have ⟨h1, _, _, h4, h5⟩ := bd.rep.pages.keep hf hX (live_vx bd ht hf) hk
  exact ⟨h1, h4, h5⟩

theorem blocks_vec : blocks GR st'.data.dmem (Fr m) (ctx m).nops = blocks GR st.data.dmem (Fr m) (ctx m).nops := by
  obtain ⟨-, hl, hpp⟩ := pages_vec bd ht hf hk
  have v := fun (o : Nat) (h1 : o + 24 ≤ 1744) (h2 : avoid o 24 = true) (h3 : o + 24 ≤ 736) =>
    fa bd ht hf h1 h2 (.inl (by omega))
  have hA : (List.range (lenAt st'.data.dmem (at' (Fr m) 272))).map
      (fun j => (pptr st'.data.dmem (at' (Fr m) 272) j, 1572864)) =
      (List.range (lenAt st.data.dmem (at' (Fr m) 272))).map
      (fun j => (pptr st.data.dmem (at' (Fr m) 272) j, 1572864)) := by
    rw [hl]
    exact List.map_congr_left fun j hj => by rw [hpp j (List.mem_range.mp hj)]
  have hR : (List.range 6).map (fun u => vblk st'.data.dmem (at' (Fr m) (736 + 24 * u)) 4) =
      (List.range 6).map (fun u => vblk st.data.dmem (at' (Fr m) (736 + 24 * u)) 4) :=
    List.map_congr_left fun u hu => vblk_eq16 (tv_hdr bd ht hf (u := u) (by have := List.mem_range.mp hu; omega))
  have hh := fa bd ht hf (o := 296) (n := 32) (by decide) (by decide) (.inl (by omega))
  have eP : GPowX.mP st'.data.dmem (at' (Fr m) 296) = GPowX.mP st.data.dmem (at' (Fr m) 296) :=
    hh.atR (o := 8) (by decide)
  have eN : GPowX.mN st'.data.dmem (at' (Fr m) 296) = GPowX.mN st.data.dmem (at' (Fr m) 296) := by
    unfold GPowX.mN
    rw [hh.atR (o := 16) (by decide)]
  have hw0 : word st'.data.dmem (Fr m) = word st.data.dmem (Fr m) := by
    have e := (fa bd ht hf (o := 0) (n := 8) (by decide) (by decide) (.inl (by omega))).wd (Nat.le_refl 8)
    rwa [at0] at e
  have hbc : vblk st'.data.dmem (at' (Fr m) 880) 4 = vblk st.data.dmem (at' (Fr m) 880) 4 :=
    vblk_eq16 (tv_hdr bd ht hf (u := 6) (by decide))
  have h912 : vblk st'.data.dmem (at' (Fr m) 912) 8 = vblk st.data.dmem (at' (Fr m) 912) 8 :=
    vblk_eq (fa bd ht hf (o := 912) (n := 24) (by decide) (by decide) (.inr (by omega)))
  unfold blocks memBlocks othBlocks
  rw [hA, hR, (g_vec bd ht hf).2.2, hw0, e296, eP, eN, hbc, h912,
    vblk_eq (v 272 (by decide) (by decide) (by decide)),
    at_add _ 272 56, at_add _ 272 80, at_add _ 272 104,
    vblk_eq (v (272 + 56) (by decide) (by decide) (by decide)),
    vblk_eq (v (272 + 80) (by decide) (by decide) (by decide)),
    vblk_eq (v (272 + 104) (by decide) (by decide) (by decide))]

omit hk in
/-- Another vector's length is kept. -/
theorem len_oth {u : Nat} (hu : u < 7) (hut : u ≠ t) :
    lenAt st'.data.dmem (tv (Fr m) u) = lenAt st.data.dmem (tv (Fr m) u) := by
  have h8 := fa bd ht hf (o := 736 + 24 * u + 16) (n := 8) (by omega) (by
    rcases Nat.lt_or_ge u 6 with h | h
    · have h' := (rows_ok u h).2
      unfold avoid at h' ⊢
      simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h' ⊢
      intro r hr
      rcases h' r hr with h'' | h''
      · exact .inl (by omega)
      · exact .inr (by omega)
    · obtain rfl : u = 6 := by omega
      decide) (by
    rcases Nat.lt_or_gt_of_ne hut with h | h
    · exact .inl (by omega)
    · exact .inr (by omega))
  unfold lenAt tv
  have e2 : at' (Fr m) (736 + 24 * u) + 16#64 = at' (Fr m) (736 + 24 * u + 16) := at_add _ _ 16
  rw [e2, h8.wd (Nat.le_refl 8)]

variable (hlen : lenAt st'.data.dmem (tv (Fr m) t) ≤ capAt st.data.dmem (tv (Fr m) t))
  (hbcl : t = 6 → lenAt st'.data.dmem (tv (Fr m) t) = lenAt st.data.dmem (tv (Fr m) t))
  (hge : t < 6 → lenAt st.data.dmem (tv (Fr m) t) ≤ lenAt st'.data.dmem (tv (Fr m) t))
include hlen hbcl hge

theorem rep_vec : Rep GR m (Wn m) nWn st'.data.dmem (Fr m) (ctx m).nops (nStreams m) := by
  have hr := bd.rep
  have hl := live_vx bd ht hf
  obtain ⟨hp, hlen', -⟩ := pages_vec bd ht hf hk
  have eB := blocks_vec bd ht hf hk
  have hh := fa bd ht hf (o := 296) (n := 32) (by decide) (by decide) (.inl (by omega))
  have v := fun (o : Nat) (h1 : o + 24 ≤ 1744) (h2 : avoid o 24 = true) (h3 : o + 24 ≤ 736 ∨ 904 ≤ o) =>
    fa bd ht hf h1 h2 (by omega)
  have hw0 : word st'.data.dmem (Fr m) = word st.data.dmem (Fr m) := by
    have e := (fa bd ht hf (o := 0) (n := 8) (by decide) (by decide) (.inl (by omega))).wd (Nat.le_refl 8)
    rwa [at0] at e
  refine ⟨hp, ?_, ?_, vecAt_keep hr.chains (v 328 (by decide) (by decide) (by decide)) hl hk,
    vecAt_keep hr.edges (v 352 (by decide) (by decide) (by decide)) hl hk,
    vecAt_keep hr.unread (v 376 (by decide) (by decide) (by decide)) hl hk, (g_vec bd ht hf).2.1.mpr hr.g,
    vecAt_keep hr.next (v 912 (by decide) (by decide) (by decide)) hl hk,
    by rw [(vec_hdr (v 912 (by decide) (by decide) (by decide))).2.2]; exact hr.nextLen,
    fun u hu => tv_vec bd ht hf hk (u := u) (by omega) (hr.rows u hu) hlen,
    tv_vec bd ht hf hk (u := 6) (by decide) hr.bc hlen, ?_, ?_,
    by rw [eB]; exact hr.apart, by rw [eB]; exact hr.win, by rw [eB]; exact hr.fresh,
    fun b hb h0 => by rw [eB] at hb; exact ⟨(hr.own b hb h0).1.of_kept hk, (hr.own b hb h0).2⟩, ?_,
    by rw [eB]; exact hr.gh, fun b hb h0 => by rw [(g_vec bd ht hf).2.2] at hb; rw [hl]; exact hr.glive b hb h0, ?_⟩
  · unfold UsedOk usedAt
    rw [hlen', (fa bd ht hf (o := 272) (n := 144) (by decide) (by decide) (.inl (by omega))).atR (o := 128)
      (by decide)]
    exact hr.used
  · refine (hr.links.keep hf (fun q hq => ⟨fun hin => ?_, fun _ hin => ?_⟩) fun _ => hl _).1
    · obtain ⟨hk', hq'⟩ := inRange_eq hin
      exact notVX_fr bd ht (o := 296) (n := 32) (by decide) (by decide) (.inl (by omega)) hk' (by rw [hq']; exact hq)
    · obtain ⟨hk', hq'⟩ := inRange_eq hin
      have hb : (GPowX.mP st.data.dmem (at' (at' (Fr m) 272) 24),
          24 * GPowX.mN st.data.dmem (at' (at' (Fr m) 272) 24)) ∈ memBlocks st.data.dmem (at' (Fr m) 272) :=
        List.mem_append_right _ (by simp)
      rw [e296] at hb
      exact notVX_oth bd ht (.mem hb) hk' (by rw [hq']; exact hq)
  · by_cases h6 : t = 6
    · have e := hbcl h6
      subst h6
      exact e.trans hr.bcLen
    · have h8 := fa bd ht hf (o := 896) (n := 8) (by decide) (by decide) (.inr (by omega))
      have e2 : at' (Fr m) 880 + 16#64 = at' (Fr m) 896 := at_add _ 880 16
      unfold lenAt
      rw [e2, h8.wd (Nat.le_refl 8)]
      have := hr.bcLen
      unfold lenAt at this
      rwa [e2] at this
  · rw [(fa bd ht hf (o := 440) (n := 8) (by decide) (by decide) (.inl (by omega))).wd (Nat.le_refl 8), hw0, hl]
    obtain ⟨h1, h2, h3, h4⟩ := hr.hints
    exact ⟨h1, h2, h3.of_kept hk, h4⟩
  · unfold GPowX.mN GPowX.mL
    rw [hh.atR (o := 16) (by decide), hh.atR (o := 24) (by decide)]
    exact hr.half
  · intro u hu
    have hc : capAt st'.data.dmem (tv (Fr m) u) = capAt st.data.dmem (tv (Fr m) u) := by
      unfold capAt; rw [(tv_hdr bd ht hf (u := u) (by omega)).wd (by decide)]
    have h0 := hr.rcap u hu
    show capAt st'.data.dmem (tv (Fr m) u) ≤ 2 * lenAt st'.data.dmem (tv (Fr m) u) + 58
    rw [hc]
    by_cases hut : u = t
    · subst hut
      have := hge hu
      unfold tv at this ⊢
      omega
    · rw [len_oth bd ht hf (by omega) hut]
      exact h0

/-- **`Body` and the decoded structures through an in-place change to trace vector `t`**, the trace decoded afresh,
DF and RSP unchanged. -/
theorem keep_vec {x : MemW × S.G × AdvW} {tr : TrW} (hd : DecAt GR m st.data.dmem x tr)
    (hdf : st'.data.df = st.data.df) (hrsp : rspOf st'.data = rspOf st.data) :
    Body GR m st' ∧ DecAt GR m st'.data.dmem x (trOf st'.data.dmem (at' (Fr m) 736)) := by
  have hs := bd.stk
  have hr := bd.rep
  have fw' := fun (o : Nat) (h1 : o + 8 ≤ 1744) (h2 : avoid o 8 = true) (h3 : o + 8 ≤ 736) =>
    (fa bd ht hf h1 h2 (.inl (by omega))).wd (Nat.le_refl 8)
  have hw0 : word st'.data.dmem (Fr m) = word st.data.dmem (Fr m) := by
    have e := fw' 0 (by decide) (by decide) (by decide)
    rwa [at0] at e
  have hT := oa bd ht hf (.hints (GR := GR) (d := st.data.dmem) (F := Fr m) (n := (ctx m).nops) (t := t))
  have hws : ∀ p ∈ ws m, 1688 ≤ p.1 := by
    have h : ∀ o ∈ (ws m).map Prod.fst, 1688 ≤ o := by
      show ∀ o ∈ [1688, 1696, 1704, 1712, 1720, 1728, 1736], 1688 ≤ o
      decide
    exact fun p hp => h p.1 (List.mem_map_of_mem hp)
  refine ⟨⟨hs, hrsp.trans bd.rsp, bd.cf.keep hf (fun p hp i hi => notVX_fr bd ht (ws_ok m p hp).1 (ws_ok m p hp).2
      (.inr (by have := hws p hp; omega)) hi) hdf hk,
    fun q hq hb hq' => (hf q fun h => ?_).trans (bd.keep q hq hb hq'), rep_vec bd ht hf hk hlen hbcl hge, bd.pos,
    bd.hlen, by rw [fw' 24 (by decide) (by decide) (by decide)]; exact bd.w24,
    by rw [fw' 32 (by decide) (by decide) (by decide)]; exact bd.w32, ?_,
    by rw [fw' 496 (by decide) (by decide) (by decide)]; exact bd.w496, bd.prog, fun pc hpc => ?_, bd.al⟩, ?_⟩
  · rcases h with h | h | h
    · exact hq (scr_win hs h)
    · obtain ⟨hk', he⟩ := inRange_eq h
      have := fr_win hs (o := 736 + 24 * t + 16) (n := 8) (by omega) hk'
      rw [he] at this
      exact hq this
    · obtain ⟨hk', he⟩ := inRange_eq h
      have h2 : m.dmem.get? ((vblk st.data.dmem (tv (Fr m) t) 4).1 + BitVec.ofNat 64 _) = none :=
        hr.fresh _ (tgtB ht) _ hk'
      rw [he] at h2
      rw [h2] at hq'
      exact absurd hq' (by decide)
  · have e : u32 st'.data.dmem (at' (Fr m) 40) = u32 st.data.dmem (at' (Fr m) 40) := by
      unfold u32
      rw [(fa bd ht hf (o := 40) (n := 4) (by decide) (by decide) (.inl (by omega))).wdN (Nat.le_refl 4)]
    rw [e]
    exact bd.w40
  · rw [hw0, hT.at (o := 16 * pc) (by omega), hT.at (o := 16 * pc + 8) (by omega)]
    exact bd.tbl pc hpc
  have hM : MemFoot st.data.dmem st'.data.dmem (at' (Fr m) 272) := by
    have hc : VecAt st.data.dmem (at' (at' (Fr m) 272) 56) 8 := by rw [at_add]; exact hr.chains
    have he' : VecAt st.data.dmem (at' (at' (Fr m) 272) 80) 8 := by rw [at_add]; exact hr.edges
    have hu : VecAt st.data.dmem (at' (at' (Fr m) 272) 104) 4 := by rw [at_add]; exact hr.unread
    exact ⟨fa bd ht hf (by decide) (by decide) (.inl (by omega)),
      agree_mono (oa_mem bd ht hf (b := vblk st.data.dmem (at' (Fr m) 272) 24) (List.mem_append_right _ (by simp)))
        (vec_part hr.pages.vec),
      fun j hj => oa_mem bd ht hf (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)),
      oa_mem bd ht hf (b := (GPowX.mP st.data.dmem (at' (at' (Fr m) 272) 24),
        24 * GPowX.mN st.data.dmem (at' (at' (Fr m) 272) 24))) (List.mem_append_right _ (by simp)),
      agree_mono (oa_mem bd ht hf (b := vblk st.data.dmem (at' (at' (Fr m) 272) 56) 8)
        (List.mem_append_right _ (by simp))) (vec_part hc),
      agree_mono (oa_mem bd ht hf (b := vblk st.data.dmem (at' (at' (Fr m) 272) 80) 8)
        (List.mem_append_right _ (by simp))) (vec_part he'),
      agree_mono (oa_mem bd ht hf (b := vblk st.data.dmem (at' (at' (Fr m) 272) 104) 4)
        (List.mem_append_right _ (by simp))) (vec_part hu)⟩
  refine ⟨by rw [memOf_congr hM]; exact hd.1, by rw [(g_vec bd ht hf).1]; exact hd.2.1, ?_, rfl⟩
  rw [advOf_congr (fa bd ht hf (o := 912) (n := 48) (by decide) (by decide) (.inr (by omega)))
    (agree_mono (oa bd ht hf .next) (vec_part hr.next))]
  exact hd.2.2.1

end

end

end X86.Pilot.ExecScalarsVecKeep
