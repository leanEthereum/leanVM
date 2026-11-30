module

public import X86.Pilot.ExecScalarsKeep

/-!
# `cpu::execute::execute_scalars`: the end's body through scratch writes

`ExecScalarsKeep` for `EBody` (the hints table at a fixed `tp`, `RepT`): `keep_scrE`.
-/

namespace X86.Pilot.ExecScalarsEKeep

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsKeep

@[expose] public section

variable [AllocModel]

section
variable {S : Sem} (GR : GRep S) (d : DataMem) (F tp : BitVec 64) (n : Nat)

omit [AllocModel] in
theorem mem_MT {b : BitVec 64 × Nat}
    (h : b ∈ [vblk d (at' F 272) 24, (GPowX.mP d (at' (at' F 272) 24), 24 * GPowX.mN d (at' (at' F 272) 24)),
      vblk d (at' (at' F 272) 56) 8, vblk d (at' (at' F 272) 80) 8, vblk d (at' (at' F 272) 104) 4]) :
    b ∈ blocksT GR d F tp n :=
  List.mem_append_left _ (List.mem_append_right _ h)

omit [AllocModel] in
theorem mem_pageT {j : Nat} (hj : j < lenAt d (at' F 272)) :
    (pptr d (at' F 272) j, 1572864) ∈ blocksT GR d F tp n :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))

omit [AllocModel] in
theorem mem_OT {b : BitVec 64 × Nat} (h : b ∈ [vblk d (at' F 912) 8, vblk d (at' F 880) 4, (tp, 16 * n)]) :
    b ∈ blocksT GR d F tp n :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ h))

omit [AllocModel] in
theorem mem_rowT {t : Nat} (ht : t < 6) : vblk d (at' F (736 + 24 * t)) 4 ∈ blocksT GR d F tp n :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)))

omit [AllocModel] in
theorem mem_gT {b : BitVec 64 × Nat} (h : b ∈ GR.blk d (at' F 640)) : b ∈ blocksT GR d F tp n :=
  List.mem_append_right _ (List.mem_append_right _ h)

end

section
variable {S : Sem} {GR : GRep S} {m : MachineData} {d d' : DataMem} {tp : BitVec 64} {n ns : Nat}
  (hs : Stk (1736 + cStk) m) (hr : RepT GR m (Wn m) nWn d (Fr m) tp n ns) (hf : SameOutside d d' (Scr m))
  (hk : Kept d d')
include hs hr

/-- A byte of a block the end owns is not scratch. -/
theorem blk_outT {b : BitVec 64 × Nat} (hb : b ∈ blocksT GR d (Fr m) tp n) {i : Nat} (hi : i < b.2) :
    ¬Scr m (b.1 + BitVec.ofNat 64 i) := fun hq => by
  obtain ⟨hk, he⟩ := inRange_eq (scr_win hs hq)
  have hm := hs.wMap _ (show (b.1 + BitVec.ofNat 64 i - Wn m).toNat < stack + (1736 + cStk) + 8 by
    unfold nWn at hk; omega)
  change (m.dmem.get? (Wn m + _)).isSome at hm
  rw [he, hr.fresh b hb i hi] at hm
  exact absurd hm (by decide)

include hf

theorem blk_agreeT {b : BitVec 64 × Nat} (hb : b ∈ blocksT GR d (Fr m) tp n) : Agree d d' b.1 b.2 :=
  fun _ hi => hf _ (blk_outT hs hr hb hi)

include hk

theorem pages_keepT : PagesAt d' (at' (Fr m) 272) ∧ ptrAt d' (at' (Fr m) 272) = ptrAt d (at' (Fr m) 272) ∧
    lenAt d' (at' (Fr m) 272) = lenAt d (at' (Fr m) 272) ∧
    ∀ j < lenAt d (at' (Fr m) 272), pptr d' (at' (Fr m) 272) j = pptr d (at' (Fr m) 272) j := by
  have hX : Outside d (at' (Fr m) 272) (Scr m) :=
    ⟨fun _ hi => fr_out hs (o := 272) (n := 24) (by decide) (by decide) hi,
      fun _ hi => blk_outT hs hr (b := vblk d (at' (Fr m) 272) 24) (mem_MT GR d (Fr m) tp n (by simp)) hi,
      fun j hj _ hi => blk_outT hs hr (b := (pptr d (at' (Fr m) 272) j, 1572864)) (mem_pageT GR d (Fr m) tp n hj) hi⟩
  have ⟨h1, _, h3, h4, h5⟩ := hr.pages.keep hf hX (live_keep hs hf) hk
  exact ⟨h1, h3, h4, h5⟩

omit hk in
theorem g_keepT : GR.dec d' (at' (Fr m) 640) = GR.dec d (at' (Fr m) 640) ∧
    (GR.ok d' (at' (Fr m) 640) ↔ GR.ok d (at' (Fr m) 640)) ∧
      GR.blk d' (at' (Fr m) 640) = GR.blk d (at' (Fr m) 640) :=
  GR.congr d d' _ (fr_agree hs hf (o := 640) (n := 96) (by decide) (by decide))
    fun b hb => blk_agreeT hs hr hf (mem_gT GR d (Fr m) tp n hb)

theorem blocks_keepT : blocksT GR d' (Fr m) tp n = blocksT GR d (Fr m) tp n := by
  obtain ⟨-, -, hl, hpp⟩ := pages_keepT hs hr hf hk
  have hA : (List.range (lenAt d' (at' (Fr m) 272))).map (fun j => (pptr d' (at' (Fr m) 272) j, 1572864)) =
      (List.range (lenAt d (at' (Fr m) 272))).map (fun j => (pptr d (at' (Fr m) 272) j, 1572864)) := by
    rw [hl]
    exact List.map_congr_left fun j hj => by rw [hpp j (List.mem_range.mp hj)]
  have hR : (List.range 6).map (fun t => vblk d' (at' (Fr m) (736 + 24 * t)) 4) =
      (List.range 6).map (fun t => vblk d (at' (Fr m) (736 + 24 * t)) 4) :=
    List.map_congr_left fun t ht => by
      have h := rows_ok t (List.mem_range.mp ht)
      exact vblk_eq (fr_agree hs hf h.1 h.2)
  have ⟨eP, eN⟩ := map_hdr hs hf
  unfold blocksT memBlocks othBlocksT
  rw [hA, hR, (g_keepT hs hr hf).2.2, e296, eP, eN,
    vblk_eq (fr_agree hs hf (o := 272) (n := 24) (by decide) (by decide)),
    vblk_eq (fr_agree hs hf (o := 912) (n := 24) (by decide) (by decide)),
    vblk_eq (fr_agree hs hf (o := 880) (n := 24) (by decide) (by decide)),
    at_add _ 272 56, at_add _ 272 80, at_add _ 272 104,
    vblk_eq (fr_agree hs hf (o := 272 + 56) (n := 24) (by decide) (by decide)),
    vblk_eq (fr_agree hs hf (o := 272 + 80) (n := 24) (by decide) (by decide)),
    vblk_eq (fr_agree hs hf (o := 272 + 104) (n := 24) (by decide) (by decide))]

theorem rep_keepT : RepT GR m (Wn m) nWn d' (Fr m) tp n ns := by
  have hl := live_keep hs hf
  have ⟨hp, _, hlen, _⟩ := pages_keepT hs hr hf hk
  have eB := blocks_keepT hs hr hf hk
  have ⟨eP, eN⟩ := map_hdr hs hf
  have eL := map_len hs hf
  have v := fun (o : Nat) (h1 : o + 24 ≤ 1744) (h2 : avoid o 24 = true) => fr_agree hs hf h1 h2
  refine ⟨hp, ?_, ?_, vecAt_keep hr.chains (v 328 (by decide) (by decide)) hl hk,
    vecAt_keep hr.edges (v 352 (by decide) (by decide)) hl hk,
    vecAt_keep hr.unread (v 376 (by decide) (by decide)) hl hk, (g_keepT hs hr hf).2.1.mpr hr.g,
    vecAt_keep hr.next (v 912 (by decide) (by decide)) hl hk,
    by rw [(vec_hdr (v 912 (by decide) (by decide))).2.2]; exact hr.nextLen,
    fun t ht => vecAt_keep (hr.rows t ht) (v _ (rows_ok t ht).1 (rows_ok t ht).2) hl hk,
    vecAt_keep hr.bc (v 880 (by decide) (by decide)) hl hk,
    by rw [(vec_hdr (v 880 (by decide) (by decide))).2.2]; exact hr.bcLen, ?_,
    by rw [eB]; exact hr.apart, by rw [eB]; exact hr.win, by rw [eB]; exact hr.fresh,
    fun b hb h0 => by rw [eB] at hb; exact ⟨(hr.own b hb h0).1.of_kept hk, (hr.own b hb h0).2⟩,
    by rw [eN, eL]; exact hr.half, by rw [eB]; exact hr.gh,
    fun b hb h0 => by rw [(g_keepT hs hr hf).2.2] at hb; rw [hl]; exact hr.glive b hb h0,
    rcap_of (fun t ht => v _ (rows_ok t ht).1 (rows_ok t ht).2) hr.rcap⟩
  · unfold UsedOk usedAt
    rw [hlen, (fr_agree hs hf (o := 272) (n := 144) (by decide) (by decide)).atR (o := 128) (by decide)]
    exact hr.used
  · have hX : ∀ q, Scr m q → ¬InRange (at' (Fr m) 296) 32 q ∧
        (GPowX.mN d (at' (Fr m) 296) ≠ 0 →
          ¬InRange (GPowX.mP d (at' (Fr m) 296)) (24 * GPowX.mN d (at' (Fr m) 296)) q) := fun q hq => by
      refine ⟨fun hin => ?_, fun _ hin => ?_⟩
      · obtain ⟨hk', he⟩ := inRange_eq hin
        exact fr_out hs (o := 296) (n := 32) (by decide) (by decide) hk' (by rw [he]; exact hq)
      · obtain ⟨hk', he⟩ := inRange_eq hin
        have hb := mem_MT GR d (Fr m) tp n (b := (GPowX.mP d (at' (at' (Fr m) 272) 24),
          24 * GPowX.mN d (at' (at' (Fr m) 272) 24))) (by simp)
        rw [e296] at hb
        exact blk_outT hs hr hb hk' (by rw [he]; exact hq)
    exact (hr.links.keep hf hX fun _ => hl _).1
  · rw [fw hs hf (o := 440) (by decide) (by decide), hl]
    obtain ⟨h1, h2, h3, h4⟩ := hr.hints
    exact ⟨h1, h2, h3.of_kept hk, h4⟩

omit hk in
theorem dec_keepT {x : MemW × S.G × AdvW} {tr : TrW} (hd : DecAt GR m d x tr) : DecAt GR m d' x tr := by
  have hM : MemFoot d d' (at' (Fr m) 272) := by
    have hc : VecAt d (at' (at' (Fr m) 272) 56) 8 := by rw [at_add]; exact hr.chains
    have he : VecAt d (at' (at' (Fr m) 272) 80) 8 := by rw [at_add]; exact hr.edges
    have hu : VecAt d (at' (at' (Fr m) 272) 104) 4 := by rw [at_add]; exact hr.unread
    exact ⟨fr_agree hs hf (by decide) (by decide),
      agree_mono (blk_agreeT hs hr hf (mem_MT GR d (Fr m) tp n (b := vblk d (at' (Fr m) 272) 24) (by simp)))
        (vec_part hr.pages.vec),
      fun j hj => blk_agreeT hs hr hf (mem_pageT GR d (Fr m) tp n hj),
      blk_agreeT hs hr hf (mem_MT GR d (Fr m) tp n (b := (GPowX.mP d (at' (at' (Fr m) 272) 24),
        24 * GPowX.mN d (at' (at' (Fr m) 272) 24))) (by simp)),
      agree_mono (blk_agreeT hs hr hf
        (mem_MT GR d (Fr m) tp n (b := vblk d (at' (at' (Fr m) 272) 56) 8) (by simp))) (vec_part hc),
      agree_mono (blk_agreeT hs hr hf
        (mem_MT GR d (Fr m) tp n (b := vblk d (at' (at' (Fr m) 272) 80) 8) (by simp))) (vec_part he),
      agree_mono (blk_agreeT hs hr hf
        (mem_MT GR d (Fr m) tp n (b := vblk d (at' (at' (Fr m) 272) 104) 4) (by simp))) (vec_part hu)⟩
  refine ⟨by rw [memOf_congr hM]; exact hd.1, by rw [(g_keepT hs hr hf).1]; exact hd.2.1, ?_, ?_⟩
  · rw [advOf_congr (fr_agree hs hf (o := 912) (n := 48) (by decide) (by decide))
      (agree_mono (blk_agreeT hs hr hf (mem_OT GR d (Fr m) tp n (b := vblk d (at' (Fr m) 912) 8) (by simp)))
        (vec_part hr.next))]
    exact hd.2.2.1
  · have hb : VecAt d (at' (at' (Fr m) 736) 144) 4 := by rw [at_add]; exact hr.bc
    rw [trOf_congr (fr_agree hs hf (o := 736) (n := 168) (by decide) (by decide)) (fun t ht => by
        have hv : VecAt d (at' (at' (Fr m) 736) (24 * t)) 4 := by rw [at_add]; exact hr.rows t ht
        have hm := mem_rowT GR d (Fr m) tp n ht
        rw [← at_add] at hm
        exact agree_mono (blk_agreeT hs hr hf hm) (vec_part hv))
      (by
        have hm := mem_OT GR d (Fr m) tp n (b := vblk d (at' (Fr m) 880) 4) (by simp)
        rw [show at' (Fr m) 880 = at' (at' (Fr m) 736) 144 from (at_add _ 736 144).symm] at hm
        exact agree_mono (blk_agreeT hs hr hf hm) (vec_part hb))]
    exact hd.2.2.2

end

/-- **`EBody` and the decoded structures through a change confined to the frame's scratch bytes**, data memory
kept, DF and RSP unchanged. -/
theorem keep_scrE {S : Sem} {GR : GRep S} {m : MachineData} {st st' : MachineState} {tp : BitVec 64}
    {x : MemW × S.G × AdvW} {tr : TrW} (bd : EBody GR m st tp) (hd : DecAt GR m st.data.dmem x tr)
    (hf : SameOutside st.data.dmem st'.data.dmem (Scr m)) (hk : Kept st.data.dmem st'.data.dmem)
    (hdf : st'.data.df = st.data.df) (hrsp : rspOf st'.data = rspOf st.data) :
    EBody GR m st' tp ∧ DecAt GR m st'.data.dmem x tr := by
  have hs := bd.stk
  exact ⟨⟨hs, hrsp.trans bd.rsp, bd.cf.keep hf (fun p hp _ hi => fr_out hs (ws_ok m p hp).1 (ws_ok m p hp).2 hi)
    hdf hk, fun q hq hb hq' => (hf q fun h => hq (scr_win hs h)).trans (bd.keep q hq hb hq'),
    rep_keepT hs bd.rep hf hk, bd.pos, by rw [fw hs hf (by decide) (by decide)]; exact bd.w24,
    by rw [fw hs hf (by decide) (by decide)]; exact bd.w32, by rw [fu hs hf (by decide) (by decide)]; exact bd.w40,
    bd.prog, bd.al⟩, dec_keepT hs bd.rep hf hd⟩

end

end X86.Pilot.ExecScalarsEKeep
