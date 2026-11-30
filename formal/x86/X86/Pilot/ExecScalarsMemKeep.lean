module

public import X86.Pilot.ExecScalarsMemCall

/-!
# `cpu::execute::execute_scalars`: `Body` through a `Mem` callee

`keep_mem`: from a `Mem` callee's effect (`MemEff`, writing also within the scratch bytes), `Body` and the decoded
structures after it, the `Mem` the effect's. The other blocks and the frame words a cut reads are kept; the `Mem`'s
new blocks are apart from them (each byte an old `Mem` byte or fresh) and from the window.
-/

namespace X86.Pilot.ExecScalarsMemKeep

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsKeep X86.Pilot.ExecScalarsMemCall

@[expose] public section

section
variable {S : Sem} (GR : GRep S) (d : DataMem) (F : BitVec 64) (n : Nat)

theorem oth_O {b : BitVec 64 × Nat} (h : b ∈ [vblk d (at' F 912) 8, vblk d (at' F 880) 4, (word d F, 16 * n)]) :
    b ∈ othBlocks GR d F n :=
  List.mem_append_left _ (List.mem_append_left _ h)

theorem oth_row {t : Nat} (ht : t < 6) : vblk d (at' F (736 + 24 * t)) 4 ∈ othBlocks GR d F n :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩))

theorem oth_g {b : BitVec 64 × Nat} (h : b ∈ GR.blk d (at' F 640)) : b ∈ othBlocks GR d F n :=
  List.mem_append_right _ h

end

theorem ws_ge (m : MachineData) : ∀ p ∈ ws m, 416 ≤ p.1 := by
  have h : ∀ o ∈ (ws m).map Prod.fst, 416 ≤ o := by
    show ∀ o ∈ [1688, 1696, 1704, 1712, 1720, 1728, 1736], 416 ≤ o
    decide
  exact fun p hp => h p.1 (List.mem_map_of_mem hp)

variable [AllocModel]

section
variable {S : Sem} {GR : GRep S} {m : MachineData} {st st' : MachineState} {mw : MemW}
  (bd : Body GR m st) (he : MemEff st.data.dmem st'.data.dmem (at' (Fr m) 272) (Scr m) mw)
include bd he

theorem oth_eq : othBlocks GR st'.data.dmem (Fr m) (ctx m).nops = othBlocks GR st.data.dmem (Fr m) (ctx m).nops := by
  have hR : (List.range 6).map (fun t => vblk st'.data.dmem (at' (Fr m) (736 + 24 * t)) 4) =
      (List.range 6).map (fun t => vblk st.data.dmem (at' (Fr m) (736 + 24 * t)) 4) :=
    List.map_congr_left fun t ht => by
      have h := rows_ok t (List.mem_range.mp ht)
      exact vblk_eq (fr_agree' bd he h.1 h.2 (.inr (by omega)))
  have hw0 : word st'.data.dmem (Fr m) = word st.data.dmem (Fr m) := by
    have e := (fr_agree' bd he (o := 0) (n := 8) (by decide) (by decide) (.inl (by decide))).wd (Nat.le_refl 8)
    rwa [at0] at e
  have hg := GR.congr _ _ (at' (Fr m) 640) (fr_agree' bd he (o := 640) (n := 88) (by decide) (by decide)
    (.inr (by decide))) fun b hb => oth_agree bd he (oth_g GR _ (Fr m) _ hb)
  unfold othBlocks
  rw [hR, hw0, hg.2.2, vblk_eq (fr_agree' bd he (o := 912) (n := 24) (by decide) (by decide) (.inr (by decide))),
    vblk_eq (fr_agree' bd he (o := 880) (n := 24) (by decide) (by decide) (.inr (by decide)))]

/-- Another block's vector through the effect. -/
theorem vec_mem {v : BitVec 64} {e : Nat} (he0 : 0 < e) (hv : VecAt st.data.dmem v e)
    (hA : Agree st.data.dmem st'.data.dmem v 24) (hb : vblk st.data.dmem v e ∈
      othBlocks GR st.data.dmem (Fr m) (ctx m).nops) : VecAt st'.data.dmem v e := by
  have ⟨a, b, c⟩ := vec_hdr hA
  have hc : capAt st'.data.dmem v = capAt st.data.dmem v := by unfold capAt; rw [a]
  refine ⟨by rw [c, hc]; exact hv.le, by rw [hc]; exact hv.capOk, fun h0 => ?_⟩
  rw [hc] at h0 ⊢
  rw [b]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hv.own h0
  have hblk : (vblk st.data.dmem v e).2 = capAt st.data.dmem v * e := by
    show blkAt _ _ _ = _
    unfold blkAt
    simp only [h0, ↓reduceIte]
  have hout : ∀ i < capAt st.data.dmem v * e, ¬InMem st.data.dmem (at' (Fr m) 272) (ptrAt st.data.dmem v +
      BitVec.ofNat 64 i) := fun i hi => oth_notInMem bd hb (by rw [hblk]; exact hi)
  refine ⟨o1, he.live _ _ (Nat.mul_pos (Nat.pos_of_ne_zero h0) he0) o2 o3 hout, fun i hi => he.kept _ (hout i hi)
    (o3 i hi), o4, o5, o6⟩

theorem w0_mem : word st'.data.dmem (Fr m) = word st.data.dmem (Fr m) := by
  have e := (fr_agree' bd he (o := 0) (n := 8) (by decide) (by decide) (.inl (by decide))).wd (Nat.le_refl 8)
  rwa [at0] at e

theorem g_mem : GR.dec st'.data.dmem (at' (Fr m) 640) = GR.dec st.data.dmem (at' (Fr m) 640) ∧
    (GR.ok st'.data.dmem (at' (Fr m) 640) ↔ GR.ok st.data.dmem (at' (Fr m) 640)) ∧
      GR.blk st'.data.dmem (at' (Fr m) 640) = GR.blk st.data.dmem (at' (Fr m) 640) :=
  GR.congr _ _ (at' (Fr m) 640) (fr_agree' bd he (o := 640) (n := 88) (by decide) (by decide) (.inr (by decide)))
    fun b hb => oth_agree bd he (oth_g GR _ (Fr m) _ hb)

/-- **`Rep` through a `Mem` callee.** -/
theorem rep_mem : Rep GR m (Wn m) nWn st'.data.dmem (Fr m) (ctx m).nops (nStreams m) := by
  have hr := bd.rep
  have hs := bd.stk
  have eB : blocks GR st'.data.dmem (Fr m) (ctx m).nops =
      memBlocks st'.data.dmem (at' (Fr m) 272) ++ othBlocks GR st.data.dmem (Fr m) (ctx m).nops := by
    unfold blocks
    rw [oth_eq bd he]
  have v := fun (o : Nat) (h1 : o + 24 ≤ 1744) (h2 : avoid o 24 = true) (h3 : 416 ≤ o) =>
    fr_agree' bd he h1 h2 (.inr h3)
  have hnew : ∀ b ∈ memBlocks st'.data.dmem (at' (Fr m) 272), ∀ i < b.2,
      m.dmem.get? (b.1 + BitVec.ofNat 64 i) = none := fun b hb i hi => by
    rcases he.new b hb i hi with h | h
    · exact inMem_fresh bd h
    · cases hm : m.dmem.get? (b.1 + BitVec.ofNat 64 i) with
      | none => rfl
      | some x =>
        have := bd.cf.kept _ (by rw [hm]; rfl)
        rw [h] at this
        exact absurd this (by decide)
  refine ⟨he.inv.pages, he.inv.used, by have h := he.inv.links; rwa [e296] at h,
    by have h := he.inv.chains; rw [at_add] at h; exact h, by have h := he.inv.edges; rw [at_add] at h; exact h,
    by have h := he.inv.unread; rw [at_add] at h; exact h, (g_mem bd he).2.1.mpr hr.g,
    vec_mem bd he (by decide) hr.next (v 912 (by decide) (by decide) (by decide))
      (oth_O GR _ (Fr m) _ (by simp)),
    by rw [(vec_hdr (v 912 (by decide) (by decide) (by decide))).2.2]; exact hr.nextLen,
    fun t ht => vec_mem bd he (by decide) (hr.rows t ht) (v _ (rows_ok t ht).1 (rows_ok t ht).2 (by omega))
      (oth_row GR _ (Fr m) _ ht),
    vec_mem bd he (by decide) hr.bc (v 880 (by decide) (by decide) (by decide)) (oth_O GR _ (Fr m) _ (by simp)),
    by rw [(vec_hdr (v 880 (by decide) (by decide) (by decide))).2.2]; exact hr.bcLen, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, rcap_of (fun t ht => v _ (rows_ok t ht).1 (rows_ok t ht).2 (by omega)) hr.rcap⟩
  · rw [(fr_agree' bd he (o := 440) (n := 8) (by decide) (by decide) (.inr (by decide))).wd (Nat.le_refl 8),
      w0_mem bd he]
    obtain ⟨h1, h2, h3, h4⟩ := hr.hints
    have hb := oth_O GR st.data.dmem (Fr m) (ctx m).nops (b := (word st.data.dmem (Fr m), 16 * (ctx m).nops))
      (by simp)
    have hout : ∀ i < 16 * (ctx m).nops, ¬InMem st.data.dmem (at' (Fr m) 272)
        (word st.data.dmem (Fr m) + BitVec.ofNat 64 i) := fun i hi => oth_notInMem bd hb hi
    exact ⟨h1, he.live _ _ (by have := bd.pos; omega) h2 h3 hout, fun i hi => he.kept _ (hout i hi) (h3 i hi), h4⟩
  · rw [eB]
    refine List.pairwise_append.mpr ⟨he.inv.apart, (List.pairwise_append.mp hr.apart).2.1,
      fun a ha o ho ha0 ho0 => ?_⟩
    have hoB : o ∈ blocks GR st.data.dmem (Fr m) (ctx m).nops := List.mem_append_right _ ho
    refine apart_symm (apart_of_out (hr.own o hoB ho0).2 (Nat.pos_of_ne_zero ho0) (Nat.pos_of_ne_zero ha0)
      fun i hi hin => ?_)
    obtain ⟨hj, hq⟩ := inRange_eq hin
    rcases he.new a ha i hi with h | h
    · exact oth_notInMem bd ho hj (by rw [hq]; exact h)
    · have := (hr.own o hoB ho0).1 _ hj
      rw [hq, h] at this
      exact absurd this (by decide)
  · intro b hb hb0
    rw [eB] at hb
    rcases List.mem_append.mp hb with ha | ho
    · refine apart_symm (apart_of_out (win_facts hs).1 (by unfold nWn; omega) (Nat.pos_of_ne_zero hb0)
        fun i hi hin => ?_)
      have := win_some bd hin
      rw [hnew b ha i hi] at this
      exact absurd this (by decide)
    · exact hr.win b (List.mem_append_right _ ho) hb0
  · intro b hb i hi
    rw [eB] at hb
    rcases List.mem_append.mp hb with ha | ho
    · exact hnew b ha i hi
    · exact hr.fresh b (List.mem_append_right _ ho) i hi
  · intro b hb hb0
    rw [eB] at hb
    rcases List.mem_append.mp hb with ha | ho
    · exact he.inv.own b ha hb0
    · obtain ⟨h1, h2⟩ := hr.own b (List.mem_append_right _ ho) hb0
      exact ⟨fun i hi => he.kept _ (oth_notInMem bd ho hi) (h1 i hi), h2⟩
  · have h := he.inv.half
    rwa [e296] at h
  · intro b hb hb0
    rw [eB] at hb
    rcases List.mem_append.mp hb with ha | ho
    · exact he.inv.gh b ha hb0
    · exact hr.gh b (List.mem_append_right _ ho) hb0
  · intro b hb hb0
    rw [(g_mem bd he).2.2] at hb
    have ho := oth_g GR st.data.dmem (Fr m) (ctx m).nops hb
    have hoB : b ∈ blocks GR st.data.dmem (Fr m) (ctx m).nops := List.mem_append_right _ ho
    exact he.live _ _ (Nat.pos_of_ne_zero hb0) (hr.glive b hb hb0) (hr.own b hoB hb0).1
      fun i hi => oth_notInMem bd ho hi

/-- **`Body` and the decoded structures through a `Mem` callee**, the `Mem` its effect's, DF and RSP unchanged. -/
theorem keep_mem {x : MemW × S.G × AdvW} {tr : TrW} (hd : DecAt GR m st.data.dmem x tr)
    (hdf : st'.data.df = st.data.df) (hrsp : rspOf st'.data = rspOf st.data) :
    Body GR m st' ∧ DecAt GR m st'.data.dmem (mw, x.2.1, x.2.2) tr := by
  have hs := bd.stk
  have hr := bd.rep
  have fw' := fun (o : Nat) (h1 : o + 8 ≤ 1744) (h2 : avoid o 8 = true) (h3 : o + 8 ≤ 272 ∨ 416 ≤ o) =>
    (fr_agree' bd he h1 h2 h3).wd (Nat.le_refl 8)
  have hnot : ∀ q, (m.dmem.get? q).isSome → ¬InMem st.data.dmem (at' (Fr m) 272) q := fun q hq h => by
    rw [inMem_fresh bd h] at hq
    exact absurd hq (by decide)
  refine ⟨⟨hs, hrsp.trans bd.rsp, ⟨fun p hp => (fw' p.1 (ws_ok m p hp).1 (ws_ok m p hp).2
      (.inr (ws_ge m p hp))).trans (bd.cf.words p hp), hdf.trans bd.cf.df,
      fun q hq => he.kept q (hnot q hq) (bd.cf.kept q hq)⟩,
    fun q hq hb hq' => (kept_byte he (fun h => hq (hdr_win bd h)) (hnot q hq') (fun h => hq (scr_win hs h))
      (bd.cf.kept q hq') hb).trans (bd.keep q hq hb hq'), rep_mem bd he, bd.pos, bd.hlen,
    by rw [fw' 24 (by decide) (by decide) (.inl (by decide))]; exact bd.w24,
    by rw [fw' 32 (by decide) (by decide) (.inl (by decide))]; exact bd.w32, ?_,
    by rw [fw' 496 (by decide) (by decide) (.inr (by decide))]; exact bd.w496, bd.prog, fun pc hpc => ?_, bd.al⟩,
    ?_⟩
  · have e : u32 st'.data.dmem (at' (Fr m) 40) = u32 st.data.dmem (at' (Fr m) 40) := by
      unfold u32
      rw [(fr_agree' bd he (o := 40) (n := 4) (by decide) (by decide) (.inl (by decide))).wdN (Nat.le_refl 4)]
    rw [e]
    exact bd.w40
  · have ht := oth_agree bd he (oth_O GR _ (Fr m) _ (b := (word st.data.dmem (Fr m), 16 * (ctx m).nops))
      (by simp))
    rw [w0_mem bd he, ht.at (o := 16 * pc) (by omega), ht.at (o := 16 * pc + 8) (by omega)]
    exact bd.tbl pc hpc
  refine ⟨he.dec, by rw [(g_mem bd he).1]; exact hd.2.1, ?_, ?_⟩
  · rw [advOf_congr (fr_agree' bd he (o := 912) (n := 48) (by decide) (by decide) (.inr (by decide)))
      (agree_mono (oth_agree bd he (oth_O GR _ (Fr m) _ (b := vblk st.data.dmem (at' (Fr m) 912) 8) (by simp)))
        (vec_part hr.next))]
    exact hd.2.2.1
  · have hb : VecAt st.data.dmem (at' (at' (Fr m) 736) 144) 4 := by rw [at_add]; exact hr.bc
    rw [trOf_congr (fr_agree' bd he (o := 736) (n := 168) (by decide) (by decide) (.inr (by decide)))
      (fun t ht => by
        have hv : VecAt st.data.dmem (at' (at' (Fr m) 736) (24 * t)) 4 := by rw [at_add]; exact hr.rows t ht
        have hm := oth_row GR st.data.dmem (Fr m) (ctx m).nops ht
        rw [← at_add] at hm
        exact agree_mono (oth_agree bd he hm) (vec_part hv))
      (by
        have hm := oth_O GR st.data.dmem (Fr m) (ctx m).nops (b := vblk st.data.dmem (at' (Fr m) 880) 4) (by simp)
        rw [show at' (Fr m) 880 = at' (at' (Fr m) 736) 144 from (at_add _ 736 144).symm] at hm
        exact agree_mono (oth_agree bd he hm) (vec_part hb))]
    exact hd.2.2.2

end

end

end X86.Pilot.ExecScalarsMemKeep
