module

public import X86.Pilot.ExecScalarsMvKeep3

/-!
# `cpu::execute::execute_scalars`: a row's block moved, `Body` and the decoded structures

`keep_mv`: `Body` and the decoded structures through the move, the trace the same (the row's first `len` elements
moved with it, `u32_moved`).
-/

namespace X86.Pilot.ExecScalarsMvKeep

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.GrowKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsKeep X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemKeep X86.Pilot.ExecScalarsMemAt
open X86.Pilot.ExecScalarsGKeep X86.Pilot.ExecScalarsVecKeep X86.Pilot.ExecScalarsLiveKit

@[expose] public section

/-- A `u32` of a block whose bytes moved from `p0` to `p`. -/
theorem u32_moved {d d' : DataMem} {p0 p : BitVec 64} {N : Nat}
    (hb : ∀ j < N, d'.get? (p + BitVec.ofNat 64 j) = d.get? (p0 + BitVec.ofNat 64 j)) (hm : Mapped d p0 N) {o : Nat}
    (ho : o + 4 ≤ N) : u32 d' (at' p o) = u32 d (at' p0 o) := by
  have hget : ∀ i < 4, d.get? (at' p0 o + BitVec.ofNat 64 i) =
      some ((d.get? (p0 + BitVec.ofNat 64 (o + i))).getD 0) := fun i hi => by
    unfold at'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm (o + i) (by omega))
    rw [hy]
    rfl
  have hget' : ∀ i < 4, d'.get? (at' p o + BitVec.ofNat 64 i) =
      some ((d.get? (p0 + BitVec.ofNat 64 (o + i))).getD 0) := fun i hi => by
    unfold at'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hb _ (by omega)]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm (o + i) (by omega))
    rw [hy]
    rfl
  unfold u32 wordN
  rw [X86.Sym.loadInt_of_get? _ _ 4 _ hget, X86.Sym.loadInt_of_get? _ _ 4 _ hget']

/-- The trace through a change keeping every header but row `t`'s, every other block, and row `t`'s elements. -/
theorem trOf_congr1 {d d' : DataMem} {T : BitVec 64} {t : Nat}
    (hh : ∀ u < 6, u ≠ t → Agree d d' (at' T (24 * u)) 24)
    (hr : ∀ u < 6, u ≠ t → Agree d d' (ptrAt d (at' T (24 * u))) (4 * lenAt d (at' T (24 * u))))
    (ht : u32s d' (ptrAt d' (at' T (24 * t))) (lenAt d' (at' T (24 * t))) =
      u32s d (ptrAt d (at' T (24 * t))) (lenAt d (at' T (24 * t))))
    (hbh : Agree d d' (at' T 144) 24) (hb : Agree d d' (ptrAt d (at' T 144)) (4 * lenAt d (at' T 144))) :
    trOf d' T = trOf d T := by
  have e0 : at' T 144 = at' (at' T 144) 0 := (at0 _).symm
  unfold trOf
  rw [e0, ptr_eq hbh (o := 0) (by decide), len_eq hbh (o := 0) (by decide), ← e0]
  congr 1
  · funext u
    by_cases hu : u < 6
    · simp only [hu, ↓reduceIte]
      by_cases hut : u = t
      · subst hut; exact ht
      · have e1 : at' T (24 * u) = at' (at' T (24 * u)) 0 := (at0 _).symm
        rw [e1, ptr_eq (hh u hu hut) (o := 0) (by decide), len_eq (hh u hu hut) (o := 0) (by decide), ← e1,
          u32s_congr (hr u hu hut)]
    · simp only [hu, ↓reduceIte]
  · funext i
    by_cases hi : i < lenAt d (at' T 144)
    · simp only [hi, ↓reduceIte, Agree.u4 hb (o := 4 * i) (by omega)]
    · simp only [hi, ↓reduceIte]

variable [AllocModel]

section
variable {S : Sem} {GR : GRep S} {m : MachineData} {st st' : MachineState} {t : Nat}
  (bd : Body GR m st) (ht : t < 6) (he : MvEff m st.data.dmem st'.data.dmem t)
include bd ht he

/-- The trace after the move: the same. -/
theorem tr_mv : trOf st'.data.dmem (at' (Fr m) 736) = trOf st.data.dmem (at' (Fr m) 736) := by
  have hr := bd.rep
  have hT : ∀ u, at' (at' (Fr m) 736) (24 * u) = at' (Fr m) (736 + 24 * u) := fun u => at_add _ _ _
  have h144 : at' (at' (Fr m) 736) 144 = at' (Fr m) 880 := at_add _ _ _
  have hv := hr.rows t ht
  have hlt : lenAt st'.data.dmem (tv (Fr m) t) = lenAt st.data.dmem (tv (Fr m) t) := by
    have h8 := fr_agreeM bd ht he (o := 736 + 24 * t + 16) (n := 8) (by omega) (by
      have h' := (rows_ok t ht).2
      unfold avoid at h' ⊢
      simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h' ⊢
      intro r hr'
      rcases h' r hr' with h'' | h''
      · exact .inl (by omega)
      · exact .inr (by omega)) (.inr (by omega))
    unfold lenAt tv
    have e2 : at' (Fr m) (736 + 24 * t) + 16#64 = at' (Fr m) (736 + 24 * t + 16) := at_add _ _ 16
    rw [e2, h8.wd (Nat.le_refl 8)]
  have hpart := vec_part hv
  have hle := he.le
  refine trOf_congr1 (t := t) (fun u hu hut => by rw [hT]; exact row_agree bd ht he hu hut)
    (fun u hu hut => by
      rw [hT]
      exact agree_mono (oth_agreeM bd ht he (.row hu hut)) (vec_part (hr.rows u hu))) ?_
    (by rw [h144]; exact fr_agreeM bd ht he (o := 880) (n := 24) (by decide) (by decide) (.inr (by omega)))
    (by rw [h144]; exact agree_mono (oth_agreeM bd ht he (.bc ht)) (vec_part hr.bc))
  rw [hT]
  show u32s st'.data.dmem (ptrAt st'.data.dmem (tv (Fr m) t)) (lenAt st'.data.dmem (tv (Fr m) t)) =
    u32s st.data.dmem (ptrAt st.data.dmem (tv (Fr m) t)) (lenAt st.data.dmem (tv (Fr m) t))
  rw [hlt]
  unfold u32s
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  have hn0 : 4 * lenAt st.data.dmem (tv (Fr m) t) ≤ (tgt st.data.dmem (Fr m) t).2 := hpart
  have hmap : Mapped st.data.dmem (tgt st.data.dmem (Fr m) t).1 (4 * lenAt st.data.dmem (tv (Fr m) t)) := by
    by_cases h0 : (tgt st.data.dmem (Fr m) t).2 = 0
    · intro j hj; omega
    · exact (hr.own _ (tgtB' ht) h0).1.mono hn0
  exact u32_moved (N := 4 * lenAt st.data.dmem (tv (Fr m) t))
    (fun j hj => he.mv.2.2.2.2.2.1 j (by rw [Nat.lt_min]; omega)) hmap (by omega)

/-- **`Body` and the decoded structures through the move**, DF and RSP unchanged. -/
theorem keep_mv {x : MemW × S.G × AdvW} {tr : TrW} (hd : DecAt GR m st.data.dmem x tr)
    (hdf : st'.data.df = st.data.df) (hrsp : rspOf st'.data = rspOf st.data) :
    Body GR m st' ∧ DecAt GR m st'.data.dmem x tr := by
  have hs := bd.stk
  have hr := bd.rep
  have fw' := fun (o : Nat) (h1 : o + 8 ≤ 1744) (h2 : avoid o 8 = true) (h3 : o + 8 ≤ 736 ∨ 880 ≤ o) =>
    (fr_agreeM bd ht he h1 h2 (by omega)).wd (Nat.le_refl 8)
  have hnot : ∀ q, (m.dmem.get? q).isSome →
      ¬InRange (tgt st.data.dmem (Fr m) t).1 (tgt st.data.dmem (Fr m) t).2 q := fun q hq h => by
    obtain ⟨hk, he'⟩ := inRange_eq h
    rw [← he', hr.fresh _ (tgtB' ht) _ hk] at hq
    exact absurd hq (by decide)
  have hw0 : word st'.data.dmem (Fr m) = word st.data.dmem (Fr m) := by
    have e := fw' 0 (by decide) (by decide) (.inl (by decide))
    rwa [at0] at e
  have hT := oth_agreeM bd ht he .hints
  have hws : ∀ p ∈ ws m, 1688 ≤ p.1 := by
    have h : ∀ o ∈ (ws m).map Prod.fst, 1688 ≤ o := by
      show ∀ o ∈ [1688, 1696, 1704, 1712, 1720, 1728, 1736], 1688 ≤ o
      decide
    exact fun p hp => h p.1 (List.mem_map_of_mem hp)
  refine ⟨⟨hs, hrsp.trans bd.rsp, ⟨fun p hp => (fw' p.1 (ws_ok m p hp).1 (ws_ok m p hp).2
      (.inr (by have := hws p hp; omega))).trans
        (bd.cf.words p hp), hdf.trans bd.cf.df, fun q hq => he.kept q (hnot q hq) (bd.cf.kept q hq)⟩,
    fun q hq hb hq' => (he.same q fun h => ?_).trans (bd.keep q hq hb hq'), rep_mv bd ht he, bd.pos, bd.hlen,
    by rw [fw' 24 (by decide) (by decide) (.inl (by decide))]; exact bd.w24,
    by rw [fw' 32 (by decide) (by decide) (.inl (by decide))]; exact bd.w32, ?_,
    by rw [fw' 496 (by decide) (by decide) (.inl (by decide))]; exact bd.w496, bd.prog, fun pc hpc => ?_, bd.al⟩,
    ?_⟩
  · rcases h with h | h | h | h | h
    · obtain ⟨hk, he'⟩ := inRange_eq h
      have := fr_win hs (o := 736 + 24 * t) (n := 16) (by omega) hk
      exact hq (by rw [← he']; exact this)
    · exact hnot q hq' h
    · exact hq (scr_win hs h)
    · have := bd.keep q hq hb hq'
      rw [h] at this
      rw [← this] at hq'
      exact absurd hq' (by decide)
    · exact hb h
  · have e : u32 st'.data.dmem (at' (Fr m) 40) = u32 st.data.dmem (at' (Fr m) 40) := by
      unfold u32
      rw [(fr_agreeM bd ht he (o := 40) (n := 4) (by decide) (by decide) (.inl (by omega))).wdN (Nat.le_refl 4)]
    rw [e]
    exact bd.w40
  · rw [hw0, hT.at (o := 16 * pc) (by omega), hT.at (o := 16 * pc + 8) (by omega)]
    exact bd.tbl pc hpc
  have mB : ∀ b, b ∈ [vblk st.data.dmem (at' (Fr m) 272) 24, (GPowX.mP st.data.dmem (at' (at' (Fr m) 272) 24),
      24 * GPowX.mN st.data.dmem (at' (at' (Fr m) 272) 24)), vblk st.data.dmem (at' (at' (Fr m) 272) 56) 8,
      vblk st.data.dmem (at' (at' (Fr m) 272) 80) 8, vblk st.data.dmem (at' (at' (Fr m) 272) 104) 4] →
      Agree st.data.dmem st'.data.dmem b.1 b.2 := fun b hb => oth_agreeM bd ht he (.mem (List.mem_append_right _ hb))
  have hM : MemFoot st.data.dmem st'.data.dmem (at' (Fr m) 272) := by
    have hc : VecAt st.data.dmem (at' (at' (Fr m) 272) 56) 8 := by rw [at_add]; exact hr.chains
    have he' : VecAt st.data.dmem (at' (at' (Fr m) 272) 80) 8 := by rw [at_add]; exact hr.edges
    have hu : VecAt st.data.dmem (at' (at' (Fr m) 272) 104) 4 := by rw [at_add]; exact hr.unread
    exact ⟨fr_agreeM bd ht he (by decide) (by decide) (.inl (by omega)),
      agree_mono (mB (vblk st.data.dmem (at' (Fr m) 272) 24) (by simp)) (vec_part hr.pages.vec),
      fun j hj => oth_agreeM bd ht he (.mem (List.mem_append_left _ (List.mem_map.mpr
        ⟨j, List.mem_range.mpr hj, rfl⟩))),
      mB (GPowX.mP st.data.dmem (at' (at' (Fr m) 272) 24), 24 * GPowX.mN st.data.dmem (at' (at' (Fr m) 272) 24))
        (by simp),
      agree_mono (mB (vblk st.data.dmem (at' (at' (Fr m) 272) 56) 8) (by simp)) (vec_part hc),
      agree_mono (mB (vblk st.data.dmem (at' (at' (Fr m) 272) 80) 8) (by simp)) (vec_part he'),
      agree_mono (mB (vblk st.data.dmem (at' (at' (Fr m) 272) 104) 4) (by simp)) (vec_part hu)⟩
  refine ⟨by rw [memOf_congr hM]; exact hd.1, by rw [(g_mv bd ht he).1]; exact hd.2.1, ?_,
    by rw [tr_mv bd ht he]; exact hd.2.2.2⟩
  rw [advOf_congr (fr_agreeM bd ht he (o := 912) (n := 48) (by decide) (by decide) (.inr (by omega)))
    (agree_mono (oth_agreeM bd ht he .next) (vec_part hr.next))]
  exact hd.2.2.1

end

end

end X86.Pilot.ExecScalarsMvKeep
