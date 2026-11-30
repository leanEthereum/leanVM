module

public import X86.Pilot.ExecScalarsMvKeep2

/-!
# `cpu::execute::execute_scalars`: a row's block moved, `Rep`
-/

namespace X86.Pilot.ExecScalarsMvKeep

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.GrowKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsKeep X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemKeep X86.Pilot.ExecScalarsMemAt
open X86.Pilot.ExecScalarsGKeep X86.Pilot.ExecScalarsVecKeep X86.Pilot.ExecScalarsLiveKit

@[expose] public section

theorem pw_apart {l : List (BitVec 64 × Nat)} (h : apartL l) {i j : Nat} (hi : i < l.length) (hj : j < l.length)
    (hne : i ≠ j) (h0 : l[i].2 ≠ 0) (h1 : l[j].2 ≠ 0) : Apart l[i].1 l[i].2 l[j].1 l[j].2 := by
  have hp := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · exact hp i j hi hj hl h0 h1
  · exact apart_symm (hp j i hj hi hl h1 h0)

variable [AllocModel]

section
variable {S : Sem} {GR : GRep S} {m : MachineData} {st st' : MachineState} {t : Nat}
  (bd : Body GR m st) (ht : t < 6) (he : MvEff m st.data.dmem st'.data.dmem t)
include bd ht he

omit bd ht in
theorem tgt_new :
    tgt st'.data.dmem (Fr m) t = (ptrAt st'.data.dmem (tv (Fr m) t), capAt st'.data.dmem (tv (Fr m) t) * 4) := by
  have := he.c0
  unfold tgt vblk blkAt
  simp only [this, ↓reduceIte]

omit he in
/-- Another block (by place) misses the old block. -/
theorem j_notOld {j : Nat} (hj : j < (blocks GR st.data.dmem (Fr m) (ctx m).nops).length)
    (hji : j ≠ idx st.data.dmem (Fr m) t) (h0 : (blocks GR st.data.dmem (Fr m) (ctx m).nops)[j].2 ≠ 0) {k : Nat}
    (hk : k < (blocks GR st.data.dmem (Fr m) (ctx m).nops)[j].2) :
    ¬InRange (tgt st.data.dmem (Fr m) t).1 (tgt st.data.dmem (Fr m) t).2
      ((blocks GR st.data.dmem (Fr m) (ctx m).nops)[j].1 + BitVec.ofNat 64 k) := by
  have hr := bd.rep
  obtain ⟨hi, hl⟩ := List.getElem?_eq_some_iff.mp (blocks_at GR st.data.dmem (Fr m) (ctx m).nops ht)
  by_cases ht0 : (tgt st.data.dmem (Fr m) t).2 = 0
  · intro h; unfold InRange at h; omega
  have hjB := List.getElem_mem hj
  have htB := tgtB' (GR := GR) (st := st) (m := m) ht
  have ha := pw_apart hr.apart hj hi hji h0 (by rw [hl]; exact ht0)
  rw [hl] at ha
  exact not_inRange_of_apart ha (hr.own _ hjB h0).2 (hr.own _ htB ht0).2 hk

/-- **`Rep` after the move.** -/
theorem rep_mv : Rep GR m (Wn m) nWn st'.data.dmem (Fr m) (ctx m).nops (nStreams m) := by
  have hr := bd.rep
  have hs := bd.stk
  obtain ⟨hpg, -, hlen, -⟩ := pages_mv bd ht he
  have eB := blocks_mv bd ht he
  have hnew := tgt_new he
  have hc0 := he.c0
  have v := fun (o : Nat) (h1 : o + 24 ≤ 1744) (h2 : avoid o 24 = true) (h3 : o + 24 ≤ 736 ∨ 880 ≤ o) =>
    fr_agreeM bd ht he (o := o) (n := 24) h1 h2 (by omega)
  have hh := fr_agreeM bd ht he (o := 296) (n := 32) (by decide) (by decide) (.inl (by omega))
  have eN : GPowX.mN st'.data.dmem (at' (Fr m) 296) = GPowX.mN st.data.dmem (at' (Fr m) 296) := by
    unfold GPowX.mN
    rw [hh.atR (o := 16) (by decide)]
  have eL : GPowX.mL st'.data.dmem (at' (Fr m) 296) = GPowX.mL st.data.dmem (at' (Fr m) 296) := by
    unfold GPowX.mL
    rw [hh.atR (o := 24) (by decide)]
  have hw0 : word st'.data.dmem (Fr m) = word st.data.dmem (Fr m) := by
    have e := (fr_agreeM bd ht he (o := 0) (n := 8) (by decide) (by decide) (.inl (by omega))).wd (Nat.le_refl 8)
    rwa [at0] at e
  have hT : (GPowX.mP st.data.dmem (at' (Fr m) 296), 24 * GPowX.mN st.data.dmem (at' (Fr m) 296)) ∈
      memBlocks st.data.dmem (at' (Fr m) 272) := by
    have h : (GPowX.mP st.data.dmem (at' (at' (Fr m) 272) 24), 24 * GPowX.mN st.data.dmem (at' (at' (Fr m) 272) 24))
        ∈ memBlocks st.data.dmem (at' (Fr m) 272) := List.mem_append_right _ (by simp)
    rwa [e296] at h
  have hv5 : ∀ o, ∀ e, vblk st.data.dmem (at' (at' (Fr m) 272) o) e ∈ memBlocks st.data.dmem (at' (Fr m) 272) →
      Other GR st.data.dmem (Fr m) (ctx m).nops t (vblk st.data.dmem (at' (Fr m) (272 + o)) e) := fun o e h => by
    rw [← at_add]; exact .mem h
  -- the header of row `t`: length kept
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
  -- the new block apart from the header, and from data memory outside the old block
  have hnw := he.mv.2.1
  have hout : ∀ (a : BitVec 64) (k : Nat), 0 < k → NoWrap a k →
      (∀ i < k, (st.data.dmem.get? (a + BitVec.ofNat 64 i)).isSome) →
      (∀ i < k, ¬InRange (tgt st.data.dmem (Fr m) t).1 (tgt st.data.dmem (Fr m) t).2 (a + BitVec.ofNat 64 i)) →
      Apart (ptrAt st'.data.dmem (tv (Fr m) t)) (capAt st'.data.dmem (tv (Fr m) t) * 4) a k :=
    fun a k hk _ hm hn => apart_of_out hnw (by omega) hk fun i hi => notNew he (hm i hi) (hn i hi)
  refine ⟨hpg, ?_, ?_, vec_mv bd ht he (by decide) hr.chains (v 328 (by decide) (by decide) (by decide))
      (hv5 56 8 (by simp [memBlocks])),
    vec_mv bd ht he (by decide) hr.edges (v 352 (by decide) (by decide) (by decide)) (hv5 80 8 (by simp [memBlocks])),
    vec_mv bd ht he (by decide) hr.unread (v 376 (by decide) (by decide) (by decide))
      (hv5 104 4 (by simp [memBlocks])), (g_mv bd ht he).2.1.mpr hr.g,
    vec_mv bd ht he (by decide) hr.next (v 912 (by decide) (by decide) (by decide)) .next,
    by rw [(vec_hdr (v 912 (by decide) (by decide) (by decide))).2.2]; exact hr.nextLen, fun u hu => ?_,
    vec_mv bd ht he (by decide) hr.bc (v 880 (by decide) (by decide) (by decide)) (.bc ht),
    by rw [(vec_hdr (v 880 (by decide) (by decide) (by decide))).2.2]; exact hr.bcLen, ?_, ?_, ?_, ?_, ?_,
    by rw [eN, eL]; exact hr.half, ?_, ?_, fun u hu => ?_⟩
  · unfold UsedOk usedAt
    rw [hlen, (fr_agreeM bd ht he (o := 272) (n := 144) (by decide) (by decide) (.inl (by omega))).atR (o := 128)
      (by decide)]
    exact hr.used
  · refine (hr.links.keep he.same (fun q hq => ⟨fun hin => ?_, fun _ hin => ?_⟩) fun h0 =>
      oth_live bd ht he (.mem hT) (by omega)).1
    · obtain ⟨hk, hq'⟩ := inRange_eq hin
      exact fr_notXM bd ht (o := 296) (n := 32) (by decide) (by decide) (.inl (by omega)) hk (by rw [hq']; exact hq)
    · obtain ⟨hk, hq'⟩ := inRange_eq hin
      exact oth_notXM bd ht (.mem hT) hk (by rw [hq']; exact hq)
  · -- the rows
    by_cases hut : u = t
    · subst hut
      have hv : VecAt st.data.dmem (tv (Fr m) u) 4 := hr.rows u hu
      have hp0 := he.mv.1
      have hlv := he.mv.2.2.2.2.2.2.2.2.1
      refine ⟨by show lenAt _ (tv _ _) ≤ capAt _ (tv _ _); rw [hlt]; exact he.le, he.capOk, fun _ => ?_⟩
      refine ⟨hp0, hlv, he.mv.2.2.1, hnw, he.mv.2.2.2.1, hout _ 24 (by decide) ?_ ?_ ?_⟩
      · have hF := fr_nw hs
        unfold NoWrap at'
        rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]
        omega
      · intro i hi
        have := bd.cf.kept _ (win_some bd (fr_win hs (o := 736 + 24 * u) (n := 24) (by omega) hi))
        exact this
      · intro i hi h
        obtain ⟨hk, hq⟩ := inRange_eq h
        have h1 := win_some bd (fr_win hs (o := 736 + 24 * u) (n := 24) (by omega) hi)
        rw [← hq, hr.fresh _ (tgtB' ht) _ hk] at h1
        exact absurd h1 (by decide)
    · exact vec_mv bd ht he (by decide) (hr.rows u hu) (row_agree bd ht he hu hut) (.row hu hut)
  · rw [(fr_agreeM bd ht he (o := 440) (n := 8) (by decide) (by decide) (.inl (by omega))).wd (Nat.le_refl 8), hw0]
    obtain ⟨h1, h2, h3, h4⟩ := hr.hints
    have h0 : 16 * (ctx m).nops ≠ 0 := by have := bd.pos; omega
    exact ⟨h1, by rw [oth_live bd ht he .hints h0]; exact h2, Agree.mapped (oth_agreeM bd ht he .hints) h3, h4⟩
  · rw [eB]
    refine apartL_set hr.apart fun j hj hji h0 hx0 => ?_
    rw [hnew] at hx0 ⊢
    have hjB := List.getElem_mem hj
    exact apart_symm (hout _ _ (by omega) (hr.own _ hjB h0).2 (hr.own _ hjB h0).1
      fun k hk => j_notOld bd ht hj hji h0 hk)
  · intro b hb hb0
    rw [eB] at hb
    rcases mem_set_cases hb with rfl | ⟨j, hj, -, rfl⟩
    · rw [hnew] at hb0 ⊢
      obtain ⟨hWn, -⟩ := win_facts hs
      refine hout _ _ (by unfold nWn; omega) hWn (fun i hi => bd.cf.kept _ (win_some bd ?_)) fun i hi h => ?_
      · exact (X86.Sym.inRange_iff hWn).mpr
          (by rw [X86.Sym.toNat_add_ofNat _ _ (by unfold NoWrap at hWn; omega)]; omega)
      · have ht0 : (tgt st.data.dmem (Fr m) t).2 ≠ 0 := fun h0 => by unfold InRange at h; omega
        have := hr.win _ (tgtB' ht) ht0
        exact not_inRange_of_apart (apart_symm this) hWn (hr.own _ (tgtB' ht) ht0).2 hi h
    · exact hr.win _ (List.getElem_mem hj) hb0
  · intro b hb i hi
    rw [eB] at hb
    rcases mem_set_cases hb with rfl | ⟨j, hj, -, rfl⟩
    · rw [hnew] at hi ⊢
      by_cases hin : InRange (tgt st.data.dmem (Fr m) t).1 (tgt st.data.dmem (Fr m) t).2
          (ptrAt st'.data.dmem (tv (Fr m) t) + BitVec.ofNat 64 i)
      · obtain ⟨hk, hq⟩ := inRange_eq hin
        rw [← hq]
        exact hr.fresh _ (tgtB' ht) _ hk
      · have hn := new_none he hi hin
        cases hm : m.dmem.get? (ptrAt st'.data.dmem (tv (Fr m) t) + BitVec.ofNat 64 i) with
        | none => rfl
        | some x =>
          have := bd.cf.kept _ (by rw [hm]; rfl)
          rw [hn] at this
          exact absurd this (by decide)
    · exact hr.fresh _ (List.getElem_mem hj) i hi
  · intro b hb hb0
    rw [eB] at hb
    rcases mem_set_cases hb with rfl | ⟨j, hj, hji, rfl⟩
    · rw [hnew]
      exact ⟨he.mv.2.2.1, hnw⟩
    · have hjB := List.getElem_mem hj
      exact ⟨fun k hk => he.kept _ (j_notOld bd ht hj hji hb0 hk) ((hr.own _ hjB hb0).1 k hk), (hr.own _ hjB hb0).2⟩
  · intro b hb hb0
    rw [eB] at hb
    rcases mem_set_cases hb with rfl | ⟨j, hj, -, rfl⟩
    · rw [hnew]
      exact he.mv.2.2.2.1
    · exact hr.gh _ (List.getElem_mem hj) hb0
  · intro b hb hb0
    rw [(g_mv bd ht he).2.2] at hb
    rw [oth_live bd ht he (.g hb) hb0]
    exact hr.glive b hb hb0
  · have h0 := hr.rcap u hu
    by_cases hut : u = t
    · subst hut
      have := he.rcap
      unfold tv at this hlt
      rw [hlt]
      exact this
    · obtain ⟨a, -, c⟩ := vec_hdr (row_agree bd ht he hu hut)
      have e : capAt st'.data.dmem (at' (Fr m) (736 + 24 * u)) =
          capAt st.data.dmem (at' (Fr m) (736 + 24 * u)) := by
        unfold capAt; rw [a]
      rw [e, c]
      exact h0

end

end

end X86.Pilot.ExecScalarsMvKeep
