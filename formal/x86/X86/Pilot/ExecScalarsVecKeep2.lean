module

public import X86.Pilot.ExecScalarsVecKeep

/-!
# `cpu::execute::execute_scalars`: `keep_vec`
-/

namespace X86.Pilot.ExecScalarsVecKeep

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsKeep X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemKeep X86.Pilot.ExecScalarsMemAt
open X86.Pilot.ExecScalarsGKeep

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
theorem vblk_eq16 {d d' : DataMem} {v : BitVec 64} {e : Nat} (hA : Agree d d' v 16) : vblk d' v e = vblk d v e := by
  have a : word d' v = word d v := hA.wd (by decide)
  have b : ptrAt d' v = ptrAt d v := hA.atR (o := 8) (by decide)
  unfold vblk blkAt capAt
  rw [a, b]

section
variable {S : Sem} {GR : GRep S} {m : MachineData} {st st' : MachineState} {t : Nat}
  (bd : Body GR m st) (ht : t < 7)
include bd ht

omit [AllocModel] bd ht in
theorem other_mem {b : BitVec 64 × Nat} (hb : Other GR st.data.dmem (Fr m) (ctx m).nops t b) :
    b ∈ blocks GR st.data.dmem (Fr m) (ctx m).nops := by
  cases hb with
  | mem h => exact List.mem_append_left _ h
  | g h => exact mem_g GR _ _ _ h
  | next => exact mem_O GR _ _ _ (by simp)
  | hints => exact mem_O GR _ _ _ (by simp)
  | bc _ => exact mem_O GR _ _ _ (by simp)
  | row hu _ => exact mem_row GR _ _ _ hu

omit [AllocModel] bd in
theorem tgtB : tgt st.data.dmem (Fr m) t ∈ blocks GR st.data.dmem (Fr m) (ctx m).nops := by
  rw [blocks_split]; exact List.mem_append_left _ (tgt_mem _ _ _ ht)

theorem notVX_fr {o n i : Nat} (hon : o + n ≤ 1744) (hav : avoid o n = true)
    (hh : o + n ≤ 736 + 24 * t + 16 ∨ 736 + 24 * t + 24 ≤ o) (hi : i < n) :
    ¬VX m st.data.dmem t (at' (Fr m) o + BitVec.ofNat 64 i) := by
  have hs := bd.stk
  rintro (h | h | h)
  · exact fr_out hs hon hav hi h
  · exact fr_apart hs hon (by omega) (by omega) hi h
  · obtain ⟨hk, he⟩ := inRange_eq h
    have h1 := win_some bd (fr_win hs hon hi)
    have h2 : m.dmem.get? ((vblk st.data.dmem (tv (Fr m) t) 4).1 + BitVec.ofNat 64 _) = none :=
      bd.rep.fresh _ (tgtB ht) _ hk
    rw [← he, h2] at h1
    exact absurd h1 (by decide)

theorem notVX_oth {b : BitVec 64 × Nat} (hb : Other GR st.data.dmem (Fr m) (ctx m).nops t b) {i : Nat}
    (hi : i < b.2) : ¬VX m st.data.dmem t (b.1 + BitVec.ofNat 64 i) := by
  have hs := bd.stk
  have hr := bd.rep
  have hbB := other_mem hb
  have h0 : b.2 ≠ 0 := by omega
  rintro (h | h | h)
  · exact blk_out hs hr hbB hi h
  · obtain ⟨hk, he⟩ := inRange_eq h
    have h1 := win_some bd (fr_win hs (o := 736 + 24 * t + 16) (n := 8) (by omega) hk)
    rw [he, hr.fresh b hbB i hi] at h1
    exact absurd h1 (by decide)
  · have h1 : (tgt st.data.dmem (Fr m) t).2 ≠ 0 := fun h1 => by unfold InRange at h; unfold tgt at h1; omega
    exact not_inRange_of_apart (tgt_apart ht hr.apart hb h0 h1) (hr.own b hbB h0).2
      (hr.own _ (tgtB ht) h1).2 hi h

variable (hf : SameOutside st.data.dmem st'.data.dmem (VX m st.data.dmem t))
include hf

theorem fa {o n : Nat} (hon : o + n ≤ 1744) (hav : avoid o n = true)
    (hh : o + n ≤ 736 + 24 * t + 16 ∨ 736 + 24 * t + 24 ≤ o) : Agree st.data.dmem st'.data.dmem (at' (Fr m) o) n :=
  fun _ hi => hf _ (notVX_fr bd ht hon hav hh hi)

theorem oa {b : BitVec 64 × Nat} (hb : Other GR st.data.dmem (Fr m) (ctx m).nops t b) :
    Agree st.data.dmem st'.data.dmem b.1 b.2 := fun _ hi => hf _ (notVX_oth bd ht hb hi)

theorem live_vx : ∀ q, live st'.data.dmem q = live st.data.dmem q := by
  have hs := bd.stk
  have hr := bd.rep
  have e : live st'.data.dmem = live st.data.dmem := live_congr fun i hi => hf _ fun hq => by
    rcases hq with h | h | h
    · exact not_inRange_of_apart (win_facts hs).2 base_nw (win_facts hs).1 hi (scr_win hs h)
    · obtain ⟨hk, he⟩ := inRange_eq h
      have h1 := fr_win hs (o := 736 + 24 * t + 16) (n := 8) (by omega) hk
      rw [he] at h1
      exact not_inRange_of_apart (win_facts hs).2 base_nw (win_facts hs).1 hi h1
    · have h1 : (tgt st.data.dmem (Fr m) t).2 ≠ 0 := fun h1 => by unfold InRange at h; unfold tgt at h1; omega
      exact not_inRange_of_apart (apart_symm (hr.gh _ (tgtB ht) h1)) base_nw (hr.own _ (tgtB ht) h1).2 hi h
  intro q
  rw [e]

variable (hk : Kept st.data.dmem st'.data.dmem)
include hk

omit hk in
/-- Every trace vector's capacity and pointer words agree. -/
theorem tv_hdr {u : Nat} (hu : u < 7) : Agree st.data.dmem st'.data.dmem (tv (Fr m) u) 16 := by
  have h := fa bd ht hf (o := 736 + 24 * u) (n := 16) (by omega) (by
    rcases Nat.lt_or_ge u 6 with h | h
    · exact (rows_ok u h).2 |> fun h' => by
        unfold avoid at h' ⊢
        simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h' ⊢
        intro r hr
        rcases h' r hr with h'' | h''
        · exact .inl (by omega)
        · exact .inr h''
    · obtain rfl : u = 6 := by omega
      decide) (by
    rcases Nat.lt_or_ge u t with h | h
    · exact .inl (by omega)
    · rcases Nat.lt_or_ge t u with h' | h'
      · exact .inr (by omega)
      · exact .inl (by omega))
  exact h

theorem tv_vec {u : Nat} (hu : u < 7) (hv : VecAt st.data.dmem (tv (Fr m) u) 4)
    (hlen : lenAt st'.data.dmem (tv (Fr m) t) ≤ capAt st.data.dmem (tv (Fr m) t)) :
    VecAt st'.data.dmem (tv (Fr m) u) 4 := by
  have hA := tv_hdr bd ht hf hu
  have hc : capAt st'.data.dmem (tv (Fr m) u) = capAt st.data.dmem (tv (Fr m) u) := by
    unfold capAt; rw [hA.wd (by decide)]
  have hp : ptrAt st'.data.dmem (tv (Fr m) u) = ptrAt st.data.dmem (tv (Fr m) u) := hA.atR (o := 8) (by decide)
  have hl : lenAt st'.data.dmem (tv (Fr m) u) ≤ capAt st.data.dmem (tv (Fr m) u) := by
    by_cases hut : u = t
    · subst hut; exact hlen
    · have h8 := fa bd ht hf (o := 736 + 24 * u + 16) (n := 8) (by omega) (by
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
      have e : lenAt st'.data.dmem (tv (Fr m) u) = lenAt st.data.dmem (tv (Fr m) u) := by
        unfold lenAt tv
        have e2 : at' (Fr m) (736 + 24 * u) + 16#64 = at' (Fr m) (736 + 24 * u + 16) := at_add _ _ 16
        rw [e2, h8.wd (Nat.le_refl 8)]
      rw [e]; exact hv.le
  refine ⟨by rw [hc]; exact hl, by rw [hc]; exact hv.capOk, fun h0 => ?_⟩
  rw [hc] at h0 ⊢
  rw [hp]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hv.own h0
  exact ⟨o1, by rw [live_vx bd ht hf]; exact o2, o3.of_kept hk, o4, o5, o6⟩

end

end

end X86.Pilot.ExecScalarsVecKeep
