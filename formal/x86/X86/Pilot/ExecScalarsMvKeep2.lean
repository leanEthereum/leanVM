module

public import X86.Pilot.ExecScalarsMvKeep

/-!
# `cpu::execute::execute_scalars`: a row's block moved, the blocks and `Rep`

`blocks_mv`: the blocks after the move are the blocks before with row `t`'s (at `idx`) replaced by the new one;
`rep_mv`: the representation after it.
-/

namespace X86.Pilot.ExecScalarsMvKeep

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.GrowKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsKeep X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemKeep X86.Pilot.ExecScalarsMemAt
open X86.Pilot.ExecScalarsGKeep X86.Pilot.ExecScalarsVecKeep X86.Pilot.ExecScalarsLiveKit

@[expose] public section

variable [AllocModel]

/-- Row `t`'s place among the blocks. -/
def idx (d : DataMem) (F : BitVec 64) (t : Nat) : Nat := (memBlocks d (at' F 272)).length + 3 + t

omit [AllocModel] in
theorem blocks_at {S : Sem} (GR : GRep S) (d : DataMem) (F : BitVec 64) (n : Nat) {t : Nat} (ht : t < 6) :
    (blocks GR d F n)[idx d F t]? = some (tgt d F t) := by
  unfold blocks othBlocks idx
  rw [List.getElem?_append_right (by omega), show (memBlocks d (at' F 272)).length + 3 + t -
    (memBlocks d (at' F 272)).length = 3 + t by omega, List.append_assoc,
    List.getElem?_append_right (by simp), show 3 + t - [vblk d (at' F 912) 8, vblk d (at' F 880) 4,
      (word d F, 16 * n)].length = t by simp, List.getElem?_append_left (by simp; omega), List.getElem?_map,
    List.getElem?_range ht]
  rfl

section
variable {S : Sem} {GR : GRep S} {m : MachineData} {st st' : MachineState} {t : Nat}
  (bd : Body GR m st) (ht : t < 6) (he : MvEff m st.data.dmem st'.data.dmem t)
include bd ht he

theorem pages_mv : PagesAt st'.data.dmem (at' (Fr m) 272) ∧
    ptrAt st'.data.dmem (at' (Fr m) 272) = ptrAt st.data.dmem (at' (Fr m) 272) ∧
    lenAt st'.data.dmem (at' (Fr m) 272) = lenAt st.data.dmem (at' (Fr m) 272) ∧
    ∀ j < lenAt st.data.dmem (at' (Fr m) 272),
      pptr st'.data.dmem (at' (Fr m) 272) j = pptr st.data.dmem (at' (Fr m) 272) j := by
  have hr := bd.rep
  have hA : vblk st.data.dmem (at' (Fr m) 272) 24 ∈ memBlocks st.data.dmem (at' (Fr m) 272) :=
    List.mem_append_right _ (by simp)
  have hP : ∀ j < lenAt st.data.dmem (at' (Fr m) 272),
      (pptr st.data.dmem (at' (Fr m) 272) j, 1572864) ∈ memBlocks st.data.dmem (at' (Fr m) 272) := fun j hj =>
    List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  have hX : Outside st.data.dmem (at' (Fr m) 272) (XM m st.data.dmem t) :=
    ⟨fun _ hi => fr_notXM bd ht (o := 272) (n := 24) (by decide) (by decide) (.inl (by omega)) hi,
      fun _ hi => oth_notXM bd ht (.mem hA) hi, fun j hj _ hi => oth_notXM bd ht (.mem (hP j hj)) hi⟩
  refine pagesAt_keepL hr.pages he.same hX (fun h0 => ?_) fun j hj =>
    oth_live bd ht he (.mem (hP j hj)) (Nat.succ_ne_zero _)
  have hb := blk_eq h0 (d := st.data.dmem) (M := at' (Fr m) 272)
  have hpos : capAt st.data.dmem (at' (Fr m) 272) * 24 ≠ 0 :=
    Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero h0) (by decide))
  exact oth_live bd ht he (.mem hA) (by show blkAt _ _ _ ≠ 0; rw [hb]; exact hpos)

theorem memB_mv : memBlocks st'.data.dmem (at' (Fr m) 272) = memBlocks st.data.dmem (at' (Fr m) 272) := by
  obtain ⟨-, -, hl, hpp⟩ := pages_mv bd ht he
  have hA : (List.range (lenAt st'.data.dmem (at' (Fr m) 272))).map
      (fun j => (pptr st'.data.dmem (at' (Fr m) 272) j, 1572864)) =
      (List.range (lenAt st.data.dmem (at' (Fr m) 272))).map
      (fun j => (pptr st.data.dmem (at' (Fr m) 272) j, 1572864)) := by
    rw [hl]
    exact List.map_congr_left fun j hj => by rw [hpp j (List.mem_range.mp hj)]
  have v := fun (o : Nat) (h1 : o + 24 ≤ 1744) (h2 : avoid o 24 = true) (h3 : o + 24 ≤ 736) =>
    fr_agreeM bd ht he (o := o) (n := 24) h1 h2 (.inl (by omega))
  have hh := fr_agreeM bd ht he (o := 296) (n := 32) (by decide) (by decide) (.inl (by omega))
  have eP : GPowX.mP st'.data.dmem (at' (Fr m) 296) = GPowX.mP st.data.dmem (at' (Fr m) 296) :=
    hh.atR (o := 8) (by decide)
  have eN : GPowX.mN st'.data.dmem (at' (Fr m) 296) = GPowX.mN st.data.dmem (at' (Fr m) 296) := by
    unfold GPowX.mN
    rw [hh.atR (o := 16) (by decide)]
  unfold memBlocks
  rw [hA, e296, eP, eN, vblk_eq (v 272 (by decide) (by decide) (by decide)),
    at_add _ 272 56, at_add _ 272 80, at_add _ 272 104,
    vblk_eq (v (272 + 56) (by decide) (by decide) (by decide)),
    vblk_eq (v (272 + 80) (by decide) (by decide) (by decide)),
    vblk_eq (v (272 + 104) (by decide) (by decide) (by decide))]

theorem g_mv : GR.dec st'.data.dmem (at' (Fr m) 640) = GR.dec st.data.dmem (at' (Fr m) 640) ∧
    (GR.ok st'.data.dmem (at' (Fr m) 640) ↔ GR.ok st.data.dmem (at' (Fr m) 640)) ∧
      GR.blk st'.data.dmem (at' (Fr m) 640) = GR.blk st.data.dmem (at' (Fr m) 640) :=
  GR.congr _ _ _ (fr_agreeM bd ht he (o := 640) (n := 96) (by decide) (by decide) (.inl (by omega)))
    fun b hb => oth_agreeM bd ht he (.g hb)

/-- Another row's header. -/
theorem row_agree {u : Nat} (hu : u < 6) (hut : u ≠ t) :
    Agree st.data.dmem st'.data.dmem (at' (Fr m) (736 + 24 * u)) 24 :=
  fr_agreeM bd ht he (rows_ok u hu).1 (rows_ok u hu).2 (by
    rcases Nat.lt_or_gt_of_ne hut with h | h
    · exact .inl (by omega)
    · exact .inr (by omega))

/-- **The blocks after the move**: row `t`'s replaced by the new block. -/
theorem blocks_mv : blocks GR st'.data.dmem (Fr m) (ctx m).nops =
    (blocks GR st.data.dmem (Fr m) (ctx m).nops).set (idx st.data.dmem (Fr m) t) (tgt st'.data.dmem (Fr m) t) := by
  have hR : (List.range 6).map (fun u => vblk st'.data.dmem (at' (Fr m) (736 + 24 * u)) 4) =
      ((List.range 6).map (fun u => vblk st.data.dmem (at' (Fr m) (736 + 24 * u)) 4)).set t
        (tgt st'.data.dmem (Fr m) t) := by
    apply List.ext_getElem (by simp)
    intro u h1 h2
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range]
    by_cases hu : u = t
    · subst hu
      rw [List.getElem_set_self]
      rfl
    · rw [List.getElem_set_ne (by omega), List.getElem_map, List.getElem_range]
      exact vblk_eq (row_agree bd ht he h1 hu)
  have hw0 : word st'.data.dmem (Fr m) = word st.data.dmem (Fr m) := by
    have e := (fr_agreeM bd ht he (o := 0) (n := 8) (by decide) (by decide) (.inl (by omega))).wd (Nat.le_refl 8)
    rwa [at0] at e
  have h912 := vblk_eq (e := 8) (fr_agreeM bd ht he (o := 912) (n := 24) (by decide) (by decide) (.inr (by omega)))
  have h880 := vblk_eq (e := 4) (fr_agreeM bd ht he (o := 880) (n := 24) (by decide) (by decide) (.inr (by omega)))
  unfold blocks othBlocks idx
  simp only [List.append_assoc]
  rw [memB_mv bd ht he, hR, hw0, h912, h880, (g_mv bd ht he).2.2, List.set_append_right _ _ (by omega),
    show (memBlocks st.data.dmem (at' (Fr m) 272)).length + 3 + t -
      (memBlocks st.data.dmem (at' (Fr m) 272)).length = 3 + t by omega,
    List.set_append_right _ _ (by simp), show 3 + t - [vblk st.data.dmem (at' (Fr m) 912) 8,
      vblk st.data.dmem (at' (Fr m) 880) 4, (word st.data.dmem (Fr m), 16 * (ctx m).nops)].length = t by simp,
    List.set_append_left _ _ (by simp; omega)]

end

end

end X86.Pilot.ExecScalarsMvKeep
