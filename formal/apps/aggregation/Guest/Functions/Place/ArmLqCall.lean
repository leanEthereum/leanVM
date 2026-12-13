/-
  Guest.Functions.Place.ArmLqCall

  An arm of `open_stacked` enters `level_queries` only at its levels' dispatches.
-/

module

import Guest.Functions.Place.ArmPops
import Guest.Functions.Place.ArmSlow
import Guest.Functions.Whir.QRecs
import Guest.Functions.Whir.Sound
import Guest.Functions.Common.MemSize
import Guest.StmtsAppend
public import Guest.Functions.Place.ArmShape
public import Guest.Functions.Place.ArmMuteDef
import Guest.Memory.GuestWf
import Guest.Functions.Whir.DataAll
import Guest.Functions.Whir.FactsAll
import Guest.Functions.Whir.Flatness

/-!
# The arm's `level_queries` frames

`arm_lq_call`: at a valuation on the rate's selector, a frame of the arm (`osBodyA_calls`) naming an entry of
`lqTable` is a level's dispatch into `level_queries`, on that level's arguments (`osQCallOf` at `osPreQ`). The other
frames are classified by name: the head's `assert_small_g_power`, the named callees of the levels and the closing
rounds, `level_positions`, `is_zero`, `fold_final_msg`, `level_residual` and `level_residual_slow`.

`arm_lq_recs`: where the arm's body holds on a table's reader, such a frame's queries argument holds decoded records
and window pointers to path windows (`Whir.osLevel_recs` at its level, the level's facts from `candB_all`) and its
tables argument is the arm's.
-/

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Functions LeanVM.Guest.Functions.Whir
open Common.Parameters (gen)
open Common.Parameters

public section

/-- **A frame of the arm naming an entry of `lqTable` is a level's `level_queries` dispatch.** -/
theorem arm_lq_call {m ri : ℕ} (hm : m < 11) (hri : ri < 4) {σ : Val}
    (hR : σ (.n osRate) = ofK (addressOfIndex ri)) {c' : Call}
    (hc : c' ∈ (headFrames (osCfgR m ri)).map (Main.mkCall σ) ++
      ((osLvKOf σ (osCfgR m ri) 0 (osCfgR m ri).levels (osHead (osCfgR m ri)).2).flatMap OsLvK.calls ++
        armRest σ (osCfgR m ri)))
    (hq : lqNameB c'.f = true) :
    ∃ i < (osCfgR m ri).levels.length, c' = Main.mkCall σ (none,
      osQueriesName (osCfgR m ri) i (osLvA (osCfgR m ri) i),
      (osQCallOf (osCfgR m ri) i (osLvA (osCfgR m ri) i)
        (osPreQ (osCfgR m ri) i (osLvA (osCfgR m ri) i) (osLvSt (osCfgR m ri) i))).1,
      (osQCallOf (osCfgR m ri) i (osLvA (osCfgR m ri) i)
        (osPreQ (osCfgR m ri) i (osLvA (osCfgR m ri) i) (osLvSt (osCfgR m ri) i))).2) := by
  obtain ⟨-, hB, hffm, -, hyr⟩ := armBody_ok ri hm
  have hLv := armLv_ok hm hri
  have hno : ∀ {P : Prop}, lqNameB c'.f = false → P := fun h ↦ by rw [h] at hq; cases hq
  rcases List.mem_append.mp hc with hc | hc
  · -- the head's frames
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    simp only [headFrames, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact hno lqNameB_asg
  rcases List.mem_append.mp hc with hc | hc
  · -- a level's frames
    obtain ⟨k, hk, hck⟩ := List.mem_flatMap.mp hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
    have hi' : i < (osCfgR m ri).levels.length := by rwa [osLvKOf_length] at hi
    have e : (osLvKOf σ (osCfgR m ri) 0 (osCfgR m ri).levels (osHead (osCfgR m ri)).2)[i] =
        lvK σ (osCfgR m ri) i (osLvA (osCfgR m ri) i) (osLvSt (osCfgR m ri) i) := by
      have e := osLvKOf_get σ (osCfgR m ri) 0 (osCfgR m ri).levels (osHead (osCfgR m ri)).2 i hi'
      rw [Nat.zero_add, levels_getElem_eq hi'] at e
      exact e
    rw [e] at hck
    rcases List.mem_append.mp hck with hA | hsB
    · obtain ⟨K, hK⟩ := named_of_plain hB (fun s hs ↦ lvPre_sub_body hi' hs) hA
      exact hno (lqNameB_of_kind hK)
    rcases List.mem_cons.mp hsB with rfl | hB'
    · refine hno ?_
      show lqNameB (selName σ (osCfgR m ri) i osPositionsName) = false
      rw [selName_rate hri hR]
      exact lqNameB_of_lp (hLv i hi').1
    · rcases mem_lvK_B hB' with h | rfl
      · exact hno (by rw [h]; exact lqNameB_of_kind osKindOf_isZero)
      · exact ⟨i, hi', by rw [selName_rate hri hR]⟩
  · -- the closing rounds' and the finish's frames
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨K, hK⟩ := named_of_plain hB (fun s hs ↦ tl_sub_body hs) hc
      exact hno (lqNameB_of_kind hK)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    rcases mem_finFrames hx with rfl | hiz | ⟨j, hj, rfl | rfl⟩
    · obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp hffm
      exact hno (lqNameB_of_kind hK)
    · exact hno (by rw [mkCall_f', hiz]; exact lqNameB_of_kind osKindOf_isZero)
    · have hjy : j < (osCfgR m ri).yrLevel := by simpa [Nat.min_eq_left hyr.le] using hj
      refine hno ?_
      show lqNameB (osResidualName (osLvA (osCfgR m ri) j)) = false
      exact lqNameB_of_lr ((hLv j (by omega)).2.2.1 hjy).1
    · have hjy : j < (osCfgR m ri).yrLevel := by simpa [Nat.min_eq_left hyr.le] using hj
      refine hno ?_
      show lqNameB (osSlowName (osCfgR m ri) (osLvA (osCfgR m ri) j)) = false
      exact ((armSlow_ok hm hri).2 j hjy).2.2

/-- An entry of `lqTable` is named once. -/
theorem lqTable_nodup : (lqTable.map (·.1)).Nodup := by decide +kernel

/-- The window table gives the memory at least `2^11` words. -/
theorem winTabs_kappa {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {tabs : E} (h : WinTabs L.read tabs) :
    winTabBits ≤ κ := by
  have hs := mem_size hκ L (p := tabs) (n := 2 ^ winTabBits) (by norm_num) (fun j hj ↦ ⟨_, h j hj⟩)
  by_contra hlt
  have : 2 ^ κ < 2 ^ winTabBits := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-- An entry of `lqTable` has at most `992` queries. -/
theorem lqTable_q992 : ∀ e ∈ lqTable, e.2.1 ≤ 992 := by decide +kernel

/-- **The arm's `level_queries` frames receive decoded records**: where the arm's body holds at a valuation on the
rate's selector and the window table, a frame naming the entry `e` of `lqTable` has, as its queries argument, cells
whose records decode positions of `e`'s depths and name path windows, and as its tables argument the arm's. -/
theorem arm_lq_recs {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {rd : Reader} (hrd : rd = L.read)
    {C : CallRel} (hle : CallRel.Le C (coreProgram.Rel rd)) {m ri : ℕ} (hm : m < 11) (hri : ri < 4) {fn : Fn}
    (hf : coreProgram.find? (openStackedName m) = some fn) {σ : Val} {rets : List E}
    (hR : σ (.n osRate) = ofK (addressOfIndex ri)) (hwt : WinTabs rd (σ (.n osTabs)))
    (hh : Stmt.HoldsList C rd σ fn.body False (· = rets)) {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) {c' : Call} (hc : c' ∈ calls es)
    {e : FnId × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (he : e ∈ lqTable) (hcf : c'.f = e.1) :
    QueryRecsOk rd ((c'.args.map σ).getD 3 0) e.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1 ∧
      QWins rd (e.2.2.2.2.2.1 - e.2.2.2.2.2.2.1) ((c'.args.map σ).getD 3 0) (gen ^ (e.2.1 - 1)) ∧
      (c'.args.map σ).getD 5 0 = σ (.n osTabs) := by
  have hwb := winTabs_kappa hκ L (by rw [← hrd]; exact hwt)
  -- the body at the rate's rows
  obtain ⟨fn', hf', -, hbody⟩ : FnIs (openStackedName m) (osParams 9) (osBody (osCfgR m ri)) := by
    have := osData_all m hm
    unfold OsData at this
    rwa [osBody_rate m ri] at this
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
  have hb : fn.body = osBodyA (osCfgR m ri) ⧺ [.ret (osBodyRet (osCfgR m ri))] := hbody.trans (osBody_eq _)
  have hsat := walk_sat (P := coreProgram) fn.body (coreProgram_wf fn (List.mem_of_find?_eq_some hf)) hh
  rw [hb, holdsList_flat_ret _ (osBodyA_flat _)] at hh
  obtain ⟨hA, -⟩ := hh
  obtain ⟨hB1, -, -, -, -⟩ := armBody_ok ri hm
  have hdo : ∀ s ∈ osBodyA (osCfgR m ri), DispOk σ s := fun s hs ↦ by
    have hs' := hA s hs
    have hbs := List.all_eq_true.mp hB1 s hs
    cases s with
    | dispatch x fs a r =>
      obtain ⟨j, hj, hx, -⟩ := hs'
      have hl := (bodyOkS_dispatch (by simpa [isLrCall] using hbs)).2
      exact ⟨j, hj, by omega, hx⟩
    | _ => trivial
  -- the frame is a level's `level_queries`
  have hsel := selOk_body hri hB1
  have hw' : walk σ fn.body =
      .ret ((selL osRate ri (osBodyA (osCfgR m ri))).flatMap (flEvs σ)) (osBodyRet (osCfgR m ri)) := by
    rw [hb] at hsat ⊢
    exact walk_selRet hR hri (by norm_num) hsel (selL_dispOk hsel hdo) hsat
  rw [hw', Out.ret.injEq] at hw
  obtain ⟨rfl, -⟩ := hw
  rw [(flat_parts σ _ (selL_flat hsel)).2.2.2.1, selL_calls hR (by omega) hsel, osBodyA_calls] at hc
  have hq992 := lqTable_q992 e he
  obtain ⟨i, hi, rfl⟩ := arm_lq_call hm hri hR hc (List.any_eq_true.mpr ⟨e, he, by simp [hcf]⟩)
  obtain rfl := List.inj_on_of_nodup_map lqTable_nodup he (armLv_ok hm hri i hi).2.1
    (by rw [← hcf, mkCall_f'])
  -- the level's facts
  obtain ⟨cfg, hdc, hC⟩ := candB_sound (candB_all m ri hm hri)
  have hcal := callees_of hκ hwb L hrd hle (σ := σ)
  have hsem := semOk_of hm hC
  have hrate : ∀ l < (osCfgR m ri).levels.length,
      LvRate σ (osCfgR m ri) l ((osCfgR m ri).levels.getD l default) := fun l _ ↦
    ⟨ri, hri, hR, osCfgR_lvAt_length m ri l, osCfgR_lvAt_getD l hri⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hlv, -, -⟩ := hC
  have hpos := levelsOk_pos 0 _ cfg
    (levelsOk_of (logN := m + minOpenLog) hcal hsem hle hrate 0 _ cfg List.drop_zero hlv) i hi
  rw [Nat.zero_add, levels_getElem_eq hi] at hpos
  -- the level's statements
  have hok : AllOk C rd σ (osLevel (osCfgR m ri) i (osLvA (osCfgR m ri) i) (osLvSt (osCfgR m ri) i)).1 :=
    fun s hs ↦ hA s (by
      have h1 : s ∈ (osLevel (osCfgR m ri) (0 + i) (osCfgR m ri).levels[i]
          (osLevels (osCfgR m ri) 0 ((osCfgR m ri).levels.take i) (osHead (osCfgR m ri)).2).2).1 := by
        rw [Nat.zero_add, levels_getElem_eq hi]
        exact hs
      have h2 := mem_osLevels (osCfgR m ri) 0 (osCfgR m ri).levels (osHead (osCfgR m ri)).2 i hi s h1
      unfold osBodyA
      exact List.mem_append_right _ (List.mem_append_left _ h2))
  obtain ⟨h1, h2⟩ := osLevel_recs hwt hpos hq992 hok
  exact ⟨h1, h2, rfl⟩

end
end LeanVM.Guest.Functions.Arm
