module

public import ProverX64V3Clmul.BitFold.Tab

/-!
# `BitFold::new`, x86v3clmul: the steps of the subset-sum loop

- `zeroed_step`: after `memset`, the loop's entry `v = 1` (`Pt`): the stack table zero is the
  table after no step;
- `tab_step`: from entry `v`, entry `v + 1`, or after entry 255 `memcpy` of the table into the
  block, at `copied` (`Pc`).
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Mle
open ProverAsm.Statement.Commit (off)
open LeanVM.Parameters
open ProverX64V3Clmul.Field.BitFoldNew (code)

public section

theorem tab_regions (g : Nat → BitVec 64) : tab.regions g = [(g 17, 6568), (g 5, 56), (g 18, 8),
    (g 19, 8), (g 20, 8), (g 24, 192), (g 25, 6216)] := rfl

theorem stabEntry_one (c : Call) (j k : Nat) : stabEntry c j 1 k = 0 := by
  unfold stabEntry
  split_ifs with h
  · rw [show k = 0 by omega]; exact subsetSum_zero _
  · rfl

theorem toBytes_zero_get {t : Nat} (ht : t < (E.toBytes 0).length) : (E.toBytes 0)[t] = 0 := by
  rw [toBytes_get, eWord_zero]
  simp [Sym.byteOf]

variable [Host] {k : Nat} {c : Call}

/-- The chunk's weights and table `j`'s place in the block are fresh at the loop's entry. -/
theorem tab_fresh (he : Entry c) {g : Nat → BitVec 64} {d : MachineData} {j : Nat} (hjl : j < c.nc)
    (hrows : Rows c) (h17 : g 17 = c.base) (h5 : g 5 = c.out) (h18 : g 18 = gotAddr "malloc")
    (h19 : g 19 = gotAddr "memset") (h20 : g 20 = gotAddr "memcpy")
    (h24 : g 24 = c.w + BitVec.ofNat 64 (192 * j))
    (h25 : g 25 = g 21 + BitVec.ofNat 64 (tableBytes * j)) {σ' : RtState}
    (hrt : RtNow c σ' [(g 21, tabsLen c)] d) (hk : Kept c.m0.dmem d.dmem) :
    Fresh2 c.m0 d (Out c) tab g 5 := by
  have e1 : tableBytes = 6216 := rfl
  have e2 : tabsLen c = 6216 * c.nc := rfl
  have hwc := he.w_clean
  have hw192 : 192 * j + 192 ≤ 24 * c.len := by
    have := hrows.1
    simp only [Call.nc] at hjl ⊢
    omega
  have hH := hrt.handed _ (List.mem_singleton_self _)
  have hblk := hrt.heapish (List.mem_singleton_self _)
  have hT : tableBytes * j + tableBytes ≤ tabsLen c := by
    simp only [tabsLen, tableBytes]; omega
  -- table `j`'s place: heapish bytes
  have hblkj : ∀ i < tableBytes, Heapish c (g 25 + BitVec.ofNat 64 i) := fun i hi => by
    rw [h25, addr_add]; exact hblk _ (by omega)
  have hcw : Clean c (c.w + BitVec.ofNat 64 (192 * j)) 192 := hwc.sub (by omega) (by omega)
  have hcl : ∀ r < 6, ∀ b n, (tab.regions g)[r]? = some (b, n) → Clean c b n := by
    intro r hr b n hb
    by_cases h5' : r < 5
    · exact base_clean_of he (more := [(24, 192), (25, 6216)]) rfl h17 h5 h18 h19 h20 h5' hb
    · rw [show r = 5 by omega, tab_regions] at hb
      cases hb
      rw [h24]
      exact hcw
  intro r hr b n hbn
  have hr7 : r < 7 := regions_lt (B := tab.toCut) hbn
  rcases (show r = 5 ∨ r = 6 by omega) with rfl | rfl
  · rw [tab_regions] at hbn
    cases hbn
    rw [h24]
    refine ⟨fun i hi => hk _ (by rw [addr_add]; exact hwc.2.1 _ (by omega)),
      NoWrap.shift hwc.1 (by omega) (by omega), fun r2 b2 n2 hne hb2 hro => ?_,
      fun _ i hi => by rw [addr_add]; exact hwc.2.2 _ (by omega), fun h => by simp [tab] at h⟩
    have hro2 : r2 ∉ tab.ro := hro.resolve_left (by simp [tab])
    have hr2 : r2 < 7 := regions_lt (B := tab.toCut) hb2
    have hr2' : r2 = 0 ∨ r2 = 1 ∨ r2 = 6 := by
      simp only [tab, List.mem_cons, List.not_mem_nil, or_false] at hro2
      omega
    rcases hr2' with rfl | rfl | rfl
    · rw [tab_regions] at hb2; cases hb2
      rw [h17]
      exact Apart.sub (he.apart_frame he.woff) hwc.1 (by omega) (by omega)
    · rw [tab_regions] at hb2; cases hb2
      rw [h5]
      exact Apart.sub (Apart.symm' he.outW) hwc.1 (by omega) (by omega)
    · rw [tab_regions] at hb2; cases hb2
      exact Apart.symm' (apart_of_heapish (by decide) (by decide) hblkj hcw)
  · rw [tab_regions] at hbn
    cases hbn
    have hmapT := hH.1
    have hnwT := hH.2.1
    refine ⟨fun i hi => ?_, ?_, fun r2 b2 n2 hne hb2 _ => ?_, fun h => absurd (by simp [tab]) h,
      fun _ i hi => ?_⟩
    · rw [h25, addr_add]; exact hmapT _ (by omega)
    · rw [h25]; exact NoWrap.shift hnwT (by omega) (by decide)
    · have hr2 : r2 < 7 := regions_lt (B := tab.toCut) hb2
      exact apart_of_heapish (by decide) (by
        rcases (show r2 < 6 ∨ r2 = 6 by omega) with h | h
        · have := hcl r2 h b2 n2 hb2
          have := this.1
          rcases (show r2 < 5 ∨ r2 = 5 by omega) with h' | rfl
          · rw [tab_regions] at hb2
            match r2, h', hb2 with
            | 0, _, hb2 => cases hb2; decide
            | 1, _, hb2 => cases hb2; decide
            | 2, _, hb2 => cases hb2; decide
            | 3, _, hb2 => cases hb2; decide
            | 4, _, hb2 => cases hb2; decide
          · rw [tab_regions] at hb2; cases hb2; decide
        · exact absurd h hne) hblkj (hcl r2 (by
          rcases (show r2 < 6 ∨ r2 = 6 by omega) with h | h
          · exact h
          · exact absurd h hne) b2 n2 hb2)
    · rcases hblkj i hi with h | h
      · exact .inl (.inl h)
      · exact .inr (Option.isNone_iff_eq_none.mp h)

omit [Host] in
theorem zeroed_labels : zeroed.labels = gotLs := rfl

/-- **After `memset`**: the loop's entry `v = 1`. -/
theorem zeroed_step (hp : Placed code k) (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) NoH zeroed (Pz c) g st) : Goal k c 2 g st := by
  obtain ⟨hokE, hcv, hmem0⟩ := ok_zeroed
  have hP := hA.p
  obtain ⟨h17, h5, h18, h19, h20⟩ := base_ghosts (more := []) rfl zeroed_labels hA
  refine At2.walk hp hA wZeroed ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hg : ∀ i, i ≠ 25 → i ≠ 40 → gOf σT0 (zeroed.envAt k g st.data) i = g i := fun i h1 h2 => by
    simp [gOf, sv, σT0, List.lookup, show (i == 25) = false from by simpa using h1,
      show (i == 40) = false from by simpa using h2]
    rfl
  have hj := hP.jlt
  have hnc := hP.rows.nc_lt
  have hg25 : gOf σT0 (zeroed.envAt k g st.data) 25 =
      g 21 + BitVec.ofNat 64 (tableBytes * (g 23).toNat) := by
    show BinOp.apply .add .W64 (g 21) (BinOp.apply .mul .W64 (g 23) (BitVec.ofNat 64 6216)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, tableBytes, Width.bits, Nat.reducePow]
    omega
  have hg40 : gOf σT0 (zeroed.envAt k g st.data) 40 = BitVec.ofNat 64 1 := rfl
  have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hmem0
  have hk : Kept c.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨σ', hrt⟩ := hP.rt
  have hrt' : RtNow c σ' [(g 21, tabsLen c)] st'.data :=
    hrt.keep (R := fun _ => False) (fun a _ => by rw [hdm]) (by rw [hdm]; exact Kept.refl _)
      fun a h => h.elim
  have hb0 : (tab.envAt k (gOf σT0 (zeroed.envAt k g st.data)) st'.data).regions[0]? =
      some (c.base, 6568) := by
    show (tab.regions _)[0]? = _
    rw [tab_regions, hg 17 (by decide) (by decide), h17]
    rfl
  refine .done _ (.inr ⟨3, _, At2.nextF (B := tab) (P' := Pt c) (H' := NoH) hA hm hpc (k0 := 18) (σ := σT0) (p := 5) (lim := []) hokE
    (by
      refine tab_fresh he hj hP.rows (by rw [hg 17 (by decide) (by decide), h17])
        (by rw [hg 5 (by decide) (by decide), h5]) (by rw [hg 18 (by decide) (by decide), h18])
        (by rw [hg 19 (by decide) (by decide), h19]) (by rw [hg 20 (by decide) (by decide), h20])
        (by rw [hg 24 (by decide) (by decide)]; exact hP.g24)
        (by rw [hg25, hg 21 (by decide) (by decide)])
        (by rw [hg 21 (by decide) (by decide)]; exact hrt') hk)
    (fun q hq => by cases hq) (fun q hq => ?_) (covered_cov (fun _ _ => rfl) hcv fun a h => h) ?_, ?_⟩)
  · -- the bounds at `v = 1`
    obtain ⟨-, -, htz, hlow, -, -⟩ := idx_table 1 (by decide) (by decide)
    simp only [tab, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact align_ok he hb0
    · show (gOf σT0 (zeroed.envAt k g st.data) 40).toNat < 256
      rw [hg40]; simp
    · rw [eval_tz3]; exact htz
    · rw [eval_low3]; exact hlow
  · -- the facts at `v = 1`
    refine ⟨hP.rows, by rw [hg 22 (by decide) (by decide)]; exact hP.g22, hm.df.trans hP.df,
      by rw [hg 21 (by decide) (by decide)]; exact hP.t0,
      ⟨σ', by rw [hg 21 (by decide) (by decide)]; exact hrt'⟩,
      by rw [hg 23 (by decide) (by decide)]; exact hj,
      by rw [hg 21 (by decide) (by decide), hg 23 (by decide) (by decide), hdm]; exact hP.tabs,
      by rw [hg 24 (by decide) (by decide), hg 23 (by decide) (by decide)]; exact hP.g24,
      by rw [hg25, hg 21 (by decide) (by decide), hg 23 (by decide) (by decide)],
      by rw [hg40]; simp, by rw [hg40]; simp, fun kk hkk i hi => ?_⟩
    rw [toBytes_get]
    have h1 : (gOf σT0 (zeroed.envAt k g st.data) 40).toNat = 1 := by rw [hg40]; simp
    rw [h1, stabEntry_one, eWord_zero, hdm, addr_add]
    rw [toBytes_length] at hi
    rw [show 184 + 24 * kk + i = 184 + (24 * kk + i) by omega,
      hP.zero (24 * kk + i) (by simp only [tableBytes]; omega)]
    simp [Sym.byteOf]
  · show 1000000 + 1000 * ((gOf σT0 (zeroed.envAt k g st.data) 22).toNat -
      (gOf σT0 (zeroed.envAt k g st.data) 23).toNat) + 800 -
      (gOf σT0 (zeroed.envAt k g st.data) 40).toNat < 1000000 + 1000 * ((g 22).toNat - (g 23).toNat) + 900
    rw [hg 22 (by decide) (by decide), hg 23 (by decide) (by decide), hg40]
    simp only [BitVec.toNat_ofNat]
    omega

end

end ProverX64V3Clmul.BitFold
