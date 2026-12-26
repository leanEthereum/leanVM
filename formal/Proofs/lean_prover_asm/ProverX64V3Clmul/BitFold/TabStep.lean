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

/-- Table `j`'s place in the block. -/
theorem eval_tabAt [Kraken.Labels] (env : Env) :
    tabAt.eval env = env.vars 21 + BitVec.ofNat 64 (tableBytes * (env.vars 23).toNat) := by
  show BinOp.apply .add .W64 (env.vars 21) (BinOp.apply .mul .W64 (env.vars 23) (BitVec.ofNat 64 6216)) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, tableBytes, Width.bits, Nat.reducePow]
  omega

/-- After entry 255 the stack table is the model's table `j`. -/
theorem stabEntry_full (c : Call) (j : Nat) {v : Nat} :
    stabEntry c j 256 v = c.bf.tables j v := by
  have h : c.bf.tables j v = lookupTable (wj c j) v := by
    simp only [Call.bf, bitFoldNew, lookupTables]
    rfl
  rw [h]
  unfold stabEntry
  by_cases hv : v < 256
  · simp only [hv, ite_true]
    rw [lookupTable_eq _ hv, byteSums_getD _ hv]
  · simp only [hv, ite_false]
    rw [lookupTable_pad _ (by omega)]

theorem tab_labels : tab.labels = gotLs := rfl

theorem inRange_idx {b a : BitVec 64} {n : Nat} (hnw : NoWrap b n) (h : InRange b n a) :
    ∃ t < n, a = b + BitVec.ofNat 64 t := by
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at h
  exact addr_of_range h.1 h.2

theorem v255 (x : BitVec 64) (hx : x.toNat < 256)
    (h : (!(BinOp.apply .add .W64 x (BitVec.ofNat 64 1) == BitVec.ofNat 64 256)) = false) :
    x.toNat = 255 := by
  have he : BinOp.apply .add .W64 x (BitVec.ofNat 64 1) = BitVec.ofNat 64 256 := by
    simpa using h
  have h2 : (BinOp.apply .add .W64 x (BitVec.ofNat 64 1)).toNat = x.toNat + 1 := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [he] at h2
  simp only [BitVec.toNat_ofNat] at h2
  omega

theorem gC_nil [Kraken.Labels] {env : Env} {d : MachineData} (i : Nat) :
    gC [] [] [] env d i = env.vars i := by
  simp [gC, sv]
  rfl

variable [Host] {k : Nat} {c : Call}

/-- The chunk's weights and table `j`'s place in the block are fresh at the loop's entry. -/
theorem tab_fresh (he : Entry c) {g : Nat → BitVec 64} {d : MachineData} {j : Nat} (hjl : j < c.nc)
    (hrows : Rows c) (h17 : g 17 = c.base) (h5 : g 5 = c.out) (h18 : g 18 = gotAddr "malloc")
    (h19 : g 19 = gotAddr "memset") (h20 : g 20 = gotAddr "memcpy")
    (h24 : g 24 = c.w + BitVec.ofNat 64 (192 * j))
    (h25 : g 25 = g 21 + BitVec.ofNat 64 (tableBytes * j)) {σ' : RtState}
    (hrt : RtNow c σ' [(g 21, tabsLen c)] d) (hk : KeptOff c.σ.own c.m0.dmem d.dmem) :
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
    refine ⟨fun i hi => hk _ (by rw [addr_add]; exact fun h => hwc.2.2 _ (by omega) (.inl h))
      (by rw [addr_add]; exact hwc.2.1 _ (by omega)),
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
    (hA : At2 k c.m0 frameSize (Out c) NoH zeroed (Pz c) g st (rtRel c.σ.own)) : Goal k c 2 g st := by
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
  have hk : KeptOff c.σ.own c.m0.dmem st'.data.dmem := (hA.kept.trans (hm.kept_ro hA.wf)).off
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

/-- The dirty ranges of `tab`: the frame and table `j`'s place in the block. -/
theorem tab_dirty {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) NoH tab (Pt c) g st (rtRel c.σ.own)) :
    ∀ q ∈ tab.dirty, ∀ b n, (tab.envAt k g st.data).regions[q.1]? = some (b, n) → q.2.2 ≤ n ∧
      ((b = c.base ∧ n = frameSize + 8) ∨ ∀ i < n, Heapish c (b + BitVec.ofNat 64 i)) := by
  have hP := hA.p
  obtain ⟨σ', hrt⟩ := hP.rt
  have hblk := hrt.heapish (List.mem_singleton_self _)
  have hj := hP.jlt
  intro q hq b n hb
  simp only [tab, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [region0 hA rfl] at hb; cases hb; exact ⟨by decide, .inl ⟨rfl, rfl⟩⟩
  · change (tab.regions g)[6]? = _ at hb
    rw [tab_regions] at hb; cases hb
    refine ⟨le_refl _, .inr fun i hi => ?_⟩
    rw [hP.g25, addr_add]
    exact hblk _ (by simp only [tabsLen, tableBytes] at *; omega)

/-- **A step of the subset-sum loop**: entry `v + 1`, or `memcpy` of table `j` into the block. -/
theorem tab_step (hp : Placed code k) (he : Entry c) (hcpy : MemcpySpec c.S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) NoH tab (Pt c) g st (rtRel c.σ.own)) : Goal k c 3 g st := by
  obtain ⟨hokE, hcvE, hW0, hsl0, hsl1, hokC, hcvC, hW1, hrsp1, hrdi1, hrsi1, hrdx1⟩ :=
    ok_tab
  have hP := hA.p
  have e1 : tableBytes = 6216 := rfl
  have e2 : tabsLen c = 6216 * c.nc := rfl
  obtain ⟨h17, h5, h18, h19, h20⟩ := base_ghosts (more := [(24, 192), (25, 6216)]) rfl tab_labels hA
  have hreg0 : (tab.envAt k g st.data).regions[0]? = some (c.base, 6568) := region0 hA rfl
  have hreg6 : (tab.envAt k g st.data).regions[6]? = some (g 25, 6216) := rfl
  have hb5 : (tab.envAt k g st.data).base 5 = c.w + BitVec.ofNat 64 (192 * (g 23).toNat) := by
    rw [Env.base_eq (show (tab.envAt k g st.data).regions[5]? = some (g 24, 192) from rfl), hP.g24]
  have hw := weights_load (env := tab.envAt k g st.data) hP.jlt hP.rows he.wbytes hb5
    (weights_same he hA (fun _ h => h.elim) (tab_dirty hA))
  have h40 : (tab.envAt k g st.data).vars 40 = BitVec.ofNat 64 (g 40).toNat := by
    show g 40 = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hv0 : (g 40).toNat ≠ 0 := by have := hP.vpos; omega
  have hj := hP.jlt
  have hnc := hP.rows.nc_lt
  obtain ⟨σ', hrt⟩ := hP.rt
  have hblk := hrt.heapish (List.mem_singleton_self _)
  have hframe : ∀ q ∈ lim0, ∀ b n, (tab.envAt k g st.data).regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ Clean c b n := fun q hq b n hbn => by
    simp only [lim0, List.mem_singleton] at hq
    subst hq
    rw [hreg0] at hbn
    cases hbn
    exact ⟨by decide, he.frame_clean⟩
  have hfsafe : ∀ q ∈ lim0, ∀ b n, (tab.envAt k g st.data).regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ ∀ i < n, Safe σ' (b + BitVec.ofNat 64 i) := fun q hq b n hbn => by
    obtain ⟨hle, -⟩ := hframe q hq b n hbn
    simp only [lim0, List.mem_singleton] at hq
    subst hq
    rw [hreg0] at hbn
    cases hbn
    exact ⟨hle, fun i hi => safe_frame he hrt.own hi⟩
  refine At2.walk hp hA wTab ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the next entry
    have hv1 : (g 40).toNat + 1 < 256 := by
      have h1 := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
        Bool.not_eq_true', beq_eq_false_iff_ne] at h1
      have hlt := hP.vlt
      by_contra hc'
      apply h1
      apply BitVec.eq_of_toNat_eq
      show (g 40 + BitVec.ofNat 64 1).toNat = 256
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hstab := stab_step hm hreg0 h40 hv0 hP.vlt (slots_of_ok hsl0) (none_of_ok hsl0) hP.stab hw
    have hg : ∀ i, i ≠ 40 → gOf σTT (tab.envAt k g st.data) i = g i := fun i h1 => by
      simp [gOf, sv, σTT, List.lookup, show (i == 40) = false from by simpa using h1]
      rfl
    have hg40 : (gOf σTT (tab.envAt k g st.data) 40).toNat = (g 40).toNat + 1 := by
      show (g 40 + BitVec.ofNat 64 1).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hrt' : RtNow c σ' [(g 21, tabsLen c)] st'.data := RtNow.leaf hA hrt hm hW0 hfsafe
    have htabs : TabsAt c (g 21) (g 23).toNat st'.data.dmem := hP.tabs.keep (by omega) fun i hi =>
      hm.sameOutside_within hA.wf hW0 _ (heapish_not_inLim hframe (hblk i hi))
    have hb0 : (tab.envAt k (gOf σTT (tab.envAt k g st.data)) st'.data).regions[0]? =
        some (c.base, 6568) := by
      show (tab.regions _)[0]? = _
      rw [tab_regions, hg 17 (by decide), h17]
      rfl
    obtain ⟨-, -, htz, hlow, -, -⟩ := idx_table ((g 40).toNat + 1) hv1 (by omega)
    have hg40' : gOf σTT (tab.envAt k g st.data) 40 = BitVec.ofNat 64 ((g 40).toNat + 1) := by
      apply BitVec.eq_of_toNat_eq; rw [hg40, BitVec.toNat_ofNat]; omega
    refine .done _ (.inr ⟨3, _, At2.nextF (B := tab) (P' := Pt c) (H' := NoH) hA hm hpc (k0 := 18)
      (σ := σTT) (p := 7) (lim := lim0) hokE (fresh2_none (Nat.le_refl _)) (fun q hq => by cases hq)
      (fun q hq => ?_) (covered_cov (fun _ _ => rfl) hcvE fun a h => h) ?_, ?_⟩)
    · simp only [tab, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact align_ok he hb0
      · show (gOf σTT (tab.envAt k g st.data) 40).toNat < 256
        rw [hg40]; exact hv1
      · rw [eval_tz3]; show (tz3Val (gOf σTT (tab.envAt k g st.data) 40)).toNat < 22
        rw [hg40']; exact htz
      · rw [eval_low3]; show (low3Val (gOf σTT (tab.envAt k g st.data) 40)).toNat < 763
        rw [hg40']; exact hlow
    · refine ⟨hP.rows, by rw [hg 22 (by decide)]; exact hP.g22, hm.df.trans hP.df,
        by rw [hg 21 (by decide)]; exact hP.t0, ⟨σ', by rw [hg 21 (by decide)]; exact hrt'⟩,
        by rw [hg 23 (by decide)]; exact hj, by rw [hg 21 (by decide), hg 23 (by decide)]; exact htabs,
        by rw [hg 24 (by decide), hg 23 (by decide)]; exact hP.g24,
        by rw [hg 25 (by decide), hg 21 (by decide), hg 23 (by decide)]; exact hP.g25,
        by rw [hg40]; omega, by rw [hg40]; exact hv1, ?_⟩
      rw [hg 23 (by decide), hg40]
      exact hstab
    · show 1000000 + 1000 * ((gOf σTT (tab.envAt k g st.data) 22).toNat -
        (gOf σTT (tab.envAt k g st.data) 23).toNat) + 800 -
        (gOf σTT (tab.envAt k g st.data) 40).toNat <
        1000000 + 1000 * ((g 22).toNat - (g 23).toNat) + 800 - (g 40).toNat
      rw [hg 22 (by decide), hg 23 (by decide), hg40]
      omega
  · -- after entry 255: `memcpy` of the table into the block
    have hv255 : (g 40).toNat = 255 := by
      have h1 := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64] at h1
      exact v255 _ hP.vlt h1
    have hstab := stab_step hm hreg0 h40 hv0 hP.vlt (slots_of_ok hsl1) (none_of_ok hsl1) hP.stab hw
    rw [hv255] at hstab
    have hrt1 : RtNow c σ' [(g 21, tabsLen c)] st1.data := RtNow.leaf hA hrt hm hW1 hfsafe
    have htabs1 : TabsAt c (g 21) (g 23).toNat st1.data.dmem := hP.tabs.keep (by omega) fun i hi =>
      hm.sameOutside_within hA.wf hW1 _ (heapish_not_inLim hframe (hblk i hi))
    have hk1 : KeptOff c.σ.own c.m0.dmem st1.data.dmem := (hA.kept.trans (hm.kept_ro hA.wf)).off
    have hb : rspOf st1.data = c.base := by rw [rsp_of hA rfl hm hrsp1]; exact BitVec.add_zero _
    obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
    have hF := frameSize_eq
    have hfnw : c.base.toNat + 6568 ≤ 2 ^ 64 := he.frame_clean.1
    have hH := hrt1.handed _ (List.mem_singleton_self _)
    have hTnw : (g 21).toNat + tabsLen c ≤ 2 ^ 64 := hH.2.1
    set J := (g 23).toNat with hJ
    have hg25 : g 25 = g 21 + BitVec.ofNat 64 (6216 * J) := hP.g25
    have h25N : (g 25).toNat = (g 21).toNat + 6216 * J := by
      rw [hg25, toNat_add_ofNat _ _ (by omega)]
    have hnw25 : NoWrap (g 25) 6216 := by unfold NoWrap; omega
    have hdh : ∀ i < 6216, Heapish c (g 25 + BitVec.ofNat 64 i) := fun i hi => by
      rw [hg25, addr_add]; exact hblk _ (by omega)
    have hdst : reg st1.data .rdi = g 25 := by
      show st1.data.regs.get64 .rdi = _
      rw [hm.regs .rdi _ hrdi1, eval_tabAt, hg25]
      rfl
    have hsrc : reg st1.data .rsi = c.base + BitVec.ofNat 64 184 := by
      show st1.data.regs.get64 .rsi = _
      rw [hm.regs .rsi _ hrsi1]
      exact eval_ptr hreg0 184
    have hn : (reg st1.data .rdx).toNat = 6216 := by
      show (st1.data.regs.get64 .rdx).toNat = _
      rw [hm.regs .rdx _ hrdx1]
      rfl
    have hmapF : Mapped st1.data.dmem c.base 6568 := fun i hi =>
      hm.kept_ro hA.wf _ (hA.wf.mapped 0 _ _ hreg0 i hi)
    have hc8 : Clean c c.base 8 := by
      have := he.frame_clean.sub (o := 0) (n' := 8) (by omega) (by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    have hPc : MemcpyPre st1.data ∧ StackOk st1.data c.S ∧ st1.data.df = false := by
      refine ⟨⟨⟨Nat.zero_le _, by rw [hb]; omega, fun i hi => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        (he.rtPre_call hrt1 hb hk1).1, hm.df.trans hP.df⟩
      · rw [hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
        exact hmapF i (by omega)
      · rw [hdst, hn]
        intro i hi
        rw [hg25, addr_add]
        exact hH.1 _ (by omega)
      · rw [hsrc, hn]
        exact hmapF.shift (by omega)
      · rw [hdst, hn]; exact hnw25
      · rw [hsrc, hn]
        exact NoWrap.shift he.frame_clean.1 (by omega) (by omega)
      · rw [hdst, hsrc, hn]
        exact apart_of_heapish (by decide) (by decide) hdh (he.frame_clean.sub (by omega) (by decide))
      · rw [hdst, hn, hb]
        exact apart_of_heapish (by decide) (by decide) hdh hc8
    refine (At2.call hA hm hpc hcpy hPc rfl (σ := []) (res := []) (resM := []) (p := 5)
      (lim := lim0) (clim := climC) (cp := []) (Rc := scratch st1.data c.S) hokC
      fun st2 ⟨⟨⟨dm, ⟨_, hbytes, hso, hsaved⟩, hsc⟩, hkept⟩, hdf2⟩ => ?_).mono
        fun st2 h => .inr ⟨4, _, h, ?_⟩
    · rw [hdst, hn] at hbytes hso
      rw [hsrc] at hbytes
      have hsame : SameOutside st1.data.dmem st2.data.dmem
          (fun a => InRange (g 25) 6216 a ∨ scratch st1.data c.S a) :=
        fun a ha => (hsc a fun h => ha (.inr h)).trans (hso a fun h => ha (.inl h))
      have hg : ∀ i, gC [] [] [] (tab.envAt k g st.data) st2.data i = g i := fun i => gC_nil i
      have hns : ∀ i < tabsLen c, ¬scratch st1.data c.S (g 21 + BitVec.ofNat 64 i) := fun i hi h =>
        he.not_scratchRet_of_heapish (hblk i hi) (he.scratch_sub hb (scratchRet_of_scratch h))
      refine ⟨⟨fun a ha => hsame a fun h => ha (h.elim (fun h => .inl (inLim_of_inRange hreg6 hnw25 h))
          fun h => .inr (.inl h)), fun a h => .inl (he.scratch_out hb h), fun r b n hbn i hi h => ?_,
          Kept.toRel hkept, fun r hr => hsaved.1 r hr⟩,
        (fun c hc => by cases hc), fresh2_none (Nat.le_refl _), (fun q hq => by cases hq),
        (fun q hq => by cases hq), fun a h => ?_, ?_⟩
      · -- the regions are off `memcpy`'s stack
        have hr7 : r < 7 := regions_lt (B := tab.toCut) hbn
        change (tab.regions g)[r]? = _ at hbn
        rcases (show r < 5 ∨ r = 5 ∨ r = 6 by omega) with hr | rfl | rfl
        · exact he.not_scratch_clean hb
            (base_clean_of he (more := [(24, 192), (25, 6216)]) rfl h17 h5 h18 h19 h20 hr hbn) hi h
        · rw [tab_regions] at hbn; cases hbn
          rw [hP.g24] at h
          have hw192 : 192 * J + 192 ≤ 24 * c.len := by
            have := hP.rows.1; simp only [Call.nc] at hj ⊢; omega
          exact he.not_scratch_clean hb (he.w_clean.sub (o := 192 * J) (n' := 192) (by omega)
            (by decide)) hi h
        · rw [tab_regions] at hbn; cases hbn
          exact he.not_scratchRet_of_heapish (hdh i hi) (he.scratch_sub hb (scratchRet_of_scratch h))
      · -- the frame grows: the frame's ranges, or the block's
        rcases h with ⟨q, hq, b, sz, hbq, ha1, ha2⟩ | h
        · simp only [tab, lim0, climC, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact .inl (covered_all (fun _ _ => rfl) hcvC ⟨_, by simp, b, sz, hbq, ha1, ha2⟩)
          · change (tab.regions g)[6]? = _ at hbq
            rw [tab_regions] at hbq; cases hbq
            obtain ⟨t, ht, rfl⟩ := addr_of_range (b := g 25) (n := 6216) (by omega) (by omega)
            rcases hdh t ht with h | h
            · exact .inr (.inr (.inl (.inl h)))
            · exact .inr (.inr (.inr h))
          · exact .inl (covered_all (fun _ _ => rfl) hcvC ⟨_, by simp, b, sz, hbq, ha1, ha2⟩)
          · change (tab.regions g)[6]? = _ at hbq
            rw [tab_regions] at hbq; cases hbq
            obtain ⟨t, ht, rfl⟩ := addr_of_range (b := g 25) (n := 6216) (by omega) (by omega)
            rcases hdh t ht with h | h
            · exact .inr (.inr (.inl (.inl h)))
            · exact .inr (.inr (.inr h))
        · exact h.elim
      · -- the facts after `memcpy`
        refine ⟨hP.rows, by rw [hg]; exact hP.g22, hdf2, by rw [hg]; exact hP.t0, ⟨σ', ?_⟩,
          by rw [hg]; exact hj, ?_⟩
        · rw [hg]
          refine hrt1.keep hsame hkept fun a h => ?_
          rcases h with h | h
          · obtain ⟨t, ht, rfl⟩ := inRange_idx hnw25 h
            rw [hg25, addr_add]
            exact safe_live hrt1.at' (b := (g 21, tabsLen c)) (by rw [hrt1.live]; simp) (by
              show 6216 * J + t < tabsLen c; omega)
          · exact he.safe_scratch hrt1.own hb (scratchRet_of_scratch h)
        · rw [hg, hg]
          intro j' hj' v' hv' i hi
          have hl := toBytes_length (c.bf.tables j' v')
          simp only [off, tableBytes]
          rw [addr_add, hsc _ (hns _ (by omega))]
          by_cases hjj : j' < J
          · rw [hso _ fun h => by
              rw [inRange_iff hnw25, h25N, toNat_add_ofNat _ _ (by omega)] at h
              omega]
            have := htabs1 j' hjj v' hv' i hi
            simp only [off, tableBytes] at this
            rwa [addr_add] at this
          · have hjJ : j' = J := by omega
            subst hjJ
            rw [show 6216 * J + 24 * v' + i = 6216 * J + (24 * v' + i) by omega,
              ← addr_add, ← hg25, hbytes (24 * v' + i) (by simp [NativeRustcX64.bytesOf]; omega)]
            simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
            rw [show c.base + BitVec.ofNat 64 184 + BitVec.ofNat 64 (24 * v' + i) =
              c.base + BitVec.ofNat 64 (184 + 24 * v') + BitVec.ofNat 64 i by
                rw [addr_add, addr_add]; congr 2; omega,
              hstab v' hv' i (by rw [toBytes_length]; exact hl ▸ hi)]
            simp only [Option.getD_some, Nat.reduceAdd, stabEntry_full]
    · show 1000000 + 1000 * ((gC [] [] [] (tab.envAt k g st.data) st2.data 22).toNat -
        (gC [] [] [] (tab.envAt k g st.data) st2.data 23).toNat) <
        1000000 + 1000 * ((g 22).toNat - (g 23).toNat) + 800 - (g 40).toNat
      rw [gC_nil, gC_nil]
      show 1000000 + 1000 * ((g 22).toNat - (g 23).toNat) < _
      omega

end

end ProverX64V3Clmul.BitFold
