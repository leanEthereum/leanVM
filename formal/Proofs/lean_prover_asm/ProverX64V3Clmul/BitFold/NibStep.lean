module

public import ProverX64V3Clmul.BitFold.Nib

/-!
# `BitFold::new`, x86v3clmul: the nibble block

- `tabDone_step`: after the tables, `malloc(192 len)` for the nibble block (the return on an empty
  row is ruled out by `Rows`);
- `alloc2_step`: a stop on a null pointer, or the nibble loop's first entry;
- `nib_fresh`: the chunk's weights and the entry's place in the nibble block are fresh at an edge
  into `nib`.
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Mle
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Field.BitFoldNew (code)

public section

theorem nib_regions (g : Nat → BitVec 64) : nib.regions g = [(g 17, 6568), (g 5, 56), (g 18, 8),
    (g 19, 8), (g 20, 8), (g 24, 192), (g 29, 64)] := rfl

theorem tabDone_labels : tabDone.labels = gotLs := rfl

theorem alloc2_labels : alloc2.labels = gotLs := rfl

theorem gC_rax26 [Kraken.Labels] {env : Env} {d : MachineData} {i : Nat} (hi : i ≠ 26) :
    gC [] [(.rax, 26)] [] env d i = env.vars i := by
  simp [gC, sv, show (26 == i) = false from by simpa using Ne.symm hi]
  rfl

theorem eval_nibsSym [Kraken.Labels] (env : Env) (h : (env.vars 3).toNat < 1025) :
    (nibsSym.eval env).toNat = 192 * (env.vars 3).toNat := by
  show (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (env.vars 3) (BitVec.ofNat 64 6))
    (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (env.vars 3) (BitVec.ofNat 64 6))
      (BitVec.ofNat 64 2))).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount Width.W64 (BitVec.ofNat 64 6) = 6 from rfl]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Width.bits, Nat.reducePow, Nat.reduceMod]
  omega

variable [Host] {k : Nat} {c : Call}

/-- The tables stay across a runtime call that keeps the block live. -/
theorem tabs_post {T : BitVec 64} {σ' σ'' : RtState} {bl : List (BitVec 64 × Nat)} {d1 d2 : MachineData}
    (he : Entry c) (hrt : RtNow c σ' bl d1) (hT : (T, tabsLen c) ∈ bl) (hd : rspOf d1 = c.base)
    (hpost : RtPost c.rt c.S σ' σ'' (fun _ ↦ False) d1 d2) {j : Nat} (hj : j ≤ c.nc)
    (h : TabsAt c T j d1.dmem) : TabsAt c T j d2.dmem := by
  have hblk := hrt.heapish hT
  have hlive : (T, tabsLen c) ∈ σ'.live := by rw [hrt.live]; exact List.mem_append_left _ hT
  refine h.keep hj fun i hi => hpost.2.2.2.1 _ fun h => ?_
  rcases h with h | h | h | h
  · exact (safe_live hrt.at' hlive hi).1 h
  · exact he.not_scratchRet_of_heapish (hblk i hi) (he.scratch_sub hd (scratchRet_of_scratch h))
  · exact h
  · have := (hrt.handed _ hT).1 i hi
    rw [Option.isNone_iff_eq_none.mp h] at this
    exact absurd this (by decide)

/-- **After the tables**: `malloc` for the nibble block. -/
theorem tabDone_step (hp : Placed code k) (he : Entry c) (hmal : MallocSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) NoH tabDone (Pd c) g st (rtRel c.σ.own)) : Goal k c 5 g st := by
  obtain ⟨hok, hcv, hW, hrsp, hrdi⟩ := ok_tabDone
  have hP := hA.p
  have hnc := hP.rows.nc_lt
  have hg3 : g 3 = reg c.m0 .rdx := hA.fixed.regs .rdx
  have h3 : (g 3).toNat = c.len := by rw [hg3]; exact he.rdx
  have hlen := hP.rows.1
  obtain ⟨σ', hrt⟩ := hP.rt
  refine At2.walk hp hA wTabDone ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- an empty row returns: ruled out
    exfalso
    have h1 := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
      beq_iff_eq] at h1
    have := congrArg BitVec.toNat h1
    change (g 3).toNat = _ at this
    have hpos := hP.rows.nc_pos
    simp only [BitVec.toNat_ofNat] at this
    omega
  have hk1 : KeptOff c.σ.own c.m0.dmem st1.data.dmem := (hA.kept.trans (hm.kept_ro hA.wf)).off
  have hb : rspOf st1.data = c.base := by rw [rsp_of hA rfl hm hrsp]; exact BitVec.add_zero _
  have hreg0 := region0 hA rfl
  have hframe : ∀ q ∈ lim0, ∀ b n, (tabDone.envAt k g st.data).regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ Clean c b n := fun q hq b n hbn => by
    simp only [lim0, List.mem_singleton] at hq
    subst hq
    rw [hreg0] at hbn
    cases hbn
    exact ⟨by decide, he.frame_clean⟩
  have hrt1 : RtNow c σ' [(g 21, tabsLen c)] st1.data := RtNow.leaf hA hrt hm hW fun q hq b n hbn => by
    obtain ⟨hle, -⟩ := hframe q hq b n hbn
    simp only [lim0, List.mem_singleton] at hq
    subst hq
    rw [hreg0] at hbn
    cases hbn
    exact ⟨hle, fun i hi => safe_frame he hrt.own hi⟩
  have hblk := hrt.heapish (List.mem_singleton_self _)
  have htabs1 : TabsAt c (g 21) c.nc st1.data.dmem := hP.tabs.keep (le_refl _) fun i hi =>
    hm.sameOutside_within hA.wf hW _ (heapish_not_inLim hframe (hblk i hi))
  have hPc : RtPre c.rt c.S σ' st1.data ∧ st1.data.df = false :=
    ⟨he.rtPre_call hrt1 hb hk1, hm.df.trans hP.df⟩
  have hrdi' : (reg st1.data .rdi).toNat = nibsLen c := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hm.regs .rdi _ hrdi, eval_nibsSym _ (by change (g 3).toNat < 1025; omega)]
    change 192 * (g 3).toNat = _
    rw [h3]
    simp only [nibsLen, entryBytes, Call.nc] at *
    omega
  refine (At2.call hA hm hpc (hmal σ')
    ⟨hPc.1, by rw [hrdi']; exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hP.rows.nc_pos), hPc.2⟩
    rfl (σ := []) (res := [(.rax, 26)]) (resM := [])
    (p := 5) (lim := lim0) (clim := []) (cp := []) (Rc := rtFoot c σ' st1.data) hok
    fun st2 ⟨⟨σ'', hal⟩, hdf2⟩ => ?_).mono fun st2 h => .inr ⟨6, _, h, by simp [μ]⟩
  rw [hrdi'] at hal
  have hg : ∀ i, i ≠ 26 → gC [] [(.rax, 26)] [] (tabDone.envAt k g st.data) st2.data i = g i :=
    fun i hi => gC_rax26 hi
  have hg26 : gC [] [(.rax, 26)] [] (tabDone.envAt k g st.data) st2.data 26 = reg st2.data .rax := by
    simp [gC]
  refine ⟨callEff_base he rfl tabDone_labels hA hm hrt1 hb hk1 hal.1, (fun c hc => by cases hc),
    fresh2_none (Nat.le_refl _), (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => .inl (covered_all (gC_gok _ _ _ _ _) hcv (h.elim id False.elim)), ?_⟩
  refine ⟨hP.rows, by rw [hg 22 (by decide)]; exact hP.g22, hdf2, by rw [hg 21 (by decide)]; exact hP.t0,
    ⟨σ'', ?_⟩, ?_⟩
  swap
  · rw [hg 21 (by decide)]
    exact tabs_post he hrt1 (List.mem_singleton_self _) hb hal.1 (le_refl _) htabs1
  rw [hg26, hg 21 (by decide)]
  rcases hal.2 with ⟨h0, hlive⟩ | ⟨h0, hH, -, hlive⟩
  · exact .inl ⟨h0, RtNow.same hrt1 hk1 hal.1 hlive⟩
  · exact .inr ⟨h0, RtNow.alloc he hrt1 hk1 hal.1 hH hlive⟩

/-- The chunk's weights and the entry's place in the nibble block are fresh. -/
theorem nib_fresh (he : Entry c) {g : Nat → BitVec 64} {d : MachineData} {jj e : Nat}
    (hjj : jj < c.nc) (hel : e < 24 * c.nc) (hrows : Rows c) (h17 : g 17 = c.base)
    (h5 : g 5 = c.out) (h18 : g 18 = gotAddr "malloc") (h19 : g 19 = gotAddr "memset")
    (h20 : g 20 = gotAddr "memcpy") (h24 : g 24 = c.w + BitVec.ofNat 64 (192 * jj))
    (h29 : g 29 = g 26 + BitVec.ofNat 64 (64 * e)) {σ' : RtState}
    (hrt : RtNow c σ' [(g 26, nibsLen c), (g 21, tabsLen c)] d) (hk : KeptOff c.σ.own c.m0.dmem d.dmem)
    {p : Nat} (hp5 : 5 ≤ p) : Fresh2 c.m0 d (Out c) nib g p := by
  have e2 : nibsLen c = 1536 * c.nc := by simp only [nibsLen, entryBytes]; omega
  have hwc := he.w_clean
  have hw192 : 192 * jj + 192 ≤ 24 * c.len := by
    have := hrows.1
    simp only [Call.nc] at hjj ⊢
    omega
  have hH := hrt.handed _ (List.mem_cons_self ..)
  have hblk := hrt.heapish (List.mem_cons_self ..)
  have hblke : ∀ i < 64, Heapish c (g 29 + BitVec.ofNat 64 i) := fun i hi => by
    rw [h29, addr_add]; exact hblk _ (by simp only at *; omega)
  have hcw : Clean c (c.w + BitVec.ofNat 64 (192 * jj)) 192 := hwc.sub (by omega) (by omega)
  have hcl : ∀ r < 6, ∀ b n, (nib.regions g)[r]? = some (b, n) → Clean c b n := by
    intro r hr b n hb
    by_cases h5' : r < 5
    · exact base_clean_of he (more := [(24, 192), (29, 64)]) rfl h17 h5 h18 h19 h20 h5' hb
    · rw [show r = 5 by omega, nib_regions] at hb
      cases hb
      rw [h24]
      exact hcw
  intro r hr b n hbn
  have hr7 : r < 7 := regions_lt (B := nib.toCut) hbn
  rcases (show r = 5 ∨ r = 6 by omega) with rfl | rfl
  · rw [nib_regions] at hbn
    cases hbn
    rw [h24]
    refine ⟨fun i hi => hk _ (by rw [addr_add]; exact fun h => hwc.2.2 _ (by omega) (.inl h))
      (by rw [addr_add]; exact hwc.2.1 _ (by omega)),
      NoWrap.shift hwc.1 (by omega) (by omega), fun r2 b2 n2 hne hb2 hro => ?_,
      fun _ i hi => by rw [addr_add]; exact hwc.2.2 _ (by omega), fun h => by simp [nib] at h⟩
    have hro2 : r2 ∉ nib.ro := hro.resolve_left (by simp [nib])
    have hr2 : r2 < 7 := regions_lt (B := nib.toCut) hb2
    have hr2' : r2 = 0 ∨ r2 = 1 ∨ r2 = 6 := by
      simp only [nib, List.mem_cons, List.not_mem_nil, or_false] at hro2
      omega
    rcases hr2' with rfl | rfl | rfl
    · rw [nib_regions] at hb2; cases hb2
      rw [h17]
      exact Apart.sub (he.apart_frame he.woff) hwc.1 (by omega) (by omega)
    · rw [nib_regions] at hb2; cases hb2
      rw [h5]
      exact Apart.sub (Apart.symm' he.outW) hwc.1 (by omega) (by omega)
    · rw [nib_regions] at hb2; cases hb2
      exact Apart.symm' (apart_of_heapish (by decide) (by decide) hblke hcw)
  · rw [nib_regions] at hbn
    cases hbn
    refine ⟨fun i hi => ?_, ?_, fun r2 b2 n2 hne hb2 _ => ?_, fun h => absurd (by simp [nib]) h,
      fun _ i hi => ?_⟩
    · rw [h29, addr_add]; exact hH.1 _ (by simp only at *; omega)
    · rw [h29]; exact NoWrap.shift hH.2.1 (by simp only at *; omega) (by decide)
    · have hr2 : r2 < 7 := regions_lt (B := nib.toCut) hb2
      have hr6 : r2 < 6 := by omega
      have hn2 : 0 < n2 := by
        rw [nib_regions] at hb2
        match r2, hr6, hb2 with
        | 0, _, hb2 => cases hb2; decide
        | 1, _, hb2 => cases hb2; decide
        | 2, _, hb2 => cases hb2; decide
        | 3, _, hb2 => cases hb2; decide
        | 4, _, hb2 => cases hb2; decide
        | 5, _, hb2 => cases hb2; decide
      exact apart_of_heapish (by decide) hn2 hblke (hcl r2 hr6 b2 n2 hb2)
    · rcases hblke i hi with h | h
      · exact .inl (.inl h)
      · exact .inr (Option.isNone_iff_eq_none.mp h)

/-- **After the second `malloc`**: a stop on a null pointer, or the nibble loop's first entry. -/
theorem alloc2_step (hp : Placed code k) (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) NoH alloc2 (Pa2 c) g st (rtRel c.σ.own)) : Goal k c 6 g st := by
  obtain ⟨h0r, hokE, hcvE, hW⟩ := ok_alloc2
  have hP := hA.p
  obtain ⟨h17, h5, h18, h19, h20⟩ := base_ghosts (more := []) rfl alloc2_labels hA
  refine At2.walk hp hA wAlloc2 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (stop_leaf hp hA (show (alloc2.envAt k g st.data).regions[0]? = some (g 17, frameSize + 8)
      from rfl) (by decide) hm h0r (by decide) hpc).mono fun _ h => .inl (.inr h)
  have hn0 : g 26 ≠ 0 := by
    have h1 := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
      beq_eq_false_iff_ne] at h1
    exact h1
  obtain ⟨σ', hrt⟩ := hP.rt
  have hrt0 : RtNow c σ' [(g 26, nibsLen c), (g 21, tabsLen c)] st.data := by
    rcases hrt with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h hn0
    · exact h
  have hnc := hP.rows.nc_lt
  have hpos := hP.rows.nc_pos
  have hlen := hP.rows.1
  have hg3 : g 3 = BitVec.ofNat 64 c.len := by
    rw [show g 3 = reg c.m0 .rdx from hA.fixed.regs .rdx]; apply BitVec.eq_of_toNat_eq; rw [he.rdx, BitVec.toNat_ofNat]; omega
  have hg4 : g 4 = c.w := hA.fixed.regs .rsi
  have hreg0 := region0 hA rfl
  have hframe : ∀ q ∈ lim0, ∀ b n, (alloc2.envAt k g st.data).regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ Clean c b n := fun q hq b n hbn => by
    simp only [lim0, List.mem_singleton] at hq
    subst hq
    rw [hreg0] at hbn
    cases hbn
    exact ⟨by decide, he.frame_clean⟩
  have hrt1 : RtNow c σ' [(g 26, nibsLen c), (g 21, tabsLen c)] st'.data :=
    RtNow.leaf hA hrt0 hm hW fun q hq b n hbn => by
      obtain ⟨hle, -⟩ := hframe q hq b n hbn
      simp only [lim0, List.mem_singleton] at hq
      subst hq
      rw [hreg0] at hbn
      cases hbn
      exact ⟨hle, fun i hi => safe_frame he hrt0.own hi⟩
  have hk : KeptOff c.σ.own c.m0.dmem st'.data.dmem := (hA.kept.trans (hm.kept_ro hA.wf)).off
  have hTb := hrt0.heapish (b := (g 21, tabsLen c)) (by simp)
  have htabs : TabsAt c (g 21) c.nc st'.data.dmem := hP.tabs.keep (le_refl _) fun i hi =>
    hm.sameOutside_within hA.wf hW _ (heapish_not_inLim hframe (hTb i hi))
  set E := alloc2.envAt k g st.data with hE
  have hg : ∀ i, i ∉ [24, 28, 29, 30, 32, 34, 35] → gOf σN0 E i = g i := fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hi
    simp [gOf, sv, σN0, List.lookup, show (i == 24) = false from by simpa using h1,
      show (i == 28) = false from by simpa using h2, show (i == 29) = false from by simpa using h3,
      show (i == 30) = false from by simpa using h4, show (i == 32) = false from by simpa using h5,
      show (i == 34) = false from by simpa using h6, show (i == 35) = false from by simpa using h7]
    rfl
  have g24 : gOf σN0 E 24 = c.w := hg4
  have g28 : gOf σN0 E 28 = 0#64 := rfl
  have g29 : gOf σN0 E 29 = g 26 := rfl
  have g30 : gOf σN0 E 30 = 0#64 := rfl
  have g32 : gOf σN0 E 32 = c.w + BitVec.ofNat 64 192 := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 192) (g 4) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hg4, BitVec.add_comm]
  have g34 : gOf σN0 E 34 = BitVec.ofNat 64 (24 * c.nc) := by
    show BinOp.apply .add .W64 (g 3) (BinOp.apply .mul .W64 (g 3) (BitVec.ofNat 64 2)) = _
    simp only [BinOp.apply, low_W64, ext_W64, hg3]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Call.nc, Width.bits,
      Nat.reducePow, Nat.reduceMod]
    omega
  have g35 : gOf σN0 E 35 = c.w + BitVec.ofNat 64 (192 * c.nc) := by
    show BinOp.apply .add .W64 (g 4) (BinOp.apply .shl .W64
      (BinOp.apply .add .W64 (g 22) (BinOp.apply .mul .W64 (g 22) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 6)) = _
    simp only [BinOp.apply, low_W64, ext_W64, hP.g22, hg4]
    rw [show shiftCount Width.W64 (BitVec.ofNat 64 6) = 6 from rfl]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Width.bits, Nat.reducePow, Nat.reduceMod]
    omega
  have hb0 : (nib.envAt k (gOf σN0 E) st'.data).regions[0]? = some (c.base, 6568) := by
    show (nib.regions _)[0]? = _
    rw [nib_regions, hg 17 (by decide), h17]
    rfl
  refine .done _ (.inr ⟨7, _, At2.nextF (B := nib) (P' := Pn c) (H' := Hn c) hA hm hpc (k0 := 18)
    (σ := σN0) (p := 5) (lim := lim0) hokE ?_ (fun q hq => ?_) (fun q hq => ?_)
    (covered_cov (fun _ _ => rfl) hcvE fun a h => h.elim) ?_, ?_⟩)
  · exact nib_fresh he (jj := 0) (e := 0) hpos (by omega) hP.rows (by rw [hg 17 (by decide), h17])
      (by rw [hg 5 (by decide), h5]) (by rw [hg 18 (by decide), h18]) (by rw [hg 19 (by decide), h19])
      (by rw [hg 20 (by decide), h20]) (by rw [g24]; simp) (by rw [g29, hg 26 (by decide)]; simp)
      (by rw [hg 21 (by decide), hg 26 (by decide)]; exact hrt1) hk (le_refl _)
  · simp only [nib, List.mem_singleton] at hq
    subst hq
    show (mkAdd64 (.var 26) (mkBin .shl .W64 (.var 28) (.lit 6))).eval _ =
      (nib.envAt k (gOf σN0 E) st'.data).base 6 + BitVec.ofInt 64 0
    rw [eval_mkAdd64, eval_mkBin, Env.base_eq (show (nib.envAt k (gOf σN0 E) st'.data).regions[6]? =
      some (gOf σN0 E 29, 64) from rfl)]
    show gOf σN0 E 26 + BinOp.apply .shl .W64 (gOf σN0 E 28) (BitVec.ofNat 64 6) = _
    rw [g28, g29, hg 26 (by decide)]
    simp [BinOp.apply]
  · simp only [nib, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact align_ok he hb0
    · show (BinOp.apply .shr .W64 (gOf σN0 E 30) (BitVec.ofNat 64 3)).toNat < 3
      rw [g30]
      simp [BinOp.apply]
  · refine ⟨hP.rows, by rw [hg 22 (by decide)]; exact hP.g22, hm.df.trans hP.df,
      by rw [hg 21 (by decide)]; exact hP.t0, by rw [hg 26 (by decide)]; exact hn0,
      ⟨σ', by rw [hg 26 (by decide), hg 21 (by decide)]; exact hrt1⟩,
      by rw [hg 21 (by decide)]; exact htabs, by rw [g28]; simpa using hpos,
      by rw [g28, g30]; rfl, by rw [g24, g28]; simp, by rw [g32, g28]; simp, g34,
      by rw [g35], by rw [g29, g28, hg 26 (by decide)]; simp, by rw [g28]; intro e he'; simp at he'⟩
  · show 24 * (gOf σN0 E 22).toNat - (gOf σN0 E 28).toNat < 800000
    rw [hg 22 (by decide), hP.g22, BitVec.toNat_ofNat]
    omega

end

end ProverX64V3Clmul.BitFold
