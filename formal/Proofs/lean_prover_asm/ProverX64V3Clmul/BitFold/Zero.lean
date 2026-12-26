module

public import ProverX64V3Clmul.BitFold.EntryStep
public meta import ProverX64V3Clmul.BitFold.Cuts
public meta import ProverX64V3Clmul.BitFold.EntryStep
public meta import Elf.X64.Sym.WalkCmd

/-!
# `BitFold::new`, x86v3clmul: `memset` on the stack table

`memset_call`: a call leaf of `memset(table, 0, 6216)` (the stack table, frame offset 184) from a
cut over the base regions reaches `zeroed` with `Pz`, chunk `j`'s weights in region 5 (RBX). The
first `malloc`'s return (`alloc1_step`) makes it for chunk 0, or stops on a null pointer.
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Mle
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Field.BitFoldNew (code)

set_option Elab.async false

@[expose] public section

sym_walk wAlloc1 := run code (jumpTable code) cuts alloc1.i alloc1.S

/-- `memset`'s range: the stack table, frame offsets 184 to 6400. -/
def climZ : List (Nat × Nat × Nat) := [(0, 184, 6400)]

/-- The first chunk. -/
def σZ0 : List (Nat × Sym) := [(23, .lit 0)]

end

public theorem ok_alloc1 :
    wAlloc1.S0.reg .rsp = some (.ptr 0 8) ∧
    callOk2 σZ0 [(.rbx, 24)] [] alloc1 zeroed 5 wAlloc1.S1 lim0 climZ [] = true ∧
    (alloc1.dirty ++ lim0 ++ climZ).all (covered σZ0 (exOf [(.rbx, 24)] []) alloc1 zeroed) = true ∧
    writesWithin wAlloc1.S1 lim0 = true ∧
    wAlloc1.S1.reg .rsp = some (.ptr 0 0) ∧ wAlloc1.S1.reg .rdi = some (.ptr 0 184) ∧
    wAlloc1.S1.reg .rdx = some (.lit 6216) ∧ wAlloc1.S1.reg .rsi = some (.lit 0) ∧
    wAlloc1.S1.reg .rbx = some (.var 4) := by
  heavy_decide

public section

/-- A byte of `n` bytes at frame offset `o`. -/
theorem frame_byte_of {base a : BitVec 64} {o n : Nat} (hnw : base.toNat + 6568 ≤ 2 ^ 64)
    (hle : o + n ≤ 6568) (hn : 0 < n) (h : InRange (base + BitVec.ofNat 64 o) n a) :
    ∃ i, o ≤ i ∧ i < o + n ∧ a = base + BitVec.ofNat 64 i := by
  have ho : (base + BitVec.ofNat 64 o).toNat = base.toNat + o := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by omega), ho] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base) (a := a) (n := 6568) (by omega) (by omega)
  have : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega)
  exact ⟨i, by omega, by omega, rfl⟩

theorem scratchRet_of_scratch {d : MachineData} {S : Nat} {a : BitVec 64} (h : scratch d S a) :
    scratchRet d S a := by
  unfold scratch InRange at h
  unfold scratchRet InRange
  omega

theorem gC_rbx [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {d : MachineData} {j : Nat}
    (hj : j ≠ 24) : gC σ [(.rbx, 24)] [] env d j = gOf σ env j := by
  simp [gC, gOf, show (24 == j) = false from by simpa using Ne.symm hj]

theorem gC_rbx24 [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {d : MachineData} :
    gC σ [(.rbx, 24)] [] env d 24 = d.regs.get64 .rbx := by
  simp [gC]

theorem Apart.sub {a b : BitVec 64} {n m o n' : Nat} (h : Apart a n b m) (hnw : a.toNat + n ≤ 2 ^ 64)
    (hle : o + n' ≤ n) (hn' : 0 < n') : Apart (a + BitVec.ofNat 64 o) n' b m := by
  unfold Apart at h ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

variable [Host] {k : Nat} {c : Call}

/-- **A call of `memset` on the stack table** reaches `zeroed`, chunk `j`. -/
theorem memset_call (he : Entry c) (hset : MemsetSpec c.S) {A : Cut2} (hrs : A.rs = baseRs)
    (hlab : A.labels = gotLs) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) NoH A P g st (rtRel c.σ.own)) {S : SState}
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memset" 55)) {σ : List (Nat × Sym)}
    (hok : callOk2 σ [(.rbx, 24)] [] A zeroed 5 S lim0 climZ [] = true)
    (hcv : (A.dirty ++ lim0 ++ climZ).all (covered σ (exOf [(.rbx, 24)] []) A zeroed) = true)
    (hW : writesWithin S lim0 = true) (hrsp : S.reg .rsp = some (.ptr 0 0))
    (hrdi : S.reg .rdi = some (.ptr 0 184)) (hrdx : S.reg .rdx = some (.lit 6216))
    (hrsi : S.reg .rsi = some (.lit 0)) {j : Nat} (hjl : j < c.nc)
    (hrbx : st1.data.regs.get64 .rbx = c.w + BitVec.ofNat 64 (192 * j)) (hrows : Rows c)
    (hdf : st.data.df = false) (hσ : ∀ i, i ≠ 23 → gOf σ (A.envAt k g st.data) i = g i)
    (h23 : gOf σ (A.envAt k g st.data) 23 = BitVec.ofNat 64 j) (h22 : g 22 = BitVec.ofNat 64 c.nc)
    (hT : g 21 ≠ 0) {σ' : RtState} (hrt : RtNow c σ' [(g 21, tabsLen c)] st.data)
    (htabs : TabsAt c (g 21) j st.data.dmem) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k c.m0 frameSize (Out c) NoH zeroed (Pz c) g' st2 (rtRel c.σ.own) ∧
      g' 22 = BitVec.ofNat 64 c.nc ∧ (g' 23).toNat = j) st1 := by
  have h0 : A.rs[0]? = some (17, 6568) := by rw [hrs]; rfl
  have hreg0 := region0 hA h0
  have hk1 : KeptOff c.σ.own c.m0.dmem st1.data.dmem := (hA.kept.trans (hm.kept_ro hA.wf)).off
  have hb : rspOf st1.data = c.base := by rw [rsp_of hA h0 hm hrsp]; exact BitVec.add_zero _
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hF := frameSize_eq
  have hfnw : c.base.toNat + 6568 ≤ 2 ^ 64 := he.frame_clean.1
  have hnc : c.nc < 129 := by
    have := hrows.2
    simp only [chunkCounts, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h <;> omega
  have hjnc : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
  -- the leaf writes the frame only
  have hframe : ∀ q ∈ lim0, ∀ b n, (A.envAt k g st.data).regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ Clean c b n := fun q hq b n hbn => by
    simp only [lim0, List.mem_singleton] at hq
    subst hq
    rw [hreg0] at hbn
    cases hbn
    exact ⟨by decide, he.frame_clean⟩
  have hrt1 : RtNow c σ' [(g 21, tabsLen c)] st1.data := RtNow.leaf hA hrt hm hW fun q hq b n hbn => by
    obtain ⟨hle, hcl⟩ := hframe q hq b n hbn
    simp only [lim0, List.mem_singleton] at hq
    subst hq
    rw [hreg0] at hbn
    cases hbn
    exact ⟨hle, fun i hi => safe_frame he hrt.own hi⟩
  have hblk := hrt.heapish (List.mem_singleton_self _)
  have htabs1 : TabsAt c (g 21) j st1.data.dmem := htabs.keep (by omega) fun i hi =>
    hm.sameOutside_within hA.wf hW _ (heapish_not_inLim hframe (hblk i hi))
  have hpre := he.rtPre_call hrt1 hb hk1
  have hdst : reg st1.data .rdi = c.base + BitVec.ofNat 64 184 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    exact eval_ptr hreg0 184
  have hn : (reg st1.data .rdx).toNat = 6216 := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [hm.regs .rdx _ hrdx]
    rfl
  have hsi : (reg st1.data .rsi).toNat = 0 := by
    show (st1.data.regs.get64 .rsi).toNat = _
    rw [hm.regs .rsi _ hrsi]
    rfl
  have hmapF : Mapped st1.data.dmem c.base 6568 := fun i hi =>
    hm.kept_ro hA.wf _ (hA.wf.mapped 0 _ _ hreg0 i hi)
  have hdstN : (c.base + BitVec.ofNat 64 184).toNat = c.base.toNat + 184 :=
    toNat_add_ofNat _ _ (by omega)
  have hPc : MemsetPre st1.data ∧ StackOk st1.data c.S ∧ st1.data.df = false := by
    refine ⟨⟨⟨Nat.zero_le _, by rw [hb]; omega, fun i hi => ?_⟩, ?_, ?_, ?_⟩, hpre.1, hm.df.trans hdf⟩
    · rw [hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
      exact hmapF i (by omega)
    · rw [hdst, hn]
      exact hmapF.shift (by omega)
    · rw [hdst, hn]
      exact NoWrap.shift he.frame_clean.1 (by omega) (by omega)
    · rw [hdst, hn, hb]
      unfold Apart
      omega
  refine (At2.call hA hm hpc hset hPc rfl (σ := σ) (res := [(.rbx, 24)]) (resM := []) (p := 5)
    (lim := lim0) (clim := climZ) (cp := []) (Rc := scratch st1.data c.S) hok
    fun st2 ⟨⟨⟨dm, ⟨_, hbytes, hso, hsaved⟩, hsc⟩, hkept⟩, hdf2⟩ => ?_).mono
      fun st2 h => ⟨_, h, by rw [gC_rbx (by decide), hσ 22 (by decide), h22],
        by rw [gC_rbx (by decide), h23, hjnc]⟩
  -- what `memset` did
  rw [hdst, hn] at hbytes hso
  rw [hsi] at hbytes
  have hsame : SameOutside st1.data.dmem st2.data.dmem
      (fun a => InRange (c.base + BitVec.ofNat 64 184) 6216 a ∨ scratch st1.data c.S a) :=
    fun a ha => (hsc a fun h => ha (.inr h)).trans (hso a fun h => ha (.inl h))
  have hnsF : ∀ i < 6568, ¬scratch st1.data c.S (c.base + BitVec.ofNat 64 i) := fun i hi =>
    he.not_scratch_clean hb he.frame_clean hi
  have hzero : ∀ i < tableBytes,
      st2.data.dmem.get? (c.base + BitVec.ofNat 64 (184 + i)) = some 0 := fun i hi => by
    have hi' : i < 6216 := hi
    rw [hsc _ (hnsF _ (by omega)), ← addr_add]
    have := hbytes i (by rw [List.length_replicate]; exact hi')
    rw [List.getElem_replicate] at this
    exact this
  have hrbx2 : st2.data.regs.get64 .rbx = c.w + BitVec.ofNat 64 (192 * j) := by
    rw [hsaved.1 .rbx rfl]
    exact hrbx
  have hg : ∀ i, i ≠ 24 → i ≠ 23 →
      gC σ [(.rbx, 24)] [] (A.envAt k g st.data) st2.data i = g i := fun i h24 h23' => by
    rw [gC_rbx h24, hσ i h23']
  have hg24 : gC σ [(.rbx, 24)] [] (A.envAt k g st.data) st2.data 24 =
      c.w + BitVec.ofNat 64 (192 * j) := by
    rw [gC_rbx24, hrbx2]
  have hg23 : gC σ [(.rbx, 24)] [] (A.envAt k g st.data) st2.data 23 = BitVec.ofNat 64 j := by
    rw [gC_rbx (by decide), h23]
  have hz0 : (zeroed.envAt k (gC σ [(.rbx, 24)] [] (A.envAt k g st.data) st2.data) st2.data).regions[0]? =
      some (c.base, 6568) := by
    show (zeroed.regions _)[0]? = _
    rw [Cut.regions_get]
    simp only [zeroed, baseRs, List.getElem?_cons_zero, Option.map_some]
    rw [hg 17 (by decide) (by decide), hA.fixed.base_eq]
  refine ⟨⟨fun a ha => hsame a fun h => ha (h.elim (fun h => .inl ?_) fun h => .inr (.inl h)), fun a h => .inl
      (he.scratch_out hb h), fun r b n hbn i hi h => ?_, Kept.toRel hkept, fun r hr => hsaved.1 r hr⟩,
    (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq), fun q hq => ?_,
    fun a h => .inl (covered_all (gC_gok _ _ _ _ _) hcv (h.elim id False.elim)), ?_⟩
  · -- `memset`'s range is `climZ`
    obtain ⟨i, hi1, hi2, rfl⟩ := frame_byte_of hfnw (by omega) (by omega) h
    have := toNat_add_ofNat c.base i (by omega)
    exact ⟨_, List.mem_singleton_self _, c.base, 6568, hreg0, by simp only; omega,
      by simp only; omega⟩
  · -- the regions are off `memset`'s stack
    have hr5 : r < 5 := by
      have := regions_lt (B := A.toCut) (g' := g) hbn
      rw [hrs] at this
      simpa [baseRs] using this
    exact he.not_scratch_clean hb (base_clean he (more := []) (by rw [hrs, List.append_nil]) hlab hA
      hr5 hbn) hi h
  · simp only [zeroed, List.mem_singleton] at hq
    subst hq
    exact align_ok he hz0
  · -- the facts after `memset`
    have hkeep : ∀ i < tabsLen c, st2.data.dmem.get? (g 21 + BitVec.ofNat 64 i) =
        st1.data.dmem.get? (g 21 + BitVec.ofNat 64 i) := fun i hi => hsame _ fun h => by
      rcases h with h | h
      · obtain ⟨t, -, ht, hteq⟩ := frame_byte_of hfnw (by omega) (by omega) h
        exact heapish_not_clean (hblk i hi) he.frame_clean (by omega) hteq
      · exact he.not_scratchRet_of_heapish (hblk i hi) (he.scratch_sub hb (scratchRet_of_scratch h))
    refine ⟨hrows, by rw [hg 22 (by decide) (by decide), h22], hdf2, by rwa [hg 21 (by decide) (by decide)],
      ⟨σ', ?_⟩, by rw [hg23, hjnc]; exact hjl, ?_, by rw [hg24, hg23, hjnc], hzero⟩
    · rw [hg 21 (by decide) (by decide)]
      refine hrt1.keep hsame hkept fun a h => ?_
      rcases h with h | h
      · obtain ⟨t, -, ht, rfl⟩ := frame_byte_of hfnw (by omega) (by omega) h
        exact safe_frame he hrt1.own (by omega)
      · exact he.safe_scratch hrt1.own hb (scratchRet_of_scratch h)
    · rw [hg 21 (by decide) (by decide), hg23, hjnc]
      exact htabs1.keep (by omega) hkeep

omit [Host] in
theorem Rows.nc_lt {c : Call} (h : Rows c) : c.nc < 129 := by
  have := h.2
  simp only [chunkCounts, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h | h | h <;> omega

omit [Host] in
theorem Rows.nc_pos {c : Call} (h : Rows c) : 0 < c.nc := by
  have := h.2
  simp only [chunkCounts, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h | h | h <;> omega

theorem alloc1_region0 {g : Nat → BitVec 64} {d : MachineData} :
    (alloc1.envAt k g d).regions[0]? = some (g 17, frameSize + 8) := rfl

/-- **After the first `malloc`**: a stop on a null pointer, or `memset` for chunk 0. -/
theorem alloc1_step (hp : Placed code k) (he : Entry c) (hset : MemsetSpec c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) NoH alloc1 (Pa1 c) g st (rtRel c.σ.own)) : Goal k c 1 g st := by
  obtain ⟨h0r, hok, hcv, hW, hrsp, hrdi, hrdx, hrsi, hrbx⟩ := ok_alloc1
  refine At2.walk hp hA wAlloc1 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (stop_leaf hp hA alloc1_region0 (by decide) hm h0r (by decide) hpc).mono
      fun _ h => .inl (.inr h)
  obtain ⟨hrows, h22, ⟨σ', hrt⟩, hdf⟩ := hA.p
  have hT : g 21 ≠ 0 := by
    have h1 := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
      beq_eq_false_iff_ne] at h1
    exact h1
  have hrt' : RtNow c σ' [(g 21, tabsLen c)] st.data := by
    rcases hrt with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h hT
    · exact h
  have hnc := hrows.nc_lt
  refine (memset_call he hset rfl alloc1_labels hA hm hpc (σ := σZ0) hok hcv hW hrsp hrdi hrdx hrsi
    (j := 0) hrows.nc_pos ?_ hrows hdf (fun i hi => ?_) rfl h22 hT hrt'
    (fun j hj => absurd hj (Nat.not_lt_zero _))).mono fun st2 ⟨g', hA', h22', h23'⟩ =>
      .inr ⟨2, g', hA', ?_⟩
  · rw [hm.regs .rbx _ hrbx]
    show g 4 = c.w + BitVec.ofNat 64 0
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hA.fixed.regs .rsi
  · simp [gOf, sv, σZ0, List.lookup, show (i == 23) = false from by simpa using hi]
    rfl
  · show 1000000 + 1000 * ((g' 22).toNat - (g' 23).toNat) + 900 < 3000000
    rw [h22', h23', BitVec.toNat_ofNat]
    omega

end

end ProverX64V3Clmul.BitFold
