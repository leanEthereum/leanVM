module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddSteps
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddWalks
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddTab
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FreeStep
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueSteps
public import ProverAsm.Heavy

/-!
# `Witness::prove` from the accumulators' XOR to `add_scalar`'s test (x86-64)

From the seam `c1590` (`P1590`) to `.LBB220_288` (`c1598`, `P1598`): the accumulators' buffer
freed when there are workers (`c1590_step`, through `c1597`), then the reduction table brought in as
region `8` (`c1597_step`).

- `MidRunS.keep`, `PAcc.keep`: the state across the function's writes on its stack, below `mu`;
- `PAcc.congr`: `PAcc` reads the ghosts below `122` but the table's (`93`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverX64V3Clmul.KeccakGkr.WitnessProve

/-! ## The state across a step -/

public section

variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d d' : MachineData} {sp : Sponge}

/-- **`.LBB220_288`** (`c1598`): the accumulators freed, the transcript's sponge after the segment,
region `8` the reduction table. -/
structure P1598 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  pa : PAcc c (sp1 c) g d
  tab : g 93 = addrOf redLabel

/-- **The run across the function's writes** on its stack. -/
theorem MidRunS.keep (he : Entry c) {bl : List Region} (h : MidRunS c bl sp d)
    (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p) : MidRunS c bl sp d' := by
  obtain ⟨⟨lines, σc, hr⟩, hpos, hdj⟩ := h
  exact ⟨⟨lines, σc, hr.write he hk hs fun p hp ↦ .inl (hW p hp)⟩, hpos, hdj⟩

/-- **`PAcc` across the function's writes** on its stack (`W`) that keep the first claim's `mu`. -/
theorem PAcc.keep (he : Entry c) (h : PAcc c sp g d) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p)
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) 384) (hdf : d'.df = false) :
    PAcc c sp g d' := by
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := h.run
  have hag : AgreeBl (blk1239 c g) d.dmem d'.dmem := hr.agree_stack he hs hW
  have hmuL : 24 * (firstM c).mu.length = 384 := by
    rw [show (firstM c).mu = muM c from rfl, muM_length he]
  exact ⟨h.k.keep (hag.of_sub fun b hb ↦ by simp [blk1239, hb]) (by rw [hmuL]; exact hmu) hdf,
    h.ai.keep hag, h.acc, h.run.keep he hk hs hW⟩

/-- **`PAcc` with other ghosts**, the same at those it reads (`30` to `59`, `80` to `89`, `116` to
`121`). -/
theorem PAcc.congrL (h : PAcc c sp g d)
    (e' : ∀ i, (30 ≤ i ∧ i < 60) ∨ (80 ≤ i ∧ i < 90) ∨ (116 ≤ i ∧ i < 122) → g' i = g i) :
    PAcc c sp g' d := by
  obtain ⟨hk, hai, hacc, hrun⟩ := h
  have e30 := e' 30 (by omega); have e31 := e' 31 (by omega); have e56 := e' 56 (by omega)
  have e35 := e' 35 (by omega); have e36 := e' 36 (by omega); have e37 := e' 37 (by omega)
  have e38 := e' 38 (by omega); have e39 := e' 39 (by omega); have e43 := e' 43 (by omega)
  have e51 := e' 51 (by omega); have e52 := e' 52 (by omega); have e53 := e' 53 (by omega)
  have e81 := e' 81 (by omega); have e82 := e' 82 (by omega); have e83 := e' 83 (by omega)
  have e84 := e' 84 (by omega); have e85 := e' 85 (by omega); have e86 := e' 86 (by omega)
  have e87 := e' 87 (by omega); have e88 := e' 88 (by omega); have e89 := e' 89 (by omega)
  have hbl : blk1239 c g' = blk1239 c g := by
    simp only [blk1239, keptBl, segBl, e35, e36, e38, e43, e51, e52, e81, e82, e84, e85, e87, e88]
  refine ⟨⟨hk.df, e30.trans hk.g30, e31.trans hk.g31, e56.trans hk.g56, by rw [e36]; exact hk.seg,
      e37.trans hk.segLen, by rw [e35]; exact hk.segCap, fun h0 ↦ e35.trans (hk.segCap0 h0),
      by rw [e38]; exact hk.point, by rw [e39]; exact hk.pointLen, by rw [e43]; exact hk.clone,
      hk.weightsLen, hk.mu, by rw [e52]; exact hk.eq, by rw [e53, e51]; exact hk.eqLen,
      hk.value⟩,
    ⟨by rw [e82]; exact hai.sums, by rw [e83, e81]; exact hai.sumsLen, by rw [e85]; exact hai.cw,
      by rw [e86, e84]; exact hai.cwLen, by rw [e88]; exact hai.bw, by rw [e89, e87]; exact hai.bwLen,
      by rw [e82]; exact hai.sumsAl⟩,
    ?_, by rw [hbl]; exact hrun⟩
  rw [← hacc]
  simp only [accOf, e' 116 (by omega), e' 117 (by omega), e' 118 (by omega), e' 119 (by omega),
    e' 120 (by omega), e' 121 (by omega)]

/-- **`PAcc` with other ghosts**, the same below `122` but the table's (`93`). -/
theorem PAcc.congr (h : PAcc c sp g d) (e : ∀ i < 122, i ≠ 93 → g' i = g i) : PAcc c sp g' d :=
  h.congrL fun i hi ↦ e i (by omega) (by omega)

end

/-! ## The steps -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **A `free` of one of the run's blocks** `b` from a leaf `st1` of a walk from a cut `A` whose
writes stay in the frame below the first claim's `mu` (as `free_stepM`, whose leaf writes only the
return address): at `B`, with the run without `b`, its blocks and `mu` as at `st`. -/
theorem free_stepMu (he : Entry c) (hfree : FreeSpec c.rt c.S) {A B : Cut2}
    {PA PB : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A PA g st (rtRel (RelC c))) (hA0 : A.rs[0]? = some (17, 2016))
    (hdf : st.data.df = false) {b : Region} {bl : List Region} (hrun : MidRun c (b :: bl) st.data)
    (hregs : ∀ p, InRegs (A.envAt k g st.data) p → (¬Out c p ∧ (c.m0.dmem.get? p).isSome) ∨
      ∃ b' ∈ bl, InRange b'.1 b'.2 p)
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i))
    (hW : writesWithin S lim0 = true) (hWm : writesWithin S [(0, 8, 1576)] = true)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (hrdi : reg st1.data .rdi = b.1) {pB : Nat}
    (hok : callOk2 [] [] [] A B pB S lim0 [cstk] [] = true)
    (hcv : (A.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) A B) = true)
    (hB0 : B.rs[0]? = some (17, 2016)) (hBlen : B.rs.length ≤ pB) (hBal : B.aliases = [])
    (hBbd : B.bounds = [alignFact 0 16])
    (hPB : ∀ d : MachineData, d.df = false → MidRun c bl d →
      (∀ b' ∈ bl, AgreeOn st.data.dmem d.dmem b'.1 b'.2) →
      AgreeOn st.data.dmem d.dmem (BitVec.ofNat 64 (fr c 1560)) 384 → PB g d) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 k c.m0 2008 (Out c) NoH B PB g st2 (rtRel (RelC c))) st1 := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  let env := A.envAt k g st.data
  have hb0 := region0 hA hA0
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel (RelC c)) c.m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hs1 : SameOutside st.data.dmem st1.data.dmem (InLim env lim0) :=
    hm.sameOutside_within hA.wf hW
  have hstk : ∀ p, InLim env lim0 p → scratchRet c.m0 c.n p := fun p hp ↦ lim0_stack he hb0 hp
  have hmu1 : AgreeOn st.data.dmem st1.data.dmem (BitVec.ofNat 64 (fr c 1560)) 384 :=
    mu_walk he hA hA0 hm hWm
  obtain ⟨⟨lines, σc, hr⟩, hpos, hdj⟩ := hrun
  have hr1run : RunAt c lines (b :: bl) (sp1 c) σc st1.data :=
    hr.write he hk1 hs1 fun p hp ↦ .inl (hstk p hp)
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    exact sub_add_8 _
  have hrs1 : (rspOf st1.data).toNat = c.base.toNat + 8 := by
    rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]
    omega
  have hpre := hr1run.rtPre he hr1
  have hlive : (reg st1.data .rdi, b.2) ∈ σc.live := by
    rw [hrdi]; exact (hr1run.blocks b List.mem_cons_self).1
  obtain ⟨hbm, hbw, hbnz, -⟩ := hpre.2.2.1.2.2 _ hlive
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  have hbne : (reg st1.data .rdi) ≠ 0 := hbnz
  rw [hrdi] at hbne
  -- `b` is apart from the other blocks.
  have hap : ∀ b' ∈ bl, ∀ p, InRange b'.1 b'.2 p → ¬InRange b.1 b.2 p := fun b' hb' p h' ↦ by
    have hbw' := hbw
    rw [hrdi] at hbw'
    exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (List.rel_of_pairwise_cons hdj hb') hbw'
      (hpre.2.2.1.2.2 _ (hr1run.blocks b' (.tail _ hb')).1).2.1 h'
  refine (At2.call hA hm hpc (hfree σc b.2) ⟨⟨hpre, .inr ⟨hlive, hbm, hbw, by
      show ∀ i < _, ¬scratchRet st1.data c.S (st1.data.regs.get64 .rdi + BitVec.ofNat 64 i)
      rw [show st1.data.regs.get64 .rdi = _ from hrdi]
      exact free_off he hr1 (b := b) fun p hp ↦ he.block_not_stack hr1run List.mem_cons_self hp⟩⟩, hdf1⟩ rfl
    (σ := []) (res := []) (resM := []) (p := pB) (lim := lim0) (clim := [cstk]) (cp := [])
    (Rc := RcOf c env) hok fun st2 hq ↦ ?_).mono fun _ h ↦ h
  obtain ⟨⟨σ2, hcase⟩, hdf2⟩ := hq
  rcases hcase with ⟨h0, -⟩ | ⟨-, hpost, hl⟩
  · exact absurd (h0.symm.trans hrdi).symm hbne
  rw [hrdi] at hpost hl
  have hrun2 := hr1run.free he hr1 hpos hdj hpost hl
  have hf := ProverX64V3Clmul.KeccakGkr.Frame.of_postRel hpost fun _ h ↦ h
  refine ⟨callEff_rt he hA hA0 hr1run hr1 (List.mem_singleton_self _)
      (Wx := InRange b.1 b.2) (fun p h ↦ .inr (.inl ⟨b, List.mem_cons_self, h⟩))
      (fun p hp ↦ (hregs p hp).imp_right fun ⟨b', hb', hin⟩ ↦
        ⟨⟨b', .tail _ hb', hin⟩, fun hx ↦ absurd hx (hap b' hb' p hin)⟩)
      hpost.1.2 hpost.2.2.2.1 hpost.1.1 _ _ (fun q h ↦ by
        have hq := (hr1run.blocks b List.mem_cons_self).2 q h
        exact ⟨hq, fun hin ↦ (hregs q hin).elim
          (fun r ↦ (born_out hq).elim r.1 (not_unm_of_isSome r.2))
          fun ⟨b', hb', hin'⟩ ↦ hap b' hb' q hin' h⟩),
    fun q hq ↦ (by cases hq), fresh2_none hBlen, fun q hq ↦ (by rw [hBal] at hq; cases hq),
    fun q hq ↦ ?_, fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) hcv (H' := NoH _)
      (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h), ?_⟩
  · rw [hBbd, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (B.regions (gC [] [] [] env st2.data))[0]? = _
    rw [Cut.regions_get, hB0]
    show some (g 17, 2016) = _
    rw [hA.fixed.base_eq]
  refine hPB st2.data hdf2 ⟨⟨lines, σ2, hrun2⟩, fun q hq ↦ hpos q (.tail _ hq),
    (List.pairwise_cons.mp hdj).2⟩ (fun b' hb' i hi ↦ ?_) (fun i hi ↦ ?_)
  · have hin := inRange_of_lt b'.1 hi
    obtain ⟨hno, hmap⟩ := hr1run.block_off (.tail _ hb') hin
    have hns : ¬scratchRet c.m0 c.n (b'.1 + BitVec.ofNat 64 i) :=
      he.block_not_stack hr1run (.tail _ hb') hin
    rw [hf.2.2.2.1 _ fun hx ↦ ?_, hs1 _ fun hx ↦ hns (hstk _ hx)]
    rcases hx with hx | hx | hx | hx
    · exact hno hx
    · exact hns (he.scratch_call hr1 hx)
    · exact hap b' hb' _ hin hx
    · exact not_isNone_of_isSome hmap hx
  · -- `mu`'s bytes: above the callee's stack, kept by the leaf.
    rw [← hmu1 i hi, ofNat_fr, add_add_ofNat, show 1560 + 16 + i = 1576 + i by omega]
    have hq := he.frame_stack (i := 1576 + i) (by omega)
    have hqn : (c.base + BitVec.ofNat 64 (1576 + i)).toNat = c.base.toNat + (1576 + i) :=
      toNat_add_ofNat _ _ (by omega)
    have hmap : (st1.data.dmem.get? (c.base + BitVec.ofNat 64 (1576 + i))).isSome :=
      hk01.getRt (he.stack_not_rel hq) (he.stack_mapped hq)
    have hG : ∀ p, oldLine c p → ¬scratchRet c.m0 c.n p := fun _ hp ↦ (he.oldLine_off hp).1
    refine hf.2.2.2.1 _ fun hx ↦ ?_
    rcases hx with hx | hx | hx | hx
    · exact ProverX64V3Clmul.KeccakGkr.Frame.not_own he.rt hr1run.frame hG hq hx
    · rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega)] at hx
      omega
    · exact he.block_not_stack hr1run List.mem_cons_self hx hq
    · exact not_isNone_of_isSome hmap hx

/-- The table's address, as the edges into the table's cuts set ghost `93`. -/
theorem σTab_93 {env : Env} : gOf σTab env 93 = addrOf redLabel := by
  show (sv σTab 93).eval env = _
  rw [show sv σTab 93 = .label redLabel from rfl]
  simp only [Sym.eval, addrOf]

/-- **After the accumulators' `free`** (`c1597`): the table brought in, at `c1598`. -/
theorem c1597_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1597 (fun g d ↦ PAcc c (sp1 c) g d) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1598 (P1598 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨cW, cWm⟩ := w1597_ok
  refine At2.walk hp hA w1597 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ ⟨_,
    edge_stepTab (B := c1598) (PB := P1598 c) he hA rfl (fun _ _ ↦ rfl) rfl hm hpc cW e1598b e1598b_cov (by decide) rfl rfl rfl
      rfl rfl σTab_93 fun hk hs hdf ↦ ⟨?_, σTab_93⟩⟩, trivial⟩
  refine (hA.p.keep he hk hs (fun p hp ↦ hp) (mu_walk he hA rfl hm cWm)
    (hdf.trans hA.p.k.df)).congr fun i _ hi ↦ gOf_keep fun q hq ↦ ?_
  simp only [σTab, List.mem_singleton] at hq
  subst hq
  exact fun h ↦ hi h.symm

/-- **From the seam `c1590`**: no worker, the table brought in (`c1598`); else the accumulators'
buffer freed (`c1597`), then the table (`c1597_step`). -/
theorem c1590_step (hp : Placed WitnessProve.code k) (he : Entry c) (hfree : FreeSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1590 (P1590 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1598 (P1598 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨r8, rdi, cW0, cW1⟩ := w1590_ok
  obtain ⟨cWf, cWm⟩ := w1590_mu
  have hP := hA.p
  refine At2.walk hp hA w1590 ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no worker: the accumulators own no block
    have h115 : g 115 = 0 := by
      have h0 := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, beq_iff_eq] at h0
      exact h0
    have hrun : MidRunS c (blk1239 c g) (sp1 c) st.data := by
      have := hP.run
      exact midRunS_sp1.mpr (by simpa only [capBl, h115, ↓reduceIte, List.append_nil] using this)
    refine .done _ ⟨_, edge_stepTab (B := c1598) (PB := P1598 c) he hA rfl (fun _ _ ↦ rfl) rfl hm hpc cW0 e1598a e1598a_cov
      (by decide) rfl rfl rfl rfl rfl σTab_93 fun hk hs hdf ↦ ⟨?_, σTab_93⟩⟩
    refine (PAcc.keep (sp := sp1 c) he ⟨hP.k, hP.ai, hP.acc, hrun⟩ hk hs (fun p hp ↦ hp)
      (mu_walk he hA rfl hm cWm) (hdf.trans hP.k.df)).congr fun i _ hi ↦ gOf_keep fun q hq ↦ ?_
    simp only [σTab, List.mem_singleton] at hq
    subst hq
    exact fun h ↦ hi h.symm
  · -- the accumulators' block, freed
    have h115 : g 115 ≠ 0 := by
      have h0 := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply] at h0
      intro h
      rw [show (c1590.envAt k g st.data).vars 115 = g 115 from rfl, h] at h0
      exact absurd h0 (by decide)
    have hrun : MidRun c ((g 114, 128 * (g 115).toNat) :: blk1239 c g) st.data := by
      have := hP.run
      simp only [capBl, h115, ↓reduceIte] at this
      exact MidRun.perm1 this (List.perm_append_singleton _ _)
    refine (free_stepMu (B := c1597) (PB := fun g d ↦ PAcc c (sp1 c) g d) he hfree hA rfl hP.k.df
      hrun (fun p hp ↦ .inl (regByte he hA ⟨rfl, rfl⟩ hp)) hm hpc cW1 cWf r8
      ((hm.regs .rdi _ rdi).trans rfl) e1597 e1597_cov rfl (by decide) rfl rfl
      fun d hdf hrun' hag hmu ↦ ?_).bind fun _ h ↦ c1597_step hp he h
    have hag' : AgreeBl (blk1239 c g) st.data.dmem d.dmem := .of_forall hag
    exact ⟨hP.k.keep (hag'.of_sub fun b hb ↦ by simp [blk1239, hb]) (by
        rw [show (firstM c).mu = muM c from rfl, muM_length he]; exact hmu) hdf,
      hP.ai.keep hag', hP.acc, hrun'⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove
