module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1State
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Walks
public import ProverX64V3Clmul.Runtime.Common

/-!
# `Witness::prove` from the groups to the `BitFold`s' dispatch: the steps (x86-64)

From the groups built (`c702`) to the dispatch's head (`c746`, `IN_TASK`'s test):

- `c702_step`: no group, to the dangling buffer (`c731`); or `malloc(56 n)` (`c724`); the
  overflow's `handle_error` stops;
- `c724_step`: a null buffer stops (`handle_error`); otherwise, to `c731`;
- `c731_step`: the captures, the `for_each` closure and the job's `data` stored, then
  `__tls_get_addr` on `IN_TASK`'s `tls_index` (`c745`);
- `c745_step`: its result stored at code `72`, to the head (`c746`).

`RunAt.agree_call`: a runtime call from the frame that gives nothing keeps the call's stack above
the callee's.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

public section

variable [Kraken.Labels] {c : Call}

/-- **A runtime call from the frame that gives nothing** keeps the call's stack above the
callee's. -/
theorem RunAt.agree_call (he : Entry c) {lines : Nat → BitVec 64 × Nat} {bl : List Region}
    {sp : LeanVM.Protocol.Compile.Sponge} {σc σ2 : RtState} {d1 d2 : MachineData}
    (hr : RunAt c lines bl sp σc d1)
    (hf : Frame c.rt σc σ2 (scratch d1 c.S) (fun _ ↦ False) d1 d2) :
    ∀ p, scratchRet c.m0 c.n p → ¬scratch d1 c.S p → d2.dmem.get? p = d1.dmem.get? p :=
  fun p hp hns ↦ hf.2.2.2.1 p fun hx ↦ by
    rcases hx with hx | hx | hx | hx
    · rcases hr.frame.2.2.2.2.1 p hx with h | h | h
      · exact he.rt.2.2.2.1 p hp h
      · exact not_isNone_of_isSome (he.stack_mapped hp) h
      · exact (he.oldLine_off h).1 hp
    · exact hns hx
    · exact hx
    · exact not_isNone_of_isSome (hr.stackMapped he hp) hx

theorem mul56_eval {env : Env} {n : Nat} (h : (Sym.var 102).eval env = BitVec.ofNat 64 n) :
    (Sym.bin .mul .W64 (.var 102) (.lit 56)).eval env = BitVec.ofNat 64 (56 * n) := by
  have h' : env.vars 102 = BitVec.ofNat 64 n := h
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [h', show (56#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **From the groups** (`c702`): no group, to the dangling buffer (`c731`); or the buffer's
`malloc` (`c724`); the overflow stops. -/
theorem c702_step (hp : Placed WitnessProve.code k) (he : Entry c) (hmal : MallocSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c702 (P702 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (∃ g', At2 k c.m0 2008 (Out c) NoH c724 (P724 c) g' st' (rtRel (RelC c))) ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c731 (P731 c) g' st' (rtRel (RelC c))) st := by
  have hP := hA.p
  obtain ⟨wm0, wl0, r1, rdi1, wl1, wm1, r2⟩ := w702_ok
  let env := c702.envAt k g st.data
  have hb0 := region0 hA (A := c702) rfl
  have h102 : (Sym.var 102).eval env = BitVec.ofNat 64 (nG c) := hP.groupsLen.1
  have hn64 : nG c < 2 ^ 64 := lt_of_le_of_lt hP.groupsLen.2 (g 100).isLt
  -- `n ≤ isize::MAX / 56`, the overflow test.
  have hbound : ∀ {b : Bool},
      ((SBool.cmp .ult .W64 (.var 102) (.lit 164703072086692425)).or
        (SBool.cmp .eq .W64 (.var 102) (.lit 164703072086692425))).eval env = b →
      b = decide (nG c ≤ 164703072086692425) := fun h ↦ by
    rw [← h, le_cond h102 hn64 (by norm_num)]
  refine At2.walk hp hA w702 ⟨trivial, rfl, trivial, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
  · -- no group: the dangling buffer `8`, capacity `0`
    rintro st' ⟨hm, hc, hpc⟩
    have hb := hbound hc.2.1
    have hz := hc.1
    simp only at hz
    rw [zero_cond (mul56_eval h102) (by simp at hb; omega)] at hz
    simp only [decide_eq_true_eq] at hz
    have hn0 : nG c = 0 := by omega
    refine .done _ (.inr (.inr ⟨_, edge_step (B := c731) he hA rfl hm hpc wl0 e731z e731z_cov
      (by decide) rfl (by decide) rfl rfl fun hk _ hdf ↦ ?_⟩))
    have hs0 := hm.sameOutside_within hA.wf wm0
    set g' := gOf σ731z env
    have e : ∀ i < 107, g' i = g i := fun i hi ↦ gOf_keep fun q hq ↦ by
      simp only [σ731z, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> dsimp <;> omega
    have hbl : blk731 c g' = blk702 c g := by
      rw [blk731, blk702_congr e, bufBl, show g' 107 = 0 from rfl]
      simp [capBl]
    exact ⟨(hP.write he hk hs0 (fun p ↦ limMu_stack he hb0) (agree_muWalk he hb0 hs0)
        (hdf.trans hP.k.df)).congr e,
      hbl ▸ hP.run.write he hk hs0 (fun p ↦ limMu_stack he hb0),
      by rw [hn0]; rfl, by rw [show g' 108 = BitVec.ofNat 64 8 from rfl, hn0]; norm_num⟩
  · -- the buffer's `malloc(56 n)`
    rintro st1 ⟨hm, hc, hpc⟩
    have hb := hbound hc.2.1
    have hz := hc.1
    simp only at hz
    rw [zero_cond (mul56_eval h102) (by simp at hb; omega)] at hz
    simp only [decide_eq_false_iff_not] at hz
    simp at hb
    have hrdi : (reg st1.data .rdi).toNat = 56 * nG c := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rdi1, mul56_eval h102, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ r1]
      show env.base 0 + BitVec.ofInt 64 8 = _
      rw [Env.base_eq hb0]
      exact sub_add_8 _
    have hs1 := hm.sameOutside_within hA.wf wm1
    refine (malloc_step (B := c724) he hmal hA rfl ⟨rfl, rfl⟩ (hP.k.pv hP.run) segBl_blk702 hm hpc
      wl1 r1 e724 e724_cov rfl (by decide) rfl rfl (by decide) (by rw [hrdi]; omega)
      fun d hdf hagB hagS hres ↦ ?_).mono fun _ h ↦ .inr (.inl ⟨_, h⟩)
    rw [hrdi] at hres
    set g' := gC [] [(.rax, 108)] [] env d
    have e : ∀ i < 107, g' i = g i := fun i hi ↦
      gC_keep (fun _ h ↦ by cases h) (fun q hq ↦ by
        simp only [List.mem_singleton] at hq; subst hq; dsimp; omega) fun _ h ↦ by cases h
    have hrun : MidRun c (blk702 c g) d := by
      rcases hres with ⟨-, hpv⟩ | ⟨-, -, hpv⟩
      · exact hpv.midRun
      · exact hpv.midRun.sublist (List.sublist_cons_self _ _)
    refine ⟨(hP.keep (fun b hb i hi ↦ hagB b hb i hi)
        ((agree_muWalk he hb0 hs1).trans (mu_call he hr1 hagS)) hdf hrun).congr e,
      by omega, ?_⟩
    rcases hres with ⟨h0, -⟩ | ⟨hne, -, hpv⟩
    · exact .inl h0
    · exact .inr ⟨hne, by rw [blk702_congr e]; exact hpv.midRun⟩
  · -- the overflow: `handle_error`
    rintro st' ⟨hm, -, hpc⟩
    exact (stop_leaf hp hA rfl hm r2 (by decide) hpc).mono fun _ h ↦ .inl h

/-- **From the buffer's `malloc`** (`c724`): null stops; otherwise to `c731`, the buffer a block of
the run. -/
theorem c724_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c724 (P724 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c731 (P731 c) g' st' (rtRel (RelC c))) st := by
  have hP := hA.p
  obtain ⟨r0, wm1, wl1⟩ := w724_ok
  let env := c724.envAt k g st.data
  have hb0 := region0 hA (A := c724) rfl
  have hn64 : nG c < 2 ^ 64 := lt_of_le_of_lt hP.p.groupsLen.2 (g 100).isLt
  refine At2.walk hp hA w724 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r0 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hne : g 108 ≠ 0 := by
    have h0 := hc.1
    simp only at h0
    rw [zero_cond (x := .var 108) (a := (g 108).toNat)
      (by show g 108 = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) (g 108).isLt] at h0
    simp only [decide_eq_false_iff_not] at h0
    exact fun h ↦ h0 (by rw [h]; rfl)
  obtain ⟨-, hrun⟩ := hP.res.resolve_left hne
  refine .done _ (.inr ⟨_, edge_step (B := c731) he hA rfl hm hpc wl1 e731 e731_cov (by decide) rfl
    (by decide) rfl rfl fun hk _ hdf ↦ ?_⟩)
  have hs0 := hm.sameOutside_within hA.wf wm1
  set g' := gOf σ731 env
  have e : ∀ i < 107, g' i = g i := fun i hi ↦ gOf_keep fun q hq ↦ by
    simp only [σ731, List.mem_singleton] at hq; subst hq; dsimp; omega
  have e108 : g' 108 = g 108 := gOf_keep fun q hq ↦ by
    simp only [σ731, List.mem_singleton] at hq; subst hq; decide
  have h107 : g' 107 = BitVec.ofNat 64 (nG c) := hP.p.groupsLen.1
  have hcap : BitVec.ofNat 64 (nG c) ≠ 0 := fun h ↦ hP.ne (by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at this
    exact this)
  have hbl : blk731 c g' = blk702 c g ++ [(g 108, 56 * nG c)] := by
    rw [blk731, blk702_congr e, bufBl, e108, h107]
    simp only [capBl, hcap, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hnw : (g 108).toNat + 56 * nG c ≤ 2 ^ 64 := by
    obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hrun
    have := (hr.frame.2.2.1.2.2 _ (hr.blocks _ List.mem_cons_self).1).2.1
    unfold NoWrap at this
    exact this
  exact ⟨(hP.p.write he hk hs0 (fun p ↦ limMu_stack he hb0) (agree_muWalk he hb0 hs0)
      (hdf.trans hP.p.k.df)).congr e,
    hbl ▸ (hrun.write he hk hs0 (fun p ↦ limMu_stack he hb0)).perm1
      (List.perm_append_singleton _ _).symm,
    h107, by rw [e108]; exact hnw⟩

/-- **The captures stored and `__tls_get_addr`** on `IN_TASK`'s `tls_index` (`c731` to `c745`):
its result the thread's block plus the index's offset. -/
theorem c731_step (hp : Placed WitnessProve.code k) (he : Entry c)
    (htls : TlsGetAddrSpec c.rt c.S c.X.tb) (hplt : PltJmp "__tls_get_addr")
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c731 (P731 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (Out c) NoH c745 (P745 c) g' st' (rtRel (RelC c))) st := by
  have hP := hA.p
  obtain ⟨r1, rdi1, wl1, wm1⟩ := w731_ok
  let env := c731.envAt k g st.data
  have hb0 := region0 hA (A := c731) rfl
  refine At2.walk hp hA w731 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ r1]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    exact sub_add_8 _
  have hs1 := hm.sameOutside_within hA.wf wl1
  have hsm := hm.sameOutside_within hA.wf wm1
  have hrun1 := hP.run.write he hk1 hs1 fun p ↦ lim0_stack he hb0
  have hag1 := hP.run.agree_stack he hs1 fun p ↦ lim0_stack he hb0
  obtain ⟨⟨lines, σc, hr⟩, hpos, hdj⟩ := hrun1
  have hpre : RtPre c.rt c.S σc st1.data := hr.rtPre he hr1
  have hrdi : reg st1.data .rdi = addrOf ProverAsm.Runtime.inTaskTlsIndexLabel :=
    hm.regs .rdi _ rdi1
  have hidx := hr.disp.tlsIdx
  have hdf1 : st1.data.df = false := hm.df.trans hP.p.k.df
  refine (At2.call hA hm hpc (ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt σc)
    ⟨hpre, by rw [hrdi]; exact hidx.2.1, by rw [hrdi]; exact hidx.2.2, hdf1⟩ rfl (σ := [])
    (res := [(.rax, 113)]) (resM := []) (p := 8) (lim := lim0) (clim := [cstk]) (cp := [])
    (Rc := RcOf c env) e745 fun st2 hq ↦ ?_).mono fun _ h ↦ ⟨_, h⟩
  obtain ⟨⟨σ2, hpost, hlive, hrax, -⟩, hdf2⟩ := hq
  set g' := gC [] [(.rax, 113)] [] env st2.data
  have e : ∀ i < 113, g' i = g i := fun i hi ↦
    gC_keep (fun _ h ↦ by cases h) (fun q hq ↦ by
      simp only [List.mem_singleton] at hq; subst hq; dsimp; omega) fun _ h ↦ by cases h
  have hg113 : g' 113 = reg st2.data .rax := by simp [g', gC]
  have hf := Frame.of_post hpost
  have hrun2 : RunAt c lines (blk731 c g) (sp1 c) σ2 st2.data :=
    hr.call he hf (fun p hp ↦ .inl (he.scratch_call hr1 hp)) (fun _ h ↦ h.elim)
      (fun b hb ↦ .inl (hlive ▸ hb)) (fun b hb ↦ .inl (hlive ▸ hb))
      (fun b hb ↦ ⟨hlive ▸ (hr.blocks b hb).1, fun p hp ↦ ⟨(hr.blocks b hb).2 p hp, hr.blOff b hb p hp⟩⟩)
      (hr.ps_call he hf (fun p hp hps ↦ (he.psBytes_off hps).1 (he.scratch_call hr1 hp))
        (fun _ h ↦ h.elim) fun b hb ↦ hlive ▸ hr.psLive he b hb)
  have hag2 : AgreeBl (blk731 c g) st1.data.dmem st2.data.dmem :=
    hr.agree_frame hf fun b hb p hp ↦
      ⟨fun hx ↦ he.block_not_stack hr hb hp (he.scratch_call hr1 hx), id⟩
  have hmu := (agree_muWalk he hb0 hsm).trans (mu_call he hr1 (hr.agree_call he hf))
  refine ⟨callEff_rt he hA rfl hr hr1 (List.mem_singleton_self _) (Wx := fun _ ↦ False)
      (fun _ h ↦ h.elim) (fun p hp ↦ .inl (regByte he hA ⟨rfl, rfl⟩ hp)) hpost.1.2
      hpost.2.2.2.1 hpost.1.1 _ _,
    fun q hq ↦ (by cases hq), fresh2_none (by decide), fun q hq ↦ (by cases hq),
    fun q hq ↦ ?_, fun a h ↦ (covered_cov (gC_gok [] [(.rax, 113)] [] env st2.data) e745_cov
      (H' := NoH g') (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h), ?_⟩
  · rw [show c745.bounds = [alignFact 0 16] from rfl, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (c745.regions g')[0]? = _
    rw [Cut.regions_get]
    show some (g' 17, 2016) = _
    rw [e 17 (by decide), hA.fixed.base_eq]
  · refine ⟨(hP.keep ((hag1.trans hag2).of_sub fun _ hb ↦ List.mem_append_left _ hb)
      hmu hdf2 ⟨⟨lines, σ2, hrun2⟩, hpos, hdj⟩).congr fun i hi ↦ e i (by omega), ?_⟩
    rw [hg113, hrax, hrdi, hidx.1.2]

/-- **`__tls_get_addr`'s result stored** (`c745` to the head, `c746`): ghost `112` `IN_TASK`'s
address. -/
theorem c745_step (he : Entry c) (hp : Placed WitnessProve.code k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c745 (P745 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (Out c) NoH c746 (P746 c) g' st' (rtRel (RelC c))) st := by
  have hP := hA.p
  let env := c745.envAt k g st.data
  have hb0 := region0 hA (A := c745) rfl
  refine At2.walk hp hA w745 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine .done _ ⟨_, edge_step (B := c746) he hA rfl hm hpc w745_ok.2 e746 e746_cov (by decide) rfl
    (by decide) rfl rfl fun hk _ hdf ↦ ?_⟩
  have hs0 := hm.sameOutside_within hA.wf w745_ok.1
  set g' := gOf σ746 env
  have e : ∀ i < 112, g' i = g i := fun i hi ↦ gOf_keep fun q hq ↦ by
    simp only [σ746, List.mem_singleton] at hq; subst hq; dsimp; omega
  have e113 : g' 113 = g 113 := gOf_keep fun q hq ↦ by
    simp only [σ746, List.mem_singleton] at hq; subst hq; decide
  have h112 : g' 112 = g 113 + addrOf ProverAsm.Runtime.inTaskDtpoffLabel := by
    show (Sym.bin .add .W64 (.var 113) (.label _)).eval env = _
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rfl
  refine ⟨⟨(hP.p.write he hk hs0 (fun p ↦ limMu_stack he hb0) (agree_muWalk he hb0 hs0)
      (hdf.trans hP.p.p.k.df)).congr fun i hi ↦ e i (by omega), e113.trans hP.tb⟩, ?_⟩
  rw [h112, hP.tb]
  rfl

end

end ProverX64V3Clmul.KeccakGkr.Prove
