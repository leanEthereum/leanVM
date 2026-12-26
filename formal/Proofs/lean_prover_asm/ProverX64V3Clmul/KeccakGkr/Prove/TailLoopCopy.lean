module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailLoopFree
public import ProverX64V3Clmul.KeccakGkr.Prove.WalksLoop

/-!
# `Witness::prove`'s layer loop: the result moved into the claim (x86-64)

Once the old claim's blocks are freed the loop counts the step (R15) and copies `prove_layer`'s
result (code offset `576`) into the claim (`1032`) by `memcpy` of its 456 bytes: `loop_copy`, from
`LoopB` with no old block left to `LoopA` at `c1990`, the claim's words read back (`resMC`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)

public section

/-- A word `WordAt` states is the word `word` reads. -/
theorem word_of_wordAt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) :
    word d a = BitVec.ofNat 64 v := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) =
      some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := fun i hi ↦ by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h.1 i hi)
    rw [hy]
    rfl
  unfold word
  rw [NativeRustcX64.Sym.loadInt_of_get? d a 8 _ hget, Option.getD_some,
    NativeRustcX64.Sym.ofBytes_natCast, BitVec.ofInt_natCast,
    ← ProverAsm.Runtime.LibcWitness.wordOf_eq_ofBytes, h.2]

/-- The bytes `memcpy` wrote: the source's. -/
theorem get_of_bytesOf {d d0 : DataMem} {a s : BitVec 64} {n : Nat}
    (h : BytesAt d a (NativeRustcX64.bytesOf d0 s n)) (hs : Mapped d0 s n) {i : Nat} (hi : i < n) :
    d.get? (a + BitVec.ofNat 64 i) = d0.get? (s + BitVec.ofNat 64 i) := by
  rw [h i (by simpa [NativeRustcX64.bytesOf] using hi)]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hs i hi)
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, hy, Option.getD_some]

variable [Host] {k : Nat} {c : Call}
  {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
    LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}

/-- A byte of a piece of the frame's region is in the range of `lim` that holds the piece. -/
theorem inLim_of_fa (he : Entry c) {env : Env} (h0 : env.regions[0]? = some (c.base, 2016))
    {o n : Nat} (hon : o + n ≤ 2016) {lim : List (Nat × Nat × Nat)} (hq : (0, o, o + n) ∈ lim)
    {p : BitVec 64} (hp : InRange (fa c o) n p) : InLim env lim p := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
  refine ⟨_, hq, c.base, 2016, h0, ?_, ?_⟩ <;>
    simp only [fa] <;> rw [add_add_ofNat, toNat_add_ofNat _ _ (by omega)] <;> omega

/-- The frame's region's byte `o`, as a mapped byte of the leaf. -/
theorem fa_mapped (he : Entry c) {d : DataMem} (hk : KeptRel (rtRel (RelC c)) c.m0.dmem d) {o n : Nat}
    (hon : o + n ≤ 2016) : Mapped d (fa c o) n := fun i hi ↦ by
  rw [add_add_ofNat]
  exact hk.getRt (he.stack_not_rel (he.frame_stack (by omega))) (he.stack_mapped (he.frame_stack (by omega)))

/-- **The result moved into the claim**: from a loop cut `A` with no old block left, its leaf
calling `memcpy(claim, result, 456)` with the step counted, writing only the return address, to
`c1990`. -/
theorem loop_copy (he : Entry c) (hmc : MemcpySpec c.S) {A : Cut2} (hAc : DropCut A)
    {ob : (Nat → BitVec 64) → List Region} {g : Nat → BitVec 64} {st : MachineState}
    (hob : ob g = []) (hA : At2 k c.m0 2008 (OutT c) NoH A (LoopB c pl ob) g st (rtRel (RelC c)))
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" c1990.i))
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (hrdi : S.reg .rdi = some (.ptr 0 1048))
    (hrsi : S.reg .rsi = some (.ptr 0 592)) (hrdx : S.reg .rdx = some (.lit 456))
    (hr15 : S.reg .r15 = some (.bin .add .W64 (.var 76) (.lit 1)))
    (hww : writesWithin S limRet = true)
    (hok : callOk2 (σstep S) [] resMC A c1990 8 S lim0 climMC [] = true)
    (hcov : (A.dirty ++ lim0 ++ climMC).all (covered (σstep S) (exOf [] resMC) A c1990) = true) :
    Eventually (step1 Host.exe)
      (fun st2 ↦ ∃ g', (g' 76).toNat = (g 76).toNat + 1 ∧
        At2 k c.m0 2008 (OutT c) NoH c1990 (LoopA c pl) g' st2 (rtRel (RelC c))) st1 := by
  obtain ⟨hdf, h30, h31, hlt, cl, pb, wb, a, lines, pv, σc, sp, pf, hrun, hpos, hdisj, hcl, hsc,
    hmv, hwh⟩ := hA.p
  rw [hob, List.nil_append] at hrun hpos hdisj
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hbase : c.base.toNat + 2016 ≤ 2 ^ 64 := by omega
  let env := A.envAt k g st.data
  have hb0' := drop_region0 (k := k) hAc hA.fixed.base_eq st.data
  have hs1 := hm.sameOutside_within hA.wf hww
  have hk1 := hm.kept_ro hA.wf
  have hrun1 := hrun.stackWrite he hk1 hs1 fun p hp ↦ inLim_stack he hb0' (fun q hq ↦ by
    simp only [limRet, List.mem_singleton] at hq; subst hq; exact ⟨rfl, by norm_num⟩) hp
  have hk01 : KeptRel (rtRel (RelC c)) c.m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hr1 := drop_rsp hAc hA hm hrsp
  have hpre := hrun1.rtPre he hr1
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  have hkeep1 : ∀ p, FrameP c p ∨ InRegions (claimBlocks pb wb ++ loopRest g a) p →
      st1.data.dmem.get? p = st.data.dmem.get? p :=
    fun p hp ↦ keep_ret he hAc hA hm hww (fun q hq ↦ (hrun.blocks q hq).2) hp
  -- The arguments.
  have hdst : reg st1.data .rdi = fa c 1048 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]; exact eval_ptr hb0' 1048
  have hsrc : reg st1.data .rsi = fa c 592 := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsi]; exact eval_ptr hb0' 592
  have hn456 : (reg st1.data .rdx).toNat = 456 := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [hm.regs .rdx _ hrdx]; rfl
  have hrsp8 : rspOf st1.data = fa c 8 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]; exact eval_ptr hb0' 8
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data c.S ∧ st1.data.df = false := by
    refine ⟨⟨⟨Nat.zero_le _, by rw [hrsp8, toNat_add_ofNat _ _ (by omega)]; omega, ?_⟩, ?_, ?_,
      ?_, ?_, ?_, ?_⟩, hpre.1, hdf1⟩
    · rw [hrsp8, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
      exact fa_mapped he hk01 (by norm_num)
    · rw [hdst, hn456]; exact fa_mapped he hk01 (by norm_num)
    · rw [hsrc, hn456]; exact fa_mapped he hk01 (by norm_num)
    · rw [hdst, hn456]; show _ ≤ _; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hsrc, hn456]; show _ ≤ _; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hdst, hsrc, hn456]; exact apart_symm (fa_apart hbase (by norm_num) (by norm_num))
    · rw [hdst, hn456, hrsp8]; exact apart_symm (fa_apart hbase (by norm_num) (by norm_num))
  have hd := depth_facts he
  have h76all : ∀ d2 : MachineData,
      (gC (σstep S) [] resMC env d2 76).toNat = (g 76).toNat + 1 := fun d2 ↦ by
    have h76 : gC (σstep S) [] resMC env d2 76 = g 76 + 1 := by
      show (sv (σstep S) 76).eval env = _
      simp only [sv, σstep, List.lookup, regOf, hr15]
      rfl
    rw [h76, BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl]; omega
  refine (At2.call hA hm hpc hmc hPc rfl (σ := σstep S) (res := []) (resM := resMC) (p := 8)
    (lim := lim0) (clim := climMC) (cp := []) (Rc := RcOfT c env) hok fun st2 hq ↦ ?_).mono
    fun st2 h ↦ ⟨_, h76all st2.data, h⟩
  obtain ⟨⟨⟨dm, ⟨-, hbytes, hso, hsaved⟩, hsc2⟩, hkept⟩, hdf2⟩ := hq
  simp only [hdst, hsrc, hn456] at hbytes hso
  have hsame : SameOutside st1.data.dmem st2.data.dmem
      (fun p ↦ InRange (fa c 1048) 456 p ∨ scratch st1.data c.S p) :=
    fun p hp ↦ (hsc2 p fun h ↦ hp (.inr h)).trans (hso p fun h ↦ hp (.inl h))
  -- The run across the copy: a write on the stack.
  have hrun2 := hrun1.stackWrite he hkept hsame fun p hp ↦ hp.elim
    (fun h ↦ (frameP_bytes he (frameP_of (by norm_num) (by norm_num) h)).1) (he.scratch_call hr1)
  -- The bytes kept: the frame's pieces but the claim's, the run's blocks.
  have hso2 : SameOutside st1.data.dmem st2.data.dmem (fun p ↦ σc.own p ∨ scratch st1.data c.S p ∨
      InRange (fa c 1048) 456 p ∨ (st1.data.dmem.get? p).isNone) :=
    fun p hp ↦ hsame p fun h ↦ hp (h.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inl h))
  have hbd : ∀ p, InRegions (claimBlocks pb wb ++ loopRest g a) p → ¬InRange (fa c 1048) 456 p :=
    fun p ⟨b, hb, hin⟩ hd ↦ he.prov_off ((hrun.blocks b hb).2 p hin)
      (frameP_bytes he (frameP_of (by norm_num) (by norm_num) hd)).1
  have hkeep2 : ∀ p, FrameP c p ∨ InRegions (claimBlocks pb wb ++ loopRest g a) p →
      ¬InRange (fa c 1048) 456 p → st2.data.dmem.get? p = st.data.dmem.get? p :=
    fun p hp hnd ↦ (hrun1.callKeep he hr1 hso2 hp hnd).trans (hkeep1 p hp)
  have hnd : ∀ o n, 16 ≤ o → o + n ≤ 1048 → ∀ p, InRange (fa c o) n p →
      FrameP c p ∧ ¬InRange (fa c 1048) 456 p := fun o n ho hon p hp ↦
    ⟨frameP_of ho (by omega) hp, ProverX64V3Clmul.Runtime.not_inRange_of_apart (apart_symm (fa_apart hbase hon (by norm_num)))
      (by show _ ≤ _; rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by show _ ≤ _; rw [toNat_add_ofNat _ _ (by omega)]; omega) hp⟩
  have hns : ∀ i < 456, ¬scratch st1.data c.S (fa c 1048 + BitVec.ofNat 64 i) := fun i hi h ↦ by
    have hrd : (rspOf st1.data).toNat = c.base.toNat + 8 := by
      rw [hrsp8, toNat_add_ofNat _ _ (by omega)]
    rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega), add_add_ofNat,
      toNat_add_ofNat _ _ (by omega)] at h
    omega
  -- The claim, copied.
  have hcl1 := claimAt_held (F := FrameP c) hcl (fun p hp ↦ frameP_of (by norm_num) (by norm_num) hp)
    (fun b hb ↦ List.mem_append_left _ hb) hkeep1
  have hal : (fa c 1048).toNat % 8 = 0 := by
    have := he.rsp16
    rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hcl2 : ClaimAt (ClaimR (fa c 1048) pb wb) st2.data.dmem (fa c 1048) pb wb cl :=
    claimAt_reloc hcl1 hal (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (fun i hi ↦ (hsc2 _ (hns i hi)).trans
        (get_of_bytesOf hbytes (fa_mapped he hk01 (by norm_num)) hi))
      fun p hp ↦ hrun1.callKeep he hr1 hso2 (.inr (by
        obtain ⟨b, hb, hin⟩ := hp; exact ⟨b, List.mem_append_left _ hb, hin⟩))
        (hbd p (by obtain ⟨b, hb, hin⟩ := hp; exact ⟨b, List.mem_append_left _ hb, hin⟩))
  -- The ghosts after the copy.
  let g' := gC (σstep S) [] resMC env st2.data
  have hb0 : env.base 0 = c.base := Env.base_eq hb0'
  have hw : ∀ o v x, fa c o = x → WordAt st2.data.dmem x 8 v → word st2.data.dmem
      (env.base 0 + BitVec.ofNat 64 o) = BitVec.ofNat 64 v := fun o v x hx h ↦ by
    rw [hb0, show c.base + BitVec.ofNat 64 o = x from hx]; exact word_of_wordAt h
  have hlt64 : ∀ {d : DataMem} {x : BitVec 64} {v : Nat}, WordAt d x 8 v → v < 2 ^ 64 :=
    fun h ↦ h.2 ▸ ProverAsm.Runtime.LibcWitness.wordOf_lt _ _
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hcl2
  have hpb : lastPb g' = pb := by
    have e0 : g' 70 = BitVec.ofNat 64 pb.2 := hw 1048 _ _ rfl c2
    have e1 : g' 71 = BitVec.ofNat 64 pb.1.toNat := hw 1056 _ _
      (by simp only [fa, add_add_ofNat, Nat.reduceAdd]) c3
    show (g' 71, (g' 70).toNat) = pb
    rw [e0, e1, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (hlt64 c2)]
  have hwb : lastWb g' = wb := by
    have e0 : g' 72 = BitVec.ofNat 64 wb.2 := hw 1072 _ _
      (by simp only [fa, ProverAsm.Statement.at', add_add_ofNat, Nat.reduceAdd]) c5
    have e1 : g' 73 = BitVec.ofNat 64 wb.1.toNat := hw 1080 _ _
      (by simp only [fa, ProverAsm.Statement.at', add_add_ofNat, Nat.reduceAdd]) c6
    show (g' 73, (g' 72).toNat) = wb
    rw [e0, e1, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (hlt64 c5)]
  have hrest : loopRest g' a = loopRest g a := rfl
  have h76n : (g' 76).toNat = (g 76).toNat + 1 := h76all st2.data
  have hcl2 : ClaimAt (ClaimR (fa c 1048) pb wb) st2.data.dmem (fa c 1048) pb wb cl :=
    ⟨c1, c2, c3, c4, c5, c6, c7⟩
  -- The scratch and `open`'s moved arguments, kept.
  have hkeepF : ∀ p, (FrameP c p ∧ ¬InRange (fa c 1048) 456 p) ∨
      InRegions (claimBlocks pb wb ++ loopRest g a) p → st2.data.dmem.get? p = st.data.dmem.get? p :=
    fun p hp ↦ hp.elim (fun h ↦ hkeep2 p (.inl h.1) h.2) fun h ↦ hkeep2 p (.inr h) (hbd p h)
  have hsc2 := scratchAt_held hsc fun p hp ↦
    hkeepF p (.inl (hnd 256 48 (by norm_num) (by norm_num) p hp))
  have hmv2 := movedAt_held (F := fun p ↦ FrameP c p ∧ ¬InRange (fa c 1048) 456 p) hmv
    (hnd 512 24 (by norm_num) (by norm_num)) (hnd 360 72 (by norm_num) (by norm_num))
    (fun b hb ↦ by simp [loopRest, hb]) hkeepF
  have hBc : DropCut c1990 := dropCut_tbase _ _ _ _
  have hg17 : g' 17 = g 17 := rfl
  refine ⟨callEffT he hA hAc.born hAc.entry hrun1 hr1 (clim := climMC) List.mem_cons_self
      (Wx := InRange (fa c 1048) 456)
      (fun p h ↦ .inl (inLim_of_fa he hb0' (by norm_num) (by simp [climMC]) h))
      (Gr := fun _ ↦ False) (fun p _ h ↦ hkept p h)
      (fun p hp ↦ hsame p fun h ↦ hp (h.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inl h)))
      hsaved.1 _ _,
    fun q hq ↦ (by cases hq), fresh2_none (by rw [hBc.entry.rs]; exact Nat.le_refl _),
    fun q hq ↦ (by rw [hBc.aliases] at hq; cases hq), fun q hq ↦ ?_,
    fun a h ↦ (covered_cov (gC_gok (σstep S) [] resMC env st2.data) hcov (H' := NoH _)
      (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h),
    hdf2, h30, h31, by rw [h76n]; omega, cl, a, lines, pv, σc, sp, pf, ?_, ?_, ?_, ?_, hsc2, hmv2,
    by rw [h76n]; exact hwh⟩
  · rw [hBc.bounds, List.mem_singleton] at hq
    subst hq
    exact align0 he (drop_region0 hBc (hg17.trans hA.fixed.base_eq) st2.data)
  · rw [hpb, hwb, hrest]; exact hrun2
  · rw [hpb, hwb, hrest]; exact hpos
  · rw [hpb, hwb, hrest]; exact hdisj
  · rw [hpb, hwb]; exact hcl2


end

end ProverX64V3Clmul.KeccakGkr.Prove
