module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailLoopCopy
public import ProverX64V3Clmul.KeccakGkr.Prove.WalksLoopRegs

/-!
# `Witness::prove`'s layer loop: the test and the scratch's drops (x86-64)

At `c1990` the loop tests the step against `depth`: back to the head (`LoopH`, the step below
`depth`), or out of the loop, where it frees the scratch's table (`c2017`) and pads (`c2020`).
`LoopX rest`: after the loop, the scratch's blocks `rest` still to free, the model's script left
to run `open`'s.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)

@[expose] public section

variable [Kraken.Labels]

/-- The scratch's table's and pads' blocks. -/
def tbBl (g : Nat → BitVec 64) : Region := (g 78, 8 * (g 77).toNat)
def pdBl (g : Nat → BitVec 64) : Region := (g 80, 8 * (g 79).toNat)

/-- **The loop's head** (`c1992`): `LoopA`, the step below `depth`. -/
def LoopH (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LoopA c pl g d ∧ (g 76).toNat < c.w.shape.depth

/-- **After the loop** (`c2017`, `c2020`), the scratch's blocks `rest g` still to free. -/
structure LoopX (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (rest : (Nat → BitVec 64) → List Region) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  g30 : g 30 = BitVec.ofNat 64 c.w.shape.depth
  g31 : g 31 = BitVec.ofNat 64 c.w.shape.nLog
  res : ∃ (cl : LeanVM.Protocol.Verifier.KeccakClaim) (a : OpenMoved)
    (lines : Nat → BitVec 64 × Nat) (pv : VecHdr) (σc : RtState) (sp : Sponge) (pf : List UInt8),
    RunT c lines (rest g ++ (a.taken ++ dropBl g)) sp pf pv σc d ∧
    (∀ b ∈ rest g ++ (a.taken ++ dropBl g), 0 < b.2) ∧
    (rest g ++ (a.taken ++ dropBl g)).Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) ∧
    ClaimAt (ClaimR (fa c 1048) (lastPb g) (lastWb g)) d.dmem (fa c 1048) (lastPb g) (lastWb g)
      cl ∧
    MovedAt c a 512 360 d.dmem ∧
    ∀ (o : ProverAsm.Model.KeccakGkr.Opening) (sp' : Sponge) (pf' : List UInt8),
      drive (ProverAsm.Model.KeccakGkr.«open» (shM c) c.committed cl a.eq a.ai) sp pf =
        some (o, sp', pf') →
      drive (c.w.prove pl c.committed c.output) c.sp c.pf = some (o, sp', pf')

end

public section

variable [Kraken.Labels] {c : Call}
  {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
    LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}

/-- **Out of the loop**: the step `depth`, the claim the last; the scratch's two blocks to free. -/
theorem LoopA.exit {g : Nat → BitVec 64} {d : MachineData} (h : LoopA c pl g d)
    (hd : (g 76).toNat = c.w.shape.depth) : LoopX c pl (fun g ↦ [tbBl g, pdBl g]) g d := by
  obtain ⟨hdf, h30, h31, -, cl, a, lines, pv, σc, sp, pf, hrun, hpos, hdisj, hcl, -, hmv,
    hwh⟩ := h
  have hp : (claimBlocks (lastPb g) (lastWb g) ++ loopRest g a).Perm
      ([tbBl g, pdBl g] ++ (a.taken ++ dropBl g)) := by
    rw [← claim_dropBl]
    simp only [loopRest, scratchBlocks, tbOf, pdOf, tbBl, pdBl]
    refine List.perm_iff_count.mpr fun x ↦ ?_
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  refine ⟨hdf, h30, h31, cl, a, lines, pv, σc, sp, pf,
    hrun.sub fun b hb ↦ hp.symm.mem_iff.mp hb, fun b hb ↦ hpos b (hp.symm.mem_iff.mp hb),
    (hp.pairwise_iff fun h ↦ apart_symm h).mp hdisj, hcl, hmv, fun o sp' pf' ho ↦ ?_⟩
  rw [hd] at hwh
  exact Cont.done hwh _ ho

theorem cond_and0 {env : Env} {j : Nat}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env = true) :
    env.vars j = 0 := by
  simpa [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64] using h

theorem cond_varEq {env : Env} {i j : Nat}
    (h : (SBool.cmp .eq .W64 (.var i) (.var j)).eval env = true) : env.vars i = env.vars j := by
  simpa [SBool.eval, CmpOp.apply, Sym.eval, low_W64] using h

theorem cond_varNe {env : Env} {i j : Nat}
    (h : (SBool.cmp .eq .W64 (.var i) (.var j)).eval env = false) : env.vars i ≠ env.vars j := by
  simpa [SBool.eval, CmpOp.apply, Sym.eval, low_W64] using h

end

public section

variable [Host] {k : Nat} {c : Call}
  {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
    LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}

/-- **A `free` of the scratch's first block** `b` after the loop, from `A`, its leaf calling `free`
on `b`, writing only the return address, RSP `8` below the frame's region, to `B`. -/
theorem x_free (he : Entry c) (hfree : FreeSpec c.rt c.S) {A B : Cut2} (hAc : DropCut A)
    (hBc : DropCut B) {ob obR : (Nat → BitVec 64) → List Region} {g : Nat → BitVec 64}
    {st : MachineState} {b : Region} (hob : ob g = b :: obR g)
    (hA : At2 k c.m0 2008 (OutT c) NoH A (LoopX c pl ob) g st (rtRel (RelC c)))
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" i)) (hi : B.i = i)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (hrdi : st1.data.regs.get64 .rdi = b.1)
    (hww : writesWithin S limRet = true)
    (hok : callOk2 [] [] [] A B 8 S lim0 [cstk] [] = true)
    (hcov : (A.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) A B) = true) :
    Eventually (step1 Host.exe)
      (fun st2 ↦ At2 k c.m0 2008 (OutT c) NoH B (LoopX c pl obR) g st2 (rtRel (RelC c))) st1 := by
  obtain ⟨hdf, h30, h31, cl, a, lines, pv, σc, sp, pf, hrun, hpos, hdisj, hcl, hmv, hwh⟩ := hA.p
  rw [hob, List.cons_append] at hrun hpos hdisj
  let env := A.envAt k g st.data
  have hb0' := drop_region0 (k := k) hAc hA.fixed.base_eq st.data
  have hs1 := hm.sameOutside_within hA.wf hww
  have hk1 := hm.kept_ro hA.wf
  have hrun1 := hrun.stackWrite he hk1 hs1 fun p hp ↦ inLim_stack he hb0' (fun q hq ↦ by
    simp only [limRet, List.mem_singleton] at hq; subst hq; exact ⟨rfl, by norm_num⟩) hp
  have hr1 := drop_rsp hAc hA hm hrsp
  have hpre := hrun1.rtPre he hr1
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  have hbl := hrun1.blocks b List.mem_cons_self
  have hlive : (reg st1.data .rdi, b.2) ∈ σc.live := by
    show (st1.data.regs.get64 .rdi, b.2) ∈ _
    rw [hrdi]; exact hbl.1
  obtain ⟨hbm, hbw, hb0, -⟩ := hpre.2.2.1.2.2 _ hlive
  refine (At2.call hA hm hpc (hfree σc b.2) ⟨⟨hpre, .inr ⟨hlive, hbm, hbw, by
      show ∀ i < _, ¬scratchRet st1.data c.S (st1.data.regs.get64 .rdi + BitVec.ofNat 64 i)
      rw [show st1.data.regs.get64 .rdi = _ from hrdi]
      exact free_off he hr1 (b := b) fun p hp ↦ he.prov_off ((hrun1.blocks b List.mem_cons_self).2 p hp)⟩⟩, hdf1⟩ hi
    (σ := []) (res := []) (resM := []) (p := 8) (lim := lim0) (clim := [cstk]) (cp := [])
    (Rc := RcOfT c env) hok fun st2 hq ↦ ?_).mono fun _ h ↦ h
  obtain ⟨⟨σ2, hcase⟩, hdf2⟩ := hq
  rcases hcase with ⟨h0, -⟩ | ⟨-, hpost, hl⟩
  · exact absurd h0 hb0
  have hrd : reg st1.data .rdi = b.1 := hrdi
  rw [hrd] at hpost hl
  have hrun2 := hrun1.free he hr1 hpos hdisj hpost hl
  have hkeep : ∀ p, FrameP c p ∨ InRegions (obR g ++ (a.taken ++ dropBl g)) p →
      st2.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦ by
    have hp' : FrameP c p ∨
        InRegions (b :: (obR g ++ (a.taken ++ dropBl g))) p :=
      hp.imp id fun ⟨q, hq, h⟩ ↦ ⟨q, .tail _ hq, h⟩
    refine (hrun1.callKeep he hr1 hpost.2.2.2.1 hp' fun hin ↦ ?_).trans
      (keep_ret he hAc hA hm hww (fun q hq ↦ (hrun.blocks q hq).2) hp')
    rcases hp with hf | ⟨q, hq, hq'⟩
    · exact he.prov_off (hbl.2 p hin) (frameP_bytes he hf).1
    · have hne : b ≠ q := fun h ↦ by
        have := (List.pairwise_cons.mp hdisj).1 q hq
        rw [← h] at this
        exact not_apart_self (hpos b List.mem_cons_self) this
      exact live_disj hrun1.frame.2.2.1 hbl.1 (hrun1.blocks q (.tail _ hq)).1 hne hin hq'
  have hcl2 := claimAt_held (F := FrameP c) hcl
    (fun p hp ↦ frameP_of (by norm_num) (by norm_num) hp) (fun b hb ↦ by
      rw [← claim_dropBl]; simp [hb]) hkeep
  have hmv2 := movedAt_held (F := FrameP c) hmv (fun p hp ↦ frameP_of (by norm_num) (by norm_num) hp)
    (fun p hp ↦ frameP_of (by norm_num) (by norm_num) hp) (fun b hb ↦ by simp [hb]) hkeep
  have hg' : gC [] [] [] env st2.data = g := rfl
  refine ⟨callEffT he hA hAc.born hAc.entry hrun1 hr1 (List.mem_singleton_self _)
      (Wx := InRange b.1 b.2) (fun p h ↦ .inr (.inl ⟨b, List.mem_cons_self, h⟩)) hpost.1.2
      hpost.2.2.2.1 hpost.1.1 _ _ (hrun1.blocks b List.mem_cons_self).2,
    fun q hq ↦ (by cases hq), fresh2_none (by rw [hBc.entry.rs]; exact Nat.le_refl _),
    fun q hq ↦ (by rw [hBc.aliases] at hq; cases hq), fun q hq ↦ ?_,
    fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) hcov (H' := NoH _) (fun a h ↦ h) a
      h).elim .inl fun h ↦ .inr (.inl h),
    hdf2, h30, h31, cl, a, lines, pv, σ2, sp, pf, hrun2,
    fun q hq ↦ hpos q (.tail _ hq), (List.pairwise_cons.mp hdisj).2, hcl2, hmv2, hwh⟩
  rw [hBc.bounds, List.mem_singleton] at hq
  subst hq
  exact align0 he (drop_region0 hBc (by rw [hg']; exact hA.fixed.base_eq) st2.data)

/-- **Back to the head**: the step not `depth`, the walk writing nothing. -/
theorem loop_back (he : Entry c) {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c1990 (LoopA c pl) g st (rtRel (RelC c)))
    (hm : Match (c1990.envAt k g st.data) w1990.S2 st1.data)
    (hpc : st1.pc = Host.addrOf (k + c1992.i)) (hne : g 30 ≠ g 76) :
    At2 k c.m0 2008 (OutT c) NoH c1992 (LoopH c pl) g st1 (rtRel (RelC c)) := by
  have hBc : DropCut c1992 := dropCut_tbase _ _ _ _
  obtain ⟨hdf, h30, h31, hle, cl, a, lines, pv, σc, sp, pf, hrun, hpos, hdisj, hcl, hsc, hmv,
    hwh⟩ := hA.p
  have hag1 : ∀ p, st1.data.dmem.get? p = st.data.dmem.get? p := fun p ↦
    hm.sameOutside_within hA.wf wa1990 p fun ⟨_, hq, _⟩ ↦ absurd hq List.not_mem_nil
  have hk1 := hm.kept_ro hA.wf
  have hd := depth_facts he
  have hlt : (g 76).toNat < c.w.shape.depth := by
    refine lt_of_le_of_ne hle fun h ↦ hne ?_
    rw [h30, ← h]; exact (BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)
  have hg' : gOf [] (c1990.envAt k g st.data) = g := rfl
  have := At2.nextF (B := c1992) (H' := NoH) (P' := LoopH c pl) hA hm hpc e1992
    (fresh2_none (by rw [hBc.entry.rs]; exact Nat.le_refl _))
    (fun q hq ↦ by rw [hBc.aliases] at hq; cases hq) (fun q hq ↦ ?_)
    (covered_cov (fun _ _ ↦ rfl) e1992_cov fun a h ↦ h)
    ⟨⟨hm.df.trans hdf, h30, h31, hle, cl, a, lines, pv, σc, sp, pf, hrun.same hk1 hag1, hpos,
      hdisj, claimAt_held (F := fun _ ↦ True) hcl (fun _ _ ↦ trivial) (fun _ h ↦ h)
        (bl := claimBlocks (lastPb g) (lastWb g)) fun p _ ↦ hag1 p,
      scratchAt_held hsc fun p _ ↦ hag1 p,
      movedAt_held (F := fun _ ↦ True) hmv (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
        (bl := a.taken) (fun _ h ↦ h) fun p _ ↦ hag1 p, hwh⟩, hlt⟩
  · exact this
  · rw [hBc.bounds, List.mem_singleton] at hq
    subst hq
    exact align0 he (drop_region0 hBc (by rw [hg']; exact hA.fixed.base_eq) st1.data)

end

end ProverX64V3Clmul.KeccakGkr.Prove
