module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailLoop
public import ProverX64V3Clmul.KeccakGkr.Prove.TailEnd

/-!
# `Witness::prove`'s layer loop: the old claim's drops (x86-64)

After `prove_layer` the loop frees the old claim's point and weights (`free` through R12) when
their capacity is not `0`: `loop_cdrop`, as `cdrop` for the drops after `open`, on `LoopB`.

A walk's leaf that wrote only the frame's bytes `8` to `16` (the return address) keeps the frame's
pieces and the run's blocks (`keep_ret`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)

/-- The return address's 8 bytes below the frame's pieces: a walk to a call writes only them. -/
@[expose] public def limRet : List (Nat × Nat × Nat) := [(0, 8, 16)]

public section

variable [Kraken.Labels] {c : Call}

/-- A byte of the ranges `lim` of the frame's region (its offsets below `2016`) is on the entry's
stack. -/
theorem inLim_stack (he : Entry c) {env : Env} (h0 : env.regions[0]? = some (c.base, 2016))
    {lim : List (Nat × Nat × Nat)} (hlim : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 2016) {p : BitVec 64}
    (hp : InLim env lim p) : scratchRet c.m0 c.n p := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := hp
  obtain ⟨hq0, hq2⟩ := hlim q hq
  rw [hq0, h0] at hb
  cases hb
  rw [he.stack_iff]
  omega

/-- A byte of a piece of the frame's region is in no range of `lim` apart from it. -/
theorem inLim_off (he : Entry c) {env : Env} (h0 : env.regions[0]? = some (c.base, 2016))
    {lim : List (Nat × Nat × Nat)} {o n : Nat} (hon : o + n ≤ 2016)
    (hlim : ∀ q ∈ lim, q.1 = 0 ∧ (q.2.2 ≤ o ∨ o + n ≤ q.2.1)) {p : BitVec 64}
    (hin : InRange (fa c o) n p) (hp : InLim env lim p) : False := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := hp
  obtain ⟨hq0, hq2⟩ := hlim q hq
  rw [hq0, h0] at hb
  cases hb
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
  rw [add_add_ofNat, toNat_add_ofNat _ _ (by omega)] at hlo hhi
  omega

omit [Kraken.Labels] in
/-- `LoopB`'s layouts in a later memory whose frame's pieces and run's blocks (but the old claim's
blocks `ob`) kept their bytes. -/
theorem LoopB.held {ob bl : List Region} {pb wb : BitVec 64 × Nat} {a : OpenMoved}
    {g : Nat → BitVec 64} {cl : LeanVM.Protocol.Verifier.KeccakClaim} {d d' : DataMem}
    (hcl : ClaimAt (ClaimR (fa c 592) pb wb) d (fa c 592) pb wb cl)
    (hsc : ScratchAt d (fa c 256) (tbOf g) (pdOf g)) (hmv : MovedAt c a 512 360 d)
    (hbl : bl = ob ++ (claimBlocks pb wb ++ loopRest g a))
    (hm : ∀ p, FrameP c p ∨ InRegions bl p → d'.get? p = d.get? p) :
    ClaimAt (ClaimR (fa c 592) pb wb) d' (fa c 592) pb wb cl ∧
      ScratchAt d' (fa c 256) (tbOf g) (pdOf g) ∧ MovedAt c a 512 360 d' := by
  subst hbl
  refine ⟨claimAt_held hcl (fun p hp ↦ frameP_of (by norm_num) (by norm_num) hp)
      (fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)) hm,
    scratchAt_held hsc fun p hp ↦ hm p (.inl (frameP_of (by norm_num) (by norm_num) hp)),
    movedAt_held hmv (fun p hp ↦ frameP_of (by norm_num) (by norm_num) hp)
      (fun p hp ↦ frameP_of (by norm_num) (by norm_num) hp) (fun b hb ↦ ?_) hm⟩
  simp only [loopRest, List.mem_append]
  exact .inr (.inr (.inl (.inr hb)))


end

public section

variable [Host] {k : Nat} {c : Call}
  {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
    LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}

/-- **What a walk to a call keeps**: writing only the return address, the frame's pieces and the
run's blocks. -/
theorem keep_ret (he : Entry c) {A : Cut2} (hAc : DropCut A) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH A P g st (rtRel (RelC c)))
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) (hww : writesWithin S limRet = true)
    {bl : List Region} (hbl : ∀ b ∈ bl, ∀ p, InRange b.1 b.2 p → Prov c p) {p : BitVec 64}
    (hp : FrameP c p ∨ InRegions bl p) : st1.data.dmem.get? p = st.data.dmem.get? p := by
  have hb0 := drop_region0 (k := k) hAc hA.fixed.base_eq st.data
  refine hm.sameOutside_within hA.wf hww p fun hin ↦ ?_
  rcases hp with ⟨o, n, ho, hon, hp⟩ | ⟨b, hb, hp⟩
  · exact inLim_off he hb0 (by omega) (fun q hq ↦ by
      simp only [limRet, List.mem_singleton] at hq; subst hq; exact ⟨rfl, .inl (by simpa using ho)⟩)
      hp hin
  · exact he.prov_off (hbl b hb p hp) (inLim_stack he hb0 (fun q hq ↦ by
      simp only [limRet, List.mem_singleton] at hq; subst hq; exact ⟨rfl, by norm_num⟩) hin)

/-- **A `free` of the old claim's first block** `b` from a loop cut `A`, its leaf calling `free`
on `b`, writing only the return address, RSP `8` below the frame's region, to `B`: the old claim
without it. -/
theorem loop_free (he : Entry c) (hfree : FreeSpec c.rt c.S) {A B : Cut2} (hAc : DropCut A)
    (hBc : DropCut B) {ob obR : (Nat → BitVec 64) → List Region} {g : Nat → BitVec 64}
    {st : MachineState} {b : Region} (hob : ob g = b :: obR g)
    (hA : At2 k c.m0 2008 (OutT c) NoH A (LoopB c pl ob) g st (rtRel (RelC c)))
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" i)) (hi : B.i = i)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (hrdi : st1.data.regs.get64 .rdi = b.1)
    (hww : writesWithin S limRet = true)
    (hok : callOk2 [] [] [] A B 8 S lim0 [cstk] [] = true)
    (hcov : (A.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) A B) = true) :
    Eventually (step1 Host.exe)
      (fun st2 ↦ At2 k c.m0 2008 (OutT c) NoH B (LoopB c pl obR) g st2 (rtRel (RelC c))) st1 := by
  obtain ⟨hdf, h30, h31, hlt, cl, pb, wb, a, lines, pv, σc, sp, pf, hrun, hpos, hdisj, hcl, hsc,
    hmv, hwh⟩ := hA.p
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
  have hkeep : ∀ p, FrameP c p ∨ InRegions (obR g ++ (claimBlocks pb wb ++ loopRest g a)) p →
      st2.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦ by
    have hp' : FrameP c p ∨
        InRegions (b :: (obR g ++ (claimBlocks pb wb ++ loopRest g a))) p :=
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
  obtain ⟨hcl2, hsc2, hmv2⟩ := LoopB.held (ob := obR g) hcl hsc hmv rfl hkeep
  have hg' : gC [] [] [] env st2.data = g := rfl
  refine ⟨callEffT he hA hAc.born hAc.entry hrun1 hr1 (List.mem_singleton_self _)
      (Wx := InRange b.1 b.2) (fun p h ↦ .inr (.inl ⟨b, List.mem_cons_self, h⟩)) hpost.1.2
      hpost.2.2.2.1 hpost.1.1 _ _ (hrun1.blocks b List.mem_cons_self).2,
    fun q hq ↦ (by cases hq), fresh2_none (by rw [hBc.entry.rs]; exact Nat.le_refl _),
    fun q hq ↦ (by rw [hBc.aliases] at hq; cases hq), fun q hq ↦ ?_,
    fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) hcov (H' := NoH _) (fun a h ↦ h) a
      h).elim .inl fun h ↦ .inr (.inl h),
    hdf2, h30, h31, hlt, cl, pb, wb, a, lines, pv, σ2, sp, pf, hrun2,
    fun q hq ↦ hpos q (.tail _ hq), (List.pairwise_cons.mp hdisj).2, hcl2, hsc2, hmv2, hwh⟩
  rw [hBc.bounds, List.mem_singleton] at hq
  subst hq
  exact align0 he (drop_region0 hBc (by rw [hg']; exact hA.fixed.base_eq) st2.data)

/-- **A skipped `free`** of the old claim's first `Vec`, its capacity `0`, writing nothing. -/
theorem loop_skip {A B : Cut2} (hBc : DropCut B) (he : Entry c) {g : Nat → BitVec 64}
    {st st1 : MachineState} {ob obR : (Nat → BitVec 64) → List Region} {cap ptr : BitVec 64}
    (hob : ob g = vecBl cap ptr ++ obR g)
    (hA : At2 k c.m0 2008 (OutT c) NoH A (LoopB c pl ob) g st (rtRel (RelC c)))
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : st1.pc = Host.addrOf (k + B.i)) (h0 : cap = 0) (hww : writesWithin S [] = true)
    (hok : edgeOkF 18 [] A B 8 S [] = true)
    (hcov : (A.dirty ++ []).all (covered [] [] A B) = true) :
    At2 k c.m0 2008 (OutT c) NoH B (LoopB c pl obR) g st1 (rtRel (RelC c)) := by
  obtain ⟨hdf, h30, h31, hlt, cl, pb, wb, a, lines, pv, σc, sp, pf, hrun, hpos, hdisj, hcl, hsc,
    hmv, hwh⟩ := hA.p
  have hv : vecBl cap ptr = [] := by unfold vecBl; simp [h0]
  rw [hob, hv, List.nil_append] at hrun hpos hdisj
  have hag1 : ∀ p, st1.data.dmem.get? p = st.data.dmem.get? p := fun p ↦
    hm.sameOutside_within hA.wf hww p fun ⟨_, hq, _⟩ ↦ absurd hq List.not_mem_nil
  have hk1 := hm.kept_ro hA.wf
  obtain ⟨hcl2, hsc2, hmv2⟩ := LoopB.held (ob := obR g) hcl hsc hmv rfl fun p _ ↦ hag1 p
  have hg' : gOf [] (A.envAt k g st.data) = g := rfl
  have := At2.nextF (B := B) (H' := NoH) (P' := LoopB c pl obR) hA hm hpc hok
    (fresh2_none (by rw [hBc.entry.rs]; exact Nat.le_refl _))
    (fun q hq ↦ by rw [hBc.aliases] at hq; cases hq) (fun q hq ↦ ?_)
    (covered_cov (fun _ _ ↦ rfl) hcov fun a h ↦ h)
    ⟨hm.df.trans hdf, h30, h31, hlt, cl, pb, wb, a, lines, pv, σc, sp, pf, hrun.same hk1 hag1,
      hpos, hdisj, hcl2, hsc2, hmv2, hwh⟩
  · exact this
  · rw [hBc.bounds, List.mem_singleton] at hq
    subst hq
    exact align0 he (drop_region0 hBc (by rw [hg']; exact hA.fixed.base_eq) st1.data)

/-- **A conditional drop of the old claim's `Vec`** (capacity ghost `j`, buffer `jp`): the walk
from `A` ends at `B` (capacity `0`) or calls `free` on the block (otherwise). -/
theorem loop_cdrop (he : Entry c) (hfree : FreeSpec c.rt c.S) {A B : Cut2} (hAc : DropCut A)
    (hBc : DropCut B) {j jp : Nat} {obR : (Nat → BitVec 64) → List Region}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH A (LoopB c pl fun g ↦ vecBl (g j) (g jp) ++ obR g) g st (rtRel (RelC c)))
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) :
    -- the skip
    (st1.pc = Host.addrOf (k + B.i) → g j = 0 → writesWithin S [] = true →
      edgeOkF 18 [] A B 8 S [] = true → (A.dirty ++ []).all (covered [] [] A B) = true →
      Eventually (step1 Host.exe)
        (fun st' ↦ At2 k c.m0 2008 (OutT c) NoH B (LoopB c pl obR) g st' (rtRel (RelC c))) st1) ∧
    -- the call
    (Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i) → g j ≠ 0 →
      S.reg .rsp = some (.ptr 0 8) → S.reg .rdi = some (.var jp) →
      writesWithin S limRet = true → callOk2 [] [] [] A B 8 S lim0 [cstk] [] = true →
      (A.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) A B) = true →
      Eventually (step1 Host.exe)
        (fun st' ↦ At2 k c.m0 2008 (OutT c) NoH B (LoopB c pl obR) g st' (rtRel (RelC c))) st1) := by
  refine ⟨fun hpc h0 hww hok hcov ↦ .done _ (loop_skip hBc he rfl hA hm hpc h0 hww hok hcov),
    fun hpc hne hrsp hrdi hww hok hcov ↦ ?_⟩
  exact loop_free he hfree hAc hBc (b := (g jp, 24 * (g j).toNat)) (by rw [vecBl_ne hne]; rfl) hA
    hm hpc rfl hrsp (hm.regs .rdi _ hrdi) hww hok hcov

end

end ProverX64V3Clmul.KeccakGkr.Prove
