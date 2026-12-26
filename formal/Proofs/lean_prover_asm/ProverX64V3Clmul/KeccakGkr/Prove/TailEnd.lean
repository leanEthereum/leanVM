module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailCall
public import ProverX64V3Clmul.KeccakGkr.Prove.TailCallees
public import ProverX64V3Clmul.KeccakGkr.Prove.WalksTail

/-!
# `Witness::prove`'s end: the drops and the return (x86-64)

After `open` (`c2046`) the function drops the disabled span, frees the last claim's point and
weights, the first claim's point, the weights' clone and the segment, and returns.

- `PD c pl bl d`: the model's script run to the opening `o` and the transcript `sp'`, `pf'`
  (`drive`); the run (`RunT`) with the blocks `bl` still to drop, of positive size and apart; the
  opening at RDI in bytes none of the runtime's, none of `bl`'s, none of the stack's, data memory;
- `dropBl`: the blocks at `c2049`; `vecBl`: a `Vec<F192>`'s block, none for capacity `0`;
- `drop_free`, `drop_skip`: a `free` of the first block, or its skip when its capacity is `0`;
- `span_step`, `s2049` … `s2066` (`bl2053` … the blocks left), `ret_step`; `tail_2046`: from `c2046` to the return, with
  `ProvePost`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (KeccakOpeningAt VecEAt)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)

@[expose] public section

variable [Kraken.Labels]

/-- A `Vec<F192>`'s block, capacity `cap` at `ptr`: none for capacity `0`. -/
def vecBl (cap ptr : BitVec 64) : List Region := if cap = 0 then [] else [(ptr, 24 * cap.toNat)]

/-- The blocks the drops free, from `c2049`: the last claim's point (ghosts `70`, `71`) and weights
(`72`, `73`), the first claim's point (`39`, `38`), the weights' clone (`43`), the segment (`35`,
`36`). -/
def bl2066 (g : Nat → BitVec 64) : List Region := vecBl (g 35) (g 36) ++ []

def bl2063 (g : Nat → BitVec 64) : List Region := (g 43, 38400) :: bl2066 g

def bl2058 (g : Nat → BitVec 64) : List Region := vecBl (g 39) (g 38) ++ bl2063 g

def bl2053 (g : Nat → BitVec 64) : List Region := vecBl (g 72) (g 73) ++ bl2058 g

def dropBl (g : Nat → BitVec 64) : List Region := vecBl (g 70) (g 71) ++ bl2053 g

/-- **After `open`, along the drops**, the blocks `bl` still to drop: the model's script, with the
layer prover `pl`, run to the opening `o` and the transcript `sp'`, `pf'`; the run; the opening at
RDI in bytes none of the runtime's, of `bl`'s or of the stack's, data memory; `bl`'s blocks of
positive size and apart. -/
structure PD (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (bl : List Region) (d : MachineData) : Prop where
  df : d.df = false
  res : ∃ (o : ProverAsm.Model.KeccakGkr.Opening) (sp' : Sponge) (pf' : List UInt8),
    drive (c.w.prove pl c.committed c.output) c.sp c.pf = some (o, sp', pf') ∧
    ∃ lines pv σc, RunT c lines bl sp' pf' pv σc d ∧
      KeccakOpeningAt (fun p ↦ ¬σc.own p ∧ ¬InRegions bl p ∧ ¬scratchRet c.m0 c.n p ∧
        (d.dmem.get? p).isSome) d.dmem (reg c.m0 .rdi) o.point o.slices
  pos : ∀ b ∈ bl, 0 < b.2
  disj : bl.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2

end

/-! ## A call that changes the run only on its stack -/

public section

variable [Kraken.Labels] {c : Call} {lines : Nat → BitVec 64 × Nat} {bl : List Region}
  {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d d' : MachineData}

open ProverX64V3Clmul.KeccakGkr.SlotWeights (Frame.drop_gift) in
/-- **The run across a call that writes only its stack**, gives nothing and keeps the runtime's
state. -/
theorem RunT.stackCall (he : Entry c) (h : RunT c lines bl sp' pf' pv σc d)
    (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000)
    (hpost : RtPost c.rt c.S σc σc (fun _ ↦ False) d d') : RunT c lines bl sp' pf' pv σc d' := by
  have hf := Frame.of_post hpost
  have hla := h.frame.2.2.1
  have hnS : ∀ q, (σc.own q ∨ scratch d c.S q ∨ False ∨ (d.dmem.get? q).isNone) →
      ¬c.X.Shared lines d.dmem q := fun q hq hs ↦ by
    rcases hq with hq | hq | hq | hq
    · exact (h.disp.own q hs).1 hq
    · exact h.stackX q (.inl (he.scratch_call hr hq)) hs
    · exact hq
    · exact not_isNone_of_isSome (h.disp.mapped q hs) hq
  have hsame := hf.2.2.2.1
  have hsh : ∀ q, c.X.Shared lines d'.dmem q ↔ c.X.Shared lines d.dmem q :=
    Disp.shared_congr fun hT q hq ↦ hsame q fun hc ↦ hnS q hc (Disp.shared_of_array hT hq)
  refine ⟨(h.frame.trans hf).mono
      (fun p hp ↦ hp.elim id fun hs ↦ .inl (.inl (he.scratch_call hr hs)))
      (fun _ h ↦ h.elim id False.elim), h.keep, h.blocks,
    fun q hq p hp ↦ by rw [hsh]; exact h.blOff q hq p hp,
    h.disp.of_run hf (fun q hq ↦ hsame q fun hc ↦ hnS q hc hq) (fun _ h ↦ h.elim)
      (fun i hi hpos' ↦ (h.disp.tls i hi).2.1 hpos') fun _ hb ↦ .inl hb,
    h.linesFrom, fun q hq ↦ by rw [hsh]; exact h.stackX q hq,
    psAt_keep h.ps hsame (fun p hp ↦ ⟨fun hin ↦ ?_, fun hin ↦ ?_⟩) (psAt_live h.ps), h.pvFrom,
    fun hT ↦ started_trans (h.started hT) (.of_eq fun q hq ↦ hsame q fun hc ↦ hnS q hc (Disp.shared_of_array hT hq))⟩
  · rcases hp with hp | hp | hp | hp
    · exact he.ps_not_prov hin (h.born (.inl hp))
    · exact (he.psBytes_off (.inl hin)).1 (he.scratch_call hr hp)
    · exact hp
    · exact he.ps_not_prov hin (h.born (.inr hp))
  · obtain ⟨q, hq, hqin⟩ := hin
    have hql := psAt_live h.ps q hq
    rcases hp with hp | hp | hp | hp
    · exact live_not_own hla hql hqin hp
    · rcases hT_blocks ⟨q, hq, hqin⟩ with h' | h'
      · exact he.prov_off (h.pvFrom p h') (he.scratch_call hr hp)
      · exact (he.psBytes_off (.inr h')).1 (he.scratch_call hr hp)
    · exact hp
    · exact not_isNone_of_isSome (live_mapped hla hql hqin) hp

end

/-! ## The steps -/

public section

variable [Host] {k : Nat} {c : Call}
  {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
    LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}

/-- A drops cut: over the entry's regions, no born region, the frame's alignment its one bound,
no alias. -/
structure DropCut (B : Cut2) : Prop where
  entry : OnEntry B
  born : B.born = []
  bounds : B.bounds = [alignFact 0 16]
  aliases : B.aliases = []

omit [Host] in
theorem dropCut_tbase (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat) :
    DropCut (tbase i regs words ret) := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩

/-- The frame's region at a drops cut. -/
theorem drop_region0 {B : Cut2} (hB : DropCut B) {g : Nat → BitVec 64} (hfx : g 17 = c.base)
    (d : MachineData) : (B.envAt k g d).regions[0]? = some (c.base, 2016) := by
  show (B.regions g)[0]? = _
  rw [Cut.regions_get, hB.entry.rs]
  show some (g 17, 2016) = _
  rw [hfx]

/-- A leaf of a drops cut at RSP `8` below the frame's region: RSP `2000` below the entry's. -/
theorem drop_rsp {A : Cut2} (hAc : DropCut A) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH A P g st (rtRel (RelC c)))
    {S : SState} {d : MachineData} (hm : Match (A.envAt k g st.data) S d)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000 := by
  rw [show rspOf d = _ from hm.regs .rsp _ hrsp]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
  rw [Env.base_eq (drop_region0 hAc hA.fixed.base_eq st.data)]
  exact sub_add_8 _

/-- **The opening across a call** that changes only the runtime's memory, its stack, the bytes `G`
and unmapped memory, from the leaf `d1` of a cut at `d`, which agrees with it. -/
theorem opening_call (he : Entry c) {σc σ2 : RtState} {bl bl' : List Region} {G Gr : BitVec 64 → Prop}
    {d d1 d2 : MachineData} {o : ProverAsm.Model.KeccakGkr.Opening}
    (hop : KeccakOpeningAt (fun p ↦ ¬σc.own p ∧ ¬InRegions bl p ∧ ¬scratchRet c.m0 c.n p ∧
      (d.dmem.get? p).isSome) d.dmem (reg c.m0 .rdi) o.point o.slices)
    (hag1 : ∀ p, ¬scratchRet c.m0 c.n p → d1.dmem.get? p = d.dmem.get? p)
    (hr1 : rspOf d1 = rspOf c.m0 - BitVec.ofNat 64 2000)
    (hpost : RtPostRel c.rt c.S σc σ2 G Gr d1 d2) (hG : ∀ p, G p → InRegions bl p)
    (hbl : ∀ p, InRegions bl' p → InRegions bl p) :
    KeccakOpeningAt (fun p ↦ ¬σ2.own p ∧ ¬InRegions bl' p ∧ ¬scratchRet c.m0 c.n p ∧
      (d2.dmem.get? p).isSome) d2.dmem (reg c.m0 .rdi) o.point o.slices := by
  refine openingAt_move hop fun p ⟨hno, hnb, hns, hsm⟩ ↦ ?_
  have hsm1 : (d1.dmem.get? p).isSome := by rw [hag1 p hns]; exact hsm
  have hag : d2.dmem.get? p = d.dmem.get? p := by
    refine (hpost.2.2.2.1 p fun h ↦ ?_).trans (hag1 p hns)
    rcases h with h | h | h | h
    · exact hno h
    · exact hns (he.scratch_call hr1 h)
    · exact hnb (hG p h)
    · exact not_isNone_of_isSome hsm1 h
  refine ⟨⟨fun ho ↦ ?_, fun h ↦ hnb (hbl p h), hns, by rw [hag]; exact hsm⟩, hag⟩
  rcases hpost.2.2.2.2.1 p ho with h | h | h
  · exact hno h
  · exact not_isNone_of_isSome hsm1 h
  · exact hnb (hG p h)

/-- **A `free` of the first block** `b` from a drops cut `A`, its leaf calling `free` on `b`,
writing nothing, RSP `8` below the frame's region, to `B`: the drops without it. -/
theorem drop_free (he : Entry c) (hfree : FreeSpec c.rt c.S) {A B : Cut2} (hAc : DropCut A)
    (hBc : DropCut B) {g : Nat → BitVec 64} {st : MachineState} {b : Region} {bl : List Region}
    (hA : At2 k c.m0 2008 (OutT c) NoH A (fun _ d ↦ PD c pl (b :: bl) d) g st (rtRel (RelC c)))
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" i)) (hi : B.i = i)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (hrdi : st1.data.regs.get64 .rdi = b.1)
    (hww : writesWithin S lim0 = true)
    (hok : callOk2 [] [] [] A B 8 S lim0 [cstk] [] = true)
    (hcov : (A.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) A B) = true) :
    Eventually (step1 Host.exe)
      (fun st2 ↦ At2 k c.m0 2008 (OutT c) NoH B (fun _ d ↦ PD c pl bl d) g st2 (rtRel (RelC c))) st1 := by
  obtain ⟨hdf, ⟨o, sp', pf', hdrive, lines, pv, σc, hrun, hop⟩, hpos, hdisj⟩ := hA.p
  let env := A.envAt k g st.data
  have hb0' := drop_region0 (k := k) hAc hA.fixed.base_eq st.data
  have hs1 := hm.sameOutside_within hA.wf hww
  have hag1 : ∀ p, ¬scratchRet c.m0 c.n p → st1.data.dmem.get? p = st.data.dmem.get? p :=
    fun p hns ↦ hs1 p fun hin ↦ hns (lim0_stack he hb0' hin)
  have hk1 := hm.kept_ro hA.wf
  have hrun1 := hrun.stackWrite he hk1 hs1 fun p hp ↦ lim0_stack he hb0' hp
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
  have hg' : gC [] [] [] env st2.data = g := rfl
  refine ⟨callEffT he hA hAc.born hAc.entry hrun1 hr1 (List.mem_singleton_self _)
      (Wx := InRange b.1 b.2) (fun p h ↦ .inr (.inl ⟨b, List.mem_cons_self, h⟩)) hpost.1.2
      hpost.2.2.2.1 hpost.1.1 _ _ (hrun1.blocks b List.mem_cons_self).2,
    fun q hq ↦ (by cases hq), fresh2_none (by rw [hBc.entry.rs]; exact Nat.le_refl _),
    fun q hq ↦ (by rw [hBc.aliases] at hq; cases hq), fun q hq ↦ ?_,
    fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) hcov (H' := NoH _) (fun a h ↦ h) a
      h).elim .inl fun h ↦ .inr (.inl h),
    hdf2, ⟨o, sp', pf', hdrive, lines, pv, σ2, hrun2, opening_call he hop hag1 hr1 hpost
      (fun p h ↦ ⟨b, List.mem_cons_self, h⟩) fun p ⟨q, hq, h⟩ ↦ ⟨q, .tail _ hq, h⟩⟩,
    fun q hq ↦ hpos q (.tail _ hq), (List.pairwise_cons.mp hdisj).2⟩
  rw [hBc.bounds, List.mem_singleton] at hq
  subst hq
  exact align0 he (drop_region0 hBc (by rw [hg']; exact hA.fixed.base_eq) st2.data)

/-- **A skipped `free`**: the leaf at `B` with the first block's capacity `0`, so `vecBl` holds no
block, writing nothing. -/
theorem drop_skip {A B : Cut2} (hBc : DropCut B) (he : Entry c) {g : Nat → BitVec 64}
    {st st1 : MachineState} {cap ptr : BitVec 64} {bl : List Region}
    (hA : At2 k c.m0 2008 (OutT c) NoH A (fun _ d ↦ PD c pl (vecBl cap ptr ++ bl) d) g st (rtRel (RelC c)))
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : st1.pc = Host.addrOf (k + B.i)) (h0 : cap = 0) (hww : writesWithin S [] = true)
    (hok : edgeOkF 18 [] A B 8 S [] = true)
    (hcov : (A.dirty ++ []).all (covered [] [] A B) = true) :
    At2 k c.m0 2008 (OutT c) NoH B (fun _ d ↦ PD c pl bl d) g st1 (rtRel (RelC c)) := by
  obtain ⟨hdf, ⟨o, sp', pf', hdrive, lines, pv, σc, hrun, hop⟩, hpos, hdisj⟩ := hA.p
  have hv : vecBl cap ptr = [] := by unfold vecBl; simp [h0]
  rw [hv, List.nil_append] at hrun hop hpos hdisj
  have hag1 : ∀ p, st1.data.dmem.get? p = st.data.dmem.get? p := fun p ↦
    hm.sameOutside_within hA.wf hww p fun ⟨_, hq, _⟩ ↦ absurd hq List.not_mem_nil
  have hk1 := hm.kept_ro hA.wf
  have hg' : gOf [] (A.envAt k g st.data) = g := rfl
  have := At2.nextF (B := B) (H' := NoH) (P' := fun _ d ↦ PD c pl bl d) hA hm hpc hok
    (fresh2_none (by rw [hBc.entry.rs]; exact Nat.le_refl _))
    (fun q hq ↦ by rw [hBc.aliases] at hq; cases hq) (fun q hq ↦ ?_)
    (covered_cov (fun _ _ ↦ rfl) hcov fun a h ↦ h)
    ⟨hm.df.trans hdf, ⟨o, sp', pf', hdrive, lines, pv, σc, hrun.same hk1 hag1,
      openingAt_move hop fun p ⟨h1, h2, h3, h4⟩ ↦
        ⟨⟨h1, h2, h3, by rw [hag1]; exact h4⟩, hag1 p⟩⟩, hpos, hdisj⟩
  · exact this
  · rw [hBc.bounds, List.mem_singleton] at hq
    subst hq
    exact align0 he (drop_region0 hBc (by rw [hg']; exact hA.fixed.base_eq) st1.data)

/-! ## The drops, cut by cut -/

theorem cond_eq0 {env : Env} {j : Nat}
    (h : (SBool.cmp .eq .W64 (.var j) (.lit 0)).eval env = true) : env.vars j = 0 := by
  simpa [SBool.eval, CmpOp.apply, Sym.eval, low_W64] using h

theorem cond_ne0 {env : Env} {j : Nat}
    (h : (SBool.cmp .eq .W64 (.var j) (.lit 0)).eval env = false) : env.vars j ≠ 0 := by
  simpa [SBool.eval, CmpOp.apply, Sym.eval, low_W64] using h

omit [Host] in
theorem vecBl_ne {cap ptr : BitVec 64} (h : cap ≠ 0) :
    vecBl cap ptr = [(ptr, 24 * cap.toNat)] := by
  unfold vecBl
  split
  · exact absurd ‹_› h
  · rfl

/-- The same cut with another state predicate holding. -/
theorem at2_withP {A : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH A P g st (rtRel (RelC c))) (h : P' g st.data) :
    At2 k c.m0 2008 (OutT c) NoH A P' g st (rtRel (RelC c)) :=
  { hA with p := h }

/-- **A conditional drop**: from a drops cut whose walk ends at `B` (capacity `0`) or in a call of
`free` on the first block (otherwise). -/
theorem cdrop (he : Entry c) (hfree : FreeSpec c.rt c.S) {A B : Cut2} (hAc : DropCut A)
    (hBc : DropCut B) {j jp : Nat} {blB : (Nat → BitVec 64) → List Region}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH A (fun g d ↦ PD c pl (vecBl (g j) (g jp) ++ blB g) d) g st (rtRel (RelC c)))
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) :
    -- the skip
    (st1.pc = Host.addrOf (k + B.i) → g j = 0 → writesWithin S [] = true →
      edgeOkF 18 [] A B 8 S [] = true → (A.dirty ++ []).all (covered [] [] A B) = true →
      Eventually (step1 Host.exe)
        (fun st' ↦ At2 k c.m0 2008 (OutT c) NoH B (fun g d ↦ PD c pl (blB g) d) g st' (rtRel (RelC c))) st1) ∧
    -- the call
    (Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i) → g j ≠ 0 →
      S.reg .rsp = some (.ptr 0 8) → S.reg .rdi = some (.var jp) →
      writesWithin S lim0 = true → callOk2 [] [] [] A B 8 S lim0 [cstk] [] = true →
      (A.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) A B) = true →
      Eventually (step1 Host.exe)
        (fun st' ↦ At2 k c.m0 2008 (OutT c) NoH B (fun g d ↦ PD c pl (blB g) d) g st' (rtRel (RelC c))) st1) := by
  refine ⟨fun hpc h0 hww hok hcov ↦ .done _ ?_, fun hpc hne hrsp hrdi hww hok hcov ↦ ?_⟩
  · have h := drop_skip (A := A) hBc he (cap := g j) (ptr := g jp)
      (at2_withP (P' := fun _ d ↦ PD c pl (vecBl (g j) (g jp) ++ blB g) d) hA hA.p) hm hpc h0 hww
      hok hcov
    exact at2_withP h h.p
  · have hA' : At2 k c.m0 2008 (OutT c) NoH A
        (fun _ d ↦ PD c pl ((g jp, 24 * (g j).toNat) :: blB g) d) g st (rtRel (RelC c)) :=
      at2_withP hA (by have := hA.p; rw [vecBl_ne hne] at this; exact this)
    exact (drop_free he hfree hAc hBc hA' hm hpc rfl hrsp (hm.regs .rdi _ hrdi) hww hok hcov).mono
      fun _ h ↦ at2_withP h h.p

/-- `c2049` to `c2053`: the last claim's point. -/
theorem s2049 (hp : Placed WitnessProve.code k) (he : Entry c) (hfree : FreeSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c2049 (fun g d ↦ PD c pl (dropBl g) d) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe)
      (fun st' ↦ At2 k c.m0 2008 (OutT c) NoH c2053 (fun g d ↦ PD c pl (bl2053 g) d) g st' (rtRel (RelC c))) st :=
  At2.walk hp hA w2049 ⟨trivial, rfl, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ ↦ (cdrop he hfree (dropCut_tbase ..) (dropCut_tbase ..) hA hm).1 hpc
        (cond_eq0 hc.1) wa2049 e2053a e2053a_cov,
      fun _ ⟨hm, hc, hpc⟩ ↦ (cdrop he hfree (dropCut_tbase ..) (dropCut_tbase ..) hA hm).2 hpc
        (cond_ne0 hc.1) r2049.1 r2049.2 ww2049 e2053b e2053b_cov, trivial⟩

/-- `c2053` to `c2058`: the last claim's weights. -/
theorem s2053 (hp : Placed WitnessProve.code k) (he : Entry c) (hfree : FreeSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c2053 (fun g d ↦ PD c pl (bl2053 g) d) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe)
      (fun st' ↦ At2 k c.m0 2008 (OutT c) NoH c2058 (fun g d ↦ PD c pl (bl2058 g) d) g st' (rtRel (RelC c))) st :=
  At2.walk hp hA w2053 ⟨trivial, rfl, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ ↦ (cdrop he hfree (dropCut_tbase ..) (dropCut_tbase ..) hA hm).1 hpc
        (cond_eq0 hc.1) wa2053 e2058a e2058a_cov,
      fun _ ⟨hm, hc, hpc⟩ ↦ (cdrop he hfree (dropCut_tbase ..) (dropCut_tbase ..) hA hm).2 hpc
        (cond_ne0 hc.1) r2053.1 r2053.2 ww2053 e2058b e2058b_cov, trivial⟩

/-- `c2058` to `c2063`: the first claim's point. -/
theorem s2058 (hp : Placed WitnessProve.code k) (he : Entry c) (hfree : FreeSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c2058 (fun g d ↦ PD c pl (bl2058 g) d) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe)
      (fun st' ↦ At2 k c.m0 2008 (OutT c) NoH c2063 (fun g d ↦ PD c pl (bl2063 g) d) g st' (rtRel (RelC c))) st :=
  At2.walk hp hA w2058 ⟨trivial, rfl, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ ↦ (cdrop he hfree (dropCut_tbase ..) (dropCut_tbase ..) hA hm).1 hpc
        (cond_eq0 hc.1) wa2058 e2063a e2063a_cov,
      fun _ ⟨hm, hc, hpc⟩ ↦ (cdrop he hfree (dropCut_tbase ..) (dropCut_tbase ..) hA hm).2 hpc
        (cond_ne0 hc.1) r2058.1 r2058.2 ww2058 e2063b e2063b_cov, trivial⟩

/-- `c2063` to `c2066`: the weights' clone. -/
theorem s2063 (hp : Placed WitnessProve.code k) (he : Entry c) (hfree : FreeSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c2063 (fun g d ↦ PD c pl (bl2063 g) d) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe)
      (fun st' ↦ At2 k c.m0 2008 (OutT c) NoH c2066 (fun g d ↦ PD c pl (bl2066 g) d) g st' (rtRel (RelC c))) st :=
  At2.walk hp hA w2063 ⟨rfl, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ ↦ (drop_free he hfree (dropCut_tbase ..) (dropCut_tbase ..)
        (B := c2066) (b := (g 43, 38400)) (bl := bl2066 g)
        (at2_withP (P' := fun _ d ↦ PD c pl ((g 43, 38400) :: bl2066 g) d) hA hA.p) hm hpc rfl
        r2063.1 (hm.regs .rdi _ r2063.2) ww2063 e2066 e2066_cov).mono fun _ h ↦ at2_withP h h.p,
      trivial⟩

/-- `c2066` to `c2070`: the segment. -/
theorem s2066 (hp : Placed WitnessProve.code k) (he : Entry c) (hfree : FreeSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c2066 (fun g d ↦ PD c pl (bl2066 g) d) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe)
      (fun st' ↦ At2 k c.m0 2008 (OutT c) NoH c2070 (fun _ d ↦ PD c pl [] d) g st' (rtRel (RelC c))) st :=
  At2.walk hp hA w2066 ⟨trivial, rfl, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ ↦ (cdrop he hfree (blB := fun _ ↦ []) (dropCut_tbase ..)
        (dropCut_tbase ..) hA hm).1 hpc (cond_eq0 hc.1) wa2066 e2070a e2070a_cov,
      fun _ ⟨hm, hc, hpc⟩ ↦ (cdrop he hfree (blB := fun _ ↦ []) (dropCut_tbase ..)
        (dropCut_tbase ..) hA hm).2 hpc (cond_ne0 hc.1) r2066.1 r2066.2 ww2066 e2070b
        e2070b_cov, trivial⟩

omit [Host] in
/-- `c2046` is a drops cut. -/
theorem dropCut_2046 : DropCut c2046 := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **`c2046` to `c2049`**: the disabled span's drop, which writes only its stack. -/
theorem span_step (hp : Placed WitnessProve.code k) (he : Entry c)
    (hspan : SpanDropSpec c.rt c.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c2046 (fun g d ↦ PD c pl (dropBl g) d) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe)
      (fun st' ↦ At2 k c.m0 2008 (OutT c) NoH c2049 (fun g d ↦ PD c pl (dropBl g) d) g st' (rtRel (RelC c))) st := by
  refine At2.walk hp hA w2046 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨hdf, ⟨o, sp', pf', hdrive, lines, pv, σc, hrun, hop⟩, hpos, hdisj⟩ := hA.p
  let env := c2046.envAt k g st.data
  have hAc := dropCut_2046
  have hb0' := drop_region0 (k := k) hAc hA.fixed.base_eq st.data
  have hs1 := hm.sameOutside_within hA.wf ww2046
  have hag1 : ∀ p, ¬scratchRet c.m0 c.n p → st1.data.dmem.get? p = st.data.dmem.get? p :=
    fun p hns ↦ hs1 p fun hin ↦ hns (lim0_stack he hb0' hin)
  have hk1 := hm.kept_ro hA.wf
  have hrun1 := hrun.stackWrite he hk1 hs1 fun p hp ↦ lim0_stack he hb0' hp
  have hr1 := drop_rsp hAc hA hm r2046.1
  have hpre := hrun1.rtPre he hr1
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  -- The span's tag, `2` (code offset `88`), which the walk does not write.
  have hrdi : st1.data.regs.get64 .rdi = c.base + BitVec.ofNat 64 104 := by
    rw [hm.regs .rdi _ r2046.2.1]; exact eval_ptr hb0' 104
  have hknown : (⟨0, 104, 8, .lit 2⟩ : Write) ∈ c2046.S.known := by
    show _ ∈ savedWords ++ gotWords0 ++ (dropWords ++ [_])
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hw : WordAt st1.data.dmem (c.base + BitVec.ofNat 64 104) 8 (2#64).toNat := by
    refine ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf fun t ht ↦ ?_
    simp only [List.length_map, List.length_range] at ht
    simp only [List.getElem_map, List.getElem_range]
    rw [add_add_ofNat, hm.mem 0 c.base 2016 hb0' (104 + t) (by omega)]
    unfold memByte
    rw [r2046.2.2 t ht]
    have hk := hA.m.known _ hknown t ht
    rw [Env.base_eq hb0'] at hk
    exact hk
  refine (At2.call hA hm hpc (hspan σc) ⟨hpre, hdf1, by
      show WordAt _ (st1.data.regs.get64 .rdi) 8 2; rw [hrdi]; exact hw⟩ rfl
    (σ := []) (res := []) (resM := []) (p := 8) (lim := lim0) (clim := [cstk]) (cp := [])
    (Rc := RcOfT c env) e2049 fun st2 hq ↦ ?_).mono fun _ h ↦ h
  obtain ⟨hpost, hdf2⟩ := hq
  have hrun2 := hrun1.stackCall he hr1 hpost
  refine ⟨callEffT he hA hAc.born hAc.entry hrun1 hr1 (List.mem_singleton_self _)
      (Wx := fun _ ↦ False) (fun _ h ↦ h.elim) hpost.1.2 hpost.2.2.2.1 hpost.1.1 _ _,
    fun q hq ↦ (by cases hq), fresh2_none (Nat.le_refl _),
    fun q hq ↦ (by cases hq), fun q hq ↦ ?_,
    fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) e2049_cov (H' := NoH _) (fun a h ↦ h) a
      h).elim .inl fun h ↦ .inr (.inl h),
    hdf2, ⟨o, sp', pf', hdrive, lines, pv, σc, hrun2, opening_call he hop hag1 hr1 hpost
      (fun _ h ↦ h.elim) fun _ h ↦ h⟩, hpos, hdisj⟩
  simp only [c2049, tbase, base, List.mem_singleton] at hq
  subst hq
  exact align0 he (drop_region0 (dropCut_tbase ..) hA.fixed.base_eq st2.data)

/-- **`prove`'s return**: at the caller's return address, RSP `8` above the entry's, with
`ProvePost`. -/
abbrev Done (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (st : MachineState) : Prop :=
  st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    ProvePost c.rt c.S c.σ c.X c.lines pl c.w c.committed c.output c.sp c.pf c.os c.h c.m0 st.data

/-- **The return**, every block dropped (`c2070`): the epilogue writes nothing, so memory is as
the cut has it, and the run's facts and the exit's give `ProvePost`. -/
theorem ret_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c2070 (fun _ d ↦ PD c pl [] d) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (Done c pl) st := by
  obtain ⟨hdf, ⟨o, sp', pf', hdrive, lines, pv, σc, hrun, hop⟩, -, -⟩ := hA.p
  obtain ⟨hn1, hn2, hlo, hbase, hn, hS⟩ := he.rsp_toNat
  refine At2.walk hp hA w2070 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c2070.envAt k g st.data
  obtain ⟨h1, h2, hsv, hso⟩ := hA.exit hm hpc x2070
  have hww : writesWithin w2070.S0 [] = true := by
    have := x2070
    simp only [exitOk, Bool.and_eq_true] at this
    exact this.2
  have hk := hm.kept_ro hA.wf
  have hag : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p := fun p ↦
    hm.sameOutside_within hA.wf hww p fun ⟨_, hq, _⟩ ↦ absurd hq List.not_mem_nil
  have hrun' := hrun.same hk hag
  have hb0 := drop_region0 (k := k) (dropCut_tbase ..) (B := c2070) hA.fixed.base_eq st.data
  have hb1 : env.regions[1]? = some (reg c.m0 .rdi, 48) := by
    show (c2070.regions g)[1]? = _
    rw [Cut.regions_get]
    show some (g Reg64.rdi.idx, 48) = _
    rw [hA.fixed.regs .rdi]
  have hb3 : env.regions[3]? = some (reg c.m0 .rdx, psSize) := by
    show (c2070.regions g)[3]? = _
    rw [Cut.regions_get]
    show some (g Reg64.rdx.idx, 288) = _
    rw [hA.fixed.regs .rdx]
  obtain ⟨nw1, nw3, -, -, -⟩ := he.apart3
  have hsc : ∀ p, c.base.toNat ≤ p.toNat → p.toNat < c.base.toNat + 2008 →
      scratch c.m0 c.n p := fun p hl hh ↦ by
    rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega)]
    omega
  -- What the exit may have changed is `RtPost`'s.
  have hchg : ∀ p, (InLim env (c2070.dirty ++ []) p ∨ NoH g p ∨ OutT c p ∨ Unm c.m0 p) →
      c.σ.own p ∨ scratch c.m0 c.n p ∨ (InRange (reg c.m0 .rdi) 48 p ∨
        InRange (reg c.m0 .rdx) psSize p ∨ InRegions (c.h.proof.block 1) p ∨
        c.X.W c.lines c.m0.dmem p) ∨ (c.m0.dmem.get? p).isNone := by
    intro p hp
    rcases hp with ⟨q, hq, b, sz, hb, hql, hqh⟩ | hp | ((hp | hp | hp) | hp) | hp
    · simp only [c2070, tbase, base, List.append_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hq
      rcases hq with (rfl | rfl) | rfl
      · rw [hb0] at hb
        cases hb
        exact .inr (.inl (hsc p (by simp only at hql; omega) (by simp only at hqh; omega)))
      · rw [hb3] at hb
        cases hb
        refine .inr (.inr (.inl (.inr (.inl ?_))))
        rw [inRange_iff nw3]
        simp only at hql hqh
        exact ⟨by omega, by simp only [psSize] at *; omega⟩
      · rw [hb1] at hb
        cases hb
        refine .inr (.inr (.inl (.inl ?_)))
        rw [inRange_iff nw1]
        simp only at hql hqh
        omega
    · exact hp.elim
    · exact .inl hp
    · rw [inRange_iff (by omega)] at hp
      refine .inr (.inl ?_)
      rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega)]
      omega
    · exact .inr (.inr (.inl (.inr (.inr (.inr hp)))))
    · exact .inr (.inr (.inl (.inr (.inr (.inl hp)))))
    · exact .inr (.inr (.inr hp))
  have hprov : ∀ p, Prov c p → c.σ.own p ∨ (c.m0.dmem.get? p).isNone ∨
      InRegions (c.h.proof.block 1) p ∨ oldLine c p := fun p hp ↦ by
    rcases hp with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl h))
  refine .done _ ⟨h1, h2, o, sp', pf', hdrive, σc, pv,
    ⟨saved_rt _ hsv (fun _ h ↦ h.elim .inl fun h ↦ .inr h.symm), hrun'.frame.2.1, hrun'.frame.2.2.1, fun p hp ↦ hso p fun h ↦ hp (hchg p h),
      fun p hp ↦ ?_, hrun'.frame.2.2.2.2.2⟩,
    hm.df.trans hdf, fun p hp ↦ hprov p (hrun'.born (.inl hp)), hrun'.ps,
    openingAt_move hop fun p hp ↦ ⟨hp.1, hag p⟩, hrun'.keep, lines, hrun'.disp,
    fun i hi p hp ↦ hprov p (hrun'.linesFrom i hi p hp)⟩
  rcases hprov p (hrun'.born (.inl hp)) with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))

/-- **From `open`'s return to `prove`'s**: the span's drop, the five `free`s, the return, with
`ProvePost`. -/
theorem tail_2046 (hp : Placed WitnessProve.code k) (he : Entry c) (hfree : FreeSpec c.rt c.S)
    (hspan : SpanDropSpec c.rt c.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c2046 (fun g d ↦ PD c pl (dropBl g) d) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (Done c pl) st :=
  (span_step hp he hspan hA).bind fun _ h1 ↦ (s2049 hp he hfree h1).bind fun _ h2 ↦
    (s2053 hp he hfree h2).bind fun _ h3 ↦ (s2058 hp he hfree h3).bind fun _ h4 ↦
      (s2063 hp he hfree h4).bind fun _ h5 ↦ (s2066 hp he hfree h5).bind fun _ h6 ↦
        ret_step hp he h6

end

end ProverX64V3Clmul.KeccakGkr.Prove
