module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailLayer
public import ProverX64V3Clmul.KeccakGkr.Prove.TailMove

/-!
# `Witness::prove`'s layer loop, run (x86-64)

The cuts of one iteration, from the loop's head (`c1992`): `prove_layer` (`layer_step`), the old
claim's point's and weights' drops (`s2002`, `s2006`, `s2011`), the result moved into the claim
(`c1990`), then the test (`s1990`): back to the head, or out of the loop, the scratch's drops
(`s2017`) and the moves before `open` (`move_step`). `loop_run`: from the head to `c2032`, by
induction on the steps left; `tail_1992`: from the head to the return.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile

public section

variable [Host] {k : Nat} {c : Call}
  {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
    LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}

/-- What the loop's iterations reach: `c1990` one step on, ghost `76` counted. -/
abbrev At1990 (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (k : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  ∃ g', (g' 76).toNat = (g 76).toNat + 1 ∧ At2 k c.m0 2008 (OutT c) NoH c1990 (LoopA c pl) g' st (rtRel (RelC c))

/-- `c1984` to `c1990`: the result moved. -/
theorem s1984 (hp : Placed WitnessProve.code k) (he : Entry c) (hmc : MemcpySpec c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c1984 (LoopB c pl fun _ ↦ []) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (At1990 c pl k g) st :=
  At2.walk hp hA w1984 ⟨rfl, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ ↦ loop_copy he hmc (dropCut_tbase ..) rfl hA hm hpc r1984.1 r1984.2.1
      r1984.2.2.1 r1984.2.2.2.1 r1984.2.2.2.2 ww1984 e1990 e1990_cov, trivial⟩

/-- `c2011` to `c1984`. -/
theorem s2011 (hp : Placed WitnessProve.code k) (he : Entry c) (hmc : MemcpySpec c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c2011 (LoopB c pl fun _ ↦ []) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (At1990 c pl k g) st :=
  At2.walk hp hA w2011 ⟨trivial, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ ↦ s1984 hp he hmc (loop_skip (dropCut_tbase ..) he (cap := 0) (ptr := 0)
      (obR := fun _ ↦ []) (by unfold vecBl; simp) hA hm hpc rfl wa2011 e1984b e1984b_cov),
      trivial⟩

/-- `c2006` to `c2011` or `c1984`: the old claim's weights. -/
theorem s2006 (hp : Placed WitnessProve.code k) (he : Entry c) (hfree : FreeSpec c.rt c.S)
    (hmc : MemcpySpec c.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c2006 (LoopB c pl fun g ↦ vecBl (g 72) (g 73)) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (At1990 c pl k g) st :=
  At2.walk hp hA w2006 ⟨trivial, rfl, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ ↦ s1984 hp he hmc (loop_skip (dropCut_tbase ..) he (cap := g 72)
        (ptr := g 73) (obR := fun _ ↦ []) (List.append_nil _).symm hA hm hpc
        (cond_eq0 hc.1 : g 72 = 0) wa2006 e1984a e1984a_cov),
      fun _ ⟨hm, hc, hpc⟩ ↦ (loop_free he hfree (dropCut_tbase ..) (dropCut_tbase ..)
        (obR := fun _ ↦ []) (vecBl_ne (cond_ne0 hc.1 : g 72 ≠ 0)) hA hm hpc rfl
        r2006.1 (hm.regs .rdi _ r2006.2) ww2006 e2011 e2011_cov).bind fun _ h ↦ s2011 hp he hmc h,
      trivial⟩

/-- `c2002` to `c2006`: the old claim's point. -/
theorem s2002 (hp : Placed WitnessProve.code k) (he : Entry c) (hfree : FreeSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c2002
      (LoopB c pl fun g ↦ vecBl (g 70) (g 71) ++ vecBl (g 72) (g 73)) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ At2 k c.m0 2008 (OutT c) NoH c2006
      (LoopB c pl fun g ↦ vecBl (g 72) (g 73)) g st' (rtRel (RelC c))) st :=
  At2.walk hp hA w2002 ⟨trivial, rfl, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ ↦ (loop_cdrop he hfree (dropCut_tbase ..) (dropCut_tbase ..) hA hm).1 hpc
        (cond_eq0 hc.1) wa2002 e2006a e2006a_cov,
      fun _ ⟨hm, hc, hpc⟩ ↦ (loop_cdrop he hfree (dropCut_tbase ..) (dropCut_tbase ..) hA hm).2 hpc
        (cond_ne0 hc.1) r2002.1 r2002.2 ww2002 e2006b e2006b_cov, trivial⟩

/-- **One iteration**: from the loop's head to `c1990`, the step counted, or a stop. -/
theorem iter_step (hp : Placed WitnessProve.code k) (he : Entry c)
    (hpl : ProveLayerSpec c.rt c.S c.X pl) (hfree : FreeSpec c.rt c.S) (hmc : MemcpySpec c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c1992 (LoopH c pl) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ At1990 c pl k g st' ∨ AtStop st') st :=
  (layer_step hp he hpl hA).bind fun _ h ↦ h.elim
    (fun h ↦ ((s2002 hp he hfree h).bind fun _ h ↦ s2006 hp he hfree hmc h).mono fun _ h ↦ .inl h)
    fun h ↦ .done _ (.inr h)

/-- `c2017` to `c2020`: the scratch's pads. -/
theorem s2017 (hp : Placed WitnessProve.code k) (he : Entry c) (hfree : FreeSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c2017 (LoopX c pl fun g ↦ [pdBl g]) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe)
      (fun st' ↦ At2 k c.m0 2008 (OutT c) NoH c2020 (LoopX c pl fun _ ↦ []) g st' (rtRel (RelC c))) st :=
  At2.walk hp hA w2017 ⟨rfl, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ ↦ x_free he hfree (dropCut_tbase ..) (dropCut_tbase ..)
      (ob := fun g ↦ [pdBl g]) (obR := fun _ ↦ []) rfl hA hm hpc rfl r2017.1
      (hm.regs .rdi _ r2017.2) ww2017 e2020 e2020_cov, trivial⟩

/-- What the loop reaches: `open`'s call, or a stop. -/
abbrev AtOpen (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (k : Nat) (st : MachineState) : Prop :=
  (∃ g, At2 k c.m0 2008 (OutT c) NoH c2032 (P2032 c pl) g st (rtRel (RelC c))) ∨ AtStop st

/-- **The test** at `c1990`: back to the head, the step below `depth`; or out of the loop to
`open`'s call. -/
theorem s1990 (hp : Placed WitnessProve.code k) (he : Entry c) (hfree : FreeSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c1990 (LoopA c pl) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      At2 k c.m0 2008 (OutT c) NoH c1992 (LoopH c pl) g st' (rtRel (RelC c)) ∨ AtOpen c pl k st') st := by
  have hd := depth_facts he
  refine At2.walk hp hA w1990 ⟨trivial, rfl, trivial, trivial⟩ ⟨fun _ ⟨hm, hc, hpc⟩ ↦ ?_,
    fun _ ⟨hm, hc, hpc⟩ ↦ ?_, fun _ ⟨hm, hc, hpc⟩ ↦ .done _ (.inl (loop_back he hA hm hpc
      (cond_varNe hc.1))), trivial⟩
  · -- the table's capacity `0`: none, the scratch's blocks of positive size
    exfalso
    have h0 := cond_and0 hc.1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsc, -⟩ := hA.p
    have := hsc.2.2.2.2.2.2.1
    simp only [tbOf] at this
    rw [show g 77 = 0 from h0] at this
    exact absurd this (by decide)
  · have h76 : (g 76).toNat = c.w.shape.depth := by
      have h3076 : g 30 = g 76 := cond_varEq hc.2.1
      rw [← h3076, hA.p.g30, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hX := at2_withP (P' := LoopX c pl fun g ↦ [tbBl g, pdBl g]) hA (hA.p.exit h76)
    exact ((x_free he hfree (dropCut_tbase ..) (dropCut_tbase ..) (ob := fun g ↦ [tbBl g, pdBl g])
      (obR := fun g ↦ [pdBl g]) rfl hX hm hpc rfl r1990.1 (hm.regs .rdi _ r1990.2) ww1990 e2017b
      e2017b_cov).bind fun _ h ↦ (s2017 hp he hfree h).bind fun _ h ↦
        move_step hp he h).mono fun _ h ↦ .inr (.inl h)

/-- **The layer loop**: from its head to `open`'s call, or a stop. -/
theorem loop_run (hp : Placed WitnessProve.code k) (he : Entry c)
    (hpl : ProveLayerSpec c.rt c.S c.X pl) (hfree : FreeSpec c.rt c.S) (hmc : MemcpySpec c.S) :
    ∀ n (g : Nat → BitVec 64) (st : MachineState), c.w.shape.depth - (g 76).toNat = n →
      At2 k c.m0 2008 (OutT c) NoH c1992 (LoopH c pl) g st (rtRel (RelC c)) →
      Eventually (step1 Host.exe) (AtOpen c pl k) st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g st hn hA
    have hlt := hA.p.2
    refine (iter_step hp he hpl hfree hmc hA).bind fun _ h ↦ h.elim (fun ⟨g', h76, h⟩ ↦ ?_)
      fun h ↦ .done _ (.inr h)
    refine (s1990 hp he hfree h).bind fun st2 h ↦ h.elim (fun h ↦ ?_) fun h ↦ .done _ h
    exact ih _ (by omega) g' st2 rfl h

/-- **From the layer loop's head to the return**: the loop, `open`'s call, the drops and the
return (`Done`), or a stop. -/
theorem tail_1992 (hp : Placed WitnessProve.code k) (he : Entry c)
    (hpl : ProveLayerSpec c.rt c.S c.X pl) (hfree : FreeSpec c.rt c.S) (hmc : MemcpySpec c.S)
    (hopen : OpenKSpec c.rt (c.S - 32) c.X) (hspan : SpanDropSpec c.rt c.S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH c1992 (LoopH c pl) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ Done c pl st' ∨ AtStop st') st :=
  (loop_run hp he hpl hfree hmc _ g st rfl hA).bind fun _ h ↦ h.elim
    (fun ⟨_, h⟩ ↦ (open_step hp he hopen h).bind fun _ h ↦ h.elim
      (fun h ↦ (tail_2046 hp he hfree hspan h).mono fun _ h ↦ .inl h) fun h ↦ .done _ (.inr h))
    fun h ↦ .done _ (.inr h)

end

end ProverX64V3Clmul.KeccakGkr.Prove
