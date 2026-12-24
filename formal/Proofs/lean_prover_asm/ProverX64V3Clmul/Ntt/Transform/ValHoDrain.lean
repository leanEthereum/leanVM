module

public import ProverX64V3Clmul.Ntt.Transform.ValHoLin

/-!
# `drain`'s contract for the hand-over's job

`Call.ho_drain`: `drain`'s linearizable contract in the kit's form (`kit_drain_lin`) for the hand-over's job
(`Call.hoJob`), its trampoline's contract from `HandOverSpec` (`Call.ho_jobSpec`), its output's bytes
`Call.hoBf` (`Call.hoBf_drain`), its run's precondition `Call.hoPre` and its readiness `Call.hoReady`.

The job-level facts:
- `HoLinW`, `Call.HoLinOk`: the witnesses and facts of `TransformPre`'s `SinkAdmissible` on its linearizable
  branch (the renaming `B`, `P`, the footprints `W`, `R`, the steps, the atomic words), with the held draft R1'(a)
  rev 6's additions (the blocks the claims allocate in `Fresh`, the renamed words in `J`, `Fresh` or the cells,
  each step's footprint and heap growth). A named hypothesis: the race-free branch is not covered here.
- `Call.ho_readySteps`: `ReadySteps` on the sink's invariant and `Call.hoReady`, from the sink's `ReadySteps` by
  `readySteps_lift_gen` (the guard `Call.hoG` kept along the run: the steps keep the job's regions while the heap is
  off them, and the heap grows only into `Fresh`, off the regions).
- `Call.HoGuard`: the guard kept by the sink's `Same` and by a change of the workers' `SCRATCH` cells (a named
  hypothesis: the heap off the regions is not kept by `Same` for every sink, a statement gap).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.DispKit

@[expose] public section

/-- **The witnesses of `SinkAdmissible`'s linearizable branch.** -/
structure HoLinW where
  B : DataMem → BitVec 64 → Prop
  P : BitVec 64 → Prop
  W : Claim → BitVec 64 → Prop
  R : Claim → BitVec 64 → Prop
  Loc : Type
  steps : Claim → List (DataMem × Loc → DataMem × Loc)
  l0 : Claim → Loc
  L : DataMem → List (BitVec 64 × Nat)
  O : List (BitVec 64 × Nat)

namespace Call
variable [Kraken.Labels] (c : Call)

/-- The workers' `SCRATCH` cells: the job's thread-local memory (`SinkAdmissible`'s `Free`). -/
abbrev cellsF (q : BitVec 64) : Prop := ∃ i < c.T, InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q

/-- `SinkAdmissible`'s precondition of the run: the sink's job ready for the window. -/
abbrev preS : DataMem → Prop :=
  c.j.Ready c.a.firstRow c.a.windowRows c.kL (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane)

/-- **The hand-over's run's precondition**: `SinkAdmissible`'s, the regions' words, the window holding the
codeword's rows, the heap off the regions. -/
def hoPre (d : DataMem) : Prop :=
  c.preS d ∧ (c.hoArgs.Env d ∧ c.WinCode d) ∧ ∀ p, ProverAsm.Statement.Commit.X64.HeapAt c.H d p → ¬ InRegions c.hoArgs.rs p

/-- **`SinkAdmissible`'s linearizable branch** at the witnesses `x` (`TransformPre`), with the held draft R1'(a)
rev 6's additions (`hB`, `hP`, `stepW`, `stepH`). A named hypothesis. -/
structure HoLinOk (x : HoLinW) : Prop where
  hu : UpToBlocks c.hoEff c.j.Same x.B x.P
  hcf : ConfinedB c.hoEff x.W x.R x.B c.cell
  hBH : ∀ d p, x.B d p → ∃ b ∈ c.H d, InRange b.1 b.2 p
  hif : InvFrameB c.j.Inv x.W x.B
  his : InvSame c.j.Same c.j.Inv
  hrsm : ReadySame c.j.Same (c.a.claimReady c.j c.kL)
  hff : FreeFrame c.hoEff c.j.Inv (c.a.claimReady c.j c.kL) c.cellsF
  hWJ : ∀ cl p, x.W cl p → c.J p
  hrs : ReadySteps c.preS c.j.Inv x.l0 (c.a.claimReady c.j c.kL) x.steps (c.a.windowRows / 2 ^ c.kL)
  hlin : Linearizable c.preS c.j.Same x.steps x.l0 c.hoEff c.T
  hL : ∀ d, AlignedWords (x.L d)
  hO : AlignedWords x.O
  hB : ∀ d p, x.B d p → c.j.Fresh p
  hP : ∀ p, x.P p → c.J p ∨ c.j.Fresh p ∨ c.cellsF p
  stepW : ∀ cl, ∀ f ∈ x.steps cl, ∀ s, SameOutside s.1 (f s).1 (fun p ↦ x.W cl p ∨ x.B (f s).1 p)
  stepH : ∀ cl, ∀ f ∈ x.steps cl, ∀ s p, ProverAsm.Statement.Commit.X64.HeapAt c.H (f s).1 p → ProverAsm.Statement.Commit.X64.HeapAt c.H s.1 p ∨ c.j.Fresh p

/-- **The readiness's guard kept by the sink's `Same` and by a change of the `SCRATCH` cells.** A named
hypothesis: the regions' words and the window follow from rev 6's renaming (`P` in `J`, `Fresh` or the cells,
`B` in `Fresh`, both off the regions), but the heap off the regions does not, for a sink whose heap reads `J`. -/
structure HoGuard : Prop where
  same : ∀ d d', c.j.Same d d' → c.hoG d → c.hoG d'
  free : ∀ d d', c.hoG d → Kept d d' → SameOutside d d' c.cellsF → c.hoG d'

end Call

section
variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
/-- The window's words are a region of the job's. -/
theorem Call.win_rs : winRegion c.a.w c.a.numNtts c.a.windowRows ∈ c.hoArgs.rs := by
  simp only [HandOver.HoArgs.rs, List.mem_cons, List.not_mem_nil, or_false]
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))

omit [Kraken.Labels] in
/-- **`ReadySteps` for the hand-over's job on the linearizable route**: from the sink's `ReadySteps` (`HoLinOk`),
the guard kept along the run (`HandOver.HoArgs.readySteps_lift_gen`): a step writes only its footprint (in `J`) and the blocks it
allocates (in `Fresh`), both off the job's regions (`hJrs`, `hFrs`), and the heap grows only into `Fresh`. -/
theorem Call.ho_readySteps (hnf : c.plan.fusesRows = false) {x : HoLinW} (hx : c.HoLinOk x)
    (hJrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.J p) (hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p) :
    ReadySteps c.hoPre c.j.Inv x.l0 c.hoReady x.steps c.hoN := by
  have hn : c.a.windowRows / 2 ^ c.kL = c.hoN := by
    show _ = c.a.windowRows / 2 ^ c.hoArgs.lr
    rw [c.lr_kL hnf]
  have hrs := hx.hrs
  rw [hn] at hrs
  obtain ⟨Q, h0, hQI, hQs, hR⟩ := HandOver.HoArgs.readySteps_lift_gen (E := fun d ↦ c.hoArgs.Env d ∧ c.WinCode d)
    (H := c.H) (X := InRegions c.hoArgs.rs) (Fresh := c.j.Fresh) hrs
    (fun d d' ⟨he, hw⟩ hag ↦ ⟨he.of_agree hag, fun r hr l hl ↦
      (winBuf_congr (fun p hp ↦ hag p ⟨_, Call.win_rs, hp⟩) hr hl).trans (hw r hr l hl)⟩)
    (fun cl _ f hf s _ p hp ↦ hx.stepW cl f hf s p fun hw ↦ hw.elim (fun hw ↦ hJrs p hp (hx.hWJ cl p hw))
      fun hb ↦ hFrs p hp (hx.hB _ p hb))
    (fun cl _ f hf s p hh ↦ hx.stepH cl f hf s p hh) hFrs
  refine ⟨Q, h0, fun s hq ↦ (hQI s hq).1, hQs, fun cl cl' hc hc' hap f hf s hq hrg ↦
    ⟨hR cl cl' hc hc' hap f hf s hq hrg.1, ?_⟩⟩
  obtain ⟨-, ⟨he, hw⟩, ho⟩ := hQI _ (hQs cl' hc' f hf s hq)
  exact ⟨he, hw, ho⟩

end

section
variable [Host] {c : Call}

/-- **`drain`'s contract for the hand-over's job** (`kit_drain_lin`), with `Sd` bytes of stack for the claims, at
a dispatch's head after the dispatches so far (`Call.DoneAt`): from `DrainSpecLinearizable`, `HandOverSpec`,
`SinkAdmissible`'s linearizable branch with rev 6 (`HoLinOk`), the guard's facts (`HoGuard`), the sink's call slot
off `J` (`hslot`, rev 3's (4)), `Fresh` off the job's regions (`hFrs`, rev 3's (3)) and off the bytes the
dispatches keep (`Call.FreshOff`, rev 3's (3) and rev 5's (B)), all named. -/
theorem Call.ho_drain (h : Pre c) {rt : Runtime} {S Ss : Nat} {cell tb : BitVec 64} {off : Nat}
    (hc : c.Of rt S Ss cell tb off) (hnf : c.plan.fusesRows = false) {Sd : Nat}
    (hd : DrainSpecLinearizable c.rt Sd c.cell c.sc.off)
    (hho : HandOverSpec c.rt Sd c.Ss c.cell c.sc.tbs c.sc.off) (hSd : c.Ss + 32 ≤ Sd)
    (hslot : ∀ p, InRange c.slotA 8 p → ¬ c.J p) {x : HoLinW} (hx : c.HoLinOk x) (hg : c.HoGuard)
    (hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p) (hF : c.FreshOff) {bs : List Nat} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hd0 : c.DoneAt bs σc lines d) (w0 : Nat) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd c.T c.hoJob c.cell 0 w0 m ∧
        DrainInLin c.rt Sd c.T c.sc.tbs c.sc.off c.hoJob c.cell x.L x.O x.steps x.l0 c.j.Same c.hoPre c.j.Inv
          c.hoArgs.Jc c.hoReady c.cellsF c.H c.j.Fresh (c.hoBf σc lines d) σc lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        (c.hoBf σc lines d) c.rt σc c.T c.sc.tbs c.sc.off lines
        (JobValLin c.T c.hoJob.tasks c.hoEff c.j.Same (c.hoBf σc lines d) c.cellsF c.sc.tbs c.sc.off c.H) m m') :=
  kit_drain_lin hd hx.hu (c.ho_jobSpec h hc hnf hho hSd hslot)
    (fun d d' hag ↦ h.heapReads d d' fun p hp ↦ hag p (hp.imp_left .inr)) hx.hcf hx.hif
    (c.ho_readySteps hnf hx (Call.ho_rsJ h hslot) hFrs) hx.his
    (fun cl d d' hs ⟨hr, hgd⟩ ↦ ⟨hx.hrsm cl d d' hs hr, hg.same d d' hs hgd⟩)
    ⟨hx.hff.inv, fun cl d d' ⟨hr, hgd⟩ hk hso ↦ ⟨hx.hff.ready cl d d' hr hk hso, hg.free d d' hgd hk hso⟩,
      hx.hff.eff⟩
    hx.hL hx.hO ⟨hx.hlin.1, fun cl n cs ht ι hι d hp ↦ hx.hlin.2 cl n cs ht ι hι d hp.1⟩
    (c.hoBf_drain h hF hd0 hx.hWJ hx.hB hx.hP)

end

end

end ProverX64V3Clmul.Ntt.Transform
