module

public import ProverX64V3Clmul.Ntt.Transform.ValHoHead
public import ProverX64V3Clmul.Runtime.StepsKit.Kit

/-!
# The hand-over's trampoline realizes its claims' steps (`StepsRealized` at `drain`'s entry)

`Call.ho_stepsRealized`: `drain`'s `StepsRealized` for the hand-over's job, from the kit for a trampoline that calls
the sink once a block (`StepsKit.TrampSteps.stepsRealized`). The sink's part is `SinkAdmissible`'s linearizable
branch at the witnesses `x` (`Call.HoReal`: the sink's code realizes its claims' steps, `SinkStepsRealized`). The
trampoline's part is named (`Call.HoTramp`): for the sink's witnesses, the closure's own code (`StepsKit.Own`) with
`TrampSteps`' fields. Among them `carry` and `stableCall` are pending the decision on `SinkCodeSteps`
(`drafts/sinkcodesteps-segrt.diff`, owner the sink's provider); the others are the closure's own code
(`TwiddlesAdditiveNttF64Closure0.code`) confined to its access sets, its boundaries and the representation's
envelope.

`Call.seg_hoS`: `Call.seg_hoH` with `hSR` from `Call.ho_stepsRealized`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime.StepsKit (SinkW Own TrampSteps)

@[expose] public section

section
variable [Host] {c : Call}

/-- **The sink's code realizes the hand-over's claims' steps** (`SinkAdmissible`'s linearizable branch at the
witnesses `x`, with `TransformPre`'s numbers: the window's blocks of `2^kL` rows, each handed its finished rows). -/
abbrev Call.HoReal (c : Call) (x : HoLinW) : Prop :=
  SinkStepsRealized Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T (c.a.windowRows / 2 ^ c.kL) c.a.firstRow c.kL
    (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) x.L x.O x.steps x.l0 c.preS c.j.Same

/-- **The hand-over's trampoline's part of `StepsRealized`** (named), with `Sd` bytes of stack for the claims, the
runtime and the scratches at `σc` and `lines`, `drain` entered from `m`: for each realization `w` of the sink's
claims' steps, the closure's own code `o` meets `TrampSteps`' fields. -/
def Call.HoTramp (c : Call) (Sd : Nat) (x : HoLinW) (σc : RtState) (lines : Nat → BitVec 64 × Nat)
    (m : MachineData) : Prop :=
  ∀ w : SinkW x.Loc, SinkCodeSteps Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T c.hoJob.tasks c.a.firstRow c.kL
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) x.L x.O x.steps w.bsteps x.l0 c.preS c.j.Same w.Rep
      w.Bl w.Rd w.Wr w.segs w.At →
    ∃ o : Own x.Loc, TrampSteps c.rt Sd c.T c.sc.tbs c.sc.off c.hoJob c.cell x.L x.O x.steps x.l0 c.j.Same c.j.Inv
      c.hoArgs.Jc c.hoReady c.cellsF σc lines c.H m c.Ss c.a.sink c.j c.J c.a.firstRow c.kL
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) c.preS w o

/-- The hand-over's job's tasks are the window's blocks of `2^kL` rows, rows not fused. -/
theorem Call.hoJob_tasks (hnf : c.plan.fusesRows = false) : c.hoJob.tasks = c.a.windowRows / 2 ^ c.kL := by
  show c.a.windowRows / 2 ^ c.hoArgs.lr = _
  rw [c.lr_kL hnf]

/-- **`StepsRealized` at `drain`'s entry for the hand-over's job**: the sink's realization (`Call.HoReal`) and the
trampoline's part (`Call.HoTramp`), by `TrampSteps.stepsRealized`. -/
theorem Call.ho_stepsRealized (hnf : c.plan.fusesRows = false) {Sd : Nat} {x : HoLinW} (hR : c.HoReal x)
    {σc : RtState} {lines : Nat → BitVec 64 × Nat} {m : MachineData} (hT : c.HoTramp Sd x σc lines m) :
    StepsRealized c.rt Sd c.T c.sc.tbs c.sc.off c.hoJob c.cell x.L x.O x.steps x.l0 c.j.Same c.j.Inv
      c.hoArgs.Jc c.hoReady c.cellsF σc lines c.H m := by
  obtain ⟨bsteps, Rep, Bl, Rd, Wr, segs, At, hsk⟩ := hR
  rw [← c.hoJob_tasks hnf] at hsk
  obtain ⟨o, ho⟩ := hT ⟨bsteps, Rep, Bl, Rd, Wr, segs, At⟩ hsk
  exact ho.stepsRealized

/-- **The hand-over's segment with `StepsRealized` at `drain`'s entry reduced** (`Call.seg_hoH` with `hSR` from
`Call.ho_stepsRealized`). Remaining in its place: the sink's realization (`hR`, `SinkAdmissible`'s linearizable
branch at `x`) and the trampoline's part at `drain`'s entry (`hT`, `Call.HoTramp`). -/
theorem Call.seg_hoS {k Sd Sw : Nat} (hk : Placed AdditiveNttF64Transform.code k) (h : Pre c) {rt : Runtime}
    {S Ss : Nat} {cell tb : BitVec 64} {o : Nat} (hc : c.Of rt S Ss cell tb o)
    (hdl : DrainSpecLinearizable c.rt Sd c.cell c.sc.off)
    (hho : HandOverSpec c.rt Sd c.Ss c.cell c.sc.tbs c.sc.off) (hw : FutexWakeSpec Sw)
    (hSd : Sd + drainFrame + 8 + fsz ≤ c.S) (hSw : Sw + 8 + fsz ≤ c.S) (hSs : c.Ss + 32 ≤ Sd)
    (hslot : ∀ p, InRange c.slotA 8 p → ¬ c.J p) (hs4 : c.SlotR4) (hsW : ∀ p, InRange c.slotA 8 p → ¬ c.Wr p)
    {x : HoLinW} (hx : c.HoLinOk x) (hg : c.HoGuard) (hR : c.HoReal x)
    (hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p) (hF : c.FreshOff)
    (hJA : ∀ q, c.J q → ¬ InRange (off (rspOf c.m0) 8) 8 q ∧ ¬ InRange (reg c.m0 .rdx) 33 q ∧
      ¬ InRange (reg c.m0 .rsi) 48 q)
    (hFA : ∀ q, c.ArgR q → (c.m0.dmem.get? q).isSome → ¬ c.j.Fresh q)
    (hHh : ∀ g st, At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st → c.HoHeapHd st.data)
    (hT : ∀ g st w0 st', At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st →
      AtDrain hoK k (c.kctx w0) c.hoN Sd st.data st' →
      c.HoTramp Sd x (c.hoRt st.data).1 (c.hoRt st.data).2 st'.data)
    (hOld : ∀ σc lines σ' lines' (m m' : MachineData), JobValLin c.T c.hoN c.hoEff c.j.Same
      (fun _ q ↦ hoK.Stk (c.kctx 0) q ∨ InRange (c.pool + BitVec.ofNat 64 poolCounter) 8 q) c.cellsF c.sc.tbs
      c.sc.off c.H σc lines σ' lines' m m' → HeapOld c.H σc c.T lines lines' m m') :
    SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c1231 c1417 :=
  c.seg_hoH hk h hc hdl hho hw hSd hSw hSs hslot hs4 hsW hx hg hFrs hF hJA hFA hHh
    (fun g st w0 st' hA hA' ↦ by
      obtain ⟨⟨-, hb⟩, -⟩ := hA.p
      have hnf : c.plan.fusesRows = false := (hb.seg.2.2.2.1 rfl : c.HoAt g).2.2.2.2.2.2.2.1
      exact c.ho_stepsRealized hnf hR (hT g st w0 st' hA hA')) hOld

end

end

end ProverX64V3Clmul.Ntt.Transform
