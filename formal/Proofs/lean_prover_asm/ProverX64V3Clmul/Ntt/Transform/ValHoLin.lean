module

public import ProverX64V3Clmul.Ntt.Transform.ValHoCov
public import ProverX64V3Clmul.Ntt.Transform.ValLinT
public import ProverX64V3Clmul.Ntt.HandOver.Lift

/-!
# The hand-over's job on the linearizable route: its contract in the kit's form

`drain`'s linearizable contract (`kit_drain_lin`) takes the job's trampoline contract (`JobSpecInLive`) with the
claims' effect of `TransformPre`'s `SinkAdmissible` (`claimEff` of the blocks' effects on the model's rows,
`Call.hoEff`), the sink's invariant `j.Inv` (which `SinkAdmissible` frames, `InvFrameB`), and a readiness that the
steps keep (`ReadySteps`). `HandOverSpec` states the hand-over's job with its own invariant (`HoArgs.Inv`: the
regions' words, the call slot, the sink's invariant, the heap off the regions), its own readiness (`HoArgs.Ready`:
the rows read from the window) and the effect on the rows read from the window. This file turns the one into the
other:

- `Call.hoReady`: the readiness `SinkAdmissible` states (`claimReady`) with a guard `Call.hoG`: the regions' words
  (`HoArgs.Env`), the window holding the codeword's rows (`Call.WinCode`), the heap off the regions (`HoArgs.HeapOff`);
  the invariant's clauses that `InvFrameB` cannot frame are carried in the readiness (route (i), as the deep pass's);
- `Call.ho_jobSpec`: `JobSpecInLive` for `j.Inv`, `Call.hoReady` and `Call.hoEff` from `HandOverSpec` at
  `Call.hoArgs` (`JobSpecInLive.weaken2`, `hoEff_eq`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.DispKit

@[expose] public section

namespace Call
variable [Kraken.Labels] (c : Call)

/-- The hand-over's task count: the window's rows by `2^log_rows`. -/
abbrev hoN : Nat := c.hoArgs.held / 2 ^ c.hoArgs.lr

/-- The hand-over's job (the kit's, at any worker index). -/
abbrev hoJob : Job := hoK.job (c.kctx 0) c.hoN

/-- The claims' effect `SinkAdmissible` states: the blocks' effects on the model's rows. -/
abbrev hoEff : Claim → DataMem → DataMem := claimEff (c.a.blockEff c.j c.kL)

/-- **The window holds the codeword's rows.** -/
def WinCode (d : DataMem) : Prop :=
  ∀ r < c.a.windowRows, ∀ l < c.a.numNtts,
    winBuf d c.a.w c.a.numNtts c.a.firstRow (c.a.firstRow + r) l = codewordAt c.a.N c.a.start c.a.lane (c.a.firstRow + r) l

/-- **The readiness's guard**: the regions' words, the window holding the codeword's rows, the heap off the
regions. -/
def hoG (d : DataMem) : Prop := c.hoArgs.Env d ∧ c.WinCode d ∧ c.hoArgs.HeapOff d

/-- **The hand-over's readiness on the linearizable route**: `SinkAdmissible`'s (`claimReady`) and the guard. -/
def hoReady (cl : Claim) (d : DataMem) : Prop := c.a.claimReady c.j c.kL cl d ∧ c.hoG d

end Call

section
variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
/-- Not fusing rows, the hand-over's `log_rows` is the sink's block size. -/
theorem Call.lr_kL (hnf : c.plan.fusesRows = false) : c.hoArgs.lr = c.kL := by
  show c.plan.logHandoverRows c.T = c.a.blockLog c.T
  rw [ProverAsm.Contract.Commit.BlockLog.blockLog_eq]
  unfold ProverAsm.Contract.Commit.BlockLog.chosen
  simp only [show (ProverAsm.Model.Ntt.Plan.new c.T c.a.N c.a.numNtts c.a.start).fusesRows = false from hnf,
    Bool.false_eq_true, ↓reduceIte]

omit [Kraken.Labels] in
/-- A block's rows of the codeword are the window's on a memory that holds them. -/
theorem Call.handRows_code (hnf : c.plan.fusesRows = false) {d : DataMem} (hw : c.WinCode d) {i : Nat}
    (hi : i < c.hoN) :
    handRows c.a.numNtts c.a.firstRow c.hoArgs.lr i (winBuf d c.a.w c.a.numNtts c.a.firstRow) =
      blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane (c.a.firstRow + i * 2 ^ c.kL) := by
  rw [handRows_winBuf (M := fun r l ↦ codewordAt c.a.N c.a.start c.a.lane r l) hw hi, c.lr_kL hnf]
  unfold handRows blockRows
  simp only [Nat.add_assoc]

end

section
variable [Host] {c : Call}

/-- **The hand-over's job on the linearizable route** (`JobSpecInLive` for the sink's invariant, `Call.hoReady` and
`Call.hoEff`), from `HandOverSpec` with `Sd` bytes of stack for the claims, `transform`'s call (`Call.Of`), the
sink's call slot off `J` (`hslot`, the held draft R1'(a) rev 3's (4)). -/
theorem Call.ho_jobSpec (h : Pre c) {rt : Runtime} {S Ss : Nat} {cell tb : BitVec 64} {off : Nat}
    (hc : c.Of rt S Ss cell tb off) (hnf : c.plan.fusesRows = false) {Sd : Nat}
    (hho : HandOverSpec c.rt Sd c.Ss c.cell c.sc.tbs c.sc.off) (hSd : c.Ss + 32 ≤ Sd)
    (hslot : ∀ p, InRange c.slotA 8 p → ¬ c.J p) :
    JobSpecInLive c.rt Sd c.T c.sc.tbs c.sc.off c.hoJob c.cell c.j.Inv c.hoArgs.Jc c.hoReady c.hoEff c.j.Same c.H
      c.j.Fresh (LiveInHeap c.T c.H) := by
  obtain ⟨-, hlr, hdh, hdf, hfh⟩ := h.ho_nums hnf
  have hs := hc.sink
  rw [← hc.hrt, ← hc.hSs] at hs
  have hctx : SinkCallCtx c.rt c.Ss c.a.sink c.j c.J c.H c.hoArgs.rs
      (InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts))) :=
    ⟨hs, hc.steps, c.ho_seq h hc.composes.1 hc.composes.2, Call.ho_rsJ h hslot⟩
  have hj : JobSpecInLive c.rt Sd c.T c.sc.tbs c.sc.off ⟨c.hoArgs.env, addrOf handOverVtableLabel,
      c.a.windowRows / 2 ^ c.hoArgs.lr, vtEntry handOverVtableLabel⟩ c.cell c.hoArgs.Inv c.hoArgs.Jc c.hoArgs.Ready
      (loopEff c.hoArgs.body) c.j.Same c.H c.j.Fresh (LiveInHeap c.T c.H) := hho c.T c.a.numNtts c.a.firstRow c.a.windowRows c.hoArgs.lr c.hoArgs.env c.hoArgs.e c.hoArgs.clp
    c.hoArgs.hs c.hoArgs.view c.a.w c.hoArgs.pf c.hoArgs.pl c.a.sink c.j c.J c.H hlr hdh hdf hfh hSd
    (Call.ho_nw h) h.heapReads hctx
  have hjob : c.hoJob = ⟨c.hoArgs.env, addrOf handOverVtableLabel, c.a.windowRows / 2 ^ c.hoArgs.lr,
      vtEntry handOverVtableLabel⟩ := by
    show (⟨hoK.e (c.kctx 0), _, _, _⟩ : Job) = _
    rw [← Call.ho_envEq (g := fun _ ↦ c.tpB) rfl rfl]
    rfl
  rw [hjob]
  refine JobSpecInLive.weaken2 hj (fun cl d hcl hinv ⟨hr, hE, hw, hH⟩ ↦ ⟨?_, fun i h1 h2 ↦ ?_⟩)
    fun cl d hcl _ ⟨_, _, hw, hH⟩ ↦ ?_
  · exact HandOver.HoArgs.inv_iff.mpr ⟨hE, hinv, hH⟩
  · have hi : i < c.hoN := Nat.lt_of_lt_of_le h2 hcl.2.1
    obtain ⟨n1, n2, n3⟩ := hr i h1 h2
    have e := c.handRows_code hnf hw hi
    rw [← c.lr_kL hnf] at n1 n2 n3 e
    refine ⟨n1, n2, ?_⟩
    show c.j.Pre (c.a.firstRow + i * 2 ^ c.hoArgs.lr)
      (handRows c.a.numNtts c.a.firstRow c.hoArgs.lr i (winBuf d c.a.w c.a.numNtts c.a.firstRow)) d
    rw [e]
    exact n3
  · have hcs : cl.stop ≤ c.hoN := hcl.2.1
    have hmem : winRegion c.a.w c.a.numNtts c.a.windowRows ∈ c.hoArgs.rs := by
      simp only [HandOver.HoArgs.rs, List.mem_cons, List.not_mem_nil, or_false]
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))
    show loopEff (fun i d ↦ c.j.eff (c.a.firstRow + i * 2 ^ c.hoArgs.lr)
      (handRows c.a.numNtts c.a.firstRow c.hoArgs.lr i (winBuf d c.a.w c.a.numNtts c.a.firstRow)) d) cl d = _
    rw [hoEff_eq hc.composes.1 (fun p hp ↦ h.win_off_J hp) hc.composes.2 hcs
      (M := fun r l ↦ codewordAt c.a.N c.a.start c.a.lane r l) hw (fun p hp hh ↦ hH p hh ⟨_, hmem, hp⟩)]
    unfold loopEff Call.hoEff claimEff TransformArgs.blockEff handRows blockRows
    rw [c.lr_kL hnf]

end

end

end ProverX64V3Clmul.Ntt.Transform
