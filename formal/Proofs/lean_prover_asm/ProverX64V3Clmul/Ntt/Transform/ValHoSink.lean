module

public import ProverX64V3Clmul.Ntt.Transform.ValHoEnd
public import ProverX64V3Clmul.Ntt.Transform.ValHoDone

/-!
# The hand-over's end: the sink's part (`hDone`)

`Call.ho_hout_of`'s `hDone`: across the hand-over's dispatch, the dispatches' facts with the window's blocks handed
to the sink (`Call.DoneAt.sink`), from the model's run (`Call.ho_model`).

- `Call.heapHead_offZ`: a byte of the job's heap at a head is none of what code that dispatches may write since the
  entry (`DispatchMem`), or it is in a block new and kept since the entry (`NewLive`): the head's `DoneAt`'s memory
  `e0` holds it.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters ProverX64V3Clmul.DispKit

@[expose] public section

section
variable [Host] {c : Call}

/-- **A byte of the job's heap at a head** (the runtime at `σc`, the scratches at `lines`), off `transform`'s stack
and the bytes a dispatch reads: in a block new since the entry or an old scratch line (`NewLive`), or else in a block
live at the entry, which is none of the runtime's, mapped, and apart from the entry's lines and cells, so none of
what code that dispatches may write (`DispatchMem`). -/
theorem Call.heapHead_offZ (h : Pre c) {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d0 : MachineData}
    (hJH : JobHeap σc c.T c.sc.tbs c.sc.off lines c.H d0.dmem) {q : BitVec 64}
    (hq : ProverAsm.Statement.Commit.X64.HeapAt c.H d0.dmem q) (hsr : ¬ scratchRet c.m0 c.S q)
    (hrd : ¬ DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q) :
    ¬ DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q ∨ NewLive c.σ σc c.T c.sc.lines lines q := by
  obtain ⟨b, hb, hin⟩ := hq
  obtain ⟨hlive, hoff⟩ := hJH b hb
  have hscr := (hoff q hin).2.2
  by_cases hnew : b ∉ c.σ.live ∨ ∃ i < c.T, b = lineBlock (c.sc.lines i)
  · exact .inr ⟨b, hlive, hnew, fun i hi he ↦ hscr i hi (.inr (he ▸ hin)), hin⟩
  refine .inl ?_
  simp only [not_or, not_not, not_exists, not_and] at hnew
  obtain ⟨hbl, hnl⟩ := hnew
  obtain ⟨e, hD0, -⟩ := h.doneAt_start
  obtain ⟨⟨-, ⟨hLown, hLdis, hLmap⟩, -⟩, -, hPR, -⟩ := hD0
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
  have hmap : (c.m0.dmem.get? (b.1 + BitVec.ofNat 64 i)).isSome := (hLmap b hbl).1 i hi
  have hunm : ¬ (c.m0.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone := fun h1 ↦ not_isNone_of_isSome hmap h1
  rintro (h1 | h1 | h1 | h1 | (⟨j, hj, h1 | h1⟩ | h1 | h1))
  · exact hsr (scratch_ret h1)
  · exact hLown b hbl i hi h1
  · exact hunm h1
  · exact hrd (.inl h1)
  · exact hscr j hj (.inl h1)
  · -- an entry line: live at the entry and apart from the block
    have hpos : 0 < (lineBlock (c.sc.lines j)).2 := by
      have := h1; unfold InRange at this; omega
    have hlb : lineBlock (c.sc.lines j) ∈ c.σ.live :=
      ((hPR.2.2.2.1 j hj).2.1) (Nat.pos_of_ne_zero fun h0 ↦ by
        rw [show (lineBlock (c.sc.lines j)).2 = lineBytes * (c.sc.lines j).2 from rfl, h0, Nat.mul_zero] at hpos
        exact absurd hpos (Nat.lt_irrefl 0))
    have : Std.Symm (fun b b' : BitVec 64 × Nat ↦ Apart b.1 b.2 b'.1 b'.2) :=
      ⟨fun _ _ h ↦ ProverAsm.Commit.X64.Apart.symm h⟩
    have hap := hLdis.forall hbl hlb (hnl j hj)
    exact not_both_of_apart hap (hLmap b hbl).2.1 (hLmap _ hlb).2.1 hin h1
  · exact hLown b hbl i hi h1
  · exact hunm h1


/-- **The sink's bytes are none of what code that dispatches may write since the entry, nor `transform`'s
writes** (`TransformPre`: `J` off the stack, `transform`'s writes and the bytes a dispatch reads, mapped, off the
runtime's state). -/
theorem Call.J_offZ (h : Pre c) {q : BitVec 64} (hJ : c.J q) :
    ¬ DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q ∧ ¬ c.Wr q := by
  obtain ⟨-, -, -, -, -, hsJ, hW, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, hDRJ, hAdm, -, -, -, -, hJm, -⟩ := h.pre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hJoff, -, -⟩ := hAdm
  obtain ⟨hown, -, hscr⟩ := hJoff q hJ
  have hunm : ¬ (c.m0.dmem.get? q).isNone := fun h1 ↦ not_isNone_of_isSome (hJm q hJ) h1
  refine ⟨?_, fun hw ↦ hW q (wr_tw hw) hJ⟩
  rintro (h1 | h1 | h1 | h1 | (⟨j, hj, h1⟩ | h1 | h1))
  · exact hsJ q (scratch_ret h1) hJ
  · exact hown h1
  · exact hunm h1
  · exact hDRJ q (.inl h1) hJ
  · exact hscr j hj h1
  · exact hown h1
  · exact hunm h1

/-- **A byte off `transform`'s stack, `IN_TASK` and the pool's memory is none the publication or the join
touch** (`PubSet`). -/
theorem Call.notPub {w0 : Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d0 : MachineData}
    (hI : HeadInv hoK (c.kctx w0) σc lines d0) (hStk : c.KitStk hoK (c.kctx w0) d0) {q : BitVec 64}
    (hsr : ¬ scratchRet c.m0 c.S q) (hit : q ≠ c.itA) (hpm : ¬ PoolMem c.pool c.wp c.T d0.dmem q) :
    ¬ PubSet hoK (c.kctx w0) d0 q := by
  rintro (h1 | h1 | ⟨-, h1⟩ | h1)
  · exact hit h1
  · exact hsr (hStk.ret (hI.fr.frame_stk h1))
  · exact hpm h1
  · exact hsr (hStk.ret (hI.fr.out_stack h1).1)

/-- **The publication leaves the sink's bytes and the heap's blocks**, so the heap at the hand-over's call is the
head's (`HeapReads`). -/
theorem Call.ho_pubJH (h : Pre c) {Sd w0 : Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d0 m : MachineData}
    (hH : c.HoHead Sd d0) (hD : DispatchRt c.rt c.σ σc c.pool c.wp c.cell c.T c.sc [] lines c.m0 d0)
    (hI : HeadInv hoK (c.kctx w0) σc lines d0) (hStk : c.KitStk hoK (c.kctx w0) d0)
    (hs1 : SameOutside d0.dmem m.dmem (PubSet hoK (c.kctx w0) d0)) :
    (∀ q, c.J q → m.dmem.get? q = d0.dmem.get? q) ∧
      (∀ q, ProverAsm.Statement.Commit.X64.HeapAt c.H d0.dmem q → m.dmem.get? q = d0.dmem.get? q) ∧
      c.H d0.dmem = c.H m.dmem := by
  obtain ⟨-, -, -, -, -, hsJ, hW, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, hDRJ, -⟩ := h.pre
  have pm : ∀ q, PoolMem c.pool c.wp c.T d0.dmem q → DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q :=
    fun q h1 ↦ .inl (hD.2.2.2.1 q h1)
  have pubJ : ∀ q, c.J q → m.dmem.get? q = d0.dmem.get? q := fun q hJ ↦ by
    have hit : q ≠ c.itA := fun he ↦ hW q ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)), by rw [he]; exact ProverX64V3Clmul.DispKit.inRange_self _⟩ hJ
    exact hs1 q (c.notPub hI hStk (fun h1 ↦ hsJ q h1 hJ) hit fun h1 ↦ hDRJ q (pm q h1) hJ)
  have pubH : ∀ q, ProverAsm.Statement.Commit.X64.HeapAt c.H d0.dmem q → m.dmem.get? q = d0.dmem.get? q :=
    fun q hq ↦ let ⟨n1, n2, n3⟩ := hH.heapOff q hq; hs1 q (c.notPub hI hStk n1 n2 fun h1 ↦ n3 (pm q h1))
  exact ⟨pubJ, pubH, h.heapReads _ _ fun p hp ↦
    (hp.elim (pubJ p) fun ⟨b, hb, hin⟩ ↦ pubH p ⟨b, hb, hin⟩).symm⟩

/-- The heap at the hand-over's call is the head's (`Call.ho_pubJH`). -/
theorem Call.ho_heapHead (h : Pre c) {Sd w0 : Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat}
    {d0 m : MachineData} (hH : c.HoHead Sd d0)
    (hD : DispatchRt c.rt c.σ σc c.pool c.wp c.cell c.T c.sc [] lines c.m0 d0)
    (hI : HeadInv hoK (c.kctx w0) σc lines d0) (hStk : c.KitStk hoK (c.kctx w0) d0)
    (hs1 : SameOutside d0.dmem m.dmem (PubSet hoK (c.kctx w0) d0)) : c.H d0.dmem = c.H m.dmem :=
  (c.ho_pubJH h hH hD hI hStk hs1).2.2

/-- **At the hand-over's call, the sink's bytes and the heap's blocks are as in the head's `DoneAt`'s memory
`e0`** (`Call.ho_model`'s `hm`): the publication leaves them (`Call.notPub`), the head holds `e0`'s there (off
what code that dispatches may write, or in blocks new and kept: `Call.J_offZ`, `Call.heapHead_offZ`; off
`transform`'s writes: the window is a region of the job's, the result and the source are argument regions), and
the heap is the same (`HeapReads`). -/
theorem Call.ho_mJH (h : Pre c) {Sd w0 : Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d0 m : MachineData}
    {e0 : DataMem} (hH : c.HoHead Sd d0)
    (hD : DispatchRt c.rt c.σ σc c.pool c.wp c.cell c.T c.sc [] lines c.m0 d0)
    (hSO : SameOutside e0 d0.dmem (fun p ↦ (DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 p ∧
      ¬ NewLive c.σ σc c.T c.sc.lines lines p) ∨ c.Wr p ∨ p = c.sc.tbs 0 + addrOf inTaskDtpoffLabel))
    (hJH : JobHeap σc c.T c.sc.tbs c.sc.off lines c.H d0.dmem)
    (hI : HeadInv hoK (c.kctx w0) σc lines d0) (hStk : c.KitStk hoK (c.kctx w0) d0)
    (hs1 : SameOutside d0.dmem m.dmem (PubSet hoK (c.kctx w0) d0)) :
    ∀ q, c.J q ∨ ProverAsm.Statement.Commit.X64.HeapAt c.H m.dmem q → m.dmem.get? q = e0.get? q := by
  obtain ⟨-, -, -, -, -, hsJ, hW, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, hDRJ, -⟩ := h.pre
  obtain ⟨pubJ, pubH, eH⟩ := c.ho_pubJH h hH hD hI hStk hs1
  -- the head holds `e0`'s bytes there
  have e0J : ∀ q, c.J q → d0.dmem.get? q = e0.get? q := fun q hJ ↦
    hSO q fun h1 ↦ h1.elim (fun h2 ↦ (c.J_offZ h hJ).1 h2.1) fun h2 ↦ h2.elim (c.J_offZ h hJ).2 fun he ↦
      hW q ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
        by rw [he]; exact ProverX64V3Clmul.DispKit.inRange_self _⟩ hJ
  have e0H : ∀ q, ProverAsm.Statement.Commit.X64.HeapAt c.H d0.dmem q → d0.dmem.get? q = e0.get? q := by
    intro q hq
    obtain ⟨n1, n2, n3⟩ := hH.heapOff q hq
    refine hSO q fun h1 ↦ ?_
    rcases h1 with ⟨h2, h3⟩ | h2 | h2
    · rcases c.heapHead_offZ h hJH hq n1 n3 with h4 | h4
      · exact h4 h2
      · exact h3 h4
    · obtain ⟨b, hb, hin⟩ := hq
      rcases h2 with h2 | h2 | h2
      · exact hH.heapArg q ⟨b, hb, hin⟩ (.inr (.inr (.inr (.inr h2))))
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
        exact hH.rest.2.2 b hb i hi ⟨_, Call.win_rs, h2⟩
      · exact hH.heapArg q ⟨b, hb, hin⟩ (.inr (.inr (.inr (.inl (by rw [h.r8]; exact h2)))))
    · exact n2 h2
  rintro q (hJ | hq)
  · rw [pubJ q hJ, e0J q hJ]
  · obtain ⟨b, hb, hin⟩ := hq
    rw [← eH] at hb
    rw [pubH q ⟨b, hb, hin⟩, e0H q ⟨b, hb, hin⟩]


/-- **At the hand-over's call the job is ready for the window**, each block fitting (`Call.ho_model`'s `hready`,
`hfit`): `Call.HoHead.pubAt`'s precondition and readiness, task `i`'s claim `⟨i, i + 1, 0⟩`. -/
theorem Call.ho_entryReady (h : Pre c) (hnf : c.plan.fusesRows = false) {Sd w0 : Nat} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {d0 m : MachineData} (hH : c.HoHead Sd d0)
    (hI : HeadInv hoK (c.kctx w0) σc lines d0)
    (hs1 : SameOutside d0.dmem m.dmem (PubSet hoK (c.kctx w0) d0))
    (hf1 : ∀ q, ¬ DispW hoK (c.kctx w0) d0 q → InRange (c.kctx w0).base hoK.fsz q → m.dmem.get? q = d0.dmem.get? q)
    (hk : Kept d0.dmem m.dmem) :
    c.preS m.dmem ∧ ∀ i < c.a.windowRows / 2 ^ c.kL, c.j.Fits c.kL (c.blkF i) (2 ^ c.kL * c.a.numNtts) m.dmem := by
  obtain ⟨hpre, -, hall, -⟩ := hH.pubAt hI hs1 hf1 hk
  unfold Call.hoPre at hpre
  refine ⟨hpre.1, fun i hi ↦ ?_⟩
  have hn : c.hoN = c.a.windowRows / 2 ^ c.kL := by
    show c.a.windowRows / 2 ^ c.hoArgs.lr = _
    rw [c.lr_kL hnf]
  have hr := (hall ⟨i, i + 1, 0⟩ ⟨Nat.lt_succ_self i, by show i + 1 ≤ c.hoN; omega, h.T_pos⟩ (Nat.zero_le _)).1
  exact (hr i le_rfl (Nat.lt_succ_self i)).2.1


/-- **A byte of the entry's safe kind is none the runtime could change at the hand-over's call**: none of the
runtime's, mapped and in no scratch at the entry, after the dispatches so far (`Call.DoneAt.rtMem`). -/
theorem Call.notRtMem_of {bs : List Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d0 m : MachineData}
    (hd : c.DoneAt bs σc lines d0) (hk : Kept d0.dmem m.dmem) {q : BitVec 64} (ho : ¬ c.σ.own q)
    (hm : (c.m0.dmem.get? q).isSome) (hscr : ¬ InRegions (c.sc.regions c.T) q) :
    ¬ RtMem σc c.T lines m.dmem q := by
  intro hr
  have hr0 : RtMem σc c.T lines d0.dmem q := by
    rcases hr with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl (isNone_of_kept hk h1))
    · exact .inr (.inr h1)
  rcases hd.rtMem hr0 with h1 | h1 | ⟨i, hi, h1⟩
  · exact ho h1
  · exact not_isNone_of_isSome hm h1
  · exact hscr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩

/-- **The hand-over's call's run, on either path**: the claims of a tiling of the tasks, in some order, up to `Same`,
outside the call's own bytes (`transform`'s stack, the pool's counter), the cells and what the runtime could change
at the call but for blocks new and kept; the job's heap in place, its new live blocks in the heap or a line, and
the heap gaining only blocks the call allocated or old lines it gave up (`HeapOld`). -/
def Call.HoRun (c : Call) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (σ' : RtState)
    (lines' : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  JobValLin c.T c.hoN c.hoEff c.j.Same
      (fun _ q ↦ hoK.Stk (c.kctx 0) q ∨ InRange (c.pool + BitVec.ofNat 64 poolCounter) 8 q) c.cellsF c.sc.tbs
      c.sc.off c.H σc lines σ' lines' m m' ∧ HeapOld c.H σc c.T lines lines' m m'

/-- **`Call.HoRun` on `drain`'s path**, from `drain`'s facts (`JobValLin`) and the heap gaining only blocks the
call allocated or old lines it gave up (`hOld`: `HoHeapOld`, a named hypothesis: `DrainPostAnyOrder` does not
state `HeapOld`, a statement gap that lane B drafts). -/
theorem Call.hoRun_drain {σc σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (hv : JobValLin c.T c.hoN c.hoEff c.j.Same
      (fun _ q ↦ hoK.Stk (c.kctx 0) q ∨ InRange (c.pool + BitVec.ofNat 64 poolCounter) 8 q) c.cellsF c.sc.tbs
      c.sc.off c.H σc lines σ' lines' m m')
    (hOld : HeapOld c.H σc c.T lines lines' m m') : c.HoRun σc lines σ' lines' m m' := ⟨hv, hOld⟩

/-- **`Call.HoRun` on the inline path** (`HandOver.hoVal`): the loop over all the tasks is the one claim
`⟨0, n, 0⟩`, its effect the claims' (`hoEff_eq`: the window holds the codeword at the call and is off the heap,
`Call.hoPre`), its stack the kit's frame's lowest `16` bytes and the callees', within the kit's call's stack. -/
theorem Call.hoRun_inl (h : Pre c) (hnf : c.plan.fusesRows = false) (hcomp : c.j.Composes c.J c.H)
    (hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p) (hpos : 0 < c.hoN) {w0 : Nat} {σc σ' : RtState}
    {lines lines' : Nat → BitVec 64 × Nat} {d0 m m' : MachineData} (hI : HeadInv hoK (c.kctx w0) σc lines d0)
    (hv : HandOver.hoVal c.hoArgs c.hoN
      (fun q ↦ InRange (c.kctx 0).base 16 q ∨ InRange (c.kctx 0).lo ((c.kctx 0).S - 8) q) σc lines σ' lines' m m')
    (hpre : c.hoPre m.dmem) : c.HoRun σc lines σ' lines' m m' := by
  obtain ⟨⟨dd, hdd, hso⟩, hjh, hold, hnl, -⟩ := hv
  obtain ⟨-, ⟨-, hw⟩, hoff⟩ := hpre
  have hmem : winRegion c.a.w c.a.numNtts c.a.windowRows ∈ c.hoArgs.rs := Call.win_rs
  have he : loopEff c.hoArgs.body ⟨0, c.hoN, 0⟩ m.dmem = runClaims c.hoEff [⟨0, c.hoN, 0⟩] m.dmem := by
    show loopEff (fun i d ↦ c.j.eff (c.a.firstRow + i * 2 ^ c.hoArgs.lr)
      (handRows c.a.numNtts c.a.firstRow c.hoArgs.lr i (winBuf d c.a.w c.a.numNtts c.a.firstRow)) d) _ m.dmem = _
    rw [hoEff_eq hcomp (fun p hp ↦ h.win_off_J hp) (fun p hp ↦ hFrs p ⟨_, hmem, hp⟩) (le_refl _)
      (M := fun r l ↦ codewordAt c.a.N c.a.start c.a.lane r l) hw (fun p hp hh ↦ hoff p hh ⟨_, hmem, hp⟩)]
    unfold loopEff Call.hoEff claimEff TransformArgs.blockEff handRows blockRows runClaims
    rw [c.lr_kL hnf]
    rfl
  have ht : Tiles c.T 0 c.hoN [⟨0, c.hoN, 0⟩] := ⟨rfl, hpos, le_refl _, h.T_pos, le_refl _⟩
  refine ⟨⟨⟨[⟨0, c.hoN, 0⟩], [⟨0, c.hoN, 0⟩], dd, ht, List.Perm.refl _, he ▸ hdd, fun q hq ↦ hso q fun h1 ↦ ?_⟩,
    hjh, hnl⟩, hold⟩
  rcases h1 with (h2 | h2) | h2
  · change InRange (c.kctx w0).base 16 q at h2
    have hf : hoK.fsz = 640 := rfl
    exact hq (.inl (.inl (show hoK.Stk (c.kctx w0) q from hI.fr.frame_stk (by
      unfold InRange at h2 ⊢; rw [hf]; omega))))
  · change InRange (c.kctx w0).lo ((c.kctx w0).S - 8) q at h2
    exact hq (.inl (.inl (show hoK.Stk (c.kctx w0) q from (hI.fr.out_stack h2).1)))
  · exact hq (.inr (.inr h2))

/-- **`hDone`**: across the hand-over's dispatch whose call is `drain`'s (`JobValLin`), the
dispatches' facts with the window's blocks handed to the sink (`Call.DoneAt.sink`), the model's memory from
`Call.ho_model`, from the call's run in the common form `Call.HoRun` (`hpath`: `Call.hoRun_inl` on the inline path,
`Call.hoRun_drain` on `drain`'s). -/
theorem Call.ho_doneDrain (h : Pre c) (hS : fsz + 8 ≤ c.S) (hF : c.FreshOff) (hnf : c.plan.fusesRows = false)
    {x : HoLinW} (hx : c.HoLinOk x) {Out : BitVec 64 → Prop} (hseq : SinkSeq c.j c.J c.H Out) (hst : c.j.Steps)
    (hdvd : 2 ^ c.kL ∣ c.a.firstRow) (hrows : c.a.windowRows % 2 ^ c.kL = 0)
    (hpos : 0 < c.a.windowRows / 2 ^ c.kL) {Sd w0 k : Nat} {σc σ' : RtState}
    {lines lines' : Nat → BitVec 64 × Nat} {d0 : MachineData} {st : MachineState}
    (hH : c.HoHead Sd d0) (hd : c.DoneAt [] σc lines d0) (hJH : c.HeapAt σc lines d0)
    (hI : HeadInv hoK (c.kctx w0) σc lines d0) (hStk : c.KitStk hoK (c.kctx w0) d0)
    (hA : AtDoneK hoK k (c.kctx w0) σc lines (c.hoBf σc lines d0) c.hoValK d0 σ' lines' st)
    (hpath : ∀ m m', c.hoValK σc lines σ' lines' m m' → c.hoPre m.dmem → c.HoRun σc lines σ' lines' m m') :
    ∃ bs, c.DoneAt bs σ' lines' st.data ∧ c.HeapAt σ' lines' st.data ∧
      Blocks c.a.firstRow c.a.windowRows c.kL bs := by
  have hd' := hd
  obtain ⟨e0, hD0, hSame0, hSO0, hK0⟩ := hd'
  obtain ⟨-, -, -, hPR0, -, hsJ, hW, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, hSP, -, -, hIDP, -, -, -, hSA, hDRJ, hAdm, -, -, -, -, hJm, -⟩ := h.pre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hJoff, -, -⟩ := hAdm
  have hD2 := c.ho_dispatchRt h hF hH hd hI hStk hA
  obtain ⟨m, m', hv, -, hE⟩ := hA.eff
  obtain ⟨⟨⟨cs, π, dd, ht, hp, hdd, hso⟩, hjh', hnl⟩, hOld⟩ :=
    hpath m m' hv (hH.pubAt hI hE.s1 hE.f1 hE.k1).1
  obtain ⟨hready, hfit⟩ := c.ho_entryReady h hnf hH hI hE.s1 hE.f1 hE.k1
  have hn : c.hoN = c.a.windowRows / 2 ^ c.kL := by
    show c.a.windowRows / 2 ^ c.hoArgs.lr = _
    rw [c.lr_kL hnf]
  rw [hn] at ht
  obtain ⟨e, G, hSe, hGm, hGJ, hSOe, hBlk⟩ := c.ho_model hx hseq hst hSame0
    (c.ho_mJH h hH hD0 hSO0 hJH.1 hI hStk hE.s1) hready hfit hdvd hrows hpos ht hp hdd
  -- the kit's stack is `transform`'s stack and return address
  have kst : ∀ {q}, hoK.Stk (c.kctx 0) q ↔ scratchRet c.m0 c.S q := (Pre.kstk_iff hS rfl 0)
  have pm : ∀ q, PoolMem c.pool c.wp c.T d0.dmem q → DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q :=
    fun q h1 ↦ .inl (hD0.2.2.2.1 q h1)
  -- bytes none the runtime could change at the call: the stack, the pool's memory, `IN_TASK`
  have rtStk : ∀ q, scratchRet c.m0 c.S q → ¬ RtMem σc c.T lines m.dmem q := fun q hq ↦
    let hs := h.safe_stack hq; c.notRtMem_of hd hE.k1 hs.own hs.mapped hs.scr
  have rtPool : ∀ q, PoolMem c.pool c.wp c.T d0.dmem q → ¬ RtMem σc c.T lines m.dmem q := fun q hq ↦ by
    have hq0 := hD0.2.2.2.1 q hq
    obtain ⟨-, hown, -, hsc⟩ := hSA.2.2.2 q (.inl hq0)
    exact c.notRtMem_of hd hE.k1 hown (hPR0.2.1.pool.2.2.2.2.2.2.2.2.2.2.2.1 q hq0)
      fun h1 ↦ hsc (h1.elim fun r hr ↦ ⟨r, List.mem_append_left _ hr.1, hr.2⟩)
  have mI : (c.itA, 1) ∈ c.rs ev tb := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  have rtIt : ¬ RtMem σc c.T lines m.dmem c.itA := by
    have hin : InRange c.itA 1 c.itA := by unfold InRange; simp
    obtain ⟨-, hown, -, hscr, -⟩ := h.rs_off hR hSP hSA mI hin
    have hm := hIDP.2.2.2.2.1 0 (by decide)
    rw [show c.sc.tbs 0 + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 0 = c.itA from BitVec.add_zero _] at hm
    exact c.notRtMem_of hd hE.k1 hown hm hscr
  have cntPool : ∀ q, InRange (c.pool + BitVec.ofNat 64 poolCounter) 8 q → PoolMem c.pool c.wp c.T d0.dmem q :=
    fun q h1 ↦ .inl (cnt_pool h1)
  -- the heap's blocks at the call are the head's
  have eH : c.H d0.dmem = c.H m.dmem := c.ho_heapHead h hH hD0 hI hStk hE.s1
  -- the heap's blocks after the call: none of the call's own bytes, the cells, IN_TASK, the pool's memory
  have HM : ∀ q, ProverAsm.Statement.Commit.X64.HeapAt c.H m'.dmem q →
      ¬ scratchRet c.m0 c.S q ∧ ¬ PoolMem c.pool c.wp c.T d0.dmem q ∧ q ≠ c.itA ∧ ¬ c.cellsF q ∧
        ¬ (RtMem σc c.T lines m.dmem q ∧ ¬ NewLive σc σ' c.T lines lines' q) := by
    rintro q ⟨b, hb, hin⟩
    obtain ⟨hlive', hoff'⟩ := hjh' b hb
    have cells' : ¬ c.cellsF q := fun ⟨i, hi, hc⟩ ↦ (hoff' q hin).2.2 i hi (.inl hc)
    have viaRt : RtMem σc c.T lines m.dmem q → NewLive σc σ' c.T lines lines' q →
        ¬ scratchRet c.m0 c.S q ∧ ¬ PoolMem c.pool c.wp c.T d0.dmem q ∧ q ≠ c.itA ∧ ¬ c.cellsF q ∧
          ¬ (RtMem σc c.T lines m.dmem q ∧ ¬ NewLive σc σ' c.T lines lines' q) := fun hr hN ↦
      ⟨fun h1 ↦ rtStk q h1 hr, fun h1 ↦ rtPool q h1 hr, fun he ↦ rtIt (he ▸ hr), cells', fun h1 ↦ h1.2 hN⟩
    rcases hOld b hb with hbm | hnot | ⟨i, hi, he, hnl'⟩
    · -- a block of the head's heap
      rw [← eH] at hbm
      obtain ⟨n1, n2, n3⟩ := hH.heapOff q ⟨b, hbm, hin⟩
      obtain ⟨hlive, hoff⟩ := hJH.1 b hbm
      refine ⟨n1, fun h1 ↦ n3 (pm q h1), n2, cells', fun ⟨hr, _⟩ ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
      rcases hr with h1 | h1 | ⟨j, hj, h1⟩
      · exact (hoff _ hin).1 h1
      · exact not_isNone_of_isSome (hE.k1 _ ((hD0.1.2.1.2.2 b hlive).1 i hi)) h1
      · exact (hoff _ hin).2.2 j hj (.inr h1)
    · -- a block the call allocated
      exact viaRt (hE.step.2.2.2.2.2 b hlive' hnot q hin)
        ⟨b, hlive', .inl hnot, fun k hk he ↦ (hoff' q hin).2.2 k hk (.inr (he ▸ hin)), hin⟩
    · -- an old line the call gave up
      exact viaRt (.inr (.inr ⟨i, hi, he ▸ hin⟩)) ⟨b, hlive', .inr ⟨i, hi, he⟩, hnl', hin⟩
  -- the sink's bytes: none of the call's own bytes, the cells, nor what the runtime could change
  have JS : ∀ q, c.J q → ¬ scratchRet c.m0 c.S q ∧ ¬ PoolMem c.pool c.wp c.T d0.dmem q ∧ q ≠ c.itA ∧
      ¬ c.cellsF q ∧ ¬ RtMem σc c.T lines m.dmem q := fun q hJ ↦ by
    obtain ⟨hown, -, hsc⟩ := hJoff q hJ
    refine ⟨fun h1 ↦ hsJ q h1 hJ, fun h1 ↦ hDRJ q (pm q h1) hJ, fun he ↦ hW q ⟨_, List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), by rw [he]; unfold InRange; simp⟩ hJ,
      fun ⟨i, hi, hc⟩ ↦ hsc i hi (.inl hc), c.notRtMem_of hd hE.k1 hown (hJm q hJ) fun ⟨r, hr, hin⟩ ↦ ?_⟩
    obtain ⟨i, hi, hr'⟩ := List.mem_flatMap.mp hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact hsc i (List.mem_range.mp hi) (.inl hin)
    · exact hsc i (List.mem_range.mp hi) (.inr hin)
  -- off the call's own bytes, the cells and what the runtime could change, `drain`'s memory is the claims'
  have soOff : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ PoolMem c.pool c.wp c.T d0.dmem q → ¬ c.cellsF q →
      ¬ (RtMem σc c.T lines m.dmem q ∧ ¬ NewLive σc σ' c.T lines lines' q) → m'.dmem.get? q = dd.get? q :=
    fun q h1 h2 h3 h4 ↦ hso q fun h ↦ h.elim (fun h' ↦ h'.elim (fun h5 ↦ h1 (kst.mp h5)) fun h5 ↦ h2 (cntPool q h5))
      fun h' ↦ h'.elim h3 h4
  have eHd : c.H m'.dmem = c.H dd := h.heapReads _ _ fun p hp ↦ by
    rcases hp with hJ | ⟨b, hb, hin⟩
    · obtain ⟨n1, n2, -, n4, n5⟩ := JS p hJ
      exact soOff p n1 n2 n4 fun h ↦ n5 h.1
    · obtain ⟨n1, n2, -, n4, n5⟩ := HM p ⟨b, hb, hin⟩
      exact soOff p n1 n2 n4 n5
  -- `transform`'s view: the end is `m'` off `IN_TASK`, the stack and the pool's memory
  have stm' : ∀ q, q ≠ c.itA → ¬ scratch c.m0 c.S q → ¬ PoolMem c.pool c.wp c.T d0.dmem q →
      st.data.dmem.get? q = m'.dmem.get? q := by
    intro q hit hs hpm
    by_cases hP : PubSet hoK (c.kctx w0) d0 q
    · rcases hP with h1 | h1 | ⟨-, h1⟩ | h1
      · exact absurd h1 hit
      · obtain ⟨-, hfr, hdw⟩ := (hStk q (hI.fr.frame_stk h1)).resolve_left hs
        exact hE.f3 q hdw hfr
      · exact absurd h1 hpm
      · obtain ⟨-, hfr, hdw⟩ := (hStk q (hI.fr.out_stack h1).1).resolve_left hs
        exact hE.f3 q hdw hfr
    · exact hE.s3 q hP
  have md0 : ∀ q, q ≠ c.itA → ¬ scratch c.m0 c.S q → ¬ PoolMem c.pool c.wp c.T d0.dmem q →
      m.dmem.get? q = d0.dmem.get? q := by
    intro q hit hs hpm
    by_cases hP : PubSet hoK (c.kctx w0) d0 q
    · rcases hP with h1 | h1 | ⟨-, h1⟩ | h1
      · exact absurd h1 hit
      · obtain ⟨-, hfr, hdw⟩ := (hStk q (hI.fr.frame_stk h1)).resolve_left hs
        exact hE.f1 q hdw hfr
      · exact absurd h1 hpm
      · obtain ⟨-, hfr, hdw⟩ := (hStk q (hI.fr.out_stack h1).1).resolve_left hs
        exact hE.f1 q hdw hfr
    · exact hE.s1 q hP
  -- the claims keep a byte off `J`, `Fresh` and the cells
  have clKeep : ∀ q, ¬ c.J q → ¬ c.j.Fresh q → ¬ c.cellsF q → dd.get? q = m.dmem.get? q := fun q hJ hFq hc ↦ by
    have hB : ∀ d, ¬ x.B d q := fun d hb ↦ hFq (hx.hB d q hb)
    rw [hx.hu.agree _ _ hdd q (hB _) (hB _) fun hp ↦ (hx.hP q hp).elim hJ fun h' ↦ h'.elim hFq hc]
    exact runClaims_get_off hx.hcf.1 (fun cl hw ↦ hJ (hx.hWJ cl q hw)) hB π m.dmem
  -- the head holds `e0`'s bytes off what the dispatches may write
  have d0e0 : ∀ q, ¬ c.Wr q → q ≠ c.itA → (¬ DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q ∨
      NewLive c.σ σc c.T c.sc.lines lines q) → d0.dmem.get? q = e0.get? q := fun q hw hit hq ↦
    hSO0 q fun h1 ↦ h1.elim (fun ⟨h2, h3⟩ ↦ hq.elim (· h2) h3) fun h2 ↦ h2.elim hw hit
  have eqS : c.H m'.dmem = c.H st.data.dmem := h.heapReads _ _ fun p hp ↦ by
      rcases hp with hJ | ⟨b, hb, hin⟩
      · obtain ⟨n1, n2, n3, -, -⟩ := JS p hJ
        exact (stm' p n3 (fun h1 ↦ n1 (scratch_ret h1)) n2).symm
      · obtain ⟨n1, n2, n3, -, -⟩ := HM p ⟨b, hb, hin⟩
        exact (stm' p n3 (fun h1 ↦ n1 (scratch_ret h1)) n2).symm
  have hJH' : JobHeap σ' c.T c.sc.tbs c.sc.off lines' c.H st.data.dmem := fun b hb ↦
    hjh' b (by rw [eqS]; exact hb)
  obtain ⟨hDn, hHp⟩ : c.DoneAt (c.hoBs π) σ' lines' st.data ∧ c.HeapAt σ' lines' st.data := by
    refine Call.DoneAt.sink h hd hD2 hA.same.1 hSe (fun q hit hw hdm hs hpm hc hrt ↦ ?_) hJH' ?_
    · -- a byte the facts state: `e`'s
      have hc' : ¬ c.cellsF q := fun ⟨i, hi, h1⟩ ↦ hc i hi h1
      have rtm : RtMem σc c.T lines m.dmem q → RtMem σc c.T lines d0.dmem q := by
        rintro (h1 | h1 | h1)
        · exact .inl h1
        · exact .inr (.inl (isNone_of_kept hE.k1 h1))
        · exact .inr (.inr h1)
      by_cases hK0 : scratchRet c.m0 c.S q
      · -- `transform`'s return address: kept by the dispatch, the claims and the model
        obtain ⟨-, hfr, hdw⟩ := (hStk q (kst.mpr hK0)).resolve_left hs
        have hsafe := h.safe_stack hK0
        have hmq : m.dmem.get? q = d0.dmem.get? q := hE.f1 q hdw hfr
        have hm'm : m'.dmem.get? q = m.dmem.get? q := hE.s2 q fun h1 ↦ by
          rcases h1 with h1 | h1 | ⟨-, h1⟩ | h1 | h1
          · exact hdw (.inr (.inl h1))
          · exact hdw (.inr (.inr (.inr (.inr h1))))
          · exact hpm (.inl h1)
          · rcases h1 with hJ | hHp | ⟨i, hi, h2⟩ | ⟨-, -, -, h2, -⟩
            · exact hsJ q hK0 hJ
            · exact (hH.heapOff q hHp).1 hK0
            · exact hc i hi h2
            · exact h2 hK0
          · exact rtStk q hK0 h1
        have hdd' := clKeep q (fun hJ ↦ hsJ q hK0 hJ) (hF q hsafe.mapped (.inl hK0)) hc'
        have hd0e0 := d0e0 q hw hit (.inl fun h1 ↦ by
          rcases h1 with h1 | h1 | h1 | h1 | (⟨j, hj, h1 | h1⟩ | h1 | h1)
          · exact hs h1
          · exact hsafe.own h1
          · exact not_isNone_of_isSome hsafe.mapped h1
          · exact hsafe.reads (.inl h1)
          · exact hsafe.scr ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_cons_self⟩, h1⟩
          · exact hsafe.scr ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
              List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
          · exact hsafe.own h1
          · exact not_isNone_of_isSome hsafe.mapped h1)
        rw [hE.f3 q hdw hfr, hm'm, ← hdd']
        exact hSOe q fun hg ↦ hGm q hg (hmq.trans hd0e0)
      · rw [stm' q hit hs hpm, soOff q hK0 hpm hc' fun ⟨h1, h2⟩ ↦ h2 (hrt (rtm h1))]
        by_cases hJHd : c.J q ∨ ProverAsm.Statement.Commit.X64.HeapAt c.H dd q
        · exact hSOe q fun hg ↦ hJHd.elim (hGJ q hg).1 (hGJ q hg).2
        · refine hSOe q fun hg ↦ hGm q hg ?_
          rw [md0 q hit hs hpm]
          refine d0e0 q hw hit ?_
          by_cases hDM : DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q
          · rcases hdm with h1 | ⟨b, hb, hold, hnl', hin⟩
            · exact absurd hDM h1
            · by_cases hbc : b ∈ σc.live ∧ ∀ i < c.T, b ≠ lineBlock (lines i)
              · exact .inr ⟨b, hbc.1, hold, hbc.2, hin⟩
              · exfalso
                have hnew : b ∉ σc.live ∨ ∃ i < c.T, b = lineBlock (lines i) := by
                  by_cases h1 : b ∈ σc.live
                  · exact .inr (Classical.byContradiction fun hn ↦ hbc ⟨h1, fun i hi he ↦ hn ⟨i, hi, he⟩⟩)
                  · exact .inl h1
                rcases hnl b hb hnew with h2 | ⟨i, hi, he⟩
                · exact hJHd (.inr ⟨b, by rw [← eHd]; exact h2, hin⟩)
                · exact hnl' i hi he
          · exact .inl hDM
    · -- the heap's blocks at the end: off the pool's memory
      intro b hb q hin hpm
      rw [← eqS] at hb
      exact (HM q ⟨b, hb, hin⟩).2.1 (hD2.2.2.2.1 q hpm)

  exact ⟨c.hoBs π, hDn, hHp, hBlk⟩


/-- **`Call.ho_hout_of`'s `hDone`**: `Call.ho_doneDrain` at the head's chosen runtime and scratches (`Call.hoRt`),
the call's run on either path (`Call.hoRun_inl`, `Call.hoRun_drain`). Named: `hOld` (`HoHeapOld`, `drain`'s path
only). -/
theorem Call.ho_done (hS : fsz + 8 ≤ c.S) (hF : c.FreshOff)
    {x : HoLinW} (hx : c.HoLinOk x) (hcomp : c.j.Composes c.J c.H) (hst : c.j.Steps)
    (hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p) {Sd k : Nat}
    (hOld : ∀ σc lines σ' lines' (m m' : MachineData), JobValLin c.T c.hoN c.hoEff c.j.Same
      (fun _ q ↦ hoK.Stk (c.kctx 0) q ∨ InRange (c.pool + BitVec.ofNat 64 poolCounter) 8 q) c.cellsF c.sc.tbs
      c.sc.off c.H σc lines σ' lines' m m' → HeapOld c.H σc c.T lines lines' m m') :
    ∀ w0 σc lines σ' lines' (d0 : MachineData) (st : MachineState), c.plan.fusesRows = false →
      c.HoHd (c.kctx w0) σc lines d0 → c.HoHead Sd d0 → HeadInv hoK (c.kctx w0) σc lines d0 → c.KitStk hoK (c.kctx w0) d0 →
      AtDoneK hoK k (c.kctx w0) σc lines (c.hoBfD d0) c.hoValK d0 σ' lines' st →
      ∃ bs, c.DoneAt bs σ' lines' st.data ∧ c.HeapAt σ' lines' st.data ∧
        Blocks c.a.firstRow c.a.windowRows c.kL bs := by
  intro w0 σc lines σ' lines' d0 st hnf hHd hH hI hStk hA
  obtain ⟨h, -, hrl, hd, hJH, -, -⟩ := hHd
  obtain ⟨hle, -, hdh, hdf, -⟩ := h.ho_nums hnf
  have hkl : c.hoArgs.lr = c.kL := c.lr_kL hnf
  rw [hkl] at hle hdh hdf
  have hdvd : 2 ^ c.kL ∣ c.a.firstRow := hdf
  have hrows : c.a.windowRows % 2 ^ c.kL = 0 := Nat.mod_eq_zero_of_dvd hdh
  have hpos : 0 < c.a.windowRows / 2 ^ c.kL := by
    rw [h.win_dom hnf]
    exact Nat.div_pos (Nat.pow_le_pow_right (by decide) hle) (Nat.two_pow_pos _)
  have hBf : c.hoBfD d0 = c.hoBf σc lines d0 := by unfold Call.hoBfD; rw [← hrl]
  rw [hBf] at hA
  have hn : 0 < c.hoN := by
    show 0 < c.a.windowRows / 2 ^ c.hoArgs.lr
    rw [c.lr_kL hnf]; exact hpos
  refine c.ho_doneDrain h hS hF hnf hx (SinkSeq.of_composes hcomp h.heapReads (fun _ hp ↦ h.win_off_J hp)
      (fun p hp ↦ hFrs p ⟨_, Call.win_rs, hp⟩)) hst hdvd hrows hpos hH hd hJH hI hStk hA
    fun m m' hv hpre ↦ ?_
  rcases hv with hv | hv
  · exact c.hoRun_drain hv (hOld _ _ _ _ _ _ hv)
  · exact c.hoRun_inl h hnf hcomp hFrs hn hI hv hpre


/-- **The hand-over's segment with its end's sink part discharged** (`Call.seg_hoE` with `hDone` from
`Call.ho_done`). Remaining: `Call.seg_hoK`'s named hypotheses, `hcomp`, `hst` (`SinkJob.Steps`), `hfin`'s side
conditions, `hOld` (`HoHeapOld`, `drain`'s path). -/
theorem Call.seg_hoD {k Sd Sw : Nat} (hk : Placed AdditiveNttF64Transform.code k) (h : Pre c) {rt : Runtime}
    {S Ss : Nat} {cell tb : BitVec 64} {o : Nat} (hc : c.Of rt S Ss cell tb o)
    (hdl : DrainSpecLinearizable c.rt Sd c.cell c.sc.off)
    (hho : HandOverSpec c.rt Sd c.Ss c.cell c.sc.tbs c.sc.off) (hw : FutexWakeSpec Sw)
    (hSd : Sd + drainFrame + 8 + fsz ≤ c.S) (hSw : Sw + 8 + fsz ≤ c.S) (hSs : c.Ss + 32 ≤ Sd)
    (hslot : ∀ p, InRange c.slotA 8 p → ¬ c.J p) (hs4 : c.SlotR4)
    {x : HoLinW} (hx : c.HoLinOk x) (hg : c.HoGuard)
    (hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p) (hF : c.FreshOff)
    (hJA : ∀ q, c.J q → ¬ InRange (off (rspOf c.m0) 8) 8 q ∧ ¬ InRange (reg c.m0 .rdx) 33 q ∧
      ¬ InRange (reg c.m0 .rsi) 48 q)
    (hFA : ∀ q, c.ArgR q → (c.m0.dmem.get? q).isSome → ¬ c.j.Fresh q)
    (hHead : ∀ g st, At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st → c.HoHead Sd st.data)
    (hSR : ∀ g st w0 st', At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st →
      AtDrain hoK k (c.kctx w0) c.hoN Sd st.data st' →
      StepsRealized c.rt Sd c.T c.sc.tbs c.sc.off c.hoJob c.cell x.L x.O x.steps x.l0 c.j.Same c.j.Inv
        c.hoArgs.Jc c.hoReady c.cellsF (c.hoRt st.data).1 (c.hoRt st.data).2 c.H st'.data)
    (hcomp : c.j.Composes c.J c.H) (hst : c.j.Steps)
    (hfin : ∀ pool f z, pool.threads = c.T → ∀ d, c.WinAt (c.s4 pool f z) d → c.WinAt c.final d)
    (hOld : ∀ σc lines σ' lines' (m m' : MachineData), JobValLin c.T c.hoN c.hoEff c.j.Same
      (fun _ q ↦ hoK.Stk (c.kctx 0) q ∨ InRange (c.pool + BitVec.ofNat 64 poolCounter) 8 q) c.cellsF c.sc.tbs
      c.sc.off c.H σc lines σ' lines' m m' → HeapOld c.H σc c.T lines lines' m m') :
    SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c1231 c1417 := by
  have hS : fsz + 8 ≤ c.S := by unfold drainFrame at hSd; omega
  exact c.seg_hoE hk h hc hdl hho hw hSd hSw hSs hslot hs4 hx hg hFrs hF hJA hFA hHead hSR hcomp hfin
    (c.ho_done hS hF hx hcomp hst hFrs hOld)

end

end

end ProverX64V3Clmul.Ntt.Transform
