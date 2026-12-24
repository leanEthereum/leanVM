module

public import ProverX64V3Clmul.Ntt.Transform.ValHoEnd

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

/-- **At the hand-over's call, the sink's bytes and the heap's blocks are as in the head's `DoneAt`'s memory
`e0`** (`Call.ho_model`'s `hm`): the publication leaves them (`Call.notPub`), the head holds `e0`'s there (off
what code that dispatches may write, or in blocks new and kept: `Call.J_offZ`, `Call.heapHead_offZ`; off
`transform`'s writes: the window is a region of the job's, the result and the source are argument regions), and
the heap is the same (`HeapReads`). -/
theorem Call.ho_mJH (h : Pre c) {Sd w0 : Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d0 m : MachineData}
    {e0 : DataMem} (hH : c.HoHead Sd d0)
    (hD : DispatchRt c.rt c.σ σc c.pool c.wp c.cell c.T c.sc [] lines c.m0 d0)
    (hSO : SameOutside e0 d0.dmem (fun p ↦ (DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 p ∧
      ¬ NewLive c.σ σc c.T c.sc.lines lines p) ∨ c.Wr p))
    (hJH : JobHeap σc c.T c.sc.tbs c.sc.off lines c.H d0.dmem)
    (hI : HeadInv hoK (c.kctx w0) σc lines d0) (hStk : c.KitStk hoK (c.kctx w0) d0)
    (hs1 : SameOutside d0.dmem m.dmem (PubSet hoK (c.kctx w0) d0)) :
    ∀ q, c.J q ∨ ProverAsm.Statement.Commit.X64.HeapAt c.H m.dmem q → m.dmem.get? q = e0.get? q := by
  obtain ⟨-, -, -, -, -, hsJ, hW, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, hDRJ, -⟩ := h.pre
  have pm : ∀ q, PoolMem c.pool c.wp c.T d0.dmem q → DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q :=
    fun q h1 ↦ .inl (hD.2.2.2.1 q h1)
  -- the publication leaves the sink's bytes and the head's heap
  have pubJ : ∀ q, c.J q → m.dmem.get? q = d0.dmem.get? q := fun q hJ ↦ by
    have hit : q ≠ c.itA := fun he ↦ hW q ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)), by rw [he]; exact ProverX64V3Clmul.DispKit.inRange_self _⟩ hJ
    exact hs1 q (c.notPub hI hStk (fun h1 ↦ hsJ q h1 hJ) hit fun h1 ↦ hDRJ q (pm q h1) hJ)
  have pubH : ∀ q, ProverAsm.Statement.Commit.X64.HeapAt c.H d0.dmem q → m.dmem.get? q = d0.dmem.get? q :=
    fun q hq ↦ let ⟨n1, n2, n3⟩ := hH.heapOff q hq; hs1 q (c.notPub hI hStk n1 n2 fun h1 ↦ n3 (pm q h1))
  -- the head holds `e0`'s bytes there
  have e0J : ∀ q, c.J q → d0.dmem.get? q = e0.get? q := fun q hJ ↦
    hSO q fun h1 ↦ h1.elim (fun h2 ↦ (c.J_offZ h hJ).1 h2.1) (c.J_offZ h hJ).2
  have e0H : ∀ q, ProverAsm.Statement.Commit.X64.HeapAt c.H d0.dmem q → d0.dmem.get? q = e0.get? q := by
    intro q hq
    obtain ⟨n1, -, n3⟩ := hH.heapOff q hq
    refine hSO q fun h1 ↦ ?_
    rcases h1 with ⟨h2, h3⟩ | h2
    · rcases c.heapHead_offZ h hJH hq n1 n3 with h4 | h4
      · exact h4 h2
      · exact h3 h4
    · obtain ⟨b, hb, hin⟩ := hq
      rcases h2 with h2 | h2 | h2
      · exact hH.heapArg q ⟨b, hb, hin⟩ (.inr (.inr (.inr (.inr h2))))
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
        exact hH.rest.2.2 b hb i hi ⟨_, Call.win_rs, h2⟩
      · exact hH.heapArg q ⟨b, hb, hin⟩ (.inr (.inr (.inr (.inl (by rw [h.r8]; exact h2)))))
  -- the heap at the call is the head's
  have eH : c.H d0.dmem = c.H m.dmem := h.heapReads _ _ fun p hp ↦
    (hp.elim (pubJ p) fun ⟨b, hb, hin⟩ ↦ pubH p ⟨b, hb, hin⟩).symm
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

end

end

end ProverX64V3Clmul.Ntt.Transform
