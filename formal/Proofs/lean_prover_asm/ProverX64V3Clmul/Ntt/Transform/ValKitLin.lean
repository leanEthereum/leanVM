module

public import ProverX64V3Clmul.Ntt.Transform.ValKit
public import ProverX64V3Clmul.Ntt.Transform.ValPre

/-!
# The kit's calls' contracts for a linearizable job

`kit_drain` (`ValKit`) gives `drain`'s contract in the kit's `DispPost` shape for a race-free job. A job whose claims
call the sink (the deep pass's, the hand-over's) takes the pool's other route: `drain`'s contract for linearizable
jobs (`DrainSpecLinearizable`), with the trampoline's code realizing the claims' steps (`StepsRealized`) among
`drain`'s premises. `kit_drain_lin` gives `drain`'s contract from it, `kit_tramp_lin` the trampoline's from the job's
(`JobSpecInLive` at `LiveInHeap`), both with the facts `JobValLin`: on the output's bytes `Bf` (but the job's
thread-local memory `Free` and the memory the runtime could change) memory is the claims of a tiling in some order
up to `Same`, the job's heap is in place, and a block new and kept is in the heap or a scratch line.

What the call is handed beyond `DrainPre` (`DrainInLin`, `TrampInLin`) is the pool's precondition on the job, with
the call's stack (and `drain`'s counter) off the output's bytes.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.DispKit

@[expose] public section

section
variable [Kraken.Labels]

/-- **What a linearizable job's dispatch did, for its site** (`DispPost`'s `Val`), from `m` (the runtime at `σ`, the
scratches at `lines`) to `m'` (at `σ'`, `lines'`): on the output's bytes `Bf` but the job's thread-local memory
`Free` and the memory the runtime could change at `m`, memory is the claims of a tiling of the `n` tasks among `T`
workers in some order, up to `Same`, and so on the blocks new and kept (`NewLive`) but `Free` and the pool's counter
(their contents are the claims'); the job's heap `H` in place; each block new and kept in the heap or a scratch
line (`NewLiveIn` with the heap). -/
def JobValLin (T n : Nat) (eff : Claim → DataMem → DataMem) (Same : DataMem → DataMem → Prop)
    (Bf Free : BitVec 64 → Prop) (tbs : Nat → BitVec 64) (off : Nat) (H : DataMem → List (BitVec 64 × Nat))
    (σ : RtState) (lines : Nat → BitVec 64 × Nat) (σ' : RtState)
    (lines' : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  (∃ cs π d, Tiles T 0 n cs ∧ π.Perm cs ∧ Same d (runClaims eff π m.dmem) ∧
    (∀ q, Bf q → ¬ Free q → ¬ RtMem σ T lines m.dmem q → m'.dmem.get? q = d.get? q) ∧
    ∀ q, NewLive σ σ' T lines lines' q → ¬ Free q →
      ¬ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q → m'.dmem.get? q = d.get? q) ∧
  JobHeap σ' T tbs off lines' H m'.dmem ∧ NewLiveIn σ σ' T lines lines' (H m'.dmem)

/-- A byte of a block new and kept after a runtime step was memory the runtime could change. -/
theorem RtStep.newLive_rtMem {rt : Runtime} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {σ σ' : RtState}
    {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData} (hst : RtStep rt T tbs off σ lines σ' lines' m m')
    {q : BitVec 64} (h : NewLive σ σ' T lines lines' q) : RtMem σ T lines m.dmem q := by
  obtain ⟨b, hb, hnew, -, hin⟩ := h
  rcases hnew with hn | ⟨i, hi, rfl⟩
  · exact hst.2.2.2.2.2 b hb hn q hin
  · exact .inr (.inr ⟨i, hi, hin⟩)

/-- A byte of the call's stack and return address off the runtime's state is none the runtime could change. -/
theorem not_rtMem_stk {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {m : MachineData} {S : Nat} {q : BitVec 64} (hsk : StackOk m S)
    (hoff : OffRt σ T tbs off lines q) (hq : scratchRet m S q) : ¬ RtMem σ T lines m.dmem q := by
  have hmap : (m.dmem.get? q).isSome := by
    have := hsk.2.2 _ hq
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  rintro (h | h | ⟨i, hi, h⟩)
  · exact hoff.1 h
  · exact not_isNone_of_isSome hmap h
  · exact hoff.2.2 i hi (.inr h)

/-- **`drain`'s precondition beyond `DrainPre`** for a linearizable job, with `Sd` bytes of stack for the claims,
the runtime at `σ` and the scratches at `lines`: the pool's linearizable contract's on the job (from its counter at
`0`, from memory in `Pre`, the trampoline's code realizing the claims' steps), and `drain`'s stack and the pool's
counter off the output's bytes `Bf`. -/
def DrainInLin [Host] (rt : Runtime) (Sd T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (cell : BitVec 64) (L : DataMem → List (BitVec 64 × Nat)) (O : List (BitVec 64 × Nat)) {Loc : Type}
    (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc)
    (Same : DataMem → DataMem → Prop) (Pre Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) (Free : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat))
    (Fresh Bf : BitVec 64 → Prop) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  Pre m.dmem ∧ Inv m.dmem ∧ AllReady T job 0 Ready m.dmem ∧ HeapPre (Sd + drainFrame) σ T tbs off lines H m ∧
    RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
    (∀ p, J p ∨ scratchRet m (Sd + drainFrame) p → OffRt σ T tbs off lines p) ∧
    (∀ p, scratchRet m (Sd + drainFrame) p → ¬ J p) ∧
    (∀ p, InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 p → ¬ J p) ∧
    StepsRealized rt Sd T tbs off job cell L O steps l0 Same Inv J Ready Free σ lines H m ∧
    (∀ p, RtMem σ T lines m.dmem p → Fresh p) ∧ (∀ q, scratch m (Sd + drainFrame) q → ¬ Bf q) ∧
    ∀ q, InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q → ¬ Bf q

/-- **The trampoline's precondition beyond its registers and stack** for a linearizable job, with `Si` bytes of
stack: `TrampIn`, and the memory the runtime could hand out among the job's `Fresh`. -/
def TrampInLin (rt : Runtime) (Si T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job) (cell : BitVec 64)
    (Inv : DataMem → Prop) (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (Fresh Bf : BitVec 64 → Prop) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  TrampIn rt Si T tbs off job cell Inv J Ready H Bf σ lines m ∧ ∀ p, RtMem σ T lines m.dmem p → Fresh p

end

section
variable [Host] {rt : Runtime} {T : Nat} {cell : BitVec 64} {tbs : Nat → BitVec 64} {off : Nat}
  {job : Job} {w0 : Nat} {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
  {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} {W R : Claim → BitVec 64 → Prop}
  {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop}
  {Free : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {Fresh Bf : BitVec 64 → Prop}
  {σ : RtState} {lines : Nat → BitVec 64 × Nat}

/-- **`drain`'s contract for a linearizable job's site**, from the pool's for linearizable jobs: for a job that
meets the trampoline's contract with `Sd` bytes of stack (`JobSpecInLive` at `LiveInHeap`) and the linearizable
side conditions, whose claims write, outside the output's bytes `Bf` and the memory the runtime could change at
the call (none of the runtime's, no scratch line), nothing (no footprint, no thread-local memory, no block the
renaming moves, no pointer word it renames), `drain` from the counter at `0` meets `DispPost` with `JobValLin`. A
block a claim allocates may lie at a scratch line's address (a line freed and handed out again): it need not be
among `Bf`. -/
theorem kit_drain_lin {Sd : Nat} {L : DataMem → List (BitVec 64 × Nat)} {O : List (BitVec 64 × Nat)} {Loc : Type}
    {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc} {Pre : DataMem → Prop}
    (hd : DrainSpecLinearizable rt Sd cell off) (hu : UpToBlocks eff Same B P)
    (hjob : JobSpecInLive rt Sd T tbs off job cell Inv J Ready eff Same H Fresh (LiveInHeap T H))
    (hHR : HeapReads J H) (hcf : ConfinedB eff W R B cell) (hif : InvFrameB Inv W B)
    (hrs : ReadySteps Pre Inv l0 Ready steps job.tasks) (his : InvSame Same Inv) (hrsm : ReadySame Same Ready)
    (hff : FreeFrame eff Inv Ready Free) (hL : ∀ d, AlignedWords (L d)) (hO : AlignedWords O)
    (hlin : Linearizable Pre Same steps l0 eff T)
    (hBf : ∀ q, ¬ Bf q → ¬ σ.own q → (∀ i < T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) →
      (∀ c, ¬ W c q) ∧ ¬ Free q ∧ (∀ d, ¬ B d q) ∧ ¬ P q) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd T job cell 0 w0 m ∧
        DrainInLin rt Sd T tbs off job cell L O steps l0 Same Pre Inv J Ready Free H Fresh Bf σ lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8) Bf rt σ
        T tbs off lines (JobValLin T job.tasks eff Same Bf Free tbs off H) m m') := by
  rintro m ⟨hpre, hP, hinv, hall, hhp, hrt, htls, hoff, hsJ, hcJ, hreal, hfr, hstk, hcnt⟩
  refine (hd T job 0 w0 eff Same B P W R L O Loc steps l0 Pre Inv J Ready Free σ tbs lines H Fresh hu hjob hHR hcf
    hif hrs his hrsm hff hL hO hlin m ⟨hpre, hP, hinv, hall, hhp, hrt, htls, hoff, hsJ, hcJ, hreal, hfr⟩).mono
    fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, ⟨cs, π, d, σ', lines', ht, hp, hs, hso, hst, hjh, hnl, -⟩, hsv, hdf⟩
  refine ⟨hpc, hsp, hsv, hdf, σ', lines', hst, fun q hq ↦ ?_,
    ⟨cs, π, d, ht, hp, hs, fun q hb hF hR ↦ hso q ?_, fun q hN hF hc ↦ hso q ?_⟩, hjh, hnl⟩
  · obtain ⟨hW, hF, hB, hP'⟩ := hBf q (fun h ↦ hq (.inr (.inr (.inl h)))) (fun h ↦ hq (.inr (.inr (.inr (.inl h)))))
      fun i hi h ↦ hq (.inr (.inr (.inr (.inr (.inr ⟨i, hi, h⟩)))))
    rw [hso q fun h ↦ ?_, hu.agree _ _ hs q (hB _) (hB _) hP']
    · exact ProverX64V3Clmul.Runtime.runClaims_get?_of (W := fun c p ↦ W c p ∨ ∃ d, B d p)
        (fun c d p hp ↦ hcf.1 c d p fun h ↦ hp (h.imp_right fun h ↦ ⟨_, h⟩))
        (fun c h ↦ h.elim (hW c) fun ⟨d, h⟩ ↦ hB d h) π m.dmem
    · rcases h with h | h | h | h
      · exact hq (.inl h)
      · exact hq (.inr (.inl h))
      · exact hF h
      · exact hq (.inr (.inr (.inr h.1)))
  · rintro (h | h | h | h)
    · exact hstk q h hb
    · exact hcnt q h hb
    · exact hF h
    · exact hR h.1
  · rintro (h | h | h | h)
    · have h' : scratchRet m (Sd + drainFrame) q := by unfold scratch scratchRet InRange at *; omega
      exact not_rtMem_stk hpre.1 (hoff q (.inr h')) h' (RtStep.newLive_rtMem hst hN)
    · exact hc h
    · exact hF h
    · exact h.2 hN

/-- **The trampoline's contract for a linearizable job's site**, from the job's (`JobSpecInLive` at
`LiveInHeap`), with `Si` bytes of stack: called on the claim of the `n > 0` tasks, for claims that write, outside
the output's bytes `Bf`, nothing (no footprint, no block the renaming moves, no pointer word it renames), it meets
`DispPost` with `JobValLin`. -/
theorem kit_tramp_lin {Si : Nat}
    (hjob : JobSpecInLive rt Si T tbs off job cell Inv J Ready eff Same H Fresh (LiveInHeap T H))
    (hu : UpToBlocks eff Same B P) (hw : ∀ c d, SameOutside d (eff c d) (W c)) (hnlt : job.tasks < 2 ^ 64)
    (hBf : ∀ q, ¬ Bf q → (∀ c, ¬ W c q) ∧ (∀ d, ¬ B d q) ∧ ¬ P q) :
    SpecOrStop job.entry
      (fun m ↦ reg m .rdi = job.data ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 job.tasks ∧
        0 < job.tasks ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
        WordAt m.dmem cell 8 w0 ∧ w0 < T ∧ TrampInLin rt Si T tbs off job cell Inv J Ready H Fresh Bf σ lines m)
      (DispPost Si (fun _ ↦ False) Bf rt σ T tbs off lines (JobValLin T job.tasks eff Same Bf Free tbs off H)) := by
  rintro m ⟨hdi, hsi, hdx, hn, hsk, hal, hdf, hcw, hw0, ⟨hinv, hrdy, hsJ, hhp, hrt, htls, hoff, hstk⟩, hfr⟩
  have hc : ClaimOf T job.tasks ⟨0, job.tasks, w0⟩ := ⟨hn, Nat.le_refl _, hw0⟩
  have hcp : ClaimPre Si job cell Inv J Ready ⟨0, job.tasks, w0⟩ m :=
    ⟨hdi, by rw [hsi]; rfl, by rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt], hsk, hal, hsJ, hcw, hinv,
      hrdy w0 hcw, hdf⟩
  refine (hjob _ hc σ lines m ⟨⟨hcp, hhp, hrt, htls, hoff⟩, hfr⟩).mono fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, σ', lines', ⟨⟨d, hs, hso⟩, hsv, hdf', -⟩, hst, hjh, -, hnl, -⟩
  refine ⟨hpc, hsp, hsv, hdf', σ', lines', hst, fun q hq ↦ ?_,
    ⟨[⟨0, job.tasks, w0⟩], [⟨0, job.tasks, w0⟩], d, ⟨rfl, hn, Nat.le_refl _, hw0, Nat.le_refl _⟩,
      List.Perm.refl _, hs, fun q hb _ hR ↦ hso q ?_, fun q hN _ _ ↦ hso q ?_⟩, hjh, hnl⟩
  · obtain ⟨hW, hB, hP⟩ := hBf q fun h ↦ hq (.inr (.inr (.inl h)))
    rw [hso q ?_, hu.agree _ _ hs q (hB _) (hB _) hP]
    · exact hw _ _ q (hW _)
    · rintro (h | ⟨h, -⟩)
      · exact hq (.inl h)
      · exact hq (.inr (.inr (.inr h)))
  · rintro (h | ⟨h, -⟩)
    · exact hstk q h hb
    · exact hR h
  · rintro (h | ⟨-, h⟩)
    · have h' : scratchRet m Si q := by unfold scratch scratchRet InRange at *; omega
      exact not_rtMem_stk hsk (hoff q (.inr h')) h' (RtStep.newLive_rtMem hst hN)
    · exact h hN

end


section
variable [Host] {K : DispSite} {k : Nat} {c : DispCtx} {σc : RtState} {lines : Nat → BitVec 64 × Nat}
  {d0 : MachineData} {n Sd : Nat} {st : MachineState} {job : Job} {cell : BitVec 64}
  {L : DataMem → List (BitVec 64 × Nat)} {O : List (BitVec 64 × Nat)} {Loc : Type}
  {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc} {Same : DataMem → DataMem → Prop}
  {Pre Inv : DataMem → Prop} {J : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop}
  {Free Fresh Bf : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}

/-- **`drain`'s precondition beyond `DrainPre` at its entry for a linearizable job** (`DrainInLin`), from the
head's facts (`HeadInv`): for a job whose `Pre`, invariant, readiness and heap (in place, its blocks off the call's
stack) hold in every memory that keeps the head's bytes off the call's stack and the shared bytes and the frame's
bytes the dispatch does not write (the publication keeps them); whose bytes `J` are off the shared bytes, and off
the call's stack and the runtime's state or in the frame from its `16` (the captures); the workers' `SCRATCH`
cells and the output's bytes off the call's stack and the shared bytes; the trampoline's code realizing the claims'
steps at `drain`'s entry (`hSR`); and the memory the runtime could hand out at the head among `Fresh`.
`drainIn_of_head` is the race-free job's, without a heap. -/
theorem drainInLin_of_head (hI : HeadInv K c σc lines d0) (hA : AtDrain K k c n Sd d0 st)
    (hSd : Sd + drainFrame + 8 ≤ c.S)
    (hInv : ∀ d, (∀ q, (¬ K.Stk c q ∧ ¬ c.X.Shared lines d0.dmem q) ∨ (InRange c.base K.fsz q ∧ ¬ DispW K c d0 q) →
      d.get? q = d0.dmem.get? q) → Kept d0.dmem d →
      Pre d ∧ Inv d ∧ AllReady c.X.T job 0 Ready d ∧ JobHeap σc c.X.T c.X.tbs c.X.off lines H d ∧
        ∀ b ∈ H d, ∀ p, InRange b.1 b.2 p → ¬ K.Stk c p)
    (hJ : ∀ p, J p → ¬ c.X.Shared lines d0.dmem p ∧ ((¬ K.Stk c p ∧ OffRt σc c.X.T c.X.tbs c.X.off lines p) ∨
      ∃ o, 16 ≤ o ∧ o < K.fsz ∧ p = c.base + BitVec.ofNat 64 o))
    (hcell : ∀ i < c.X.T, ∀ q, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes q →
      ¬ K.Stk c q ∧ ¬ c.X.Shared lines d0.dmem q)
    (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines d0.dmem q)
    (hSR : StepsRealized c.rt Sd c.X.T c.X.tbs c.X.off job cell L O steps l0 Same Inv J Ready Free σc lines H st.data)
    (hFr : ∀ p, RtMem σc c.X.T lines d0.dmem p → Fresh p) :
    DrainInLin c.rt Sd c.X.T c.X.tbs c.X.off job cell L O steps l0 Same Pre Inv J Ready Free H Fresh Bf σc lines
      st.data := by
  have hk := hA.keep
  have stk : ∀ q, scratchRet st.data (Sd + drainFrame) q → K.Stk c q := fun q hq ↦
    scratchRet_stk hI.fr hA.rsp hSd hq
  have cnt : ∀ q, InRange (reg st.data .rdi + BitVec.ofNat 64 poolCounter) 8 q → c.X.Shared lines d0.dmem q := by
    intro q hq
    rw [hA.rdi] at hq
    refine .inl (.inl ⟨hA.T2, .inl ?_⟩)
    unfold InRange at hq ⊢
    unfold poolCounter at hq
    unfold poolBytes
    have : (q - c.X.p).toNat = (q - (c.X.p + BitVec.ofNat 64 128)).toNat + 128 := by bv_omega
    omega
  obtain ⟨hP, hinv, hall, hjh, hHs⟩ :=
    hInv _ (fun q hq ↦ hq.elim (fun h ↦ hk.keepOff hI h.1 h.2) fun h ↦ hk.frame q h.2 h.1) hk.kept
  obtain ⟨hrt, htls⟩ := rt_tls_of_pubKeep hI hk hcell
  refine ⟨hP, hinv, hall, ⟨hjh, fun b hb p hp hs ↦ hHs b hb p hp (stk p hs)⟩, hrt, htls, fun p hp ↦ ?_,
    fun p hp hj ↦ ?_, fun p hp hj ↦ (hJ p hj).1 (cnt p hp), hSR, fun p hp ↦ hFr p ?_,
    fun q hq hb ↦ (hBf q hb).1 (stk q ?_), fun q hq hb ↦ (hBf q hb).2 (cnt q hq)⟩
  · rcases hp with hp | hp
    · rcases (hJ p hp).2 with h | ⟨o, -, ho, rfl⟩
      · exact h.2
      · exact offRt_of_stk hI hcell (hI.fr.frame_stack ho)
    · exact offRt_of_stk hI hcell (stk p hp)
  · rcases (hJ p hj).2 with h | ⟨o, h16, ho, rfl⟩
    · exact h.1 (stk p hp)
    · exact scratchRet_frame hI.fr hA.rsp (by omega) h16 ho hp
  · rcases hp with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl (isNone_of_kept hk.kept h1))
    · exact .inr (.inr h1)
  · unfold scratch at hq
    unfold scratchRet InRange
    unfold InRange at hq
    omega

end

end

end ProverX64V3Clmul.Ntt.Transform
