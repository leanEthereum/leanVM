module

public import ProverX64V3Clmul.Runtime.DispKit.Join
public import ProverX64V3Clmul.Runtime.Join

/-!
# The kit's calls' contracts from the pool's and a job's

A site the kit runs (`DispSpecK`) takes `drain`'s contract on its job and the trampoline's, each in
`DispPost`'s shape with the site's facts `Val`. `kit_drain` gives `drain`'s from the pool's contract for
race-free jobs (`DrainSpecRaceFree`) and the job's (`JobSpec`, with the race-free side conditions),
`kit_tramp` the trampoline's from the job's claims keeping the live blocks (`KeepsLiveJob`), both with
the same facts `JobVal`: on the output's bytes `Bf` (but the job's thread-local memory `Free` and the
memory the runtime could change) memory is the claims in index order up to `Same`, the job's heap is in
place, and a block new and kept is a scratch line once the job's claims keep the live blocks.

What the call is handed beyond `DrainPre` (`DrainIn`, `TrampIn`) is the pool's precondition on the job,
with the call's stack (and `drain`'s counter) off the output's bytes.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.DispKit

@[expose] public section

section
variable [Kraken.Labels]

/-- **What a job's dispatch did, for its site** (`DispPost`'s `Val`), from `m` (the runtime at `σ`, the
scratches at `lines`) to `m'` (at `σ'`, `lines'`): on the output's bytes `Bf` but the job's thread-local
memory `Free` and the memory the runtime could change at `m`, memory is the claims of a tiling of the `n`
tasks among `T` workers in index order, up to `Same`; the job's heap `H` in place; if the job's claims
keep the live blocks (`Keep`), each block new and kept is a scratch line (`NewLiveIn` with none). -/
def JobVal (T n : Nat) (eff : Claim → DataMem → DataMem) (Same : DataMem → DataMem → Prop)
    (Bf Free : BitVec 64 → Prop) (tbs : Nat → BitVec 64) (off : Nat) (H : DataMem → List (BitVec 64 × Nat))
    (Keep : Prop) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (σ' : RtState)
    (lines' : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  (∃ cs d, Tiles T 0 n cs ∧ Same d (runClaims eff cs m.dmem) ∧
    ∀ q, Bf q → ¬ Free q → ¬ RtMem σ T lines m.dmem q → m'.dmem.get? q = d.get? q) ∧
  JobHeap σ' T tbs off lines' H m'.dmem ∧ (Keep → NewLiveIn σ σ' T lines lines' [])

/-- **`drain`'s precondition beyond `DrainPre`**, with `Sd` bytes of stack for the claims, the runtime at
`σ` and the scratches at `lines`: the pool's race-free contract's on the job (from its counter at `0`),
and `drain`'s stack and the pool's counter off the output's bytes `Bf`. -/
def DrainIn (rt : Runtime) (Sd T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (Inv : DataMem → Prop) (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (Bf : BitVec 64 → Prop) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  Inv m.dmem ∧ AllReady T job 0 Ready m.dmem ∧ HeapPre (Sd + drainFrame) σ T tbs off lines H m ∧
    RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
    (∀ p, J p ∨ scratchRet m (Sd + drainFrame) p → OffRt σ T tbs off lines p) ∧
    (∀ p, scratchRet m (Sd + drainFrame) p → ¬ J p) ∧ (∀ q, scratch m (Sd + drainFrame) q → ¬ Bf q) ∧
    ∀ q, InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q → ¬ Bf q

/-- **The trampoline's precondition beyond its registers and stack**, with `Si` bytes of stack, the
runtime at `σ` and the scratches at `lines`: the job's contract's on the claim of all the tasks by the
worker in the `WORKER_ID` cell, and the stack off the output's bytes `Bf`. -/
def TrampIn (rt : Runtime) (Si T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job) (cell : BitVec 64)
    (Inv : DataMem → Prop) (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (Bf : BitVec 64 → Prop) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  Inv m.dmem ∧ (∀ w, WordAt m.dmem cell 8 w → Ready ⟨0, job.tasks, w⟩ m.dmem) ∧
    (∀ p, scratchRet m Si p → ¬ J p) ∧ HeapPre Si σ T tbs off lines H m ∧ RtAt rt σ m.dmem ∧
    TlsScratch σ T tbs off lines m.dmem ∧ (∀ p, J p ∨ scratchRet m Si p → OffRt σ T tbs off lines p) ∧
    ∀ q, scratch m Si q → ¬ Bf q

end

section
variable [Host] {rt : Runtime} {T : Nat} {cell : BitVec 64} {tbs : Nat → BitVec 64} {off : Nat}
  {job : Job} {w0 : Nat} {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
  {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} {W R : Claim → BitVec 64 → Prop}
  {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop}
  {Free : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {Bf : BitVec 64 → Prop}
  {σ : RtState} {lines : Nat → BitVec 64 × Nat}

/-- **`drain`'s contract for a site**, from the pool's for race-free jobs: for a job that meets the
trampoline's contract with `Sd` bytes of stack and the race-free side conditions, whose claims write,
outside the output's bytes `Bf`, nothing (no footprint, no thread-local memory, no block the renaming
moves, no pointer word it renames), `drain` from the counter at `0` meets `DispPost` with `JobVal`. -/
theorem kit_drain {Sd : Nat} {A : BitVec 64 → Prop} (hd : DrainSpecRaceFree rt Sd cell off)
    (hu : UpToBlocks eff Same B P) (hjob : JobSpec rt Sd T tbs off job cell Inv J Ready eff Same H)
    (hH : ∀ d, H d = [])
    (hHR : HeapReads J H) (hcf : Confined eff W R cell) (hif : InvFrame Inv W) (hrf : ReadyFrame Ready W)
    (his : InvSame Same Inv) (hrs : ReadySame Same Ready) (hff : FreeFrame eff Inv Ready Free)
    (hrace : RaceFree W R A) (hat : AtomicWords A) (hcom : CommuteUpTo Same eff)
    (hBf : ∀ q, ¬ Bf q → (∀ c, ¬ W c q) ∧ ¬ Free q ∧ (∀ d, ¬ B d q) ∧ ¬ P q) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd T job cell 0 w0 m ∧ DrainIn rt Sd T tbs off job Inv J Ready H Bf σ lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8) Bf rt σ
        T tbs off lines
        (JobVal T job.tasks eff Same Bf Free tbs off H (KeepsLiveJob rt Sd T tbs off job cell Inv J Ready eff Same H))
        m m') := by
  rintro m ⟨hpre, hinv, hall, hhp, hrt, htls, hoff, hsJ, hstk, hcnt⟩
  refine (hd T job 0 w0 eff Same B P W R A Inv J Ready Free σ tbs lines H (fun _ ↦ True) hu (hjob.in hH _) hHR hcf
    hif hrf his hrs hff hrace hat hcom m ⟨hpre, hinv, hall, hhp, hrt, htls, hoff, hsJ, fun _ _ ↦ trivial⟩).mono
    fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, hpost⟩
  have hran := (ProverX64V3Clmul.Runtime.DrainPost.ranInOrder hu hcom hpost).1
  have hget := fun {q : BitVec 64} ↦ ProverX64V3Clmul.Runtime.DrainPost.get?_eq (q := q) hu hcf.1 hpost
  obtain ⟨⟨-, -, -, σ', lines', -, -, -, -, hst, hjh, hkeep, -⟩, hsv, hdf⟩ := hpost
  obtain ⟨cs, d, ht, hs, hso⟩ := hran
  refine ⟨hpc, hsp, hsv, hdf, σ', lines', hst, fun q hq ↦ ?_,
    ⟨cs, d, ht, hs, fun q hb hF hR ↦ hso q ?_⟩, hjh, hkeep⟩
  · obtain ⟨hW, hF, hB, hP⟩ := hBf q fun h ↦ hq (.inr (.inr (.inl h)))
    refine hget ?_ hF hW hB hP
    rintro (h | h | h)
    · exact hq (.inl h)
    · exact hq (.inr (.inl h))
    · exact hq (.inr (.inr (.inr h)))
  · rintro ((h | h | h) | h)
    · exact hstk q h hb
    · exact hcnt q h hb
    · exact hR h
    · exact hF h

/-- **The trampoline's contract for a site**, from the job's claims keeping the live blocks, with `Si`
bytes of stack: called on the claim of the `n > 0` tasks, for claims that write, outside the output's
bytes `Bf`, nothing (no footprint, no block the renaming moves, no pointer word it renames), it meets
`DispPost` with `JobVal`. -/
theorem kit_tramp {Si : Nat} {Keep : Prop} (hkl : KeepsLiveJob rt Si T tbs off job cell Inv J Ready eff Same H)
    (hu : UpToBlocks eff Same B P) (hw : ∀ c d, SameOutside d (eff c d) (W c)) (hnlt : job.tasks < 2 ^ 64)
    (hBf : ∀ q, ¬ Bf q → (∀ c, ¬ W c q) ∧ (∀ d, ¬ B d q) ∧ ¬ P q) :
    SpecOrStop job.entry
      (fun m ↦ reg m .rdi = job.data ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 job.tasks ∧
        0 < job.tasks ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
        WordAt m.dmem cell 8 w0 ∧ w0 < T ∧ TrampIn rt Si T tbs off job cell Inv J Ready H Bf σ lines m)
      (DispPost Si (fun _ ↦ False) Bf rt σ T tbs off lines (JobVal T job.tasks eff Same Bf Free tbs off H Keep)) := by
  rintro m ⟨hdi, hsi, hdx, hn, hsk, hal, hdf, hcw, hw0, hinv, hrdy, hsJ, hhp, hrt, htls, hoff, hstk⟩
  have hc : ClaimOf T job.tasks ⟨0, job.tasks, w0⟩ := ⟨hn, Nat.le_refl _, hw0⟩
  have hcp : ClaimPre Si job cell Inv J Ready ⟨0, job.tasks, w0⟩ m :=
    ⟨hdi, by rw [hsi]; rfl, by rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt], hsk, hal, hsJ, hcw, hinv,
      hrdy w0 hcw, hdf⟩
  refine (hkl _ hc σ lines m ⟨hcp, hhp, hrt, htls, hoff⟩).mono fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, σ', lines', ⟨⟨d, hs, hso⟩, hsv, hdf', -⟩, hst, hjh, hnl⟩
  refine ⟨hpc, hsp, hsv, hdf', σ', lines', hst, fun q hq ↦ ?_,
    ⟨[⟨0, job.tasks, w0⟩], d, ⟨rfl, hn, Nat.le_refl _, hw0, Nat.le_refl _⟩, hs, fun q hb _ hR ↦ hso q ?_⟩,
    hjh, fun _ ↦ hnl⟩
  · obtain ⟨hW, hB, hP⟩ := hBf q fun h ↦ hq (.inr (.inr (.inl h)))
    rw [hso q ?_, hu.agree _ _ hs q (hB _) (hB _) hP]
    · exact hw _ _ q (hW _)
    · rintro (h | ⟨h, -⟩)
      · exact hq (.inl h)
      · exact hq (.inr (.inr (.inr h)))
  · rintro (h | ⟨h, -⟩)
    · exact hstk q h hb
    · exact hR h

end

end

end ProverX64V3Clmul.Ntt.Transform
