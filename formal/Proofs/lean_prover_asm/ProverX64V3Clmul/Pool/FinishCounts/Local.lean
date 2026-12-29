module

public import ProverAsm.Runtime.ClaimDrains
public import ProverX64V3Clmul.Pool.FinishCounts.Trampoline
public import ProverAsm.Runtime.RegsIn
public import ProverAsm.Heavy

/-!
# `finish`'s count pass is a dispatch of confined walks (x86-64)

- `counts_run`: a claim of the count pass runs within its bytes: it reads the environment's words
  (`CountsLayout.Reads`), its own pcs' counts (`countsW`) and its stack, and writes its counts and its stack; it never
  stops;
- `counts_confined`, `counts_apart`: a claim's effect depends on these bytes alone, and claims apart share no count;
- `counts_dispatch`: the dispatch of the count pass's job under `ClaimDrains`, from that walk.
-/

namespace ProverX64V3Clmul.Pool.FinishCounts

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Execute.FinishClosure2Closure0

public section

section
variable {C : CountsLayout} {cell : BitVec 64}

/-- The tasks' regions: each task the counts of its chunk's pcs. -/
theorem counts_regions (hc : CountsApart C.tot C.seg C.K C.P cell) :
    TaskRegions (countsTask C.tot C.seg C.K C.P)
      (rangeReg (slotReg C.tot C.seg C.K) C.P (chunkLo 4096) (chunkHi 4096 C.P)) ((C.P + 4096 - 1) / 4096) cell :=
  (slots_taskRegions hc).ranges (chunks_disjoint 4096 C.P) _

/-- **A claim's effect depends on its own bytes and the words read alone.** -/
theorem counts_confined (hc : CountsApart C.tot C.seg C.K C.P cell)
    (hcell : ∀ i < 8, ¬ C.Reads (cell + BitVec.ofNat 64 i)) :
    Confined (regionsEff (countsTask C.tot C.seg C.K C.P) ((C.P + 4096 - 1) / 4096)) (countsW C.tot C.seg C.K C.P)
      (fun _ ↦ C.Reads) cell :=
  regions_confinedR (counts_regions hc) fun _ ↦ hcell

/-- **Claims apart share no count**, and no claim reads a count that another writes. -/
theorem counts_apart (hc : CountsApart C.tot C.seg C.K C.P cell) {d : DataMem} (h : CountsInv C d) {c c' : Claim}
    (hcc : RangesApart c c') (p : BitVec 64) (hw : countsW C.tot C.seg C.K C.P c p) :
    ¬ countsW C.tot C.seg C.K C.P c' p ∧ ¬ C.Reads p :=
  regions_apartR (R := fun _ ↦ C.Reads) (counts_regions hc)
    (fun _ _ _ p ⟨e, _, _, he, hr⟩ hp ↦ h.apart p hp e he hr) hcc p hw

/-- **The count pass's invariant needs only what the trampoline reads, and the job's bytes mapped.** -/
theorem countsInv_of_mapped {d d' : DataMem} (h : CountsInv C d) (hag : ∀ p, C.Reads p → d'.get? p = d.get? p)
    (hm : ∀ p, C.J p → (d'.get? p).isSome) : CountsInv C d' := by
  have hw : ∀ {a v}, C.words a → WordAt d a 8 v → WordAt d' a 8 v := fun ha hw ↦
    hw.of_agree fun i hi ↦ hag _ ⟨_, ha, inRange_add_ofNat _ hi (by decide)⟩
  exact ⟨⟨hw (.inl rfl) h.env.data, hw (.inr (.inl rfl)) h.env.ref, hw (.inr (.inr (.inl rfl))) h.env.ref2,
    hw (.inr (.inr (.inr (.inl rfl)))) h.env.vec, hw (.inr (.inr (.inr (.inr (.inl rfl))))) h.env.buf,
    hw (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) h.env.len,
    fun k hk ↦ hw (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k, hk, rfl⟩))))))) (h.env.seg k hk),
    hw (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) h.env.view,
    hw (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) h.env.tot,
    hw (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) h.env.width,
    hw (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))) h.env.count⟩,
    fun j hj q hq i hi ↦ hm _ (.inr ⟨j, hj, q, Nat.zero_le _, by omega, hq, inRange_add_ofNat (n := 4) _ hi (by decide)⟩), h.apart⟩

end

variable [Host] {k : Nat}

/-- **The count pass's claim is a confined walk**: placed at `k`, with `S ≥ 56` bytes of stack, the counts apart and no
word wrapping around, each step of a claim reads only the environment's words, the claim's counts and its stack, and
writes only the counts and the stack; it returns with the claim's effect. It does not stop. -/
theorem counts_run (hp : NativeRustcX64.Placed code k) (rt : ProverAsm.Runtime.Runtime)
    {S T : Nat}
    (hS : 56 ≤ S) (C : CountsLayout) {cell : BitVec 64} (hc : CountsApart C.tot C.seg C.K C.P cell)
    (hnw : CountsNoWrap C)
    (vt : BitVec 64) {stop : MachineState → Prop} :
    ClaimRunIn rt S T (finishCountsJob C.data vt C.P) cell (CountsInv C) C.J
      (regionsEff (countsTask C.tot C.seg C.K C.P) ((C.P + 4096 - 1) / 4096)) (countsW C.tot C.seg C.K C.P)
      (fun _ ↦ C.Reads) stop := by
  intro c ⟨hcs, hcn, _⟩ m ⟨hrdi, hrsi, hrdx, hst, _, hJ, _, hinv, _, hdf⟩ _
  have h := trampoline_run (Rd := fun q ↦ C.Reads q ∨ countsW C.tot C.seg C.K C.P c q ∨ scratchRet m S q)
    (Wr := fun q ↦ countsW C.tot C.seg C.K C.P c q ∨ scratchRet m S q) hp hc hnw hS hcs hcn hrdi hrsi hrdx hst hJ hinv
    (fun _ h ↦ .inl h) (fun t h1 h2 p hp ↦ ⟨.inr (.inl ⟨t, h1, h2, hp⟩), .inl ⟨t, h1, h2, hp⟩⟩) fun i hi ↦
      have h := ProverAsm.Runtime.frame_scratchRet hst hS (by decide) i hi
      ⟨.inr (.inr h), .inr h⟩
  exact (Eventually.of_imp (fun _ _ h ↦ Or.inl (step1Acc_iff.mp h)) h).monoR
    fun st ⟨hpc, hrsp, hso, hsv, hdf'⟩ ↦ .inl ⟨hpc, hrsp, hso, hsv, hdf'.trans hdf⟩

/-- **The count pass's dispatch from the pool's one contract**, from the opening of the dispatch to the end of the site's wait: the site is at `out`,
the wait over, and memory is as `DrainEnd` says. (`stop` is the site's; no claim stops.) -/
theorem counts_dispatch (hp : NativeRustcX64.Placed code k) {rt : ProverAsm.Runtime.Runtime} {S T off : Nat} {cell wp : BitVec 64}
    (hd : ClaimDrains rt S cell off) (hS : 56 ≤ S) {σ : RtState} {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat}
    {vt : BitVec 64} {C : CountsLayout} {o : MachineState} {m : MachineData}
    {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}
    (hA : DispatchAt rt S T tbs off (finishCountsJob C.data vt C.P) cell σ lines wp o m slot priv out J₀ I stop)
    (hinv : CountsInv C m.dmem) (hc : CountsApart C.tot C.seg C.K C.P cell) (hnw : CountsNoWrap C)
    (hcell : ∀ i < 8, ¬ C.Reads (cell + BitVec.ofNat 64 i))
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off (finishCountsJob C.data vt C.P) cell σ lines 0 m slot priv stop stk mem) C.J
      (fun _ ↦ C.Reads) (countsW C.tot C.seg C.K C.P)) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T (finishCountsJob C.data vt C.P) 0 (regionsEff (countsTask C.tot C.seg C.K C.P) ((C.P + 4096 - 1) / 4096))
        (LateFree σ wp T tbs) rt σ tbs off lines m { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o :=
  (counts_run hp rt hS C hc hnw vt).drained hd hA (counts_confined hc hcell)
    (fun _ _ _ _ hra q hw ↦ counts_apart hc hinv hra q hw) hJ
    fun _ _ _ hag hm ↦ countsInv_of_mapped hinv (fun q hq ↦ hag q (.inl hq)) hm

#guard_axioms counts_run
#guard_axioms counts_dispatch

end

end ProverX64V3Clmul.Pool.FinishCounts
