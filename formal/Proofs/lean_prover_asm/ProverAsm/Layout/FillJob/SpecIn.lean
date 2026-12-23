module

public import ProverAsm.Layout.FillJob.Inv
public import ProverAsm.Layout.TableFill.Fresh

/-!
# The fills' trampolines: the pool's contract on claims that hand out only `Fresh`

`FillSpecIn`: the pool's `JobSpecIn` (a-absorbsegs) unfolded, `HeapOld` with the scratch lines (a released old line
allowed, as `gPow_fresh_of_claim` has it), and `FillJobSpec`'s no-leak clause (`NewLiveIn … (gPowBlocks m'.dmem)`)
and heap growth (`HeapMono`): the contract a fill's trampoline meets. `FillRel`'s `Fresh` is `JobSpecIn`'s, the
memory the runtime could hand out at a claim's entry, so the claim's new `TABLES` buffers are `Fresh`
(`gPow_fresh_of_claim`). JOIN: JobSpecIn (a-absorbsegs): where both meet, `FillJobSpec` is `JobSpecIn` with the
no-leak and `HeapMono` clauses, `FillSpecIn` per job, and `FillSpecIn` goes.

- `JobHeap.not_rtMem`: a byte of the job's heap is none the runtime may change;
- `gPow_heapOld`: across a call that keeps a built `TABLES` and builds one from the runtime's memory, `TABLES`'
  buffers gain only blocks that were not live (`HeapOld` of `gPowBlocks`, in `FillSpecIn`'s shape).
-/

namespace ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64

@[expose] public section

-- JOIN: JobSpecIn (a-absorbsegs)
/-- **The pool's contract on claims from runtime states that hand out only `Fresh`**, `JobSpecIn` unfolded
(`JobPre` and `HeapOld` with it), with `FillJobSpec`'s no-leak clause (each block live after the claim that was not
live before it or was a scratch line then is one of the job's heap after it or a scratch line after it) and its
`HeapMono` (the job's heap only grows). -/
def FillSpecIn [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (H : DataMem → List (BitVec 64 × Nat)) (Fresh : BitVec 64 → Prop) :
    Prop :=
  ∀ c, ClaimOf T job.tasks c → ∀ σ lines, SpecOrStop job.entry
    (fun m ↦ (ClaimPre S job cell Inv J Ready c m ∧ HeapPre S σ T tbs off lines H m ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        ∀ p, J p ∨ scratchRet m S p → OffRt σ T tbs off lines p) ∧
      ∀ p, RtMem σ T lines m.dmem p → Fresh p)
    (fun m m' ↦ ∃ σ' lines', ClaimPost S eff Same σ σ' T lines lines' c m m' ∧
      RtStep rt T tbs off σ lines σ' lines' m m' ∧ JobHeap σ' T tbs off lines' H m'.dmem ∧
      (∀ b ∈ H m'.dmem, b ∈ H m.dmem ∨ b ∉ σ.live ∨
        ∃ i < T, b = lineBlock (lines i) ∧ ∀ k < T, b ≠ lineBlock (lines' k)) ∧
      (∀ b ∈ σ'.live, (b ∉ σ.live ∨ ∃ i < T, b = lineBlock (lines i)) →
        b ∈ H m'.dmem ∨ ∃ i < T, b = lineBlock (lines' i)) ∧
      ∀ b ∈ H m.dmem, b ∈ H m'.dmem)

variable [Kraken.Labels] {σ σ' : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
  {lines : Nat → BitVec 64 × Nat}

/-- **A byte of the job's heap is none the runtime may change**: its block is live, so mapped, and off the
runtime's state. -/
theorem JobHeap.not_rtMem {H : DataMem → List (BitVec 64 × Nat)} {d : DataMem} (hla : LiveApart σ d)
    (hh : JobHeap σ T tbs off lines H d) {b : BitVec 64 × Nat} (hb : b ∈ H d) {i : Nat} (hi : i < b.2) :
    ¬ RtMem σ T lines d (b.1 + BitVec.ofNat 64 i) := by
  have hoff := (hh b hb).2 _ (inRange_off _ hi)
  have hmap := (hla.2.2 b (hh b hb).1).1 i hi
  rintro (h | h | ⟨j, hj, h⟩)
  · exact hoff.1 h
  · rw [Option.isNone_iff_eq_none.mp h] at hmap; cases hmap
  · exact hoff.2.2 j hj (.inr h)

/-- **`TABLES`' buffers gain only blocks that were not live** (`HeapOld` of `gPowBlocks`), across a call from `m`
(the runtime at `σ`, the scratches holding `lines`) to `m'` (`σ'`, the same `lines`) that keeps a built `TABLES`'
buffers and builds one's from the runtime's memory: such a block, live at `σ`, is a scratch line there
(`not_live_or_line_of_rtMem`), and the job's heap at `m'` is off the lines, so it was not live (`HeapOld`'s third
case, a released old line, does not arise). -/
theorem gPow_heapOld {m m' : DataMem} (hla : LiveApart σ m) (htls : TlsScratch σ T tbs off lines m)
    (hheap : JobHeap σ' T tbs off lines gPowBlocks m')
    (hbuilt : gPowBlocks m ≠ [] → gPowBlocks m' = gPowBlocks m)
    (hnew : gPowBlocks m = [] → ∀ b ∈ gPowBlocks m', ∀ i < b.2, RtMem σ T lines m (b.1 + BitVec.ofNat 64 i)) :
    ∀ b ∈ gPowBlocks m', b ∈ gPowBlocks m ∨ b ∉ σ.live ∨
      ∃ i < T, b = lineBlock (lines i) ∧ ∀ k < T, b ≠ lineBlock (lines k) := by
  intro b hb
  by_cases h0 : gPowBlocks m = []
  · refine .inr (.inl fun hl ↦ ?_)
    rcases ProverAsm.Layout.TableFill.not_live_or_line_of_rtMem hla htls (hnew h0 b hb) with h | ⟨i, hi, rfl⟩
    · exact h hl
    · obtain ⟨-, -, -, -, hpos, -⟩ := hla.2.2 _ hl
      exact ((hheap _ hb).2 _ (inRange_off _ hpos)).2.2 i hi (.inr (inRange_off _ hpos))
  · exact .inl (hbuilt h0 ▸ hb)

end

end ProverAsm.Contract.Layout
