module

public import ProverX64V3Clmul.Ntt.Transform.ValHoCtx
public import ProverX64V3Clmul.Ntt.Transform.ValKitLin

/-!
# The hand-over's output's bytes

The hand-over's dispatch takes `drain`'s linearizable contract (`kit_drain_lin`). Its output's bytes `Call.hoBf`
must hold every byte a claim may change that the runtime cannot change at the call: the sink's bytes `J`, the
heap's blocks at the head, the workers' `SCRATCH` cells, and the bytes of `j.Fresh` (where the sink's model places
the blocks it allocates) that are none of the runtime's, no scratch line, off `transform`'s stack and none of the
dispatch's shared bytes. The kit (`KitAt.bf`) keeps the output's bytes off the call's stack and the shared bytes:
the last part meets that by its definition.

`Call.hoBf_drain`: `kit_drain_lin`'s `hBf` for `Call.hoBf`, for claims that write only `J` (`W`), allocate only in
`Fresh` (`B`, rev 3) and rename only words of `J`, `Fresh` or the cells (`P`, the held draft R1'(a) rev 6), under
`Call.FreshOff` (`Fresh` off the mapped bytes of the stack, `IN_TASK` and `PoolReads` at the entry: rev 3's (3)
and rev 5's (B), a named hypothesis until the user approves them). The pool's memory at the head is the entry's
(`DispatchRt`, in `Call.DoneAt`), so a byte of it is a `PoolReads` byte at the entry.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.DispKit

@[expose] public section

section
variable [Host] {c : Call}

/-- **`Fresh` off the bytes the dispatches keep** (the held drafts R1'(a) rev 3's (3) and rev 5's (B), the part the
hand-over's kit uses): `Fresh` holds no mapped byte of `transform`'s stack, of `IN_TASK` (a region) or of
`PoolReads` (the bytes a dispatch reads and the workers' `SCRATCH` cells) at the entry. A named hypothesis. -/
def Call.FreshOff (c : Call) : Prop :=
  ∀ p, (c.m0.dmem.get? p).isSome →
    scratchRet c.m0 c.S p ∨ p = c.itA ∨ PoolReads c.pool c.wp c.T c.cell c.sc.tbs c.sc.off c.m0.dmem p →
      ¬ c.j.Fresh p

/-- **The hand-over's output's bytes** at the head's data `d`, the runtime at `σc` and the scratches at `lines`:
the sink's bytes, the heap's blocks, the workers' `SCRATCH` cells, and the bytes of `Fresh` that are none of the
runtime's, no scratch line, off `transform`'s stack and none of the dispatch's shared bytes. -/
def Call.hoBf (c : Call) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (d : MachineData) (q : BitVec 64) :
    Prop :=
  c.J q ∨ ProverAsm.Statement.Commit.X64.HeapAt c.H d.dmem q ∨ (∃ i < c.T, InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q) ∨
    (c.j.Fresh q ∧ ¬ σc.own q ∧ (∀ i < c.T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) ∧
      ¬ scratchRet c.m0 c.S q ∧ ¬ (c.kctx 0).X.Shared lines d.dmem q)

/-- **A byte of `Fresh` the hand-over's output does not hold** is none the runtime could change at the call: it is
the runtime's or a scratch line. The other cases (`transform`'s stack, the pool's memory, `IN_TASK`, the statics,
`WORKER_ID`) are mapped at the entry and off `Fresh` (`Call.FreshOff`). -/
theorem Call.hoBf_fresh (h : Pre c) (hF : c.FreshOff) {bs : List Nat} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hd : c.DoneAt bs σc lines d) {q : BitVec 64}
    (hq : ¬ c.hoBf σc lines d q) (ho : ¬ σc.own q)
    (hl : ∀ i < c.T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) : ¬ c.j.Fresh q := by
  obtain ⟨-, -, -, hPR0, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, hIDP, -⟩ := h.pre
  have hD := hd.choose_spec.1
  have reads : ∀ {p}, DispatchReads c.pool c.wp c.T c.cell c.m0.dmem p → ¬ c.j.Fresh p := fun hp ↦
    hF _ (PoolReady.reads_mapped hPR0 (PoolReads.of_dispatchReads hp)) (.inr (.inr (.inl hp)))
  have hit : ¬ c.j.Fresh c.itA := hF _ (by
    have := hIDP.2.2.2.2.1 0 (by decide)
    rw [show c.itA + BitVec.ofNat 64 0 = c.itA from BitVec.add_zero _] at this
    rw [this]) (.inr (.inl rfl))
  intro hfr
  by_cases hs : scratchRet c.m0 c.S q
  · exact hF q (h.entry_frame_mapped hs) (.inl hs) hfr
  by_cases hsh : (c.kctx 0).X.Shared lines d.dmem q
  · rcases hsh with (⟨-, hpm⟩ | hi | ⟨j, hj, hl'⟩) | (hst | hi | hcl)
    · exact reads (.inl (hD.2.2.2.1 q hpm)) hfr
    · exact hit ((show q = c.itA from eq_of_inRange_one hi) ▸ hfr)
    · exact hl j hj hl'
    · rcases hst with h1 | h1 | h1
      · exact reads (.inr (.inl h1)) hfr
      · exact reads (.inr (.inr (.inl h1))) hfr
      · exact reads (.inr (.inr (.inr (.inr h1)))) hfr
    · exact hit ((show q = c.itA from eq_of_inRange_one hi) ▸ hfr)
    · exact reads (.inr (.inr (.inr (.inl hcl)))) hfr
  · exact hq (.inr (.inr (.inr ⟨hfr, ho, hl, hs, hsh⟩)))

/-- **The sink's bytes are off the hand-over's call's stack and its shared bytes** at a dispatch's head: off
`transform`'s stack (`TransformPre`), off the bytes a dispatch reads (the pool's memory at the head is the entry's,
`DispatchRt`), off `IN_TASK` (`transformWrites`), off the scratch lines (the head's are the runtime's memory at the
entry, and the sink's bytes are none of the runtime's there, mapped and in no scratch: `SinkAdmissible`). -/
theorem Call.J_kit (h : Pre c) (hS : fsz + 8 ≤ c.S) {bs : List Nat} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hd : c.DoneAt bs σc lines d) (w0 : Nat) {q : BitVec 64}
    (hJ : c.J q) : ¬ hoK.Stk (c.kctx w0) q ∧ ¬ (c.kctx w0).X.Shared lines d.dmem q := by
  obtain ⟨-, -, -, -, -, -, hW, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, hDRJ, hAdm, -, -, -, -, hJm, -⟩ := h.pre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hJoff, -, -⟩ := hAdm
  have hD := hd.choose_spec.1
  have reads : ¬ DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := fun hr ↦ hDRJ q hr hJ
  have nit : q ≠ c.itA := fun he ↦ hW q ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)), by rw [he]; exact ProverX64V3Clmul.DispKit.inRange_self _⟩ hJ
  refine ⟨fun hst ↦ h.frame_off_J ((Pre.kstk_iff hS rfl w0).mp hst) hJ, ?_⟩
  rintro ((⟨-, hpm⟩ | hi | ⟨j, hj, hl⟩) | (hst | hi | hcl))
  · exact reads (.inl (hD.2.2.2.1 q hpm))
  · exact nit (eq_of_inRange_one hi)
  · rcases hD.2.2.2.2.1 j hj q hl with (h1 | h1 | ⟨i, hi, h1⟩) | ⟨_, hr, _⟩
    · exact (hJoff q hJ).1 h1
    · exact absurd (hJm q hJ) (by rw [Option.isNone_iff_eq_none.mp h1]; decide)
    · exact (hJoff q hJ).2.2 i hi (.inr h1)
    · exact absurd hr List.not_mem_nil
  · rcases hst with h1 | h1 | h1
    · exact reads (.inr (.inl h1))
    · exact reads (.inr (.inr (.inl h1)))
    · exact reads (.inr (.inr (.inr (.inr h1))))
  · exact nit (eq_of_inRange_one hi)
  · exact reads (.inr (.inr (.inr (.inl hcl))))

/-- **The hand-over's output's bytes are off its call's stack and its shared bytes** (`KitAt.bf`) at a dispatch's
head, the heap's blocks there off `transform`'s stack, `IN_TASK` and the bytes a dispatch reads at the entry
(`hH`, a named hypothesis: the heap's blocks at the head are the entry's, off the regions and the stack
(`TransformPre`, rev 3's (4)), or blocks the deep pass's claims allocated, in `Fresh`, off those bytes by
`Call.FreshOff`; an invariant `Call.HeapAt` does not carry yet). -/
theorem Call.hoBf_kit (h : Pre c) (hS : fsz + 8 ≤ c.S) {bs : List Nat} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hd : c.DoneAt bs σc lines d) (hJH : c.HeapAt σc lines d)
    (hH : ∀ q, ProverAsm.Statement.Commit.X64.HeapAt c.H d.dmem q →
      ¬ scratchRet c.m0 c.S q ∧ q ≠ c.itA ∧ ¬ DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q)
    (w0 : Nat) : ∀ q, c.hoBf σc lines d q → ¬ hoK.Stk (c.kctx w0) q ∧ ¬ (c.kctx w0).X.Shared lines d.dmem q := by
  have hD := hd.choose_spec.1
  rintro q (hJ | ⟨b, hb, hin⟩ | ⟨i, hi, hc⟩ | ⟨-, -, -, hs, hsh⟩)
  · exact c.J_kit h hS hd w0 hJ
  · obtain ⟨hs, nit, reads⟩ := hH q ⟨b, hb, hin⟩
    refine ⟨fun hst ↦ hs ((Pre.kstk_iff hS rfl w0).mp hst), ?_⟩
    rintro ((⟨-, hpm⟩ | hi | ⟨j, hj, hl⟩) | (hst | hi | hcl))
    · exact reads (.inl (hD.2.2.2.1 q hpm))
    · exact nit (eq_of_inRange_one hi)
    · exact ((hJH.1 b hb).2 q hin).2.2 j hj (.inr hl)
    · rcases hst with h1 | h1 | h1
      · exact reads (.inr (.inl h1))
      · exact reads (.inr (.inr (.inl h1)))
      · exact reads (.inr (.inr (.inr (.inr h1))))
    · exact nit (eq_of_inRange_one hi)
    · exact reads (.inr (.inr (.inr (.inl hcl))))
  · exact h.cell_off hS (K := hoK) rfl hd w0 i hi q hc
  · exact ⟨fun hst ↦ hs ((Pre.kstk_iff hS rfl w0).mp hst), hsh⟩

/-- **`kit_drain_lin`'s `hBf` for the hand-over's output's bytes**: a byte the output does not hold and the runtime
cannot change at the call (none of its, no scratch line) is none of the claims' footprints (`W`, in `J`), no
`SCRATCH` cell (the job's thread-local memory), in no block the claims allocate (`B`, in `Fresh`: rev 3), and no
pointer word the renaming changes (`P`, in `J`, `Fresh` or the cells: the held draft R1'(a) rev 6). -/
theorem Call.hoBf_drain (h : Pre c) (hF : c.FreshOff) {bs : List Nat} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hd : c.DoneAt bs σc lines d)
    {W : Claim → BitVec 64 → Prop} {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop}
    (hW : ∀ cl p, W cl p → c.J p) (hB : ∀ d' p, B d' p → c.j.Fresh p)
    (hP : ∀ p, P p → c.J p ∨ c.j.Fresh p ∨
      ∃ i < c.T, InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes p) :
    ∀ q, ¬ c.hoBf σc lines d q → ¬ σc.own q →
      (∀ i < c.T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) →
      (∀ cl, ¬ W cl q) ∧ ¬ (∃ i < c.T, InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q) ∧
        (∀ d', ¬ B d' q) ∧ ¬ P q := by
  intro q hq ho hl
  have hfr := c.hoBf_fresh h hF hd hq ho hl
  refine ⟨fun cl hw ↦ hq (.inl (hW cl q hw)), fun hc ↦ hq (.inr (.inr (.inl hc))), fun d' hb ↦ hfr (hB d' q hb),
    fun hp ↦ ?_⟩
  rcases hP q hp with h1 | h1 | h1
  · exact hq (.inl h1)
  · exact hfr h1
  · exact hq (.inr (.inr (.inl h1)))

end

end

end ProverX64V3Clmul.Ntt.Transform
