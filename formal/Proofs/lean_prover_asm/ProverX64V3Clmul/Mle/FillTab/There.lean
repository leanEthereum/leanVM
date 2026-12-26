module

public import ProverX64V3Clmul.Mle.FillTab.Disp
public import ProverAsm.Runtime.ThereOf

/-!
# The pool at a call that may dispatch (x86-64)

`Disp.There` (Contract.lean) is what a dispatch needs of the pool besides the shared memory (`DispAt`): the pool ready (`PoolReady`), what a worker's
start writes and reads in its place (`StartReady`), and the words that only the threads' code reads (`ThreadRo`) off `IN_TASK` and the `SCRATCH` cells.
`There.entryOk` gives `EntryOk` at the entry of a function that has both, `There.next` carries `There` along the run (`CallSince`): a worker may start
or go to sleep in between.
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 LeanVM.Parameters ProverX64V3Clmul.Runtime
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

public section

variable [Kraken.Labels] {X : Disp} {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {rt : Runtime} {S : Nat} {m : MachineData}
  {d : DataMem} {q vt : BitVec 64}

/-- The bytes of a dispatch's pool and its threads are shared bytes. -/
theorem poolBytes_fixed (hthr : σ.thr = X.thr) (hq : PoolBytes σ X.T X.p X.wp X.cell X.tbs d q) : X.Fixed d q := by
  rcases hq with (hq | hq | hq | hq | hq) | hq
  · exact .inl ⟨hq.1, hq⟩
  · exact .inr (.inr (.inl (.inl (.inl hq))))
  · exact .inr (.inr (.inl (.inl (.inr (.inl hq)))))
  · exact .inr (.inr (.inl (.inr (.inr hq))))
  · exact .inr (.inr (.inl (.inl (.inr (.inr hq)))))
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))
    unfold Disp.Work
    unfold WorkerMem StartMem at hq ⊢
    rw [hthr] at hq
    exact hq

/-- The words that only the threads' code reads are shared bytes. -/
theorem Disp.shared_of_ro (hT : 2 ≤ X.T) (hq : ThreadRo q) : X.Shared lines d q :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨hT, hq⟩))))))

/-- **The dispatch does not write the words that only the threads' code reads.** -/
theorem Disp.There.ro_not_W (h : X.There σ lines d) (hD : DispAt X σ lines d) (hT : 2 ≤ X.T) (hq : ThreadRo q) : ¬ X.W lines d q := by
  obtain ⟨n1, n2⟩ := (h.ready.2.2.2 hT).2.2 q hq
  rintro (hw | hw | ⟨i, hi, hl⟩)
  · exact hw.2.elim n1 fun hl ↦ n2 ((Disp.late_iff hD.thr).mp hl)
  · exact h.itRo (Runtime.eq_of_inRange_one hw ▸ hq)
  · exact hD.linesApart i hi q hl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨hT, hq⟩))))))))

/-- **The trampoline's constant is none of the pool's bytes.** -/
theorem Disp.There.const_off (h : X.There σ lines d) (hD : DispAt X σ lines d) (hq : InRange (addrOf fillConst) 32 q) :
    ¬ PoolBytes σ X.T X.p X.wp X.cell X.tbs d q := fun hb ↦ by
  obtain ⟨h1, h2⟩ := h.constRo q hq
  rcases hb with (hb | hb | hb | hb | hb) | hb
  · exact (hD.apart q (.inl ⟨hb.1, .inl hb⟩)).2.2.2.2.2 hq
  · exact h1 (.inl hb)
  · exact h1 (.inr (.inl hb))
  · exact h2 hb
  · exact h1 (.inr (.inr hb))
  · obtain ⟨j, hj, rfl⟩ := EqTabSer.eq_add_of_inRange hq
    refine hD.constWork j hj ?_
    unfold Disp.Work
    unfold WorkerMem StartMem at hb ⊢
    rw [hD.thr] at hb
    exact hb

/-- `fill_eq_table`'s vtable slot, for `There.entryOk`. -/
theorem DispAt.vtOk (hD : DispAt X σ lines m.dmem) (hst : ∀ q, scratchRet m S q → ¬ X.Shared lines m.dmem q) :
    ∀ q, InRange (addrOf vtLabel + BitVec.ofNat 64 vtableCall) 8 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratchRet m S q ∧
      ¬ InRegions (Scratches.regions ⟨X.tbs, X.off, lines⟩ X.T) q := fun q hq ↦ by
  have hs : X.Shared lines m.dmem q := .inr (.inr (.inr (.inr (.inl hq))))
  refine ⟨hD.mapped q hs, (hD.own q hs).1, fun hc ↦ hst q hc hs, fun ⟨r, hr, hin⟩ ↦ ?_⟩
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
  have hi := List.mem_range.1 hi
  rcases List.mem_cons.1 hr with rfl | hr
  · exact (hD.cellsApart i hi q hin).2.1 hq
  · obtain rfl := List.mem_singleton.1 hr
    exact hD.linesApart i hi q hin (.inr (.inr (.inr (.inr (.inr (.inl hq))))))

/-- **The pool's bytes at the entry of a function that dispatches** (`EntryOk`). -/
theorem Disp.There.entryOk (h : X.There σ lines m.dmem) (hrt : RtPre rt S σ m) (hD : DispAt X σ lines m.dmem)
    (hst : ∀ q, scratchRet m S q → ¬ X.Shared lines m.dmem q)
    (hvt : ∀ q, InRange (vt + BitVec.ofNat 64 vtableCall) 8 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratchRet m S q ∧
      ¬ InRegions (Scratches.regions ⟨X.tbs, X.off, lines⟩ X.T) q) :
    EntryOk rt S σ X.T X.p X.wp X.cell ⟨X.tbs, X.off, lines⟩ [] vt m := by
  -- A fixed byte that is in no `SCRATCH` cell is in no region of the scratches.
  have reg : ∀ q, X.Fixed m.dmem q → (∀ i < X.T, ¬ InRange (scratchCell (X.tbs i) X.off) scratchCellBytes q) →
      ¬ InRegions (Scratches.regions ⟨X.tbs, X.off, lines⟩ X.T) q := fun q hf hc ⟨r, hr, hin⟩ ↦ by
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
    have hi := List.mem_range.1 hi
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hc i hi hin
    · obtain rfl := List.mem_singleton.1 hr
      exact hD.linesApart i hi q hin hf
  have hsh : ∀ q, X.Fixed m.dmem q → X.Shared lines m.dmem q := fun q hf ↦ Disp.shared_iff.mpr (.inl hf)
  have key : ∀ q, X.Fixed m.dmem q → (∀ i < X.T, ¬ InRange (scratchCell (X.tbs i) X.off) scratchCellBytes q) →
      ¬ scratchRet m S q ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (Scratches.regions ⟨X.tbs, X.off, lines⟩ X.T) q := fun q hf hc ↦
    ⟨fun hs ↦ hst q hs (hsh q hf), (hD.own q (hsh q hf)).1, (hD.own q (hsh q hf)).2 hc, reg q hf hc⟩
  refine ⟨hrt, h.ready, ⟨fun q hq hs ↦ ?_, hD.pub.topoNw, hD.pub.poolNw, fun q hq ↦ ?_, fun hT q hq ↦ ?_, h.start⟩, ?_, fun q ⟨_, h', _⟩ ↦ absurd h' List.not_mem_nil,
    fun _ _ _ ⟨_, h', _⟩ ↦ absurd h' List.not_mem_nil, fun q hq ↦ ?_⟩
  · have ha := hD.apart q (.inl ⟨hq.1, .inl hq⟩)
    rcases hs with hs | hs | hs | hs
    · exact ha.1 (.inl hs)
    · exact ha.1 (.inr (.inl hs))
    · exact ha.2.1 hs
    · exact ha.1 (.inr (.inr hs))
  · rw [List.append_nil]
    refine key q (poolBytes_fixed hD.thr hq) fun i hi hc ↦ ?_
    obtain ⟨c1, -, c3⟩ := hD.cellsApart i hi q hc
    rcases hq with (hq | hq | hq | hq | hq) | hq
    · exact (hD.apart q (.inl ⟨hq.1, .inl hq⟩)).2.2.2.1 i hi hc
    · exact c1 (.inl (.inl hq))
    · exact c1 (.inl (.inr (.inl hq)))
    · exact c1 (.inr (.inr hq))
    · exact c1 (.inl (.inr (.inr hq)))
    · refine c3 ?_
      unfold Disp.Work
      unfold WorkerMem StartMem at hq ⊢
      rw [hD.thr] at hq
      exact hq
  · obtain ⟨a, b, c, d⟩ := key q (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨hT, hq⟩)))))))) fun i hi hc ↦ h.cellRo i hi q hc hq
    exact ⟨a, b, c, d, fun r hr ↦ absurd hr List.not_mem_nil⟩
  · rintro q ⟨r, hr, hin⟩ hs
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
    have hi := List.mem_range.1 hi
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hst q hs (.inr (.inr (.inr (.inl ⟨i, hi, hin⟩))))
    · obtain rfl := List.mem_singleton.1 hr
      exact hst q hs (.inl (.inr (.inr ⟨i, hi, hin⟩)))
  · rw [List.append_nil]
    exact hvt q hq

/-- **The pool at a later state of the run**: workers may have started since the entry `m`. -/
theorem Disp.There.next (h : X.There σ lines m.dmem) (E : EntryOk rt S σ X.T X.p X.wp X.cell ⟨X.tbs, X.off, lines⟩ [] vt m) (hT : 2 ≤ X.T)
    (L : CallSince X.T X.p X.wp [] σ lines m.dmem σ' lines' d) (hD : DispAt X σ' lines' d)
    (hlive : ∀ b ∈ σ.live, 0 < b.2 → (∀ i < X.T, b ≠ lineBlock (lines i)) → b ∈ σ'.live)
    (hro : ∀ q, ThreadRo q → d.get? q = m.dmem.get? q) : X.There σ' lines' d := by
  have F := since_facts (sc := ⟨X.tbs, X.off, lines⟩) hT E L fun b hb hne _ ↦ hlive b hb (E.rt.2.2.1.2.2 b hb).2.2.2.2.1 hne
  obtain ⟨r1, r2, r3⟩ := E.ready.2.2.2 hT
  have hlo := E.ready.2.2.1
  have hpp := hD.pool hT
  refine ⟨h.itE, ⟨⟨hD.pub.topo, fun hT ↦ ?_, hD.w0E ▸ hD.pub.cellW, hD.tls, hD.cellE, E.ready.1.2.2.2.2.2.1, fun _ ↦ F.live, ?_, ?_⟩, hD.cellsGot,
    fun _ q hq ↦ hlo hT q (lateMem_same L.threads hq), fun _ ↦ ⟨fun hl ↦ r1 (lateMem_same L.threads hl), fun i h0 hi ↦ by rw [L.threads.1]; exact r2 i h0 hi,
      fun q hq ↦ ⟨fun hm ↦ (poolMem_since (sc := ⟨X.tbs, X.off, lines⟩) hT L hm).elim (r3 q hq).1 fun hl ↦ (r3 q hq).2 (.inl hl), fun hl ↦ (r3 q hq).2 (lateMem_same L.threads hl)⟩⟩⟩,
    F.start hro, h.itRo, h.cellRo, h.constRo⟩
  · have := hD.pool hT
    rwa [h.itE] at this
  · exact ProverX64V3Clmul.Runtime.PoolAt.staticMapped hpp.pool
  · exact ProverX64V3Clmul.Runtime.PoolAt.noPanic hpp.pool

end

#guard_axioms Disp.There.ro_not_W
#guard_axioms Disp.There.entryOk
#guard_axioms Disp.There.next

end ProverX64V3Clmul.Mle.FillTab
