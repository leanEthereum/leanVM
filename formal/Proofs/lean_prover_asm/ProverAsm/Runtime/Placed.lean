module

public import ProverAsm.Runtime.SlotJob
public import ProverAsm.Runtime.Bytes

/-! # From the site's memory to the machine's, and back

The machine of a dispatch starts from the entry's memory with the claims' stacks at any legal place (`Placed`), and ends in one
without them (`EndMem`). A client states its facts of the real entry `D.m` (`EntryAt`): `EntryAt.ok` gives them for the machine's
start, `LocalEnd.real` takes the job's result back to the real memory, and `LocalJob.dispatch` and `SlotJob.dispatch` are the whole step for such a job.
Nothing here is trusted. -/

namespace ProverAsm.Runtime

open NativeRustcX64 LocalJob

@[expose] public section

/-- A legal choice exists for each memory and each number of workers: the running thread's own stack, for all. -/
theorem Placed.own {S T : Nat} {σ : RtState} {m : MachineData} (hs : StackOk m (S + drainFrame))
    (ha : (rspOf m).toNat % 16 = 8) (hm : ∀ q, scratch m (S + drainFrame) q → (m.dmem.get? q).isSome) :
    Placed S T (fun _ ↦ rspOf m - 16#64) σ m m.dmem := by
  have h1 : ∀ q, InRange (rspOf m - 16#64 - BitVec.ofNat 64 S) (S + 8) q → scratch m (S + drainFrame) q := by
    intro q hq
    unfold StackOk drainFrame at hs
    unfold scratch
    unfold InRange drainFrame at *
    have := (rspOf m).isLt
    bv_omega
  refine ⟨fun w _ ↦ ?_, fun w _ q hq ↦ ⟨hm q (h1 q hq), .inl (h1 q hq)⟩, fun _ _ ↦ rfl⟩
  unfold StackOk drainFrame at hs
  have := (rspOf m).isLt
  refine ⟨?_, ?_, ?_⟩ <;> bv_omega

/-- What `drain`'s precondition says of the real entry (`DrainSpecMachine`), and that the pool's memory and what the pool's code
reads are off `drain`'s stack, the runtime's memory and the scratches. -/
structure EntryAt [Kraken.Labels] (D : Disp) : Prop where
  idsOk : D.idsOk
  idAt : ∀ i, D.idAt i = D.tbs i + addrOf workerIdDtpoffLabel
  rt : RtAt D.rt D.σ D.m.dmem
  tls : TlsScratch D.σ D.T D.tbs D.off D.lines D.m.dmem
  loc : ∀ q, scratch D.m (D.S + drainFrame) q ∨ D.Id q ∨ InRange (reg D.m .rdi + BitVec.ofNat 64 poolCounter) 8 q →
    OffRt D.σ D.T D.tbs D.off D.lines q ∧ (D.m.dmem.get? q).isSome
  cell : ∀ q, D.Id q → ¬ scratch D.m (D.S + drainFrame) q
  bar : ∀ q, D.Barred q → ¬ scratch D.m (D.S + drainFrame) q ∧ ¬ D.Id q ∧
    ¬ RtMem D.σ D.T D.lines D.m.dmem q ∧ ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q
  fix : ∀ q, D.Fixed q → ¬ scratch D.m (D.S + drainFrame) q ∧
    ¬ RtMem D.σ D.T D.lines D.m.dmem q ∧ ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q
  there : PoolThere D.S D.T D.tbs D.off D.cell D.σ D.lines D.job D.wp D.m

theorem not_isSome {α : Type} {o : Option α} (h : o.isNone = true) : ¬ o.isSome = true := by
  cases o <;> simp_all

section
variable {D : Disp}

/-- A claim's stack is unmapped at the entry, or in `drain`'s scratch stack. -/
theorem Placed.stk (P : Placed D.S D.T D.stk D.σ D.m D.mem) {q : BitVec 64} (h : ∃ w < D.T, D.Stk w q) :
    (D.mem.get? q).isSome ∧
      (scratch D.m (D.S + drainFrame) q ∨ (D.m.dmem.get? q).isNone ∧ ¬ D.σ.own q ∧ ¬ InHole q) := by
  obtain ⟨w, hw, hq⟩ := h
  exact P.new w hw q hq

theorem Placed.eq (P : Placed D.S D.T D.stk D.σ D.m D.mem) {q : BitVec 64} (h : ¬ ∃ w < D.T, D.Stk w q) :
    D.mem.get? q = D.m.dmem.get? q := P.same q fun w hw hq ↦ h ⟨w, hw, hq⟩

/-- What is data memory at the entry and off `drain`'s scratch stack is in no claim's stack. -/
theorem Placed.off (P : Placed D.S D.T D.stk D.σ D.m D.mem) {q : BitVec 64} (hm : (D.m.dmem.get? q).isSome)
    (hs : ¬ scratch D.m (D.S + drainFrame) q) : ¬ ∃ w < D.T, D.Stk w q := fun h ↦
  (P.stk h).2.elim hs fun h' ↦ not_isSome h'.1 hm

theorem Placed.mapped (P : Placed D.S D.T D.stk D.σ D.m D.mem) {q : BitVec 64} (hm : (D.m.dmem.get? q).isSome) :
    (D.mem.get? q).isSome := by
  by_cases h : ∃ w < D.T, D.Stk w q
  · exact (P.stk h).1
  · rw [P.eq h]; exact hm

/-- The machine's start has no more memory from which blocks can come. -/
theorem Placed.rtMem (P : Placed D.S D.T D.stk D.σ D.m D.mem) {q : BitVec 64} (h : RtMem D.σ D.T D.lines D.mem q) :
    RtMem D.σ D.T D.lines D.m.dmem q := by
  refine h.imp id (Or.imp (fun h ↦ ?_) id)
  cases e : (D.m.dmem.get? q).isSome with
  | true => exact absurd (P.mapped e) (not_isSome h)
  | false => rw [← Option.not_isSome, e]; rfl

/-- Such memory at the entry, off the claims' stacks, is so at the machine's start. -/
theorem Placed.rtMem' (P : Placed D.S D.T D.stk D.σ D.m D.mem) {q : BitVec 64} (hs : ¬ ∃ w < D.T, D.Stk w q)
    (h : RtMem D.σ D.T D.lines D.m.dmem q) : RtMem D.σ D.T D.lines D.mem q :=
  h.imp id (Or.imp (fun h ↦ by rw [P.eq hs]; exact h) id)

theorem counts_pool {p q : BitVec 64} (h : Counts p q) : InRange p poolBytes q := by
  unfold Counts poolEntry poolExited at h
  unfold poolBytes
  unfold InRange at *
  bv_omega

theorem ctr_pool {p q : BitVec 64} (h : InRange (p + BitVec.ofNat 64 poolCounter) 8 q) : InRange p poolBytes q := by
  unfold poolCounter at h
  unfold poolBytes
  unfold InRange at *
  bv_omega

/-- Two memories that agree on the handles and the `Once` words change to a third in the same way. -/
theorem Woken.congr {T : Nat} {wp : BitVec 64} {thr : Nat → BitVec 64} {d e d' : DataMem}
    (he : ∀ i < T, ∀ k < 12, d.get? (wp + BitVec.ofNat 64 (workerBytes * i + k)) = e.get? (wp + BitVec.ofNat 64 (workerBytes * i + k)))
    (h : Woken T wp thr d d') : Woken T wp thr e d' := by
  intro i h0 hi
  have adr : ∀ a k, wp + BitVec.ofNat 64 a + BitVec.ofNat 64 k = wp + BitVec.ofNat 64 (a + k) := fun a k ↦ by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have o1 : ∀ j < 4, d.get? (onceAddr wp i + BitVec.ofNat 64 j) = e.get? (onceAddr wp i + BitVec.ofNat 64 j) := fun j hj ↦ by
    unfold onceAddr
    rw [adr, Nat.add_assoc]
    exact he i hi _ (by unfold workerOnce; omega)
  have hn : threadOf d wp i = threadOf e wp i := by
    unfold threadOf
    refine congrArg _ (wordOf_congr fun j hj ↦ ?_)
    rw [adr]
    exact he i hi j (by omega)
  obtain ⟨h1, h2⟩ := h i h0 hi
  exact ⟨fun hw ↦ hn ▸ h1 (wordAt_congr hw o1), fun hw ↦ h2 fun h' ↦ hw (wordAt_congr h' fun j hj ↦ (o1 j hj).symm)⟩

/-- The bytes of the pool's counts are data memory when the wait is over. -/
theorem Waited.mapped {p : BitVec 64} {j : Nat} {d : DataMem} (h : Waited p j d) {q : BitVec 64} (hq : Counts p q) :
    (d.get? q).isSome := hq.elim (fun h' ↦ mapped_at (fun i hi ↦ h.1.1 i hi) h') fun h' ↦ mapped_at (fun i hi ↦ h.2.1 i hi) h'

variable {j : Nat} {M d : DataMem}

theorem EndMem.eq (h : EndMem D.S D.T D.stk D.m j M d) {q : BitVec 64} (h1 : ¬ ∃ w < D.T, D.Stk w q)
    (h2 : ¬ Counts (reg D.m .rdi) q) : d.get? q = M.get? q := h.2.2 q h1 h2

/-- What stays data memory in the machine stays so. -/
theorem EndMem.mapped (h : EndMem D.S D.T D.stk D.m j M d) {q : BitVec 64} (hm : (D.m.dmem.get? q).isSome)
    (hM : (M.get? q).isSome) : (d.get? q).isSome := by
  by_cases h1 : ∃ w < D.T, D.Stk w q
  · exact (h.1 q h1).trans hm
  · by_cases h2 : Counts (reg D.m .rdi) q
    · exact h.2.1.mapped h2
    · rw [h.eq h1 h2]; exact hM

variable [Host]

/-- The runtime's state in another memory: the same bytes where the runtime owns them and in the GOT slots, blocks mapped. -/
theorem rtAt_congr {rt : Runtime} {σ : RtState} {d d' : DataMem} (h : RtAt rt σ d)
    (ho : ∀ q, σ.own q → d'.get? q = d.get? q) (hb : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → (d'.get? q).isSome)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, d'.get? (gotAddr l + BitVec.ofNat 64 i) = d.get? (gotAddr l + BitVec.ofNat 64 i)) :
    RtAt rt σ d' := by
  obtain ⟨hi, ⟨hl1, hl2, hl3⟩, hg1, hg2⟩ := h
  refine ⟨rt.inv_frame _ _ _ hi ho, ⟨hl1, hl2, fun b hb' ↦ ⟨fun i hi ↦ hb b hb' _ ?_, (hl3 b hb').2⟩⟩,
    fun l hl ↦ ⟨wordAt_congr (hg1 l hl).1 (hg l hl), (hg1 l hl).2⟩, hg2⟩
  have := (hl3 b hb').2.1
  unfold NoWrap at this
  unfold InRange
  bv_omega

/-- The runtime's GOT slots are data memory. -/
theorem got_mapped {rt : Runtime} {σ : RtState} {d : DataMem} (h : RtAt rt σ d) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat}
    (hi : i < 8) : (d.get? (gotAddr l + BitVec.ofNat 64 i)).isSome := (h.2.2.1 l hl).1.1 i hi

omit [Host] in
/-- A live block's bytes are data memory. -/
theorem live_mapped [Kraken.Labels] {rt : Runtime} {σ : RtState} {d : DataMem} (h : RtAt rt σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    {q : BitVec 64} (hq : InRange b.1 b.2 q) : (d.get? q).isSome := mapped_at (h.2.1.2.2 b hb).1 hq

omit [Host] in
/-- A parker word is in its worker's record, a live block. -/
theorem prk_rec {d : DataMem} {wp q : BitVec 64} {i : Nat} (h : InRange (parkerOf d wp i) 4 q) : InRange (threadOf d wp i) threadBytes q := by
  unfold parkerOf threadParker at h
  unfold threadOf threadBytes
  unfold InRange at *
  bv_omega

/-- The parker words of `Disp.Ctr` are pool's memory, data memory, and among what the threads write (`LateFree`). -/
theorem EntryAt.prk (E : EntryAt D) {i : Nat} {q : BitVec 64} (h0 : 0 < i) (hi : i < D.T) (hw : WordAt D.m.dmem (onceAddr D.wp i) 4 0)
    (h : InRange (parkerOf D.m.dmem D.wp i) 4 q) : PoolMem (reg D.m .rdi) D.wp D.T D.m.dmem q ∧ (D.m.dmem.get? q).isSome ∧
      LateFree D.σ D.wp D.T D.tbs q ∧ ¬ InRange D.wp (workerBytes * D.T) q := by
  obtain ⟨r1, r2⟩ := E.there.live.2.2.1 i hi hw
  have h' := prk_rec h
  refine ⟨⟨E.there.two, .inr (.inr ⟨i, hi, hw, h⟩)⟩, live_mapped E.rt r1 h', .inl (.inl (.inl ⟨i, h0, hi, .inl ?_⟩)),
    apart_off (live_apart E.rt.2.1.2.1 _ r1 _ E.there.live.2.1 r2) (E.rt.2.1.2.2 _ r1).2.1 (E.rt.2.1.2.2 _ E.there.live.2.1).2.1 h'⟩
  rw [← (E.there.live.2.2.2 i h0 hi).2.2 hw]
  exact h'

/-- A byte off the pool's memory (`Disp.Barred`) is none of `Disp.Ctr`: for `LocalJob.bytes`. -/
theorem EntryAt.not_ctr (E : EntryAt D) {q : BitVec 64} (h : ¬ D.Barred q) : ¬ D.Ctr q := by
  rintro (h' | ⟨i, h0, hi, hw, h'⟩)
  · exact h (.inl (.inl (ctr_pool h')))
  · exact h (.inl (.inr (.inl (E.prk h0 hi hw h').1)))

theorem EntryAt.cell_mapped (E : EntryAt D) {w : Nat} (hw : w < D.T) {q : BitVec 64}
    (h : InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) : (D.m.dmem.get? q).isSome :=
  mapped_at (E.tls w hw).1.2.2.2.2.2.2.2.2.1 h

/-- A line's bytes are data memory. -/
theorem EntryAt.line_mapped (E : EntryAt D) {w : Nat} (hw : w < D.T) {q : BitVec 64}
    (h : InRange (lineBlock (D.lines w)).1 (lineBlock (D.lines w)).2 q) : (D.m.dmem.get? q).isSome :=
  live_mapped E.rt ((E.tls w hw).2.1 (line_pos h)) h

/-- **The real entry's facts, for the machine's start.** -/
theorem EntryAt.ok (E : EntryAt D) (P : Placed D.S D.T D.stk D.σ D.m D.mem) : EntryOk D := by
  have off : ∀ q, OffRt D.σ D.T D.tbs D.off D.lines q → scratch D.m (D.S + drainFrame) q → True := fun _ _ _ ↦ trivial
  have cellEq : ∀ w < D.T, ∀ q, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q → D.mem.get? q = D.m.dmem.get? q :=
    fun w hw q hq ↦ P.eq (P.off (E.cell_mapped hw hq) fun hs ↦ (E.loc q (.inl hs)).1.2.2 w hw (.inl hq))
  have nst : ∀ q, ¬ scratch D.m (D.S + drainFrame) q → (D.m.dmem.get? q).isSome → ¬ D.Stacks q :=
    fun q hs hm ↦ not_or.2 ⟨P.off hm hs, hs⟩
  have som : ∀ q, ¬ RtMem D.σ D.T D.lines D.m.dmem q → (D.m.dmem.get? q).isSome := fun q h ↦ by
    cases e : (D.m.dmem.get? q).isSome with
    | true => rfl
    | false => exact absurd (.inr (.inl (by rw [← Option.not_isSome, e]; rfl))) h
  constructor
  case rt =>
    refine rtAt_congr E.rt (fun q hq ↦ P.eq fun h ↦ ?_) (fun b hb q hq ↦ P.mapped (live_mapped E.rt hb hq)) fun l hl i hi ↦
      P.eq (P.off (got_mapped E.rt hl hi) fun hs ↦ (E.loc _ (.inl hs)).1.2.1 l hl i hi (by simp [InRange]))
    exact (P.stk h).2.elim (fun hs ↦ (E.loc q (.inl hs)).1.1 hq) fun h ↦ h.2.1 hq
  case tls =>
    intro w hw
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := E.tls w hw
    refine ⟨scratchAt_congr h1 (cellEq w hw) fun i hi ↦ P.mapped (h1.2.2.2.2.2.2.2.1 i hi), h2, h3, h4, h5, fun p hp ↦ ?_, h7⟩
    obtain ⟨h8, h9⟩ := h6 p hp
    exact ⟨P.mapped h8, h9⟩
  case loc =>
    intro q hq
    have key : scratch D.m (D.S + drainFrame) q ∨ D.Id q ∨ D.Ctr q →
        OffRt D.σ D.T D.tbs D.off D.lines q ∧ (D.mem.get? q).isSome := fun h ↦ by
      rcases h with h | h | h | ⟨i, h0, hi, hw, h⟩
      · exact ⟨(E.loc q (.inl h)).1, P.mapped (E.loc q (.inl h)).2⟩
      · exact ⟨(E.loc q (.inr (.inl h))).1, P.mapped (E.loc q (.inr (.inl h))).2⟩
      · exact ⟨(E.loc q (.inr (.inr h))).1, P.mapped (E.loc q (.inr (.inr h))).2⟩
      · obtain ⟨h1, h2, -⟩ := E.prk h0 hi hw h
        exact ⟨(E.there.far q (.inl h1)).1, P.mapped h2⟩
    rcases hq with (h | h) | h
    · obtain ⟨h1, h2 | ⟨h2, h3, -⟩⟩ := P.stk h
      · exact key (.inl h2)
      · refine ⟨⟨h3, fun l hl i hi hin ↦ not_isSome h2 ?_, fun w hw ↦ ?_⟩, h1⟩
        · have e : gotAddr l + BitVec.ofNat 64 i = q := by
            unfold InRange at hin
            bv_omega
          exact e ▸ got_mapped E.rt hl hi
        · rintro (h4 | h4)
          · exact not_isSome h2 (E.cell_mapped hw h4)
          · exact not_isSome h2 (E.line_mapped hw h4)
    · exact key (.inl h)
    · exact key (.inr h)
  case cell => exact fun q hq ↦ nst q (E.cell q hq) (E.loc q (.inr (.inl hq))).2
  case bar =>
    intro q hq
    obtain ⟨h1, h2, h3, h4⟩ := E.bar q hq
    exact ⟨nst q h1 (som q h3), h2, fun h ↦ h3 (P.rtMem h), h4⟩
  case fix =>
    intro q hq
    obtain ⟨h1, h3, h4⟩ := E.fix q hq
    exact ⟨nst q h1 (som q h3), fun h ↦ h3 (P.rtMem h), h4⟩

/-! ## The real memory when the wait is over -/

/-- The memory from which blocks can come is as in the machine. -/
theorem EndMem.src (E : EntryAt D) (P : Placed D.S D.T D.stk D.σ D.m D.mem) (h : EndMem D.S D.T D.stk D.m j M d)
    {q : BitVec 64} (hq : RtMem D.σ D.T D.lines D.mem q) : d.get? q = M.get? q := by
  refine h.eq (fun h1 ↦ ?_) fun h2 ↦ (E.bar q (.inl (.inl (counts_pool h2)))).2.2.1 (P.rtMem hq)
  exact (E.ok P).loc_src (.inl (.inl h1)) (src_iff.2 hq)

/-- **The runtime's step, on the real memory.** -/
theorem EndMem.rtStep (E : EntryAt D) (P : Placed D.S D.T D.stk D.σ D.m D.mem) (h : EndMem D.S D.T D.stk D.m j M d)
    {σ' : RtState} {lines' : Nat → BitVec 64 × Nat}
    (hs : RtStep D.rt D.T D.tbs D.off D.σ D.lines σ' lines' D.ent { D.ent with dmem := M }) :
    RtStep D.rt D.T D.tbs D.off D.σ D.lines σ' lines' D.m { D.m with dmem := d } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hs
  have cellEq : ∀ w < D.T, ∀ q, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q → d.get? q = M.get? q :=
    fun w hw q hq ↦ h.eq (P.off (E.cell_mapped hw hq) fun hs ↦ (E.loc q (.inl hs)).1.2.2 w hw (.inl hq)) fun hc ↦
      (E.bar q (.inl (.inl (counts_pool hc)))).2.2.2 w hw hq
  refine ⟨rtAt_congr h1 (fun q hq ↦ h.src E P (h5 q hq)) (fun b hb q hq ↦ ?_) fun l hl i hi ↦ h.eq ?_ fun hc ↦ ?_,
    fun w hw ↦ ?_, fun w hw q hq ↦ P.rtMem (h3 w hw q hq), h4, fun q hq ↦ P.rtMem (h5 q hq),
    fun b hb hb' q hq ↦ P.rtMem (h6 b hb hb' q hq), h7⟩
  · by_cases h0 : b ∈ D.σ.live
    · exact h.mapped (live_mapped E.rt h0 hq) (live_mapped h1 hb hq)
    · rw [h.src E P (h6 b hb h0 q hq)]; exact live_mapped h1 hb hq
  · exact P.off (got_mapped E.rt hl hi) fun hs ↦ (E.loc _ (.inl hs)).1.2.1 l hl i hi (by simp [InRange])
  · exact (E.there.far _ (.inl ⟨E.there.two, .inl (counts_pool hc)⟩)).1.2.1 l hl i hi (by simp [InRange])
  · obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := h2 w hw
    refine ⟨scratchAt_congr k1 (cellEq w hw) fun i hi ↦ ?_, k2, k3, k4, k5, fun p hp ↦ ?_, k7⟩
    · have hin : InRange (lineBlock (lines' w)).1 (lineBlock (lines' w)).2 ((lines' w).1 + BitVec.ofNat 64 i) := by
        have hb := (h1.2.1.2.2 _ (k2 (by unfold lineBytes at hi; omega))).2.1
        unfold lineBlock at hb ⊢
        unfold NoWrap at hb
        unfold InRange
        simp only at hb ⊢
        bv_omega
      rw [h.src E P (h3 w hw _ hin)]
      exact k1.2.2.2.2.2.2.2.1 i hi
    · obtain ⟨k8, k9⟩ := k6 p hp
      exact ⟨h.mapped ((E.tls w hw).2.2.2.2.2.1 p hp).1 k8, k9⟩

/-- **What a `LocalJob` or a `SlotJob` leaves, in the real memory.** -/
theorem LocalEnd.real {U A : Prop} {R W : Claim → BitVec 64 → Prop}
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {γ : Ghost} (E : EntryAt D) (P : Placed D.S D.T D.stk D.σ D.m D.mem)
    (hb : ∀ c q, ClaimOf D.T D.job.tasks c → R c q ∨ W c q → ¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ RtMem D.σ D.T D.lines D.mem q ∧
      ¬ D.Barred q ∧ ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q)
    (hf : ∀ c bs d d', ClaimOf D.T D.job.tasks c → Q c bs d → (∀ q, R c q ∨ W c q ∨ InWords bs q → d'.get? q = d.get? q) → Q c bs d')
    (hp : LocalPost D U A W Q γ M)
    (h : EndMem D.S D.T D.stk D.m j M d) : LocalMid D U A W Q γ d := by
  obtain ⟨cs, gs, lines', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hp
  have job : ∀ c q, ClaimOf D.T D.job.tasks c → R c q ∨ W c q → d.get? q = M.get? q := fun c q hc hq ↦ by
    obtain ⟨a1, -, -, a4, -⟩ := hb c q hc hq
    exact h.eq (fun h' ↦ a1 (.inl (.inl h'))) fun h' ↦ a4 (.inl (.inl (counts_pool h')))
  refine ⟨cs, gs, lines', h1, fun c hc ↦ ⟨hf c _ _ _ (h1.claimOf c hc) (h2 c hc).1 fun q hq ↦ ?_, (h2 c hc).2⟩, h3, fun hu ↦
    ⟨(h4 hu).1, fun w hw q hq ↦ ?_⟩, h.rtStep E P h5, h6, fun q hq hn ↦ ?_, fun q hq hm ↦ ?_, fun ha q hm ↦ ?_, fun q hq ↦ ?_⟩
  · rcases hq with hq | hq | ⟨b, hb, hq⟩
    · exact job c q (h1.claimOf c hc) (.inl hq)
    · exact job c q (h1.claimOf c hc) (.inr hq)
    · refine h.src E P ?_
      obtain ⟨b1, -, b3 | ⟨w, hw, b3⟩⟩ := (h2 c hc).2 b hb
      · exact h5.2.2.2.2.2.1 b b1 b3 q hq
      · obtain ⟨rfl, -⟩ := mem_lineTok.1 b3
        exact .inr (.inr ⟨w, hw, hq⟩)
  · have hs := P.off (E.cell_mapped hw hq) fun hs ↦ (E.loc q (.inl hs)).1.2.2 w hw (.inl hq)
    rw [h.eq hs fun hc ↦ (E.bar q (.inl (.inl (counts_pool hc)))).2.2.2 w hw hq, (h4 hu).2 w hw q hq]
    exact P.eq hs
  · by_cases hs : ∃ w < D.T, D.Stk w q
    · rw [← Option.not_isSome, h.1 q hs, Option.not_isSome]; exact hn
    · have hc : ¬ Counts (reg D.m .rdi) q := fun hc ↦
        (E.bar q (.inl (.inl (counts_pool hc)))).2.2.1 (.inr (.inl hn))
      show (d.get? q).isNone
      rw [h.eq hs hc]
      exact h7 q hq (by show (D.mem.get? q).isNone; rw [P.eq hs]; exact hn)
  · exact h.mapped hm (h8 q (fun h' ↦ hq (P.rtMem h')) (P.mapped hm))
  · exact h.mapped hm (h9 ha q (P.mapped hm))
  · simp only [not_or] at hq
    obtain ⟨⟨q1, q2, q3⟩, q4, q5, q6⟩ := hq
    have hs : ¬ ∃ w < D.T, D.Stk w q := fun hs ↦ (P.stk hs).2.elim q1 fun h' ↦ q4 (.inr (.inl h'.1))
    rw [h.eq hs q3, h10 q ?_]
    · exact P.eq hs
    · rintro ((h' | h') | h' | h' | h')
      · exact h'.elim hs q1
      · exact q2 h'
      · exact q4 (P.rtMem h')
      · exact q5 h'
      · exact q6 h'

end

section
variable {D : Disp} [Host]

/-- What the pool's threads may write is data memory, and neither the runtime's nor a scratch's. -/
theorem EntryAt.late (E : EntryAt D) {q : BitVec 64} (h : LateFree D.σ D.wp D.T D.tbs q) :
    (D.m.dmem.get? q).isSome ∧ ¬ RtMem D.σ D.T D.lines D.m.dmem q ∧
      ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q := by
  have bar : D.PoolBar q → (D.m.dmem.get? q).isSome ∧ ¬ RtMem D.σ D.T D.lines D.m.dmem q ∧
      ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q := fun h ↦ by
    obtain ⟨-, -, h3, h4⟩ := E.bar q (.inl h)
    exact ⟨(by
      cases e : (D.m.dmem.get? q).isSome with
      | true => rfl
      | false => exact absurd (.inr (.inl (by rw [← Option.not_isSome, e]; rfl))) h3), h3, h4⟩
  rcases h with (h | ⟨i, h0, hi, h⟩) | ⟨i, h0, hi, h⟩
  · exact bar (.inr (.inr (.inr (.inr ⟨E.there.two, h⟩))))
  · obtain ⟨⟨h1, -, h3⟩, h4, -⟩ := E.there.ids i hi q h
    refine ⟨h4, ?_, fun w hw h' ↦ h3 w hw (.inl h')⟩
    rintro (h' | h' | ⟨w, hw, h'⟩)
    · exact h1 h'
    · exact not_isSome h' h4
    · exact h3 w hw (.inr h')
  · refine bar (.inr (.inl ⟨E.there.two, .inr (.inl ?_)⟩))
    have := (E.rt.2.1.2.2 _ E.there.live.2.1).2.1
    unfold NoWrap workerBytes at this
    unfold InRange workerBytes at *
    bv_omega

/-- The workers' array is no part of the `Pool`. -/
theorem EntryAt.arr_pool (E : EntryAt D) {q : BitVec 64} (h : InRange D.wp (workerBytes * D.T) q) :
    ¬ InRange (reg D.m .rdi) poolBytes q := by
  have hne : ((D.wp, workerBytes * D.T) : BitVec 64 × Nat) ≠ (reg D.m .rdi, poolBytes) := fun e ↦ by
    have := congrArg Prod.snd e
    simp only [workerBytes, poolBytes] at this
    omega
  exact apart_off (live_apart E.rt.2.1.2.1 _ E.there.live.2.1 _ E.there.live.1 hne) (E.rt.2.1.2.2 _ E.there.live.2.1).2.1
    (E.rt.2.1.2.2 _ E.there.live.1).2.1 h

omit [Host] in
theorem lateFree_congr [Kraken.Labels] {σ σ' : RtState} {wp : BitVec 64} {T : Nat} {tbs : Nat → BitVec 64} (h : SameThreads σ σ') {q : BitVec 64} :
    LateFree σ' wp T tbs q ↔ LateFree σ wp T tbs q := by
  unfold LateFree LateMem StartMem; rw [h.2]

/-- A late start leaves the shared memory that is free for the claims. -/
theorem LocalMid.late_free {U A : Prop} {W : Claim → BitVec 64 → Prop}
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {γ : Ghost} {d d' : DataMem} {σ' : RtState}
    (h : LocalMid D U A W Q γ d) (E : EntryAt D) (P : Placed D.S D.T D.stk D.σ D.m D.mem)
    (hl : Late D.rt D.T D.wp D.tbs γ.rt d σ' d') {q : BitVec 64} (a1 : ¬ D.Local q) (a2 : (D.mem.get? q).isSome)
    (a3 : ¬ RtMem D.σ D.T D.lines D.mem q) (a4 : ¬ D.Barred q) : d'.get? q = d.get? q := by
  obtain ⟨cs, gs, lines', -, -, -, -, ⟨-, -, -, -, r5, -, r7⟩, -, -, h8, -⟩ := h
  have hs : ¬ ∃ w < D.T, D.Stk w q := fun h' ↦ a1 (.inl (.inl h'))
  have a3' : ¬ RtMem D.σ D.T D.lines D.m.dmem q := fun h' ↦ a3 (P.rtMem' hs h')
  refine hl.same q fun h ↦ h.elim (fun h ↦ ?_) fun h ↦ h.elim (fun h' ↦ a3' (r5 q h')) fun h ↦
    not_isSome h (h8 q a3' (by rw [← P.eq hs]; exact a2))
  rcases (lateFree_congr r7).1 h with (h' | ⟨i, -, hi, h'⟩) | ⟨i, h0, hi, h'⟩
  · exact a4 (.inl (.inr (.inr (.inr (.inr ⟨E.there.two, h'⟩)))))
  · exact a1 (.inr (.inl (.inr ⟨E.idsOk, i, hi, by rw [E.idAt]; exact h'⟩)))
  · refine a4 (.inl (.inr (.inl ⟨E.there.two, .inr (.inl ?_)⟩)))
    have := (E.rt.2.1.2.2 _ E.there.live.2.1).2.1
    unfold NoWrap workerBytes at this
    unfold InRange workerBytes at *
    bv_omega

/-- A late start leaves the live blocks that the claims took from where blocks come from. -/
theorem LocalMid.late_blk {U A : Prop} {W : Claim → BitVec 64 → Prop}
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {γ : Ghost} {d d' : DataMem} {σ' : RtState}
    (h : LocalMid D U A W Q γ d) (E : EntryAt D) (hl : Late D.rt D.T D.wp D.tbs γ.rt d σ' d') {b : BitVec 64 × Nat}
    (hb : b ∈ γ.rt.live) {q : BitVec 64} (hs : RtMem D.σ D.T D.lines D.m.dmem q) (hq : InRange b.1 b.2 q) :
    d'.get? q = d.get? q := by
  obtain ⟨cs, gs, lines', -, -, -, -, ⟨r1, -, -, -, -, -, r7⟩, -⟩ := h
  refine hl.same q fun h ↦ h.elim (fun h ↦ (E.late ((lateFree_congr r7).1 h)).2.1 hs) fun h ↦ h.elim (fun ho ↦ ?_) fun h ↦
    not_isSome h (live_mapped r1 hb hq)
  have := r1.2.1.1 b hb (q - b.1).toNat hq
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  exact this ho

/-- **A late start keeps what a `LocalJob` or a `SlotJob` left.** -/
theorem LocalMid.late {U A : Prop} {R W : Claim → BitVec 64 → Prop}
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {γ : Ghost} {d d' : DataMem} {σ' : RtState}
    (E : EntryAt D) (P : Placed D.S D.T D.stk D.σ D.m D.mem)
    (hb : ∀ c q, ClaimOf D.T D.job.tasks c → R c q ∨ W c q → ¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ RtMem D.σ D.T D.lines D.mem q ∧
      ¬ D.Barred q ∧ ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q)
    (hf : ∀ c bs d d', ClaimOf D.T D.job.tasks c → Q c bs d → (∀ q, R c q ∨ W c q ∨ InWords bs q → d'.get? q = d.get? q) → Q c bs d')
    (h : LocalMid D U A W Q γ d) (hl : Late D.rt D.T D.wp D.tbs γ.rt d σ' d') :
    LocalReal D U W Q { γ with rt := σ' } d' := by
  have hmid := h
  obtain ⟨cs, gs, lines', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := h5
  have own : ∀ q, γ.rt.own q → RtMem D.σ D.T D.lines D.m.dmem q := r5
  have un : ∀ q, (d.get? q).isNone → RtMem D.σ D.T D.lines D.m.dmem q := fun q hq ↦ by
    by_cases hr : RtMem D.σ D.T D.lines D.m.dmem q
    · exact hr
    · refine absurd (h8 q hr ?_) (not_isSome hq)
      cases e : (D.m.dmem.get? q).isSome with
      | true => rfl
      | false => exact absurd (.inr (.inl (by rw [← Option.not_isSome, e]; rfl))) hr
  have eq : ∀ q, (d.get? q).isSome → ¬ γ.rt.own q → ¬ LateFree D.σ D.wp D.T D.tbs q → d'.get? q = d.get? q := fun q hm ho hf ↦
    hl.same q fun h ↦ h.elim (fun h ↦ hf ((lateFree_congr r7).1 h)) fun h ↦ h.elim ho fun h ↦ not_isSome h hm
  have job : ∀ c q, ClaimOf D.T D.job.tasks c → R c q ∨ W c q → d'.get? q = d.get? q := fun c q hc hq ↦
    have ⟨a1, a2, a3, a4, _⟩ := hb c q hc hq
    hmid.late_free E P hl a1 a2 a3 a4
  have cell : ∀ w < D.T, ∀ q, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q → d'.get? q = d.get? q := fun w hw q hq ↦
    eq q (mapped_at (r2 w hw).1.2.2.2.2.2.2.2.2.1 hq) ((r2 w hw).2.2.2.1 q hq).1 fun h ↦ (E.late h).2.2 w hw hq
  have arr : ∀ q, InRange D.wp (workerBytes * D.T) q → d.get? q = D.m.dmem.get? q := fun q hq ↦ by
    have hp : PoolMem (reg D.m .rdi) D.wp D.T D.m.dmem q := ⟨E.there.two, .inr (.inl hq)⟩
    obtain ⟨b1, -, b3, b4⟩ := E.bar q (.inl (.inr (.inl hp)))
    refine h10 q ?_
    rintro ((h' | h' | h') | h' | ⟨w, hw, h'⟩ | ⟨c, hc, h'⟩)
    · exact b1 h'
    · rcases h' with h' | ⟨i, h0, hi, hw, h'⟩
      · exact E.arr_pool hq (ctr_pool h')
      · exact (E.prk h0 hi hw h').2.2.2 hq
    · exact E.arr_pool hq (counts_pool h')
    · exact b3 h'
    · exact b4 w hw h'
    · exact (hb c q (h1.claimOf c hc) (.inr h')).2.2.2.1 (.inl (.inr (.inl hp)))
  have ent : ∀ i < D.T, ∀ k, k + 1 ≤ workerBytes → d.get? (D.wp + BitVec.ofNat 64 (workerBytes * i + k)) =
      D.m.dmem.get? (D.wp + BitVec.ofNat 64 (workerBytes * i + k)) := fun i hi k hk ↦ arr _ (by
    have := (E.rt.2.1.2.2 _ E.there.live.2.1).2.2.2.1
    unfold workerBytes at *
    simp only at this
    unfold InRange
    rw [show ∀ a b : BitVec 64, a + b - a = b from fun a b ↦ by bv_omega, BitVec.toNat_ofNat]
    have := Nat.mul_le_mul_left 24 (Nat.succ_le_of_lt hi)
    omega)
  refine ⟨⟨cs, gs, lines', h1, fun c hc ↦ ⟨hf c _ _ _ (h1.claimOf c hc) (h2 c hc).1 fun q hq ↦ ?_, fun b hb ↦ ?_⟩, h3,
    fun hu ↦ ⟨(h4 hu).1, fun w hw q hq ↦ (cell w hw q hq).trans ((h4 hu).2 w hw q hq)⟩, ⟨hl.rt, fun w hw ↦ ?_, r3, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rcases hq with hq | hq | ⟨b, hb, hq⟩
    · exact job c q (h1.claimOf c hc) (.inl hq)
    · exact job c q (h1.claimOf c hc) (.inr hq)
    · obtain ⟨b1, -, b3⟩ := (h2 c hc).2 b hb
      refine eq q (live_mapped r1 b1 hq) (fun ho ↦ ?_) fun hf ↦ (E.late hf).2.1 ?_
      · have := r1.2.1.1 b b1 (q - b.1).toNat hq
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
        exact this ho
      · rcases b3 with b3 | ⟨w, hw, b3⟩
        · exact r6 b b1 b3 q hq
        · obtain ⟨rfl, -⟩ := mem_lineTok.1 b3
          exact .inr (.inr ⟨w, hw, hq⟩)
  · obtain ⟨b1, b2⟩ := (h2 c hc).2 b hb
    exact ⟨by show b ∈ σ'.live; rw [hl.live]; exact b1, b2⟩
  · obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := r2 w hw
    refine ⟨scratchAt_congr k1 (cell w hw) fun i hi ↦ hl.kept _ ?_ (k1.2.2.2.2.2.2.2.1 i hi), fun hp ↦ hl.live ▸ k2 hp, k3, fun p hp ↦ ⟨fun ho ↦ ?_, (k4 p hp).2⟩,
      (congrFun hl.threads.1 w).trans k5, fun p hp ↦ ⟨hl.kept p (k6 p hp).2.1 (k6 p hp).1, fun ho ↦ ?_, (k6 p hp).2.2⟩, fun p hp b hb ↦ k7 p hp b (hl.live ▸ hb)⟩
    · exact r1.2.1.1 _ (k2 (by unfold lineBytes at hi; omega)) i hi
    · exact (hl.own p ho).elim (k4 p hp).1 fun h' ↦ not_isSome h' (mapped_at k1.2.2.2.2.2.2.2.2.1 hp)
    · exact (hl.own p ho).elim (k6 p hp).2.1 fun h' ↦ not_isSome h' (k6 p hp).1
  · exact fun b hb hn ↦ hl.live ▸ r4 b hb hn
  · exact fun q hq ↦ (hl.own q hq).elim (own q) (un q)
  · exact fun b hb hn ↦ r6 b (hl.live ▸ hb) hn
  · exact ⟨hl.threads.1.trans r7.1, hl.threads.2.trans r7.2⟩
  · exact fun b hb ↦ h6 b (hl.live ▸ hb)
  · exact fun q hq hn ↦ hl.hole q hq (h7 q hq hn)
  · exact fun q hq hm ↦ hl.kept q (fun h' ↦ hq (own q h')) (h8 q hq hm)
  · exact False.elim
  · intro q hq
    have hr : ¬ RtMem D.σ D.T D.lines D.m.dmem q := fun h' ↦ hq (.inr (.inl h'))
    refine (hl.same q ?_).trans (h10 q fun h' ↦ hq (h'.imp (fun h' ↦ ?_) id))
    rintro (h' | h' | h')
    · exact hq (.inl (.inr (.inr (.inr ((lateFree_congr r7).1 h')))))
    · exact hr (own q h')
    · exact hr (un q h')
    · rcases h' with h' | (h' | ⟨i, h0, hi, hw, h'⟩) | h'
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr (.inr (E.prk h0 hi hw h').2.2.1))
      · exact .inr (.inr (.inl h'))
  · refine Woken.congr (fun i hi k hk ↦ ent i hi k (by unfold workerBytes; omega)) ?_
    have := hl.woken
    rw [r7.2] at this
    exact this

end

/-- **A `LocalJob` for the contract**: what `DrainSpecMachine` asks of the job, for one place of the stacks. -/
theorem LocalJob.dispatch [Host] {D : Disp} {U A : Prop} {R W : Claim → BitVec 64 → Prop}
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat}
    {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} (E : EntryAt D)
    (P : Placed D.S D.T D.stk D.σ D.m D.mem) (J : LocalJob D U A R W Q n B) :
    ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot),
      Safe D (fun γ M ↦ ∀ j < entryClosed, ∀ d, EndMem D.S D.T D.stk D.m j M d → ∀ σ' d', Late D.rt D.T D.wp D.tbs γ.rt d σ' d' →
        LocalReal D U W Q { γ with rt := σ' } d') Inv fp := by
  obtain ⟨X, Inv, fp, h⟩ := J.safe (E.ok P)
  exact ⟨X, Inv, fp, h.post_mono fun _ _ h' _ _ _ hd _ _ hl ↦ (h'.real E P J.bytes J.frame hd).late E P J.bytes J.frame hl⟩

/-- The slots in another memory: the same bytes in the slots and in their blocks. -/
theorem SlotsAt.congr [Host] {D : Disp} {U A : Prop} {K : Slots} {R W : Claim → BitVec 64 → Prop}
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat}
    {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} (J : SlotJob D U A K R W Q n B)
    {e e' M d : DataMem} {cs : List Claim} {gs : Claim → List (BitVec 64 × Nat)} {γ γ' : Ghost} (h : SlotsAt D K e cs gs γ M)
    (hV : ∀ w < D.T, ∀ q, K.V w q → d.get? q = M.get? q)
    (hB : ∀ b ∈ γ.rt.live, ∀ q, InRange b.1 b.2 q → RtMem D.σ D.T D.lines e q → d.get? q = M.get? q)
    (hl : γ'.rt.live = γ.rt.live) (he : ∀ q, RtMem D.σ D.T D.lines e q → RtMem D.σ D.T D.lines e' q) : SlotsAt D K e' cs gs γ' d := by
  intro w hw
  obtain ⟨h1, h2⟩ := h w hw
  rw [J.blocks w _ _ (hV w hw), hl]
  refine ⟨J.keep w _ _ _ h1 fun q hq ↦ hq.elim (hV w hw q) fun ⟨b, hb, hq⟩ ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨-, b1, b2⟩ := h2 b hb
    exact hB b b1 q hq (b2 q hq)
  · obtain ⟨b0, b1, b2⟩ := h2 b hb
    exact ⟨b0, b1, fun q hq ↦ he q (b2 q hq)⟩

/-- A claim's fact in another memory: `LocalEnd.real`'s and `LocalMid.late`'s premise. -/
theorem SlotJob.pinned [Host] {D : Disp} {U A : Prop} {K : Slots} {R W : Claim → BitVec 64 → Prop}
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat}
    {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} (J : SlotJob D U A K R W Q n B)
    {cs : List Claim} {gs : Claim → List (BitVec 64 × Nat)} (c : Claim) (bs : List (BitVec 64 × Nat)) (d d' : DataMem)
    (hc : ClaimOf D.T D.job.tasks c) (h : Pinned cs gs Q c bs d)
    (he : ∀ q, R c q ∨ W c q ∨ InWords bs q → d'.get? q = d.get? q) : Pinned cs gs Q c bs d' := by
  refine ⟨J.frame c bs d d' hc h.1 fun q hq ↦ he q ?_, h.2⟩
  rcases hq with ⟨h | h, -⟩ | ⟨b, hb, -, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨b, hb, h⟩)

/-- **A `SlotJob` for the contract**, for one place of the stacks: at the end of the site's wait `SlotReal` holds of the real memory. -/
theorem SlotJob.dispatch [Host] {D : Disp} {U A : Prop} {K : Slots} {R W : Claim → BitVec 64 → Prop}
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat}
    {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} (E : EntryAt D)
    (P : Placed D.S D.T D.stk D.σ D.m D.mem) (J : SlotJob D U A K R W Q n B) :
    ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot),
      Safe D (fun γ M ↦ ∀ j < entryClosed, ∀ d, EndMem D.S D.T D.stk D.m j M d → ∀ σ' d', Late D.rt D.T D.wp D.tbs γ.rt d σ' d' →
        SlotReal D U A K W Q { γ with rt := σ' } d') Inv fp := by
  obtain ⟨X, Inv, fp, h⟩ := J.safe (E.ok P)
  refine ⟨X, Inv, fp, h.post_mono fun γ M ⟨cs, gs, ht, hs, hp⟩ j _ d hd σ' d' hl ↦ ?_⟩
  have hm := hp.real E P J.bytes J.pinned hd
  have s1 : SlotsAt D K D.m.dmem cs gs γ d := hs.congr J (fun w hw q hq ↦ by
      obtain ⟨a1, -, -, a4, -⟩ := J.slot w q hw hq
      exact hd.eq (fun h' ↦ a1 (.inl (.inl h'))) fun h' ↦ a4 (.inl (.inl (counts_pool h'))))
    (fun _ _ q _ hs ↦ hd.src E P hs) rfl fun q ↦ P.rtMem
  refine ⟨cs, gs, ht, s1.congr J (fun w hw q hq ↦ ?_) (fun b hb q hq hs ↦ hm.late_blk E hl hb hs hq) hl.live fun _ h ↦ h,
    hm.late E P J.bytes J.pinned hl⟩
  obtain ⟨a1, a2, a3, a4, -⟩ := J.slot w q hw hq
  exact hm.late_free E P hl a1 a2 a3 a4

/-- The dispatch of `DrainSpecMachine` at the entry `m`, for one place of the claims' stacks. -/
abbrev dispFor [Kraken.Labels] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job) (cell : BitVec 64) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (c : Nat) (m : MachineData) (slot priv : BitVec 64 → Prop) (stop : MachineState → Prop)
    (stk : Nat → BitVec 64) (mem : DataMem) : Disp :=
  ⟨rt, S, T, tbs, off, job, cell, σ, lines, c, m, stk, mem, fun w ↦ tbs w + addrOf workerIdDtpoffLabel,
    WorkerIdsOk S T tbs off cell σ lines m, slot, priv, stop⟩

/-- **`drain` runs a `LocalJob`**: from the entry's facts, the wait of the site and the job at each legal place of the stacks, the
machine reaches a stop that the claims may reach, or the end of the site's wait with the job's post in the real memory. The
place in the post's `Disp` does not matter: `LocalReal` does not read it. -/
theorem LocalJob.drain [Host] {rt : Runtime} {S T off c : Nat} {cell : BitVec 64} {job : Job} {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop} {μ : MachineState → Nat} {o : MachineState} {m : MachineData}
    {U A : Prop} {R W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat}
    (hd : DrainSpec rt S cell off) (hgot : CellsGot T tbs off) (hpre : DrainPre S T job cell c 0 m) (hcell : cell = tbs 0 + addrOf workerIdDtpoffLabel)
    (hret : ∀ p, InRange (rspOf m) 8 p → OffRt σ T tbs off lines p) (hroom : CounterRoom T job.tasks c)
    (hen : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 0) (hex : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolExited) 8 0)
    (hopen : QuietOpen Host.exe rt S T (dispFor rt S T tbs off job cell σ lines c m slot priv stop (fun _ ↦ 0) m.dmem).wp σ slot priv o m J₀ μ)
    (hwait : QuietWait Host.exe (reg m .rdi) slot m J₀ out I) (hstop : StopsOk stop)
    (E : ∀ stk mem, EntryAt (dispFor rt S T tbs off job cell σ lines c m slot priv stop stk mem))
    (hslot : ∀ stk mem, (dispFor rt S T tbs off job cell σ lines c m slot priv stop stk mem).SlotsOk)
    (J : ∀ stk mem, Placed S T stk σ m mem → ∃ B, LocalJob (dispFor rt S T tbs off job cell σ lines c m slot priv stop stk mem) U A R W Q n B)
    (stk₀ : Nat → BitVec 64) (mem₀ : DataMem) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j < entryClosed, Waited (reg m .rdi) j st.data.dmem) ∧
      ∃ γ, LocalReal (dispFor rt S T tbs off job cell σ lines c m slot priv stop stk₀ mem₀) U W Q γ st.data.dmem)
      o := by
  have E0 := E stk₀ mem₀
  have split : ∀ p, scratchRet m (S + drainFrame) p → scratch m (S + drainFrame) p ∨ InRange (rspOf m) 8 p := fun p hp ↦ by
    have hs : StackOk m (S + drainFrame) := hpre.1
    unfold StackOk at hs
    unfold scratchRet InRange at hp
    unfold scratch InRange
    have := (rspOf m).isLt
    bv_omega
  refine hd T job c σ tbs lines
    (fun γ M ↦ LocalReal (dispFor rt S T tbs off job cell σ lines c m slot priv stop stk₀ mem₀) U W Q γ M) slot out priv J₀ I stop μ _ o m hpre hcell
    E0.rt E0.tls hgot (fun p hp ↦ ?_) E0.there hroom hen hex hopen hwait hstop fun stk mem hP ↦ ⟨hslot stk mem, ?_⟩
  · exact (split p hp).elim (fun h ↦ (E0.loc p (.inl h)).1) (hret p)
  · obtain ⟨B, hB⟩ := J stk mem hP
    exact LocalJob.dispatch (E stk mem) hP hB

end

end ProverAsm.Runtime
