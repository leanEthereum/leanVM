module

public import ProverX64V3Clmul.Pool.Fixups.SegHead

/-!
# A claim's tasks (x86-64)

The loops of the fixups trampoline over a claim's tasks and their segments, and the `ret`:

- `LoopAt`: the facts a loop's head keeps: the frame, the saved registers and the return address,
  memory outside the frame the logical memory `D` (the tasks and segments run so far), the fixups'
  invariant, RBX and R12;
- `after_seg`: a segment (`seg_spec`) takes `LoopAt` with `D` to `LoopAt` with its `segFix`;
- `adv_spec`: the segment's end (`L33`): the next segment, else the next task, or the `ret`;
- `ret_post`: the `ret` after the claim's last task, `RetPost`;
- `segs_loop`: a task's segments from `e` on.
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.ExecuteRunClosure02
open ProverAsm.Runtime (WordAt AtStop FixupsLayout FixupsInv segFix segReg fixupsTask taskAt
  regionsEff chunkLo chunkHi rmw32 get?_rmw32 rmws_confined Claim scratch scratchRet)

@[expose] public section

/-- Memories that agree outside the frame. -/
def OutEq (m : MachineData) (d d' : DataMem) : Prop := ∀ q, ¬ InFrame m q → d.get? q = d'.get? q

/-- Task `t`'s segments `[chunkLo w t, e)`. -/
def segsTo (fx : Nat → List (BitVec 64 × Nat)) (F : FixupsLayout) (t e : Nat) (d : DataMem) :
    DataMem :=
  (List.range' (chunkLo F.w t) (e - chunkLo F.w t)).foldl
    (fun d e ↦ taskAt (segFix fx) F.L e d) d

/-- The task count. -/
abbrev nTasks (F : FixupsLayout) : Nat := (F.L + F.w - 1) / F.w

/-- The claim's tasks `[c.start, t)`. -/
def tasksTo (fx : Nat → List (BitVec 64 × Nat)) (F : FixupsLayout) (c : Claim) (t : Nat)
    (d : DataMem) : DataMem :=
  (List.range' c.start (t - c.start)).foldl
    (fun d t ↦ taskAt (fixupsTask fx F.w F.L) (nTasks F) t d) d

/-- The saved registers' frame offsets. -/
def savedAt : List (Reg64 × Nat) :=
  [(.rbx, 160), (.r12, 168), (.r13, 176), (.r14, 184), (.r15, 192), (.rbp, 200)]

/-- A run's facts from the entry `m`, `De` the memory after the pushes: the frame, the job's bytes
outside it, the saved registers and the return address in `De`, the stack. -/
structure Ctx [Kraken.Labels] (m : MachineData) (F : FixupsLayout)
    (fx : Nat → List (BitVec 64 × Nat)) (S : Nat) (De : DataMem) : Prop where
  nf : NoWrap (stackBelow m 208) 216
  apart : ∀ p, F.J fx p → ¬ InFrame m p
  ret : ∀ j < 8, De.get? (rspOf m + BitVec.ofNat 64 j) = m.dmem.get? (rspOf m + BitVec.ofNat 64 j)
  saved : ∀ x ∈ savedAt, WordAt De (fr m x.2) 8 (reg m x.1).toNat
  hS : 208 ≤ S
  stk : StackOk m S
  stkJ : ∀ p, scratchRet m S p → ¬ F.J fx p

/-- A loop's head, `D` the logical memory. -/
structure LoopAt [Kraken.Labels] (m : MachineData) (F : FixupsLayout)
    (fx : Nat → List (BitVec 64 × Nat)) (De D : DataMem) (st : MachineData) : Prop where
  rsp : rspOf st = stackBelow m 200
  frame : Mapped st.dmem (stackBelow m 208) 216
  hi : ∀ j, 160 ≤ j → j < 216 → st.dmem.get? (fr m j) = De.get? (fr m j)
  out : OutEq m st.dmem D
  inv : FixupsInv fx F st.dmem
  kept : Kept m.dmem st.dmem
  df : st.df = m.df
  rbx : reg st .rbx = foldC
  r12 : reg st .r12 = F.e

/-- The trampoline's return on claim `c` from `m`: memory the claim's tasks outside the scratch
stack, the callee-saved registers kept. -/
def RetPost [Host] (m : MachineData) (F : FixupsLayout) (fx : Nat → List (BitVec 64 × Nat))
    (S : Nat) (c : Claim) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
    SameOutside (regionsEff (fixupsTask fx F.w F.L) (nTasks F) c m.dmem) st.data.dmem
      (scratch m S) ∧ Saved m st.data ∧ st.data.df = m.df

end

public section

/-! ## Memory -/

theorem rmws_kept (L : List (BitVec 64 × Nat)) : ∀ d : DataMem, Kept d (rmws L d) := by
  induction L with
  | nil => exact fun _ _ h ↦ h
  | cons x L ih =>
    intro d p hp
    refine ih (rmw32 x.1 x.2 d) p ?_
    rw [get?_rmw32]
    split
    · rfl
    · exact hp

theorem segFix_eq (fx : Nat → List (BitVec 64 × Nat)) (e : Nat) (d : DataMem) :
    segFix fx e d = rmws (fx e) d := rfl

/-- A segment writes only its words. -/
theorem segFix_same (fx : Nat → List (BitVec 64 × Nat)) (e : Nat) (d : DataMem) :
    SameOutside d (segFix fx e d) (segReg fx e) :=
  (rmws_confined (segReg fx e) (fx e) fun x hx _ hp ↦ ⟨x, hx, hp⟩).1 d

variable [Kraken.Labels]

/-- The counts are outside the frame. -/
theorem Ctx.counts {m : MachineData} {F : FixupsLayout} {fx : Nat → List (BitVec 64 × Nat)}
    {S : Nat} {De : DataMem} (h : Ctx m F fx S De) {e : Nat} (he : e < F.L) :
    ∀ x ∈ fx e, ∀ p, InRange x.1 4 p → ¬ InFrame m p :=
  fun x hx p hp ↦ h.apart p (.inr ⟨e, he, x, hx, hp⟩)

theorem outEq_seg {m : MachineData} {F : FixupsLayout} {fx : Nat → List (BitVec 64 × Nat)}
    {S : Nat} {De : DataMem} (h : Ctx m F fx S De) (e : Nat) {d d' : DataMem}
    (hd : OutEq m d d') : OutEq m (taskAt (segFix fx) F.L e d) (taskAt (segFix fx) F.L e d') := by
  unfold taskAt
  split
  · exact rmws_out (h.counts (by assumption)) hd
  · exact hd

theorem outEq_segs {m : MachineData} {F : FixupsLayout} {fx : Nat → List (BitVec 64 × Nat)}
    {S : Nat} {De : DataMem} (h : Ctx m F fx S De) (es : List Nat) :
    ∀ {d d' : DataMem}, OutEq m d d' →
      OutEq m (es.foldl (fun d e ↦ taskAt (segFix fx) F.L e d) d)
        (es.foldl (fun d e ↦ taskAt (segFix fx) F.L e d) d') := by
  induction es with
  | nil => exact fun hd ↦ hd
  | cons e es ih => exact fun hd ↦ ih (outEq_seg h e hd)

omit [Kraken.Labels] in
/-- A memory whose words outside the segments' are `d`'s: each segment keeps that. -/
theorem same_segs {fx : Nat → List (BitVec 64 × Nat)} {L : Nat} (es : List Nat) :
    ∀ (d : DataMem), SameOutside d (es.foldl (fun d e ↦ taskAt (segFix fx) L e d) d)
      (fun p ↦ ∃ e < L, segReg fx e p) := by
  induction es with
  | nil => exact fun _ _ _ ↦ rfl
  | cons e es ih =>
    intro d p hp
    simp only [List.foldl_cons]
    rw [ih _ p hp]
    unfold taskAt
    split
    · exact segFix_same fx e d p fun h ↦ hp ⟨e, by assumption, h⟩
    · rfl

omit [Kraken.Labels] in
theorem segsTo_succ (fx : Nat → List (BitVec 64 × Nat)) (F : FixupsLayout) {t e : Nat}
    (he : chunkLo F.w t ≤ e) (d : DataMem) :
    segsTo fx F t (e + 1) d = taskAt (segFix fx) F.L e (segsTo fx F t e d) := by
  unfold segsTo
  rw [show e + 1 - chunkLo F.w t = (e - chunkLo F.w t) + 1 by omega, List.range'_concat,
    List.foldl_append, show chunkLo F.w t + 1 * (e - chunkLo F.w t) = e by omega]
  rfl

omit [Kraken.Labels] in
theorem tasksTo_succ (fx : Nat → List (BitVec 64 × Nat)) (F : FixupsLayout) {c : Claim} {t : Nat}
    (ht : c.start ≤ t) (d : DataMem) :
    tasksTo fx F c (t + 1) d =
      taskAt (fixupsTask fx F.w F.L) (nTasks F) t (tasksTo fx F c t d) := by
  unfold tasksTo
  rw [show t + 1 - c.start = (t - c.start) + 1 by omega, List.range'_concat,
    List.foldl_append, show c.start + 1 * (t - c.start) = t by omega]
  rfl

omit [Kraken.Labels] in
/-- A task is its segments. -/
theorem fixupsTask_eq (fx : Nat → List (BitVec 64 × Nat)) (F : FixupsLayout) {t : Nat}
    (ht : t < nTasks F) (d : DataMem) :
    taskAt (fixupsTask fx F.w F.L) (nTasks F) t d = segsTo fx F t (chunkHi F.w F.L t) d := by
  rw [taskAt, ite_eq_left ht]
  rfl

omit [Kraken.Labels] in
theorem tasksTo_stop (fx : Nat → List (BitVec 64 × Nat)) (F : FixupsLayout) (c : Claim)
    (d : DataMem) : tasksTo fx F c c.stop d = regionsEff (fixupsTask fx F.w F.L) (nTasks F) c d :=
  rfl

omit [Kraken.Labels] in
/-- The claim's tasks write only the segments' words. -/
theorem tasks_same (fx : Nat → List (BitVec 64 × Nat)) (F : FixupsLayout) (ts : List Nat) :
    ∀ (d : DataMem), SameOutside d
      (ts.foldl (fun d t ↦ taskAt (fixupsTask fx F.w F.L) (nTasks F) t d) d)
      (fun p ↦ ∃ e < F.L, segReg fx e p) := by
  induction ts with
  | nil => exact fun _ _ _ ↦ rfl
  | cons t ts ih =>
    intro d p hp
    simp only [List.foldl_cons]
    rw [ih _ p hp]
    unfold taskAt
    split
    · exact same_segs _ d p hp
    · rfl

/-! ## The loops' heads -/

/-- **A segment's run keeps `LoopAt`**, its logical memory the segment's `segFix`. -/
theorem after_seg {m : MachineData} {F : FixupsLayout} {fx : Nat → List (BitVec 64 × Nat)}
    {S : Nat} {De D : DataMem} (hC : Ctx m F fx S De) {st st' : MachineData}
    (h : LoopAt m F fx De D st) {e : Nat} (he : e < F.L) (hs : SegOut m st (fx e) st') :
    LoopAt m F fx De (taskAt (segFix fx) F.L e D) st' := by
  have hkept : Kept st.dmem st'.dmem := fun q hq ↦ by
    by_cases hf : InFrame m q
    · unfold InFrame at hf
      have := hs.frame (q - stackBelow m 208).toNat hf
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        at this
    · rw [hs.out q hf]
      exact rmws_kept _ _ q hq
  have hsame : ∀ p, F.Reads p → st'.dmem.get? p = st.dmem.get? p := fun p hp ↦ by
    rw [hs.out p (hC.apart p (.inl hp))]
    exact segFix_same fx e st.dmem p (h.inv.apart p hp e he)
  refine ⟨hs.rsp, hs.frame, fun j h1 h2 ↦ (hs.hi j h1 h2).trans (h.hi j h1 h2), fun q hq ↦ ?_,
    h.inv.of_reads hkept hsame, fun q hq ↦ hkept q (h.kept q hq), hs.df.trans h.df,
    (hs.regs .rbx (by simp)).trans h.rbx, (hs.regs .r12 (by simp)).trans h.r12⟩
  rw [hs.out q hq, taskAt, ite_eq_left he, segFix_eq]
  exact rmws_out (hC.counts he) h.out q hq

end

end ProverX64V3Clmul.Pool.Fixups
