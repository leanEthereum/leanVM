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
open ProverAsm.Runtime (EnvIn walk_thenIn WordAt AtStop FixupsLayout FixupsInv segFix segReg fixupsTask taskAt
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

/-- The bytes that claim `c`'s run uses are among those a run may use: the frame, what the trampoline reads (`F.Reads`), and the
words of the segments of the claim's tasks, read and written. -/
structure ClaimIn [Kraken.Labels] (Rd Wr : BitVec 64 → Prop) (m : MachineData) (F : FixupsLayout)
    (fx : Nat → List (BitVec 64 × Nat)) (c : Claim) : Prop where
  frame : FrameIn Rd Wr m
  rd : ∀ p, F.Reads p → Rd p
  rw : ∀ t, c.start ≤ t → t < c.stop → ∀ e, chunkLo F.w t ≤ e → e < chunkHi F.w F.L t → ∀ p, segReg fx e p →
    Rd p ∧ Wr p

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

public section

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

/-- `LoopAt` survives a step that keeps memory, RSP, the direction flag, RBX and R12. -/
theorem LoopAt.of_same {m : MachineData} {F : FixupsLayout} {fx : Nat → List (BitVec 64 × Nat)}
    {De D : DataMem} {st st' : MachineData} (h : LoopAt m F fx De D st)
    (hmem : st'.dmem = st.dmem) (hrsp : rspOf st' = stackBelow m 200) (hdf : st'.df = st.df)
    (hrbx : reg st' .rbx = reg st .rbx) (hr12 : reg st' .r12 = reg st .r12) :
    LoopAt m F fx De D st' :=
  ⟨hrsp, hmem ▸ h.frame, hmem ▸ h.hi, hmem ▸ h.out, hmem ▸ h.inv, hmem ▸ h.kept, hdf.trans h.df,
    hrbx.trans h.rbx, hr12.trans h.r12⟩

omit [Host] in
/-- Outputs' addresses: `base + 584·x`, distinct for `x ≤ L`. -/
theorem out_eq_iff {F : FixupsLayout} (hL : F.base.toNat + 584 * F.L < 2 ^ 64) {x y : Nat}
    (hx : x ≤ F.L) (hy : y ≤ F.L) :
    F.base + BitVec.ofNat 64 (584 * x) = F.base + BitVec.ofNat 64 (584 * y) ↔ x = y := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
    omega
  · intro h; rw [h]

omit [Host] in
theorem out_succ (F : FixupsLayout) (e : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 584) (F.out e) = F.base + BitVec.ofNat 64 (584 * (e + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64, FixupsLayout.out]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

omit [Host] in
theorem stackOk_208 {m : MachineData} {S : Nat} (hS : 208 ≤ S) (hst : StackOk m S) :
    StackOk m 208 :=
  ⟨by have := hst.1; omega, hst.2.1, (frameOk_of (J := fun _ ↦ False) hS hst (fun _ _ h ↦ h)).mapped⟩

/-- **The `ret`** after the claim's last task: `RetPost`. -/
theorem ret_post {m : MachineData} {F : FixupsLayout} {fx : Nat → List (BitVec 64 × Nat)} {S : Nat}
    {De : DataMem} (hC : Ctx m F fx S De) {c : Claim} {st : MachineData}
    (h : LoopAt m F fx De (tasksTo fx F c c.stop m.dmem) st) {S1 : SState}
    (hpop : popped S1 = true) {st' : MachineState} (hwf : (fenv m st [] []).WFRo)
    (hm : Match (fenv m st [] []) S1 st'.data)
    (hpc : Stop.Ok (fenv m st [] []) k st' (.ret (.load 0 208 8))) : RetPost m F fx S c st' := by
  simp only [popped, Bool.and_eq_true, beq_iff_eq] at hpop
  obtain ⟨⟨⟨⟨⟨⟨⟨hrsp, hrbx⟩, hr12⟩, hr13⟩, hr14⟩, hr15⟩, hrbp⟩, hmem⟩ := hpop
  have hd : st'.data.dmem = st.dmem := hm.dmem_eq_ro hwf hmem
  have h208 : 208 ≤ (rspOf m).toNat := by have := hC.stk.1; have := hC.hS; omega
  have hb := ProverX64V3Clmul.Calib.stackBelow_toNat (m0 := m) h208
  have hnf := hC.nf
  unfold NoWrap at hnf
  have hS0 : 208 ≤ S := hC.hS
  have hS1 : S ≤ (rspOf m).toNat := hC.stk.1
  have hS2 : (rspOf m).toNat + 8 ≤ 2 ^ 64 := hC.stk.2.1
  have hbS := ProverX64V3Clmul.Calib.stackBelow_toNat (m0 := m) hC.stk.1
  have hnwS : NoWrap (stackBelow m S) (S + 8) := by unfold NoWrap; rw [hbS]; omega
  have hnwS' : NoWrap (stackBelow m S) S := by unfold NoWrap; rw [hbS]; omega
  -- The frame's bytes from `160` are `De`'s.
  have hword : ∀ x ∈ savedAt, (Sym.load 0 x.2 8).eval (fenv m st [] []) = reg m x.1 := by
    intro x hx
    have hw := (hC.saved x hx).of_agree (d' := st.dmem) fun i hi ↦ by
      rw [ProverAsm.Runtime.add_ofNat_ofNat _ rfl]
      have : 160 ≤ x.2 ∧ x.2 + 8 ≤ 208 := by
        simp only [savedAt, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact h.hi _ (by omega) (by omega)
    rw [frame_word hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hret : ∀ j < 8, st.dmem.get? (rspOf m + BitVec.ofNat 64 j) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 j) := fun j hj ↦ by
    have e := ProverX64V3Clmul.Calib.frame_add (m0 := m) 208 j
    have h1 := h.hi (208 + j) (by omega) (by omega)
    simp only [fr] at h1
    rw [e] at h1
    exact h1.trans (hC.ret j hj)
  refine ⟨?_, ?_, fun p hp ↦ ?_, ⟨fun r hr ↦ ?_, hd ▸ h.kept⟩, hm.df.trans h.df⟩
  · have := ProverX64V3Clmul.Calib.load_ret (rest := []) (stackOk_208 hC.hS hC.stk) hret
    rw [hpc]
    exact this
  · refine (hm.regs .rsp _ hrsp).trans ?_
    show stackBelow m 208 + BitVec.ofInt 64 216 = _
    rw [stackBelow, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    congr 1
  · rw [hd]
    by_cases hf : InFrame m p
    · -- The return address: `De`'s, `m`'s, outside the tasks' words.
      have hpf := hf
      unfold InFrame at hpf
      rw [inRange_iff hC.nf, hb] at hpf
      have hns : ¬ ((rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat) := fun h' ↦ hp (by
        unfold scratch
        rw [show rspOf m - BitVec.ofNat 64 S = stackBelow m S from rfl, inRange_iff hnwS', hbS]
        omega)
      have hj : p = rspOf m + BitVec.ofNat 64 (p.toNat - (rspOf m).toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
      have hsr : scratchRet m S p := by
        unfold scratchRet
        rw [show rspOf m - BitVec.ofNat 64 S = stackBelow m S from rfl, inRange_iff hnwS, hbS]
        omega
      rw [hj, hret _ (by omega), ← hj]
      exact (tasks_same fx F _ m.dmem p fun ⟨e, he, hr⟩ ↦
        hC.stkJ p hsr (.inr ⟨e, he, hr⟩)).symm
    · exact h.out p hf
  · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact (hm.regs .rbx _ hrbx).trans (hword (.rbx, 160) (by simp [savedAt]))
    · exact (hm.regs .rbp _ hrbp).trans (hword (.rbp, 200) (by simp [savedAt]))
    · exact (hm.regs .r12 _ hr12).trans (hword (.r12, 168) (by simp [savedAt]))
    · exact (hm.regs .r13 _ hr13).trans (hword (.r13, 176) (by simp [savedAt]))
    · exact (hm.regs .r14 _ hr14).trans (hword (.r14, 184) (by simp [savedAt]))
    · exact (hm.regs .r15 _ hr15).trans (hword (.r15, 192) (by simp [savedAt]))

omit [Host] in
theorem eq64 (a b : BitVec 64) : CmpOp.apply .eq .W64 a b = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  exact beq_eq_decide a b

omit [Host] in
theorem nTasks_le (F : FixupsLayout) : nTasks F ≤ F.L := by
  rcases Nat.eq_zero_or_pos F.w with h | h
  · simp [nTasks, h]
  · have : F.L ≤ F.L * F.w := Nat.le_mul_of_pos_right _ h
    have h1 : nTasks F < F.L + 1 := by
      rw [nTasks, Nat.div_lt_iff_lt_mul h, Nat.add_mul, Nat.one_mul]
      omega
    omega

omit [Host] in
theorem chunk_bounds {F : FixupsLayout} {t : Nat} (ht : t < nTasks F) :
    chunkLo F.w t < chunkHi F.w F.L t ∧ chunkHi F.w F.L t ≤ F.L := by
  have hw0 : 0 < F.w := by
    rcases Nat.eq_zero_or_pos F.w with h | h
    · simp [nTasks, h] at ht
    · exact h
  have hwL : t * F.w < F.L := by
    by_contra hc
    have h1 : (F.L + F.w - 1) / F.w < t + 1 := by
      rw [Nat.div_lt_iff_lt_mul hw0, Nat.add_mul, Nat.one_mul]
      omega
    simp only [nTasks] at ht
    omega
  simp only [chunkLo, chunkHi, Nat.add_mul, Nat.one_mul]
  omega

/-- **A task's segments from `e` on**, each then the segment's end (`wAdv`): the next task's head,
or the `ret` after the claim's last task, or a panic. -/
theorem segs_loop (hp : Placed code k) {m : MachineData} {F : FixupsLayout}
    {fx : Nat → List (BitVec 64 × Nat)} {S : Nat} {De : DataMem} (hC : Ctx m F fx S De)
    {c : Claim} (hCI : ClaimIn Rd Wr m F fx c) {t : Nat} (hcs : c.start ≤ t) (ht : t < c.stop) (hstop : c.stop ≤ nTasks F) :
    ∀ n e (st : MachineState), chunkHi F.w F.L t - e = n + 1 → chunkLo F.w t ≤ e →
      st.pc = Host.addrOf (k + 59) →
      LoopAt m F fx De (segsTo fx F t e (tasksTo fx F c t m.dmem)) st.data →
      reg st.data .r13 = F.out e →
      reg st.data .rax = F.base + BitVec.ofNat 64 (584 * chunkHi F.w F.L t) →
      reg st.data .rcx = BitVec.ofNat 64 c.stop → reg st.data .rsi = BitVec.ofNat 64 t →
      Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ AtStop st' ∨ RetPost m F fx S c st' ∨
        (st'.pc = Host.addrOf (k + 19) ∧ t + 1 < c.stop ∧
          LoopAt m F fx De (tasksTo fx F c (t + 1) m.dmem) st'.data ∧
          reg st'.data .rcx = BitVec.ofNat 64 c.stop ∧
          reg st'.data .rsi = BitVec.ofNat 64 (t + 1))) st
  | n, e, st, hn, hlo, hpc, h, hr13, hrax, hrcx, hrsi => by
    obtain ⟨hlohi, hhiL⟩ := chunk_bounds (F := F) (t := t) (by omega)
    have he : e < F.L := by omega
    have hL := h.inv.outLow
    have hstopL : c.stop < 2 ^ 64 := by have := nTasks_le F; omega
    refine Eventually.bindR (seg_spec hp hpc h.rsp h.frame hC.nf hCI.frame h.inv hC.apart he
      hCI.rd (hCI.rw t hcs ht e hlo (by omega)) hr13 h.rbx)
      fun st1 h1 ↦ ?_
    rcases h1 with h1 | ⟨hpc1, hs1⟩
    · exact .done _ (.inl h1)
    have hL1 := after_seg hC h he hs1
    rw [← segsTo_succ fx F hlo] at hL1
    have hreg1 : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rsi, .r12, .r13], reg st1.data r = reg st.data r :=
      hs1.regs
    let env := fenv m st1.data [] []
    have hwf : env.WFRo := fenv_wf hL1.frame hC.nf (by simp) (.inl (by simp))
    have hin : EnvIn Rd Wr env := fenv_in0 hCI.frame
    have hm : Match env frameS st1.data :=
      match_ofMachine_ro (ro := []) ⟨rfl, trivial⟩ ⟨fenv_rsp hL1.rsp, trivial⟩ trivial trivial
        trivial
    have hMore : cMore.eval env = !decide (e + 1 = chunkHi F.w F.L t) := by
      simp only [cMore, SBool.eval, Sym.eval]
      change (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 584)
        (reg st1.data .r13)) (reg st1.data .rax))) = _
      rw [hreg1 .r13 (by simp), hreg1 .rax (by simp), hr13, hrax, out_succ, eq64]
      simp only [out_eq_iff hL (by omega : e + 1 ≤ F.L) hhiL]
    have hLast : cLast.eval env = decide (t + 1 = c.stop) := by
      simp only [cLast, SBool.eval, Sym.eval]
      change CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (reg st1.data .rsi) (BitVec.ofNat 64 1))
        (reg st1.data .rcx) = _
      rw [hreg1 .rsi (by simp), hreg1 .rcx (by simp), hrsi, hrcx, eq64]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · intro h'
        have := congrArg BitVec.toNat h'
        simp only [BitVec.toNat_ofNat] at this
        omega
      · intro h'; rw [h']
    refine walk_thenIn hp wAdv_eq hwf hin (by simp [AllOf, Stop.RetOk]) hpc1 hm
      ⟨fun st2 ⟨hm2, hc2, hpc2⟩ ↦ ?_, fun st2 ⟨hm2, hc2, hpc2⟩ ↦ ?_,
        fun st2 ⟨hm2, hc2, hpc2⟩ ↦ ?_, trivial⟩
    · -- The next segment.
      simp only [CondsOk, AllOf, hMore, and_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_false_iff_not] at hc2
      obtain ⟨hrsp2, hr132, hk2, hmem2⟩ := wAdv_S0
      have hk : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rsi, .r12], reg st2.data r = reg st1.data r :=
        fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm2.regs r v h) hk2 hr
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      refine segs_loop hp hC hCI hcs ht hstop n' (e + 1) st2 (by omega) (by omega) hpc2
        (hL1.of_same (hm2.dmem_eq_ro hwf hmem2) (leaf_rsp hm2 hrsp2) hm2.df
          (hk .rbx (by simp)) (hk .r12 (by simp)))
        ((hm2.regs .r13 _ hr132).trans ?_) ((hk .rax (by simp)).trans
          ((hreg1 .rax (by simp)).trans hrax))
        ((hk .rcx (by simp)).trans ((hreg1 .rcx (by simp)).trans hrcx))
        ((hk .rsi (by simp)).trans ((hreg1 .rsi (by simp)).trans hrsi))
      change BinOp.apply .add .W64 (BitVec.ofNat 64 584) (reg st1.data .r13) = _
      rw [hreg1 .r13 (by simp), hr13, out_succ]
      rfl
    · -- The claim's last task done: the `ret`.
      simp only [CondsOk, AllOf, hMore, hLast, and_true, decide_eq_true_eq,
        Bool.not_eq_eq_eq_not, Bool.not_false] at hc2
      obtain ⟨hlast, hend⟩ := hc2
      have hD : segsTo fx F t (e + 1) (tasksTo fx F c t m.dmem) =
          tasksTo fx F c c.stop m.dmem := by
        rw [hend, ← hlast, tasksTo_succ fx F hcs, fixupsTask_eq fx F (by omega)]
      rw [hD] at hL1
      exact .done _ (.inr (.inl (ret_post hC hL1 wAdv_S1 hwf hm2 hpc2)))
    · -- The next task.
      simp only [CondsOk, AllOf, hMore, hLast, and_true, decide_eq_false_iff_not,
        Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at hc2
      obtain ⟨hlast, hend⟩ := hc2
      obtain ⟨hrsp2, hrsi2, hk2, hmem2⟩ := wAdv_S2
      have hk : ∀ r ∈ [Reg64.rbx, .rcx, .r12], reg st2.data r = reg st1.data r :=
        fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm2.regs r v h) hk2 hr
      have hD : segsTo fx F t (e + 1) (tasksTo fx F c t m.dmem) =
          tasksTo fx F c (t + 1) m.dmem := by
        rw [hend, tasksTo_succ fx F hcs, fixupsTask_eq fx F (by omega)]
      rw [hD] at hL1
      refine .done _ (.inr (.inr ⟨hpc2, by omega, hL1.of_same (hm2.dmem_eq_ro hwf hmem2)
        (leaf_rsp hm2 hrsp2) hm2.df (hk .rbx (by simp)) (hk .r12 (by simp)),
        (hk .rcx (by simp)).trans ((hreg1 .rcx (by simp)).trans hrcx), ?_⟩))
      refine (hm2.regs .rsi _ hrsi2).trans ?_
      change BinOp.apply .add .W64 (reg st1.data .rsi) (BitVec.ofNat 64 1) = _
      rw [hreg1 .rsi (by simp), hrsi]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]

end

end ProverX64V3Clmul.Pool.Fixups
