module

public import ProverX64V3Clmul.Ntt.ReplicateFn.Done

/-!
# `replicate`'s inline path: the copy loop (x86-64)

With fewer than two tasks or one thread, `replicate` runs the tasks itself (directives 176 to 237): the
closure's captures read back from the frame, `memcpy`'s GOT word in RBP, and task `t` (RBX) at the head
(212): `replicas` tested, `t` divided by it (64- or 32-bit `div`), then the copy (`memcpy` of task `t`'s
`8 · len` bytes, `Replicate.Arith`) or the skip of the message's own replica, and the next task (208).

`AtInl i t n`: at directive `i` with RBX `t`, the window's bytes those of the first `n` tasks run in order
(`tasksRun`); the pool's memory as at the entry. The step (`task_step`) goes from `AtInl 212 t t` to
`AtInl 208 t (t + 1)`; `inline_path` from `AtGo 176` to `AtDone`.
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Ntt.SourceReplicate (code)
open ProverX64V3Clmul.Ntt.Replicate (Capture CaptureAt chunk eval_dstOf eval_srcOf eval_cntOf)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add toNat_sub_of Mapped.sub)
open ProverX64V3Clmul.Pool (slice)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)
open ProverAsm.Commit.X64.Absorb (shr_or_eq_zero div64_apply div32_apply low32_ne ofNat_ne and_self_apply)

@[expose] public section

section
variable [Host]

/-- **In the copy loop** (directive `i`, 212 or 208): RSP `fb + 8`, RBX the task `t`, R15 the tasks, R12
`replicas`' address, R13 the chunk, R14 the closure, RBP `memcpy`; the run's invariant with the runtime at
`σ1`; the frame, `IN_TASK`'s address at `fb + 24`; the pool's memory as at the entry; the window's bytes
those of the first `n` tasks. -/
structure AtInl (i t n k : Nat) (rt : Runtime) (X : RX) (σ1 : RtState) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  rsp : rspOf st.data = X.fb + 8#64
  df : st.data.df = false
  rbx : reg st.data .rbx = BitVec.ofNat 64 t
  r15 : reg st.data .r15 = BitVec.ofNat 64 (ntask X.cap)
  r12 : reg st.data .r12 = X.fb + BitVec.ofNat 64 64
  r13 : reg st.data .r13 = BitVec.ofNat 64 16384
  r14 : reg st.data .r14 = X.fb + BitVec.ofNat 64 88
  rbp : reg st.data .rbp = (Kraken.label! "memcpy").toBitVec
  inv : RInv rt X σ1 X.sc.lines st.data.dmem
  frame : FrameAt X st.data.dmem
  itSlot : KeccakF.WordAt st.data.dmem (X.fb + BitVec.ofNat 64 24) X.it
  pool : ∀ q, PoolMem X.pool X.wp X.T X.m0.dmem q → st.data.dmem.get? q = X.m0.dmem.get? q
  win : ∀ q, InRange X.w X.winB q → st.data.dmem.get? q = (tasksRun (task X.cap X.B) n X.m0.dmem).get? q

/-- The task's environment at the head: the frame, `t / replicas` and `t % replicas`, the return to 208. -/
def headEnv (k : Nat) (X : RX) (t : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(X.fb, 184)] (fun i ↦ if i = 0 then BitVec.ofNat 64 (t / X.R) else BitVec.ofNat 64 (t % X.R))
    (Host.addrOf (k + 208)).toBitVec

end

end

/-! ## The tasks run in order -/

public section

theorem tasksRun_succ (f : Nat → DataMem → DataMem) (t : Nat) (d : DataMem) :
    tasksRun f (t + 1) d = f t (tasksRun f t d) := by
  simp only [tasksRun, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A byte none of the first `t` tasks writes is as before them. -/
theorem tasksRun_out {c : Capture} {B : Nat → UInt8} {d : DataMem} {q : BitVec 64} :
    ∀ {t : Nat}, (∀ t' < t, ¬ taskReg c t' q) → (tasksRun (task c B) t d).get? q = d.get? q
  | 0, _ => rfl
  | t + 1, hq => by
    rw [tasksRun_succ]
    show (bytesWrite c.copyDst (taskB c B) (taskSz c) t _).get? q = _
    rw [get?_bytesWrite _ _ _ (taskSz_le c t), ite_eq_right (show ¬ bytesReg c.copyDst (taskSz c) t q from hq t (by omega))]
    exact tasksRun_out fun t' ht' ↦ hq t' (by omega)

/-- A task not skipped writes its copy's `8 · len` bytes. -/
theorem taskReg_of {c : Capture} {t : Nat} (hs : ¬ c.Skip t) {q : BitVec 64} :
    taskReg c t q ↔ InRange (c.copyDst t) (8 * c.len t) q := by
  show InRange (c.copyDst t) (taskSz c t) q ↔ _
  unfold taskSz
  rw [ite_eq_right (show ¬ (c.inPlace = true ∧ t % c.replicas = 0) from hs)]

/-- A skipped task writes nothing. -/
theorem not_taskReg_skip {c : Capture} {t : Nat} (hs : c.Skip t) (q : BitVec 64) : ¬ taskReg c t q := by
  show ¬ InRange (c.copyDst t) (taskSz c t) q
  unfold taskSz InRange
  rw [ite_eq_left (show c.inPlace = true ∧ t % c.replicas = 0 from hs)]
  omega

end

/-! ## The call's parameters -/

public section

variable [Kraken.Labels] {rt : Runtime} {X : RX}

omit [Kraken.Labels] in
theorem RX.cap_replicas : X.cap.replicas = X.R := rfl
omit [Kraken.Labels] in
theorem RX.cap_msgLen : X.cap.msgLen = X.L := rfl

/-- The window's bytes are the captures'. -/
theorem RX.Pre.capWin (h : X.Pre rt) : X.cap.winBytes = X.winB := by
  have hR : X.held = X.msgRows * X.R := (Nat.mul_div_cancel' h.dvd).symm
  show 8 * (X.R * X.L) = 8 * (X.held * X.numNtts)
  rw [hR, RX.L]; ring

omit [Kraken.Labels] in
/-- A task exists only with a replica. -/
theorem R_pos {t : Nat} (ht : t < ntask X.cap) : 0 < X.R := Nat.pos_of_ne_zero fun h0 ↦ by
  unfold ntask at ht; rw [RX.cap_replicas, h0, Nat.mul_zero] at ht; omega

/-- The pool's memory, with one thread, is none the run may change. -/
theorem RX.Pre.pool_not_chg (h : X.Pre rt) (hT : ¬ 2 ≤ X.T) {q : BitVec 64}
    (hq : PoolMem X.pool X.wp X.T X.m0.dmem q) : ¬ X.Chg q := by
  obtain ⟨hsr, ho, -, hreg⟩ := h.reads (.inl hq)
  rintro ((hs | he | hw | ⟨hT', -⟩) | ho' | hu | hl)
  · exact hsr (Trace.scratchRet_of_scratch hs)
  · exact h.poolPre.itApart (he ▸ hq)
  · exact hreg ⟨_, List.mem_append_right _ RX.Pre.win_mem, hw⟩
  · exact hT hT'
  · exact ho ho'
  · have := h.poolAt.2.2.2.2.2.2.2.2.2.2.2.1 q hq
    rw [Option.isNone_iff_eq_none] at hu; rw [hu] at this; cases this
  · obtain ⟨s, hs, hqs⟩ := RX.Pre.lines_sc hl
    exact hreg ⟨s, List.mem_append_left _ hs, hqs⟩

/-- The window and the message held apart. -/
theorem RX.Pre.msg_apart (h : X.Pre rt) (hd : reg X.m0 .rdx ≠ 0) :
    Apart X.w X.winB (reg X.m0 .rdx) (8 * X.msgW.length) := by
  have hp := h.regions.2
  unfold RX.rs replRegions at hp
  rw [ite_eq_right hd] at hp
  simp only [List.cons_append, List.pairwise_cons] at hp
  exact hp.1 _ List.mem_cons_self

/-- **The message's bytes**: mapped, not wrapping around, and none the run may change when held apart. -/
theorem RX.Pre.msg_geo (h : X.Pre rt) (hR : 0 < X.R) :
    Mapped X.m0.dmem X.msgA (8 * X.L) ∧ NoWrap X.msgA (8 * X.L) ∧
      (reg X.m0 .rdx ≠ 0 → ∀ j < 8 * X.L, ¬ X.Chg (X.msgA + BitVec.ofNat 64 j)) := by
  have hwb : 8 * X.L ≤ X.winB := by
    rw [← h.capWin]; show 8 * X.L ≤ 8 * (X.R * X.L)
    have := Nat.le_mul_of_pos_left X.L hR; omega
  by_cases hz : reg X.m0 .rdx = 0
  · have hm : X.msgA = X.w := by unfold RX.msgA RX.w; rw [ite_eq_left hz]
    rw [hm]
    refine ⟨fun i hi ↦ h.winMapped i (by omega), by have := h.winNw; unfold NoWrap at *; omega,
      fun h' ↦ absurd hz h'⟩
  · have hm : X.msgA = reg X.m0 .rdx := by unfold RX.msgA; rw [ite_eq_right hz]
    obtain ⟨hks, hlen⟩ := h.msg hz
    have hL : X.msgW.length = X.L := hlen
    rw [hm]
    have hmap : Mapped X.m0.dmem (reg X.m0 .rdx) (8 * X.L) := fun i hi ↦ by
      have := hks.2 i (by rw [ProverAsm.Commit.X64.Twiddle.length_flatMap_toBytes]; omega)
      rw [this]; rfl
    refine ⟨hmap, by have := hks.1; rwa [hL] at this, fun _ j hj ↦ ?_⟩
    have hr := RX.Pre.msg_mem (X := X) hz
    have hq : InRange (reg X.m0 .rdx) (8 * X.msgW.length) (reg X.m0 .rdx + BitVec.ofNat 64 j) :=
      inRange_add_lt (by omega)
    obtain ⟨hsr, ho, -⟩ := h.region_byte hr hq
    have hapw := h.msg_apart hz
    have hnw1 := (h.regions.1 _ hr).1.1
    have hnw2 := (h.regions.1 _ RX.Pre.win_mem).1.1
    rintro ((hs | he | hw | ⟨-, hpm⟩) | ho' | hu | hl)
    · exact hsr (Trace.scratchRet_of_scratch hs)
    · exact h.region_apart hr RX.Pre.it_mem (fun e ↦ by have := congrArg Prod.snd e; simp only at this; omega)
        hq (by rw [he]; simp [InRange])
    · exact not_both_of_apart hapw hnw2 hnw1 hw hq
    · exact (h.reads (.inl hpm)).2.2.2 ⟨_, List.mem_append_right _ hr, hq⟩
    · exact ho ho'
    · have := hmap j hj
      rw [Option.isNone_iff_eq_none] at hu; rw [hu] at this; cases this
    · obtain ⟨s, hs, hqs⟩ := RX.Pre.lines_sc hl
      exact h.region_sc hr hs hq hqs

end

/-! ## Memory along the loop -/

public section

variable [Kraken.Labels] {rt : Runtime} {X : RX}

omit [Kraken.Labels] in
/-- The frame's bytes `FrameAt` reads, numerically. -/
theorem frameBytes_toNat (hnw : X.fb.toNat + 184 ≤ 2 ^ 64) {q : BitVec 64} (hq : FrameBytes X q) :
    X.fb.toNat + 16 ≤ q.toNat ∧ q.toNat < X.fb.toNat + 176 := by
  rcases hq with hq | hq
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add (by omega)]; omega), toNat_add (by omega)] at hq
    omega
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add (by omega)]; omega), toNat_add (by omega)] at hq
    omega

/-- **Writes to the window and below the frame's word at `fb + 8`** keep the run's invariant, the frame,
`IN_TASK`'s address and the pool's memory. -/
theorem inl_mem (h : X.Pre rt) (hS : 176 ≤ X.S) {σ1 : RtState} {d d' : DataMem}
    (hi : RInv rt X σ1 X.sc.lines d) (hf : FrameAt X d) (hit : KeccakF.WordAt d (X.fb + BitVec.ofNat 64 24) X.it)
    (hpool : ∀ q, PoolMem X.pool X.wp X.T X.m0.dmem q → d.get? q = X.m0.dmem.get? q) (hk : Kept d d')
    (hs : SameOutside d d' fun q ↦ InRange X.w X.winB q ∨ (scratch X.m0 X.S q ∧ q.toNat < X.fb.toNat + 8)) :
    RInv rt X σ1 X.sc.lines d' ∧ FrameAt X d' ∧ KeccakF.WordAt d' (X.fb + BitVec.ofNat 64 24) X.it ∧
      ∀ q, PoolMem X.pool X.wp X.T X.m0.dmem q → d'.get? q = X.m0.dmem.get? q := by
  obtain ⟨hfb, h1, h2, -, hFnw⟩ := h.geo hS
  unfold NoWrap at hFnw
  -- A byte of the frame from `fb + 16` is neither.
  have hhi : ∀ q, X.fb.toNat + 16 ≤ q.toNat → q.toNat < X.fb.toNat + 176 → d'.get? q = d.get? q :=
    fun q h16 h176 ↦ hs q fun hc ↦ by
      rcases hc with hw | ⟨-, hlt⟩
      · exact (h.region_byte RX.Pre.win_mem hw).1 (h.fb_scratchRet hS (by
          rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega))
      · omega
  refine ⟨hi.writes h hk fun q hq ↦ hs q fun hc ↦ hq (hc.elim (fun hw ↦ .inr (.inr (.inl hw)))
      fun hsc ↦ .inl hsc.1), hf.of_agree fun q hq ↦ hhi q (frameBytes_toNat hFnw hq).1
      (frameBytes_toNat hFnw hq).2, fun j hj ↦ ?_, fun q hq ↦ ?_⟩
  · exact bytesAt_fb (fun i hi ↦ by
      have hi8 : i < 8 := by simpa using hi
      exact hhi _ (by rw [toNat_add (by omega)]; omega) (by rw [toNat_add (by omega)]; omega)) hit j hj
  · obtain ⟨hsr, -, -, hreg⟩ := h.reads (.inl hq)
    rw [hs q fun hc ↦ hc.elim (fun hw ↦ hreg ⟨_, List.mem_append_right _ RX.Pre.win_mem, hw⟩)
      fun hsc ↦ hsr (Trace.scratchRet_of_scratch hsc.1)]
    exact hpool q hq

/-- **The message's bytes along the loop**: as at the entry, in place (no task writes the window's first
replica) or held apart. -/
theorem msg_same (h : X.Pre rt) (hR : 0 < X.R) {σ1 : RtState} {d : DataMem} {n : Nat} (hn : n ≤ ntask X.cap)
    (hi : RInv rt X σ1 X.sc.lines d)
    (hwin : ∀ q, InRange X.w X.winB q → d.get? q = (tasksRun (task X.cap X.B) n X.m0.dmem).get? q)
    {j : Nat} (hj : j < 8 * X.L) : d.get? (X.msgA + BitVec.ofNat 64 j) = X.m0.dmem.get? (X.msgA + BitVec.ofNat 64 j) := by
  obtain ⟨-, -, hchg⟩ := h.msg_geo hR
  by_cases hz : reg X.m0 .rdx = 0
  · have hm : X.msgA = X.w := by unfold RX.msgA RX.w; rw [ite_eq_left hz]
    have hip : X.cap.inPlace = true := by show decide (reg X.m0 .rdx = 0) = true; exact decide_eq_true hz
    have hw : X.cap.dst.toNat + X.cap.winBytes ≤ 2 ^ 64 := by rw [h.capWin]; exact h.winNw
    have hwb : 8 * X.L ≤ X.winB := by
      rw [← h.capWin]; show 8 * X.L ≤ 8 * (X.R * X.L)
      have := Nat.le_mul_of_pos_left X.L hR; omega
    rw [hm, hwin _ (inRange_add_lt (by omega))]
    refine tasksRun_out fun t' ht' hr ↦ ?_
    have hnw := h.winNw
    unfold NoWrap at hnw
    rw [taskReg_iff (by omega) hR hw, show X.cap.dst = X.w from rfl, toNat_add (by omega)] at hr
    obtain ⟨hs, h1, -⟩ := hr
    have h0 : t' % X.R ≠ 0 := fun h0 ↦ hs ⟨hip, h0⟩
    have : X.L ≤ t' % X.R * X.L := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
    unfold copyOff at h1
    rw [RX.cap_replicas, RX.cap_msgLen] at h1
    omega
  · exact hi.same _ (hchg hz j hj)

end

/-! ## The task's environment -/

public section

variable [Host] {k : Nat} {rt : Runtime} {X : RX}

section
variable {t : Nat} {d : MachineData}

theorem headEnv_load (hf : FrameAt X d.dmem) :
    (headEnv k X t d).load 0 64 8 = BitVec.ofNat 64 X.R ∧ (headEnv k X t d).load 0 56 8 = BitVec.ofNat 64 X.L ∧
      (headEnv k X t d).load 0 72 8 = X.w ∧ (headEnv k X t d).load 0 80 8 = X.msgA ∧
      (headEnv k X t d).load 0 96 8 = X.fb + BitVec.ofNat 64 23 ∧
      (headEnv k X t d).load 0 104 8 = X.fb + BitVec.ofNat 64 56 ∧
      (headEnv k X t d).load 0 112 8 = X.fb + BitVec.ofNat 64 72 ∧
      (headEnv k X t d).load 0 120 8 = X.fb + BitVec.ofNat 64 80 ∧
      (headEnv k X t d).load 0 23 1 = if X.inPlace then BitVec.ofNat 64 1 else BitVec.ofNat 64 0 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, -⟩ := hf.cap
  rw [show X.cap.cl + 8#64 = X.fb + BitVec.ofNat 64 96 from fb_add _ 88 8] at c2
  rw [show X.cap.cl + 16#64 = X.fb + BitVec.ofNat 64 104 from fb_add _ 88 16] at c3
  rw [show X.cap.cl + 24#64 = X.fb + BitVec.ofNat 64 112 from fb_add _ 88 24] at c4
  rw [show X.cap.cl + 32#64 = X.fb + BitVec.ofNat 64 120 from fb_add _ 88 32] at c5
  refine ⟨KeccakF.load_of_wordAt c6, KeccakF.load_of_wordAt c8, KeccakF.load_of_wordAt c9,
    KeccakF.load_of_wordAt c10, KeccakF.load_of_wordAt c2, KeccakF.load_of_wordAt c3,
    KeccakF.load_of_wordAt c4, KeccakF.load_of_wordAt c5, ?_⟩
  have hg : d.dmem.get? (X.fb + BitVec.ofNat 64 23) = some (if X.inPlace then 1 else 0) := c7
  unfold Env.load
  simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero]
  rw [show (headEnv k X t d).mem0 = d.dmem from rfl, show (headEnv k X t d).base 0 = X.fb from rfl, hg]
  cases X.inPlace <;> rfl

end

/-- The window and the frame, apart; a copy's range in the window, apart from the frame. -/
theorem win_fb (h : X.Pre rt) (hS : 176 ≤ X.S) :
    X.w.toNat + X.winB ≤ X.fb.toNat ∨ X.fb.toNat + 184 ≤ X.w.toNat := by
  obtain ⟨hfb, h1, h2, -, -⟩ := h.geo hS
  have hst := h.stackOk
  have hsb : (rspOf X.m0 - BitVec.ofNat 64 X.S).toNat = (rspOf X.m0).toNat - X.S := toNat_sub_of hst.1
  have ho : Apart X.w X.winB (rspOf X.m0 - BitVec.ofNat 64 X.S) (X.S + 8) := (h.regions.1 _ RX.Pre.win_mem).1.2
  unfold Apart at ho
  rw [hsb] at ho
  have : X.S ≤ (rspOf X.m0).toNat := hst.1
  exact ho.imp (fun h' ↦ by omega) fun h' ↦ by omega

/-- **The copy's geometry** of a task not skipped: its destination in the window, its source in the
message, apart from each other and from the frame. -/
theorem copy_geo (h : X.Pre rt) {t : Nat} (ht : t < ntask X.cap) (hs : ¬ X.cap.Skip t) :
    (X.cap.copyDst t).toNat = X.w.toNat + 8 * copyOff X.cap t ∧ 8 * (copyOff X.cap t + X.cap.len t) ≤ X.winB ∧
      (X.cap.copySrc t).toNat = X.msgA.toNat + 8 * X.cap.start t ∧ X.cap.start t + X.cap.len t ≤ X.L ∧
      Apart (X.cap.copyDst t) (8 * X.cap.len t) (X.cap.copySrc t) (8 * X.cap.len t) := by
  have hR := R_pos ht
  have hwn := h.winNw
  unfold NoWrap at hwn
  obtain ⟨-, hmnw, -⟩ := h.msg_geo hR
  unfold NoWrap at hmnw
  have h1 := off_add_len_le (c := X.cap) ht hR
  have h2 := start_add_len_le (c := X.cap) ht hR
  have hwb : X.cap.replicas * X.cap.msgLen * 8 = X.winB := by rw [← h.capWin]; show _ = 8 * _; ring
  have hd : (X.cap.copyDst t).toNat = X.w.toNat + 8 * copyOff X.cap t :=
    toNat_add_of (show X.w.toNat + 8 * copyOff X.cap t < 2 ^ 64 by
      have : 0 < X.cap.len t := by
        have : X.cap.start t < X.cap.msgLen := Replicate.Run.start_lt (R := ⟨0, X.cap, {}⟩) ht hR
        unfold Capture.len chunk; omega
      omega)
  have hsr : (X.cap.copySrc t).toNat = X.msgA.toNat + 8 * X.cap.start t :=
    toNat_add_of (show X.msgA.toNat + 8 * X.cap.start t < 2 ^ 64 by
      have : 0 < X.cap.len t := by
        have : X.cap.start t < X.cap.msgLen := Replicate.Run.start_lt (R := ⟨0, X.cap, {}⟩) ht hR
        unfold Capture.len chunk; omega
      rw [RX.cap_msgLen] at h2; omega)
  refine ⟨hd, by omega, hsr, h2, ?_⟩
  unfold Apart
  rw [hd, hsr]
  by_cases hz : reg X.m0 .rdx = 0
  · have hm : X.msgA = X.w := by unfold RX.msgA RX.w; rw [ite_eq_left hz]
    have hip : X.cap.inPlace = true := by show decide (reg X.m0 .rdx = 0) = true; exact decide_eq_true hz
    have : X.cap.start t + X.cap.len t ≤ copyOff X.cap t := Replicate.Run.off_apart_src (R := ⟨0, X.cap, {}⟩) ht hR hip hs
    rw [hm]; right; omega
  · have ha := h.msg_apart hz
    have hm : X.msgA = reg X.m0 .rdx := by unfold RX.msgA; rw [ite_eq_right hz]
    have hL : X.msgW.length = X.L := (h.msg hz).2
    unfold Apart at ha
    rw [hL, ← hm] at ha
    rw [RX.cap_msgLen] at h2
    omega

end

/-! ## A task -/

public section

variable [Host] {k : Nat} {rt : Runtime} {X : RX}

theorem divAt (hp : Placed code k) {i : Nat} {dd : Directive} (he : slice code i 1 = [dd]) (hi : i ≤ 239) :
    [dd].IsInfixAt Host.prog (k + i) := by
  have := hp.1.slice' i 1 (by have := codeLen; omega)
  rwa [he] at this

/-- The loop's registers, read in the task's environment. -/
theorem loopRegs_of {t : Nat} {d d' : MachineData} {S : SState} (hok : loopRegsOk S = true)
    (hm : Match (headEnv k X t d) S d') :
    reg d' .rbx = reg d .rbx ∧ reg d' .r15 = reg d .r15 ∧ reg d' .r12 = X.fb + BitVec.ofInt 64 64 ∧
      reg d' .r13 = BitVec.ofNat 64 16384 ∧ reg d' .r14 = X.fb + BitVec.ofInt 64 88 ∧
      reg d' .rbp = (Kraken.label! "memcpy").toBitVec := by
  simp only [loopRegsOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hok
  exact ⟨hm.regs _ _ h1, hm.regs _ _ h2, hm.regs _ _ h3, hm.regs _ _ h4, hm.regs _ _ h5, hm.regs _ _ h6⟩

/-- **A skipped task**: nothing written, to the next task. -/
theorem skip_leaf {σ1 : RtState} {t : Nat} {st : MachineState} (hA : AtInl 212 t t k rt X σ1 st)
    (hs : X.cap.Skip t) {S : SState} (hok : skipOk S = true) (hwf : (headEnv k X t st.data).WFRo)
    {st' : MachineState} (hm : Match (headEnv k X t st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + 208)) :
    AtInl 208 t (t + 1) k rt X σ1 st' := by
  simp only [skipOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hl, hsp⟩, hmem⟩ := hok
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := loopRegs_of hl hm
  have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hwf hmem
  refine ⟨hpc, ?_, hm.df.trans hA.df, e1.trans hA.rbx, e2.trans hA.r15, e3.trans rfl, e4, e5.trans rfl, e6,
    hd ▸ hA.inv, hd ▸ hA.frame, hd ▸ hA.itSlot, fun q hq ↦ hd ▸ hA.pool q hq, fun q hq ↦ ?_⟩
  · show st'.data.regs.get64 .rsp = _
    rw [hm.regs _ _ hsp]
    show X.fb + BitVec.ofInt 64 8 = _
    rfl
  · rw [hd, hA.win q hq, tasksRun_succ]
    show _ = (bytesWrite X.cap.copyDst (taskB X.cap X.B) (taskSz X.cap) t _).get? q
    rw [get?_bytesWrite _ _ _ (taskSz_le _ t), ite_eq_right (show ¬ bytesReg X.cap.copyDst (taskSz X.cap) t q from
      not_taskReg_skip hs q)]

/-- **A task's copy**: `memcpy` of task `t`'s bytes, to the next task. -/
theorem call_leaf (h : X.Pre rt) (hS : 176 ≤ X.S) {Smc : Nat} (hmc : MemcpySpec Smc) (hSmc : Smc + 176 ≤ X.S)
    {σ1 : RtState} {t : Nat} (ht : t < ntask X.cap) {st : MachineState} (hA : AtInl 212 t t k rt X σ1 st)
    (hs : ¬ X.cap.Skip t) {S : SState} (hok : callOk S = true) (hwf : (headEnv k X t st.data).WFRo)
    {st' : MachineState} (hm : Match (headEnv k X t st.data) S st'.data)
    (hpc : st'.pc = Kraken.label! "memcpy" ∧ retOf st'.data = Host.addrOf (k + 208)) :
    Eventually (step1 Host.exe) (AtInl 208 t (t + 1) k rt X σ1) st' := by
  obtain ⟨hfb, h1, h2, hFmap, hFnw⟩ := h.geo hS
  unfold NoWrap at hFnw
  set env := headEnv k X t st.data with henv
  set d := st.data.dmem with hd
  set d1 := st'.data.dmem with hd1
  simp only [callOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hl, hdi⟩, hsi⟩, hdx⟩, hsp⟩, hmem⟩ := hok
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := loopRegs_of hl hm
  obtain ⟨hLR, hLL, hLw, hLm, -⟩ := headEnv_load (k := k) (t := t) hA.frame
  have hR := R_pos ht
  have hv0 : env.vars 0 = BitVec.ofNat 64 (t / X.cap.replicas) := rfl
  have hv1 : env.vars 1 = BitVec.ofNat 64 (t % X.cap.replicas) := rfl
  obtain ⟨-, -, -, hL64, -, -, -⟩ := h.values
  have hrdi : reg st'.data .rdi = X.cap.copyDst t := (hm.regs _ _ hdi).trans (eval_dstOf hLw hLL hv0 hv1)
  have hrsi : reg st'.data .rsi = X.cap.copySrc t := (hm.regs _ _ hsi).trans (eval_srcOf hLm hv0)
  have hrdx : reg st'.data .rdx = BitVec.ofNat 64 (8 * X.cap.len t) :=
    (hm.regs _ _ hdx).trans (eval_cntOf hLL hv0 ht hR hL64)
  have hl8 : X.cap.len t ≤ chunk := Nat.min_le_left _ _
  have hn8 : (BitVec.ofNat 64 (8 * X.cap.len t)).toNat = 8 * X.cap.len t := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold chunk at hl8; omega)]
  have hrsp1 : rspOf st'.data = X.fb := by
    show st'.data.regs.get64 .rsp = _
    rw [hm.regs _ _ hsp]
    exact Trace.add_ofInt_zero _
  have hk1 : Kept d d1 := hm.kept_ro hwf
  -- The call's block writes only the return address at the frame's base.
  have hs01 : SameOutside d d1 (InRange X.fb 8) := fun q hq ↦
    hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1', h2'⟩ ↦ by
      rw [hmem] at hw
      simp only [List.mem_singleton] at hw
      subst hw
      simp only [env, headEnv, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1' h2'
      exact hq (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega)
  obtain ⟨hdt, hdw, hst, hsl, hap⟩ := copy_geo h ht hs
  obtain ⟨hmmap, hmnw, -⟩ := h.msg_geo hR
  unfold NoWrap at hmnw
  have hwn := h.winNw
  unfold NoWrap at hwn
  have hwf' := win_fb h hS
  have hwm : Mapped d X.w X.winB := Mapped.of_kept h.winMapped hA.inv.kept
  have hst0 := h.stackOk
  have hsb : (rspOf X.m0 - BitVec.ofNat 64 X.S).toNat = (rspOf X.m0).toNat - X.S := toNat_sub_of hst0.1
  have hS1 := hst0.1
  have hfs : (X.fb - BitVec.ofNat 64 Smc).toNat = X.fb.toNat - Smc := toNat_sub_of (by omega)
  -- `memcpy`'s precondition.
  have hpre : MemcpyPre st'.data ∧ StackOk st'.data Smc ∧ st'.data.df = false := by
    refine ⟨⟨⟨by omega, by rw [hrsp1]; omega, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, hm.df.trans hA.df⟩
    · rw [hrsp1, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
      exact Mapped.of_kept (fun i hi ↦ Mapped.of_kept hFmap hA.inv.kept i (by omega)) hk1
    · rw [hrdi, hrdx, hn8]
      exact Mapped.of_kept (Mapped.sub hwm (by omega) (by omega) hwn) hk1
    · rw [hrsi, hrdx, hn8]
      exact Mapped.of_kept (Mapped.of_kept (Mapped.sub hmmap (by omega) (by omega) hmnw) hA.inv.kept) hk1
    · rw [hrdi, hrdx, hn8]; unfold NoWrap; omega
    · rw [hrsi, hrdx, hn8]; unfold NoWrap; omega
    · rw [hrdi, hrsi, hrdx, hn8]; exact hap
    · rw [hrdi, hrdx, hn8, hrsp1]; unfold Apart; omega
    · rw [hrsp1]; omega
    · rw [hrsp1]; omega
    · rw [hrsp1]
      refine Mapped.of_kept (Mapped.of_kept (Mapped.sub hst0.2.2 (by rw [hfs, hsb]; omega)
        (by rw [hfs, hsb]; omega) (by rw [hsb]; omega)) hA.inv.kept) hk1
  refine call_then (env := env) (l := "memcpy") (next := Host.addrOf (k + 208)) hpc hmc hpre fun st2 hpc2 hrsp2 hQ ↦ .done _ ?_
  obtain ⟨⟨⟨dd, ⟨-, hcopyd, hsamed, hsaved⟩, hscr⟩, hk2⟩, hdf2⟩ := hQ
  rw [hrdi, hrsi, hrdx, hn8] at hcopyd
  rw [hrdi, hrdx, hn8] at hsamed
  set d2 := st2.data.dmem with hd2
  -- The stack below the frame is the entry's.
  have hscr' : ∀ q, scratch st'.data Smc q → scratch X.m0 X.S q ∧ q.toNat < X.fb.toNat + 8 := fun q hq ↦ by
    unfold scratch at hq
    rw [hrsp1, ProverX64V3Clmul.Runtime.inRange_iff (by rw [hfs]; omega), hfs] at hq
    refine ⟨?_, by omega⟩
    unfold scratch
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsb]; omega), hsb]
    omega
  have hall : SameOutside d d2 fun q ↦ InRange X.w X.winB q ∨ (scratch X.m0 X.S q ∧ q.toNat < X.fb.toNat + 8) :=
    fun q hq ↦ by
      rw [hscr q fun hc ↦ hq (.inr (hscr' q hc)), hsamed q fun hc ↦ hq (.inl (by
          rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hdt]; omega), hdt] at hc
          rw [ProverX64V3Clmul.Runtime.inRange_iff hwn]
          omega)),
        hs01 q fun hc ↦ hq (.inr ⟨h.fb_scratch hS (by unfold InRange at hc ⊢; omega), by
          rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hc; omega⟩)]
  obtain ⟨hinv, hfr, hit, hpool⟩ := inl_mem h hS hA.inv hA.frame hA.itSlot hA.pool
    (fun q hq ↦ hk2 q (hk1 q hq)) hall
  -- The callee-saved registers.
  have hreg : ∀ r, calleeSaved r = true → reg st2.data r = reg st'.data r := fun r hr ↦ hsaved.1 r hr
  refine ⟨hpc2, by rw [hrsp2, hrsp1], hdf2, (hreg .rbx rfl).trans (e1.trans hA.rbx),
    (hreg .r15 rfl).trans (e2.trans hA.r15), (hreg .r12 rfl).trans e3, (hreg .r13 rfl).trans e4,
    (hreg .r14 rfl).trans e5, (hreg .rbp rfl).trans e6, hinv, hfr, hit, hpool, fun q hq ↦ ?_⟩
  -- The window: task `t`'s copy, the rest as after the first `t` tasks.
  rw [tasksRun_succ]
  show _ = (bytesWrite X.cap.copyDst (taskB X.cap X.B) (taskSz X.cap) t _).get? q
  rw [get?_bytesWrite _ _ _ (taskSz_le _ t)]
  have hnsc : ¬ scratch st'.data Smc q := fun hc ↦ (h.region_byte RX.Pre.win_mem hq).1
    (Trace.scratchRet_of_scratch (hscr' q hc).1)
  by_cases hr : taskReg X.cap t q
  · rw [ite_eq_left (show bytesReg X.cap.copyDst (taskSz X.cap) t q from hr)]
    have hr' := (taskReg_of hs).mp hr
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange' hr'
    rw [hscr _ hnsc, hcopyd i (by simpa [NativeRustcX64.bytesOf] using hi)]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    rw [show X.cap.copyDst t + BitVec.ofNat 64 i - X.cap.copyDst t = BitVec.ofNat 64 i by
      rw [BitVec.add_comm, BitVec.add_sub_cancel], BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold chunk at hl8; omega)]
    have hsrc : X.cap.copySrc t + BitVec.ofNat 64 i = X.msgA + BitVec.ofNat 64 (8 * X.cap.start t + i) := by
      rw [show X.cap.copySrc t = X.msgA + BitVec.ofNat 64 (8 * X.cap.start t) from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
    have hj : 8 * X.cap.start t + i < 8 * X.L := by omega
    rw [hsrc, hs01 _ fun hc ↦ by
        have hin : InRange X.msgA (8 * X.L) (X.msgA + BitVec.ofNat 64 (8 * X.cap.start t + i)) :=
          inRange_add_lt hj
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hc
        rw [ProverX64V3Clmul.Runtime.inRange_iff hmnw] at hin
        by_cases hz : reg X.m0 .rdx = 0
        · have hm' : X.msgA = X.w := by unfold RX.msgA RX.w; rw [ite_eq_left hz]
          rw [hm'] at hin hc
          have : 8 * X.L ≤ X.winB := by
            rw [← h.capWin]; show 8 * X.L ≤ 8 * (X.R * X.L)
            have := Nat.le_mul_of_pos_left X.L hR; omega
          omega
        · have hm' : X.msgA = reg X.m0 .rdx := by unfold RX.msgA; rw [ite_eq_right hz]
          have hr0 := RX.Pre.msg_mem (X := X) hz
          have hL : X.msgW.length = X.L := (h.msg hz).2
          have ho : Apart (reg X.m0 .rdx) (8 * X.msgW.length) (rspOf X.m0 - BitVec.ofNat 64 X.S) (X.S + 8) :=
            (h.regions.1 _ hr0).1.2
          unfold Apart at ho
          rw [hsb, ← hm', hL] at ho
          omega,
      msg_same h hR (Nat.le_of_lt ht) hA.inv hA.win hj]
    rfl
  · rw [ite_eq_right (show ¬ bytesReg X.cap.copyDst (taskSz X.cap) t q from hr), hscr _ hnsc, hsamed q fun hc ↦ hr ((taskReg_of hs).mpr hc), hs01 q fun hc ↦ by
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hc
        rw [ProverX64V3Clmul.Runtime.inRange_iff hwn] at hq
        omega, hA.win q hq]

end

/-! ## The loop -/

public section

variable [Host] {k : Nat} {rt : Runtime} {X : RX}

section
variable {t : Nat} {d : MachineData}

/-- The remainder's test. -/
theorem cond_rem (hR : 0 < X.R) (hR64 : X.R < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.var 1) (.var 1)) (.lit 0)).eval (headEnv k X t d) =
      decide (t % X.R = 0) := by
  have hlt : t % X.R < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mod_lt _ hR) (Nat.le_of_lt hR64)
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 (t % X.R)) (BitVec.ofNat 64 (t % X.R)))
    (BitVec.ofNat 64 0) = _
  rw [and_self_apply, Trace.eq_apply hlt (by decide)]

/-- `in_place`'s test. -/
theorem cond_in (hf : FrameAt X d.dmem) :
    (SBool.not (SBool.cmp .eq .W8 (.load 0 23 1) (.lit 0))).eval (headEnv k X t d) = X.inPlace := by
  show (!CmpOp.apply .eq .W8 ((headEnv k X t d).load 0 23 1) (BitVec.ofNat 64 0)) = _
  rw [(headEnv_load (k := k) (t := t) hf).2.2.2.2.2.2.2.2]
  cases X.inPlace <;> decide

end

/-- **The task's body** after a `div` (64-bit at 223, 32-bit at 231): the copy or the skip. -/
theorem body (hp : Placed code k) (h : X.Pre rt) (hS : 176 ≤ X.S) {Smc : Nat} (hmc : MemcpySpec Smc)
    (hSmc : Smc + 176 ≤ X.S) {σ1 : RtState} {t : Nat} (ht : t < ntask X.cap) {st : MachineState}
    (hA : AtInl 212 t t k rt X σ1 st) (hwf : (headEnv k X t st.data).WFRo) (hR64 : X.R < 2 ^ 64)
    {i : Nat} {S : SState} {lv : List Leaf} (hw : run code (jumpTable code) cuts i S = some lv)
    (hlv : lv = [⟨[(SBool.not (SBool.cmp .eq .W8 (.load 0 23 1) (.lit 0)), true),
        (SBool.cmp .eq .W64 (.bin .and .W64 (.var 1) (.var 1)) (.lit 0), true)], wInl64.S0, .at 208⟩,
      ⟨[(SBool.not (SBool.cmp .eq .W8 (.load 0 23 1) (.lit 0)), false),
        (SBool.cmp .eq .W64 (.bin .and .W64 (.var 1) (.var 1)) (.lit 0), true)], wInl64.S1, .call "memcpy" 208⟩,
      ⟨[(SBool.cmp .eq .W64 (.bin .and .W64 (.var 1) (.var 1)) (.lit 0), false)], wInl64.S1, .call "memcpy" 208⟩] ∨
      lv = [⟨[(SBool.not (SBool.cmp .eq .W64 (.bin .and .W64 (.var 1) (.var 1)) (.lit 0)), true)], wInl32.S0,
        .call "memcpy" 208⟩,
      ⟨[(SBool.not (SBool.cmp .eq .W8 (.load 0 23 1) (.lit 0)), true),
        (SBool.not (SBool.cmp .eq .W64 (.bin .and .W64 (.var 1) (.var 1)) (.lit 0)), false)], wInl32.S1, .at 208⟩,
      ⟨[(SBool.not (SBool.cmp .eq .W8 (.load 0 23 1) (.lit 0)), false),
        (SBool.not (SBool.cmp .eq .W64 (.bin .and .W64 (.var 1) (.var 1)) (.lit 0)), false)], wInl32.S0,
        .call "memcpy" 208⟩])
    {st1 : MachineState} (hpc : st1.pc = Host.addrOf (k + i)) (hm : Match (headEnv k X t st.data) S st1.data) :
    Eventually (step1 Host.exe) (AtInl 208 t (t + 1) k rt X σ1) st1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hc64, hc32, hs64, hs32, -⟩ := inlFacts
  have hin := cond_in (k := k) (t := t) hA.frame
  have hrem := cond_rem (k := k) (t := t) (d := st.data) (R_pos ht) hR64
  have skip : ∀ {S' : SState}, skipOk S' = true → ∀ st', Match (headEnv k X t st.data) S' st'.data →
      st'.pc = Host.addrOf (k + 208) → X.inPlace = true → t % X.R = 0 →
      Eventually (step1 Host.exe) (AtInl 208 t (t + 1) k rt X σ1) st' :=
    fun hok st' hm' hpc' hi hr ↦ .done _ (skip_leaf hA ⟨hi, hr⟩ hok hwf hm' hpc')
  have call : ∀ {S' : SState}, callOk S' = true → ∀ st', Match (headEnv k X t st.data) S' st'.data →
      (st'.pc = Kraken.label! "memcpy" ∧ retOf st'.data = Host.addrOf (k + 208)) → ¬ X.cap.Skip t →
      Eventually (step1 Host.exe) (AtInl 208 t (t + 1) k rt X σ1) st' :=
    fun hok st' hm' hpc' hns ↦ call_leaf h hS hmc hSmc ht hA hns hok hwf hm' hpc'
  rcases hlv with rfl | rfl
  · refine walk_then hp hw hwf ⟨trivial, rfl, rfl, trivial⟩ hpc hm
      ⟨fun st' hh ↦ ?_, fun st' hh ↦ ?_, fun st' hh ↦ ?_, trivial⟩
    · obtain ⟨hm', ⟨hc1, hc2, _⟩, hpc'⟩ := hh
      dsimp only at hc1 hc2
      rw [hin] at hc1; rw [hrem] at hc2
      exact skip hs64 st' hm' hpc' hc1 (of_decide_eq_true hc2)
    · obtain ⟨hm', ⟨hc1, _⟩, hpc'⟩ := hh
      dsimp only at hc1
      rw [hin] at hc1
      exact call hc64 st' hm' hpc' fun hs ↦ by
        have := hs.1; rw [show X.cap.inPlace = X.inPlace from rfl, hc1] at this; exact absurd this (by decide)
    · obtain ⟨hm', ⟨hc1, _⟩, hpc'⟩ := hh
      dsimp only at hc1
      rw [hrem] at hc1
      exact call hc64 st' hm' hpc' fun hs ↦ of_decide_eq_false hc1 hs.2
  · refine walk_then hp hw hwf ⟨rfl, trivial, rfl, trivial⟩ hpc hm
      ⟨fun st' hh ↦ ?_, fun st' hh ↦ ?_, fun st' hh ↦ ?_, trivial⟩
    · obtain ⟨hm', ⟨hc1, _⟩, hpc'⟩ := hh
      change (!SBool.eval _ _) = true at hc1
      rw [hrem] at hc1
      exact call hc32 st' hm' hpc' fun hs ↦ by
        have h0 : t % X.R = 0 := hs.2
        rw [h0] at hc1; exact absurd hc1 (by decide)
    · obtain ⟨hm', ⟨hc1, hc2, _⟩, hpc'⟩ := hh
      dsimp only at hc1
      rw [hin] at hc1
      change (!SBool.eval _ _) = false at hc2
      rw [hrem] at hc2
      exact skip hs32 st' hm' hpc' hc1 (by simpa using hc2)
    · obtain ⟨hm', ⟨hc1, _⟩, hpc'⟩ := hh
      dsimp only at hc1
      rw [hin] at hc1
      exact call hc32 st' hm' hpc' fun hs ↦ by
        have := hs.1; rw [show X.cap.inPlace = X.inPlace from rfl, hc1] at this; exact absurd this (by decide)

/-- **A task**: from the head (212) with task `t`, `replicas` tested, `t` divided by it, the copy or the
skip, to the next task (208). -/
theorem task_step (hp : Placed code k) (h : X.Pre rt) (hS : 176 ≤ X.S) {Smc : Nat} (hmc : MemcpySpec Smc)
    (hSmc : Smc + 176 ≤ X.S) {σ1 : RtState} {t : Nat} (ht : t < ntask X.cap) {st : MachineState}
    (hA : AtInl 212 t t k rt X σ1 st) : Eventually (step1 Host.exe) (AtInl 208 t (t + 1) k rt X σ1) st := by
  obtain ⟨hfb, h1, h2, hFmap, hFnw⟩ := h.geo hS
  have hR := R_pos ht
  obtain ⟨-, -, -, -, hN64, hdiv, -⟩ := h.values
  have hR64 : X.R < 2 ^ 64 := by rw [← hdiv]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hN64
  have ht64 : t < 2 ^ 64 := Nat.lt_trans ht (ntask_lt h).1
  have hwf : (headEnv k X t st.data).WFRo :=
    (Env.wf_of (env := headEnv k X t st.data) ⟨⟨NativeRustcX64.Mapped.of_kept hFmap hA.inv.kept, hFnw⟩, trivial⟩
      (List.pairwise_singleton _ _)).toWFRo
  obtain ⟨hLR, hLL, hLw, hLm, h96, h104, h112, h120, -⟩ := headEnv_load (k := k) (t := t) hA.frame
  have hm0 : Match (headEnv k X t st.data) headS st.data :=
    match_ofMachine ⟨rfl, trivial⟩
      ⟨by show reg st.data .rsp = X.fb + BitVec.ofInt 64 8; exact hA.rsp,
        by show reg st.data .r14 = X.fb + BitVec.ofInt 64 88; rw [hA.r14]; rfl,
        by show reg st.data .r12 = X.fb + BitVec.ofInt 64 64; rw [hA.r12]; rfl,
        hA.rbp, hA.r13, trivial⟩ trivial trivial
      ⟨by show (headEnv k X t st.data).load 0 96 8 = X.fb + BitVec.ofInt 64 23; rw [h96]; rfl,
        by show (headEnv k X t st.data).load 0 104 8 = X.fb + BitVec.ofInt 64 56; rw [h104]; rfl,
        by show (headEnv k X t st.data).load 0 112 8 = X.fb + BitVec.ofInt 64 72; rw [h112]; rfl,
        by show (headEnv k X t st.data).load 0 120 8 = X.fb + BitVec.ofInt 64 80; rw [h120]; rfl, trivial⟩
  have hrbx : (headEnv k X t st.data).regs .rbx = BitVec.ofNat 64 t := hA.rbx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hax1, hdx1, hcx1, hax2, hdx2, hcx2, -⟩ := inlFacts
  refine walk_then hp wInlHead hwf ⟨trivial, trivial, trivial, trivial⟩ hA.pc hm0
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  · -- `replicas = 0`: it is not.
    obtain ⟨-, ⟨hc, -⟩, -⟩ := h1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((headEnv k X t st.data).load 0 64 8)
      ((headEnv k X t st.data).load 0 64 8)) (BitVec.ofNat 64 0) = true at hc
    rw [hLR, and_self_apply, Trace.eq_apply hR64 (by decide)] at hc
    have := of_decide_eq_true hc
    omega
  · -- Both below `2^32`: a 32-bit `div`.
    obtain ⟨hm1, ⟨hc1, -, -⟩, hpc1⟩ := h1
    change CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 ((headEnv k X t st.data).regs .rbx)
      ((headEnv k X t st.data).load 0 64 8)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true at hc1
    rw [hrbx, hLR, shr_or_eq_zero ht64 hR64] at hc1
    obtain ⟨ht32, hR32⟩ := of_decide_eq_true hc1
    obtain ⟨hq, hrm⟩ := div32_apply _ _ ht32 hR32
    obtain ⟨d1, pc1⟩ := st1
    simp only [Stop.Ok] at hpc1
    subst hpc1
    refine Eventually.bind (step_div (Or.inl rfl) (r := .rcx) (i := 0) (j := 1)
      (divAt hp divs.2.2.2 (by decide)) hm1 (by rw [hm1.regs _ _ hdx1]; rfl)
      (by rw [hm1.regs _ _ hcx1]; show low .W32 ((headEnv k X t st.data).load 0 64 8) ≠ 0
          rw [hLR]; exact low32_ne hR32 hR)
      (by rw [hm1.regs _ _ hax1, hm1.regs _ _ hcx1]
          show BitVec.ofNat 64 (t / X.R) = udivW .W32 (UnOp.apply .trunc .W32 ((headEnv k X t st.data).regs .rbx))
            ((headEnv k X t st.data).load 0 64 8)
          rw [hrbx, hLR, hq])
      (by rw [hm1.regs _ _ hax1, hm1.regs _ _ hcx1]
          show BitVec.ofNat 64 (t % X.R) = umodW .W32 (UnOp.apply .trunc .W32 ((headEnv k X t st.data).regs .rbx))
            ((headEnv k X t st.data).load 0 64 8)
          rw [hrbx, hLR, hrm])) fun st2 ⟨hpc2, hm2⟩ ↦ ?_
    exact body hp h hS hmc hSmc ht hA hwf hR64 wInl32 (.inr rfl) (by rw [hpc2]) hm2
  · -- A 64-bit `div`.
    obtain ⟨hm1, -, hpc1⟩ := h1
    obtain ⟨hq, hrm⟩ := div64_apply _ _ ht64 hR64
    obtain ⟨d1, pc1⟩ := st1
    simp only [Stop.Ok] at hpc1
    subst hpc1
    refine Eventually.bind (step_div (Or.inr rfl) (r := .rcx) (i := 0) (j := 1)
      (divAt hp divs.2.2.1 (by decide)) hm1 (by rw [hm1.regs _ _ hdx2]; rfl)
      (by rw [hm1.regs _ _ hcx2]; show low .W64 ((headEnv k X t st.data).load 0 64 8) ≠ 0
          rw [hLR]; exact ofNat_ne hR64 hR)
      (by rw [hm1.regs _ _ hax2, hm1.regs _ _ hcx2]
          show BitVec.ofNat 64 (t / X.R) = udivW .W64 ((headEnv k X t st.data).regs .rbx)
            ((headEnv k X t st.data).load 0 64 8)
          rw [hrbx, hLR, hq])
      (by rw [hm1.regs _ _ hax2, hm1.regs _ _ hcx2]
          show BitVec.ofNat 64 (t % X.R) = umodW .W64 ((headEnv k X t st.data).regs .rbx)
            ((headEnv k X t st.data).load 0 64 8)
          rw [hrbx, hLR, hrm])) fun st2 ⟨hpc2, hm2⟩ ↦ ?_
    exact body hp h hS hmc hSmc ht hA hwf hR64 wInl64 (.inl rfl) (by rw [hpc2]) hm2

/-- **At the end of the loop**: the window's bytes all the tasks'. -/
theorem atDone_of (h : X.Pre rt) {σ1 : RtState} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 351)) (hrsp : rspOf st.data = X.fb + 8#64) (hdf : st.data.df = false)
    (hi : RInv rt X σ1 X.sc.lines st.data.dmem) (hf : FrameAt X st.data.dmem)
    (hit : KeccakF.WordAt st.data.dmem (X.fb + BitVec.ofNat 64 24) X.it)
    (hpool : ∀ q, PoolMem X.pool X.wp X.T X.m0.dmem q → st.data.dmem.get? q = X.m0.dmem.get? q)
    (hwin : ∀ q, InRange X.w X.winB q →
      st.data.dmem.get? q = (tasksRun (task X.cap X.B) (ntask X.cap) X.m0.dmem).get? q) :
    AtDone k rt X σ1 X.sc.lines st := by
  refine ⟨hpc, hrsp, hdf, hi, hf, hit, ProverAsm.Runtime.PoolAt.of_agree h.poolAt fun q hq hm ↦ ?_,
    fun q hq ↦ hpool q (.inr (.inl hq)), hwin⟩
  by_cases hpm : PoolMem X.pool X.wp X.T X.m0.dmem q
  · exact hpool q hpm
  · refine hi.same q (h.reads_not_chg ?_ hpm hm)
    rcases hq with hq | hq | hq
    · exact absurd hq hpm
    · exact .inr (.inr (.inl (by unfold poolStaticBytes; exact hq)))
    · exact .inr (.inr (.inr (.inr hq)))

/-- **The next task** (208): RBX incremented, to the head (212) or the end (351). -/
theorem next_step (hp : Placed code k) (h : X.Pre rt) {σ1 : RtState} {t : Nat} (ht : t < ntask X.cap)
    {st : MachineState} (hA : AtInl 208 t (t + 1) k rt X σ1 st) {Q : MachineState → Prop}
    (done : ∀ st', AtDone k rt X σ1 X.sc.lines st' → Eventually (step1 Host.exe) Q st')
    (more : ∀ st', t + 1 < ntask X.cap → AtInl 212 (t + 1) (t + 1) k rt X σ1 st' →
      Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have hN64 := (ntask_lt h).1
  have hwf : (Env.ofMachine st.data []).WFRo :=
    (Env.wf_of (env := Env.ofMachine st.data []) trivial List.Pairwise.nil).toWFRo
  have hm0 : Match (Env.ofMachine st.data []) (init []) st.data := match_ofMachine trivial trivial trivial trivial trivial
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbx, hmem, hk⟩ := inlFacts
  have hc : (SBool.cmp .eq .W64 (.reg .r15) (.bin .add .W64 (.reg .rbx) (.lit 1))).eval (Env.ofMachine st.data []) =
      decide (ntask X.cap = t + 1) := by
    show CmpOp.apply .eq .W64 (reg st.data .r15) (BinOp.apply .add .W64 (reg st.data .rbx) (BitVec.ofNat 64 1)) = _
    rw [hA.r15, hA.rbx, Trace.add_ofNat_apply, Trace.eq_apply hN64 (by omega)]
  have out : ∀ st' : MachineState, Match (Env.ofMachine st.data []) wNext.S0 st'.data →
      st'.data.dmem = st.data.dmem ∧ reg st'.data .rbx = BitVec.ofNat 64 (t + 1) ∧
        ∀ r ∈ [Reg64.rsp, .rbp, .r12, .r13, .r14, .r15], reg st'.data r = reg st.data r := fun st' hm ↦
    ⟨hm.dmem_eq_ro hwf hmem, (hm.regs _ _ hbx).trans (by
      show BinOp.apply .add .W64 (reg st.data .rbx) (BitVec.ofNat 64 1) = _
      rw [hA.rbx, Trace.add_ofNat_apply]), fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hk hr⟩
  refine walk_then hp wNext hwf ⟨trivial, trivial, trivial⟩ hA.pc hm0 ⟨fun st' hh ↦ ?_, fun st' hh ↦ ?_, trivial⟩
  · obtain ⟨hm, ⟨hc1, _⟩, hpc⟩ := hh
    dsimp only at hc1
    rw [hc] at hc1
    have hN := of_decide_eq_true hc1
    obtain ⟨hd, -, hk'⟩ := out st' hm
    refine done st' (atDone_of h hpc ?_ (hm.df.trans hA.df) (hd ▸ hA.inv) (hd ▸ hA.frame) (hd ▸ hA.itSlot)
      (fun q hq ↦ hd ▸ hA.pool q hq) fun q hq ↦ by rw [hd, hA.win q hq, hN])
    show reg st'.data .rsp = _
    rw [hk' .rsp (by simp)]; exact hA.rsp
  · obtain ⟨hm, ⟨hc1, _⟩, hpc⟩ := hh
    dsimp only at hc1
    rw [hc] at hc1
    have hN := of_decide_eq_false hc1
    obtain ⟨hd, hb, hk'⟩ := out st' hm
    exact more st' (by omega) ⟨hpc, by show reg st'.data .rsp = _; rw [hk' .rsp (by simp)]; exact hA.rsp,
      hm.df.trans hA.df, hb, (hk' .r15 (by simp)).trans hA.r15, (hk' .r12 (by simp)).trans hA.r12,
      (hk' .r13 (by simp)).trans hA.r13, (hk' .r14 (by simp)).trans hA.r14, (hk' .rbp (by simp)).trans hA.rbp,
      hd ▸ hA.inv, hd ▸ hA.frame, hd ▸ hA.itSlot, fun q hq ↦ hd ▸ hA.pool q hq, fun q hq ↦ hd ▸ hA.win q hq⟩

/-- **The loop** from task `t` to the end. -/
theorem loop (hp : Placed code k) (h : X.Pre rt) (hS : 176 ≤ X.S) {Smc : Nat} (hmc : MemcpySpec Smc)
    (hSmc : Smc + 176 ≤ X.S) {σ1 : RtState} :
    ∀ n t, t + n = ntask X.cap → t < ntask X.cap → ∀ st, AtInl 212 t t k rt X σ1 st →
      Eventually (step1 Host.exe) (AtDone k rt X σ1 X.sc.lines) st := by
  intro n
  induction n with
  | zero => intro t hn ht; omega
  | succ n ih =>
    intro t hn ht st hA
    exact Eventually.bind (task_step hp h hS hmc hSmc ht hA) fun st1 h1 ↦
      next_step hp h ht h1 (fun st2 h2 ↦ .done _ h2) fun st2 ht2 h2 ↦ ih (t + 1) (by omega) ht2 st2 h2

/-- **The inline path**: from `.LBB628_9` (176), the closure's captures read back, `memcpy`'s GOT word, the
tasks in order, to `IN_TASK`'s clear (351). -/
theorem inline_path (hp : Placed code k) (h : X.Pre rt) (hS : 176 ≤ X.S) {Smc : Nat} (hmc : MemcpySpec Smc)
    (hSmc : Smc + 176 ≤ X.S) {σ1 : RtState} {st : MachineState} (hA : AtGo 176 k rt X σ1 st) :
    Eventually (step1 Host.exe) (AtDone k rt X σ1 X.sc.lines) st := by
  obtain ⟨hfb, h1, h2, hFmap, hFnw⟩ := h.geo hS
  set d := st.data.dmem with hd
  have hpool : ∀ q, PoolMem X.pool X.wp X.T X.m0.dmem q → d.get? q = X.m0.dmem.get? q := fun q hq ↦ by
    by_cases hT : 2 ≤ X.T
    · exact hA.pool q ⟨hT, hq⟩
    · exact hA.inv.same q (h.pool_not_chg hT hq)
  have hmem : "memcpy" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨hgot, hgnw, -⟩ := hA.inv.rtAt.2.2.1 _ hmem
  have hgA : ∀ j < 184, GotApart (X.fb + BitVec.ofNat 64 j) 1 := fun j hj l hl i hi hin ↦
    h.rtPre.2.2.2.2.2 l hl i hi (by
      rw [ProverX64V3Clmul.Runtime.eq_of_inRange_one hin]; exact h.fb_scratchRet hS (inRange_add_lt hj))
  have hap : Apart X.fb 184 (gotAddr "memcpy") 8 := Trace.apart_symm (got_apart hmem (by decide) hgA)
  let env : Env := { Env.ofMachine st.data [(X.fb, 184), (gotAddr "memcpy", 8)] with roRegions := [1] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨NativeRustcX64.Mapped.of_kept hFmap hA.inv.kept, hFnw⟩,
      ⟨hgot.1, hgnw⟩, trivial⟩ fun q q' b b' n n' hq hne h1' h2' ↦ ?_
    have hq2 := (List.getElem?_eq_some_iff.mp h1').1
    have hq2' := (List.getElem?_eq_some_iff.mp h2').1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
    have hq0 : q = 0 := by simp only [env, List.mem_singleton] at hq; omega
    subst hq0
    obtain rfl : q' = 1 := by omega
    simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1' h2'
    obtain ⟨rfl, rfl⟩ := h1'
    obtain ⟨rfl, rfl⟩ := h2'
    exact hap
  obtain ⟨c0, c1, -⟩ := hA.frame.cap
  have hm0 : Match env inl0S st.data := by
    have h0 := match_ofMachine_ro (m := st.data) (regions := [(X.fb, 184), (gotAddr "memcpy", 8)])
      (vars := fun _ ↦ 0) (ret := 0) (ro := [1]) (sregions := [184, 8]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := [])
      (aliases := [(.load 0 48 8, 0, 88), (.load 0 88 8, 0, 64), (.label "memcpy@GOTPCREL", 1, 0)])
      ⟨rfl, rfl, trivial⟩ ⟨by show reg st.data .rsp = X.fb + BitVec.ofInt 64 8; exact hA.rsp, trivial⟩
      trivial trivial
      ⟨by show env.load 0 48 8 = X.fb + BitVec.ofInt 64 88; rw [KeccakF.load_of_wordAt c0]; rfl,
        by show env.load 0 88 8 = X.fb + BitVec.ofInt 64 64; rw [KeccakF.load_of_wordAt c1]; rfl,
        (BitVec.add_zero _).symm, trivial⟩
    refine h0.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "memcpy") fun i hi ↦ ?_
    rw [show env.mem0 = st.data.dmem from rfl, show env.base 1 = gotAddr "memcpy" from rfl, Nat.zero_add,
      hgot.byte hi]
    rw [Sym.eval, Sym.byteOf, Nat.pow_mul]
  obtain ⟨hb0, h12, h13, h14, hbp, h15, hsp1, hmem1, hsp0, hmem0, -⟩ := inlFacts
  have hN64 := (ntask_lt h).1
  have hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r15) (.reg .r15)) (.lit 0)).eval env =
      decide (ntask X.cap = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .r15) (reg st.data .r15)) (BitVec.ofNat 64 0) = _
    rw [hA.r15, and_self_apply, Trace.eq_apply hN64 (by decide)]
  refine walk_then hp wInl0 hwf ⟨trivial, trivial, trivial⟩ hA.pc hm0 ⟨fun st' hh ↦ ?_, fun st' hh ↦ ?_, trivial⟩
  · -- No task.
    obtain ⟨hm, ⟨hc1, _⟩, hpc⟩ := hh
    dsimp only at hc1
    rw [hc] at hc1
    have hN := of_decide_eq_true hc1
    have hd' : st'.data.dmem = d := hm.dmem_eq_ro hwf hmem0
    refine .done _ (atDone_of h hpc ?_ (hm.df.trans hA.df) (hd' ▸ hA.inv) (hd' ▸ hA.frame) (hd' ▸ hA.itSlot)
      (fun q hq ↦ hd' ▸ hpool q hq) fun q hq ↦ by rw [hd', hA.win q hq, hN]; rfl)
    exact (hm.regs _ _ hsp0).trans (by show X.fb + BitVec.ofInt 64 8 = _; rfl)
  · -- The tasks.
    obtain ⟨hm, ⟨hc1, _⟩, hpc⟩ := hh
    dsimp only at hc1
    rw [hc] at hc1
    have hN := of_decide_eq_false hc1
    have hd' : st'.data.dmem = d := hm.dmem_eq_ro hwf hmem1
    refine loop hp h hS hmc hSmc (ntask X.cap) 0 (by omega) (by omega) st'
      ⟨hpc, ?_, hm.df.trans hA.df, hm.regs _ _ hb0, (hm.regs _ _ h15).trans hA.r15, ?_, hm.regs _ _ h13, ?_,
        hm.regs _ _ hbp, hd' ▸ hA.inv, hd' ▸ hA.frame, hd' ▸ hA.itSlot, fun q hq ↦ hd' ▸ hpool q hq,
        fun q hq ↦ by rw [hd', hA.win q hq]; rfl⟩
    · exact (hm.regs _ _ hsp1).trans (by show X.fb + BitVec.ofInt 64 8 = _; rfl)
    · exact (hm.regs _ _ h12).trans (KeccakF.load_of_wordAt c1)
    · exact (hm.regs _ _ h14).trans (KeccakF.load_of_wordAt c0)

end

end ProverX64V3Clmul.Ntt.ReplicateFn
