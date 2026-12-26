module

public import ProverX64V3Clmul.Ntt.HandOver.Env
public import ProverX64V3Clmul.Calib.Run

/-!
# `hand_over`'s task loop: a task's call of the sink

`call_step`: from the sink's call through its vtable (a division's walk's leaf, `HoCode.divOk`), the
sink's call on block `t` (`SinkSpecR`), then the walk after it (`HoCode.retOk`) to the next task's
head or, after the last, the loop's exit (`Exit`). The call's precondition: the rows are the
window's (`ksAt_rows`), the sink's invariant, the block's readiness from the calls' effects
(`ReadyE`) moved to memory (`SinkSeq.transfer`), the stack and the regions apart; its return gives
one more call to the claim's run (`acc_call`) and keeps what the loop keeps (`safe_call`).
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters

@[expose] public section

/-- **After the claim's last task**: the calls' effects up to `Same` but for the bytes `Acc` leaves
unstated, RSP the frame's `8`, RBP, R12, R13 and the frame's bytes from `8` kept, the kept bytes the
start's, memory changed only in `Wr`, the direction flag clear. -/
structure Exit [Kraken.Labels] (x : Ctx) (m : MachineData) : Prop where
  acc : ∃ G σ, Acc x.rt x.Stk x.σ0 x.T x.lines x.lines x.m0 x.j x.J x.H G σ m.dmem (x.E x.c.stop)
  rsp : reg m .rsp = x.F + 8#64
  saved : x.Saved3 m
  frame : x.FrameAt m.dmem
  keep : ∀ p, x.Keep p → m.dmem.get? p = x.m0.dmem.get? p
  wr : SameOutside x.m0.dmem m.dmem x.Wr
  df : m.df = false

/-- What task `t` leads to: a stop entry, the next task's head, or the loop's exit. -/
def Out [Host] (x : Ctx) (k t : Nat) (st : MachineState) : Prop :=
  AtStop st ∨ (st.pc = Host.addrOf (k + x.L.head) ∧ ∃ G σ, Head x G σ (t + 1) st.data) ∨
    (st.pc = Host.addrOf (k + x.L.exit) ∧ Exit x st.data)

/-- A leaf's one condition, true: `c` taken, or `c.not` not. -/
theorem cond_true [Kraken.Labels] {env : Env} {c : SBool} {cs : List (SBool × Bool)} (hc : CondsOk env cs)
    (h : (cs == [(c, true)]) = true ∨ (cs == [(c.not, false)]) = true) : c.eval env = true := by
  simp only [beq_iff_eq] at h
  rcases h with rfl | rfl
  · exact hc.1
  · have h1 : c.not.eval env = false := hc.1
    simpa [SBool.eval] using h1

/-- A leaf's one condition, false: `c` not taken, or `c.not` taken. -/
theorem cond_false [Kraken.Labels] {env : Env} {c : SBool} {cs : List (SBool × Bool)} (hc : CondsOk env cs)
    (h : (cs == [(c, false)]) = true ∨ (cs == [(c.not, true)]) = true) : c.eval env = false := by
  simp only [beq_iff_eq] at h
  rcases h with rfl | rfl
  · exact hc.1
  · have h1 : c.not.eval env = true := hc.1
    simpa [SBool.eval] using h1

end

/-! ## Arithmetic -/

public section

theorem add_ofNat (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]

theorem mul_ofNat (a b : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, Nat.mul_mod]

theorem shiftCount_ofNat {c : Nat} (hc : c ≤ 63) : shiftCount .W64 (BitVec.ofNat 64 c) = c := by
  unfold shiftCount shiftMask
  rw [toNat_low, BitVec.toNat_ofNat]
  simp only [Width.bits]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  show c &&& (2 ^ 6 - 1) = c
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

theorem shl_ofNat (a : Nat) {c : Nat} (hc : c ≤ 63) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 c) = BitVec.ofNat 64 (a * 2 ^ c) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_ofNat hc]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

theorem sub_ofNat {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)]
  simp only [Width.bits]
  omega

theorem eval_zext8' [Kraken.Labels] {env : Env} {r o v : Nat} (h : env.load r o 1 = BitVec.ofNat 64 v) (hv : v < 256) :
    (Sym.un (.zext .W8) .W32 (.load r o 1)).eval env = BitVec.ofNat 64 v := by
  simp only [Sym.eval, h, UnOp.apply]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext, BitVec.toNat_setWidth, toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

/-- The return address at `a`, read as the environment's load. -/
theorem ret_load [Kraken.Labels] {env : Env} {r o : Nat} {m : MachineData}
    (ha : env.base r + BitVec.ofNat 64 o = rspOf m)
    (hget : ∀ j < 8, env.mem0.get? (rspOf m + BitVec.ofNat 64 j) = m.dmem.get? (rspOf m + BitVec.ofNat 64 j))
    (hmap : Mapped m.dmem (rspOf m) 8) :
    Int64.ofBitVec (env.load r o 8) = retOf m := by
  have hget' : ∀ j < 8, m.dmem.get? (rspOf m + BitVec.ofNat 64 j) =
      some ((m.dmem.get? (rspOf m + BitVec.ofNat 64 j)).getD 0) := fun j hj ↦ by
    have := hmap j hj
    revert this
    cases m.dmem.get? (rspOf m + BitVec.ofNat 64 j) <;> simp
  rw [retOf, loadInt_of_get? _ _ 8 _ hget', Option.getD_some]
  unfold Env.load
  congr 3
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [← Sym.addr_add, ha, hget j hj]

/-- The `n` bytes below RSP and the return address, as an interval. -/
theorem scratchRet_iff' {m : MachineData} {n : Nat} (h1 : n ≤ (rspOf m).toNat) (h2 : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    {p : BitVec 64} : scratchRet m n p ↔ (rspOf m).toNat - n ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 8 := by
  have hb : (rspOf m - BitVec.ofNat 64 n).toNat = (rspOf m).toNat - n := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]; omega
  unfold scratchRet
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb]
  omega

theorem scratch_iff' {m : MachineData} {n : Nat} (h1 : n ≤ (rspOf m).toNat) (h2 : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    {p : BitVec 64} : scratch m n p ↔ (rspOf m).toNat - n ≤ p.toNat ∧ p.toNat < (rspOf m).toNat := by
  have hb : (rspOf m - BitVec.ofNat 64 n).toNat = (rspOf m).toNat - n := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]; omega
  unfold scratch
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb]
  omega

end

public section
variable [Host] {x : Ctx}

namespace Ctx.Ok
variable (h : x.Ok)
include h

theorem len_lt : x.len < 2 ^ 64 := h.inv.1.2.2.2.2.2.2.1
theorem chunk_lt : x.chunk < 2 ^ 64 := h.inv.1.2.2.2.2.2.1.1

theorem len_eq : x.len = x.held / 2 ^ x.lr * x.chunk := by
  obtain ⟨q, hq⟩ := h.dvdHeld
  rw [HoArgs.len, HoArgs.chunk, hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  rw [Nat.mul_comm (2 ^ x.lr) q, Nat.mul_assoc, Nat.mul_comm (2 ^ x.lr) x.numNtts]

theorem mul_lt_held {t : Nat} (ht : t < x.held / 2 ^ x.lr) : t * 2 ^ x.lr < x.held := by
  obtain ⟨q, hq⟩ := h.dvdHeld
  rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)] at ht
  rw [hq, Nat.mul_comm (2 ^ x.lr) q]
  exact Nat.mul_lt_mul_of_pos_right ht (Nat.two_pow_pos _)

theorem chunk_le {t : Nat} (ht : t < x.held / 2 ^ x.lr) : t * x.chunk + x.chunk ≤ x.len := by
  rw [h.len_eq]
  have := Nat.mul_le_mul_right x.chunk (show t + 1 ≤ x.held / 2 ^ x.lr by omega)
  rw [Nat.succ_mul] at this
  exact this

theorem div_eq (hc : x.chunk ≠ 0) : x.len / x.chunk = x.held / 2 ^ x.lr := by
  rw [h.len_eq, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hc)]

theorem mod_eq : x.len % x.chunk = 0 := by
  rw [h.len_eq, Nat.mul_mod_left]

/-- The sink's stack and its return address's slot, from the frame's base, are `Stk`'s. -/
theorem sink_stk {m : MachineData} (hr : rspOf m = x.F) {p : BitVec 64} (hp : scratchRet m x.Ss p) :
    x.Stk p := by
  have := h.frNw; have := h.fsz8; have := h.ssF
  rw [scratchRet_iff' (by rw [hr]; omega) (by rw [hr]; omega), hr] at hp
  by_cases hlt : p.toNat < x.F.toNat
  · exact h.sinkStk p (by omega) hlt
  · have hs := h.slotStk (p.toNat - x.F.toNat) (by omega)
    rwa [show x.F + BitVec.ofNat 64 (p.toNat - x.F.toNat) = p by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at hs

/-- The sink's scratch stack is below the frame. -/
theorem sink_scratch_lt {m : MachineData} (hr : rspOf m = x.F) {p : BitVec 64} (hp : scratch m x.Ss p) :
    p.toNat < x.F.toNat := by
  have := h.frNw; have := h.fsz8; have := h.ssF
  rw [scratch_iff' (by rw [hr]; omega) (by rw [hr]; omega), hr] at hp
  exact hp.2

theorem sink_scratch {m : MachineData} (hr : rspOf m = x.F) {p : BitVec 64} (hp : scratch m x.Ss p) :
    x.Stk p := by
  have := h.frNw; have := h.fsz8; have := h.ssF
  rw [scratch_iff' (by rw [hr]; omega) (by rw [hr]; omega), hr] at hp
  exact h.sinkStk p hp.1 hp.2

/-- The return address's slot of the sink's call, at the frame's base, is `Stk`'s. -/
theorem slot_stk {p : BitVec 64} (hp : InRange x.F 8 p) : x.Stk p := by
  obtain ⟨e, hi⟩ := inRange_base hp
  rw [← e]
  exact h.slotStk _ hi

omit [Host] h in
/-- **A byte the loop may not change** (off `Wr`) is `Safe` and off `Stk`. -/
theorem safe_of_not_wr {p : BitVec 64} (hp : ¬ x.Wr p) : Safe x.σ0 x.T x.lines x.m0 x.J x.H p ∧ ¬ x.Stk p := by
  refine ⟨⟨fun h1 ↦ hp (.inr (.inl h1)), fun h1 ↦ hp (.inr (.inr (.inr (.inl h1)))), ?_,
    fun b hb hin ↦ hp (.inr (.inr (.inl ⟨b, hb, hin⟩))),
    fun i hi hin ↦ hp (.inr (.inr (.inr (.inr (.inr ⟨i, hi, hin⟩)))))⟩, fun h1 ↦ hp (.inl h1)⟩
  cases hg : x.m0.dmem.get? p
  · exact absurd (by rw [hg]; rfl) fun h1 ↦ hp (.inr (.inr (.inr (.inr (.inl h1)))))
  · rfl

/-- The sink's bytes are not the runtime's and are data memory, at the claim's start. -/
theorem j_ok {p : BitVec 64} (hp : x.J p) : ¬ x.σ0.own p ∧ (x.m0.dmem.get? p).isSome :=
  ⟨(h.offRt p (.inr hp)).1, h.seq.mapped _ p h.inv.2.2.2.2.2.2.1 hp⟩

/-- The sink's bytes are none of the memory the runtime could change at the claim's start. -/
theorem j_rtMem {p : BitVec 64} (hp : x.J p) : ¬ RtMem x.σ0 x.T x.lines x.m0.dmem p := by
  rintro (h1 | h1 | ⟨i, hi, h1⟩)
  · exact (h.j_ok hp).1 h1
  · exact some_none (h.j_ok hp).2 h1
  · exact (h.offRt p (.inr hp)).2.2 i hi (.inr h1)

/-- Block `t`'s rows' bytes are the window's. -/
theorem row_rs {t : Nat} (ht : t < x.held / 2 ^ x.lr) {i : Nat} (hi : i < 8 * (2 ^ x.lr * x.numNtts)) :
    InRegions x.rs (x.w + BitVec.ofNat 64 (8 * (t * (x.numNtts * 2 ^ x.lr))) + BitVec.ofNat 64 i) := by
  refine ⟨winRegion x.w x.numNtts x.held, by simp [HoArgs.rs], ?_⟩
  rw [Sym.addr_add]
  have := h.rowIdx_lt ht (y := 2 ^ x.lr * x.numNtts - 1)
  have hc : 0 < 2 ^ x.lr * x.numNtts := by omega
  have := this (by omega)
  exact inRange_add' (by show _ < 8 * (x.held * x.numNtts); omega)

end Ctx.Ok

end

public section
variable [Host] {x : Ctx} {code : List Directive} {k : Nat}

omit [Host] in
/-- The loop's registers are callee-saved. -/
theorem HoCode.saved' {L : HoSite} (C : HoCode code L) :
    calleeSaved L.cR = true ∧ calleeSaved L.bR = true ∧ calleeSaved L.eR = true := by
  have := C.okS
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at this
  exact ⟨this.1, this.2.1, this.2.2⟩

/-- **After the sink's call**: back at `ret`, the walk to the next task's head or, after the last
task, to the loop's exit. -/
theorem ret_step (h : x.Ok) (C : HoCode code x.L) (hp : Placed code k) {G G' : BitVec 64 → Prop}
    {σ σ' : RtState} {t : Nat} {d mc : MachineData} (hd : Head x G σ t d) (ersp : rspOf mc = x.F)
    (ereg : ∀ r ∈ [Reg64.rbp, .r12, .r13, x.L.bR], reg mc r = reg d r)
    (ec : reg mc x.L.cR = BitVec.ofNat 64 (t + x.L.inc.toNat)) (ee : reg mc x.L.eR = x.e)
    (hsame : SameOutside d.dmem mc.dmem (InRange x.F 8))
    (keepc : ∀ p, x.Keep p → mc.dmem.get? p = x.m0.dmem.get? p)
    (acc : Acc x.rt x.Stk x.σ0 x.T x.lines x.lines x.m0 x.j x.J x.H G' σ mc.dmem (x.E t))
    {st2 : MachineState} (hpost : SinkPost x.rt x.H σ σ' mc.dmem st2.data.dmem)
    (hpre : x.j.Pre (x.first t) (x.rows (x.E t) t) mc.dmem)
    (hrel : SinkRel x.j (RtFrame x.Ss σ σ' 0 noLines noLines mc) st2.data.dmem
      (x.j.eff (x.first t) (x.rows (x.E t) t) mc.dmem))
    (hfr : SameOutside mc.dmem st2.data.dmem fun p ↦ x.J p ∨ HeapAt x.H mc.dmem p ∨
      HeapAt x.H st2.data.dmem p ∨ RtFrame x.Ss σ σ' 0 noLines noLines mc p)
    (hsaved : SavedOff (RtMem σ 0 noLines mc.dmem) mc st2.data) (hdf2 : st2.data.df = false) (hhole : HoleKept mc st2.data)
    (hpc2 : st2.pc = retOf mc)
    (hrsp2 : rspOf st2.data = rspOf mc + 8#64) (hret : retOf mc = Host.addrOf (k + x.L.ret)) :
    Eventually (step1 Host.exe) (Out x k t) st2 := by
  have hFn := h.frNw; have h8 := h.fsz8
  have hJ : ∀ p, x.J p → ¬ RtMem x.σ0 x.T x.lines x.m0.dmem p := fun p hp' ↦ h.j_rtMem hp'
  have acc2 := acc_call h.seq acc hpost hpre hrel hsaved.2
    (fun p hp' ↦ ⟨h.sink_scratch ersp hp', h.stkSafe _ (h.sink_scratch ersp hp')⟩) hJ hhole
  rw [show x.j.eff (x.first t) (x.rows (x.E t) t) (x.E t) = x.E (t + 1) from (E_succ hd.lo).symm] at acc2
  have hsafe2 : ∀ p, Safe x.σ0 x.T x.lines x.m0 x.J x.H p → ¬ scratch mc x.Ss p →
      st2.data.dmem.get? p = mc.dmem.get? p := fun p hs hns ↦ safe_call acc hpost hfr hs hns
  have keep2 : ∀ p, x.Keep p → st2.data.dmem.get? p = x.m0.dmem.get? p := fun p hp' ↦
    (hsafe2 p (h.keep_safe hp') fun hsc ↦ h.keep_not_stk hp' (h.sink_scratch ersp hsc)).trans (keepc p hp')
  have wr2 : SameOutside x.m0.dmem st2.data.dmem x.Wr := fun p hp' ↦ by
    obtain ⟨hs, hn⟩ := Ctx.Ok.safe_of_not_wr hp'
    exact (hsafe2 p hs fun hsc ↦ hn (h.sink_scratch ersp hsc)).trans
      ((hsame p fun hin ↦ hn (h.slot_stk hin)).trans (hd.wr p hp'))
  have frame2 : x.FrameAt st2.data.dmem := fun i h8i hi ↦ by
    have hti := h.frame_toNat hi
    rw [hsafe2 _ (h.frSafe i hi) fun hsc ↦ by have := h.sink_scratch_lt ersp hsc; omega]
    rw [hsame _ fun hin ↦ by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hti] at hin
      omega]
    exact hd.frame i h8i hi
  have hcs := C.saved'
  have hreg2 : ∀ r, calleeSaved r = true → reg st2.data r = reg mc r := fun r hr ↦ hsaved.1 r hr
  have hwf3 : (x.retEnv st2.data).WF :=
    Env.wf_of ⟨⟨fun i hi ↦ acc2.kept _ (h.frSafe i hi).not_rtMem (h.frSafe i hi).2.2.1, by unfold NoWrap; omega⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hm3 : Match (x.retEnv st2.data) x.L.retS st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show rspOf st2.data = x.F + BitVec.ofInt 64 8
      rw [hrsp2, ersp]; rfl, trivial⟩ trivial trivial trivial
  have ebx : reg st2.data x.L.bR = BitVec.ofNat 64 x.c.stop := by
    rw [hreg2 _ hcs.2.1, ereg _ (by simp), hd.rb]
  have ec2 : reg st2.data x.L.cR = BitVec.ofNat 64 (t + x.L.inc.toNat) := (hreg2 _ hcs.1).trans ec
  have hca : x.L.cAfter.eval (x.retEnv st2.data) = BitVec.ofNat 64 (t + 1) := by
    unfold HoSite.cAfter
    revert ec2
    cases x.L.inc
    · intro ec2
      show BinOp.apply .add .W64 (reg st2.data x.L.cR) (BitVec.ofNat 64 1) = _
      rw [ec2, Bool.toNat_false, Nat.add_zero, add_ofNat]
    · intro ec2
      rw [Bool.toNat_true] at ec2
      exact ec2
  have hstop : x.c.stop < 2 ^ 64 := by
    have := h.stop_le; have := Nat.div_le_self x.held (2 ^ x.lr); have := h.fh; omega
  have hcond : x.L.lastC.eval (x.retEnv st2.data) = decide (x.c.stop = t + 1) := by
    show CmpOp.apply .eq .W64 (reg st2.data x.L.bR) (x.L.cAfter.eval (x.retEnv st2.data)) = _
    rw [ebx, hca, ProverX64V3Clmul.Calib.eq_ofNat hstop (by have := hd.hi; omega)]
  have hok : ∀ lf ∈ C.lvR, lf.S.mem = [] ∧ lf.S.reg .rsp = some (.ptr 0 8) ∧
      (∀ r ∈ [Reg64.rbp, .r12, .r13, x.L.bR, x.L.eR], lf.S.reg r = some (.reg r)) ∧
      lf.S.reg x.L.cR = some x.L.cAfter ∧
      ((((lf.conds == [(x.L.lastC, true)]) = true ∨ (lf.conds == [(x.L.lastC.not, false)]) = true) ∧
          lf.stop = .at x.L.exit) ∨
        (((lf.conds == [(x.L.lastC, false)]) = true ∨ (lf.conds == [(x.L.lastC.not, true)]) = true) ∧
          lf.stop = .at x.L.head)) := fun lf hlf ↦ by
    have := List.all_eq_true.mp C.okR lf hlf
    simp only [Bool.and_eq_true, Bool.or_eq_true] at this
    obtain ⟨⟨⟨⟨hmem, hrsp⟩, hregs⟩, hcR⟩, hcase⟩ := this
    refine ⟨beq_iff_eq.mp hmem, beq_iff_eq.mp hrsp, fun r hr ↦ beq_iff_eq.mp (List.all_eq_true.mp hregs r hr),
      beq_iff_eq.mp hcR, ?_⟩
    rcases hcase with ⟨hc, hs⟩ | ⟨hc, hs⟩
    · exact .inl ⟨hc, beq_iff_eq.mp hs⟩
    · exact .inr ⟨hc, beq_iff_eq.mp hs⟩
  refine walk_cases hp C.wR hwf3.toWFRo (fun lf hlf ↦ ?_) (hpc2.trans hret) hm3
    fun lf hlf st4 ⟨hm4, hc4, hpc4⟩ ↦ ?_
  · rcases (hok lf hlf).2.2.2.2 with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs] <;> trivial
  obtain ⟨hmem, hrsp, hk, hcR, hcase⟩ := hok lf hlf
  have hd4 : st4.data.dmem = st2.data.dmem := hm4.dmem_eq hwf3 hmem
  have hsv : x.Saved3 st4.data := by
    intro r hr
    have hr5 : r ∈ [Reg64.rbp, .r12, .r13, x.L.bR, x.L.eR] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl <;> simp
    have hcs' : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl
    refine (hm4.regs _ _ (hk r hr5)).trans ?_
    show reg st2.data r = _
    rw [hreg2 r hcs', ereg r (by simp only [List.mem_cons] at hr ⊢; tauto)]
    exact hd.saved r hr
  have hrsp4 : reg st4.data .rsp = x.F + 8#64 := (hm4.regs _ _ hrsp).trans rfl
  rcases hcase with ⟨hc, hs⟩ | ⟨hc, hs⟩
  · -- The last task: the loop's exit.
    have hlast : x.c.stop = t + 1 := by
      have h1 := cond_true hc4 hc
      rw [hcond] at h1
      simpa using h1
    rw [hs] at hpc4
    exact .done _ (.inr (.inr ⟨hpc4, ⟨_, _, by rw [hd4, hlast]; exact acc2⟩, hrsp4, hsv,
      fun i h1 h2 ↦ by rw [hd4]; exact frame2 i h1 h2, fun p hp' ↦ by rw [hd4]; exact keep2 p hp',
      fun p hp' ↦ by rw [hd4]; exact wr2 p hp', hm4.df.trans hdf2⟩))
  · -- The next task's head.
    have hnext : x.c.stop ≠ t + 1 := by
      have h1 := cond_false hc4 hc
      rw [hcond] at h1
      simpa using h1
    rw [hs] at hpc4
    refine .done _ (.inr (.inl ⟨hpc4, _, _, ⟨by have := hd.lo; omega, by have := hd.hi; omega, ?_, ?_, ?_,
      hrsp4, hsv, fun i h1 h2 ↦ by rw [hd4]; exact frame2 i h1 h2, fun p hp' ↦ by rw [hd4]; exact keep2 p hp',
      fun p hp' ↦ by rw [hd4]; exact wr2 p hp', by rw [hd4]; exact acc2, hm4.df.trans hdf2⟩⟩))
    · exact (hm4.regs _ _ hcR).trans hca
    · exact (hm4.regs _ _ (hk _ (by simp))).trans ebx
    · refine (hm4.regs _ _ (hk x.L.eR (by simp))).trans ?_
      show reg st2.data x.L.eR = _
      rw [hreg2 _ hcs.2.2]
      exact ee

/-- **A task's call of the sink**, from the call through the vtable to the next task's head, the
loop's exit or a stop entry. -/
theorem call_step (h : x.Ok) (C : HoCode code x.L) (hp : Placed code k) {G : BitVec 64 → Prop}
    {σ : RtState} {t : Nat} {d : MachineData} (hd : Head x G σ t d) (hR : x.ReadyE t) (hc0 : x.chunk ≠ 0)
    {S : SState} (hS : x.L.callOk S = true) {st : MachineState} (hm : Match (x.headEnv k d) S st.data)
    (hpc : Stop.Ok (x.headEnv k d) k st (.callAt (.load 7 0 8) x.L.ret)) :
    Eventually (step1 Host.exe) (Out x k t) st := by
  have hwf := h.headEnv_wf (k := k) hd.acc.kept
  obtain ⟨-, -, lw, lc, ll, -, ldata, -, -, -, lfr, llr, lent⟩ := h.head_loads (k := k) hd.keep
  simp only [HoSite.callOk, Bool.and_eq_true, beq_iff_eq] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrdi, hrsi⟩, hrdx⟩, hrcx⟩, hrsp⟩, hrbp⟩, hr12⟩, hr13⟩, hrb⟩, hre⟩, hrc⟩, hmem⟩ := hS
  obtain ⟨mc, pc⟩ := st
  change Match (x.headEnv k d) S mc at hm
  -- The task's numbers.
  have hstop := h.stop_le
  have hcount : t < x.held / 2 ^ x.lr := by have := hd.hi; omega
  have hlr := h.lr
  have hfh := h.fh
  have hth := h.mul_lt_held hcount
  have hcl := h.chunk_le hcount
  have hlen := h.len_lt
  have hch := h.chunk_lt
  have hcpos : 0 < x.chunk := Nat.pos_of_ne_zero hc0
  have hchunk : x.chunk = x.numNtts * 2 ^ x.lr := rfl
  have hrcd : (x.headEnv k d).regs x.L.cR = BitVec.ofNat 64 t := hd.rc
  -- The call's registers.
  have ersi : reg mc .rsi = BitVec.ofNat 64 (x.first t) := (hm.regs _ _ hrsi).trans (by
    show BinOp.apply .add .W64 ((x.headEnv k d).load 5 0 8) (BinOp.apply .shl .W64 ((x.headEnv k d).regs x.L.cR)
      ((Sym.un (.zext .W8) .W32 (.load 6 0 1)).eval (x.headEnv k d))) = _
    rw [lfr, eval_zext8' llr (by omega), hrcd, shl_ofNat _ hlr, add_ofNat]
    rfl)
  have erdx : reg mc .rdx = x.w + BitVec.ofNat 64 (8 * (t * (x.numNtts * 2 ^ x.lr))) := (hm.regs _ _ hrdx).trans (by
    show BinOp.apply .add .W64 ((x.headEnv k d).load 2 0 8) (BinOp.apply .shl .W64
      (BinOp.apply .mul .W64 ((x.headEnv k d).load 2 8 8) ((x.headEnv k d).regs x.L.cR)) (BitVec.ofNat 64 3)) = _
    rw [lw, lc, hrcd, mul_ofNat, shl_ofNat _ (by decide)]
    simp only [BinOp.apply, low_W64, ext_W64]
    congr 2
    rw [← hchunk]
    ring)
  have ercx : reg mc .rcx = BitVec.ofNat 64 x.chunk := (hm.regs _ _ hrcx).trans (by
    show (if (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg x.L.cR)))
      (.load 2 8 8)).not.eval (x.headEnv k d) then (Sym.load 2 8 8).eval (x.headEnv k d)
      else (Sym.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg x.L.cR))).eval
        (x.headEnv k d)) = _
    have hsub : (Sym.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg x.L.cR))).eval
        (x.headEnv k d) = BitVec.ofNat 64 (x.len - x.chunk * t) := by
      show BinOp.apply .sub .W64 ((x.headEnv k d).load 2 16 8)
        (BinOp.apply .mul .W64 ((x.headEnv k d).load 2 8 8) ((x.headEnv k d).regs x.L.cR)) = _
      rw [ll, lc, hrcd, mul_ofNat, sub_ofNat (by rw [Nat.mul_comm]; omega) hlen]
    have hc : (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg x.L.cR)))
        (.load 2 8 8)).not.eval (x.headEnv k d) = true := by
      show (!CmpOp.apply .ult .W64 ((Sym.bin .sub .W64 (.load 2 16 8)
        (.bin .mul .W64 (.load 2 8 8) (.reg x.L.cR))).eval (x.headEnv k d)) ((x.headEnv k d).load 2 8 8)) = true
      have hle : x.chunk ≤ x.len - x.chunk * t := by rw [Nat.mul_comm]; omega
      rw [hsub, lc, ProverX64V3Clmul.Calib.ult_ofNat (by omega) hch]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
      exact hle
    simp only [hc, ↓reduceIte]
    exact lc)
  have ersp : rspOf mc = x.F := (hm.regs _ _ hrsp).trans (BitVec.add_zero _)
  have erdi : reg mc .rdi = x.s.data := (hm.regs _ _ hrdi).trans ldata
  have ereg' : ∀ r ∈ [Reg64.rbp, .r12, .r13, x.L.bR], reg mc r = reg d r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hm.regs _ _ hrbp
    · exact hm.regs _ _ hr12
    · exact hm.regs _ _ hr13
    · exact hm.regs _ _ hrb
  have ec : reg mc x.L.cR = BitVec.ofNat 64 (t + x.L.inc.toNat) := (hm.regs _ _ hrc).trans (by
    unfold HoSite.cCall
    cases x.L.inc
    · rw [Bool.toNat_false, Nat.add_zero]
      exact hrcd
    · show BinOp.apply .add .W64 ((x.headEnv k d).regs x.L.cR) (BitVec.ofNat 64 1) = _
      rw [hrcd, add_ofNat, Bool.toNat_true])
  have ee : reg mc x.L.eR = x.e := (hm.regs _ _ hre).trans (BitVec.add_zero _)
  have hFn := h.frNw; have h8 := h.fsz8; have hSs := h.ssF; have h16 := h.f16
  -- The call's block writes only the return address's slot, at the frame's base.
  have hsame : SameOutside d.dmem mc.dmem (InRange x.F 8) := fun p hp' ↦
    hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hp' (by
      rw [hmem, List.mem_singleton] at hw
      subst hw
      change x.regionsH[0]? = some (b, sz) at hb
      simp only [Ctx.regionsH, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
      simp only at h1 h2
      omega)
  have hkept : Kept d.dmem mc.dmem := hm.kept_ro hwf
  obtain ⟨acc, hH⟩ := acc_stack hd.acc h.heapReads h.stkSafe h.stkGot
    (fun p hp' ↦ hsame p fun hin ↦ hp' (h.slot_stk hin)) hkept
  have keepc : ∀ p, x.Keep p → mc.dmem.get? p = x.m0.dmem.get? p := fun p hp' ↦
    (hsame p fun hin ↦ h.keep_not_stk hp' (h.slot_stk hin)).trans (hd.keep p hp')
  -- The rows.
  have hwin : x.WinEq mc.dmem x.m0.dmem := fun i hi ↦
    keepc _ (.inl ⟨winRegion x.w x.numNtts x.held, by simp [HoArgs.rs], inRange_add' hi⟩)
  have hxs : x.rows (x.E t) t = x.rows x.m0.dmem t := h.rows_congr (h.E_win t) hcount
  have hks := h.ksAt_rows hwin hcount
  have hxl := length_rows (x := x) (x.E t) t
  -- The sink's invariant and the block's readiness, from the calls' effects.
  obtain ⟨hinv, hdone, hfits, hpre⟩ := h.seq.transfer _ mc.dmem (x.E t)
    (fun p hp' ↦ ⟨acc.offJ p hp', fun ⟨b, hb, hin⟩ ↦ acc.offH p hp' b hb hin⟩) acc.rel
  obtain ⟨hd0, hf0, hp0⟩ := hR.2 t (Nat.le_refl _) hd.hi
  have hJ : ∀ p, x.J p → ¬ RtMem x.σ0 x.T x.lines x.m0.dmem p := fun p hp' ↦ h.j_rtMem hp'
  have hstk : ∀ p, scratchRet mc x.Ss p → x.Stk p := fun p hp' ↦ h.sink_stk ersp hp'
  have hrow : ∀ i < 8 * (x.rows (x.E t) t).length, InRegions x.rs (reg mc .rdx + BitVec.ofNat 64 i) :=
    fun i hi ↦ by rw [erdx]; exact h.row_rs hcount (by rw [hxl] at hi; exact hi)
  have hrowpos : 0 < 8 * (x.rows (x.E t) t).length := by
    rw [hxl]; have : 0 < 2 ^ x.lr * x.numNtts := by rw [Nat.mul_comm]; exact hcpos
    omega
  have hpc' : pc = x.s.entry := by
    have h1 : pc = Int64.ofBitVec ((x.headEnv k d).load 7 0 8) := hpc.1
    rw [h1, lent, Int64.ofBitVec_toBitVec]
  subst hpc'
  have hstackOk : StackOk mc x.Ss := by
    refine ⟨by rw [ersp]; omega, by rw [ersp]; omega, fun i hi ↦ ?_⟩
    have hsr : scratchRet mc x.Ss (rspOf mc - BitVec.ofNat 64 x.Ss + BitVec.ofNat 64 i) := by
      rw [scratchRet_iff' (by rw [ersp]; omega) (by rw [ersp]; omega), ersp,
        toNat_add_ofNat _ _ (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
        BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    exact acc.kept _ (h.stkSafe _ (hstk _ hsr)).not_rtMem (h.stkSafe _ (hstk _ hsr)).2.2.1
  have hrtpre : RtPre x.rt x.Ss σ mc :=
    ⟨hstackOk, acc.rtAt.1, acc.rtAt.2.1, fun p hp' ↦ acc.safe_not_own (h.stkSafe _ (hstk p hp')),
      acc.rtAt.2.2, fun l hl i hi hp' ↦ GotApart.ne (h.stkGot _ (hstk _ hp')) l hl i hi rfl⟩
  have hnw : NoWrap (reg mc .rdx) (8 * (x.rows (x.E t) t).length) := by rw [erdx, hxs]; exact hks.1
  have hoff : OffStack mc x.Ss (reg mc .rdx) (8 * (x.rows (x.E t) t).length) := by
    refine ⟨hnw, apart_of_ne hnw hrowpos (by omega) fun i hi j hj he ↦ ?_⟩
    have hsr : scratchRet mc x.Ss (rspOf mc - BitVec.ofNat 64 x.Ss + BitVec.ofNat 64 j) := by
      rw [scratchRet_iff' (by rw [ersp]; omega) (by rw [ersp]; omega), ersp,
        toNat_add_ofNat _ _ (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
        BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    exact h.stkRs _ (hstk _ hsr) (he ▸ hrow i hi)
  have hgot : GotApart (reg mc .rdx) (8 * (x.rows (x.E t) t).length) := fun l hl i hi hin ↦ by
    obtain ⟨e, hj⟩ := inRange_base hin
    exact GotApart.ne (h.offRt _ (.inl (hrow _ hj))).2.1 l hl i hi (by rw [e])
  have hPre : x.j.Pre (x.first t) (x.rows (x.E t) t) mc.dmem := hpre _ _ (by rw [hxs]; exact hp0)
  have hoffH : ∀ b ∈ x.H mc.dmem, ∀ p, InRange b.1 b.2 p → ¬ scratchRet mc x.Ss p :=
    fun b hb p hin hsr ↦ acc.safe_not_heap (h.stkSafe _ (hstk p hsr)) b hb hin
  have hpreS := h.sink σ x.lr (x.first t) (x.rows (x.E t) t) mc ⟨hrtpre,
    erdi, by rw [ersi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold HoArgs.first; omega)],
    by rw [ercx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hch, hxl, hchunk, Nat.mul_comm],
    by rw [erdx, hxs]; exact hks,
    hinv hR.1, hPre, hdone _ hd0, by rw [hxl]; exact hfits _ _ _ hf0,
    hm.df.trans hd.df, by rw [ersp]; exact h16,
    fun p hp' hj ↦ (h.stkSafe _ (hstk p hp')).1 hj,
    fun p hj ↦ ⟨(acc.j_ok hJ hj).1, (h.offRt p (.inr hj)).2.1⟩,
    by rw [hH]; exact hd.acc.heapLive, hoff,
    fun i hi ↦ acc.safe_not_own (h.rs_safe (hrow i hi)), hgot,
    fun i hi hj ↦ h.rsJ _ (hrow i hi) hj, fun i hi b hb ↦ acc.safe_not_heap (h.rs_safe (hrow i hi)) b hb,
    fun p hp' ↦ h.fresh p (acc.rtMem_back hp'), hoffH⟩
  refine (hpreS.bind fun st2 hst2 ↦ ?_)
  rcases hst2 with ⟨hpc2, hrsp2, ⟨⟨σ', hrel, hpost, hfr⟩, hsaved, hdf2, hhole⟩⟩ | hstop
  · exact ret_step h C hp hd ersp ereg' ec ee hsame keepc acc hpost hPre hrel hfr hsaved hdf2 hhole hpc2 hrsp2
      hpc.2
  · exact .done _ (.inl hstop)

end

end ProverX64V3Clmul.Ntt.HandOver
