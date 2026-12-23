module

public import ProverX64V3Clmul.Ntt.HandOver.Env
public import ProverX64V3Clmul.Calib.Run

/-!
# `hand_over`'s closure: a task's call of the sink

`call_step`: from the sink's call through its vtable (`wD64`'s or `wD32`'s leaf), the sink's call on
block `t` (`SinkSpecR`), then the walk after it (`wRet`) to the next task's head or, after the last,
the closure's return (`Final`). The call's precondition: the rows are the window's (`ksAt_rows`), the
sink's invariant, the block's readiness from the calls' effects (`ReadyE`) moved to memory
(`SinkSeq.transfer`), the stack and the regions apart; its return gives one more call to the claim's
run (`acc_call`) and keeps what the claim keeps (`safe_call`).
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters
open ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Closure0

@[expose] public section

/-- **After the claim's last task**: the calls' effects up to `Same` but for the claim's frame, the
callee-saved registers and the mapped memory kept, the direction flag clear, the kept bytes the
entry's. -/
structure Final [Kraken.Labels] (x : Ctx) (m : MachineData) : Prop where
  acc : ∃ G σ, Acc x.rt x.S x.σ0 x.T x.lines x.m0 x.j x.J x.H G σ m.dmem (x.E x.c.stop)
  saved : Saved x.m0 m
  df : m.df = false
  keep : ∀ p, x.Keep p → m.dmem.get? p = x.m0.dmem.get? p

/-- What task `t` leads to: a stop entry, the next task's head, or the closure's return. -/
def Out [Host] (x : Ctx) (k t : Nat) (st : MachineState) : Prop :=
  AtStop st ∨ (st.pc = Host.addrOf (k + 32) ∧ ∃ G σ, Head x G σ (t + 1) st.data) ∨
    (st.pc = retOf x.m0 ∧ rspOf st.data = rspOf x.m0 + 8#64 ∧ Final x st.data)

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
  rw [Ctx.len, Ctx.chunk, hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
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

/-- The sink's stack, below the frame, is the claim's. -/
theorem sink_stack {m : MachineData} (hr : rspOf m = x.F) {p : BitVec 64} (hp : scratchRet m x.Ss p) :
    scratchRet x.m0 x.S p := by
  have := h.F_toNat; have := h.rsp_lt; have := h.S_le; have := h.ss
  rw [scratchRet_iff' (by rw [hr]; omega) (by rw [hr]; omega), hr] at hp
  rw [h.scratchRet_iff]
  omega

theorem sink_scratch {m : MachineData} (hr : rspOf m = x.F) {p : BitVec 64} (hp : scratch m x.Ss p) :
    scratch x.m0 x.S p := by
  have := h.F_toNat; have := h.rsp_lt; have := h.S_le; have := h.ss
  rw [scratch_iff' (by rw [hr]; omega) (by rw [hr]; omega), hr] at hp
  rw [h.scratch_iff]
  omega

/-- The sink's scratch stack is below the frame. -/
theorem sink_scratch_lt {m : MachineData} (hr : rspOf m = x.F) {p : BitVec 64} (hp : scratch m x.Ss p) :
    p.toNat < x.F.toNat := by
  have := h.F_toNat; have := h.rsp_lt; have := h.S_le; have := h.ss
  rw [scratch_iff' (by rw [hr]; omega) (by rw [hr]; omega), hr] at hp
  exact hp.2

/-- The return address's slot of the sink's call, at the frame's base, is the claim's scratch. -/
theorem slot_scratch {p : BitVec 64} (hp : InRange x.F 8 p) : scratch x.m0 x.S p := by
  have := h.F_toNat; have := h.rsp_lt; have := h.S_le; have := h.ss
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hp
  rw [h.scratch_iff]
  omega

/-- A frame byte from `8` is above the sink's scratch stack. -/
theorem frame_toNat {i : Nat} (hi : i < 40) : (x.F + BitVec.ofNat 64 i).toNat = x.F.toNat + i := by
  have := h.F_nw
  rw [toNat_add_ofNat _ _ (by omega)]

/-- The sink's bytes are not the runtime's and are data memory, at the claim's start. -/
theorem j_ok {p : BitVec 64} (hp : x.J p) : ¬ x.σ0.own p ∧ (x.m0.dmem.get? p).isSome :=
  ⟨(h.offRt p (.inl (.inr hp))).1, h.seq.mapped _ p h.inv.2.2.2.2.2.2.1 hp⟩

/-- Block `t`'s rows' bytes are the window's. -/
theorem row_rs {t : Nat} (ht : t < x.held / 2 ^ x.lr) {i : Nat} (hi : i < 8 * (2 ^ x.lr * x.numNtts)) :
    InRegions x.rs (x.w + BitVec.ofNat 64 (8 * (t * (x.numNtts * 2 ^ x.lr))) + BitVec.ofNat 64 i) := by
  refine ⟨winRegion x.w x.numNtts x.held, by simp [Ctx.rs], ?_⟩
  rw [Sym.addr_add]
  have := h.rowIdx_lt ht (y := 2 ^ x.lr * x.numNtts - 1)
  have hc : 0 < 2 ^ x.lr * x.numNtts := by omega
  have := this (by omega)
  exact inRange_add' (by show _ < 8 * (x.held * x.numNtts); omega)

end Ctx.Ok

end

public section
variable [Host] {x : Ctx} {k : Nat}

omit [Host] in
/-- The pushed registers stay where the frame's bytes from `8` do. -/
theorem pushed_of {x : Ctx} {d d' : DataMem} (hp : x.Pushed d)
    (he : ∀ i, 8 ≤ i → i < 32 → d'.get? (x.F + BitVec.ofNat 64 i) = d.get? (x.F + BitVec.ofNat 64 i)) :
    x.Pushed d' := by
  have w : ∀ o, 8 ≤ o → o + 8 ≤ 32 → ∀ v, KeccakF.WordAt d (x.F + BitVec.ofNat 64 o) v →
      KeccakF.WordAt d' (x.F + BitVec.ofNat 64 o) v := fun o h1 h2 v hv ↦
    ProverX64V3Clmul.Runtime.BytesAt.of_same hv fun i hi ↦ by
      simp only [List.length_map, List.length_range] at hi
      rw [Sym.addr_add, he _ (by omega) (by omega)]
  exact ⟨w 8 (by decide) (by decide) _ hp.1, w 16 (by decide) (by decide) _ hp.2.1,
    w 24 (by decide) (by decide) _ hp.2.2⟩

/-- **After the sink's call**: back at directive `30`, the walk to the next task's head or, after the
last task, the closure's return. -/
theorem ret_step (h : x.Ok) (hp : Placed code k) {G G' : BitVec 64 → Prop} {σ σ' : RtState} {t : Nat}
    {d mc : MachineData} (hd : Head x G σ t d) (ersp : rspOf mc = x.F)
    (ereg : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13], reg mc r = reg d r)
    (er14 : reg mc .r14 = BitVec.ofNat 64 (t + 1)) (er15 : reg mc .r15 = x.e)
    (hsame : SameOutside d.dmem mc.dmem (InRange x.F 8))
    (keepc : ∀ p, x.Keep p → mc.dmem.get? p = x.m0.dmem.get? p)
    (acc : Acc x.rt x.S x.σ0 x.T x.lines x.m0 x.j x.J x.H G' σ mc.dmem (x.E t))
    {st2 : MachineState} (hpost : SinkPost x.rt x.H σ σ' mc.dmem st2.data.dmem)
    (hpre : x.j.Pre (x.first t) (x.rows (x.E t) t) mc.dmem)
    (hrel : SinkRel x.j (RtFrame x.Ss σ σ' 0 noLines noLines mc) st2.data.dmem
      (x.j.eff (x.first t) (x.rows (x.E t) t) mc.dmem))
    (hfr : SameOutside mc.dmem st2.data.dmem fun p ↦ x.J p ∨ HeapAt x.H mc.dmem p ∨
      HeapAt x.H st2.data.dmem p ∨ RtFrame x.Ss σ σ' 0 noLines noLines mc p)
    (hsaved : Saved mc st2.data) (hdf2 : st2.data.df = false) (hpc2 : st2.pc = retOf mc)
    (hrsp2 : rspOf st2.data = rspOf mc + 8#64) (hret : retOf mc = Host.addrOf (k + 30)) :
    Eventually (step1 Host.exe) (Out x k t) st2 := by
  have hF := h.F_toNat; have hFn := h.F_nw
  have hss : ∀ p, scratch x.m0 x.S p → Safe x.σ0 x.m0 x.J x.H p := fun p hp' ↦ h.stack_safe (h.scratch_ret hp')
  have hJ : ∀ p, x.J p → ¬ x.σ0.own p ∧ (x.m0.dmem.get? p).isSome := fun p hp' ↦ h.j_ok hp'
  have acc2 := acc_call h.seq acc hpost hpre hrel hsaved.2
    (fun p hp' ↦ ⟨h.sink_scratch ersp hp', hss _ (h.sink_scratch ersp hp')⟩) hJ
  rw [show x.j.eff (x.first t) (x.rows (x.E t) t) (x.E t) = x.E (t + 1) from (E_succ hd.lo).symm] at acc2
  have hsafe2 : ∀ p, Safe x.σ0 x.m0 x.J x.H p → ¬ scratch mc x.Ss p →
      st2.data.dmem.get? p = mc.dmem.get? p := fun p hs hns ↦ safe_call acc hpost hfr hs hns
  have keep2 : ∀ p, x.Keep p → st2.data.dmem.get? p = x.m0.dmem.get? p := fun p hp' ↦
    (hsafe2 p (h.keep_safe hp') fun hsc ↦ h.keep_not_scratch hp' (h.sink_scratch ersp hsc)).trans (keepc p hp')
  have pushed2 : x.Pushed st2.data.dmem := pushed_of hd.pushed fun i h8 h32 ↦ by
    have hti := h.frame_toNat (i := i) (by omega)
    rw [hsafe2 _ (h.stack_safe (h.frame_stack (by omega))) fun hsc ↦ by
      have := h.sink_scratch_lt ersp hsc; omega]
    refine hsame _ fun hin ↦ ?_
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hti] at hin
    omega
  have hreg2 : ∀ r, calleeSaved r = true → reg st2.data r = reg mc r := fun r hr ↦ hsaved.1 r hr
  have hwf3 : (x.retEnv st2.data).WF :=
    Env.wf_of ⟨⟨fun i hi ↦ acc2.kept _ (h.stack_safe (h.frame_stack hi)).2.2.1, by unfold NoWrap; omega⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hm3 : Match (x.retEnv st2.data) retS st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show rspOf st2.data = x.F + BitVec.ofInt 64 8
      rw [hrsp2, ersp]; rfl, trivial⟩ trivial trivial trivial
  have ebx : reg st2.data .rbx = BitVec.ofNat 64 x.c.stop := by
    rw [hreg2 .rbx rfl, ereg .rbx (by simp), hd.rbx]
  have e14 : reg st2.data .r14 = BitVec.ofNat 64 (t + 1) := by rw [hreg2 .r14 rfl, er14]
  have hstop : x.c.stop < 2 ^ 64 := by have := h.stop_le; have := Nat.div_le_self x.held (2 ^ x.lr); have := h.fh; omega
  have hcond : (SBool.cmp .eq .W64 (.reg .rbx) (.reg .r14)).eval (x.retEnv st2.data) = decide (x.c.stop = t + 1) := by
    show CmpOp.apply .eq .W64 (reg st2.data .rbx) (reg st2.data .r14) = _
    rw [ebx, e14, ProverX64V3Clmul.Calib.eq_ofNat hstop (by have := hd.hi; omega)]
  refine walk_then hp wRet hwf3.toWFRo ⟨trivial, trivial, trivial⟩ (hpc2.trans hret) hm3
    ⟨fun st4 ⟨hm4, hc4, hpc4⟩ ↦ .done _ (.inr (.inr ?_)), fun st4 ⟨hm4, hc4, hpc4⟩ ↦ .done _ (.inr (.inl ?_)), trivial⟩
  · -- The last task: the closure's return.
    obtain ⟨hrbx, hr14', hr15', hrsp4, hrbp, hr12, hr13, hmem4⟩ := ret_ok
    have hlast : x.c.stop = t + 1 := by
      have h1 : (SBool.cmp .eq .W64 (.reg .rbx) (.reg .r14)).eval (x.retEnv st2.data) = true := hc4.1
      rw [hcond] at h1; simpa using h1
    have hd4 : st4.data.dmem = st2.data.dmem := hm4.dmem_eq hwf3 hmem4
    have hload : ∀ o v, 8 ≤ o → o + 8 ≤ 32 → KeccakF.WordAt st2.data.dmem (x.F + BitVec.ofNat 64 o) v →
        (x.retEnv st2.data).load 0 o 8 = v := fun o v _ _ hv ↦ KeccakF.load_of_wordAt hv
    refine ⟨?_, ?_, ⟨⟨_, _, by rw [hd4, hlast]; exact acc2⟩, ⟨fun r hr ↦ ?_, ?_⟩, ?_, fun p hp' ↦ by
      rw [hd4]; exact keep2 p hp'⟩⟩
    · rw [hpc4]
      show Int64.ofBitVec ((x.retEnv st2.data).load 0 32 8) = _
      refine ret_load (by rw [show (x.retEnv st2.data).base 0 = x.F from rfl, ← Ctx.Ok.F_add32]; rfl)
        (fun j hj ↦ keep2 _ (.inr (.inr (inRange_add' hj)))) fun j hj ↦ ?_
      have hr := h.rsp_lt; have hS := h.S_le
      have : scratchRet x.m0 x.S (rspOf x.m0 + BitVec.ofNat 64 j) := by
        rw [h.scratchRet_iff, toNat_add_ofNat _ _ (by omega)]; omega
      exact (h.stack_safe this).2.2.1
    · show st4.data.regs.get64 .rsp = _
      rw [hm4.regs _ _ hrsp4]
      show x.F + BitVec.ofInt 64 40 = _
      rw [← Ctx.Ok.F_add32, BitVec.add_assoc]; rfl
    · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
      · rw [hm4.regs _ _ hrbx]; exact hload 8 _ (by decide) (by decide) pushed2.1
      · rw [hm4.regs _ _ hrbp]; show reg st2.data .rbp = _
        rw [hreg2 .rbp rfl, ereg .rbp (by simp)]; exact hd.saved .rbp (by simp)
      · rw [hm4.regs _ _ hr12]; show reg st2.data .r12 = _
        rw [hreg2 .r12 rfl, ereg .r12 (by simp)]; exact hd.saved .r12 (by simp)
      · rw [hm4.regs _ _ hr13]; show reg st2.data .r13 = _
        rw [hreg2 .r13 rfl, ereg .r13 (by simp)]; exact hd.saved .r13 (by simp)
      · rw [hm4.regs _ _ hr14']; exact hload 16 _ (by decide) (by decide) pushed2.2.1
      · rw [hm4.regs _ _ hr15']; exact hload 24 _ (by decide) (by decide) pushed2.2.2
    · rw [hd4]; exact acc2.kept
    · exact hm4.df.trans hdf2
  · -- The next task's head.
    obtain ⟨hmem4, hrsp4, hkeep4⟩ := next_ok
    have hnext : x.c.stop ≠ t + 1 := by
      have h1 : (SBool.cmp .eq .W64 (.reg .rbx) (.reg .r14)).eval (x.retEnv st2.data) = false := hc4.1
      rw [hcond] at h1; simpa using h1
    have hd4 : st4.data.dmem = st2.data.dmem := hm4.dmem_eq hwf3 hmem4
    have hr : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st4.data r = reg st2.data r :=
      fun r hr ↦ hm4.regs _ _ (hkeep4 r hr)
    refine ⟨hpc4, _, _, ⟨by have := hd.lo; omega, by have := hd.hi; omega, ?_, ?_, ?_, ?_, fun r hr' ↦ ?_,
      by rw [hd4]; exact pushed2, fun p hp' ↦ by rw [hd4]; exact keep2 p hp', by rw [hd4]; exact acc2,
      hm4.df.trans hdf2⟩⟩
    · rw [hr .r14 (by simp)]; exact e14
    · rw [hr .rbx (by simp)]; exact ebx
    · rw [hr .r15 (by simp), hreg2 .r15 rfl]; exact er15
    · show st4.data.regs.get64 .rsp = _
      rw [hm4.regs _ _ hrsp4]; show x.F + BitVec.ofInt 64 8 = _; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl <;>
      · rw [hr _ (by simp), hreg2 _ rfl, ereg _ (by simp)]; exact hd.saved _ (by simp)

/-- **A task's call of the sink**, from the call through the vtable to the next task's head, the
closure's return or a stop entry. -/
theorem call_step (h : x.Ok) (hp : Placed code k) {G : BitVec 64 → Prop} {σ : RtState} {t : Nat}
    {d : MachineData} (hd : Head x G σ t d) (hR : x.ReadyE t) (hc0 : x.chunk ≠ 0) {S : SState}
    (hS : callOk S = true) {st : MachineState} (hm : Match (x.headEnv k d) S st.data)
    (hpc : Stop.Ok (x.headEnv k d) k st (.callAt (.load 7 0 8) 30)) :
    Eventually (step1 Host.exe) (Out x k t) st := by
  have hwf := h.headEnv_wf (k := k) hd.acc.kept
  obtain ⟨-, -, lw, lc, ll, -, ldata, -, -, -, lfr, llr, lent⟩ := h.head_loads (k := k) hd.keep
  simp only [callOk, Bool.and_eq_true, beq_iff_eq] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrdi, hrsi⟩, hrdx⟩, hrcx⟩, hrsp⟩, hrbx⟩, hrbp⟩, hr12⟩, hr13⟩, hr14⟩, hr15⟩, hmem⟩ := hS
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
  have hr14d : (x.headEnv k d).regs .r14 = BitVec.ofNat 64 t := hd.r14
  -- The call's registers.
  have ersi : reg mc .rsi = BitVec.ofNat 64 (x.first t) := (hm.regs _ _ hrsi).trans (by
    show BinOp.apply .add .W64 ((x.headEnv k d).load 5 0 8) (BinOp.apply .shl .W64 ((x.headEnv k d).regs .r14)
      ((Sym.un (.zext .W8) .W32 (.load 6 0 1)).eval (x.headEnv k d))) = _
    rw [lfr, eval_zext8' llr (by omega), hr14d, shl_ofNat _ hlr, add_ofNat]
    rfl)
  have erdx : reg mc .rdx = x.w + BitVec.ofNat 64 (8 * (t * (x.numNtts * 2 ^ x.lr))) := (hm.regs _ _ hrdx).trans (by
    show BinOp.apply .add .W64 ((x.headEnv k d).load 2 0 8) (BinOp.apply .shl .W64
      (BinOp.apply .mul .W64 ((x.headEnv k d).load 2 8 8) ((x.headEnv k d).regs .r14)) (BitVec.ofNat 64 3)) = _
    rw [lw, lc, hr14d, mul_ofNat, shl_ofNat _ (by decide)]
    simp only [BinOp.apply, low_W64, ext_W64]
    congr 2
    rw [← hchunk]
    ring)
  have ercx : reg mc .rcx = BitVec.ofNat 64 x.chunk := (hm.regs _ _ hrcx).trans (by
    show (if (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg .r14)))
      (.load 2 8 8)).not.eval (x.headEnv k d) then (Sym.load 2 8 8).eval (x.headEnv k d)
      else (Sym.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg .r14))).eval (x.headEnv k d)) = _
    have hsub : (Sym.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg .r14))).eval (x.headEnv k d) =
        BitVec.ofNat 64 (x.len - x.chunk * t) := by
      show BinOp.apply .sub .W64 ((x.headEnv k d).load 2 16 8)
        (BinOp.apply .mul .W64 ((x.headEnv k d).load 2 8 8) ((x.headEnv k d).regs .r14)) = _
      rw [ll, lc, hr14d, mul_ofNat, sub_ofNat (by rw [Nat.mul_comm]; omega) hlen]
    have hc : (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg .r14)))
        (.load 2 8 8)).not.eval (x.headEnv k d) = true := by
      show (!CmpOp.apply .ult .W64 ((Sym.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg .r14))).eval
        (x.headEnv k d)) ((x.headEnv k d).load 2 8 8)) = true
      have hle : x.chunk ≤ x.len - x.chunk * t := by rw [Nat.mul_comm]; omega
      rw [hsub, lc, ProverX64V3Clmul.Calib.ult_ofNat (by omega) hch]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
      exact hle
    simp only [hc, ↓reduceIte]
    exact lc)
  have ersp : rspOf mc = x.F := (hm.regs _ _ hrsp).trans (BitVec.add_zero _)
  have erdi : reg mc .rdi = x.s.data := (hm.regs _ _ hrdi).trans ldata
  have ereg' : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13], reg mc r = reg d r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hm.regs _ _ hrbx
    · exact hm.regs _ _ hrbp
    · exact hm.regs _ _ hr12
    · exact hm.regs _ _ hr13
  have er14 : reg mc .r14 = BitVec.ofNat 64 (t + 1) := (hm.regs _ _ hr14).trans (by
    show BinOp.apply .add .W64 ((x.headEnv k d).regs .r14) (BitVec.ofNat 64 1) = _
    rw [hr14d, add_ofNat])
  have er15 : reg mc .r15 = x.e := (hm.regs _ _ hr15).trans (BitVec.add_zero _)
  -- The call's block writes only the return address's slot, at the frame's base.
  have hsame : SameOutside d.dmem mc.dmem (InRange x.F 8) := fun p hp' ↦
    hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hp' (by
      rw [hmem, List.mem_singleton] at hw
      subst hw
      change x.regionsH[0]? = some (b, sz) at hb
      simp only [Ctx.regionsH, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have := h.F_nw
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
      simp only at h1 h2
      omega)
  have hkept : Kept d.dmem mc.dmem := hm.kept_ro hwf
  have hss : ∀ p, scratch x.m0 x.S p → Safe x.σ0 x.m0 x.J x.H p := fun p hp' ↦ h.stack_safe (h.scratch_ret hp')
  have hsg : ∀ p, scratch x.m0 x.S p → GotApart p 1 := fun p hp' ↦ h.stack_got (h.scratch_ret hp')
  obtain ⟨acc, hH⟩ := acc_stack hd.acc h.heapReads hss hsg (fun p hp' ↦ hsame p fun hin ↦ hp' (h.slot_scratch hin))
    hkept
  have keepc : ∀ p, x.Keep p → mc.dmem.get? p = x.m0.dmem.get? p := fun p hp' ↦
    (hsame p fun hin ↦ h.keep_not_scratch hp' (h.slot_scratch hin)).trans (hd.keep p hp')
  -- The rows.
  have hwin : x.WinEq mc.dmem x.m0.dmem := fun i hi ↦
    keepc _ (.inl ⟨winRegion x.w x.numNtts x.held, by simp [Ctx.rs], inRange_add' hi⟩)
  have hxs : x.rows (x.E t) t = x.rows x.m0.dmem t := h.rows_congr (h.E_win t) hcount
  have hks := h.ksAt_rows hwin hcount
  have hxl := length_rows (x := x) (x.E t) t
  -- The sink's invariant and the block's readiness, from the calls' effects.
  obtain ⟨hinv, hdone, hfits, hpre⟩ := h.seq.transfer _ mc.dmem (x.E t)
    (fun p hp' ↦ ⟨acc.offJ p hp', fun ⟨b, hb, hin⟩ ↦ acc.offH p hp' b hb hin⟩) acc.rel
  obtain ⟨hd0, hf0, hp0⟩ := hR.2 t (Nat.le_refl _) hd.hi
  have hJ : ∀ p, x.J p → ¬ x.σ0.own p ∧ (x.m0.dmem.get? p).isSome := fun p hp' ↦ h.j_ok hp'
  have hstk : ∀ p, scratchRet mc x.Ss p → scratchRet x.m0 x.S p := fun p hp' ↦ h.sink_stack ersp hp'
  have hrow : ∀ i < 8 * (x.rows (x.E t) t).length, InRegions x.rs (reg mc .rdx + BitVec.ofNat 64 i) :=
    fun i hi ↦ by rw [erdx]; exact h.row_rs hcount (by rw [hxl] at hi; exact hi)
  have hrowpos : 0 < 8 * (x.rows (x.E t) t).length := by
    rw [hxl]; have : 0 < 2 ^ x.lr * x.numNtts := by rw [Nat.mul_comm]; exact hcpos
    omega
  have hpc' : pc = x.s.entry := by
    have h1 : pc = Int64.ofBitVec ((x.headEnv k d).load 7 0 8) := hpc.1
    rw [h1, lent, Int64.ofBitVec_toBitVec]
  subst hpc'
  have hF := h.F_toNat; have hS := h.S_le; have hSs := h.ss; have hFn := h.F_nw; have h16 := h.rsp16
  have hstackOk : StackOk mc x.Ss := by
    refine ⟨by rw [ersp]; omega, by rw [ersp]; omega, fun i hi ↦ ?_⟩
    have hsr : scratchRet mc x.Ss (rspOf mc - BitVec.ofNat 64 x.Ss + BitVec.ofNat 64 i) := by
      rw [scratchRet_iff' (by rw [ersp]; omega) (by rw [ersp]; omega), ersp,
        toNat_add_ofNat _ _ (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
        BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    exact acc.kept _ (h.stack_safe (hstk _ hsr)).2.2.1
  have hrtpre : RtPre x.rt x.Ss σ mc :=
    ⟨hstackOk, acc.rtAt.1, acc.rtAt.2.1, fun p hp' ↦ acc.safe_not_own (h.stack_safe (hstk p hp')), acc.rtAt.2.2,
      fun l hl i hi hp' ↦ GotApart.ne (h.stack_got (hstk _ hp')) l hl i hi rfl⟩
  have hnw : NoWrap (reg mc .rdx) (8 * (x.rows (x.E t) t).length) := by rw [erdx, hxs]; exact hks.1
  have hoff : OffStack mc x.Ss (reg mc .rdx) (8 * (x.rows (x.E t) t).length) := by
    refine ⟨hnw, apart_of_ne hnw hrowpos (by omega) fun i hi j hj he ↦ ?_⟩
    have hsr : scratchRet mc x.Ss (rspOf mc - BitVec.ofNat 64 x.Ss + BitVec.ofNat 64 j) := by
      rw [scratchRet_iff' (by rw [ersp]; omega) (by rw [ersp]; omega), ersp,
        toNat_add_ofNat _ _ (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
        BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    exact h.stackJ _ (hstk _ hsr) (.inl (he ▸ hrow i hi))
  have hgot : GotApart (reg mc .rdx) (8 * (x.rows (x.E t) t).length) := fun l hl i hi hin ↦ by
    obtain ⟨e, hj⟩ := inRange_base hin
    exact GotApart.ne (h.offRt _ (.inl (.inl (hrow _ hj)))).2.1 l hl i hi (by rw [e])
  have hPre : x.j.Pre (x.first t) (x.rows (x.E t) t) mc.dmem := hpre _ _ (by rw [hxs]; exact hp0)
  have hpreS := h.sink σ x.lr (x.first t) (x.rows (x.E t) t) mc ⟨hrtpre,
    erdi, by rw [ersi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Ctx.first; omega)],
    by rw [ercx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hch, hxl, hchunk, Nat.mul_comm],
    by rw [erdx, hxs]; exact hks,
    hinv hR.1, hPre, hdone _ hd0, by rw [hxl]; exact hfits _ _ _ hf0,
    hm.df.trans hd.df, by rw [ersp]; omega,
    fun p hp' hj ↦ (h.stack_safe (hstk p hp')).1 hj,
    fun p hj ↦ ⟨(acc.j_ok hJ hj).1, (h.offRt p (.inl (.inr hj))).2.1⟩,
    by rw [hH]; exact hd.acc.heapLive, hoff,
    fun i hi ↦ acc.safe_not_own (h.rs_safe (hrow i hi)), hgot,
    fun i hi hj ↦ h.rsJ _ (hrow i hi) hj, fun i hi b hb ↦ acc.safe_not_heap (h.rs_safe (hrow i hi)) b hb,
    fun p hp' ↦ h.fresh p (acc.rtMem_back hp')⟩
  refine (hpreS.bind fun st2 hst2 ↦ ?_)
  rcases hst2 with ⟨hpc2, hrsp2, ⟨⟨σ', hrel, hpost, hfr⟩, hsaved, hdf2⟩⟩ | hstop
  · exact ret_step h hp hd ersp ereg' er14 er15 hsame keepc acc hpost hPre hrel hfr hsaved hdf2 hpc2 hrsp2
      hpc.2
  · exact .done _ (.inl hstop)

end

end ProverX64V3Clmul.Ntt.HandOver
