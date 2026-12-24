module

public import ProverX64V3Clmul.Runtime.WakeLoop
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Runtime.WakeLoop
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind
import ProverAsm.Heavy

/-!
# `grind`'s window dispatch: the wake loop (x86-64)

After the job's publication, with more than one worker, `grind`'s dispatch wakes the pool's workers
`1` to `T - 1` (`ProverStateGrind.code`, `.LBB151_26` to `.LBB151_28`):

- the setup (`wake0`, directive 280): R13 the workers' array (the `Pool`'s word at `576`, R12 the
  `Pool`), RBX `24 (T - 1)`, R14 `0`;
- worker `t + 1`'s head (`wake_head`, 290, `WHead`): R14 `24 t`; a worker parked and started goes
  to 297 (`WPark`);
- a parked started worker (`wake_park`, 297): its thread's parker word exchanged with `1` and,
  where it was `-1`, a futex wake through `syscall`'s GOT slot (`FutexWakeSpec`, on `Sw` bytes of
  stack below the return slot at `F - 8`), back at 309;
- past the last worker, `drain`'s call (`.LBB151_29`, 191, `WDone`).

`wake_run` composes them. The memory changes only at the started workers' parker words and the
futex wake's stack (`Woken`); RSP, R12, R15 and RBP are kept. This is the shared loop of
`Runtime.WakeLoop` with `syscall` called through its GOT slot, as in `Pool.FinishCall.Wake`.
-/

namespace ProverAsm.Transcript.X64Tier.Grind.Wake

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Transcript.ProverStateGrind (code)
open ProverX64V3Clmul.Runtime.WakeLoop (wakeSt slot_toNat slot_wakeSt cParked cStarted cOld)
open ProverX64V3Clmul.Trace (eval_load add_apply add_ofNat_zero add_ofInt_zero ofNat_toNat'
  load_eq_wordOf' wordOf_lt' apart_of_not_inRange apart_symm get?_of_unwritten writesIn)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)

@[expose] public section

/-- The walks' cuts: `drain`'s call (191) and the loop's blocks (280, 290, 297, 309). -/
def cuts : List Nat := [191, 280, 290, 297, 309]

/-- The setup: region 0 the `Pool` (R12). -/
def wake0S : SState := initRo [0] [640] [(.r12, .ptr 0 0)]

/-- A worker's head, R14 `24 (j - 1)`: region 0 worker `j` (R13 the workers' array). -/
def wakeS : SState := initRo [0] [24] [] [] [] [(.bin .add .W64 (.reg .r13) (.reg .r14), 0, -24)]

/-- A parked started worker: region 0 the return slot (RSP its end), region 1 worker `j`
(read-only), region 2 its thread's parker word, region 3 `syscall`'s GOT slot (read-only). -/
def parkS : SState := initRo [1, 3] [8, 24, 4, 8] [(.rsp, .ptr 0 8)] [(gotLabel "syscall", 3)] []
  [(.bin .add .W64 (.reg .r13) (.reg .r14), 1, -24), (.load 1 0 8, 2, -40)]

/-- The next counter. -/
def next : Sym := .bin .add .W64 (.lit 24) (.reg .r14)

/-- The registers the dispatch reads after the loop, at `v`: R15 the window, RBP `CLOSED`. -/
def keep : List Reg64 := [.r15, .rbp]

/-- The registers the loop keeps besides its own: the `Pool` and `keep`. -/
def loopKeep : List Reg64 := .r12 :: keep

/-- The registers the walks without a call keep. -/
def wakeKeep : List Reg64 := .rsp :: .rbx :: .r13 :: loopKeep

theorem keep_setup : ∀ r ∈ keep, r ∈ [Reg64.rsp, .r15, .rbp] := by simp [keep]
theorem keep_wake : ∀ r ∈ keep, r ∈ wakeKeep := by simp [keep, wakeKeep, loopKeep]
theorem keep_park : ∀ r ∈ keep, r ∈ Reg64.rbx :: .r13 :: loopKeep := by simp [keep, loopKeep]
theorem wake_back : ∀ r ∈ wakeKeep, r ≠ .rsp → r ∈ Reg64.rbx :: .r13 :: .r14 :: loopKeep := by
  simp [wakeKeep, loopKeep, keep]
theorem callee_saved : ∀ r ∈ Reg64.rbx :: .r13 :: .r14 :: loopKeep, calleeSaved r = true := by decide

end

set_option Elab.async false

sym_walk w0 := run code (jumpTable code) cuts 280 wake0S
sym_walk wH := run code (jumpTable code) cuts 290 wakeS
sym_walk wP := run code (jumpTable code) cuts 297 parkS
sym_walk wO := run code (jumpTable code) cuts 309 (init [])

@[expose] public section

/-! ## The walks' facts -/

/-- The workers' array in R13, RBX `24 (T - 1)`, R14 `0`. -/
theorem w0_eq : run code (jumpTable code) cuts 280 wake0S = some [⟨[], w0.S0, .at 290⟩] := by
  rw [w0]

theorem w0_S : w0.S0.reg .rbx = some (.bin .add .W64 (.lit 18446744073709551592) (.reg .rbx)) ∧
    w0.S0.reg .r13 = some (.load 0 576 8) ∧ w0.S0.reg .r14 = some (.lit 0) ∧ w0.S0.mem = [] ∧
    w0.S0.reg .r12 = some (.ptr 0 0) ∧ keepsAll w0.S0 [.rsp, .r15, .rbp] = true := by
  heavy_decide

/-- Past the last worker. -/
def cEnd : SBool := .cmp .eq .W64 (.reg .rbx) next

theorem wH_eq : run code (jumpTable code) cuts 290 wakeS = some
    [⟨[(cEnd, true), (cParked, true)], wH.S0, .at 191⟩,
     ⟨[(cEnd, false), (cParked, true)], wH.S0, .at 290⟩,
     ⟨[(cEnd, true), (cStarted, true), (cParked, false)], wH.S1, .at 191⟩,
     ⟨[(cEnd, false), (cStarted, true), (cParked, false)], wH.S1, .at 290⟩,
     ⟨[(cStarted, false), (cParked, false)], wH.S2, .at 297⟩] := by
  rw [wH]; rfl

theorem wH_S : wH.S0.reg .r14 = some next ∧ wH.S0.mem = [] ∧ keepsAll wH.S0 wakeKeep = true ∧
    wH.S1.reg .r14 = some next ∧ wH.S1.mem = [] ∧ keepsAll wH.S1 wakeKeep = true ∧
    wH.S2.mem = [] ∧ keepsAll wH.S2 (.r14 :: wakeKeep) = true := by
  heavy_decide

theorem wP_eq : run code (jumpTable code) cuts 297 parkS = some
    [⟨[(cEnd, true), (cOld, true)], wP.S0, .at 191⟩,
     ⟨[(cEnd, false), (cOld, true)], wP.S0, .at 290⟩,
     ⟨[(cOld, false)], wP.S1, .callAt (.load 3 0 8) 309⟩] := by
  rw [wP]; rfl

theorem wP_S : wP.S0.reg .rsp = some (.ptr 0 8) ∧ wP.S0.reg .r14 = some next ∧
    keepsAll wP.S0 (.rbx :: .r13 :: loopKeep) = true ∧
    wP.S1.reg .rsp = some (.ptr 0 0) ∧ wP.S1.reg .rdi = some (.lit 202) ∧
    wP.S1.reg .rdx = some (.lit 129) ∧ keepsAll wP.S1 (.rbx :: .r13 :: .r14 :: loopKeep) = true := by
  heavy_decide

/-- The exchange writes the parker word; the futex wake's call, the return slot too. -/
theorem wP_W : writesIn [2] wP.S0 = true ∧ writesIn [0, 2] wP.S1 = true := by
  heavy_decide

theorem wO_eq : run code (jumpTable code) cuts 309 (init []) = some
    [⟨[(cEnd, true)], wO.S0, .at 191⟩, ⟨[(cEnd, false)], wO.S0, .at 290⟩] := by
  rw [wO]; rfl

theorem wO_S : wO.S0.reg .r14 = some next ∧ wO.S0.mem = [] ∧ keepsAll wO.S0 wakeKeep = true := by
  heavy_decide

private theorem eq32_apply {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, NativeRustcX64.Sym.low, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  · intro h; rw [h]

/-! ## The loop's states -/

section
variable [Kraken.Labels]

/-- What the wake loop takes, its start's memory `d1`: the shared loop's (`WakeLoop.WCtx`: the futex
wake's `Sw` bytes of stack below `F - 8` and the return slot, the pool's array and parker words
mapped and off that stack, `24 T` a word), and `syscall`'s GOT slot in place, off that stack and the
parker words. -/
structure WCtx (Sw : Nat) (F p wp : BitVec 64) (T : Nat) (d1 : DataMem) : Prop where
  loop : WakeLoop.WCtx Sw F p wp T d1
  gotW : WordAt d1 (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec.toNat
  gotNw : NoWrap (gotAddr "syscall") 8
  gotSt : ∀ i < 8, ¬ wakeSt F Sw (gotAddr "syscall" + BitVec.ofNat 64 i)
  gotPark : ∀ i < 8, ¬ Parkers wp T d1 (gotAddr "syscall" + BitVec.ofNat 64 i)

end

section
variable [Host]

/-- **At the wake loop's setup** (directive 280, `.LBB151_26`): RSP `F`, R12 the `Pool` at `p`
(mapped, its workers' array `wp` at `p + 576`), RBX `24 T` with `T ≥ 2`, R15 and RBP at `v`. -/
structure WSetup (k : Nat) (F p wp : BitVec 64) (v : Reg64 → BitVec 64) (T : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 280)
  two : 2 ≤ T
  rsp : reg st.data .rsp = F
  df : st.data.df = false
  r12 : reg st.data .r12 = p
  rbx : reg st.data .rbx = BitVec.ofNat 64 (24 * T)
  keep : ∀ r ∈ keep, reg st.data r = v r
  pool : Mapped st.data.dmem p poolBytes ∧ NoWrap p poolBytes
  workers : WordAt st.data.dmem (p + BitVec.ofNat 64 576) 8 wp.toNat

/-- Worker `t + 1`'s head (directive 290, `.LBB151_27`), R14 `24 t`: memory woken from `d1`. -/
def WHead (k : Nat) (F p wp : BitVec 64) (v : Reg64 → BitVec 64) (T Sw t : Nat) (d1 : DataMem)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 290) ∧ t + 1 < T ∧ reg st.data .rsp = F ∧ st.data.df = false ∧
    reg st.data .r14 = BitVec.ofNat 64 (24 * t) ∧ reg st.data .rbx = BitVec.ofNat 64 (24 * (T - 1)) ∧
    reg st.data .r13 = wp ∧ reg st.data .r12 = p ∧ (∀ r ∈ keep, reg st.data r = v r) ∧
    Woken wp T (wakeSt F Sw) d1 st.data.dmem

/-- Worker `t + 1` parked and started (directive 297). -/
def WPark (k : Nat) (F p wp : BitVec 64) (v : Reg64 → BitVec 64) (T Sw t : Nat) (d1 : DataMem)
    (st : MachineState) : Prop :=
  WHead k F p wp v T Sw t d1 ⟨st.data, Host.addrOf (k + 290)⟩ ∧ st.pc = Host.addrOf (k + 297) ∧
    WordAt st.data.dmem (onceAddr wp (t + 1)) 4 0

/-- **The workers woken**, at `drain`'s call (directive 191, `.LBB151_29`): RSP `F`, R12 the `Pool`,
R15 and RBP at `v`; memory changed from `d1` only at the started workers' parker words and the futex
wake's stack. -/
def WDone (k : Nat) (F p wp : BitVec 64) (v : Reg64 → BitVec 64) (T Sw : Nat) (d1 : DataMem)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 191) ∧ reg st.data .rsp = F ∧ st.data.df = false ∧
    reg st.data .r12 = p ∧ (∀ r ∈ keep, reg st.data r = v r) ∧ Woken wp T (wakeSt F Sw) d1 st.data.dmem

/-! ## The loop -/

/-- **The wake loop's setup**: the workers' array, to worker 1. -/
theorem wake0 {k : Nat} (hp : Placed code k) {F p wp : BitVec 64} {v : Reg64 → BitVec 64} {T : Nat}
    {Sw : Nat} {st : MachineState} (h : WSetup k F p wp v T st) (h24 : 24 * T < 2 ^ 64) :
    Eventually (step1 Host.exe) (WHead k F p wp v T Sw 0 st.data.dmem) st := by
  let env : Env := { Env.ofMachine st.data [(p, poolBytes)] with roRegions := [0] }
  have hwf : env.WFRo := Env.wf_of_ro (env := env) ⟨h.pool, trivial⟩
    fun r r' b b' m m' hr hne h1 ↦ by
      have : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
  have hm0 : Match env wake0S st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .r12 = p + BitVec.ofInt 64 0
    rw [h.r12, add_ofInt_zero]
  obtain ⟨hbx, h13, h14, hmem, h12, hk⟩ := w0_S
  refine walk_then hp w0_eq hwf ⟨trivial, trivial⟩ h.pc hm0 ⟨?_, trivial⟩
  rintro ⟨d', pc⟩ ⟨hm', -, hpc'⟩
  have hd : d'.dmem = st.data.dmem := hm'.dmem_eq_ro hwf hmem
  have kp : ∀ r ∈ [Reg64.rsp, .r15, .rbp], reg d' r = reg st.data r :=
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk hr
  have hT := h.two
  refine .done _ ⟨hpc', by omega, (kp .rsp (by simp)).trans h.rsp, hm'.df.trans h.df,
    hm'.regs .r14 _ h14, ?_, ?_, (hm'.regs .r12 _ h12).trans (by
      show p + BitVec.ofInt 64 0 = p; rw [add_ofInt_zero]),
    fun r hr ↦ (kp r (keep_setup r hr)).trans (h.keep r hr),
    by rw [hd]; exact Woken.refl _ _ _ _⟩
  · refine (hm'.regs .rbx _ hbx).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (reg st.data .rbx) = _
    rw [h.rbx, add_apply]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · refine (hm'.regs .r13 _ h13).trans ?_
    show env.load 0 576 8 = wp
    rw [eval_load (v := wp.toNat) h.workers, ofNat_toNat']

/-- **Worker `t + 1`'s head**: not parked or not started, to the next worker or past the last;
parked and started, to its wake. -/
theorem wake_head {k : Nat} (hp : Placed code k) {Sw : Nat} {F p wp : BitVec 64}
    {v : Reg64 → BitVec 64} {T t : Nat} {d1 : DataMem} (hc : WCtx Sw F p wp T d1) {st : MachineState}
    (h : WHead k F p wp v T Sw t d1 st) :
    Eventually (step1 Host.exe) (fun st' ↦ WHead k F p wp v T Sw (t + 1) d1 st' ∨
      WPark k F p wp v T Sw t d1 st' ∨ WDone k F p wp v T Sw d1 st') st := by
  obtain ⟨hpc, ht, hrsp, hdf, hctr, hlim, hwp, hp12, hkeep, hwk⟩ := h
  have hst : ∀ q, wakeSt F Sw q → ¬ InRange wp (workerBytes * T) q := fun q hq hin ↦
    hc.loop.arrSt q hin hq
  have harr := hwk.array hc.loop.wake hst
  have hbm : Mapped st.data.dmem (wAddr wp (t + 1)) 24 := fun i hi ↦ by
    rw [harr _ (wAddr_inRange ht hi), wAddr, add_ofNat_add_ofNat]
    exact hc.loop.arrMapped (workerBytes * (t + 1) + i) (by
      have : workerBytes * (t + 1 + 1) ≤ workerBytes * T := Nat.mul_le_mul_left _ ht
      rw [Nat.mul_succ] at this; unfold workerBytes at *; omega)
  let env : Env := { Env.ofMachine st.data [(wAddr wp (t + 1), 24)] with roRegions := [0] }
  have hwf : env.WFRo := Env.wf_of_ro (env := env) ⟨⟨hbm, wAddr_noWrap ht hc.loop.wake.array⟩, trivial⟩
    fun r r' b b' m m' hr hne h1 ↦ by
      have : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
  have hm0 : Match env wakeS st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    show BinOp.apply .add .W64 (reg st.data .r13) (reg st.data .r14) =
      wAddr wp (t + 1) + BitVec.ofInt 64 (-24)
    rw [hwp, hctr, add_apply, wAddr_alias]
  have c_end : cEnd.eval env = decide (t + 2 = T) := end_eval hc.loop.t24 ht hlim hctr
  obtain ⟨hca, hma, hka, hcb, hmb, hkb, hmc, hkc⟩ := wH_S
  have kp : ∀ {S' : SState} {d : MachineData}, Match env S' d → keepsAll S' wakeKeep = true →
      ∀ r ∈ wakeKeep, reg d r = reg st.data r :=
    fun hm hk r hr ↦ reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hk hr
  have done : ∀ {S' : SState} {d : MachineState}, Match env S' d.data → S'.mem = [] →
      keepsAll S' wakeKeep = true → d.pc = Host.addrOf (k + 191) → WDone k F p wp v T Sw d1 d :=
    fun hm hmem hk hpc' ↦ ⟨hpc', (kp hm hk .rsp (by simp [wakeKeep, loopKeep])).trans hrsp, hm.df.trans hdf,
      (kp hm hk .r12 (by simp [wakeKeep, loopKeep])).trans hp12,
      fun r hr ↦ (kp hm hk r (keep_wake r hr)).trans (hkeep r hr),
      by rw [hm.dmem_eq_ro hwf hmem]; exact hwk⟩
  have next' : ∀ {S' : SState} {d : MachineState}, Match env S' d.data → S'.mem = [] →
      keepsAll S' wakeKeep = true → S'.reg .r14 = some next →
      d.pc = Host.addrOf (k + 290) → t + 2 ≠ T → WHead k F p wp v T Sw (t + 1) d1 d :=
    fun hm hmem hk hn hpc' hne ↦ ⟨hpc', by omega, (kp hm hk .rsp (by simp [wakeKeep, loopKeep])).trans hrsp,
      hm.df.trans hdf, (hm.regs .r14 _ hn).trans (cnt_next hctr),
      (kp hm hk .rbx (by simp [wakeKeep, loopKeep])).trans hlim, (kp hm hk .r13 (by simp [wakeKeep, loopKeep])).trans hwp,
      (kp hm hk .r12 (by simp [wakeKeep, loopKeep])).trans hp12,
      fun r hr ↦ (kp hm hk r (keep_wake r hr)).trans (hkeep r hr),
      by rw [hm.dmem_eq_ro hwf hmem]; exact hwk⟩
  refine walk_then hp wH_eq hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc hm0
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨hm', -, hpc'⟩
    exact .done _ (.inr (.inr (done hm' hma hka hpc')))
  · rintro st' ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_end] at hc1
    exact .done _ (.inl (next' hm' hma hka hca hpc' (of_decide_eq_false hc1)))
  · rintro st' ⟨hm', -, hpc'⟩
    exact .done _ (.inr (.inr (done hm' hmb hkb hpc')))
  · rintro st' ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_end] at hc1
    exact .done _ (.inl (next' hm' hmb hkb hcb hpc' (of_decide_eq_false hc1)))
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    have hd : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf hmc
    -- The worker's `Once` word is `0`.
    set w := wordOf st.data.dmem (wAddr wp (t + 1) + BitVec.ofNat 64 8) 4 with hw
    have hw32 : w < 2 ^ 32 := wordOf_lt' _ _ 4
    have hL : env.load 0 8 4 = BitVec.ofNat 64 w := load_eq_wordOf' env 0 8 4
    have hc1' : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 0 8 4) (env.load 0 8 4))
        (BitVec.ofNat 64 0)) = false := hc1
    rw [hL, and32_self_apply hw32, eq32_apply hw32 (by decide)] at hc1'
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc1'
    have honce : WordAt st.data.dmem (onceAddr wp (t + 1)) 4 0 := by
      have e : onceAddr wp (t + 1) = wAddr wp (t + 1) + BitVec.ofNat 64 8 := by
        rw [wAddr, add_ofNat_add_ofNat]; rfl
      rw [e]
      exact ⟨fun i hi ↦ by rw [add_ofNat_add_ofNat]; exact hbm _ (by omega), hc1'⟩
    have kc : ∀ r ∈ Reg64.r14 :: wakeKeep, reg d r = reg st.data r :=
      fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkc hr
    refine .done _ (.inr (.inl ⟨⟨rfl, ht, (kc .rsp (by simp [wakeKeep, loopKeep])).trans hrsp, hm'.df.trans hdf,
      (kc .r14 (by simp)).trans hctr, (kc .rbx (by simp [wakeKeep, loopKeep])).trans hlim,
      (kc .r13 (by simp [wakeKeep, loopKeep])).trans hwp, (kc .r12 (by simp [wakeKeep, loopKeep])).trans hp12,
      fun r hr ↦ (kc r (List.mem_cons_of_mem _ (keep_wake r hr))).trans (hkeep r hr),
      by rw [hd]; exact hwk⟩, hpc', by rw [hd]; exact honce⟩))

/-- **A parked started worker's wake**: its parker word exchanged with `1` and, where it was `-1`, a
futex wake through `syscall`'s GOT slot (`FutexWakeSpec`); to the next worker or past the last. -/
theorem wake_park {k : Nat} (hp : Placed code k) {Sw : Nat} {F p wp : BitVec 64}
    {v : Reg64 → BitVec 64} {T t : Nat} {d1 : DataMem} (hc : WCtx Sw F p wp T d1)
    (hwake : FutexWakeSpec Sw) {st : MachineState} (h : WPark k F p wp v T Sw t d1 st) :
    Eventually (step1 Host.exe) (fun st' ↦ WHead k F p wp v T Sw (t + 1) d1 st' ∨
      WDone k F p wp v T Sw d1 st') st := by
  obtain ⟨⟨-, ht, hrsp, hdf, hctr, hlim, hwp, hp12, hkeep, hwk⟩, hpc, honce⟩ := h
  have hlow := hc.loop.low
  have hF8 : 8 ≤ F.toNat := by omega
  have hst : ∀ q, wakeSt F Sw q → ¬ InRange wp (workerBytes * T) q := fun q hq hin ↦
    hc.loop.arrSt q hin hq
  have harr := hwk.array hc.loop.wake hst
  have honce1 : WordAt d1 (onceAddr wp (t + 1)) 4 0 := once_congr ht (fun q hq ↦ (harr q hq).symm) honce
  have hpk : parkerOf st.data.dmem wp (t + 1) = parkerOf d1 wp (t + 1) := parkerOf_congr ht harr
  obtain ⟨hpkNw, hpkA⟩ := hc.loop.wake.parker (t + 1) ht honce1
  have hpkSt := hc.loop.parkSt (t + 1) ht honce1
  have hpkMap := hc.loop.parkMapped (t + 1) ht honce1
  rw [← hpk] at hpkNw hpkA hpkSt hpkMap
  set pk := parkerOf st.data.dmem wp (t + 1) with hpkdef
  -- `syscall`'s GOT slot, as at the loop's start.
  have hgot : WordAt st.data.dmem (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec.toNat :=
    hc.gotW.of_agree fun i hi ↦ hwk.2 _ fun h ↦ h.elim (hc.gotPark i hi) (hc.gotSt i hi)
  have hbm : Mapped st.data.dmem (wAddr wp (t + 1)) 24 := fun i hi ↦ by
    rw [harr _ (wAddr_inRange ht hi), wAddr, add_ofNat_add_ofNat]
    exact hc.loop.arrMapped (workerBytes * (t + 1) + i) (by
      have : workerBytes * (t + 1 + 1) ≤ workerBytes * T := Nat.mul_le_mul_left _ ht
      rw [Nat.mul_succ] at this; unfold workerBytes at *; omega)
  have hslot : ∀ q, InRange (F - 8#64) 8 q → wakeSt F Sw q := fun q hq ↦ slot_wakeSt hlow hq
  have hslotNw : NoWrap (F - 8#64) 8 := by unfold NoWrap; rw [slot_toNat hF8]; have := F.isLt; omega
  let env : Env := { Env.ofMachine st.data [(F - 8#64, 8), (wAddr wp (t + 1), 24), (pk, 4),
    (gotAddr "syscall", 8)] (fun _ ↦ 0) (Host.addrOf (k + 309)).toBitVec with roRegions := [1, 3] }
  have h01 : Apart (F - 8#64) 8 (wAddr wp (t + 1)) 24 :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
      hc.loop.arrSt _ (wAddr_inRange ht hi) (hslot _ hin)
  have h02 : Apart (F - 8#64) 8 pk 4 :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ hpkSt i hi (hslot _ hin)
  have h03 : Apart (F - 8#64) 8 (gotAddr "syscall") 8 :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ hc.gotSt i hi (hslot _ hin)
  have h21 : Apart pk 4 (wAddr wp (t + 1)) 24 :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ by
      have := (hpkA ((wAddr wp (t + 1) + BitVec.ofNat 64 i) - pk).toNat hin).2
      rw [addr_of_sub'] at this
      exact this (wAddr_inRange ht hi)
  have h23 : Apart pk 4 (gotAddr "syscall") 8 :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
      hc.gotPark i hi ⟨t + 1, ht, honce1, by rw [← hpk]; exact hin⟩
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env)
      ⟨⟨fun i hi ↦ hwk.1 _ (hc.loop.stMapped _ (hslot _ (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))), hslotNw⟩,
      ⟨hbm, wAddr_noWrap ht hc.loop.wake.array⟩, ⟨fun i hi ↦ hwk.1 _ (hpkMap i hi), hpkNw⟩,
      ⟨hgot.1, hc.gotNw⟩, trivial⟩ ?_
    intro r r' b b' m m' hr hne h1 h2
    have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    have hr4' : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
    have hr02 : r = 0 ∨ r = 2 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr02 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl <;> cases h2
      · exact h01
      · exact h02
      · exact h03
    · rcases (show r' = 0 ∨ r' = 1 ∨ r' = 3 by omega) with rfl | rfl | rfl <;> cases h2
      · exact apart_symm h02
      · exact h21
      · exact h23
  have hm0 : Match env parkS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial
      ⟨?_, ?_, trivial⟩
    · show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp]
      exact (BitVec.sub_add_cancel F 8#64).symm
    · show BinOp.apply .add .W64 (reg st.data .r13) (reg st.data .r14) =
        wAddr wp (t + 1) + BitVec.ofInt 64 (-24)
      rw [hwp, hctr, add_apply, wAddr_alias]
    · show env.load 1 0 8 = pk + BitVec.ofInt 64 (-40)
      rw [load_eq_wordOf']
      show BitVec.ofNat 64 (wordOf st.data.dmem (wAddr wp (t + 1) + BitVec.ofNat 64 0) 8) =
        parkerOf st.data.dmem wp (t + 1) + BitVec.ofInt 64 (-40)
      rw [add_ofNat_zero]
      unfold parkerOf
      rw [BitVec.add_assoc, show BitVec.ofNat 64 threadParker + BitVec.ofInt 64 (-40) = 0#64 by decide,
        BitVec.add_zero]
  have c_end : cEnd.eval env = decide (t + 2 = T) := end_eval hc.loop.t24 ht hlim hctr
  obtain ⟨hs0, hn0, hk0, hs1, hdi1, hdx1, hk1⟩ := wP_S
  obtain ⟨hw0, hw1⟩ := wP_W
  have hrsp8 : F - 8#64 + BitVec.ofInt 64 8 = F := BitVec.sub_add_cancel F 8#64
  have keep0 : ∀ {d : MachineData}, Match env wP.S0 d → ∀ r ∈ Reg64.rbx :: .r13 :: loopKeep,
      reg d r = reg st.data r :=
    fun hm r hr ↦ reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hk0 hr
  -- The exchange: the parker word written, nothing else.
  have xchg : ∀ {d : MachineData}, Match env wP.S0 d → Woken wp T (wakeSt F Sw) d1 d.dmem := fun hm ↦
    Woken.step hwk hc.loop.wake hst ht honce (hm.kept_ro hwf) fun q hq ↦
      get?_of_unwritten hm hwf hw0 fun r hr b sz hb hin ↦ by
        rw [List.mem_singleton] at hr; subst hr; cases hb; exact hq (.inl hin)
  refine walk_then hp wP_eq hwf ⟨trivial, trivial, rfl, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
    exact .done _ (.inr ⟨hpc', (hm'.regs .rsp _ hs0).trans hrsp8, hm'.df.trans hdf,
      (keep0 hm' .r12 (by simp [loopKeep, keep])).trans hp12,
      fun r hr ↦ (keep0 hm' r (keep_park r hr)).trans (hkeep r hr), xchg hm'⟩)
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_end] at hc1
    have := of_decide_eq_false hc1
    exact .done _ (.inl ⟨hpc', by omega, (hm'.regs .rsp _ hs0).trans hrsp8, hm'.df.trans hdf,
      (hm'.regs .r14 _ hn0).trans (cnt_next hctr), (keep0 hm' .rbx (by simp)).trans hlim,
      (keep0 hm' .r13 (by simp)).trans hwp, (keep0 hm' .r12 (by simp [loopKeep, keep])).trans hp12,
      fun r hr ↦ (keep0 hm' r (keep_park r hr)).trans (hkeep r hr), xchg hm'⟩)
  · -- The futex wake.
    rintro ⟨dm, pcm⟩ ⟨hm', -, hpc'⟩
    have hwm : Woken wp T (wakeSt F Sw) d1 dm.dmem :=
      Woken.step hwk hc.loop.wake hst ht honce (hm'.kept_ro hwf) fun q hq ↦
        get?_of_unwritten hm' hwf hw1 fun r hr b sz hb hin ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> cases hb
          · exact hq (.inr (hslot _ hin))
          · exact hq (.inl hin)
    have hrspm : rspOf dm = F - 8#64 := (hm'.regs .rsp (.ptr 0 0) hs1).trans (add_ofInt_zero _)
    have hsys : Int64.ofBitVec ((Sym.load 3 0 8).eval env) = Kraken.label! "syscall" := by
      show Int64.ofBitVec (env.load 3 0 8) = _
      rw [eval_load (v := (Kraken.label! "syscall").toBitVec.toNat)
        (by show WordAt st.data.dmem (gotAddr "syscall" + BitVec.ofNat 64 0) 8 _
            rw [add_ofNat_zero]; exact hgot), ofNat_toNat']
      rfl
    have hstk : StackOk dm Sw := by
      refine ⟨by rw [hrspm, slot_toNat hF8]; omega, by rw [hrspm, slot_toNat hF8]; have := F.isLt; omega,
        fun i hi ↦ ?_⟩
      rw [hrspm]
      exact hwm.1 _ (hc.loop.stMapped _ (ProverX64V3Clmul.Runtime.inRange_add (by omega) hi))
    have hrdi : (reg dm .rdi).toNat = 202 := by rw [show reg dm .rdi = _ from hm'.regs .rdi _ hdi1]; rfl
    have hrdx : (reg dm .rdx).toNat = 129 := by rw [show reg dm .rdx = _ from hm'.regs .rdx _ hdx1]; rfl
    refine callAt_leaf (env := env) hpc' (l := "syscall") hsys hwake
      ⟨⟨hstk, hrdi, .inr hrdx⟩, hm'.df.trans hdf⟩ fun st2 hpc2 hrsp2 hq ↦ ?_
    obtain ⟨⟨hso, hsv⟩, hdf2⟩ := hq
    have hw2 : Woken wp T (wakeSt F Sw) d1 st2.data.dmem := hwm.of_st hsv.2 fun q hq' ↦ hso q fun hs ↦ hq' (by
      unfold scratch at hs
      rw [hrspm] at hs
      unfold wakeSt InRange at *
      omega)
    have hk : ∀ r ∈ Reg64.rbx :: .r13 :: .r14 :: loopKeep, reg st2.data r = reg st.data r := fun r hr ↦
      (hsv.1 r (callee_saved r hr)).trans
        (reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk1 hr)
    have hrsp2' : reg st2.data .rsp = F := by
      show rspOf st2.data = F
      rw [hrsp2, hrspm, BitVec.sub_add_cancel]
    let env2 : Env := Env.ofMachine st2.data []
    have hctr2 : reg st2.data .r14 = BitVec.ofNat 64 (24 * t) := (hk .r14 (by simp)).trans hctr
    have hlim2 : reg st2.data .rbx = BitVec.ofNat 64 (24 * (T - 1)) := (hk .rbx (by simp)).trans hlim
    have c_end2 : cEnd.eval env2 = decide (t + 2 = T) := end_eval hc.loop.t24 ht hlim2 hctr2
    obtain ⟨hno, hmo, hko⟩ := wO_S
    have hwf2 := (Env.wf_nil st2.data).toWFRo
    have k3 : ∀ {d3 : MachineData}, Match env2 wO.S0 d3 → ∀ r ∈ wakeKeep, reg d3 r = reg st.data r :=
      fun hm3 r hr ↦ (reg_of_keepsAll (fun r v h ↦ hm3.regs r v h) hko hr).trans
        (if h : r = .rsp then by subst h; exact hrsp2'.trans hrsp.symm
         else hk r (wake_back r hr h))
    refine walk_then hp wO_eq hwf2 ⟨trivial, trivial, trivial⟩ hpc2 (match_nil st2.data)
      ⟨?_, ?_, trivial⟩
    · rintro ⟨d3, pc3⟩ ⟨hm3, -, hpc3⟩
      exact .done _ (.inr ⟨hpc3, (k3 hm3 .rsp (by simp [wakeKeep, loopKeep])).trans hrsp, hm3.df.trans hdf2,
        (k3 hm3 .r12 (by simp [wakeKeep, loopKeep])).trans hp12,
        fun r hr ↦ (k3 hm3 r (keep_wake r hr)).trans (hkeep r hr),
        by rw [hm3.dmem_eq_ro hwf2 hmo]; exact hw2⟩)
    · rintro ⟨d3, pc3⟩ ⟨hm3, ⟨hc1, -⟩, hpc3⟩
      rw [c_end2] at hc1
      have := of_decide_eq_false hc1
      exact .done _ (.inl ⟨hpc3, by omega, (k3 hm3 .rsp (by simp [wakeKeep, loopKeep])).trans hrsp,
        hm3.df.trans hdf2, (hm3.regs .r14 _ hno).trans (cnt_next hctr2),
        (k3 hm3 .rbx (by simp [wakeKeep, loopKeep])).trans hlim, (k3 hm3 .r13 (by simp [wakeKeep, loopKeep])).trans hwp,
        (k3 hm3 .r12 (by simp [wakeKeep, loopKeep])).trans hp12,
        fun r hr ↦ (k3 hm3 r (keep_wake r hr)).trans (hkeep r hr),
        by rw [hm3.dmem_eq_ro hwf2 hmo]; exact hw2⟩)

/-- **The wake loop**, from worker `t + 1`: past the last worker, at `drain`'s call. -/
theorem wake_loop {k : Nat} (hp : Placed code k) {Sw : Nat} {F p wp : BitVec 64}
    {v : Reg64 → BitVec 64} {T : Nat} {d1 : DataMem} (hc : WCtx Sw F p wp T d1)
    (hwake : FutexWakeSpec Sw) :
    ∀ m t, T - t = m → ∀ st, WHead k F p wp v T Sw t d1 st →
      Eventually (step1 Host.exe) (WDone k F p wp v T Sw d1) st := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t hm st h
    have ht := h.2.1
    refine Eventually.bind (wake_head hp hc h) fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1 | h1
    · exact ih _ (by omega) (t + 1) rfl st1 h1
    · refine Eventually.bind (wake_park hp hc hwake h1) fun st2 h2 ↦ ?_
      rcases h2 with h2 | h2
      · exact ih _ (by omega) (t + 1) rfl st2 h2
      · exact .done _ h2
    · exact .done _ h1

/-- **`grind`'s wake loop**: from its setup (directive 280), with the memory there `d1 = st.data.dmem`,
the machine reaches `drain`'s call (directive 191) with the workers woken. -/
theorem wake_run {k : Nat} (hp : Placed code k) {Sw : Nat} {F p wp : BitVec 64}
    {v : Reg64 → BitVec 64} {T : Nat} {st : MachineState} (h : WSetup k F p wp v T st)
    (hc : WCtx Sw F p wp T st.data.dmem) (hwake : FutexWakeSpec Sw) :
    Eventually (step1 Host.exe) (WDone k F p wp v T Sw st.data.dmem) st :=
  Eventually.bind (wake0 hp h hc.loop.t24) fun st1 h1 ↦ wake_loop hp hc hwake _ 0 rfl st1 h1

end

end

#guard_axioms wake_run
#guard_axioms wake_loop

end ProverAsm.Transcript.X64Tier.Grind.Wake
