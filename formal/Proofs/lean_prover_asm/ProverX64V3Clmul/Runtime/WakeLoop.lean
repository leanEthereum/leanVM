module

public import ProverX64V3Clmul.Runtime.Publish
public import ProverX64V3Clmul.Pool.GPowers.Fill
public import Elf.X64.Sym.Walk

/-!
# A dispatch's wake loop, for any function's code and registers (x86-64)

After a job's publication, the dispatching thread wakes the pool's workers `1` to `T - 1`: at worker
`t + 1`'s head (`WakeCode.head`, `WHead`) the counter register `ctr` is `24 t`, the limit `lim`
`24 (T - 1)`, `wp` the workers' array, `sys` `syscall`'s address. A worker parked and started
(`WakeCode.park`, `WPark`) has its thread's parker word exchanged with `1` and, where it was `-1`, a
futex wake through `sys` (`FutexWakeSpec`, on `Sw` bytes of stack below the return slot at
`F - 8`). Past the last worker, at `WakeCode.done` (`WDone`).

`WakeRegs` names the registers, `WakeCode` holds what the proofs use of one function's walks from
the head, the parked worker and the futex wake's return. The memory changes only at the started
workers' parker words and the futex wake's stack (`Woken`); the registers `keep` are kept.
-/

namespace ProverX64V3Clmul.Runtime.WakeLoop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Trace (eval_load add_apply add_ofNat_zero add_ofInt_zero ofNat_toNat'
  load_eq_wordOf' wordOf_lt' apart_of_not_inRange apart_symm get?_of_unwritten writesIn)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)

@[expose] public section

/-- **A wake loop's registers**: the counter (`24 t` at worker `t + 1`), the limit (`24 (T - 1)`),
the workers' array, `syscall`'s address, and the other registers the loop keeps. -/
structure WakeRegs where
  ctr : Reg64
  lim : Reg64
  wp : Reg64
  sys : Reg64
  keep : List Reg64

namespace WakeRegs

variable (R : WakeRegs)

/-- The registers every walk of the loop keeps. -/
def loopRegs : List Reg64 := R.lim :: R.wp :: R.sys :: R.keep

/-- A worker's head, the counter `24 (j - 1)`: region 0 worker `j` (`wp` plus the counter, less
`24`). -/
def wakeS : SState := initRo [0] [24] [] [] [] [(.bin .add .W64 (.reg R.wp) (.reg R.ctr), 0, -24)]

/-- A parked started worker: region 0 the return slot (RSP its end), region 1 worker `j`
(read-only), region 2 its thread's parker word. -/
def parkS : SState := initRo [1] [8, 24, 4] [(.rsp, .ptr 0 8)] [] []
  [(.bin .add .W64 (.reg R.wp) (.reg R.ctr), 1, -24), (.load 1 0 8, 2, -40)]

/-- The next counter. -/
def next : Sym := .bin .add .W64 (.lit 24) (.reg R.ctr)

/-- Past the last worker. -/
def cEnd : SBool := .cmp .eq .W64 (.reg R.lim) R.next

end WakeRegs

/-- Worker `j` not parked (region 0 the worker). -/
def cParked : SBool :=
  .cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 0 16 1)) (.un (.zext .W8) .W32 (.load 0 16 1)))
    (.lit 0)

/-- Worker `j` not started. -/
def cStarted : SBool := (SBool.cmp .eq .W32 (.bin .and .W32 (.load 0 8 4) (.load 0 8 4)) (.lit 0)).not

/-- The parker word was not `-1`: no futex wake (region 2 the word). -/
def cOld : SBool := (SBool.cmp .eq .W32 (.load 2 0 4) (.lit 18446744073709551615)).not

/-- **A function's wake loop**, its registers `R`: a worker's head (`head`), a parked started worker
(`park`), after the futex wake (`back`), past the last worker (`done`), with the walks' facts. -/
structure WakeCode (code : List Directive) (R : WakeRegs) where
  jt : List (Nat × Nat)
  cuts : List Nat
  head : Nat
  park : Nat
  back : Nat
  done : Nat
  h0 : SState
  h1 : SState
  h2 : SState
  wH_eq : run code jt cuts head R.wakeS = some
    [⟨[(R.cEnd, true), (cParked, true)], h0, .at done⟩,
     ⟨[(R.cEnd, false), (cParked, true)], h0, .at head⟩,
     ⟨[(R.cEnd, true), (cStarted, true), (cParked, false)], h1, .at done⟩,
     ⟨[(R.cEnd, false), (cStarted, true), (cParked, false)], h1, .at head⟩,
     ⟨[(cStarted, false), (cParked, false)], h2, .at park⟩]
  h0_S : h0.reg R.ctr = some R.next ∧ h0.mem = [] ∧ keepsAll h0 (.rsp :: R.loopRegs) = true
  h1_S : h1.reg R.ctr = some R.next ∧ h1.mem = [] ∧ keepsAll h1 (.rsp :: R.loopRegs) = true
  h2_S : h2.mem = [] ∧ keepsAll h2 (.rsp :: R.ctr :: R.loopRegs) = true
  p0 : SState
  p1 : SState
  wP_eq : run code jt cuts park R.parkS = some
    [⟨[(R.cEnd, true), (cOld, true)], p0, .at done⟩,
     ⟨[(R.cEnd, false), (cOld, true)], p0, .at head⟩,
     ⟨[(cOld, false)], p1, .callAt (.reg R.sys) back⟩]
  p0_S : p0.reg .rsp = some (.ptr 0 8) ∧ p0.reg R.ctr = some R.next ∧ keepsAll p0 R.loopRegs = true ∧
    writesIn [2] p0 = true
  p1_S : p1.reg .rsp = some (.ptr 0 0) ∧ p1.reg .rdi = some (.lit 202) ∧ p1.reg .rdx = some (.lit 129) ∧
    keepsAll p1 (R.ctr :: R.loopRegs) = true ∧ writesIn [0, 2] p1 = true
  o0 : SState
  wO_eq : run code jt cuts back (init []) = some
    [⟨[(R.cEnd, true)], o0, .at done⟩, ⟨[(R.cEnd, false)], o0, .at head⟩]
  o0_S : o0.reg R.ctr = some R.next ∧ o0.mem = [] ∧ keepsAll o0 (.rsp :: R.loopRegs) = true
  /-- The futex wake keeps them. -/
  saved : ∀ r ∈ R.ctr :: R.loopRegs, calleeSaved r = true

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

/-! ## The futex wake's stack -/

/-- The futex wake's stack: `Sw` bytes below the return slot at `F - 8`, and the slot. -/
def wakeSt (F : BitVec 64) (Sw : Nat) : BitVec 64 → Prop :=
  InRange (F - 8#64 - BitVec.ofNat 64 Sw) (Sw + 8)

theorem wakeSt_toNat {F : BitVec 64} {Sw : Nat} (h : 8 + Sw ≤ F.toNat) :
    (F - 8#64 - BitVec.ofNat 64 Sw).toNat = F.toNat - 8 - Sw := by
  have := F.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show Sw < 2 ^ 64 by omega)]
  omega

theorem slot_toNat {F : BitVec 64} (h : 8 ≤ F.toNat) : (F - 8#64).toNat = F.toNat - 8 := by
  rw [BitVec.toNat_sub]
  have := F.isLt
  simp only [BitVec.toNat_ofNat]
  omega

/-- The return slot is the futex wake's stack. -/
theorem slot_wakeSt {F q : BitVec 64} {Sw : Nat} (h : 8 + Sw ≤ F.toNat) (hq : InRange (F - 8#64) 8 q) :
    wakeSt F Sw q := by
  have e := wakeSt_toNat h
  have e8 := slot_toNat (F := F) (by omega)
  rw [Runtime.inRange_iff (by have := F.isLt; omega), e8] at hq
  unfold wakeSt
  rw [Runtime.inRange_iff (by have := F.isLt; omega), e]
  omega

/-! ## The loop's states -/

section
variable [Kraken.Labels]

/-- What the wake loop takes, its start's memory `d1`: the futex wake's stack below `F - 8` mapped;
the pool's array and parker words (`WakeOk`) mapped and apart from the stack; `24 T` a word. -/
structure WCtx (Sw : Nat) (F p wp : BitVec 64) (T : Nat) (d1 : DataMem) : Prop where
  low : 8 + Sw ≤ F.toNat
  wake : WakeOk p wp T d1
  arrMapped : Mapped d1 wp (workerBytes * T)
  stMapped : ∀ q, wakeSt F Sw q → (d1.get? q).isSome
  arrSt : ∀ q, InRange wp (workerBytes * T) q → ¬ wakeSt F Sw q
  parkSt : ∀ i < T, WordAt d1 (onceAddr wp i) 4 0 → ∀ j < 4,
    ¬ wakeSt F Sw (parkerOf d1 wp i + BitVec.ofNat 64 j)
  parkMapped : ∀ i < T, WordAt d1 (onceAddr wp i) 4 0 → Mapped d1 (parkerOf d1 wp i) 4
  t24 : 24 * T < 2 ^ 64

end

section
variable [Host] {code : List Directive} {R : WakeRegs}

/-- Worker `t + 1`'s head, the counter `24 t`: memory woken from `d1`, the registers `keep` at `v`. -/
def WHead (k : Nat) (W : WakeCode code R) (F wp : BitVec 64) (v : Reg64 → BitVec 64) (T Sw t : Nat)
    (d1 : DataMem) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + W.head) ∧ t + 1 < T ∧ reg st.data .rsp = F ∧ st.data.df = false ∧
    reg st.data R.ctr = BitVec.ofNat 64 (24 * t) ∧ reg st.data R.lim = BitVec.ofNat 64 (24 * (T - 1)) ∧
    reg st.data R.wp = wp ∧ reg st.data R.sys = (Kraken.label! "syscall").toBitVec ∧
    (∀ r ∈ R.keep, reg st.data r = v r) ∧ Woken wp T (wakeSt F Sw) d1 st.data.dmem

/-- Worker `t + 1` parked and started. -/
def WPark (k : Nat) (W : WakeCode code R) (F wp : BitVec 64) (v : Reg64 → BitVec 64) (T Sw t : Nat)
    (d1 : DataMem) (st : MachineState) : Prop :=
  WHead k W F wp v T Sw t d1 ⟨st.data, Host.addrOf (k + W.head)⟩ ∧ st.pc = Host.addrOf (k + W.park) ∧
    WordAt st.data.dmem (onceAddr wp (t + 1)) 4 0

/-- The workers woken, at `W.done`. -/
def WDone (k : Nat) (W : WakeCode code R) (F wp : BitVec 64) (v : Reg64 → BitVec 64) (T Sw : Nat)
    (d1 : DataMem) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + W.done) ∧ reg st.data .rsp = F ∧ st.data.df = false ∧
    (∀ r ∈ R.keep, reg st.data r = v r) ∧ Woken wp T (wakeSt F Sw) d1 st.data.dmem

/-- A walk's state that keeps `.rsp :: R.loopRegs` and writes nothing: past the last worker. -/
private theorem done_of {k : Nat} {W : WakeCode code R} {F wp : BitVec 64} {v : Reg64 → BitVec 64}
    {T Sw : Nat} {d1 : DataMem} {env : Env} {S' : SState} {st' : MachineState}
    (hm : Match env S' st'.data) (hk : keepsAll S' (.rsp :: R.loopRegs) = true)
    (hpc : st'.pc = Host.addrOf (k + W.done)) (hrsp : env.regs .rsp = F) (hdf : st'.data.df = false)
    (hkeep : ∀ r ∈ R.keep, env.regs r = v r) (hw : Woken wp T (wakeSt F Sw) d1 st'.data.dmem) :
    WDone k W F wp v T Sw d1 st' :=
  ⟨hpc, (reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hk (by simp)).trans hrsp, hdf,
    fun r hr ↦ (reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hk
      (by simp [WakeRegs.loopRegs, hr])).trans (hkeep r hr), hw⟩

/-- **Worker `t + 1`'s head**: not parked or not started, to the next worker or past the last;
parked and started, to its wake. -/
theorem wake_head {k : Nat} (hp : Placed code k) (W : WakeCode code R) {Sw : Nat} {F p wp : BitVec 64}
    {v : Reg64 → BitVec 64} {T t : Nat} {d1 : DataMem} (hc : WCtx Sw F p wp T d1) {st : MachineState}
    (h : WHead k W F wp v T Sw t d1 st) :
    Eventually (step1 Host.exe) (fun st' ↦ WHead k W F wp v T Sw (t + 1) d1 st' ∨
      WPark k W F wp v T Sw t d1 st' ∨ WDone k W F wp v T Sw d1 st') st := by
  obtain ⟨hpc, ht, hrsp, hdf, hctr, hlim, hwp, hsys, hkeep, hwk⟩ := h
  have hst : ∀ q, wakeSt F Sw q → ¬ InRange wp (workerBytes * T) q := fun q hq hin ↦ hc.arrSt q hin hq
  have harr := hwk.array hc.wake hst
  have hbm : Mapped st.data.dmem (wAddr wp (t + 1)) 24 := fun i hi ↦ by
    rw [harr _ (wAddr_inRange ht hi), wAddr, add_ofNat_add_ofNat]
    exact hc.arrMapped (workerBytes * (t + 1) + i) (by
      have : workerBytes * (t + 1 + 1) ≤ workerBytes * T := Nat.mul_le_mul_left _ ht
      rw [Nat.mul_succ] at this; unfold workerBytes at *; omega)
  let env : Env := { Env.ofMachine st.data [(wAddr wp (t + 1), 24)] with roRegions := [0] }
  have hwf : env.WFRo := Env.wf_of_ro (env := env) ⟨⟨hbm, wAddr_noWrap ht hc.wake.array⟩, trivial⟩
    fun r r' b b' m m' hr hne h1 ↦ by
      have : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
  have hm0 : Match env R.wakeS st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    show BinOp.apply .add .W64 (reg st.data R.wp) (reg st.data R.ctr) =
      wAddr wp (t + 1) + BitVec.ofInt 64 (-24)
    rw [hwp, hctr, add_apply, wAddr_alias]
  have c_end : R.cEnd.eval env = decide (t + 2 = T) := end_eval hc.t24 ht hlim hctr
  obtain ⟨hca, hma, hka⟩ := W.h0_S
  obtain ⟨hcb, hmb, hkb⟩ := W.h1_S
  obtain ⟨hmc, hkc⟩ := W.h2_S
  have hkeep' : ∀ r ∈ R.keep, env.regs r = v r := hkeep
  have done : ∀ {S' : SState} {d : MachineState}, Match env S' d.data → S'.mem = [] →
      keepsAll S' (.rsp :: R.loopRegs) = true → d.pc = Host.addrOf (k + W.done) →
      WDone k W F wp v T Sw d1 d := fun hm hmem hk hpc' ↦
    done_of hm hk hpc' hrsp (hm.df.trans hdf) hkeep' (by rw [hm.dmem_eq_ro hwf hmem]; exact hwk)
  have next : ∀ {S' : SState} {d : MachineState}, Match env S' d.data → S'.mem = [] →
      keepsAll S' (.rsp :: R.loopRegs) = true → S'.reg R.ctr = some R.next →
      d.pc = Host.addrOf (k + W.head) → t + 2 ≠ T → WHead k W F wp v T Sw (t + 1) d1 d :=
    fun {S'} {d} hm hmem hk hn hpc' hne ↦ by
      have kp : ∀ r ∈ Reg64.rsp :: R.loopRegs, reg d.data r = reg st.data r :=
        fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hk hr
      exact ⟨hpc', by omega, (kp .rsp (by simp)).trans hrsp, hm.df.trans hdf,
        (hm.regs R.ctr _ hn).trans (cnt_next hctr), (kp R.lim (by simp [WakeRegs.loopRegs])).trans hlim,
        (kp R.wp (by simp [WakeRegs.loopRegs])).trans hwp, (kp R.sys (by simp [WakeRegs.loopRegs])).trans hsys,
        fun r hr ↦ (kp r (by simp [WakeRegs.loopRegs, hr])).trans (hkeep r hr),
        by rw [hm.dmem_eq_ro hwf hmem]; exact hwk⟩
  refine walk_then hp W.wH_eq hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc hm0
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨hm', -, hpc'⟩
    exact .done _ (.inr (.inr (done hm' hma hka hpc')))
  · rintro st' ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_end] at hc1
    exact .done _ (.inl (next hm' hma hka hca hpc' (of_decide_eq_false hc1)))
  · rintro st' ⟨hm', -, hpc'⟩
    exact .done _ (.inr (.inr (done hm' hmb hkb hpc')))
  · rintro st' ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_end] at hc1
    exact .done _ (.inl (next hm' hmb hkb hcb hpc' (of_decide_eq_false hc1)))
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
    have kp : ∀ r ∈ Reg64.rsp :: R.ctr :: R.loopRegs, reg d r = reg st.data r :=
      fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkc hr
    refine .done _ (.inr (.inl ⟨⟨rfl, ht, (kp .rsp (by simp)).trans hrsp, hm'.df.trans hdf,
      (kp R.ctr (by simp)).trans hctr, (kp R.lim (by simp [WakeRegs.loopRegs])).trans hlim,
      (kp R.wp (by simp [WakeRegs.loopRegs])).trans hwp, (kp R.sys (by simp [WakeRegs.loopRegs])).trans hsys,
      fun r hr ↦ (kp r (by simp [WakeRegs.loopRegs, hr])).trans (hkeep r hr), by rw [hd]; exact hwk⟩,
      hpc', by rw [hd]; exact honce⟩))

/-- **A parked started worker's wake**: its parker word exchanged with `1` and, where it was `-1`, a
futex wake (`FutexWakeSpec`); to the next worker or past the last. -/
theorem wake_park {k : Nat} (hp : Placed code k) (W : WakeCode code R) {Sw : Nat} {F p wp : BitVec 64}
    {v : Reg64 → BitVec 64} {T t : Nat} {d1 : DataMem} (hc : WCtx Sw F p wp T d1)
    (hwake : FutexWakeSpec Sw) {st : MachineState} (h : WPark k W F wp v T Sw t d1 st) :
    Eventually (step1 Host.exe) (fun st' ↦ WHead k W F wp v T Sw (t + 1) d1 st' ∨
      WDone k W F wp v T Sw d1 st') st := by
  obtain ⟨⟨-, ht, hrsp, hdf, hctr, hlim, hwp, hsys, hkeep, hwk⟩, hpc, honce⟩ := h
  have hlow := hc.low
  have hF8 : 8 ≤ F.toNat := by omega
  have hst : ∀ q, wakeSt F Sw q → ¬ InRange wp (workerBytes * T) q := fun q hq hin ↦ hc.arrSt q hin hq
  have harr := hwk.array hc.wake hst
  have honce1 : WordAt d1 (onceAddr wp (t + 1)) 4 0 := once_congr ht (fun q hq ↦ (harr q hq).symm) honce
  have hpk : parkerOf st.data.dmem wp (t + 1) = parkerOf d1 wp (t + 1) := parkerOf_congr ht harr
  obtain ⟨hpkNw, hpkA⟩ := hc.wake.parker (t + 1) ht honce1
  have hpkSt := hc.parkSt (t + 1) ht honce1
  have hpkMap := hc.parkMapped (t + 1) ht honce1
  rw [← hpk] at hpkNw hpkA hpkSt hpkMap
  set pk := parkerOf st.data.dmem wp (t + 1) with hpkdef
  have hbm : Mapped st.data.dmem (wAddr wp (t + 1)) 24 := fun i hi ↦ by
    rw [harr _ (wAddr_inRange ht hi), wAddr, add_ofNat_add_ofNat]
    exact hc.arrMapped (workerBytes * (t + 1) + i) (by
      have : workerBytes * (t + 1 + 1) ≤ workerBytes * T := Nat.mul_le_mul_left _ ht
      rw [Nat.mul_succ] at this; unfold workerBytes at *; omega)
  have hslot : ∀ q, InRange (F - 8#64) 8 q → wakeSt F Sw q := fun q hq ↦ slot_wakeSt hlow hq
  have hslotNw : NoWrap (F - 8#64) 8 := by unfold NoWrap; rw [slot_toNat hF8]; have := F.isLt; omega
  let env : Env := { Env.ofMachine st.data [(F - 8#64, 8), (wAddr wp (t + 1), 24), (pk, 4)] (fun _ ↦ 0)
    (Host.addrOf (k + W.back)).toBitVec with roRegions := [1] }
  have h01 : Apart (F - 8#64) 8 (wAddr wp (t + 1)) 24 :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
      hc.arrSt _ (wAddr_inRange ht hi) (hslot _ hin)
  have h02 : Apart (F - 8#64) 8 pk 4 :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ hpkSt i hi (hslot _ hin)
  have h21 : Apart pk 4 (wAddr wp (t + 1)) 24 :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ by
      have := (hpkA ((wAddr wp (t + 1) + BitVec.ofNat 64 i) - pk).toNat hin).2
      rw [addr_of_sub'] at this
      exact this (wAddr_inRange ht hi)
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env)
      ⟨⟨fun i hi ↦ hwk.1 _ (hc.stMapped _ (hslot _ (Runtime.inRange_add (by decide) hi))), hslotNw⟩,
      ⟨hbm, wAddr_noWrap ht hc.wake.array⟩, ⟨fun i hi ↦ hwk.1 _ (hpkMap i hi), hpkNw⟩, trivial⟩ ?_
    intro r r' b b' m m' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr02 : r = 0 ∨ r = 2 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr02 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact h01
      · exact h02
    · rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm h02
      · exact h21
  have hm0 : Match env R.parkS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp]
      exact (BitVec.sub_add_cancel F 8#64).symm
    · show BinOp.apply .add .W64 (reg st.data R.wp) (reg st.data R.ctr) =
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
  have c_end : R.cEnd.eval env = decide (t + 2 = T) := end_eval hc.t24 ht hlim hctr
  obtain ⟨hs0, hn0, hk0, hw0⟩ := W.p0_S
  obtain ⟨hs1, hdi1, hdx1, hk1, hw1⟩ := W.p1_S
  have hrsp8 : F - 8#64 + BitVec.ofInt 64 8 = F := BitVec.sub_add_cancel F 8#64
  have keep0 : ∀ {d : MachineData}, Match env W.p0 d → ∀ r ∈ R.loopRegs, reg d r = reg st.data r :=
    fun hm r hr ↦ reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hk0 hr
  -- The exchange: the parker word written, nothing else.
  have xchg : ∀ {d : MachineData}, Match env W.p0 d → Woken wp T (wakeSt F Sw) d1 d.dmem := fun hm ↦
    Woken.step hwk hc.wake hst ht honce (hm.kept_ro hwf) fun q hq ↦
      get?_of_unwritten hm hwf hw0 fun r hr b sz hb hin ↦ by
        rw [List.mem_singleton] at hr; subst hr; cases hb; exact hq (.inl hin)
  refine walk_then hp W.wP_eq hwf ⟨trivial, trivial, rfl, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
    exact .done _ (.inr ⟨hpc', (hm'.regs .rsp _ hs0).trans hrsp8, hm'.df.trans hdf,
      fun r hr ↦ (keep0 hm' r (by simp [WakeRegs.loopRegs, hr])).trans (hkeep r hr), xchg hm'⟩)
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_end] at hc1
    have := of_decide_eq_false hc1
    exact .done _ (.inl ⟨hpc', by omega, (hm'.regs .rsp _ hs0).trans hrsp8, hm'.df.trans hdf,
      (hm'.regs R.ctr _ hn0).trans (cnt_next hctr),
      (keep0 hm' R.lim (by simp [WakeRegs.loopRegs])).trans hlim,
      (keep0 hm' R.wp (by simp [WakeRegs.loopRegs])).trans hwp,
      (keep0 hm' R.sys (by simp [WakeRegs.loopRegs])).trans hsys,
      fun r hr ↦ (keep0 hm' r (by simp [WakeRegs.loopRegs, hr])).trans (hkeep r hr), xchg hm'⟩)
  · -- The futex wake.
    rintro ⟨dm, pcm⟩ ⟨hm', -, hpc'⟩
    have hwm : Woken wp T (wakeSt F Sw) d1 dm.dmem :=
      Woken.step hwk hc.wake hst ht honce (hm'.kept_ro hwf) fun q hq ↦
        get?_of_unwritten hm' hwf hw1 fun r hr b sz hb hin ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> cases hb
          · exact hq (.inr (hslot _ hin))
          · exact hq (.inl hin)
    have hrspm : rspOf dm = F - 8#64 := (hm'.regs .rsp (.ptr 0 0) hs1).trans (add_ofInt_zero _)
    have ht15 : Int64.ofBitVec ((Sym.reg R.sys).eval env) = Kraken.label! "syscall" := by
      show Int64.ofBitVec (reg st.data R.sys) = _
      rw [hsys]
      rfl
    have hstk : StackOk dm Sw := by
      refine ⟨by rw [hrspm, slot_toNat hF8]; omega, by rw [hrspm, slot_toNat hF8]; have := F.isLt; omega,
        fun i hi ↦ ?_⟩
      rw [hrspm]
      exact hwm.1 _ (hc.stMapped _ (Runtime.inRange_add (by omega) hi))
    have hrdi : (reg dm .rdi).toNat = 202 := by rw [show reg dm .rdi = _ from hm'.regs .rdi _ hdi1]; rfl
    have hrdx : (reg dm .rdx).toNat = 129 := by rw [show reg dm .rdx = _ from hm'.regs .rdx _ hdx1]; rfl
    refine callAt_leaf (env := env) hpc' (l := "syscall") ht15 hwake
      ⟨⟨hstk, hrdi, .inr hrdx⟩, hm'.df.trans hdf⟩ fun st2 hpc2 hrsp2 hq ↦ ?_
    obtain ⟨⟨hso, hsv⟩, hdf2⟩ := hq
    have hw2 : Woken wp T (wakeSt F Sw) d1 st2.data.dmem := hwm.of_st hsv.2 fun q hq' ↦ hso q fun hs ↦ hq' (by
      unfold scratch at hs
      rw [hrspm] at hs
      unfold wakeSt InRange at *
      omega)
    have hk : ∀ r ∈ R.ctr :: R.loopRegs, reg st2.data r = reg st.data r := fun r hr ↦
      (hsv.1 r (W.saved r hr)).trans (reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk1 hr)
    have hrsp2' : reg st2.data .rsp = F := by
      show rspOf st2.data = F
      rw [hrsp2, hrspm, BitVec.sub_add_cancel]
    let env2 : Env := Env.ofMachine st2.data []
    have c_end2 : R.cEnd.eval env2 = decide (t + 2 = T) := end_eval hc.t24 ht
      ((hk R.lim (by simp [WakeRegs.loopRegs])).trans hlim) ((hk R.ctr (by simp)).trans hctr)
    obtain ⟨hno, hmo, hko⟩ := W.o0_S
    have hwf2 := (Env.wf_nil st2.data).toWFRo
    have hkeep2 : ∀ r ∈ R.keep, env2.regs r = v r := fun r hr ↦
      (hk r (by simp [WakeRegs.loopRegs, hr])).trans (hkeep r hr)
    refine walk_then hp W.wO_eq hwf2 ⟨trivial, trivial, trivial⟩ hpc2 (match_nil st2.data)
      ⟨?_, ?_, trivial⟩
    · rintro st3 ⟨hm3, -, hpc3⟩
      exact .done _ (.inr (done_of hm3 hko hpc3 hrsp2' (hm3.df.trans hdf2) hkeep2
        (by rw [hm3.dmem_eq_ro hwf2 hmo]; exact hw2)))
    · rintro ⟨d3, pc3⟩ ⟨hm3, ⟨hc1, -⟩, hpc3⟩
      rw [c_end2] at hc1
      have := of_decide_eq_false hc1
      have hk3 : ∀ r ∈ Reg64.rsp :: R.loopRegs, reg d3 r = reg st2.data r :=
        fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm3.regs r v h) hko hr
      exact .done _ (.inl ⟨hpc3, by omega, (hk3 .rsp (by simp)).trans hrsp2', hm3.df.trans hdf2,
        (hm3.regs R.ctr _ hno).trans (cnt_next ((hk R.ctr (by simp)).trans hctr)),
        (hk3 R.lim (by simp [WakeRegs.loopRegs])).trans ((hk R.lim (by simp [WakeRegs.loopRegs])).trans hlim),
        (hk3 R.wp (by simp [WakeRegs.loopRegs])).trans ((hk R.wp (by simp [WakeRegs.loopRegs])).trans hwp),
        (hk3 R.sys (by simp [WakeRegs.loopRegs])).trans ((hk R.sys (by simp [WakeRegs.loopRegs])).trans hsys),
        fun r hr ↦ (hk3 r (by simp [WakeRegs.loopRegs, hr])).trans (hkeep2 r hr),
        by rw [hm3.dmem_eq_ro hwf2 hmo]; exact hw2⟩)

/-- **The wake loop**, from worker `t + 1`: past the last worker, at `W.done`. -/
theorem wake_loop {k : Nat} (hp : Placed code k) (W : WakeCode code R) {Sw : Nat} {F p wp : BitVec 64}
    {v : Reg64 → BitVec 64} {T : Nat} {d1 : DataMem} (hc : WCtx Sw F p wp T d1)
    (hwake : FutexWakeSpec Sw) :
    ∀ m t, T - t = m → ∀ st, WHead k W F wp v T Sw t d1 st →
      Eventually (step1 Host.exe) (WDone k W F wp v T Sw d1) st := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t hm st h
    have ht := h.2.1
    refine Eventually.bind (wake_head hp W hc h) fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1 | h1
    · exact ih _ (by omega) (t + 1) rfl st1 h1
    · refine Eventually.bind (wake_park hp W hc hwake h1) fun st2 h2 ↦ ?_
      rcases h2 with h2 | h2
      · exact ih _ (by omega) (t + 1) rfl st2 h2
      · exact .done _ h2
    · exact .done _ h1

end

end

end ProverX64V3Clmul.Runtime.WakeLoop
