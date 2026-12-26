module

public import ProverX64V3Clmul.Runtime.DispKit.Inl
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# Inline pool dispatches: the kit's theorems (x86-64)

A site gives its numbers (`DispSite`) and its walks with their checks: `DispCode` (the head, the
dispatch lock and the job's words, the wake loop, `drain`'s call, the join) and, for a site whose
inline path calls the trampoline, `InlCode` (the inline path and the clear). The kit proves:

- `pub_specK` (`PubSpecK`): from the head, to `drain`'s entry or the inline path's head;
- `disp_specK` (`DispSpecK`): from the head, under `drain`'s and the trampoline's contracts, to a
  stop entry or the dispatch's end (`AtDoneK`);
- `disp_spec_poolK` (`DispSpecPoolK`): as `disp_specK` for a site whose inline path is its own,
  to a stop entry, the dispatch's end or the inline path's head.

The dispatch's own code stops nowhere: each of its stop calls (`unwrap_failed` on a poisoned
dispatch or panic lock, `slice_index_fail` with no worker, `resume_unwind` of a worker's payload)
sits on a slow path whose condition the walks' checks name (`lockBad`, `unlockBad`) and the pool's
state refutes (`lock_step`, `unlock_step`). The kit's theorems state this: `DispSpecKIn Stp` and
`DispSpecPoolKIn Stp` take `drain`'s and the trampoline's contracts with their stops in `Stp`
(`CallOrStop`) and stop only in `Stp`. `DispSpecK` and `DispSpecPoolK` are their instances at
`AtStop` (`SpecOrStop`).

The context's facts at the head (`HeadInv`) are the site's: `KeccakGkr.Prove.DispKitProve` derives
them for `Witness::prove`'s three sites from `ProvePre` and the run so far.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime.WakeLoop (WakeRegs WakeCode WakeCodeG)

@[expose] public section

/-- **A site's wake loop**: through `syscall`'s GOT slot, or through a register that holds
`syscall`'s address. -/
inductive DispWake (code : List Directive) (R : WakeRegs) where
  | got (W : WakeCodeG code R)
  | viaReg (W : WakeCode code R)

namespace DispWake

variable {code : List Directive} {R : WakeRegs}

/-- The loop's head. -/
def head : DispWake code R → Nat
  | .got W => W.head
  | .viaReg W => W.head

/-- Past the last worker: `drain`'s call. -/
def done : DispWake code R → Nat
  | .got W => W.done
  | .viaReg W => W.done

/-- The loop calls `syscall` through a register. -/
def sysR : DispWake code R → Bool
  | .got _ => false
  | .viaReg _ => true

end DispWake

section
variable [Kraken.Labels]

/-- **A site's walks to the dispatch's end on the pool's path**, with their checks: the head
(`H`, its registers `rs`), the lock (`lockS` from `H.pool` to the wake loop's setup `wake0`, the
`Pool` in `pR`, the workers' bytes in `lim`, `kr` kept), the setup and the wake loop (`Wk`), the
call of `drain` (`callS` from the loop's end, returning to `K.back`), the join (`entry`'s read to
`cl`, the `CLOSED` loop to `un`, the locks' release from `un` to `K.done`, with `lk` the lock's
address in the frame slot at `lockO`); the site's numbers' checks. -/
structure DispCode (code : List Directive) (K : DispSite) where
  rs : List (Reg64 × Sym)
  H : HeadCode code K rs
  jt : List (Nat × Nat)
  cuts : List Nat
  pR : Reg64
  lim : Reg64
  kr : List Reg64
  /-- The register that holds `CLOSED` (`2^63`) for the join's `entry | CLOSED`. -/
  cR : Reg64 := .rdx
  /-- `cR` is set in the lock's walk and kept through the wake loop, `drain`'s call and
  `entry`'s read (else `entry`'s read sets it, or the join writes the literal). -/
  cSet : Bool := false
  wake0 : Nat
  lvL : List Leaf
  wL : run code jt cuts H.pool (lockS K.fsz) = some lvL
  okL : leavesOk (lockGood K rs pR lim kr wake0 cR cSet) lockBad lvL = true
  R : WakeRegs
  Wk : DispWake code R
  lvS : List Leaf
  wS : run code jt cuts wake0 (wake0S pR) = some lvS
  okS : setupOk R pR lim (krW kr cR cSet) Wk.sysR Wk.head lvS = true
  okKr : krOk R pR (krW kr cR cSet) = true
  lvC : List Leaf
  wC : run code jt cuts Wk.done (callS K.fsz) = some lvC
  okC : callOk pR (krW kr cR cSet) K.back lvC = true
  cl : Nat
  un : Nat
  lockO : Nat
  /-- The release reads the lock's address from the frame word at `lockO` (else it computes it
  from `pR`). -/
  lk : Bool := true
  lvJ : List Leaf
  wJ : run code jt cuts K.back (joinS pR) = some lvJ
  okJ : j0Ok pR kr cl cR cSet lvJ = true
  lvCl : List Leaf
  wCl : run code jt cuts cl (joinS pR) = some lvCl
  okCl : leavesOk (closeGood pR kr un cR) (closeBad cR) lvCl = true
  lvU : List Leaf
  wU : run code jt cuts un (unS K.fsz K.itO lockO pR K.itRegs lk K.lockRegs) = some lvU
  okU : leavesOk (unlockGood K kr) unlockBad lvU = true
  okCR : callRegsOk K rs kr = true
  okData : dataOk K = true
  okN : nOk K rs = true
  okSl : slotsOk K = true
  okHs : hslotsOk K = true
  okIt : itOk K kr = true
  okLo : (!lk || decide ((lockO, 8, DVal.lock) ∈ K.slots)) = true
  okCs : (pR :: kr).all (fun r ↦ calleeSaved r) = true
  /-- With `cSet`, `cR` is callee-saved and no register the head's walk names. -/
  okCR2 : (!cSet || calleeSaved cR && rs.all fun q ↦ decide (q.1 ≠ cR)) = true := by decide
  /-- The registers that hold the lock (`DispSite.lockRegs`): each one `drain`'s return knows to
  hold it (`(r, .lock)` among `callRegs`, `r` among `kr`), none `cR` with `cSet`, none a register
  the head's walk names. -/
  okLR : (K.lockRegs.all fun x ↦ knDrain K kr x .lock && !(cSet && decide (x = cR)) &&
    rs.all fun q ↦ decide (q.1 ≠ x)) = true := by decide

/-- **A site's inline path and clear**, with their checks: the inline path (`inlS` from
`K.inl`), the clear from the trampoline's return (`K.tback`) and from the clear (`K.clear`), the
registers `tr` the inline path keeps (callee-saved, named by the head's walk `rs`), those `itR`
that hold `IN_TASK`'s address there. The clear's walk from the trampoline's return has its own
cuts (`cutsT`), for a site whose return jumps to the clear that the inline path's walk stops at. -/
structure InlCode (code : List Directive) (K : DispSite) (rs : List (Reg64 × Sym)) where
  jt : List (Nat × Nat)
  cuts : List Nat
  /-- The cuts of the clear's walk from `K.tback`. -/
  cutsT : List Nat := cuts
  tr : List (Reg64 × DVal)
  itR : List Reg64
  lvI : List Leaf
  wI : run code jt cuts K.inl (inlS K.fsz) = some lvI
  okI : inlOk K tr lvI = true
  lvT : List Leaf
  wT : run code jt cutsT K.tback (clrS K itR) = some lvT
  okT : clrOk K tr lvT = true
  lvE : List Leaf
  wE : run code jt cuts K.clear (clrS K itR) = some lvE
  okE : clrOk K tr lvE = true
  okItR : itROk K tr itR = true
  okRs : rsOk K tr rs = true
  okSv : savedOk tr = true
  /-- No register holds the lock (`DispSite.lockRegs`): the inline path takes no lock, so the
  trampoline's entry cannot know one (`AtTramp.regs`). -/
  okLR : K.lockRegs = [] := by rfl

end

end

/-! ## The statements -/

@[expose] public section
variable [Host]

/-- **A call that returns or stops in `Stp`**: `SpecOrStop` with its stops `AtStop` replaced by
`Stp` (`specOrStop_iff`). -/
def CallOrStop (Stp : MachineState → Prop) (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ Stp st)
    ⟨m, entry⟩

theorem specOrStop_iff {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} : SpecOrStop entry P Q ↔ CallOrStop AtStop entry P Q :=
  Iff.rfl

/-- **The publication**: from the head, to `drain`'s entry (two tasks and two threads at least)
or the inline path's head. `Sd`: the claims' stack below `drain`'s frame; `Sw`: the futex wake's. -/
def PubSpecK {code : List Directive} {K : DispSite} (D : DispCode code K) (k : Nat) (c : DispCtx)
    (n Sd Sw : Nat) : Prop :=
  Placed code k → Sd + drainFrame + 8 ≤ c.S → Sw + 8 ≤ c.S → FutexWakeSpec Sw →
  ∀ (lines : Nat → BitVec 64 × Nat) (σc : RtState) (st : MachineState),
    AtHeadK K k c σc lines n st →
    Eventually (step1 Host.exe) (fun st' ↦ AtDrain K k c n Sd st.data st' ∨
      AtInl K k c D.rs st.data st') st

/-- **A dispatch**: from the head, under `drain`'s contract on the published job (`Sd` bytes of
stack for the claims, the site's precondition `PreD` from `AtDrain`) and the trampoline's (`Si`
bytes, `PreI` from `AtTramp`), each in `DispPost`'s shape with the output's bytes `Bf` (none of the
call's stack or the dispatch's shared bytes at the head) and the site's facts `Val`, each stopping
only in `Stp`, the machine reaches a stop in `Stp` or the dispatch's end. With no task the call
does not run: `Val` must then hold of the head's memory. A caller whose trampoline's contract asks
that the job's heap blocks lie off the trampoline's stack (`HeapOffStack`) discharges it with
`tramp_scratchRet`. -/
def DispSpecKIn (Stp : MachineState → Prop) {code : List Directive} {K : DispSite}
    (D : DispCode code K)
    (_I : InlCode code K D.rs) (k : Nat) (c : DispCtx) (n Sd Si Sw : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreD PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) : Prop :=
  Placed code k → Sd + drainFrame + 8 ≤ c.S → Si + 8 ≤ c.S → Sw + 8 ≤ c.S → FutexWakeSpec Sw →
  ∀ (lines : Nat → BitVec 64 × Nat) (σc : RtState) (st : MachineState),
    (∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines st.data.dmem q) →
    CallOrStop Stp (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd c.X.T (K.job c n) c.X.cell 0 c.X.w0 m ∧ PreD σc lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val m m') →
    (∀ st', AtDrain K k c n Sd st.data st' → PreD σc lines st'.data) →
    CallOrStop Stp (Kraken.label! K.tramp)
      (fun m ↦ reg m .rdi = K.e c ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 n ∧
        0 < n ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
        WordAt m.dmem c.X.cell 8 c.X.w0 ∧ c.X.w0 < c.X.T ∧ PreI σc lines m)
      (DispPost Si (fun _ ↦ False) Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val) →
    (∀ st', AtTramp K k c n st.data st' → PreI σc lines st'.data) →
    (n = 0 → Val σc lines σc lines st.data st.data) →
    AtHeadK K k c σc lines n st →
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ σ' lines', AtDoneK K k c σc lines Bf Val st.data σ' lines' st') st

/-- **A dispatch**, its calls' stops any stop entry: `DispSpecKIn AtStop`. -/
def DispSpecK {code : List Directive} {K : DispSite} (D : DispCode code K)
    (I : InlCode code K D.rs) (k : Nat) (c : DispCtx) (n Sd Si Sw : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreD PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) : Prop :=
  DispSpecKIn AtStop D I k c n Sd Si Sw Bf Val PreD PreI

/-- **A dispatch's pool path** (for a site whose inline path is its own): as `DispSpecKIn` without
the trampoline, the machine reaches a stop in `Stp`, the dispatch's end after the join, or the
inline path's head (`AtInl`), which the site goes on from. -/
def DispSpecPoolKIn (Stp : MachineState → Prop) {code : List Directive} {K : DispSite}
    (D : DispCode code K) (k : Nat)
    (c : DispCtx) (n Sd Sw : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) : Prop :=
  Placed code k → Sd + drainFrame + 8 ≤ c.S → Sw + 8 ≤ c.S → FutexWakeSpec Sw →
  ∀ (lines : Nat → BitVec 64 × Nat) (σc : RtState) (st : MachineState),
    (∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines st.data.dmem q) →
    CallOrStop Stp (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd c.X.T (K.job c n) c.X.cell 0 c.X.w0 m ∧ PreD σc lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val m m') →
    (∀ st', AtDrain K k c n Sd st.data st' → PreD σc lines st'.data) →
    AtHeadK K k c σc lines n st →
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      (∃ σ' lines', AtDoneK K k c σc lines Bf Val st.data σ' lines' st') ∨
      AtInl K k c D.rs st.data st') st

/-- **A dispatch's pool path**, `drain`'s stops any stop entry: `DispSpecPoolKIn AtStop`. -/
def DispSpecPoolK {code : List Directive} {K : DispSite} (D : DispCode code K) (k : Nat)
    (c : DispCtx) (n Sd Sw : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) : Prop :=
  DispSpecPoolKIn AtStop D k c n Sd Sw Bf Val PreD

end

/-! ## The proofs -/

public section

variable [Host] {code : List Directive} {K : DispSite} {k : Nat} {c : DispCtx}
  {lines : Nat → BitVec 64 × Nat} {σc : RtState}
  {n : Nat} {sh : MachineState}

/-- The wake loop, either way. -/
theorem DispWake.step {R : WakeRegs} (Wk : DispWake code R) (hp : Placed code k)
    (hh : AtHeadK K k c σc lines n sh) (hT : 2 ≤ c.X.T) (hsl : slotsOk K = true)
    {pR lim : Reg64} {kr : List Reg64} {wake0 : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}
    {lv : List Leaf} (hw : run code jt cuts wake0 (wake0S pR) = some lv)
    (hok : setupOk R pR lim kr Wk.sysR Wk.head lv = true) (hkr : krOk R pR kr = true) {Sw : Nat}
    (hSw : Sw + 8 ≤ c.S) (hwake : FutexWakeSpec Sw) {v : Reg64 → BitVec 64} {st : MachineState}
    (h : AtLockK K k c pR lim kr wake0 n sh.data v st) :
    Eventually (step1 Host.exe) (AtWokenK K k c pR kr Wk.done n sh.data v) st := by
  cases Wk with
  | got Wc => exact wake_stepG hp hh hT hsl Wc hw hok hkr hSw hwake h
  | viaReg Wc => exact wake_stepR hp hh hT hsl Wc hw hok hkr hSw hwake h

/-- The lock registers' checks (`DispCode.okLR`), one register at a time. -/
theorem DispCode.lockR (D : DispCode code K) {x : Reg64} (hx : x ∈ K.lockRegs) :
    knDrain K D.kr x .lock = true ∧ ¬ (D.cSet = true ∧ x = D.cR) ∧ ∀ q ∈ D.rs, q.1 ≠ x := by
  have h := List.all_eq_true.mp D.okLR x hx
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, fun ⟨h1, h2⟩ ↦ ?_, h.2⟩
  have h3 := h.1.2
  rw [h1, h2] at h3
  simp at h3

/-- **From `POOL`'s test to `drain`'s entry**, with `D.cSet` `CLOSED` in `D.cR`. -/
theorem pool_drain (D : DispCode code K) (hp : Placed code k)
    (hh : AtHeadK K k c σc lines n sh)
    {Sd Sw : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S) (hSw : Sw + 8 ≤ c.S) (hwake : FutexWakeSpec Sw)
    {st : MachineState} (h : AtPool D.H k c n sh.data st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtDrain K k c n Sd sh.data st' ∧
      reg st'.data D.pR = c.X.p ∧
      (D.cSet = true → reg st'.data D.cR = BitVec.ofNat 64 9223372036854775808)) st := by
  have hv : ∀ r ∈ D.rs, lockV (fun r ↦ reg st.data r) D.cR D.cSet K.lockRegs
      (c.X.p + BitVec.ofNat 64 poolDispatchLock) r.1 = r.2.eval (K.headEnv c sh.data) :=
    fun r hr ↦ by
    have hc : ¬ (D.cSet && decide (r.1 = D.cR)) = true := fun hc ↦ by
      have h2 := D.okCR2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [hc.1, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at h2
      exact h2.2 r hr hc.2
    have hl : r.1 ∉ K.lockRegs := fun hl ↦ (D.lockR hl).2.2 r hr rfl
    unfold lockV
    rw [Bool.eq_false_iff.mpr hc, Bool.cond_false, regIn_false hl, Bool.cond_false]
    exact h.regs r hr
  have hvL : ∀ r ∈ K.lockRegs, lockV (fun r ↦ reg st.data r) D.cR D.cSet K.lockRegs
      (c.X.p + BitVec.ofNat 64 poolDispatchLock) r = c.X.p + BitVec.ofNat 64 poolDispatchLock :=
    fun r hr ↦ by
    have hc : ¬ (D.cSet && decide (r = D.cR)) = true := fun hc ↦ by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact (D.lockR hr).2.1 hc
    unfold lockV
    rw [Bool.eq_false_iff.mpr hc, Bool.cond_false, regIn_iff.mpr hr, Bool.cond_true]
  refine Eventually.bind (lock_step hp hh D.wL D.okL D.okN D.okSl h) fun s1 h1 ↦ ?_
  refine Eventually.bind (D.Wk.step hp hh h.T2 D.okSl D.wS D.okS D.okKr hSw hwake h1)
    fun s2 h2 ↦ ?_
  refine (call_step hp hh h.T2 D.okSl D.okData D.wC D.okC (callRegsOk_krW D.okCR) hSd
    hv hvL h2).mono fun _ h3 ↦ ⟨h3.1, h3.2.1, fun hs ↦ ?_⟩
  refine (h3.2.2 D.cR (by simp [krW, hs])).trans ?_
  unfold lockV
  rw [show (D.cSet && decide (D.cR = D.cR)) = true by simp [hs], Bool.cond_true]

/-- **The pool between two dispatches** in memory that agrees with the head's on the pool's memory
and the statics. -/
theorem pool_of_agree (hh : AtHeadK K k c σc lines n sh) (hT : 2 ≤ c.X.T)
    {d : DataMem} (hag : ∀ q, PoolMem c.X.p c.X.wp c.X.T sh.data.dmem q ∨
      ProverX64V3Clmul.Runtime.Statics q → d.get? q = sh.data.dmem.get? q) :
    (PoolAt c.X.p c.X.wp c.X.T d ∧ ∃ v, entryClosed ≤ v ∧ WordAt d (c.X.p + BitVec.ofNat 64 poolEntry) 8 v) ∧
      ∀ q, InRange c.X.wp (workerBytes * c.X.T) q → d.get? q = sh.data.dmem.get? q := by
  have P' := (hh.inv.pool hT).of_agree hT (σ' := σc) hag (hh.inv.pool hT).own
  exact ⟨⟨P'.pool, P'.closed⟩, fun q hq ↦ hag q (.inl ⟨hT, .inr (.inl hq)⟩)⟩

/-- **A call from the frame keeps the dispatch's fixed bytes** off `X`. -/
theorem call_keeps_fixed (hh : AtHeadK K k c σc lines n sh) {Bf : BitVec 64 → Prop}
    (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines sh.data.dmem q) {m m' : MachineData}
    (hkm : Kept sh.data.dmem m.dmem) {S : Nat} {X : BitVec 64 → Prop}
    (hs2 : SameOutside m.dmem m'.dmem
      (fun q ↦ scratch m S q ∨ X q ∨ Bf q ∨ RtMem σc c.X.T lines m.dmem q))
    (hS : ∀ q, scratch m S q → K.Stk c q) {q : BitVec 64}
    (hf : c.X.Fixed sh.data.dmem q) (hX : ¬ X q) : m'.dmem.get? q = m.dmem.get? q := by
  have hI := hh.inv
  have hs : c.X.Shared lines sh.data.dmem q := DispPool.shared_of_fixed hf
  refine hs2 q fun hx ↦ ?_
  rcases hx with hx | hx | hx | hx
  · exact hI.stackX q ((hS q hx)) hs
  · exact hX hx
  · exact (hBf q hx).2 hs
  · rcases hx with hx | hx | ⟨i, hi, hin⟩
    · exact (hI.own q hs).1 hx
    · exact not_isNone_of_isSome (hkm q (hI.mapped q hs)) hx
    · exact hI.linesApart i hi q hin hf

omit [Host] in
/-- **A stack of `S` bytes** from region `0`'s `8`. -/
theorem stackOk_of (hf : FrameOk K c) {m : MachineData} (hr : rspOf m = c.base + 8#64) {S : Nat}
    (hS : S + 8 ≤ c.S) (hk : ∀ q, K.Stk c q → (m.dmem.get? q).isSome) :
    StackOk m S := by
  have := hf.lo; have := hf.top; have := hf.f16; have := hf.S8
  have hbase : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
  refine ⟨by rw [hr, hbase]; omega, by rw [hr, hbase]; omega, fun i hi ↦ ?_⟩
  refine hk _ ?_
  rw [hf.stk_iff, hr]
  have e1 : (c.base + 8#64 - BitVec.ofNat 64 S).toNat = c.base.toNat + 8 - S := by
    rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, hbase, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      hbase, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e2 : (c.base + 8#64 - BitVec.ofNat 64 S + BitVec.ofNat 64 i).toNat =
      c.base.toNat + 8 - S + i := by
    rw [toNat_add_ofNat _ _ (by rw [e1]; omega), e1]
  rw [e2]
  omega

omit [Host] in
/-- **A callee's stack at a call from region `0`'s `8`** (the trampoline's and `drain`'s entries,
`AtTramp.rsp`, `AtDrain.rsp`): its `S` bytes below RSP and the return address lie in the call's
stack (`DispSite.Stk`) when `S + 8 ≤ c.S`. -/
theorem scratchRet_stk (hf : FrameOk K c) {m : MachineData} (hr : rspOf m = c.base + 8#64)
    {S : Nat} (hS : S + 8 ≤ c.S) {q : BitVec 64} (hq : scratchRet m S q) : K.Stk c q := by
  have := hf.lo; have := hf.top; have := hf.f16; have := hf.S8
  have hbase : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have e1 : (c.base + 8#64 - BitVec.ofNat 64 S).toNat = c.base.toNat + 8 - S := by
    rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, hbase, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      hbase, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold scratchRet at hq
  rw [hr, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1] at hq
  rw [hf.stk_iff]
  omega

omit [Host] in
/-- **The trampoline's stack lies in its caller's claim** (for `HeapOffStack` at the trampoline's
call, `H` unchanged): at the trampoline's entry (RSP region `0`'s `8`), its `Si` bytes and return
address are inside any stack `X` that holds the call's stack (`DispSite.Stk`), as the claim's
`scratchRet m0 S` does when the dispatch's frame and callees' stack lie in the claim's stack. -/
theorem tramp_scratchRet (hf : FrameOk K c) {m : MachineData} (hr : rspOf m = c.base + 8#64)
    {Si : Nat} (hSi : Si + 8 ≤ c.S) {X : BitVec 64 → Prop} (hX : ∀ q, K.Stk c q → X q)
    {q : BitVec 64} (hq : scratchRet m Si q) : X q :=
  hX q (scratchRet_stk hf hr hSi hq)

/-- The frame's word at `itO` holds `IN_TASK`'s address where it does from the head on (`itH`),
from the head's slots and the head's frame words off the slots. -/
theorem itW_of (hh : AtHeadK K k c σc lines n sh) (hit : itH K = true)
    {d : DataMem}
    (hsl' : ∀ s ∈ K.hslots, s.2.1 = 8 →
      WordAt d (c.base + BitVec.ofNat 64 s.1) 8 (s.2.2.eval c sh.data).toNat)
    (hfr : ∀ o, frameFree K o 8 = true → ∀ i < 8,
      d.get? (c.base + BitVec.ofNat 64 (o + i)) = sh.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i))) :
    WordAt d (c.base + BitVec.ofNat 64 K.itO) 8 c.X.it.toNat := by
  simp only [itH, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hit
  rcases hit with ⟨hR, hs | ⟨hf, hnh⟩⟩
  · have h' := hsl' _ hs rfl
    simp only [DVal.eval] at h'
    exact h'
  · refine (((hh.itW.resolve_left hnh).resolve_left (not_mem_slots_of_free hf)).resolve_right
      (· hR)).of_agree fun i hi ↦ ?_
    rw [add_add_ofNat]
    exact hfr _ hf i hi

/-- **The pool's path after the publication**: from `drain`'s entry, under `drain`'s contract with
its stops in `Stp`, to a stop in `Stp` or the dispatch's end. -/
theorem pool_done {Stp : MachineState → Prop} (D : DispCode code K) (hp : Placed code k)
    (hh : AtHeadK K k c σc lines n sh)
    {Bf : BitVec 64 → Prop} (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines sh.data.dmem q)
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop} {Sd : Nat}
    (hSd : Sd + drainFrame + 8 ≤ c.S)
    (hdrain : CallOrStop Stp (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd c.X.T (K.job c n) c.X.cell 0 c.X.w0 m ∧ PreD σc lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val m m'))
    (hpre : ∀ st', AtDrain K k c n Sd sh.data st' → PreD σc lines st'.data) {md : MachineState}
    (hd : AtDrain K k c n Sd sh.data md) (hpR : reg md.data D.pR = c.X.p)
    (hcR : D.cSet = true → reg md.data D.cR = BitVec.ofNat 64 9223372036854775808) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ σ' lines', AtDoneK K k c σc lines Bf Val sh.data σ' lines' st') md := by
  have hI := hh.inv
  have hT := hd.T2
  have PP := hI.pool hT
  have hsl := D.okSl
  have hf := hI.fr
  have := hf.lo; have := hf.top; have := hf.f16; have := hf.S8
  have hPre := hpre md hd
  obtain ⟨dm, pcm⟩ := md
  have hpc0 : pcm = Kraken.label! drainLabel := hd.pc
  subst hpc0
  refine Eventually.bind (hdrain dm ⟨hd.pre, hPre⟩) fun st h ↦ ?_
  rcases h with ⟨hpc, hrsp, hpost⟩ | hstop
  swap
  · exact .done _ (.inl hstop)
  obtain ⟨hsv, hdf, σ', lines', hst, hso, hval⟩ := hpost
  have hrdi : reg dm .rdi = c.X.p := hd.rdi
  rw [hrdi] at hso
  refine Eventually.bind (join_step hp hh hT D.okSl D.okIt
    (fun hl ↦ by simpa [hl] using D.okLo) (fun r hr ↦ (D.lockR hr).1) D.okCs D.wJ
    D.okJ D.wCl D.okCl D.wU D.okU hSd hd hpR hcR (fun hs ↦ by
      have h2 := D.okCR2
      simp only [hs, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
      exact h2.1) hBf hpc hrsp hsv hdf hso) fun st' h' ↦
      .done _ (.inr ⟨σ', lines', ?_⟩)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := h'
  have hS0 : ∀ q, K.Stk c q → ¬ c.X.Shared lines sh.data.dmem q := hI.stackX
  have hjoin : ∀ q, q ≠ c.X.it → ¬ InRange c.X.p poolBytes q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦
    e6 q fun hx ↦ hx.elim h1 h2
  have hstk : ∀ q, K.Stk c q → q ≠ c.X.it ∧ ¬ InRange c.X.p poolBytes q := fun q hq ↦
    ⟨fun e ↦ hS0 q hq (shared_it e), fun hp ↦ hS0 q hq (.inl (.inl ⟨hT, hT, .inl hp⟩))⟩
  have hdrainK : ∀ {q : BitVec 64},
      (c.X.Fixed sh.data.dmem q ∧ ¬ InRange (c.X.p + BitVec.ofNat 64 poolCounter) 8 q) ∨
        (K.Stk c q ∧ c.base.toNat + 8 ≤ q.toNat) →
        st.data.dmem.get? q = dm.dmem.get? q :=
    fun hq ↦ drain_keeps hh hT hSd hd.rsp hd.keep.kept hBf hso hq
  refine done_of (sh := sh) hd.keep.kept hd.keep.same hd.keep.frame hst hsv.2 hso
    (fun q hq ↦ callee_low hf hd.rsp hSd hq) (fun q hq ↦ ⟨hT, counter_pool hq⟩) hval e5 e6
    (fun q hq ↦ hq.elim (fun e ↦ .inl e) fun hp ↦ .inr (.inr (.inl ⟨hT, hT, .inl hp⟩)))
    (fun q hq _ ↦ e6 q fun hx ↦ hx.elim (fun e ↦ hq (.inl e))
      fun hp ↦ hq (.inr (.inr (.inr (.inl ⟨hT, hT, .inl hp⟩))))) (fun s hs ↦ ?_) e7 (fun _ ↦ e8)
    (fun _ q hq ↦ ?_) e1 e2 e3 e4
  · have hs' := of_decide_eq_true (List.all_eq_true.mp D.okHs s hs)
    have hsl8 := of_decide_eq_true (List.all_eq_true.mp hsl s hs')
    refine (hd.keep.slots s hs').of_agree fun i hi ↦ ?_
    rw [add_add_ofNat]
    obtain ⟨f1, f2, f3⟩ := frame_hi hf (o := s.1 + i) (by omega) (by omega)
    exact (hjoin _ (hstk _ f1).1 (hstk _ f1).2).trans
      (call_keeps hh hBf hd.keep.kept hso (fun q hq ↦ callee_low hf hd.rsp hSd hq)
        (fun q hq ↦ ⟨hT, counter_pool hq⟩) f1 f2 f3)
  · have hnp : ¬ InRange c.X.p poolBytes q := fun hin ↦
      ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers
        (ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2
        (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2 hq hin
    have hni : q ≠ c.X.it := fun he' ↦ PP.itApart ⟨hT, .inr (.inl (he' ▸ hq))⟩
    rw [hjoin q hni hnp, hdrainK (.inl ⟨.inl ⟨hT, hT, .inr (.inl hq)⟩, fun hc ↦ hnp (counter_pool hc)⟩)]
    exact hd.arr q hq

/-- **The inline path**: from its head, under the trampoline's contract with its stops in `Stp`,
to a stop in `Stp` or the dispatch's end. -/
theorem inl_done {Stp : MachineState → Prop} (D : DispCode code K) (I : InlCode code K D.rs)
    (hp : Placed code k)
    (hh : AtHeadK K k c σc lines n sh)
    {Bf : BitVec 64 → Prop} (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines sh.data.dmem q)
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop} {Si : Nat}
    (hSi : Si + 8 ≤ c.S)
    (htr : CallOrStop Stp (Kraken.label! K.tramp)
      (fun m ↦ reg m .rdi = K.e c ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 n ∧
        0 < n ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
        WordAt m.dmem c.X.cell 8 c.X.w0 ∧ c.X.w0 < c.X.T ∧ PreI σc lines m)
      (DispPost Si (fun _ ↦ False) Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val))
    (hpre : ∀ st', AtTramp K k c n sh.data st' → PreI σc lines st'.data)
    (hempty : n = 0 → Val σc lines σc lines sh.data sh.data) {st : MachineState}
    (h : AtInl K k c D.rs sh.data st) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ σ' lines', AtDoneK K k c σc lines Bf Val sh.data σ' lines' st') st := by
  have hI := hh.inv
  have hsl := D.okSl
  have hf := hI.fr
  have hrs : rsOk K K.callRegs D.rs = true := List.all_eq_true.mpr fun r hr ↦ by
    have := List.all_eq_true.mp D.okCR r hr
    simp only [Bool.and_eq_true] at this
    have h2 := this.2
    revert h2
    cases r.2.headSym K with
    | some s => exact id
    | none =>
      intro h2
      have h3 : (decide (r.2 = DVal.lock) && regIn K.lockRegs r.1) = true := h2
      rw [I.okLR] at h3
      simp [regIn] at h3
  have := hf.lo; have := hf.top; have := hf.f16; have := hf.S8; have := hf.al
  have hS0 : ∀ q, K.Stk c q → ¬ c.X.Shared lines sh.data.dmem q := hI.stackX
  have hhs : ∀ s ∈ K.hslots, s ∈ K.slots := fun s hs ↦
    of_decide_eq_true (List.all_eq_true.mp D.okHs s hs)
  have hsl8 : ∀ s ∈ K.slots, 16 ≤ s.1 ∧ s.1 + s.2.1 ≤ (K.fsz - 8) ∧ 0 < s.2.1 ∧ s.2.1 ≤ 8 := fun s hs ↦
    of_decide_eq_true (List.all_eq_true.mp hsl s hs)
  have hfrIt : ∀ {o : Nat}, o < K.fsz → c.base + BitVec.ofNat 64 o ≠ c.X.it := fun ho e ↦
    hS0 _ (hI.fr.frame_stack ho) (shared_it e)
  have hstat : ∀ {d : DataMem} {sl : List (Nat × Nat × DVal)}, PubKeep K c sl sh.data d →
      ∀ {q : BitVec 64}, 2 ≤ c.X.T → ProverX64V3Clmul.Runtime.Statics q →
        d.get? q = sh.data.dmem.get? q := fun hk _ hT hq ↦ by
    obtain ⟨a, b, e⟩ := statics_shared hI hT hq
    exact hk.shared hI a b e
  refine Eventually.bind (inl_step hp hh hsl D.okHs D.okN hrs I.okRs I.wI I.okI h) fun s1 h1 ↦ ?_
  rcases h1 with ⟨ht, htr1⟩ | ⟨hn0, hpc1, hrsp1, hdf1, hd1, hregs1⟩
  · -- the trampoline
    have hPre := hpre s1 ht
    obtain ⟨dm, pcm⟩ := s1
    have hpc0 : pcm = Kraken.label! K.tramp := ht.pc
    subst hpc0
    have hkm : Kept sh.data.dmem dm.dmem := ht.keep.kept
    have hcell : WordAt dm.dmem c.X.cell 8 c.X.w0 := hI.pub.cellW.of_agree fun i hi ↦ by
      have hin : InRange c.X.cell 8 (c.X.cell + BitVec.ofNat 64 i) :=
        ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
      exact ht.keep.shared hI (.inr (.inr (.inr hin)))
        (fun hm ↦ (hI.pool hm.1).cellApart i hi hm.2) fun he' ↦ hI.pub.itCell (he' ▸ hin)
    have hbase : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
    refine Eventually.bind (htr dm ⟨ht.rdi, ht.rsi, ht.rdx, ht.pos,
      stackOk_of hf ht.rsp hSi (fun q hq ↦ hkm q (hI.stkMapped q hq)),
      by rw [ht.rsp, hbase]; omega, ht.df, hcell, hI.pub.w0, hPre⟩)
      fun s2 h2 ↦ ?_
    rcases h2 with ⟨hpc2, hrsp2, hpost⟩ | hstop
    swap
    · exact .done _ (.inl hstop)
    obtain ⟨hsv, hdf2, σ', lines', hst, hso, hval⟩ := hpost
    have hcallS : ∀ q, scratch dm Si q → K.Stk c q := fun q hq ↦
      (callee_low hf ht.rsp hSi hq).elim (fun h ↦ hf.frame_stk (low_frame hf h))
        fun h ↦ (hf.out_stack h).1
    have hfr2 : ∀ {o : Nat}, 16 ≤ o → o < K.fsz →
        s2.data.dmem.get? (c.base + BitVec.ofNat 64 o) = dm.dmem.get? (c.base + BitVec.ofNat 64 o) :=
      fun h16 ho ↦ by
        obtain ⟨f1, f2, f3⟩ := frame_hi hf h16 ho
        exact call_keeps hh hBf hkm hso (fun q hq ↦ callee_low hf ht.rsp hSi hq)
          (fun _ hq ↦ hq.elim) f1 f2 f3
    have hsl2 : ∀ s ∈ K.hslots, WordAt s2.data.dmem (c.base + BitVec.ofNat 64 s.1) s.2.1
        (s.2.2.eval c sh.data).toNat := fun s hs ↦ (ht.keep.slots s hs).of_agree fun i hi ↦ by
      rw [add_add_ofNat]
      have := hsl8 s (hhs s hs)
      exact hfr2 (by omega) (by omega)
    have hff2 : ∀ o, frameFree K o 8 = true → ∀ i < 8,
        s2.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) =
          sh.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) := fun o hf i hi ↦ by
      have hf' := hf
      simp only [frameFree, Bool.and_eq_true, decide_eq_true_eq] at hf'
      rw [hfr2 (by omega) (by omega)]
      exact frame_same hI ht.keep (by omega) (by omega) (offSlots_of_free hI.fr hsl hf hi)
    have hsl2' : ∀ s ∈ K.hslots, s.2.1 = 8 → WordAt s2.data.dmem (c.base + BitVec.ofNat 64 s.1) 8
        (s.2.2.eval c sh.data).toNat := fun s hs h8 ↦ by rw [← h8]; exact hsl2 s hs
    have hregs2 : ∀ r ∈ I.tr, reg s2.data r.1 = r.2.eval c sh.data := fun r hr ↦
      (hsv.1 r.1 (List.all_eq_true.mp I.okSv r hr)).trans (htr1 r hr)
    have hrsp2' : rspOf s2.data = c.base + 16#64 := by
      rw [hrsp2, ht.rsp, BitVec.add_assoc]
      rfl
    refine Eventually.bind (clear_step hp hh I.okItR I.wT I.okT (hpc2.trans ht.retA) hrsp2'
      (fun hq ↦ call_mapped hh hkm hsv.2 hq) (fun h ↦ itW_of hh h hsl2' hff2) hregs2 hsl2' hff2)
      fun s3 h3 ↦ .done _ (.inr ⟨σ', lines', ?_⟩)
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h3
    have hpa : 2 ≤ c.X.T → (PoolAt c.X.p c.X.wp c.X.T s3.data.dmem ∧
        ∃ v, entryClosed ≤ v ∧ WordAt s3.data.dmem (c.X.p + BitVec.ofNat 64 poolEntry) 8 v) ∧
        ∀ q, InRange c.X.wp (workerBytes * c.X.T) q → s3.data.dmem.get? q = sh.data.dmem.get? q :=
      fun hT ↦ pool_of_agree hh hT fun q hq ↦ by
        have PP := hI.pool hT
        rcases hq with hq | hq
        · rw [e6 q fun e ↦ PP.itApart (e ▸ hq),
            call_keeps_fixed hh hBf hkm hso hcallS (.inl ⟨hT, hq⟩) (fun h ↦ h)]
          exact ht.pool q hT hq
        · rw [e6 q fun e ↦ hI.pub.itStatics (e ▸ hq),
            call_keeps_fixed hh hBf hkm hso hcallS (.inr (.inr (.inl hq))) (fun h ↦ h)]
          exact hstat ht.keep hT hq
    exact done_of (sh := sh) hkm ht.keep.same ht.keep.frame hst hsv.2 hso
      (fun q hq ↦ callee_low hf ht.rsp hSi hq) (fun _ hq ↦ hq.elim) hval e5 e6 (fun q hq ↦ .inl hq)
      (fun q hq _ ↦ e6 q fun e ↦ hq (.inl e))
      (fun s hs ↦ (hsl2 s hs).of_agree fun i hi ↦ by
        have := hsl8 s (hhs s hs)
        rw [add_add_ofNat]
        exact e6 _ (hfrIt (by omega)))
      e7 (fun hT ↦ (hpa hT).1) (fun hT ↦ (hpa hT).2) e1 e2 (e3.trans hdf2) e4
  · -- no task
    have hkd1 : Kept sh.data.dmem s1.data.dmem := fun q hq ↦ by rw [hd1]; exact h.keep.kept q hq
    have hsl1 : ∀ s ∈ K.hslots, WordAt s1.data.dmem (c.base + BitVec.ofNat 64 s.1) s.2.1
        (s.2.2.eval c sh.data).toNat := fun s hs ↦ by rw [hd1]; exact h.keep.slots s hs
    have hff1 : ∀ o, frameFree K o 8 = true → ∀ i < 8,
        s1.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) =
          sh.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) := fun o hf i hi ↦ by
      have hf' := hf
      simp only [frameFree, Bool.and_eq_true, decide_eq_true_eq] at hf'
      rw [hd1]
      exact frame_same hI h.keep (by omega) (by omega) (offSlots_of_free hI.fr hsl hf hi)
    have hsl1' : ∀ s ∈ K.hslots, s.2.1 = 8 → WordAt s1.data.dmem (c.base + BitVec.ofNat 64 s.1) 8
        (s.2.2.eval c sh.data).toNat := fun s hs h8 ↦ by rw [← h8]; exact hsl1 s hs
    refine Eventually.bind (clear_step hp hh I.okItR I.wE I.okE hpc1 hrsp1
      (fun hq ↦ hkd1 _ (hq.elim (hI.stkMapped _) fun h ↦ hI.mapped _ (DispPool.shared_of_fixed h)))
      (fun h ↦ itW_of hh h hsl1' hff1) hregs1 hsl1' hff1) fun s3 h3 ↦ .done _ (.inr ⟨σc, lines, ?_⟩)
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h3
    have hpa : 2 ≤ c.X.T → (PoolAt c.X.p c.X.wp c.X.T s3.data.dmem ∧
        ∃ v, entryClosed ≤ v ∧ WordAt s3.data.dmem (c.X.p + BitVec.ofNat 64 poolEntry) 8 v) ∧
        ∀ q, InRange c.X.wp (workerBytes * c.X.T) q → s3.data.dmem.get? q = sh.data.dmem.get? q :=
      fun hT ↦ pool_of_agree hh hT fun q hq ↦ by
        have PP := hI.pool hT
        rcases hq with hq | hq
        · rw [e6 q fun e ↦ PP.itApart (e ▸ hq), hd1]
          exact h.pool q hT hq
        · rw [e6 q fun e ↦ hI.pub.itStatics (e ▸ hq), hd1]
          exact hstat h.keep hT hq
    exact done_of (m := sh.data) (m' := sh.data) (S := 0) (X := fun _ ↦ False) (Bf := Bf) (sh := sh)
      (fun _ h ↦ h) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (rtStep_refl hI) (fun _ _ h ↦ h)
      (fun _ _ ↦ rfl) (fun q hq ↦ absurd (show _ < 0 from hq) (Nat.not_lt_zero _))
      (fun _ hq ↦ hq.elim) (hempty hn0) (fun q hq ↦ e5 q (hkd1 q hq)) (W3 := PubSet K c sh.data)
      (fun q hq ↦ (e6 q fun e ↦ hq (.inl e)).trans (by rw [hd1]; exact h.keep.same q hq))
      (fun _ h ↦ h)
      (fun q hq hin ↦ (e6 q fun e ↦ hq (.inl e)).trans (by rw [hd1]; exact h.keep.frame q hq hin))
      (fun s hs ↦ (hsl1 s hs).of_agree fun i hi ↦ by
        have := hsl8 s (hhs s hs)
        rw [add_add_ofNat]
        exact e6 _ (hfrIt (by omega)))
      e7 (fun hT ↦ (hpa hT).1) (fun hT ↦ (hpa hT).2) e1 e2 (e3.trans hdf1) e4

/-- **The publication.** -/
theorem pub_specK (D : DispCode code K) (k : Nat) (c : DispCtx) (n Sd Sw : Nat) :
    PubSpecK D k c n Sd Sw := by
  intro hp hSd hSw hwake lines σc st hh
  refine Eventually.bind (head_step D.H hp hh) fun s1 h1 ↦ ?_
  rcases h1 with hi | hpl
  · exact .done _ (.inr hi)
  · exact (pool_drain D hp hh hSd hSw hwake hpl).mono fun _ h ↦ .inl h.1

/-- **A dispatch**, stopping only where its calls do. -/
theorem disp_specKIn (Stp : MachineState → Prop) (D : DispCode code K) (I : InlCode code K D.rs)
    (k : Nat) (c : DispCtx) (n Sd Si Sw : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreD PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) :
    DispSpecKIn Stp D I k c n Sd Si Sw Bf Val PreD PreI := by
  intro hp hSd hSi hSw hwake lines σc st hBf hdrain hpreD htr hpreI hempty hh
  refine Eventually.bind (head_step D.H hp hh) fun s1 h1 ↦ ?_
  rcases h1 with hi | hpl
  · exact inl_done D I hp hh hBf hSi htr hpreI hempty hi
  · exact Eventually.bind (pool_drain D hp hh hSd hSw hwake hpl) fun s2 h2 ↦
      pool_done D hp hh hBf hSd hdrain hpreD h2.1 h2.2.1 h2.2.2

/-- **A dispatch.** -/
theorem disp_specK (D : DispCode code K) (I : InlCode code K D.rs) (k : Nat) (c : DispCtx)
    (n Sd Si Sw : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreD PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) :
    DispSpecK D I k c n Sd Si Sw Bf Val PreD PreI :=
  disp_specKIn AtStop D I k c n Sd Si Sw Bf Val PreD PreI

/-- **A dispatch's pool path**, stopping only where `drain` does. -/
theorem disp_spec_poolKIn (Stp : MachineState → Prop) (D : DispCode code K) (k : Nat) (c : DispCtx)
    (n Sd Sw : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) :
    DispSpecPoolKIn Stp D k c n Sd Sw Bf Val PreD := by
  intro hp hSd hSw hwake lines σc st hBf hdrain hpreD hh
  refine Eventually.bind (head_step D.H hp hh) fun s1 h1 ↦ ?_
  rcases h1 with hi | hpl
  · exact .done _ (.inr (.inr hi))
  · exact Eventually.bind (pool_drain D hp hh hSd hSw hwake hpl) fun s2 h2 ↦
      (pool_done D hp hh hBf hSd hdrain hpreD h2.1 h2.2.1 h2.2.2).mono fun _ h ↦
        h.elim .inl fun h' ↦ .inr (.inl h')

/-- **A dispatch's pool path.** -/
theorem disp_spec_poolK (D : DispCode code K) (k : Nat) (c : DispCtx) (n Sd Sw : Nat)
    (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) :
    DispSpecPoolK D k c n Sd Sw Bf Val PreD :=
  disp_spec_poolKIn AtStop D k c n Sd Sw Bf Val PreD

end

#guard_axioms pub_specK
#guard_axioms disp_specKIn
#guard_axioms disp_specK
#guard_axioms disp_spec_poolKIn
#guard_axioms disp_spec_poolK
#guard_axioms tramp_scratchRet

end ProverX64V3Clmul.DispKit
