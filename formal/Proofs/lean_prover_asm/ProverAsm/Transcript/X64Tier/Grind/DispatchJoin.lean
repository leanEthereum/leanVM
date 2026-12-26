module

public import ProverX64V3Clmul.Pool.GPowers.Exec
public import ProverX64V3Clmul.Pool.Fixups.Common
public import ProverX64V3Clmul.Trace.Common
public import ProverX64V3Clmul.Runtime.Join
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Pool.GPowers.Exec
public meta import ProverX64V3Clmul.Trace.Common
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind
import ProverAsm.Heavy

/-!
# `grind`'s window dispatch: the locks' release, from the end of the wait to directive 259

After the wait (directive 213) no worker is left. The site takes the panic lock (R14 reloaded from `F + 56`,
`IN_TASK`'s address), takes the payload, releases the panic lock, releases the dispatch lock (its
address the guard's word at `F + 16`, its "was panicking" flag the byte at `F + 12`), finds no payload, and is at
`.LBB151_77` (directive 259), with R12 the `Pool` `p` and the frame at `F` (RSP).

The walk starts from `joinS`: region 0 the frame's `672` bytes, region 1 the `Pool` (R12), region 2 `GLOBAL_PANIC_COUNT`
(read-only); the frame's word at `F + 16` the `Pool`'s byte `536`. The slow paths (`lock_contended`, a panic in
progress, a poisoned lock, a futex wake on unlock, a payload) are cuts; under `Held` none is
taken. Both values of the "was panicking" flag reach directive 259 the same way, so the flag
needs no hypothesis.

`release_spec` is the segment's contract: to directive 259 with R14 `IN_TASK`'s address, RSP, R15 and
RBP kept, memory changed only in the `Pool` at the release's offsets (`FreeOff`), both locks' futex
words and the payload `0`.
-/

namespace ProverAsm.Transcript.X64Tier.Grind.Join

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Transcript.ProverStateGrind (code)
open ProverX64V3Clmul.Trace (eval_load add_ofNat_zero ofNat_toNat' get?_of_unwritten apart_symm add_ofInt_zero)

@[expose] public section

/-- The release's cuts: the dispatch's end (259) and the slow paths. -/
def joinCuts : List Nat := [259, 326, 335, 342, 349, 361, 372, 380, 452, 473, 501]

/-- At the end of the wait: region 0 the frame, region 1 the `Pool` (R12, and the frame's word at
`F + 16`, the dispatch lock), region 2 `GLOBAL_PANIC_COUNT` (read-only). -/
def joinS : SState :=
  initRo [2] [672, 640, 8] [(.rsp, .ptr 0 0), (.r12, .ptr 1 0)] [(globalPanicCountLabel, 2)] [] [(.load 0 16 8, 1, 536)]

end

set_option Elab.async false

sym_walk wJoin := run code (jumpTable code) joinCuts 213 joinS

@[expose] public section

/-! ## The conditions of the slow paths -/

/-- A panic in progress (`GLOBAL_PANIC_COUNT`'s count not `0`). -/
def cGpc : SBool :=
  (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 2 0 8) (.lit 1))
    (.bin .shl .W64 (.load 2 0 8) (.lit 1))) (.lit 0)).not

/-- The panic lock free (its `cmpxchg` from `0` succeeds). -/
def cPanicLock : SBool := .cmp .eq .W32 (.lit 0) (.load 1 544 4)

/-- The panic lock poisoned. -/
def cPoison : SBool :=
  (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 1 548 1))
    (.un (.zext .W8) .W32 (.load 1 548 1))) (.lit 0)).not

/-- The dispatch lock contended (its word `2`), a futex wake on unlock. -/
def cLock2 : SBool := .cmp .eq .W32 (.load 1 536 4) (.lit 2)

/-- A payload. -/
def cPay : SBool := (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 552 8) (.load 1 552 8)) (.lit 0)).not

/-- The first condition of each slow path's leaf, with its value there. -/
def slow : List (SBool × Bool) :=
  [(cGpc, true), (cPoison, true), (cLock2, true), (cPay, true), (cPanicLock, false)]

/-- What the release writes: both locks' futex words and the payload's first word `0`. -/
def joinMem : List Write := [⟨1, 536, 4, .lit 0⟩, ⟨1, 544, 4, .lit 0⟩, ⟨1, 552, 8, .lit 0⟩]

/-- A leaf at directive 259: RSP the frame, R14 the frame's word at `56` (`IN_TASK`'s address), R15
and RBP kept, the release's writes, all in the `Pool`. -/
def atEnd (lf : Leaf) : Bool :=
  decide (lf.stop = .at 259 ∧ lf.S.reg .rsp = some (.ptr 0 0) ∧ lf.S.reg .r14 = some (.load 0 56 8) ∧
    lf.S.reg .r15 = some (.reg .r15) ∧ lf.S.reg .rbp = some (.reg .rbp) ∧
    lf.S.mem = joinMem) && ProverX64V3Clmul.Trace.writesIn [1] lf.S

/-- A slow path's leaf: its first condition one of `slow`. -/
def onSlow (lf : Leaf) : Bool :=
  match lf.conds with
  | c :: _ => decide (c ∈ slow)
  | [] => false

/-- **The walk from the end of the wait**: each leaf is at directive 259 or on a slow path, and none
is a call. -/
theorem wJoin_leaves : ∀ lv, run code (jumpTable code) joinCuts 213 joinS = some lv →
    lv.all (fun lf ↦ (atEnd lf || onSlow lf) && lf.stop matches .at _) = true := by
  intro lv h
  rw [wJoin] at h
  cases h
  decide +kernel

/-- The `Pool`'s offsets that the release writes. -/
def FreeOff (i : Nat) : Prop := 536 ≤ i ∧ i < 540 ∨ 544 ≤ i ∧ i < 548 ∨ 552 ≤ i ∧ i < 560

theorem findWrite_joinMem {i : Nat} (h : ¬ FreeOff i) : findWrite 1 i joinMem = none := by
  unfold FreeOff at h
  simp only [joinMem, findWrite_cons]
  split_ifs <;> first | omega | rfl

/-- Both locks free, no payload. -/
theorem joinMem_zero : wroteAt 1 536 4 (.lit 0) joinMem = true ∧
    wroteAt 1 544 4 (.lit 0) joinMem = true ∧ wroteAt 1 552 8 (.lit 0) joinMem = true := by
  decide

/-- **The `Pool` at the end of the wait**: the dispatch lock taken, the panic lock free and not poisoned, no payload, the `Pool` data memory
that does not wrap around, and no thread panicking. -/
structure Held [Kraken.Labels] (p : BitVec 64) (d : DataMem) : Prop where
  lock : WordAt d (p + BitVec.ofNat 64 poolDispatchLock) 4 1
  panicFutex : WordAt d (p + BitVec.ofNat 64 poolPanicLock) 4 0
  panicPoison : WordAt d (p + BitVec.ofNat 64 (poolPanicLock + 4)) 1 0
  payload : WordAt d (p + BitVec.ofNat 64 poolPanicPayload) 8 0
  mapped : Mapped d p poolBytes
  nw : NoWrap p poolBytes
  noPanic : NoPanic d
  panicNw : NoWrap (addrOf globalPanicCountLabel) 8

section
variable [Host]

/-- **The locks' release** (directive 213 to 259): under `Held`, the dispatch lock's address in the guard's
word at `F + 16` and `IN_TASK`'s at `F + 56`, the frame, the `Pool` and
`GLOBAL_PANIC_COUNT` apart, R12 the `Pool`: to directive 259 with R14 `IN_TASK`'s
address, RSP, R15 and RBP kept; memory changed only in the `Pool`, there only at the release's offsets
(`FreeOff`), both locks' futex words and the payload `0` after. -/
theorem release_spec {k : Nat} (hp : Placed code k) {F p it : BitVec 64} {st : MachineState} (hj : Held p st.data.dmem)
    (hla : WordAt st.data.dmem (F + 16#64) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat)
    (hit : WordAt st.data.dmem (F + 56#64) 8 it.toNat) (hfm : Mapped st.data.dmem F 672)
    (hfnw : NoWrap F 672) (hP : Apart F 672 p poolBytes)
    (hG : Apart F 672 (addrOf globalPanicCountLabel) 8)
    (hPG : Apart p poolBytes (addrOf globalPanicCountLabel) 8)
    (hpc : st.pc = Host.addrOf (k + 213)) (hrsp : rspOf st.data = F) (hr12 : reg st.data .r12 = p) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 259) ∧ rspOf st'.data = F ∧
      reg st'.data .r14 = it ∧ reg st'.data .r15 = reg st.data .r15 ∧
      reg st'.data .rbp = reg st.data .rbp ∧ st'.data.df = st.data.df ∧
      Kept st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem (InRange p poolBytes) ∧
      (∀ i < poolBytes, ¬ FreeOff i →
        st'.data.dmem.get? (p + BitVec.ofNat 64 i) = st.data.dmem.get? (p + BitVec.ofNat 64 i)) ∧
      WordAt st'.data.dmem (p + BitVec.ofNat 64 poolDispatchLock) 4 0 ∧
      WordAt st'.data.dmem (p + BitVec.ofNat 64 poolPanicLock) 4 0 ∧
      WordAt st'.data.dmem (p + BitVec.ofNat 64 poolPanicPayload) 8 0) st := by
  let env : Env := { Env.ofMachine st.data [(F, 672), (p, poolBytes), (addrOf globalPanicCountLabel, 8)] with roRegions := [2] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hfnw⟩, ⟨hj.mapped, hj.nw⟩, ⟨hj.noPanic.1, hj.panicNw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact hP
      · exact hG
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm hP
      · exact hPG
  -- The words the walk reads.
  have L544 : env.load 1 544 4 = BitVec.ofNat 64 0 := eval_load hj.panicFutex
  have L548 : env.load 1 548 1 = BitVec.ofNat 64 0 := eval_load hj.panicPoison
  have L536 : env.load 1 536 4 = BitVec.ofNat 64 1 := eval_load hj.lock
  have L552 : env.load 1 552 8 = BitVec.ofNat 64 0 := eval_load hj.payload
  have Lg : env.load 2 0 8 = BitVec.ofNat 64 0 := eval_load (by
    show WordAt _ (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
    rw [add_ofNat_zero]; exact hj.noPanic)
  have L16 : env.load 0 16 8 = p + BitVec.ofNat 64 poolDispatchLock := (eval_load hla).trans (ofNat_toNat' _)
  have L56 : env.load 0 56 8 = it := (eval_load hit).trans (ofNat_toNat' _)
  have hm0 : Match env joinS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · exact hrsp.trans (add_ofInt_zero F).symm
    · exact hr12.trans (add_ofInt_zero p).symm
    · exact L16
  -- The slow paths' first conditions are false here.
  have hslow : ∀ c ∈ slow, c.1.eval env ≠ c.2 := by
    intro c hc
    simp only [slow, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · simp only [cGpc, SBool.eval, Sym.eval, Lg]; decide
    · simp only [cPoison, SBool.eval, Sym.eval, L548]; decide
    · simp only [cLock2, SBool.eval, Sym.eval, L536]; decide
    · simp only [cPay, SBool.eval, Sym.eval, L552]; decide
    · simp only [cPanicLock, SBool.eval, Sym.eval, L544]; decide
  have hb1 : env.regions[1]? = some (p, poolBytes) := rfl
  have hall := List.all_eq_true.mp (wJoin_leaves _ wJoin)
  refine walk_cases hp wJoin hwf (fun lf hlf ↦ ?_) hpc hm0 fun lf hlf st' ⟨hm2, hc, hpc2⟩ ↦ ?_
  · have h := hall lf hlf
    simp only [Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    revert h
    cases lf.stop <;> simp [Stop.RetOk]
  have h := hall lf hlf
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.1 with hend | hsl
  · simp only [atEnd, Bool.and_eq_true, decide_eq_true_eq] at hend
    obtain ⟨⟨hst, hs5, hr14, hr15', hbp5, hmem5⟩, hw5⟩ := hend
    rw [hst] at hpc2
    have hz : ∀ {o n : Nat}, o + n ≤ poolBytes → n ≤ 8 → wroteAt 1 o n (.lit 0) lf.S.mem = true →
        WordAt st'.data.dmem (p + BitVec.ofNat 64 o) n 0 := fun hon hn hwr ↦
      ProverX64V3Clmul.Pool.Fixups.wordAt_of_write hm2 hb1 hon (wroteAt_get hwr) (x := 0) rfl
        (Nat.pow_pos (by decide)) hn
    obtain ⟨z536, z544, z552⟩ := joinMem_zero
    rw [← hmem5] at z536 z544 z552
    refine .done _ ⟨hpc2, (hm2.regs .rsp _ hs5).trans (add_ofInt_zero F), (hm2.regs .r14 _ hr14).trans L56,
      hm2.regs .r15 _ hr15', hm2.regs .rbp _ hbp5, hm2.df, fun q hq ↦ hm2.kept_ro hwf q hq,
      fun q hq ↦ ?_, fun i hi hJ ↦ ?_, hz (by decide) (by decide) z536, hz (by decide) (by decide) z544,
      hz (by decide) (by decide) z552⟩
    · exact get?_of_unwritten hm2 hwf hw5 fun r hr b sz hb hin ↦ by
        rw [List.mem_singleton] at hr; subst hr; rw [hb1] at hb; cases hb; exact hq hin
    · have := hm2.mem 1 p poolBytes hb1 i hi
      unfold memByte at this
      rw [hmem5, findWrite_joinMem hJ] at this
      exact this
  · unfold onSlow at hsl
    revert hc hsl
    cases lf.conds with
    | nil => intro _ h; cases h
    | cons c cs =>
      intro hc hsl
      obtain ⟨hc1, -⟩ := hc
      exact absurd hc1 (hslow c (of_decide_eq_true hsl))

end

end

#guard_axioms release_spec

end ProverAsm.Transcript.X64Tier.Grind.Join
