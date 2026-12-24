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
# `grind`'s window dispatch: the join, from `drain`'s return to directive 259

After `drain(p)` returns (directive 195, `.Ltmp3240`) the dispatch runs the join that
`ProverX64V3Clmul.Runtime.Join` lists, with R12 the `Pool` `p`, RBP `CLOSED` (`2^63`) and the frame
at `F` (RSP): `entry`'s read, then from the `CLOSED` loop (`.LBB151_31`, directive 197) `CLOSED`
set, the spin on `exited` (directive 208), the panic lock taken (R14 reloaded from `F + 56`,
`IN_TASK`'s address), the payload taken, the panic lock released, the dispatch lock released (its
address the guard's word at `F + 16`, its "was panicking" flag the byte at `F + 12`), no payload, to
`.LBB151_77` (directive 259).

The walks start from `joinS`: region 0 the frame's `680` bytes from `F - 8` (frame offset `o` is
region offset `o + 8`), region 1 the `Pool` (R12), region 2 `GLOBAL_PANIC_COUNT` (read-only); the
frame's word at `F + 16` the `Pool`'s byte `536`. The slow paths (`lock_contended`, a panic in
progress, a poisoned lock, a futex wake on unlock, a payload) are cuts; under `JoinAt` none is
taken. Both values of the "was panicking" flag reach directive 259 the same way, so the flag
needs no hypothesis.

`join_spec` is the segment's contract: to directive 259 with R14 `IN_TASK`'s address, RSP, R15 and
RBP kept, memory changed only in the `Pool` at the join's offsets (`JoinOff`), both locks' futex
words and the payload `0`.
-/

namespace ProverAsm.Transcript.X64Tier.Grind.Join

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Transcript.ProverStateGrind (code)
open ProverX64V3Clmul.Trace (eval_load add_ofNat_zero ofNat_toNat' get?_of_unwritten apart_symm)

@[expose] public section

/-- The join's cuts: as `Disp.cuts`, the lock (153), `drain`'s call (191) and return (195), the
`CLOSED` loop (197), the spin (208), the dispatch's end (259), the wake loop (280, 290, 297, 309),
and the slow paths. -/
def joinCuts : List Nat :=
  [153, 191, 195, 197, 208, 259, 280, 290, 297, 309, 314, 318, 326, 335, 342, 349, 361, 372, 380, 452,
    465, 473, 501]

/-- At `drain`'s return: region 0 the frame, region 1 the `Pool` (R12, and the frame's word at
`F + 16`, the dispatch lock), region 2 `GLOBAL_PANIC_COUNT` (read-only); RBP `CLOSED`. -/
def joinS : SState :=
  initRo [2] [680, 640, 8] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0), (.rbp, .lit 9223372036854775808)]
    [(globalPanicCountLabel, 2)] [] [(.load 0 24 8, 1, 536)]

/-- At the `CLOSED` loop: as `joinS`, RAX `entry`. -/
def joinS1 : SState :=
  initRo [2] [680, 640, 8]
    [(.rsp, .ptr 0 8), (.r12, .ptr 1 0), (.rbp, .lit 9223372036854775808), (.rax, .load 1 256 8)]
    [(globalPanicCountLabel, 2)] [] [(.load 0 24 8, 1, 536)]

end

set_option Elab.async false

sym_walk wJoin0 := run code (jumpTable code) joinCuts 195 joinS
sym_walk wJoin := run code (jumpTable code) joinCuts 197 joinS1

@[expose] public section

/-- At the `CLOSED` loop: RSP, R12, RBP as at `drain`'s return, RAX `entry`, R15 kept, nothing
written. -/
theorem wJoin0_S : wJoin0.S0.reg .rsp = some (.ptr 0 8) ∧ wJoin0.S0.reg .r12 = some (.ptr 1 0) ∧
    wJoin0.S0.reg .rbp = some (.lit 9223372036854775808) ∧
    wJoin0.S0.reg .rax = some (.load 1 256 8) ∧ wJoin0.S0.reg .r15 = some (.reg .r15) ∧
    wJoin0.S0.mem = [] := by
  heavy_decide

/-! ## The conditions of the slow paths -/

/-- A panic in progress (`GLOBAL_PANIC_COUNT`'s count not `0`). -/
def cGpc : SBool :=
  (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 2 0 8) (.lit 1))
    (.bin .shl .W64 (.load 2 0 8) (.lit 1))) (.lit 0)).not

/-- The panic lock free (its `cmpxchg` from `0` succeeds). -/
def cPanicLock : SBool := .cmp .eq .W32 (.lit 0) (.load 1 544 4)

/-- `exited` is the joined count (`entry` without `CLOSED`). -/
def cExit : SBool := .cmp .eq .W64 (.load 1 384 8)
  (.bin .bzhi .W64 (.load 1 256 8)
    (.bin .merge .W8 (.bin .or .W64 (.load 1 256 8) (.lit 9223372036854775808)) (.lit 63)))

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
  [(cGpc, true), (cPoison, true), (cLock2, true), (cPay, true), (cPanicLock, false), (cExit, false)]

/-- What the join writes: both locks' futex words and the payload's first word `0`, `entry` with
`CLOSED` set. -/
def joinMem : List Write :=
  [⟨1, 536, 4, .lit 0⟩, ⟨1, 544, 4, .lit 0⟩, ⟨1, 552, 8, .lit 0⟩,
    ⟨1, 256, 8, .bin .or .W64 (.load 1 256 8) (.lit 9223372036854775808)⟩]

/-- A leaf at directive 259: RSP the frame, R14 the frame's word at `56` (`IN_TASK`'s address), R15
and RBP kept, the join's writes, all in the `Pool`. -/
def atEnd (lf : Leaf) : Bool :=
  decide (lf.stop = .at 259 ∧ lf.S.reg .rsp = some (.ptr 0 8) ∧ lf.S.reg .r14 = some (.load 0 64 8) ∧
    lf.S.reg .r15 = some (.reg .r15) ∧ lf.S.reg .rbp = some (.lit 9223372036854775808) ∧
    lf.S.mem = joinMem) && ProverX64V3Clmul.Trace.writesIn [1] lf.S

/-- A slow path's leaf: its first condition one of `slow`. -/
def onSlow (lf : Leaf) : Bool :=
  match lf.conds with
  | c :: _ => decide (c ∈ slow)
  | [] => false

/-- **The walk from the `CLOSED` loop**: each leaf is at directive 259 or on a slow path, and none
is a call. -/
theorem wJoin_leaves : ∀ lv, run code (jumpTable code) joinCuts 197 joinS1 = some lv →
    lv.all (fun lf ↦ (atEnd lf || onSlow lf) && lf.stop matches .at _) = true := by
  intro lv h
  rw [wJoin] at h
  cases h
  heavy_decide

/-- The join's writes in the `Pool`: `JoinOff`'s offsets. -/
theorem findWrite_joinMem {i : Nat} (h : ¬ JoinOff i) : findWrite 1 i joinMem = none := by
  unfold JoinOff at h
  simp only [joinMem, findWrite_cons]
  split_ifs <;> first | omega | rfl

/-- Both locks free, no payload. -/
theorem joinMem_zero : wroteAt 1 536 4 (.lit 0) joinMem = true ∧
    wroteAt 1 544 4 (.lit 0) joinMem = true ∧ wroteAt 1 552 8 (.lit 0) joinMem = true := by
  decide

/-- The frame's word at `o`, as a region-0 word at `o + 8`. -/
theorem frame_addr (F : BitVec 64) (o : Nat) :
    F - 8#64 + BitVec.ofNat 64 (o + 8) = F + BitVec.ofNat 64 o := by
  rw [BitVec.ofNat_add, show BitVec.ofNat 64 8 = 8#64 from rfl, BitVec.add_comm (BitVec.ofNat 64 o),
    ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem rsp8 (F : BitVec 64) : F - 8#64 + BitVec.ofInt 64 8 = F := by
  rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]

section
variable [Host]

/-- **The join** (directive 195 to 259): under `JoinAt`, the dispatch lock's address in the guard's
word at `F + 16` and `IN_TASK`'s at `F + 56`, the frame (`680` bytes from `F - 8`), the `Pool` and
`GLOBAL_PANIC_COUNT` apart, R12 the `Pool` and RBP `CLOSED`: to directive 259 with R14 `IN_TASK`'s
address, RSP, R15 and RBP kept; memory changed only in the `Pool`, there only at the join's offsets
(`JoinOff`), both locks' futex words and the payload `0` after. -/
theorem join_spec {k : Nat} (hp : Placed code k) {F p it : BitVec 64} {d : DataMem} (hj : JoinAt p d)
    (hla : WordAt d (F + 16#64) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat)
    (hit : WordAt d (F + 56#64) 8 it.toNat) (hfm : Mapped d (F - 8#64) 680)
    (hfnw : NoWrap (F - 8#64) 680) (hP : Apart (F - 8#64) 680 p poolBytes)
    (hG : Apart (F - 8#64) 680 (addrOf globalPanicCountLabel) 8)
    (hPG : Apart p poolBytes (addrOf globalPanicCountLabel) 8) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 195)) (hrsp : rspOf st.data = F) (hr12 : reg st.data .r12 = p)
    (hrbp : reg st.data .rbp = BitVec.ofNat 64 (2 ^ 63)) (hd : st.data.dmem = d) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 259) ∧ rspOf st'.data = F ∧
      reg st'.data .r14 = it ∧ reg st'.data .r15 = reg st.data .r15 ∧
      reg st'.data .rbp = BitVec.ofNat 64 (2 ^ 63) ∧ st'.data.df = st.data.df ∧
      Kept d st'.data.dmem ∧ SameOutside d st'.data.dmem (InRange p poolBytes) ∧
      (∀ i < poolBytes, ¬ JoinOff i →
        st'.data.dmem.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) ∧
      WordAt st'.data.dmem (p + BitVec.ofNat 64 poolDispatchLock) 4 0 ∧
      WordAt st'.data.dmem (p + BitVec.ofNat 64 poolPanicLock) 4 0 ∧
      WordAt st'.data.dmem (p + BitVec.ofNat 64 poolPanicPayload) 8 0) st := by
  subst hd
  -- The walks' environment at a state of memory `st.data.dmem`.
  let envOf : MachineData → Env := fun m ↦ { Env.ofMachine m [(F - 8#64, 680), (p, poolBytes),
    (addrOf globalPanicCountLabel, 8)] with roRegions := [2] }
  have hwfOf : ∀ m : MachineData, m.dmem = st.data.dmem → (envOf m).WFRo := fun m hm ↦ by
    refine Env.wf_of_ro (env := envOf m) ⟨⟨by show Mapped m.dmem _ _; rw [hm]; exact hfm, hfnw⟩,
      ⟨by show Mapped m.dmem _ _; rw [hm]; exact hj.mapped, hj.nw⟩,
      ⟨by show Mapped m.dmem _ _; rw [hm]; exact hj.noPanic.1, hj.panicNw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
      simp only [envOf, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact hP
      · exact hG
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm hP
      · exact hPG
  -- The words the walks read, in memory `st.data.dmem`.
  have L : ∀ m : MachineData, m.dmem = st.data.dmem →
      (envOf m).load 1 256 8 = BitVec.ofNat 64 0 ∧ (envOf m).load 1 384 8 = BitVec.ofNat 64 0 ∧
      (envOf m).load 1 544 4 = BitVec.ofNat 64 0 ∧ (envOf m).load 1 548 1 = BitVec.ofNat 64 0 ∧
      (envOf m).load 1 536 4 = BitVec.ofNat 64 1 ∧ (envOf m).load 1 552 8 = BitVec.ofNat 64 0 ∧
      (envOf m).load 2 0 8 = BitVec.ofNat 64 0 ∧
      (envOf m).load 0 24 8 = BitVec.ofNat 64 (p + BitVec.ofNat 64 poolDispatchLock).toNat ∧
      (envOf m).load 0 64 8 = BitVec.ofNat 64 it.toNat := fun m hm ↦ by
    have hw : ∀ {a : BitVec 64} {n v : Nat}, WordAt st.data.dmem a n v → WordAt (envOf m).mem0 a n v :=
      fun h ↦ by show WordAt m.dmem _ _ _; rw [hm]; exact h
    exact ⟨eval_load (hw hj.entry), eval_load (hw hj.exited), eval_load (hw hj.panicFutex),
      eval_load (hw hj.panicPoison), eval_load (hw hj.lock), eval_load (hw hj.payload),
      eval_load (hw (show WordAt _ (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0 by
                         rw [add_ofNat_zero]; exact hj.noPanic)),
      eval_load (hw (show WordAt _ (F - 8#64 + BitVec.ofNat 64 (16 + 8)) 8 _ by
                         rw [frame_addr]; exact hla)),
      eval_load (hw (show WordAt _ (F - 8#64 + BitVec.ofNat 64 (56 + 8)) 8 _ by
                         rw [frame_addr]; exact hit))⟩
  -- From `drain`'s return to the `CLOSED` loop: `entry`'s read.
  have hm0 : Match (envOf st.data) joinS st.data := by
    obtain ⟨-, -, -, -, -, -, -, h24, -⟩ := L st.data rfl
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · show rspOf st.data = F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, rsp8]
    · show reg st.data .r12 = p + BitVec.ofInt 64 0
      rw [hr12, ProverX64V3Clmul.Trace.add_ofInt_zero]
    · exact hrbp
    · show (envOf st.data).load 0 24 8 = p + BitVec.ofInt 64 536
      rw [h24, ofNat_toNat']; rfl
  obtain ⟨hs0, h120, hbp0, hax0, h150, hmem0⟩ := wJoin0_S
  refine walk_then hp wJoin0 (hwfOf _ rfl) ⟨trivial, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d1, pc1⟩ ⟨hm1, -, hpc1⟩
  have hd1 : d1.dmem = st.data.dmem := hm1.dmem_eq_ro (hwfOf _ rfl) hmem0
  obtain ⟨L256, L384, L544, L548, L536, L552, Lg, L24, L64⟩ := L d1 hd1
  have L256' := (L st.data rfl).1
  have hwf1 := hwfOf d1 hd1
  have hr15 : reg d1 .r15 = reg st.data .r15 := hm1.regs .r15 _ h150
  have hm1' : Match (envOf d1) joinS1 d1 := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · exact (hm1.regs .rsp _ hs0).trans rfl
    · exact (hm1.regs .r12 _ h120).trans rfl
    · exact hm1.regs .rbp _ hbp0
    · exact (hm1.regs .rax _ hax0).trans (L256'.trans L256.symm)
    · show (envOf d1).load 0 24 8 = p + BitVec.ofInt 64 536
      rw [L24, ofNat_toNat']; rfl
  -- The slow paths' first conditions are false here.
  have hslow : ∀ c ∈ slow, c.1.eval (envOf d1) ≠ c.2 := by
    intro c hc
    simp only [slow, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [cGpc, SBool.eval, Sym.eval, Lg]; decide
    · simp only [cPoison, SBool.eval, Sym.eval, L548]; decide
    · simp only [cLock2, SBool.eval, Sym.eval, L536]; decide
    · simp only [cPay, SBool.eval, Sym.eval, L552]; decide
    · simp only [cPanicLock, SBool.eval, Sym.eval, L544]; decide
    · simp only [cExit, SBool.eval, Sym.eval, L384, L256]; decide
  have hb1 : (envOf d1).regions[1]? = some (p, poolBytes) := rfl
  have hall := List.all_eq_true.mp (wJoin_leaves _ wJoin)
  refine walk_cases hp wJoin hwf1 (fun lf hlf ↦ ?_) hpc1 hm1' fun lf hlf st' ⟨hm2, hc, hpc2⟩ ↦ ?_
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
    refine .done _ ⟨hpc2, (hm2.regs .rsp _ hs5).trans (rsp8 F),
      (hm2.regs .r14 _ hr14).trans (by show (envOf d1).load 0 64 8 = it; rw [L64, ofNat_toNat']),
      (hm2.regs .r15 _ hr15').trans hr15, hm2.regs .rbp _ hbp5, hm2.df.trans hm1.df,
      fun q hq ↦ hm2.kept_ro hwf1 q (by show (d1.dmem.get? q).isSome; rw [hd1]; exact hq),
      fun q hq ↦ ?_, fun i hi hJ ↦ ?_, hz (by decide) (by decide) z536, hz (by decide) (by decide) z544,
      hz (by decide) (by decide) z552⟩
    · rw [get?_of_unwritten hm2 hwf1 hw5 fun r hr b sz hb hin ↦ by
        rw [List.mem_singleton] at hr; subst hr; rw [hb1] at hb; cases hb; exact hq hin]
      show d1.dmem.get? q = _
      rw [hd1]
    · have := hm2.mem 1 p poolBytes hb1 i hi
      unfold memByte at this
      rw [hmem5, findWrite_joinMem hJ] at this
      rw [this]
      show d1.dmem.get? _ = _
      rw [hd1]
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

#guard_axioms join_spec

end ProverAsm.Transcript.X64Tier.Grind.Join
