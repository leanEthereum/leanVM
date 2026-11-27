/-
  Rv64mc.Proof.Layout.FlushesJumpTailT

  The second half of `flushes_jump` (function 191), from the block `alloc` returned to the return. It is
  `flushes_set`'s second half (`FlushesSetT.p19`, `p44`, `p84`) at this template's labels, with `bytecode`'s other
  arguments and three `prod`/`memory_cols` pairs, each over a static column of one word, in place of one over two.
  The frame (176 bytes, `self` at `top - 168`, the slots at `top - 120` to `top - 48`) and the stores are
  `flushes_set`'s, so `FlushesSetT`'s lemmas (`fstep`, `pstep`, `cpb_ok`, `fin_ok`) carry the invariants.

  ## Main results

  * `mc_pre1`, `p172`, `p158`, `p144`, `p104`, `p79`
-/

import Rv64mc.Proof.Layout.FlushesSetT
import Rv64mc.Gen.Tmpl.Verifier.Layout.FlushesJump

namespace Rv64mc.Proof.Layout.FlushesJumpTailT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.FlushesBuildT (FInv)
open Rv64mc.Proof.Layout.StateDerivedT (top_sub)
open Rv64mc.Proof.Layout.FlushesSetT (PreT PostT OutT cs Hi MCPre MCPost BCPre BCPost Above Above.mono fstep fin_ok
  pstep cpb_ok cpb fnat self_nat)
open Rv64mc.Gen.Verifier.Layout.FlushesJump (Link tmpl)

variable {env : Env}

/-- **`memory_cols`' precondition** at a call with one static column `c`: `self`, the product at `top - 48`. -/
theorem mc_pre1 {m M : MachineState} {top : Word} {R' : Reg → Word} {N : Nat} {c : Word}
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hF : FInv env m (top + 18446744073709551448#64) N M) (hD : FormT env M (top + 18446744073709551568#64))
    (hcw : inWindow c 8 = true) (hca : c.toNat % 8 = 0)
    (r2 : R' .x2 = top + 18446744073709551440#64) (r10 : R' .x10 = top + 18446744073709551448#64)
    (r11 : R' .x11 = top + 18446744073709551568#64) (r13 : R' .x13 = c) (r14 : R' .x14 = 1#64) :
    MCPre env R' M := by
  have htl := hW.top_le
  obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
  have q48 := top_sub (top := top) (c := 18446744073709551568#64) (k := 48) rfl (by omega)
  unfold MCPre MemoryColsT.PreT
  rw [r2, r10, r11, r13, r14]
  refine ⟨hF.flushesT ⟨by omega, by omega⟩, by omega, hF.1, ⟨by omega, by omega⟩, hD, by decide,
    by simpa using hcw, hca⟩

/-- The invariant at the heads of the parts after `bytecode`: the registers, the saved words, `FInv`, and the product
    at `top - 48` a `Form`. -/
def At (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState)
    (N : Nat) : Prop :=
  R .x2 = top + 18446744073709551440#64 ∧ R .x8 = regs .x10 ∧ Hi regs R ∧
    MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M ∧ FInv env m (top + 18446744073709551448#64) N M ∧
    FormT env M (top + 18446744073709551568#64)

set_option rv_sym.heap true in
/-- **From label 172** (pc 345): the last `memory_cols`, the copy to `sret`, the return. -/
theorem p172 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 176 + needM ≤ need)
    (hmc : HoldsT env p L.memoryCols.idx needM (MCPre env) (MCPost env) PairT.OutT AbortStop)
    (hcw : inWindow (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo) 8 = true)
    (hca : (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo).toNat % 8 = 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M N, At env top ret regs m R M N →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 345, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N hA
  obtain ⟨r2, r8, hH, hM, hF, hD⟩ := hA
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  replace hD : True → FormT env M (top + 18446744073709551568#64) := fun _ => hD
  rv_introT r2
  rv_symT hp with [hL, hnM] using [hmc]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · exact mc_pre1 hW h16 hlim (hF trivial) (hD trivial) hcw hca rfl rfl rfl rfl rfl
  all_goals
    have hP : FlushesFormT env m1 (top + 18446744073709551448#64) ∧
        PairFootT.Grows env M m1 (top + 18446744073709551448#64) := by
      unfold MCPost MemoryColsFootT.PostF at hret1_16; exact ⟨hret1_16.1.1, hret1_16.2⟩
    obtain ⟨M1, F1⟩ := fstep hW hlim (hM trivial) (hF trivial) hret1_14 rfl hret1_17 hret1_15 hP.1 hP.2
    obtain ⟨-, -, -, t1, t2, t3, -⟩ := id M1
  · exact t1
  · obtain ⟨hPo, hFr, hSt⟩ := fin_ok hW hlim hpre h2 M1 F1
    rw [r8]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hFr, hSt, hPo _⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]; exact t2
    · rw [Tactic.rf_get_x9]; exact t3
    · rw [Tactic.rf_get_x18]; exact k18
    · rw [Tactic.rf_get_x19]; exact k19
    · rw [Tactic.rf_get_x20]; exact k20
    · rw [Tactic.rf_get_x21]; exact k21
    · rw [Tactic.rf_get_x22]; exact k22
    · rw [Tactic.rf_get_x23]; exact k23
    · rw [Tactic.rf_get_x24]; exact k24
    · rw [Tactic.rf_get_x25]; exact k25
    · rw [Tactic.rf_get_x26]; exact k26
    · rw [Tactic.rf_get_x27]; exact k27
  · simp only [MachineState.code_setMem]; rw [hret1_17]; exact (hM trivial).2.1

/-- **A `prod` into `top - 48`**: the invariant carried. -/
theorem prod48 {m M m2 : MachineState} {top ret : Word} {regs R2 : Reg → Word} {N : Nat}
    {f : LeanVM.Protocol.Verifier.Form} (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M) (hF : FInv env m (top + 18446744073709551448#64) N M)
    (h2 : env.Frame (top + 18446744073709551440#64) (Term.Out R2 M) M m2)
    (r2 : R2 .x10 = top + 18446744073709551568#64)
    (e : FormIn (env.next M) (env.next m2) m2 (top + 18446744073709551568#64) f)
    (a : TermAlT.FormAl m2 (top + 18446744073709551568#64)) (s2 : env.Static m2) (c2 : m2.code = M.code) :
    MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m m2 ∧ FInv env m (top + 18446744073709551448#64) N m2 ∧
      FormT env m2 (top + 18446744073709551568#64) := by
  have t48 := (fnat (top := top) (by omega)).2.2.2.2.2.2.2.2.2.1
  obtain ⟨M2, F2, D2, -, -⟩ := pstep (d := top + 18446744073709551568#64) hW h16 hlim hM hF
    (.inl ⟨by rw [t48]; omega, by rw [t48]; omega⟩) (by rw [t48]; omega) h2 r2 e a s2 c2
  exact ⟨M2, F2, D2⟩

set_option rv_sym.heap true in
/-- **From label 158** (pc 317): the second `memory_cols`, the last `prod`, then `p172`. -/
theorem p158 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needP : Nat} (hnM : 176 + needM ≤ need) (hnP : 176 + needP ≤ need)
    (hmc : HoldsT env p L.memoryCols.idx needM (MCPre env) (MCPost env) PairT.OutT AbortStop)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hcw : inWindow (L.d_c8_23d7f42b.hi + L.d_c8_23d7f42b.lo) 8 = true)
    (hca : (L.d_c8_23d7f42b.hi + L.d_c8_23d7f42b.lo).toNat % 8 = 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h345 : ∀ R M N, At env top ret regs m R M N →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 345, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N, At env top ret regs m R M N →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 317, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N hA
  obtain ⟨r2, r8, hH, hM, hF, hD⟩ := hA
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  replace hD : True → FormT env M (top + 18446744073709551568#64) := fun _ => hD
  rv_introT r2
  rv_symT hp stop [345] with [hL, hnM, hnP] using [hmc, hprod]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · exact mc_pre1 hW h16 hlim (hF trivial) (hD trivial) hcw hca rfl rfl rfl rfl rfl
  have hP : FlushesFormT env m1 (top + 18446744073709551448#64) ∧
      PairFootT.Grows env M m1 (top + 18446744073709551448#64) := by
    unfold MCPost MemoryColsFootT.PostF at hret1_16; exact ⟨hret1_16.1.1, hret1_16.2⟩
  obtain ⟨M1, F1⟩ := fstep hW hlim (hM trivial) (hF trivial) hret1_14 rfl hret1_17 hret1_15 hP.1 hP.2
  obtain ⟨M2, F2, D2⟩ := prod48 hW h16 hlim M1 F1 hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_19
  exact h345 _ _ _ ⟨rfl, r8, ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩, M2, F2, D2⟩

set_option rv_sym.heap true in
/-- **From label 144** (pc 289): the first `memory_cols`, the second `prod`, then `p158`. -/
theorem p144 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needP : Nat} (hnM : 176 + needM ≤ need) (hnP : 176 + needP ≤ need)
    (hmc : HoldsT env p L.memoryCols.idx needM (MCPre env) (MCPost env) PairT.OutT AbortStop)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hcw : inWindow (L.d_c8_f13ee6ed.hi + L.d_c8_f13ee6ed.lo) 8 = true)
    (hca : (L.d_c8_f13ee6ed.hi + L.d_c8_f13ee6ed.lo).toNat % 8 = 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h317 : ∀ R M N, At env top ret regs m R M N →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 317, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N, At env top ret regs m R M N →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 289, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N hA
  obtain ⟨r2, r8, hH, hM, hF, hD⟩ := hA
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  replace hD : True → FormT env M (top + 18446744073709551568#64) := fun _ => hD
  rv_introT r2
  rv_symT hp stop [317] with [hL, hnM, hnP] using [hmc, hprod]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · exact mc_pre1 hW h16 hlim (hF trivial) (hD trivial) hcw hca rfl rfl rfl rfl rfl
  have hP : FlushesFormT env m1 (top + 18446744073709551448#64) ∧
      PairFootT.Grows env M m1 (top + 18446744073709551448#64) := by
    unfold MCPost MemoryColsFootT.PostF at hret1_16; exact ⟨hret1_16.1.1, hret1_16.2⟩
  obtain ⟨M1, F1⟩ := fstep hW hlim (hM trivial) (hF trivial) hret1_14 rfl hret1_17 hret1_15 hP.1 hP.2
  obtain ⟨M2, F2, D2⟩ := prod48 hW h16 hlim M1 F1 hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_19
  exact h317 _ _ _ ⟨rfl, r8, ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩, M2, F2, D2⟩

set_option rv_sym.heap true in
/-- **From label 104** (pc 209): the five `Form`s copied into the block, `bytecode`, `prod`, then `p144`. -/
theorem p104 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needP : Nat} (hnB : 176 + needB ≤ need) (hnP : 176 + needP ≤ need)
    (hbc : HoldsT env p L.bytecode.idx needB (BCPre env) (BCPost env) PairT.OutT AbortStop)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h289 : ∀ R M N, At env top ret regs m R M N →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 289, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x9).toNat → (R .x9).toNat % 8 = 0 → (R .x9).toNat + 120 ≤ (env.next M).toNat →
      FormT env M (R .x9) → FormT env M (top + 18446744073709551496#64) →
      FormT env M (top + 18446744073709551520#64) → FormT env M (top + 18446744073709551544#64) →
      FormT env M (top + 18446744073709551568#64) →
      Above M (R .x9) ((R .x9).toNat + 120) → Above M (top + 18446744073709551496#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551520#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551544#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551568#64) ((R .x9).toNat + 120) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 209, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N r2 r8 hH hM hF b1 b2 b3 f0 f1 f2 f3 f4 a0 a1 a2 a3 a4
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  replace f0 : True → FormT env M (R .x9) := fun _ => f0
  replace f1 : True → FormT env M (top + 18446744073709551496#64) := fun _ => f1
  replace f2 : True → FormT env M (top + 18446744073709551520#64) := fun _ => f2
  replace f3 : True → FormT env M (top + 18446744073709551544#64) := fun _ => f3
  replace f4 : True → FormT env M (top + 18446744073709551568#64) := fun _ => f4
  replace a0 : True → Above M (R .x9) ((R .x9).toNat + 120) := fun _ => a0
  replace a1 : True → Above M (top + 18446744073709551496#64) ((R .x9).toNat + 120) := fun _ => a1
  replace a2 : True → Above M (top + 18446744073709551520#64) ((R .x9).toNat + 120) := fun _ => a2
  replace a3 : True → Above M (top + 18446744073709551544#64) ((R .x9).toNat + 120) := fun _ => a3
  replace a4 : True → Above M (top + 18446744073709551568#64) ((R .x9).toNat + 120) := fun _ => a4
  have hx9 : 0x10000000 ≤ (R .x9).toNat ∧ (R .x9).toNat + 120 ≤ 0x78000000 := by
    have := hWM.next_ge; have := hWM.heapEnd_le; have := (hF trivial).2.2.1; have := (hM trivial).1.2.1
    have := hW.next_ge; omega
  obtain ⟨hx9a, hx9b⟩ := hx9
  rv_introT r2
  rv_symT hp stop [289] with [hL, hnB, hnP] using [hbc, hprod]
  all_goals
    obtain ⟨M1, F1, BC⟩ := cpb_ok hW h16 hlim (hM trivial) (hF trivial) b1 b2 b3 (f0 trivial) (f1 trivial)
      (f2 trivial) (f3 trivial) (f4 trivial) (a0 trivial) (a1 trivial) (a2 trivial) (a3 trivial) (a4 trivial)
  · exact M1.2.2.1
  · exact (hM trivial).1.2.1
  · exact BC _ rfl rfl rfl
  · have hP : FlushesFormT env m1 (top + 18446744073709551448#64) ∧
        PairFootT.Grows env (cpb M (R .x9) top) m1 (top + 18446744073709551448#64) := by
      unfold BCPost BytecodeT.PostT at hret1_16; exact ⟨hret1_16.1.1, hret1_16.2⟩
    obtain ⟨M2, F2⟩ := fstep hW hlim M1 F1 hret1_14 rfl hret1_17 hret1_15 hP.1 hP.2
    have t48 := (fnat (top := top) (by omega)).2.2.2.2.2.2.2.2.2.1
    obtain ⟨M3, F3, D3, -, -⟩ := pstep (d := top + 18446744073709551568#64) hW h16 hlim M2 F2
      (.inl ⟨by rw [t48]; omega, by rw [t48]; omega⟩) (by rw [t48]; omega) hret2_14 rfl hret2_16
      ⟨hret2_17, hret2_18⟩ hret2_15 hret2_19
    obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
    exact h289 _ _ _ ⟨rfl, r8, ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩, M3, F3, D3⟩

set_option rv_sym.heap true in
/-- **From label 79** (pc 159): `col` into the block `B`, `col`, `col`, `constant`, `constant` into the frame, then
    `p104`. -/
theorem p79 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnK : 176 + Constant.need ≤ need) (hnC : 176 + needC ≤ need)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h209 : ∀ R M N, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x9).toNat → (R .x9).toNat % 8 = 0 → (R .x9).toNat + 120 ≤ (env.next M).toNat →
      FormT env M (R .x9) → FormT env M (top + 18446744073709551496#64) →
      FormT env M (top + 18446744073709551520#64) → FormT env M (top + 18446744073709551544#64) →
      FormT env M (top + 18446744073709551568#64) →
      Above M (R .x9) ((R .x9).toNat + 120) → Above M (top + 18446744073709551496#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551520#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551544#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551568#64) ((R .x9).toNat + 120) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 209, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x10).toNat → (R .x10).toNat % 8 = 0 → (R .x10).toNat + 120 = (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 159, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N r2 r8 hH hM hF b1 b2 b3
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by simp only [Constant.need, Term.need] at hnK; omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  have hx10 : 0x10000000 ≤ (R .x10).toNat ∧ (R .x10).toNat + 120 ≤ 0x78000000 := by
    have := hWM.heapEnd_le; have := (hF trivial).2.2.1; have := (hM trivial).1.2.1; have := hW.next_ge; omega
  obtain ⟨hx10a, hx10b⟩ := hx10
  have hx10c : (R .x10).toNat + 120 ≤ env.heapEnd.toNat := by have := (hM trivial).1.2.1; omega
  replace b3 : True → (R .x10).toNat + 120 = (env.next M).toNat := fun _ => b3
  rv_introT r2
  rv_symT hp stop [209] with [hL, hnK, hnC] using [hconst (Model.ofLimbsW (0#64, 0#64)), hcol]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · have := b3 trivial; simp only [Layouts.Form.byteSize]; omega
  obtain ⟨t120, -, -, t96, -, -, t72, -, -, t48, -, -⟩ := fnat (top := top) (by omega)
  have b3 := b3 trivial
  have n1 := hret1_14.1
  have n2 := hret2_14.1
  have n3 := hret3_14.1
  have n4 := hret4_14.1
  have n5 := hret5_14.1
  obtain ⟨M1, F1, G0, A0, -⟩ := pstep (d := R .x10) hW h16 hlim (hM trivial) (hF trivial) (.inr ⟨b1, by omega⟩)
    b2 hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19
  obtain ⟨M2, F2, G1, A1, K2⟩ := pstep (d := top + 18446744073709551496#64) hW h16 hlim M1 F1
    (.inl ⟨by omega, by omega⟩) (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_19
  obtain ⟨G0, A0⟩ := K2 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨M3, F3, G2, A2, K3⟩ := pstep (d := top + 18446744073709551520#64) hW h16 hlim M2 F2
    (.inl ⟨by omega, by omega⟩) (by omega) hret3_14 rfl hret3_16 ⟨hret3_17, hret3_18⟩ hret3_15 hret3_19
  obtain ⟨G0, A0⟩ := K3 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨G1, A1⟩ := K3 _ _ (by omega) G1 A1 (by omega) (.inl (by omega))
  obtain ⟨M4, F4, G3, A3, K4⟩ := pstep (d := top + 18446744073709551544#64) hW h16 hlim M3 F3
    (.inl ⟨by omega, by omega⟩) (by omega) hret4_14 rfl hret4_16 ⟨hret4_17, hret4_18⟩ hret4_15 hret4_19
  obtain ⟨G0, A0⟩ := K4 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨G1, A1⟩ := K4 _ _ (by omega) G1 A1 (by omega) (.inl (by omega))
  obtain ⟨G2, A2⟩ := K4 _ _ (by omega) G2 A2 (by omega) (.inl (by omega))
  obtain ⟨M5, F5, G4, A4, K5⟩ := pstep (d := top + 18446744073709551568#64) hW h16 hlim M4 F4
    (.inl ⟨by omega, by omega⟩) (by omega) hret5_14 rfl hret5_16 ⟨hret5_17, hret5_18⟩ hret5_15 hret5_19
  obtain ⟨G0, A0⟩ := K5 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨G1, A1⟩ := K5 _ _ (by omega) G1 A1 (by omega) (.inl (by omega))
  obtain ⟨G2, A2⟩ := K5 _ _ (by omega) G2 A2 (by omega) (.inl (by omega))
  obtain ⟨G3, A3⟩ := K5 _ _ (by omega) G3 A3 (by omega) (.inl (by omega))
  refine h209 _ _ _ rfl r8 ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ M5 F5 ?_ ?_ ?_ G0 G1 G2 G3 G4 ?_ ?_ ?_
    ?_ ?_
  all_goals rw [Tactic.rf_get_x9]
  exacts [b1, b2, by omega, A0.mono (by omega), A1.mono (by omega), A2.mono (by omega), A3.mono (by omega),
    A4.mono (by omega)]

end Rv64mc.Proof.Layout.FlushesJumpTailT
