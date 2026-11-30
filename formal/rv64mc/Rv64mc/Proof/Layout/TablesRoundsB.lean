/-
  Rv64mc.Proof.Layout.TablesRoundsB

  The five rounds of `tables` (function 175) with no abort: `TablesT.p55` to `p145` over their callees' no-abort
  contracts (`alloc` by `AllocW`, the builders and `from_elem` restated by `TablesBudB`), each carrying
  `NEXT ≤ NEXT₀ + A` from its entry to `NEXT ≤ NEXT₀ + (A + c)` at its exit, `c` its callees' budgets, and
  discharging each callee's `Fits` from the entry's `NEXT₀ + T ≤ heapEnd`. The copy of a round's `Flushes` keeps
  `NEXT` (`next_chain6`). After `alloc`, its null branch to the panic is infeasible.

  ## Main results

  * `next_chain6`, `p55B`, `p82B`, `p105B`, `p125B`, `p145B`
-/

import Rv64mc.Proof.Layout.TablesBudB
import Rv64mc.Proof.Layout.TablesT.Rounds

namespace Rv64mc.Proof.Layout.TablesRoundsB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.TablesBaseT
open Rv64mc.Proof.Layout.TablesT
open Rv64mc.Proof.Layout.TablesBudB
open Rv64mc.Gen.Verifier.Layout.Tables (Link tmpl)

variable {env : Env}

/-- Two words `top + c + k` and `top + d` with `c + k = d`. -/
local macro "aeq" : tactic => `(tactic| (rw [BitVec.add_assoc]; rfl))

/-- A register of a call's register file. -/
local macro "rsimp" : tactic => `(tactic| simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte])

/-- **A round's copy keeps `NEXT`**: its six stores lie at or above the stack's limit. -/
theorem next_chain6 {X Y : MachineState} {A0 A8 A16 A24 A32 A40 D0 D8 D16 D24 D32 D40 : Word}
    (hst : env.stackLimit.toNat ≤ A0.toNat) (hlt : A0.toNat + 48 < 2 ^ 64)
    (a8 : A0 + 8#64 = A8) (a16 : A0 + 16#64 = A16) (a24 : A0 + 24#64 = A24) (a32 : A0 + 32#64 = A32)
    (a40 : A0 + 40#64 = A40) :
    env.next (chain6 X Y A0 A8 A16 A24 A32 A40 D0 D8 D16 D24 D32 D40) = env.next X := by
  subst a8 a16 a24 a32 a40
  have hlay := env.layout
  have e8 : (A0 + 8#64).toNat = A0.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (A0 + 16#64).toNat = A0.toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (A0 + 24#64).toNat = A0.toNat + 24 := toNat_add_ofNat (by omega)
  have e32 : (A0 + 32#64).toNat = A0.toNat + 32 := toNat_add_ofNat (by omega)
  have e40 : (A0 + 40#64).toNat = A0.toNat + 40 := toNat_add_ofNat (by omega)
  show (chain6 X Y A0 _ _ _ _ _ D0 D8 D16 D24 D32 D40).getMem env.nextAddr = X.getMem env.nextAddr
  unfold chain6; repeat rw [get_ne (by omega)]

/-! The heap bounds, over variables only: `omega` over the closed constants of these sums hits maximum recursion
    depth, so a part keeps them out of `omega`'s context. -/

theorem bnd1 {n0 n n1 A a : Nat} (h0 : n ≤ n0 + A) (h1 : n1 ≤ n + a) : n1 ≤ n0 + (A + a) := by omega

theorem bnd2 {n0 n n1 n2 A b c : Nat} (h0 : n ≤ n0 + A) (h1 : n1 ≤ n + b) (h2 : n2 ≤ n1 + c) :
    n2 ≤ n0 + (A + (b + c)) := by omega

theorem bnd3 {n0 n n1 n2 n3 A a b c : Nat} (h0 : n ≤ n0 + A) (h1 : n1 ≤ n + a) (h2 : n2 ≤ n1 + b)
    (h3 : n3 ≤ n2 + c) : n3 ≤ n0 + (A + (a + b + c)) := by omega

/-- A callee's `Fits` from the heap used before it. -/
theorem fitR {n0 n E A T k : Nat} (h0 : n ≤ n0 + A) (hk : A + k ≤ T) (hE : n0 + T ≤ E) : n + k ≤ E := by omega

theorem p2a {A x c T : Nat} (h : A + (x + c) ≤ T) : A + x ≤ T := by omega
theorem p2b {A x c T : Nat} (h : A + (x + c) ≤ T) : A + x + c ≤ T := by omega
theorem p3a {A a x c T : Nat} (h : A + (a + x + c) ≤ T) : A + a ≤ T := by omega
theorem p3b {A a x c T : Nat} (h : A + (a + x + c) ≤ T) : A + a + x ≤ T := by omega
theorem p3c {A a x c T : Nat} (h : A + (a + x + c) ≤ T) : A + (a + x) + c ≤ T := by omega

set_option rv_sym.heap true in
/-- **From label 55** (pc 111), `TablesT.p55` with no abort: `alloc(480)`, `flushes_arith` (opcode `0`),
    `from_elem` of `13`, the copy. -/
theorem p55B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needB needF needP : Nat} (hnA : 928 + needA ≤ need) (hnB : 928 + needB ≤ need)
    (hnF : 928 + needF ≤ need) (hnP : 928 + needP ≤ need) {X0 A T : Nat}
    (halloc : HoldsT env p L.alloc.idx needA
      (fun regs m => AllocPre regs m ∧ BytecodeB.FitsS env Runtime.AllocB.allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.AllocB.allocBudget regs m))
    (hfa : HoldsT env p L.flushesArith.idx needB
      (fun regs m => FlushesArithPartsT.PreT env regs m ∧ FitsA env 0#64 X0 regs m) (BPostK env X0)
      FlushesArithPartsT.OutT)
    (hfe : HoldsT env p L.fromElemGlobal.idx needF (fun regs m => Runtime.FromElemT.FromElemPreT env regs m ∧
      BytecodeB.FitsS env Runtime.FromElemB.feBudget regs m) (EPostB env) SretVecOut)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : (env.next m).toNat + T ≤ env.heapEnd.toNat) (hA : A + (487 + X0 + 992) ≤ T)
    (hk : ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      G env top ret regs m B 1 M → (env.next M).toNat ≤ (env.next m).toNat + (A + (487 + X0 + 992)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 165, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → Hi regs R →
      H29 env top ret regs m N M → (env.next M).toNat ≤ (env.next m).toNat + A →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 111, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N r2 r8 hH hI hN
  replace hA : True → A + (487 + X0 + 992) ≤ T := fun _ => hA
  have hlim : env.stackLimit.toNat + 928 ≤ top.toNat :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right 928 needA) hnA) _) hneed
  have hWM : Windows env top M := hW.after hI.1.2.1 hI.1.1.1
  have hge := hWM.next_ge
  have htl := hW.top_le
  have qA := top_sub (top := top) (c := 18446744073709551240#64) (k := 376) rfl (by omega)
  have hst : env.stackLimit.toNat ≤ (top + 18446744073709551240#64).toNat := by omega
  have hlt : (top + 18446744073709551240#64).toNat + 48 < 2 ^ 64 := by omega
  clear qA
  obtain ⟨k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hI : True → H29 env top ret regs m N M := fun _ => hI
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + A := fun _ => hN
  replace hfit : True → (env.next m).toNat + T ≤ env.heapEnd.toNat := fun _ => hfit
  rv_introT r2
  rv_symT hp stop [165] with [hL, hnA, hnB, hnF, hnP] using [halloc, hfa, hfe, hpanic]
  · exact (hI trivial).1.2.2.1
  · exact (hI trivial).1.1.2.1
  · rw [BytecodeB.fitsS_eq]
    unfold Fits
    simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    exact fitR (hN trivial) (p3a (hA trivial)) (hfit trivial)
  · intro _ _ _ _ _ _
    exfalso
    have h1 := hret1_16
    rw [hc] at h1
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h1
    omega
  all_goals
    have N1 : (env.next m1).toNat ≤ (env.next M).toNat + 487 := by
      have h := hret1_19
      simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at h
      exact h
  · exact fitsA_of (by rsimp)
      (fitR (bnd1 (hN trivial) N1) (p3b (hA trivial)) (hfit trivial))
  all_goals
    obtain ⟨p3, b3⟩ := bPostK hret3_16
  · exact fe_fits (n := 13) (by rsimp) (by decide)
      (fitR (bnd2 (hN trivial) N1 b3) (p3c (hA trivial)) (hfit trivial))
  obtain ⟨p4, b4⟩ := ePostB_next (n := 13) hret4_16 (by rsimp) (by decide)
  have G1 := al_ok hW hlim h16 (hI trivial) hret1_14 hret1_15 hret1_20 hret1_16 hret1_17 hret1_18
  refine hk _ _ (r1 .x10) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Tactic.rf_get_x2]
  · rw [Tactic.rf_get_x8, r8]
  · rw [Tactic.rf_get_x9]
  · exact ⟨by rw [Tactic.rf_get_x20]; exact k20, by rw [Tactic.rf_get_x21]; exact k21,
      by rw [Tactic.rf_get_x22]; exact k22, by rw [Tactic.rf_get_x23]; exact k23,
      by rw [Tactic.rf_get_x24]; exact k24, by rw [Tactic.rf_get_x25]; exact k25,
      by rw [Tactic.rf_get_x26]; exact k26, by rw [Tactic.rf_get_x27]; exact k27⟩
  · exact round_ok (k := 0) hW hlim h16 (by decide) G1 hret3_14 rfl hret3_17 hret3_15 p3 hret4_14 rfl hret4_17
      hret4_15 p4 (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq)
      (by aeq)
  · refine (congrArg BitVec.toNat (next_chain6 (env := env) hst hlt (by aeq) (by aeq) (by aeq) (by aeq)
      (by aeq))).trans_le ?_
    exact bnd3 (hN trivial) N1 b3 b4

set_option rv_sym.heap true in
/-- **From label 82**, `TablesT.p82` with no abort:
    `x18 = 1`, `flushes_arith` (opcode `1`), `from_elem` of `13`, the copy. -/
theorem p82B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needF : Nat} (hnB : 928 + needB ≤ need) (hnF : 928 + needF ≤ need) {X1 A T : Nat}
    (hfb : HoldsT env p L.flushesArith.idx needB
      (fun regs m => FlushesArithPartsT.PreT env regs m ∧ FitsA env 1#64 X1 regs m) (BPostK env X1)
      FlushesArithPartsT.OutT)
    (hfe : HoldsT env p L.fromElemGlobal.idx needF (fun regs m => Runtime.FromElemT.FromElemPreT env regs m ∧
      BytecodeB.FitsS env Runtime.FromElemB.feBudget regs m) (EPostB env) SretVecOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : (env.next m).toNat + T ≤ env.heapEnd.toNat) (hA : A + (X1 + 992) ≤ T)
    (hk : ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      R .x18 = 1#64 → G env top ret regs m B 2 M →
      (env.next M).toNat ≤ (env.next m).toNat + (A + (X1 + 992)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 211, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      G env top ret regs m B 1 M → (env.next M).toNat ≤ (env.next m).toNat + A →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 165, ret, top⟩ :: rest, R, M⟩ := by
  intro R M B r2 r8 r9 hH hG hN
  replace hA : True → A + (X1 + 992) ≤ T := fun _ => hA
  have hlim : env.stackLimit.toNat + 928 ≤ top.toNat :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right 928 needB) hnB) _) hneed
  have hWM : Windows env top M := hW.after hG.1.2.1 hG.1.1.1
  have htl := hW.top_le
  have qA := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
  have hst : env.stackLimit.toNat ≤ (top + 18446744073709551312#64).toNat := by omega
  have hlt : (top + 18446744073709551312#64).toNat + 48 < 2 ^ 64 := by omega
  clear qA
  obtain ⟨k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hG : True → G env top ret regs m B 1 M := fun _ => hG
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + A := fun _ => hN
  replace hfit : True → (env.next m).toNat + T ≤ env.heapEnd.toNat := fun _ => hfit
  rv_introT r2
  rv_symT hp stop [211] with [hL, hnB, hnF] using [hfb, hfe]
  · exact (hG trivial).1.2.2.1
  · exact (hG trivial).1.1.2.1
  · exact fitsA_of (by rsimp) (fitR (hN trivial) (p2a (hA trivial)) (hfit trivial))
  all_goals
    obtain ⟨p1, b1⟩ := bPostK hret1_16
  · exact fe_fits (n := 13) (by rsimp) (by decide)
      (fitR (bnd1 (hN trivial) b1) (p2b (hA trivial)) (hfit trivial))
  obtain ⟨p2, b2⟩ := ePostB_next (n := 13) hret2_16 (by rsimp) (by decide)
  refine hk _ _ B ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Tactic.rf_get_x2]
  · rw [Tactic.rf_get_x8, r8]
  · rw [Tactic.rf_get_x9, r9]
  · exact ⟨by rw [Tactic.rf_get_x20]; exact k20, by rw [Tactic.rf_get_x21]; exact k21,
      by rw [Tactic.rf_get_x22]; exact k22, by rw [Tactic.rf_get_x23]; exact k23,
      by rw [Tactic.rf_get_x24]; exact k24, by rw [Tactic.rf_get_x25]; exact k25,
      by rw [Tactic.rf_get_x26]; exact k26, by rw [Tactic.rf_get_x27]; exact k27⟩
  · rw [Tactic.rf_get_x18]
  · exact round_ok (k := 1) hW hlim h16 (by decide) (hG trivial) hret1_14 rfl hret1_17 hret1_15 p1 hret2_14 rfl
      hret2_17 hret2_15 p2 (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq)
      (by aeq) (by aeq)
  · refine (congrArg BitVec.toNat (next_chain6 (env := env) hst hlt (by aeq) (by aeq) (by aeq) (by aeq)
      (by aeq))).trans_le ?_
    exact bnd2 (hN trivial) b1 b2

set_option rv_sym.heap true in
/-- **From label 105**, `TablesT.p105` with no abort:
    `flushes_set`, `from_elem` of `7`, the copy. -/
theorem p105B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needF : Nat} (hnB : 928 + needB ≤ need) (hnF : 928 + needF ≤ need) {XS A T : Nat}
    (hfb : HoldsT env p L.flushesSet.idx needB
      (fun regs m => FlushesSetT.PreT env regs m ∧ FitsK env XS regs m) (BPostK env XS) FlushesSetT.OutT)
    (hfe : HoldsT env p L.fromElemGlobal.idx needF (fun regs m => Runtime.FromElemT.FromElemPreT env regs m ∧
      BytecodeB.FitsS env Runtime.FromElemB.feBudget regs m) (EPostB env) SretVecOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : (env.next m).toNat + T ≤ env.heapEnd.toNat) (hA : A + (XS + 608) ≤ T)
    (hk : ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      R .x18 = 1#64 → G env top ret regs m B 3 M →
      (env.next M).toNat ≤ (env.next m).toNat + (A + (XS + 608)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 251, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      R .x18 = 1#64 → G env top ret regs m B 2 M → (env.next M).toNat ≤ (env.next m).toNat + A →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 211, ret, top⟩ :: rest, R, M⟩ := by
  intro R M B r2 r8 r9 hH r18 hG hN
  replace hA : True → A + (XS + 608) ≤ T := fun _ => hA
  have hlim : env.stackLimit.toNat + 928 ≤ top.toNat :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right 928 needB) hnB) _) hneed
  have hWM : Windows env top M := hW.after hG.1.2.1 hG.1.1.1
  have htl := hW.top_le
  have qA := top_sub (top := top) (c := 18446744073709551384#64) (k := 232) rfl (by omega)
  have hst : env.stackLimit.toNat ≤ (top + 18446744073709551384#64).toNat := by omega
  have hlt : (top + 18446744073709551384#64).toNat + 48 < 2 ^ 64 := by omega
  clear qA
  obtain ⟨k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hG : True → G env top ret regs m B 2 M := fun _ => hG
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + A := fun _ => hN
  replace hfit : True → (env.next m).toNat + T ≤ env.heapEnd.toNat := fun _ => hfit
  rv_introT r2
  rv_symT hp stop [251] with [hL, hnB, hnF] using [hfb, hfe]
  · exact (hG trivial).1.2.2.1
  · exact (hG trivial).1.1.2.1
  · exact fitsK_of (fitR (hN trivial) (p2a (hA trivial)) (hfit trivial))
  all_goals
    obtain ⟨p1, b1⟩ := bPostK hret1_16
  · exact fe_fits (n := 7) (by rsimp) (by decide)
      (fitR (bnd1 (hN trivial) b1) (p2b (hA trivial)) (hfit trivial))
  obtain ⟨p2, b2⟩ := ePostB_next (n := 7) hret2_16 (by rsimp) (by decide)
  refine hk _ _ B ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Tactic.rf_get_x2]
  · rw [Tactic.rf_get_x8, r8]
  · rw [Tactic.rf_get_x9, r9]
  · exact ⟨by rw [Tactic.rf_get_x20]; exact k20, by rw [Tactic.rf_get_x21]; exact k21,
      by rw [Tactic.rf_get_x22]; exact k22, by rw [Tactic.rf_get_x23]; exact k23,
      by rw [Tactic.rf_get_x24]; exact k24, by rw [Tactic.rf_get_x25]; exact k25,
      by rw [Tactic.rf_get_x26]; exact k26, by rw [Tactic.rf_get_x27]; exact k27⟩
  · rw [Tactic.rf_get_x18, r18]
  · exact round_ok (k := 2) hW hlim h16 (by decide) (hG trivial) hret1_14 rfl hret1_17 hret1_15 p1 hret2_14 rfl
      hret2_17 hret2_15 p2 (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq)
      (by aeq) (by aeq)
  · refine (congrArg BitVec.toNat (next_chain6 (env := env) hst hlt (by aeq) (by aeq) (by aeq) (by aeq)
      (by aeq))).trans_le ?_
    exact bnd2 (hN trivial) b1 b2

set_option rv_sym.heap true in
/-- **From label 125**, `TablesT.p125` with no abort:
    `flushes_deref`, `from_elem` of `14`, the copy. -/
theorem p125B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needF : Nat} (hnB : 928 + needB ≤ need) (hnF : 928 + needF ≤ need) {XD A T : Nat}
    (hfb : HoldsT env p L.flushesDeref.idx needB
      (fun regs m => FlushesDerefBaseT.PreT env regs m ∧ FitsK env XD regs m) (BPostK env XD) FlushesDerefBaseT.OutT)
    (hfe : HoldsT env p L.fromElemGlobal.idx needF (fun regs m => Runtime.FromElemT.FromElemPreT env regs m ∧
      BytecodeB.FitsS env Runtime.FromElemB.feBudget regs m) (EPostB env) SretVecOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : (env.next m).toNat + T ≤ env.heapEnd.toNat) (hA : A + (XD + 1056) ≤ T)
    (hk : ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      R .x18 = 1#64 → G env top ret regs m B 4 M →
      (env.next M).toNat ≤ (env.next m).toNat + (A + (XD + 1056)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 291, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      R .x18 = 1#64 → G env top ret regs m B 3 M → (env.next M).toNat ≤ (env.next m).toNat + A →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 251, ret, top⟩ :: rest, R, M⟩ := by
  intro R M B r2 r8 r9 hH r18 hG hN
  replace hA : True → A + (XD + 1056) ≤ T := fun _ => hA
  have hlim : env.stackLimit.toNat + 928 ≤ top.toNat :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right 928 needB) hnB) _) hneed
  have hWM : Windows env top M := hW.after hG.1.2.1 hG.1.1.1
  have htl := hW.top_le
  have qA := top_sub (top := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
  have hst : env.stackLimit.toNat ≤ (top + 18446744073709551456#64).toNat := by omega
  have hlt : (top + 18446744073709551456#64).toNat + 48 < 2 ^ 64 := by omega
  clear qA
  obtain ⟨k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hG : True → G env top ret regs m B 3 M := fun _ => hG
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + A := fun _ => hN
  replace hfit : True → (env.next m).toNat + T ≤ env.heapEnd.toNat := fun _ => hfit
  rv_introT r2
  rv_symT hp stop [291] with [hL, hnB, hnF] using [hfb, hfe]
  · exact (hG trivial).1.2.2.1
  · exact (hG trivial).1.1.2.1
  · exact fitsK_of (fitR (hN trivial) (p2a (hA trivial)) (hfit trivial))
  all_goals
    obtain ⟨p1, b1⟩ := bPostK hret1_16
  · exact fe_fits (n := 14) (by rsimp) (by decide)
      (fitR (bnd1 (hN trivial) b1) (p2b (hA trivial)) (hfit trivial))
  obtain ⟨p2, b2⟩ := ePostB_next (n := 14) hret2_16 (by rsimp) (by decide)
  refine hk _ _ B ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Tactic.rf_get_x2]
  · rw [Tactic.rf_get_x8, r8]
  · rw [Tactic.rf_get_x9, r9]
  · exact ⟨by rw [Tactic.rf_get_x20]; exact k20, by rw [Tactic.rf_get_x21]; exact k21,
      by rw [Tactic.rf_get_x22]; exact k22, by rw [Tactic.rf_get_x23]; exact k23,
      by rw [Tactic.rf_get_x24]; exact k24, by rw [Tactic.rf_get_x25]; exact k25,
      by rw [Tactic.rf_get_x26]; exact k26, by rw [Tactic.rf_get_x27]; exact k27⟩
  · rw [Tactic.rf_get_x18, r18]
  · exact round_ok (k := 3) hW hlim h16 (by decide) (hG trivial) hret1_14 rfl hret1_17 hret1_15 p1 hret2_14 rfl
      hret2_17 hret2_15 p2 (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq)
      (by aeq) (by aeq)
  · refine (congrArg BitVec.toNat (next_chain6 (env := env) hst hlt (by aeq) (by aeq) (by aeq) (by aeq)
      (by aeq))).trans_le ?_
    exact bnd2 (hN trivial) b1 b2

set_option rv_sym.heap true in
/-- **From label 145**, `TablesT.p145` with no abort:
    `flushes_jump` into `top - 112`, `from_elem` of `14` into the `Table` at `top - 648`, the copy. -/
theorem p145B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needF : Nat} (hnB : 928 + needB ≤ need) (hnF : 928 + needF ≤ need) {XJ A T : Nat}
    (hfb : HoldsT env p L.flushesJump.idx needB
      (fun regs m => FlushesSetT.PreT env regs m ∧ FitsK env XJ regs m) (BPostK env XJ) FlushesSetT.OutT)
    (hfe : HoldsT env p L.fromElemGlobal.idx needF (fun regs m => Runtime.FromElemT.FromElemPreT env regs m ∧
      BytecodeB.FitsS env Runtime.FromElemB.feBudget regs m) (EPostB env) SretVecOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : (env.next m).toNat + T ≤ env.heapEnd.toNat) (hA : A + (XJ + 1056) ≤ T)
    (hk : ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      R .x18 = 1#64 → G env top ret regs m B 4 M ∧ TB env B M (top + 18446744073709550968#64) →
      (env.next M).toNat ≤ (env.next m).toNat + (A + (XJ + 1056)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 331, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      R .x18 = 1#64 → G env top ret regs m B 4 M → (env.next M).toNat ≤ (env.next m).toNat + A →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 291, ret, top⟩ :: rest, R, M⟩ := by
  intro R M B r2 r8 r9 hH r18 hG hN
  replace hA : True → A + (XJ + 1056) ≤ T := fun _ => hA
  have hlim : env.stackLimit.toNat + 928 ≤ top.toNat :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right 928 needB) hnB) _) hneed
  have hWM : Windows env top M := hW.after hG.1.2.1 hG.1.1.1
  have htl := hW.top_le
  have qA := top_sub (top := top) (c := 18446744073709550992#64) (k := 624) rfl (by omega)
  have hst : env.stackLimit.toNat ≤ (top + 18446744073709550992#64).toNat := by omega
  have hlt : (top + 18446744073709550992#64).toNat + 48 < 2 ^ 64 := by omega
  clear qA
  obtain ⟨k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hG : True → G env top ret regs m B 4 M := fun _ => hG
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + A := fun _ => hN
  replace hfit : True → (env.next m).toNat + T ≤ env.heapEnd.toNat := fun _ => hfit
  rv_introT r2
  rv_symT hp stop [331] with [hL, hnB, hnF] using [hfb, hfe]
  · exact (hG trivial).1.2.2.1
  · exact (hG trivial).1.1.2.1
  · exact fitsK_of (fitR (hN trivial) (p2a (hA trivial)) (hfit trivial))
  all_goals
    obtain ⟨p1, b1⟩ := bPostK hret1_16
  · exact fe_fits (n := 14) (by rsimp) (by decide)
      (fitR (bnd1 (hN trivial) b1) (p2b (hA trivial)) (hfit trivial))
  obtain ⟨p2, b2⟩ := ePostB_next (n := 14) hret2_16 (by rsimp) (by decide)
  refine hk _ _ B ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Tactic.rf_get_x2]
  · rw [Tactic.rf_get_x8, r8]
  · rw [Tactic.rf_get_x9, r9]
  · exact ⟨by rw [Tactic.rf_get_x20]; exact k20, by rw [Tactic.rf_get_x21]; exact k21,
      by rw [Tactic.rf_get_x22]; exact k22, by rw [Tactic.rf_get_x23]; exact k23,
      by rw [Tactic.rf_get_x24]; exact k24, by rw [Tactic.rf_get_x25]; exact k25,
      by rw [Tactic.rf_get_x26]; exact k26, by rw [Tactic.rf_get_x27]; exact k27⟩
  · rw [Tactic.rf_get_x18, r18]
  · exact round4_ok hW hlim h16 (hG trivial) hret1_14 rfl hret1_17 hret1_15 p1 hret2_14 rfl hret2_17 hret2_15 p2
      (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq)
  · refine (congrArg BitVec.toNat (next_chain6 (env := env) hst hlt (by aeq) (by aeq) (by aeq) (by aeq)
      (by aeq))).trans_le ?_
    exact bnd2 (hN trivial) b1 b2

end Rv64mc.Proof.Layout.TablesRoundsB
