/-
  Rv64mc.Proof.Bus.TableSumcheckW.Term.TF

  `TableSumcheckT.TF` re-run with values. After the terminal loop (instructions 455 to 480): the terminal against the
  claim, then `Ok(rows)` into `sret` where the mirror returns the rows (`ok928_okF`), or `Err` where it fails
  (`fin_okF`). Before it (instructions 312 to 330 and 481 to 488): the zip's length (`z312_okF` with no rows,
  `z481_okF` after them), then `transcript.checked()` (`z630_okF`): unchecked to `Ok(rows)`, with no table to the
  check of `0`, else to the loop's head at the first table with the accumulator `0`.

  ## Main results

  * `ok_post`, `err_post`, `ok928_okF`, `fin_okF`, `z630_okF`, `z312_okF`, `z481_okF`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.Term.Base

namespace Rv64mc.Proof.Bus.TableSumcheckW.Term

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.TableSumcheckT (tr Ctx BaseM L6 SF S315 S312 S481 RowsOk PointOk RH PostK Out base_out
  rowsT_of keep_args4 base_slot tcCs tcVs Saved.store)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Spec.Bus
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {a : Arg} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- The spec's transcript is the one at `top + 24`. -/
theorem transcript_eq (hx2 : regs .x2 = top) : TableSumcheck.transcript regs m = tr m top := by
  rw [TableSumcheck.transcript, TableSumcheck.arg, hx2]

/-- Three stores apart from a footprint keep it. -/
theorem keeps3 {x y z u v w q : Word} {k : Nat} (h : ∀ b, InRange q k b → b ≠ x ∧ b ≠ y ∧ b ≠ z) :
    Keeps M (((M.setMem x u).setMem y v).setMem z w) q k := fun b hb => by
  obtain ⟨h1, h2, h3⟩ := h b hb
  rw [MachineState.getMem_setMem_ne h3, MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1]

/-- Stores into `sret` keep the heap below `NEXT` and the transcript. -/
theorem sret_keeps {ret : Word} {x y z u v w : Word} {tc : Model.TState} (hC : Ctx env top regs m)
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hx : InRange (regs .x10) 24 x) (hy : InRange (regs .x10) 24 y) (hz : InRange (regs .x10) 24 z)
    (hT : TrF env a top m M tc) :
    HeapKept env M (((M.setMem x u).setMem y v).setMem z w) ∧
      TrF env a top m (((M.setMem x u).setMem y v).setMem z w) tc := by
  have hl := env.layout
  have hlt := hC.lts (by omega)
  have hS := hC.hS
  have hT' := hC.hT
  have hAT := hC.apST
  have hAP := hC.apSP
  have hnM := hB.1.1.2.1
  unfold InRange at hx hy hz
  unfold Apart at hAT hAP
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hAT hAP
  have ne : ∀ b : Word, b.toNat < (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ b.toNat →
      b ≠ x ∧ b ≠ y ∧ b ≠ z :=
    fun b hb => ⟨Tactic.ne_of_toNat (by omega), Tactic.ne_of_toNat (by omega), Tactic.ne_of_toNat (by omega)⟩
  have hh : HeapKept env M (((M.setMem x u).setMem y v).setMem z w) := by
    have hn : env.next (((M.setMem x u).setMem y v).setMem z w) = env.next M :=
      keeps3 (q := env.nextAddr) (k := 1) (fun b hb => ne b (by unfold InRange at hb; omega)) _
        ⟨Nat.le_refl _, by omega⟩
    exact ⟨by rw [hn], fun b hb => keeps3 (q := b) (k := 1) (fun c hc => ne c (by unfold InRange at hc; omega)) b
      ⟨Nat.le_refl _, by omega⟩⟩
  refine ⟨hh, hT.1.keep (by simp only [Layouts.Transcript.byteSize]; omega)
    (keeps3 fun b hb => ne b (by unfold InRange at hb; simp only [Layouts.Transcript.byteSize] at hb; omega)) ?_ hh,
    hT.2⟩
  have e : M.getMem (tr m top + BitVec.ofNat 64 Layouts.Transcript.proof) = m.getMem (tr m top + 328#64) := hB.2.2
  rw [e]
  exact keeps3 fun b hb => ne b (by unfold InRange at hb; simp only [Layouts.Proof.byteSize] at hb; omega)

/-- **The `Ok` arm of the spec's `Post`** after `Ok(rows)`'s stores. -/
theorem ok_post {RP : Word} {n : Nat} {tc : Model.TState} {rs : List (List E × List E)} (hC : Ctx env top regs m)
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (hx2 : regs .x2 = top)
    (hRo : RowsOk env m M RP (regs .x12) n) (hLv : env.Live M RP (48 * n)) (hG : a.G = some (rs, tc))
    (hT : TrF env a top m M tc) (hn : rs.length = n) (hRs : RowsF env M RP rs) (R : Reg → Word) :
    TableSumcheck.Post env a.tables a.heights a.forms a.cps a.fps a.eqp a.target a.t regs m R
      (((M.setMem (regs .x10) (regs .x12)).setMem (regs .x10 + 8#64) RP).setMem (regs .x10 + 16#64)
        (BitVec.ofNat 64 n)) := by
  have hlt := hC.lts (by omega)
  have hG' : (Model.tableSumcheckRust a.tables a.heights a.forms a.cps a.fps a.eqp a.target).run a.t =
      some (rs, tc) := hG
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := by tn
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := by tn
  obtain ⟨hh, hT'⟩ := sret_keeps (x := regs .x10) (y := regs .x10 + 8#64) (z := regs .x10 + 16#64) (u := regs .x12)
    (v := RP) (w := BitVec.ofNat 64 n) hC hB hlim
    ⟨Nat.le_refl _, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hT
  have h48 := hRo.2.1
  have hnL := hRo.2.2.1
  simp only [TableSumcheck.Post, hG', ResultEvaluationsAt, Layouts.ResultTableEvaluations.tagOffset,
    Layouts.ResultTableEvaluations.Err.tag, Layouts.ResultTableEvaluations.Ok.f0, BitVec.add_zero]
  rw [transcript_eq hx2]
  have r0 : (((M.setMem (regs .x10) (regs .x12)).setMem (regs .x10 + 8#64) RP).setMem (regs .x10 + 16#64)
      (BitVec.ofNat 64 n)).getMem (regs .x10) = regs .x12 := by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  refine ⟨⟨?_, RP, (regs .x12).toNat, ⟨?_, ?_, ?_, by omega, by omega, rowsF_keep hRs hh (hn ▸ hRo)⟩, ?_⟩,
    hT'.1⟩
  · rw [r0]; exact Tactic.ne_of_toNat (by rw [BitVec.toNat_ofNat]; omega)
  · simp only [vecPtr, Layouts.Vec.ptr]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · simp only [vecCap, Layouts.Vec.cap, BitVec.add_zero]
    rw [r0]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (regs .x12).isLt])
  · simp only [vecLen, Layouts.Vec.len]
    rw [MachineState.getMem_setMem_eq, hn]
  · have := hh.1
    unfold Env.Live at hLv ⊢
    rw [hn]
    simp only [Layouts.VecEVecE.byteSize]
    omega

/-- **The `Err` arm of the spec's `Post`** after `Err`'s stores. -/
theorem err_post (hG : a.G = none) (R : Reg → Word) (v : Word) (X : MachineState) :
    TableSumcheck.Post env a.tables a.heights a.forms a.cps a.fps a.eqp a.target a.t regs m R
      ((X.setMem (regs .x10 + 8#64) v).setMem (regs .x10) 18446744073709551615#64) := by
  have hG' : (Model.tableSumcheckRust a.tables a.heights a.forms a.cps a.fps a.eqp a.target).run a.t = none := hG
  simp only [TableSumcheck.Post, hG', ResultEvaluationsAt, Layouts.ResultTableEvaluations.tagOffset,
    Layouts.ResultTableEvaluations.Err.tag, BitVec.add_zero]
  exact MachineState.getMem_setMem_eq

set_option rv_sym.heap true in
/-- **`Ok(rows)` into `sret`** (instruction 464), then the epilogue: the spec's `Ok` arm. -/
theorem ok928_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKF env a) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top) {RP : Word} {n : Nat} :
    ∀ R M, OkF env a ret top regs m RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 928, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨⟨hR, hB, -, hRH, hRo⟩, h13, hLv, tc, rs, hG, hT, hln, hRs⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hR' := And.intro hR h13
  clear hR h13
  rv_introT hR'
  have hwS := hC.wS
  have haS := hC.aS
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hX := PLift.up (And.intro hB (And.intro hRH hRo))
  have hY := PLift.up (And.intro hLv (And.intro hG (And.intro hT (And.intro hln hRs))))
  clear hB hRH hRo hLv hG hT hln hRs
  rv_symT hp stop [152] with [hlim]
  obtain ⟨hB, ⟨r0, r8, r16, -⟩, hRo⟩ := hX.down
  obtain ⟨hLv, hG, hT, hln, hRs⟩ := hY.down
  have hl := env.layout
  have hnM := hB.1.1.2.1
  have hlt := hC.lts (by omega)
  have hS := hC.hS
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := by tn
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := by tn
  obtain ⟨b1, n1⟩ := base_out (a := regs .x10) (v := M.getMem (top + 18446744073709551488#64)) hC hB hlim
    ⟨Nat.le_refl _, by omega⟩
  obtain ⟨b2, n2⟩ := base_out (a := regs .x10 + 8#64) (v := M.getMem (top + 18446744073709551496#64)) hC b1 hlim
    ⟨by omega, by omega⟩
  obtain ⟨b3, n3⟩ := base_out (a := regs .x10 + 16#64) (v := M.getMem (top + 18446744073709551504#64)) hC b2
    hlim ⟨by omega, by omega⟩
  refine ret_okF env a p i L hp hk hstk hn h16 hW hx2 _ _ ⟨rfl, b3, fun _ => ?_, ?_⟩
  · refine rowsT_of (hRo.keep (by rw [n3, n2, n1]) fun b hb => ?_) hwS haS ?_ ?_ ?_ hW.next_ge
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
      exact r0
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
      exact r8
    · rw [MachineState.getMem_setMem_eq]
      exact r16
  · rw [r0, r8, r16]
    exact ok_post hC hB hlim hx2 hRo hLv hG hT hln hRs _

set_option rv_sym.heap true in
/-- **The terminal check** (instruction 457): the terminal against the claim, then `Ok(rows)` where they are equal,
    else `Err`, and the epilogue. -/
theorem fin_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKF env a) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top) {RP : Word} {n : Nat} :
    ∀ R M, FinF env a ret top regs m RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hS, hLv, claim, tc, rs, term, hT, ⟨hc1, hc2⟩, hln, hRs, h13, h14, hG⟩
  have hR := And.intro hS.1 (And.intro h13 h14)
  have h38 := hS.2.2.1
  have hc0 := hS.2.1.1.2.1
  have hn0 := hS.2.1.1.1.1
  have hX := PLift.up hS
  have hY := PLift.up (And.intro hLv (And.intro hG (And.intro hT (And.intro hln hRs))))
  clear hS hLv hG hT hln hRs h13 h14
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  rv_introT hR
  have hwS := hC.wS
  have haS := hC.aS
  rv_symT hp stop [928, 152] with [hlim]
  rotate_right
  · obtain ⟨hLv, hG, hT, hln, hRs⟩ := hY.down
    have he : term = claim := limbs_inj (Prod.ext (hc_1.trans hc1) (hc.trans hc2))
    rw [ite_eq_left_of_eq_true _ _ (eq_true he)] at hG
    refine ok928_okF env a p i L hp hk hstk hn h16 hW hC hx2 _ _
      ⟨⟨rfl, hX.down.2⟩, ?_, hLv, tc, rs, hG, hT, hln, hRs⟩
    rw [Tactic.rf]; exact h38
  all_goals
    have hne : term ≠ claim := fun e => by subst e; first | exact hc hc1.symm | exact hc hc2.symm
    have hG := hY.down.2.1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hG
    rw [h38]
    have hB := hX.down.2.1
    obtain ⟨-, -, hlt⟩ := hC.lts (by omega)
    have := hC.hS
    have hlt' := (hC.lts (by omega)).1
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := by tn
    obtain ⟨b1, -⟩ := base_out (a := regs .x10 + 8#64) (v := 14#64) hC hB hlim ⟨by omega, by omega⟩
    obtain ⟨b2, -⟩ := base_out (a := regs .x10) (v := 18446744073709551615#64) hC b1 hlim
      ⟨Nat.le_refl _, by omega⟩
    exact ret_okF env a p i L hp hk hstk hn h16 hW hx2 _ _
      ⟨rfl, b2, fun h => absurd MachineState.getMem_setMem_eq h, err_post hG _ _ _⟩

theorem chk_false {b : Bool} (h : BitVec.zeroExtend 64 (boolByte b) = 0#64) : b = false := by
  cases b
  · rfl
  · exact absurd h (by decide)

theorem chk_true {b : Bool} (h : ¬ BitVec.zeroExtend 64 (boolByte b) = 0#64) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

/-- The rows' footprint below `NEXT`. -/
theorem live_rows {RP : Word} {n : Nat} (hRo : RowsOk env m M RP (regs .x12) n)
    (h0 : regs .x12 = 0#64 → RP.toNat ≤ (env.next M).toNat) : env.Live M RP (48 * n) := by
  unfold Env.Live
  obtain ⟨h1, -, hn, -⟩ := hRo
  rcases h1 with h1 | ⟨-, -, -, h1⟩
  · have := h0 (BitVec.eq_of_toNat_eq h1)
    have : n = 0 := by omega
    subst this
    omega
  · have : 48 * n ≤ 48 * (regs .x12).toNat := Nat.mul_le_mul_left _ hn
    omega

set_option rv_sym.heap true in
/-- **`transcript.checked()` and the weights' length** (instructions 315 to 329), with values: unchecked to
    `Ok(rows)`, with no table to the check of `0`, else to the loop's head at the first table. -/
theorem z630_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKF env a) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top)
    (hA : PreA env a regs m) {P N W RP : Word} {n : Nat}
    (hloop : ∀ R M, L6F env a ret top regs m W RP n (min (min (regs .x12).toNat n) (regs .x16).toNat) 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 660, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S315F env a ret top regs m P N W RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hZL, hZn, hZf, h12, hB, hF, hRH, hRo, hWt⟩, hZ, hRP, ws, claim, tc, rs, hG, hV⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hTw : InWin env (m.getMem (top + 24#64)) Layouts.Transcript.byteSize := hC.tT.2.1
  have h38 : M.getMem (top + 18446744073709551336#64) = regs .x10 := hF.2.2.2.2.1
  have hc8 : M.getMem (top + 18446744073709551480#64) = regs .x12 := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have htop := (hC.lts (by omega)).2.2
  have hchk := hV.1.1.checked
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hWt (And.intro hRH hRo))))
  have hY := PLift.up (And.intro hRP (And.intro hG hV))
  clear hB hF hWt hRH hRo hRP hG hV
  rv_introT hR
  rv_symT hp stop [660, 914, 928] with [hlim]
  all_goals obtain ⟨hB, hF, hWt, hRH, hRo⟩ := hX.down
  all_goals obtain ⟨hRP, hG, hV⟩ := hY.down
  all_goals have hchk' : M.getByte (m.getMem (top + 24#64) + 352#64) = boolByte tc.checked := hchk
  all_goals obtain ⟨hlT, hlF⟩ := preA_lens hA
  all_goals have hln := hV.2.2.2.1
  all_goals have hwl := sliceArgs_len hV.2.2.1
  · rw [hchk'] at hc
    have hG' := hG.trans (afterRows_unchecked a ws claim rs (chk_false hc))
    refine ok928_okF env a p i L hp hk hstk hn h16 hW hC hx2 _ _ ⟨⟨?_, hB, h38, hRH, hRo⟩, ?_,
      live_rows hRo hRP, tc, rs, hG', hV.1, hln, hV.2.2.2.2⟩ <;> rfl
  all_goals
    rw [hchk'] at hc_1
    have hG' := hG.trans (afterRows_checked a ws claim rs (chk_true hc_1))
    first | rw [BitVec.lt_def, hc8] at hc_2 | rw [BitVec.le_def, hc8] at hc_2
    try rw [hc8] at hc
  rotate_left
  rotate_left
  all_goals try
    have hz : (zip4 a.tables rs a.forms ws).length ≤ 0 := by
      rw [zip4_length]
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
      omega
    rw [termRest_end a ws claim rs tc (0, 0) hz] at hG'
    exact fin_okF env a p i L hp hk hstk hn h16 hW hC hx2 _ _ ⟨⟨rfl, hB, h38, hRH, hRo⟩, live_rows hRo hRP, claim,
      tc, rs, 0, hV.1, hV.2.1, hln, hV.2.2.2.2, (congrArg Prod.fst Model.limbs_zero).symm,
      (congrArg Prod.snd Model.limbs_zero).symm, hG'⟩
  all_goals
    have hnz : ((R .x27).toNat ≠ 0 ∧ (R .x27).toNat < (regs .x12).toNat) ∨
        ((regs .x12).toNat ≠ 0 ∧ (regs .x12).toNat ≤ (R .x27).toNat) := by
      first
        | exact .inl ⟨fun h => hc (BitVec.eq_of_toNat_eq h), hc_2⟩
        | exact .inr ⟨fun h => hc (BitVec.eq_of_toNat_eq h), hc_2⟩
    have h12' : R .x12 = regs .x11 := h12.resolve_left (by omega)
    have hRP' : M.getMem (top + 18446744073709551496#64) = RP := hRH.2.1
    have hW' : M.getMem (top + 18446744073709551472#64) = W := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨b1, n1⟩ := base_slot (a := top + 18446744073709551392#64)
      (v := M.getMem (top + 18446744073709551472#64)) hC hB hlim (by tn) (by tn)
    have hk' : ∀ b : Word, b.toNat < (env.next M).toNat →
        (M.setMem (top + 18446744073709551392#64) (M.getMem (top + 18446744073709551472#64))).getMem b =
          M.getMem b := fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
        have := hB.1.1.2.1; have := env.layout; have : (top + 18446744073709551392#64).toNat = top.toNat - 224 := by tn
        omega))
    have hTC : Runtime.SavedT.Saved top tcCs (tcVs regs W)
        (M.setMem (top + 18446744073709551392#64) (M.getMem (top + 18446744073709551472#64))) := by
      obtain ⟨f70, f58, f78, f48, f38, f30, f18, f10, f28, f20, -⟩ := hF
      have e392 : (top + 18446744073709551392#64).toNat = top.toNat - 224 := by tn
      refine ⟨(MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e392]; tn))).trans f48,
        MachineState.getMem_setMem_eq.trans hW',
        (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e392]; tn))).trans f30,
        (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e392]; tn))).trans f28,
        (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e392]; tn))).trans f20,
        (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e392]; tn))).trans f10,
        (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e392]; tn))).trans f18,
        (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e392]; tn))).trans f38, trivial⟩
    have hRH' := Saved.store (c := 18446744073709551392#64) (v := M.getMem (top + 18446744073709551472#64)) hRH
      (by decide)
    have hV' := hV.keep (keepV_set (a := top + 18446744073709551392#64)
      (v := M.getMem (top + 18446744073709551472#64)) hlim hB.1.1.2.1 (by tn) (by tn)).1 hC hB hlim
      hWt hRo
    refine hloop _ _ ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, b1, hTC, hRH', hRo.keep (by rw [n1]) hk',
      hWt.mono (by rw [n1])⟩, ws, claim, tc, rs, (0, 0), chk_true hc_1, hG', hV', ?_, ?_, ?_⟩
    · rfl
    · rw [Tactic.rf_get_x8, hRP']
    · rw [Tactic.rf_get_x11, hW']
    · rw [Tactic.rf_get_x12, h12']
    · rfl
    · rfl
    rotate_left 5
    · rfl
    · exact (congrArg Prod.fst Model.limbs_zero).symm
    · exact (congrArg Prod.snd Model.limbs_zero).symm
    all_goals try rw [Tactic.rf_get_x27]
    all_goals try rw [hc8]
    all_goals omega

set_option rv_sym.heap true in
/-- **The zip's length after the rows** (instructions 481 to 488), with values:
    `min(tables.len(), n, bus_forms.len())`. -/
theorem z481_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top)
    {P N W RP : Word} {n : Nat}
    (hok : ∀ R M, S315F env a ret top regs m P N W RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S481F env a ret top regs m P N W RP n R M ∧ (regs .x12 = 0#64 → RP.toNat ≤ (env.next M).toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 962, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨⟨hR, hB, hF, hPt, hWt, hRH, hRo⟩, h27, h23, h12⟩, pt, claim, tc, rs, hG, hT, hCl, hWs, hln,
    hRs⟩, hRP⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have htr : M.getMem (top + 24#64) = m.getMem (top + 24#64) := (keep_args4 hC (by omega) hx2 hB).2.2.2
  have h58 : M.getMem (top + 18446744073709551368#64) = regs .x16 := hF.2.1
  have h38 : M.getMem (top + 18446744073709551336#64) = regs .x10 := hF.2.2.2.2.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have htop := (hC.lts (by omega)).2.2
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hWt (And.intro hRH hRo))))
  have hV : VF env a top regs m M W RP n (wts a pt) claim tc rs := ⟨hT, hCl, hWs, hln, hRs⟩
  have hY := PLift.up (And.intro hRP (And.intro hG hV))
  clear hB hF hPt hWt hRH hRo hRP hG hT hCl hWs hln hRs hV
  rv_introT hR
  rv_symT hp stop [630] with [hlim]
  all_goals
    obtain ⟨hB, hF, hWt, hRH, hRo⟩ := hX.down
    obtain ⟨hRP, hG, hV⟩ := hY.down
    have hn := hRo.2.2.1
    refine hok _ _ ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, .inr ?_, hB, hF, hRH, hRo, hWt⟩, ?_, hRP, _, claim, tc, rs, hG,
      hV⟩
    · rfl
    · rw [Tactic.rf_get_x13, h38]
    · rw [Tactic.rf_get_x10, htr]
    rotate_left 3
    · rw [Tactic.rf_get_x12, h12]
    all_goals rw [Tactic.rf_get_x27]
    all_goals rw [h58] at hc
    all_goals try rw [h58]
    all_goals try rw [BitVec.lt_def] at hc
    all_goals try rw [BitVec.le_def] at hc
    all_goals try rw [BitVec.lt_def] at hc_1
    all_goals try rw [BitVec.le_def] at hc_1
    all_goals try rw [h27] at hc hc_1
    all_goals try rw [h27]
    all_goals omega

set_option rv_sym.heap true in
/-- **The zip's length with no rows** (instructions 312 to 314), with values: `0`. -/
theorem z312_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top)
    {P N W RP : Word}
    (hok : ∀ R M, S315F env a ret top regs m P N W RP 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S312F env a ret top regs m P N W RP 0 R M ∧ (regs .x12 = 0#64 → RP.toNat ≤ (env.next M).toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 624, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨hR, hB, hF, hPt, hWt, hRH, hRo⟩, pt, claim, tc, rs, hG, hT, hCl, hWs, hln, hRs⟩, hRP⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have htr : M.getMem (top + 24#64) = m.getMem (top + 24#64) := (keep_args4 hC (by omega) hx2 hB).2.2.2
  have h38 : M.getMem (top + 18446744073709551336#64) = regs .x10 := hF.2.2.2.2.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have htop := (hC.lts (by omega)).2.2
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hWt (And.intro hRH hRo))))
  have hV : VF env a top regs m M W RP 0 (wts a pt) claim tc rs := ⟨hT, hCl, hWs, hln, hRs⟩
  have hY := PLift.up (And.intro hRP (And.intro hG hV))
  clear hB hF hPt hWt hRH hRo hRP hG hT hCl hWs hln hRs hV
  rv_introT hR
  rv_symT hp stop [630] with [hlim]
  obtain ⟨hB, hF, hWt, hRH, hRo⟩ := hX.down
  obtain ⟨hRP, hG, hV⟩ := hY.down
  refine hok _ _ ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, .inl ?_, hB, hF, hRH, hRo, hWt⟩, ?_, hRP, _, claim, tc, rs, hG,
    hV⟩
  · rfl
  · rw [Tactic.rf_get_x13, h38]
  · rw [Tactic.rf_get_x10, htr]
  all_goals rw [Tactic.rf_get_x27]
  all_goals first | exact Nat.zero_le _ | rfl | simp

end Rv64mc.Proof.Bus.TableSumcheckW.Term

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Term.ok928_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Term.ok928_okF

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Term.fin_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Term.fin_okF

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Term.z630_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Term.z630_okF

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Term.z481_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Term.z481_okF

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Term.z312_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Term.z312_okF
