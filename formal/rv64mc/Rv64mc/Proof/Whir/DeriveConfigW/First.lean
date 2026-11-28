/-
  Rv64mc.Proof.Whir.DeriveConfigW.First

  `derive_config`'s first pass with contents: `DeriveConfigT`'s `g0_ok`, `e2_ok`, `e3_ok` re-run with both vectors'
  words (`Cts`) added to their invariants. From `folds = [6]`, `log_inv_rates = [r]` and `r + 3` in `x22`: the
  `grow_one` of `log_inv_rates` (`g0_okW`), its second element `r + 3` and `folds`' `grow_one` (`e2_okW`), `folds`'
  second element `4`, then the loop's head with both vectors the ladder's first two (`e3_okW`; no ladder of two
  levels is admissible, so the exit there is unreachable).

  ## Main definitions

  * `G0InvW`, `E2InvW`, `E3InvW`

  ## Main results

  * `cnt_eq`, `g0_okW`, `e2_okW`, `e3_okW`
-/

import Rv64mc.Proof.Whir.DeriveConfigW.Loop

namespace Rv64mc.Proof.Whir.DeriveConfigW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.GrowOneT (GrowOneSpecT)
open Rv64mc.Proof.Whir.DeriveConfigT
open Rv64mc.Gen.Verifier.Whir.DeriveConfig (Link tmpl)

/-- The passes' count `(log_n - 12) >> 2` as a number. -/
theorem cnt_eq {x : Word} (h16 : 16 ≤ x.toNat) (h30 : x.toNat ≤ 30) :
    ((x + 18446744073709551604#64) >>> 2).toNat = (x.toNat - 12) / 4 := by
  have e : (x + 18446744073709551604#64).toNat = x.toNat - 12 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_ushiftRight, e, Nat.shiftRight_eq_div_pow]

/-- At the first `grow_one` with contents: `G0Inv`, `r + 3` in `x22`, `folds = [6]`, `log_inv_rates = [r]`. -/
def G0InvW (env : Env) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (qp ql : Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  G0Inv env L ret top regs m qp ql R M ∧ R .x22 = BitVec.ofNat 64 ((regs .x12).toNat + 3) ∧
    Cts top (fv (regs .x11).toNat 1) (rv (regs .x11).toNat (regs .x12).toNat 1) M

/-- After `log_inv_rates` has room, with contents: `E2Inv`, `r + 3` in `x22`, both vectors the ladder's first. -/
def E2InvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (qp ql : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  E2Inv env ret top regs m qp ql R M ∧ R .x22 = BitVec.ofNat 64 ((regs .x12).toNat + 3) ∧
    Cts top (fv (regs .x11).toNat 1) (rv (regs .x11).toNat (regs .x12).toNat 1) M

/-- After `folds` has room, with contents: `E3Inv`, `folds = [6]`, `log_inv_rates = [r, r + 3]`. -/
def E3InvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (qp ql : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  E3Inv env ret top regs m qp ql R M ∧
    Cts top (fv (regs .x11).toNat 1) (rv (regs .x11).toNat (regs .x12).toNat 2) M

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- The first pass with contents: `log_inv_rates` grown (it is full), its word moved. -/
theorem g0_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 192 + needG ≤ need) (hgo : GrowOneSpecT env 8 8 p L.growOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {qp ql : Word}
    (hE : ∀ R M, E2InvW env ret top regs m qp ql R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G0InvW env L ret top regs m qp ql R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 111, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinvW
  obtain ⟨hinv, h22, hC⟩ := hinvW
  obtain ⟨-, -, -, -, -, hBM, ⟨hHf, hHr⟩, hQ⟩ := id hinv
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  obtain ⟨hbr, hcr, hlr, hnr, hpr⟩ := id hHr
  have hnM := hBM.1.2.1
  obtain ⟨hpr0, hprl, hpra⟩ := hbr.resolve_left (by omega)
  unfold Env.Live at hprl
  have hfv := hHf.live (by omega)
  have hX : True → _ := fun _ => And.intro hC (And.intro h22 (And.intro hbr (And.intro hfv hHf.2.2.2.1)))
  clear hC h22 hfv
  rv_introT hinv
  rv_symT hp stop [114] with [hL, hlim] using [hgo]
  iterate 4
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdr_r top).1, (hdr_r top).2]
      first
        | exact hcr
        | exact .inr ⟨hpr0, by unfold Env.Live; omega, hpra⟩
        | exact .inr (by unfold Env.Live; omega)
  · obtain ⟨hC, h22, hbr, hfv, hnf⟩ := hX trivial
    have h21 := hret1_21
    rw [(hdr_r top).1, (hdr_r top).2] at h21
    have hC1 := hC.grow_r hlim rfl hret1_14 ⟨hret1_16, hret1_17, hret1_18⟩ hbr h21
      (by rw [length_rv (by omega)]; exact hnr) (by rw [length_fv (by omega)]; exact hnf) hfv
    obtain ⟨hB1, hH1, hroom⟩ := grow_r hBM ⟨hHf, hHr⟩ hlim rfl hret1_14 hret1_23 hret1_15 hret1_16 hret1_17 hret1_21
      hret1_22
    exact hE _ _ ⟨⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩, by rv_closeT,
      by rv_closeT, by rv_closeT, hB1, hH1, hroom, hQ⟩, by rv_closeT, hC1⟩

set_option rv_sym.heap true in
/-- The first pass with contents: `log_inv_rates`' second element `r + 3` and length, `folds` grown if full. -/
theorem e2_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 192 + needG ≤ need) (hgo : GrowOneSpecT env 8 8 p L.growOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {qp ql : Word}
    (hE : ∀ R M, E3InvW env ret top regs m qp ql R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, E2InvW env ret top regs m qp ql R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinvW
  obtain ⟨hinv, h22, hC⟩ := hinvW
  obtain ⟨-, -, -, -, hBM, ⟨hHf, hHr⟩, hroom, hQ⟩ := id hinv
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  have hlay := env.layout
  obtain ⟨hbr, hcr, hlr, hnr, hpr⟩ := id hHr
  have hnM := hBM.1.2.1
  obtain ⟨hpr0, hprl, hpra⟩ := hbr.resolve_left (by omega)
  unfold Env.Live at hprl
  have hA1 : (M.getMem (top + 18446744073709551456#64) + 8#64).toNat =
      (M.getMem (top + 18446744073709551456#64)).toNat + 8 := toNat_add_ofNat (by omega)
  -- the contents after the element and the length, hidden from the executor's `omega` calls
  have hfv := hHf.live (by omega)
  have hC2 := hC.push_r_stk (v := R .x22) (a := top + 18446744073709551464#64) (w := 2#64)
    (b := M.getMem (top + 18446744073709551456#64) + 8#64) hlim (by rw [hA1, length_rv (by omega)])
    (by rw [length_rv (by omega)]; exact hroom) (by omega) (by rw [length_fv (by omega)]; exact hHf.2.2.2.1)
    (by omega) (by tn) (ne_off (by decide)) (ne_off (by decide)) (ne_off (by decide)) (ne_off (by decide))
  have e : rv (regs .x11).toNat (regs .x12).toNat 1 ++ [R .x22] = rv (regs .x11).toNat (regs .x12).toNat (1 + 1) := by
    rw [h22, rv_succ (n := 1) (by omega)]
  rw [e] at hC2
  have hX : True → _ := fun _ => hC2
  clear hC hC2 h22 e hfv
  have hha : (M.getMem (top + 18446744073709551456#64) + 8#64).toNat < env.heapEnd.toNat := by omega
  have hhp : (env.next m).toNat ≤ (M.getMem (top + 18446744073709551456#64) + 8#64).toNat ∧
      (M.getMem (top + 18446744073709551456#64) + 8#64).toNat < (env.next M).toNat := by
    rw [hA1]; omega
  have hB2 := (hBM.heap (v := R .x22) hlim hhp.1 hhp.2).stk
    (v := 2#64) (a := top + 18446744073709551464#64) hlim (by tn) (by tn)
  have hHf2 := (hHf.heap (v := R .x22) (by tn) (by tn) (by tn) hha).stk (a := top + 18446744073709551464#64)
    (v := 2#64) (ne_off (by decide)) (ne_off (by decide)) (ne_off (by decide)) (by tn)
  have hHr2 := (hHr.heap (v := R .x22) (by tn) (by tn) (by tn) hha).len (n' := 2) (ne_off (by decide))
    (ne_off (by decide)) (by tn) (by
      rw [MachineState.getMem_setMem_ne (heap_ne (x := top + 18446744073709551448#64) (by tn) hha)]
      omega)
  have rd2 : ∀ c : Word, c ≠ 18446744073709551464#64 → env.stackLimit.toNat ≤ (top + c).toNat →
      ((M.setMem (M.getMem (top + 18446744073709551456#64) + 8#64) (R .x22)).setMem (top + 18446744073709551464#64)
        2#64).getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    rw [MachineState.getMem_setMem_ne (ne_off h1), MachineState.getMem_setMem_ne (heap_ne h2 hha)]
  have hnf := hHf.2.2.2.1
  rv_introT hinv
  clear hinv_24 hinv_29 hinv_35 hbr
  rv_symT hp stop [132] with [hL, hlim] using [hgo]
  -- room
  · have hne : 1 ≠ (M.getMem (top + 18446744073709551424#64)).toNat := fun h => hc (BitVec.eq_of_toNat_eq h.symm)
    refine hE _ _ ⟨⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩, ?_, by rv_closeT,
      by rv_closeT, hB2, hHf2, ?_, hHr2, hQ⟩, hX trivial⟩
    · simp only [Tactic.rf]; rw [rd2 _ (by decide) (by tn)]
    · rw [rd2 _ (by decide) (by tn)]; omega
  -- full: `grow_one`'s precondition
  iterate 4
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdr_f top).1, (hdr_f top).2]
      first
        | exact hHf2.2.1
        | exact hHf2.1
        | exact hHf2.1.live
  -- grown
  · have h21 := hret1_21
    rw [(hdr_f top).1, (hdr_f top).2] at h21
    have hC3 := (hX trivial).grow_f hlim rfl hret1_14 ⟨hret1_16, hret1_17, hret1_18⟩ hHf2.1 h21
      (by rw [length_fv (by omega)]; exact hHf2.2.2.2.1) (by rw [length_rv (by omega)]; exact hHr2.2.2.2.1)
      (hHr2.live (by omega))
    obtain ⟨hB1, hHf1, hroom, hHr1, hk19⟩ := grow_f hB2 hHf2 hHr2 hlim rfl hret1_14 hret1_23 hret1_15 hret1_16
      hret1_17 hret1_21 hret1_22
    refine hE _ _ ⟨⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩, ?_, by rv_closeT,
      by rv_closeT, hB1, hHf1, hroom, hHr1, hQ⟩, hC3⟩
    simp only [Tactic.rf]; rw [hk19, rd2 _ (by decide) (by tn)]

set_option rv_sym.heap true in
/-- The first pass with contents: `folds`' second element `4` and length, then on to the loop's head. -/
theorem e3_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 192 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {qp ql : Word}
    (hLp : ∀ k R M, LInvW env ret top regs m qp ql ((regs .x11 + 18446744073709551604#64) >>> 2) k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 168, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, E3InvW env ret top regs m qp ql R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinvW
  obtain ⟨hinv, hC⟩ := hinvW
  obtain ⟨-, -, -, -, hBM, hHf, hroom, hHr, hQ⟩ := id hinv
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  have hlay := env.layout
  obtain ⟨hbf, hcf, hlf, hnf, hpf⟩ := id hHf
  have hnM := hBM.1.2.1
  obtain ⟨hpf0, hpfl, hpfa⟩ := hbf.resolve_left (by omega)
  unfold Env.Live at hpfl
  have hA1 : (M.getMem (top + 18446744073709551432#64) + 8#64).toNat =
      (M.getMem (top + 18446744073709551432#64)).toNat + 8 := toNat_add_ofNat (by omega)
  -- the contents after the element and the length, hidden from the executor's `omega` calls
  have hadm := adm hQ
  have hcN := cnt_eq hadm.1 hadm.2.1
  have hrv := hHr.live (by omega)
  have hC3 := hC.push_f_stk (v := 4#64) (a := top + 18446744073709551440#64) (w := 2#64)
    (b := M.getMem (top + 18446744073709551432#64) + 8#64) hlim (by rw [hA1, length_fv (by omega)])
    (by rw [length_fv (by omega)]; exact hroom) (by omega) (by rw [length_rv (by omega)]; exact hHr.2.2.2.1)
    (by omega) (by tn) (ne_off (by decide)) (ne_off (by decide)) (ne_off (by decide)) (ne_off (by decide))
  have e : fv (regs .x11).toNat 1 ++ [4#64] = fv (regs .x11).toNat (0 + 2) := by
    rw [fv_succ (n := 1) (by omega)]; simp
  rw [e] at hC3
  have hX : True → _ := fun _ => And.intro hC3 (And.intro hcN hadm)
  clear hC hC3 e hrv hcN hadm
  have hha : (M.getMem (top + 18446744073709551432#64) + 8#64).toNat < env.heapEnd.toNat := by omega
  have hhp : (env.next m).toNat ≤ (M.getMem (top + 18446744073709551432#64) + 8#64).toNat ∧
      (M.getMem (top + 18446744073709551432#64) + 8#64).toNat < (env.next M).toNat := by
    rw [hA1]; omega
  have hB3 := (hBM.heap (v := 4#64) hlim hhp.1 hhp.2).stk (v := 2#64) (a := top + 18446744073709551440#64) hlim
    (by tn) (by tn)
  have hHf3 := (hHf.heap (v := 4#64) (by tn) (by tn) (by tn) hha).len (n' := 2) (ne_off (by decide))
    (ne_off (by decide)) (by tn) (by
      rw [MachineState.getMem_setMem_ne (heap_ne (x := top + 18446744073709551424#64) (by tn) hha)]
      omega)
  have hHr3 := (hHr.heap (v := 4#64) (by tn) (by tn) (by tn) hha).stk (a := top + 18446744073709551440#64)
    (v := 2#64) (ne_off (by decide)) (ne_off (by decide)) (ne_off (by decide)) (by tn)
  have rd2 : ∀ c : Word, c ≠ 18446744073709551440#64 → env.stackLimit.toNat ≤ (top + c).toNat →
      ((M.setMem (M.getMem (top + 18446744073709551432#64) + 8#64) 4#64).setMem (top + 18446744073709551440#64)
        2#64).getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    rw [MachineState.getMem_setMem_ne (ne_off h1), MachineState.getMem_setMem_ne (heap_ne h2 hha)]
  rv_introT hinv
  clear hinv_24 hinv_30 hinv_35 hbf
  rv_symT hp stop [168, 212] with [hlim]
  -- no further pass: unreachable, every admissible ladder has a third level
  · exfalso
    obtain ⟨-, hcN, hadm⟩ := hX trivial
    have := congrArg BitVec.toNat hc
    rw [hcN] at this
    simp only [BitVec.toNat_ofNat] at this
    omega
  -- the loop
  · obtain ⟨hC3, hcN, -⟩ := hX trivial
    have hc0 : ((regs .x11 + 18446744073709551604#64) >>> 2).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    refine hLp (((regs .x11 + 18446744073709551604#64) >>> 2).toNat - 1) _ _ ⟨0, ⟨by omega,
      ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩,
      ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩, ?_, ?_, hB3, ⟨hHf3, hHr3⟩, hQ⟩,
      hcN, hC3⟩
    · simp only [Tactic.rf]; rw [rd2 _ (by decide) (by tn)]
    · simp only [Tactic.rf]; rw [rd2 _ (by decide) (by tn)]

end Rv64mc.Proof.Whir.DeriveConfigW
