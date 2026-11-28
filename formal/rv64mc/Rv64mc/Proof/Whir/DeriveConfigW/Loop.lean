/-
  Rv64mc.Proof.Whir.DeriveConfigW.Loop

  `derive_config`'s ladder loop with contents (`loopW`): `DeriveConfigT.loop`'s parts (`head_ok`, `a_ok`, `b_ok`)
  re-run with both vectors' words (`Cts`) added to their invariants: after `j` passes both hold the ladder's first
  `j + 2` words; the head reads back the last rate and fold (`rv_get`, `fv_get`), the pass pushes the next rate
  `r + 3 (j + 2)` and the fold `4` (`Cts.push_r`, `Cts.push_f`), `grow_one` moves a buffer (`Cts.grow_r`,
  `Cts.grow_f`).

  ## Main definitions

  * `LInvW`, `AInvW`, `BInvW`, `XInvW`

  ## Main results

  * `head_okW`, `a_okW`, `b_okW`, `loopW`
-/

import Rv64mc.Proof.Whir.DeriveConfigW.Cts

namespace Rv64mc.Proof.Whir.DeriveConfigW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.GrowOneT (GrowOneSpecT)
open Rv64mc.Proof.Whir.DeriveConfigT
open Rv64mc.Gen.Verifier.Whir.DeriveConfig (Link tmpl)

/-- The loop's head with contents: `LInv` at `j` passes, the passes' count `c` the ladder's, both vectors holding the
    ladder's first `j + 2` words. -/
def LInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (qp ql c : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ j, (c.toNat = j + 1 + k ∧ BaseR top regs qp ql R ∧ LoopR c j R ∧
    R .x10 = M.getMem (top + 18446744073709551432#64) ∧ R .x19 = M.getMem (top + 18446744073709551456#64) ∧
    BaseM env ret top regs m M ∧ Hds env top m (j + 2) M ∧ QueriesOk env (regs .x11).toNat (regs .x12).toNat qp ql) ∧
    c.toNat = ((regs .x11).toNat - 12) / 4 ∧
    Cts top (fv (regs .x11).toNat (j + 2)) (rv (regs .x11).toNat (regs .x12).toNat (j + 2)) M

/-- After `log_inv_rates` has room, with contents: `AInv`, the last rate and fold read back in `x23`, `x26`. -/
def AInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (qp ql c : Word) (j k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  AInv env ret top regs m qp ql c j k R M ∧ c.toNat = ((regs .x11).toNat - 12) / 4 ∧
    Cts top (fv (regs .x11).toNat (j + 2)) (rv (regs .x11).toNat (regs .x12).toNat (j + 2)) M ∧
    R .x23 = BitVec.ofNat 64 ((regs .x12).toNat + 3 * (j + 1)) ∧ R .x26 = 4#64

/-- After `log_inv_rates`' element, with contents: `BInv`, `log_inv_rates` holding the ladder's first `j + 3` words,
    `folds` its first `j + 2`. -/
def BInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (qp ql c : Word) (j k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  BInv env ret top regs m qp ql c j k R M ∧ c.toNat = ((regs .x11).toNat - 12) / 4 ∧
    Cts top (fv (regs .x11).toNat (j + 2)) (rv (regs .x11).toNat (regs .x12).toNat (j + 3)) M

/-- At the ladder's end, with contents: `XInv` with `n` the ladder's length, both vectors holding it. -/
def XInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (qp ql : Word) (n : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  XInv env ret top regs m qp ql n R M ∧ n = ((regs .x11).toNat - 12) / 4 + 2 ∧
    Cts top (fv (regs .x11).toNat n) (rv (regs .x11).toNat (regs .x12).toNat n) M

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- The loop's head with contents: the two last elements read back, `log_inv_rates` grown if full. -/
theorem head_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 192 + needG ≤ need) (hgo : GrowOneSpecT env 8 8 p L.growOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {qp ql c : Word} {k : Nat} :
    ∀ R M, LInvW env ret top regs m qp ql c k R M →
      (∀ j R M, AInvW env ret top regs m qp ql c j k R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 188, ret, top⟩ :: rest, R, M⟩) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 168, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinvW hA
  obtain ⟨j, hinv, hcN, hC⟩ := hinvW
  obtain ⟨hcj, hinv⟩ := hinv
  have hBM := hinv.2.2.2.2.1
  have hHf := hinv.2.2.2.2.2.1.1
  have hHr := hinv.2.2.2.2.2.1.2
  have hQ := hinv.2.2.2.2.2.2
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  obtain ⟨hbf, hcf, hlf, hnf, hpf⟩ := id hHf
  obtain ⟨hbr, hcr, hlr, hnr, hpr⟩ := id hHr
  have hnM := hBM.1.2.1
  obtain ⟨hpf0, hpfl, hpfa⟩ := hbf.resolve_left (by omega)
  obtain ⟨hpr0, hprl, hpra⟩ := hbr.resolve_left (by omega)
  unfold Env.Live at hpfl hprl
  have hj8 : (BitVec.ofNat 64 (8 * j)).toNat = 8 * j := by rw [BitVec.toNat_ofNat]; omega
  have hA1 : (M.getMem (top + 18446744073709551456#64) + BitVec.ofNat 64 (8 * j) + 8#64).toNat =
      (M.getMem (top + 18446744073709551456#64)).toNat + 8 * j + 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hj8]; simp only [BitVec.toNat_ofNat]; omega
  have hA2 : (M.getMem (top + 18446744073709551432#64) + BitVec.ofNat 64 (8 * j) + 8#64).toNat =
      (M.getMem (top + 18446744073709551432#64)).toNat + 8 * j + 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hj8]; simp only [BitVec.toNat_ofNat]; omega
  -- the values read back, and what `grow_one` needs of the contents, hidden from the executor's `omega` calls
  have hadm := adm hQ
  have hv23 := rv_get hC.2.1 (k := j + 1)
    (b := M.getMem (top + 18446744073709551456#64) + BitVec.ofNat 64 (8 * j) + 8#64)
    (by omega) (by omega) (by rw [hA1]; omega)
  have hv26 := fv_get hC.1 (k := j + 1)
    (b := M.getMem (top + 18446744073709551432#64) + BitVec.ofNat 64 (8 * j) + 8#64)
    (by omega) (by omega) (by omega) (by rw [hA2]; omega)
  have hX : True → _ := fun _ => And.intro hC (And.intro hv23 (And.intro hv26 hbr))
  clear hC hv23 hv26
  rv_introT hinv
  clear hinv_28 hinv_33 hinv_38 hbf hbr
  rv_symT hp stop [188] with [hL, hlim] using [hgo]
  -- room: on to the next element
  · have hne : j + 2 ≠ (M.getMem (top + 18446744073709551448#64)).toNat := fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, h]; exact Nat.mod_eq_of_lt (M.getMem _).isLt))
    obtain ⟨hC, hv23, hv26, -⟩ := hX trivial
    exact hA j _ _ ⟨⟨hcj, ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩,
      ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩, by rv_closeT, hBM, ⟨hHf, hHr⟩,
      by omega, hQ⟩, hcN, hC, by rv_closeT, by rv_closeT⟩
  -- full: `grow_one`'s precondition
  iterate 4
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdr_r top).1, (hdr_r top).2]
      first
        | exact hcr
        | exact .inr ⟨hpr0, by unfold Env.Live; omega, hpra⟩
        | exact .inr (by unfold Env.Live; omega)
  -- grown
  · obtain ⟨hC, hv23, hv26, hbr⟩ := hX trivial
    have h21 := hret1_21
    rw [(hdr_r top).1, (hdr_r top).2] at h21
    have hC1 := hC.grow_r hlim rfl hret1_14 ⟨hret1_16, hret1_17, hret1_18⟩ hbr h21
      (by rw [length_rv (by omega)]; exact hnr) (by rw [length_fv (by omega)]; exact hnf) (by omega)
    obtain ⟨hB1, hH1, hroom⟩ := grow_r hBM ⟨hHf, hHr⟩ hlim rfl hret1_14 hret1_23 hret1_15 hret1_16 hret1_17 hret1_21
      hret1_22
    exact hA j _ _ ⟨⟨hcj, ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩,
      ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩, by rv_closeT, hB1, hH1, hroom, hQ⟩,
      hcN, hC1, by rv_closeT, by rv_closeT⟩

/-- The next rate from the last rate and fold: `a + 4 - 1`. -/
theorem add4m1 (a : Nat) : BitVec.ofNat 64 a + 4#64 + 18446744073709551615#64 = BitVec.ofNat 64 (a + 3) := by
  rw [BitVec.add_assoc, show (4#64 : BitVec 64) + 18446744073709551615#64 = 3#64 from rfl, BitVec.ofNat_add]

set_option rv_sym.heap true in
/-- `log_inv_rates`' next element `r + 3 (j + 2)` (the last rate plus the last fold less one), its length, `folds`
    grown if full. -/
theorem a_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 192 + needG ≤ need) (hgo : GrowOneSpecT env 8 8 p L.growOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {qp ql c : Word} {j k : Nat} :
    ∀ R M, AInvW env ret top regs m qp ql c j k R M →
      (∀ R M, BInvW env ret top regs m qp ql c j k R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 152, ret, top⟩ :: rest, R, M⟩) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 188, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinvW hB
  obtain ⟨hinv, hcN, hC, h23, h26⟩ := hinvW
  obtain ⟨hcj, -, -, -, hBM, ⟨hHf, hHr⟩, hroom, hQ⟩ := id hinv
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  have hlay := env.layout
  obtain ⟨hbf, hcf, hlf, hnf, hpf⟩ := id hHf
  obtain ⟨hbr, hcr, hlr, hnr, hpr⟩ := id hHr
  have hnM := hBM.1.2.1
  have hnM0 := hBM.1.1
  obtain ⟨hpf0, hpfl, hpfa⟩ := hbf.resolve_left (by omega)
  obtain ⟨hpr0, hprl, hpra⟩ := hbr.resolve_left (by omega)
  unfold Env.Live at hpfl hprl
  have hj8 : (BitVec.ofNat 64 (8 * j)).toNat = 8 * j := by rw [BitVec.toNat_ofNat]; omega
  have hA1 : (M.getMem (top + 18446744073709551456#64) + BitVec.ofNat 64 (8 * j) + 16#64).toNat =
      (M.getMem (top + 18446744073709551456#64)).toNat + 8 * j + 16 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hj8]; simp only [BitVec.toNat_ofNat]; omega
  have hj3 : BitVec.ofNat 64 (j + 2) + 1#64 = BitVec.ofNat 64 (j + 3) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- the contents after the element and the length, hidden from the executor's `omega` calls
  have hadm := adm hQ
  have hv : R .x23 + R .x26 + 18446744073709551615#64 = BitVec.ofNat 64 ((regs .x12).toNat + 3 * (j + 2)) := by
    rw [h23, h26, add4m1, show (regs .x12).toNat + 3 * (j + 1) + 3 = (regs .x12).toNat + 3 * (j + 2) by omega]
  have hC2 := hC.push_r_stk (v := R .x23 + R .x26 + 18446744073709551615#64) (a := top + 18446744073709551464#64)
    (b := M.getMem (top + 18446744073709551456#64) + BitVec.ofNat 64 (8 * j) + 16#64)
    (w := BitVec.ofNat 64 (j + 3)) hlim (by rw [hA1, length_rv (by omega)]; omega)
    (by rw [length_rv (by omega)]; exact hroom) (by omega) (by rw [length_fv (by omega)]; exact hnf) (by omega)
    (by tn) (ne_off (by decide)) (ne_off (by decide)) (ne_off (by decide)) (ne_off (by decide))
  have e : rv (regs .x11).toNat (regs .x12).toNat (j + 2) ++ [R .x23 + R .x26 + 18446744073709551615#64] =
      rv (regs .x11).toNat (regs .x12).toNat (j + 2 + 1) := by rw [hv, rv_succ (n := j + 2) (by omega)]
  rw [e] at hC2
  have hX : True → _ := fun _ => hC2
  clear hC hC2 h23 h26 hv e
  rv_introT hinv
  clear hinv_28 hinv_33 hinv_39 hbf hbr
  have hhp : (env.next m).toNat ≤ (M.getMem (top + 18446744073709551456#64) + BitVec.ofNat 64 (8 * j) + 16#64).toNat ∧
      (M.getMem (top + 18446744073709551456#64) + BitVec.ofNat 64 (8 * j) + 16#64).toNat < (env.next M).toNat := by
    rw [hA1]; omega
  have hha : (M.getMem (top + 18446744073709551456#64) + BitVec.ofNat 64 (8 * j) + 16#64).toNat <
      env.heapEnd.toNat := by omega
  have hB2 := (hBM.heap (v := R .x23 + R .x26 + 18446744073709551615#64) hlim hhp.1 hhp.2).stk
    (v := BitVec.ofNat 64 (j + 3)) (a := top + 18446744073709551464#64) hlim (by tn) (by tn)
  have hHf2 := (hHf.heap (v := R .x23 + R .x26 + 18446744073709551615#64) (by tn) (by tn) (by tn)
    hha).stk (a := top + 18446744073709551464#64) (v := BitVec.ofNat 64 (j + 3)) (ne_off (by decide))
    (ne_off (by decide)) (ne_off (by decide)) (by tn)
  have hHr2 := (hHr.heap (v := R .x23 + R .x26 + 18446744073709551615#64) (by tn) (by tn) (by tn) hha).len
    (n' := j + 3) (ne_off (by decide)) (ne_off (by decide)) (by tn) (by
      rw [MachineState.getMem_setMem_ne (heap_ne (x := top + 18446744073709551448#64) (by tn) hha)]
      omega)
  have rd2 : ∀ c : Word, c ≠ 18446744073709551464#64 → env.stackLimit.toNat ≤ (top + c).toNat →
      ((M.setMem (M.getMem (top + 18446744073709551456#64) + BitVec.ofNat 64 (8 * j) + 16#64)
        (R .x23 + R .x26 + 18446744073709551615#64)).setMem (top + 18446744073709551464#64)
        (BitVec.ofNat 64 (j + 3))).getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    rw [MachineState.getMem_setMem_ne (ne_off h1), MachineState.getMem_setMem_ne (heap_ne h2 hha)]
  rv_symT hp stop [152] with [hL, hlim] using [hgo]
  all_goals simp only [hj3] at *
  -- room: on to `folds`' element
  · have hne : j + 2 ≠ (M.getMem (top + 18446744073709551424#64)).toNat := fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, h]; exact Nat.mod_eq_of_lt (M.getMem _).isLt))
    refine hB _ _ ⟨⟨hcj, ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩,
      ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩, by rv_closeT, ?_, hB2, hHf2, ?_, hHr2,
      hQ⟩, hcN, hX trivial⟩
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
    refine hB _ _ ⟨⟨hcj, ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩,
      ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩, by rv_closeT, ?_, hB1, hHf1, hroom, hHr1,
      hQ⟩, hcN, hC3⟩
    simp only [Tactic.rf]; rw [hk19, rd2 _ (by decide) (by tn)]

/-- The loop's exit test passes only with no pass left: then `c = j + 1`. -/
theorem cnt_done {c : Word} {j k : Nat} (h : c.toNat = j + 1 + k) (hc : 0#64 - c + BitVec.ofNat 64 (j + 3) = 2#64) :
    c.toNat = j + 1 := by
  have := c.isLt
  have e := congrArg BitVec.toNat hc
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at e
  omega

set_option rv_sym.heap true in
/-- `folds`' next element `4` and length, then the exit test: back to the head or on to the end. -/
theorem b_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 192 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {qp ql c : Word} {j k : Nat}
    (hX : ∀ R M, XInvW env ret top regs m qp ql (j + 3) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 212, ret, top⟩ :: rest, R, M⟩)
    (ih : ∀ k' R M, k' < k → LInvW env ret top regs m qp ql c k' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 168, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BInvW env ret top regs m qp ql c j k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 152, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinvW
  obtain ⟨hinv, hcN, hC⟩ := hinvW
  obtain ⟨hcj, -, -, -, -, hBM, hHf, hroom, hHr, hQ⟩ := id hinv
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  have hlay := env.layout
  obtain ⟨hbf, hcf, hlf, hnf, hpf⟩ := id hHf
  have hnM := hBM.1.2.1
  obtain ⟨hpf0, hpfl, hpfa⟩ := hbf.resolve_left (by omega)
  unfold Env.Live at hpfl
  have hj8 : (BitVec.ofNat 64 (8 * j)).toNat = 8 * j := by rw [BitVec.toNat_ofNat]; omega
  have hA1 : (M.getMem (top + 18446744073709551432#64) + BitVec.ofNat 64 (8 * j) + 16#64).toNat =
      (M.getMem (top + 18446744073709551432#64)).toNat + 8 * j + 16 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hj8]; simp only [BitVec.toNat_ofNat]; omega
  -- the contents after the length and the element, hidden from the executor's `omega` calls
  have hadm := adm hQ
  have hrv := hHr.live (by omega)
  have hC3 := hC.stk_push_f (v := 4#64) (a := top + 18446744073709551440#64) (w := BitVec.ofNat 64 (j + 3))
    (b := M.getMem (top + 18446744073709551432#64) + BitVec.ofNat 64 (8 * j) + 16#64) hlim
    (by rw [hA1, length_fv (by omega)]; omega) (by rw [length_fv (by omega)]; exact hroom) (by omega)
    (by rw [length_rv (by omega)]; exact hHr.2.2.2.1) (by omega)
    (by tn) (ne_off (by decide)) (ne_off (by decide)) (ne_off (by decide)) (ne_off (by decide))
  have e : fv (regs .x11).toNat (j + 2) ++ [4#64] = fv (regs .x11).toNat (j + 2 + 1) := by
    rw [fv_succ (n := j + 2) (by omega)]; simp
  rw [e] at hC3
  have hY : True → _ := fun _ => hC3
  clear hC hC3 hrv e
  have hha : (M.getMem (top + 18446744073709551432#64) + BitVec.ofNat 64 (8 * j) + 16#64).toNat <
      env.heapEnd.toNat := by omega
  have hhp : (env.next m).toNat ≤ (M.getMem (top + 18446744073709551432#64) + BitVec.ofNat 64 (8 * j) + 16#64).toNat ∧
      (M.getMem (top + 18446744073709551432#64) + BitVec.ofNat 64 (8 * j) + 16#64).toNat < (env.next M).toNat := by
    rw [hA1]; omega
  have hB3 := ((hBM.stk (v := BitVec.ofNat 64 (j + 3)) (a := top + 18446744073709551440#64) hlim (by tn) (by tn)).heap
    (v := 4#64) hlim hhp.1 (by rw [Env.next_setMem_stack (by tn)]; exact hhp.2))
  have hHf3 := (hHf.len (n' := j + 3) (ne_off (by decide)) (ne_off (by decide)) (by tn) (by omega)).heap
    (v := 4#64) (by tn) (by tn) (by tn) hha
  have hHr3 := (hHr.stk (a := top + 18446744073709551440#64) (v := BitVec.ofNat 64 (j + 3)) (ne_off (by decide))
    (ne_off (by decide)) (ne_off (by decide)) (by tn)).heap (v := 4#64) (by tn) (by tn) (by tn) hha
  have rd2 : ∀ c : Word, c ≠ 18446744073709551440#64 → env.stackLimit.toNat ≤ (top + c).toNat →
      ((M.setMem (top + 18446744073709551440#64) (BitVec.ofNat 64 (j + 3))).setMem
        (M.getMem (top + 18446744073709551432#64) + BitVec.ofNat 64 (8 * j) + 16#64) 4#64).getMem (top + c) =
        M.getMem (top + c) := fun c h1 h2 => by
    rw [MachineState.getMem_setMem_ne (heap_ne h2 hha), MachineState.getMem_setMem_ne (ne_off h1)]
  rv_introT hinv
  clear hinv_29 hinv_35 hinv_40 hbf
  rv_symT hp stop [168, 212] with [hlim]
  -- the ladder's end
  · have hc1 := cnt_done hcj hc
    exact hX _ _ ⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, hB3,
      ⟨hHf3, hHr3⟩, hQ⟩, by omega, hY trivial⟩
  -- back to the head
  · have hk := cnt_left hcj hc
    have h8 : BitVec.ofNat 64 (8 * j) + 8#64 = BitVec.ofNat 64 (8 * (j + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine ih (k - 1) _ _ (by omega) ⟨j + 1, ⟨by omega,
      ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩,
      ⟨by rv_closeT, ?_, by rv_closeT, by rv_closeT, by rv_closeT⟩, ?_, ?_, hB3, ⟨hHf3, hHr3⟩, hQ⟩, hcN, hY trivial⟩
    · simp only [Tactic.rf]; exact h8
    · simp only [Tactic.rf]; rw [rd2 _ (by decide) (by tn)]
    · simp only [Tactic.rf]; rw [rd2 _ (by decide) (by tn)]

/-- **The ladder's loop with contents**, from its head. -/
theorem loopW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 192 + needG ≤ need) (hgo : GrowOneSpecT env 8 8 p L.growOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {qp ql c : Word}
    (hX : ∀ n R M, XInvW env ret top regs m qp ql n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 212, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInvW env ret top regs m qp ql c k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 168, ret, top⟩ :: rest, R, M⟩ :=
  Total.loop (I := rvIsa) (LInvW env ret top regs m qp ql c) fun _ R M hI ih =>
    head_okW env p i L hp hL hnG hgo hstop hstk hal hW R M hI fun _ R M hA =>
      a_okW env p i L hp hL hnG hgo hstop hstk hal hW R M hA
        (b_okW env p i L hp hstk (by omega) hal hW (hX _) ih)

end Rv64mc.Proof.Whir.DeriveConfigW
