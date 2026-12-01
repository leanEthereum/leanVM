/-
  Rv64mc.Proof.Layout.CloneFormsBParts

  The parts of `<Vec<Form> as Clone>::clone` (168) that keep `NEXT`, for its no-abort proof (`CloneFormsB`):
  `CloneFormsFreshT`'s `join`, `back` and `after`, each with a bound `NEXT ≤ N` at its entry passed on to its
  continuations at the outer loop's head (78) and the inner loop's head (130). Their stores go to the result's block,
  a terms' block allocated in the pass, or the frame, none at `NEXT`'s word; so `NEXT` is kept, and the no-abort
  loops (`CloneFormsB.innerB`, `outerB`) carry the room for the clones left past each part. Also the budget's step
  lemmas over `FormSizeB`'s sums.

  ## Main results

  * `formsBudget_zero`, `termsBudget_zero`, `formsBudget_mono`, `termsBudget_mono`
  * `joinB`, `backB`, `afterB`
-/

import Rv64mc.Proof.Layout.CloneFormsFreshT
import Rv64mc.Proof.Layout.FormSizeB

namespace Rv64mc.Proof.Layout.CloneFormsBParts

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Layout.FormSizeB
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq post_ok)
open Rv64mc.Gen.Alloc.Vec.VecForm.AsClone.Clone (Link tmpl)
open Rv64mc.Proof.Layout.CloneFormsT hiding PostT SpecT exit join back after inner outer total
open Rv64mc.Proof.Layout.CloneFormsFreshT (OInvC IInvC TInvC CapsT addr_eq exit)

/-! ## The budget's steps -/

theorem formsBudget_zero (m : MachineState) (q : Word) : formsBudget m q 0 = 0 := by simp [formsBudget]

theorem termsBudget_zero (m : MachineState) (q : Word) : termsBudget m q 0 = 0 := by simp [termsBudget]

theorem formsBudget_mono (m : MachineState) (q : Word) {j n : Nat} (h : j ≤ n) :
    formsBudget m q j ≤ formsBudget m q n := by
  induction n, h using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ n _ ih => rw [formsBudget_succ]; omega

theorem termsBudget_mono (m : MachineState) (q : Word) {j n : Nat} (h : j ≤ n) :
    termsBudget m q j ≤ termsBudget m q n := by
  induction n, h using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ n _ ih => rw [termsBudget_succ]; omega

variable {env : Env}

/-! ## The parts that keep `NEXT` -/

/-- **The term's seven stores keep the frame's word at `top - 152`** (`CloneFormsT.term_mem`'s stores: two at
    `top - 120` and `top - 112`, five in the terms' block below `NEXT`). -/
theorem term_slot {m M : MachineState} {top ret A u1 u2 v0 v1 v2 e0 e1 : Word} {regs : Reg → Word}
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) (hM : MemOk env m top ret regs Tactic.F M)
    (hA : A.toNat + 40 ≤ (env.next M).toNat) :
    (((((((M.setMem (top + 18446744073709551496#64) u1).setMem (top + 18446744073709551504#64) u2).setMem A
      v0).setMem (A + 8#64) v1).setMem (A + 16#64) v2).setMem (A + 24#64) e0).setMem (A + 32#64) e1).getMem
      (top + 18446744073709551464#64) = M.getMem (top + 18446744073709551464#64) := by
  have hlay := env.layout
  have hnM := hM.2.1.2.1
  have e152 := es (top := top) (c := 18446744073709551464#64) (k := 152) rfl (by omega)
  have e120 := es (top := top) (c := 18446744073709551496#64) (k := 120) rfl (by omega)
  have e112 := es (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have e8 : (A + 8#64).toNat = A.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (A + 16#64).toNat = A.toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (A + 24#64).toNat = A.toNat + 24 := toNat_add_ofNat (by omega)
  have e32 : (A + 32#64).toNat = A.toNat + 32 := toNat_add_ofNat (by omega)
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
    MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
    MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
    MachineState.getMem_setMem_ne (ne _ _ (by omega))]

set_option rv_sym.heap true in
/-- **The join** (`CloneFormsFreshT.join`), its continuation at the outer head given `NEXT ≤ N`. -/
theorem joinB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (CloneFormsFreshT.PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hA : Args env m top regs) {D : Word} {H j k N : Nat}
    (h78 : 0 < k → ∀ R M, OInvC env m top ret regs D (k - 1) R M → (env.next M).toNat ≤ N →
      R .x22 = 0x0333333333333333#64 → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, JRegs top D regs R → (R .x19).toNat = (regs .x11).toNat + 24 * j → (R .x24).toNat = j →
      (R .x25).toNat = k + 1 → j + k + 1 = (regs .x12).toNat →
      (R .x23).toNat = (regs .x11).toNat + 24 * (regs .x12).toNat → (R .x26).toNat * 40 < 2 ^ 63 →
      ((R .x13).toNat = 0 ∧ (R .x26).toNat = 0 ∨ R .x13 = R .x26 ∧ H ≤ (R .x10).toNat ∧
        (R .x10).toNat + 40 * (R .x26).toNat ≤ (env.next M).toNat ∧ (R .x10).toNat % 8 = 0 ∧
        TermsT env M (R .x10) (R .x26).toNat) →
      Blk env m D (regs .x12).toNat M → D.toNat + 24 * (regs .x12).toNat ≤ H → H ≤ (env.next M).toNat →
      DoneT env M D (regs .x12).toNat j H → MemOk env m top ret regs Tactic.F M →
      R .x26 = vecLen m (regs .x11 + BitVec.ofNat 64 (24 * j)) → CapsT m M (regs .x11) D j →
      (env.next M).toNat ≤ N → R .x22 = 0x0333333333333333#64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 194, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR h19 h24 h25 hjk h23 hL40 hnew hB hDH hH hdone hM hLs hC hN hx22
  have hlay := env.layout
  have hex := exit hp hL hk hA
  obtain ⟨hstk, hW, h16, hown, hwin, hal, hsrc, hforms⟩ := id hA
  obtain ⟨b1, b2, b3⟩ := id hB
  have hge := hW.next_ge
  have hnM := hM.2.1.2.1
  have hW1 := hW.heapEnd_le
  have hsrc' : (regs .x11).toNat + 24 * (regs .x12).toNat ≤ (env.next m).toNat := by
    rcases hsrc with h | ⟨-, h2, -⟩
    · omega
    · unfold Env.Live at h2; omega
  have eS : (R .x24 <<< 4 + R .x24 <<< 3).toNat = 24 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, h24]
    omega
  have eA : (D + (R .x24 <<< 4 + R .x24 <<< 3)).toNat = D.toNat + 24 * j := by
    rw [BitVec.toNat_add, eS]; omega
  have hAw : D + (R .x24 <<< 4 + R .x24 <<< 3) = D + BitVec.ofNat 64 (24 * j) :=
    BitVec.eq_of_toNat_eq (by rw [eA, toNat_add_ofNat (by omega)])
  have e8 : (D + (R .x24 <<< 4 + R .x24 <<< 3) + 8#64).toNat = D.toNat + 24 * j + 8 := by
    rw [toNat_add_ofNat (by omega), eA]
  have e16 : (D + (R .x24 <<< 4 + R .x24 <<< 3) + 16#64).toNat = D.toNat + 24 * j + 16 := by
    rw [toNat_add_ofNat (by omega), eA]
  obtain ⟨m3, n3, d3⟩ := join_mem (A := D + (R .x24 <<< 4 + R .x24 <<< 3)) (c := R .x13) (P := R .x10) (L := R .x26)
    hstk hge hM hB hAw (by omega) hDH hH hdone hL40 hnew
  have hC3 := hC.join (P := R .x10) (by omega) hAw
    (by rcases hnew with ⟨h1, h2⟩ | ⟨h1, -⟩; exacts [h1.trans h2.symm, by rw [h1]]) hLs
  have e19 : (R .x19 + 24#64).toNat = (regs .x11).toNat + 24 * (j + 1) := by
    rw [toNat_add_ofNat (by omega)]; omega
  have e24 : (R .x24 + 1#64).toNat = j + 1 := by rw [toNat_add_ofNat (by omega)]; omega
  have e25 : (R .x25 + 18446744073709551615#64).toNat = k := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hcM : M.code = m.code := hM.2.2.2
  rw [← n3] at hN
  rv_introT hR
  rv_symT hp stop [78, 226] with [hL]
  · have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [e25, h]; rfl)) hc
      · exact h
    clear hc
    have hjn : (regs .x12).toNat - (k - 1 + 1) = j + 1 := by omega
    exact h78 hk0 _ _ ⟨⟨⟨rfl, rfl, rfl, rfl⟩, h23, j + 1, by omega, e19, e24,
      by show (R .x25 + 18446744073709551615#64).toNat = k - 1 + 1; omega,
      ⟨b1, by rw [n3]; exact b2, b3⟩, d3, m3⟩, by rw [hjn]; exact hC3⟩ hN (by simpa only [Tactic.rf] using hx22)
  · have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [e25] at this; exact this
    clear hc
    have hj1 : j + 1 = (regs .x12).toNat := by omega
    rw [hj1] at d3 hC3
    exact hex D _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ m3 (.inr ⟨⟨b1, by rw [n3]; exact b2, b3⟩, _, d3, Nat.le_refl _⟩) hC3

set_option rv_sym.heap true in
/-- **The inner loop's back edge** (`CloneFormsFreshT.back`), its continuations given `NEXT ≤ N`. -/
theorem backB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (CloneFormsFreshT.PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hA : Args env m top regs) {D a T : Word}
    {H j k t q N : Nat}
    (ha : a.toNat = (regs .x11).toNat + 24 * j) (hjk : j + k + 1 = (regs .x12).toNat)
    (hDH : D.toNat + 24 * (regs .x12).toNat ≤ H) (hFL40 : (vecLen m a).toNat * 40 < 2 ^ 63)
    (h78 : 0 < k → ∀ R M, OInvC env m top ret regs D (k - 1) R M → (env.next M).toNat ≤ N →
      R .x22 = 0x0333333333333333#64 → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩)
    (h130 : ∀ R M, IInvC env m top ret regs D H j k a T q R M → (env.next M).toNat ≤ N →
      M.getMem (top + 18446744073709551464#64) = 0x0333333333333333#64 →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x23 = R .x27 → TInvC env m top ret regs D H j k a T t q R M → (env.next M).toNat ≤ N →
      M.getMem (top + 18446744073709551464#64) = 0x0333333333333333#64 →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h23 hI hN hsl
  have hJ := joinB hp hL hk hA h78 (H := H) (j := j)
  obtain ⟨⟨hR, h19, h24, h25, h26, h21, h22, sT, s23, hHT, hT2, hT8, hB, hdone, hM, htq, h27, h20, hterms⟩, hC⟩ := hI
  obtain ⟨hstk, hW, h16, -⟩ := hA
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hR' := And.intro hR h23
  rv_introT hR'
  rv_symT hp stop [130, 176] with [hL]
  · -- more terms: `x27 ≠ x22`
    have hq0 : q ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h27, h22]; omega))
    clear hc
    exact h130 _ _ ⟨⟨⟨rfl, rfl, rfl, rfl⟩, h19, h24, h25, h26, h21, h22, sT, s23, hHT, hT2, hT8, hB, hdone, hM, t,
      htq, h27, h20, hterms⟩, hC⟩ hN hsl
  · have hq0 : q = 0 := by have := congrArg BitVec.toNat hc; rw [h27, h22] at this; omega
    clear hc
    have hfl : t = (vecLen m a).toNat := by omega
    rv_symT hp stop [194] with [hL]
    refine hJ _ _ ⟨rfl, rfl, rfl, rfl⟩ ?_ ?_ ?_ hjk ?_ ?_ (.inr ⟨?_, ?_, ?_, ?_, ?_⟩) hB hDH (by omega) hdone hM
      ?_ hC hN ?_
    · simp only [Tactic.rf]; rw [h19]; exact ha
    · simpa only [Tactic.rf] using h24
    · simpa only [Tactic.rf] using h25
    · simpa only [Tactic.rf] using s23
    · simp only [Tactic.rf]; rw [h26]; exact hFL40
    · simp only [Tactic.rf]
    · simp only [Tactic.rf]; rw [sT]; exact hHT
    · simp only [Tactic.rf]; rw [sT, h26]; exact hT2
    · simp only [Tactic.rf]; rw [sT]; exact hT8
    · simp only [Tactic.rf]; rw [sT, h26, ← hfl]; exact hterms
    · simp only [Tactic.rf]; rw [h26, ← addr_eq ha]
    · simpa only [Tactic.rf] using hsl

set_option rv_sym.heap true in
/-- **After the monomial's clone** (`CloneFormsFreshT.after`), its continuations given `NEXT ≤ N`. -/
theorem afterB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (CloneFormsFreshT.PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hA : Args env m top regs) {D a T : Word}
    {H j k t q N : Nat}
    (ha : a.toNat = (regs .x11).toNat + 24 * j) (hjk : j + k + 1 = (regs .x12).toNat)
    (hDH : D.toNat + 24 * (regs .x12).toNat ≤ H) (hFL40 : (vecLen m a).toNat * 40 < 2 ^ 63)
    (hP1 : 0x10000000 ≤ (vecPtr m a).toNat)
    (hP2 : (vecPtr m a).toNat + 40 * (vecLen m a).toNat ≤ (env.next m).toNat)
    (hP8 : (vecPtr m a).toNat % 8 = 0)
    (h78 : 0 < k → ∀ R M, OInvC env m top ret regs D (k - 1) R M → (env.next M).toNat ≤ N →
      R .x22 = 0x0333333333333333#64 → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩)
    (h130 : ∀ R M, IInvC env m top ret regs D H j k a T (q - 1) R M → (env.next M).toNat ≤ N →
      M.getMem (top + 18446744073709551464#64) = 0x0333333333333333#64 →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (JRegs top D regs R ∧ R .x23 = R .x27 + 40#64) → R .x19 = a → (R .x24).toNat = j →
      (R .x25).toNat = k + 1 → R .x26 = vecLen m a → (R .x21).toNat = 40 * q →
      (R .x22).toNat = (vecPtr m a).toNat + 40 * (vecLen m a).toNat → (R .x27).toNat = (vecPtr m a).toNat + 40 * t →
      (R .x20).toNat = T.toNat + 40 * t → t + q = (vecLen m a).toNat → 0 < q →
      M.getMem (top + 18446744073709551448#64) = T →
      (M.getMem (top + 18446744073709551456#64)).toNat = (regs .x11).toNat + 24 * (regs .x12).toNat →
      H ≤ T.toNat → T.toNat + 40 * (vecLen m a).toNat ≤ (env.next M).toNat → T.toNat % 8 = 0 →
      Blk env m D (regs .x12).toNat M → DoneT env M D (regs .x12).toNat j H → MemOk env m top ret regs Tactic.F M →
      TermsT env M T t → VecT env M (top + 18446744073709551472#64) 8 → CapsT m M (regs .x11) D j →
      (env.next M).toNat ≤ N → M.getMem (top + 18446744073709551464#64) = 0x0333333333333333#64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 144, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR h19 h24 h25 h26 h21 h22 h27 h20 htq hq sT s23 hHT hT2 hT8 hB hdone hM hterms hV hC hN hsl
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, -, -, -, -, -⟩ := id hA
  obtain ⟨b1, b2, b3⟩ := id hB
  have hge := hW.next_ge
  have hnM := hM.2.1.2.1
  have hnm := hM.2.1.1
  have hW1 := hW.heapEnd_le
  have hcM : M.code = m.code := hM.2.2.2
  have hTm : (env.next m).toNat ≤ T.toNat := by omega
  obtain ⟨m7, n7, sT7, s237, ht7, hd7⟩ := term_mem (A := R .x20) (u1 := M.getMem (R .x27 + 24#64))
    (u2 := M.getMem (R .x27 + 32#64)) (e0 := M.getMem (R .x27 + 24#64)) (e1 := M.getMem (R .x27 + 32#64)) hstk hge hM
    hV h20 (by omega : t < (vecLen m a).toNat) hTm hHT hT2 hT8 hterms hdone hDH (by omega)
  have w24 : (R .x27 + 24#64).toNat = (R .x27).toNat + 24 := toNat_add_ofNat (by omega)
  have w32 : (R .x27 + 32#64).toNat = (R .x27).toNat + 32 := toNat_add_ofNat (by omega)
  have v8 : (R .x20 + 8#64).toNat = (R .x20).toNat + 8 := toNat_add_ofNat (by omega)
  have v16 : (R .x20 + 16#64).toNat = (R .x20).toNat + 16 := toNat_add_ofNat (by omega)
  have v24 : (R .x20 + 24#64).toNat = (R .x20).toNat + 24 := toNat_add_ofNat (by omega)
  have v32 : (R .x20 + 32#64).toNat = (R .x20).toNat + 32 := toNat_add_ofNat (by omega)
  have e20 : (R .x20 + 40#64).toNat = T.toNat + 40 * (t + 1) := by rw [toNat_add_ofNat (by omega)]; omega
  have e27 : (R .x27 + 40#64).toNat = (vecPtr m a).toNat + 40 * (t + 1) := by rw [toNat_add_ofNat (by omega)]; omega
  have e21 : (R .x21 + 18446744073709551576#64).toNat = 40 * (q - 1) := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hback := backB hp hL hk hA (t := t + 1) (q := q - 1) ha hjk hDH hFL40 h78 h130
  have hsl7 := term_slot (A := R .x20) (u1 := M.getMem (R .x27 + 24#64)) (u2 := M.getMem (R .x27 + 32#64))
    (e0 := M.getMem (R .x27 + 24#64)) (e1 := M.getMem (R .x27 + 32#64)) (v0 := M.getMem (top + 18446744073709551472#64))
    (v1 := M.getMem (top + 18446744073709551480#64)) (v2 := M.getMem (top + 18446744073709551488#64)) hstk hM
    (by omega)
  rw [hsl] at hsl7
  clear hA hV hdone hterms
  have hDj : D.toNat + 24 * j < 2 ^ 64 := by omega
  have e120 := es (top := top) (c := 18446744073709551496#64) (k := 120) rfl (by omega)
  have e112 := es (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  rw [← n7] at hN
  rv_introT hR
  rv_symT hp stop [174] with [hL]
  refine hback _ _ rfl ⟨⟨⟨rfl, rfl, rfl, rfl⟩, h19, h24, h25, h26, e21, h22, sT7.trans sT, by rw [s237]; exact s23,
    hHT, by rw [n7]; exact hT2, hT8, ⟨b1, by rw [n7]; exact b2, b3⟩, hd7, m7, by omega, e27, e20, ht7⟩, ?_⟩ hN hsl7
  refine ((((((hC.setMem hDj ?_).setMem hDj ?_).setMem hDj ?_).setMem hDj ?_).setMem hDj ?_).setMem hDj ?_).setMem
    hDj ?_
  all_goals (try simp only [v8, v16, v24, v32, e120, e112])
  all_goals omega

end Rv64mc.Proof.Layout.CloneFormsBParts
