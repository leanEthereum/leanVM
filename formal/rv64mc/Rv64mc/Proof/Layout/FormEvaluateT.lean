/-
  Rv64mc.Proof.Layout.FormEvaluateT

  `<Form>::evaluate(&self, column)` is total (`total`, of `specT`): it builds the terms' iterator with the column in
  its frame and calls `E::sum` over it (`ESumFormT`), returning, writing nothing of its caller's, or the run ends with
  `a0 = 2` on an index past the column. The precondition (`PreT`): the terms (`a0`, `a1`) whole `40`-byte elements,
  unless none in a window, 8-byte aligned and the caller's, each one's monomial `ESumFormT.TermsW`; the column (`a2`,
  `a3`) `ESumWinT.TabW`. Safety only: the value is not stated.

  ## Main definitions

  * `PreT`, `specT`

  ## Main results

  * `total`
-/

import Rv64mc.Proof.Field.ESumFormT
import Rv64mc.Gen.Tmpl.Verifier.Layout.Form.Evaluate

namespace Rv64mc.Proof.Layout.FormEvaluateT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Field.ESumWinT (TabW)
open Rv64mc.Proof.Field.ESumFormT (TermsW)
open Rv64mc.Gen.Verifier.Layout.Form.Evaluate (Link tmpl)

/-- The total precondition: the terms (`a0`, `a1` of them, `40` bytes each), unless none, in a window, 8-byte aligned
    and the caller's, each one's monomial `TermsW`; the column (`a2`, `a3`) `TabW`. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  ((regs .x11).toNat = 0 ∨ InWin env (regs .x10) (40 * (regs .x11).toNat) ∧ (regs .x10).toNat % 8 = 0 ∧
      env.Owned m (regs .x2) (regs .x10) (40 * (regs .x11).toNat)) ∧
    TermsW env m (regs .x10) (regs .x11).toNat ∧ TabW env (regs .x12) (regs .x13)

/-- **The total contract of `Form::evaluate`**: it returns, writing nothing of its caller's, or ends the run with
    `a0 = 2`. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (fun _ _ _ _ => True) (Stop := AbortStop)

/-- The memory after the five frame stores (the return address at `top - 8`, the iterator at `top - 40` to
    `top - 16`). -/
abbrev stores (m : MachineState) (top a b c d e : Word) : MachineState :=
  ((((m.setMem (top + 18446744073709551608#64) a).setMem (top + 18446744073709551576#64) b).setMem
    (top + 18446744073709551584#64) c).setMem (top + 18446744073709551592#64) d).setMem
    (top + 18446744073709551600#64) e

/-- A word below the frame or at or above `top` is kept by the frame stores. -/
theorem rd {m : MachineState} {top a b c d e x : Word} (h48 : 48 ≤ top.toNat)
    (hx : x.toNat + 8 ≤ top.toNat - 48 ∨ top.toNat ≤ x.toNat) : (stores m top a b c d e).getMem x = m.getMem x := by
  have ne : ∀ o : Word, ∀ k, o.toNat + k = 2 ^ 64 → k ≤ 48 → x ≠ top + o := fun o k ho hk =>
    Tactic.ne_of_toNat (by rw [BitVec.toNat_add]; omega)
  simp only [stores]
  rw [MachineState.getMem_setMem_ne (ne _ 16 rfl (by omega)), MachineState.getMem_setMem_ne (ne _ 24 rfl (by omega)),
    MachineState.getMem_setMem_ne (ne _ 32 rfl (by omega)), MachineState.getMem_setMem_ne (ne _ 40 rfl (by omega)),
    MachineState.getMem_setMem_ne (ne _ 8 rfl (by omega))]

/-- The iterator's first word reads back. -/
theorem rd_base {m : MachineState} {top a b c d e : Word} :
    (stores m top a b c d e).getMem (top + 18446744073709551576#64) = b := by
  have ne : ∀ o : Word, ∀ k, o.toNat + k = 2 ^ 64 → k ≤ 48 → k ≠ 40 →
      top + 18446744073709551576#64 ≠ top + o := fun o k ho hk h =>
    Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
  simp only [stores]
  rw [MachineState.getMem_setMem_ne (ne _ 16 rfl (by omega) (by omega)),
    MachineState.getMem_setMem_ne (ne _ 24 rfl (by omega) (by omega)),
    MachineState.getMem_setMem_ne (ne _ 32 rfl (by omega) (by omega)), MachineState.getMem_setMem_eq]

/-- The terms' end as the code computes it, `a + 32 n + 8 n`, without overflow. -/
theorem end_toNat {a n : Word} (h : a.toNat + 40 * n.toNat < 2 ^ 64) :
    (a + (n <<< 5 + n <<< 3)).toNat = a.toNat + 40 * n.toNat := by
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

set_option rv_sym.heap true in
/-- **`Form::evaluate` is total.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS : Nat} (hnS : 48 + needS ≤ need)
    (hsum : Field.ESumFormT.SumSafeT env p L.sumMapIterTVecUsizeEEEvaluateClosure0.idx needS) :
    specT env p i need := by
  rv_autoT hp with [hL, (by omega : env.stackLimit.toNat + 48 ≤ top.toNat)] using [hsum]
  all_goals
    have hlay := env.layout
    have hb : (regs .x10).toNat + 40 * (regs .x11).toNat < 2 ^ 64 := by
      rcases hpre_6 with h | ⟨h, -⟩
      · rw [h]; omega
      · unfold InWin at h; omega
    have he := end_toNat hb
  · omega
  · rw [he]; omega
  · rcases hpre_6 with h | ⟨h1, h2, h3, h4⟩
    · exact .inl (by rw [← BitVec.toNat_inj, he, h]; omega)
    · refine .inr ⟨by rw [he]; simpa using h1, h2, ?_, by rw [he]; omega⟩
      have hn : env.next (stores m top ret (regs .x10) (regs .x10 + (regs .x11 <<< 5 + regs .x11 <<< 3))
          (regs .x12) (regs .x13)) = env.next m := rd (by omega) (.inl (by omega))
      have e568 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hpre_2] at h3
      rw [hn, he, e568]
      omega
  · rw [rd_base]
    intro j hj
    rw [he, show ((regs .x10).toNat + 40 * (regs .x11).toNat - (regs .x10).toNat) / 40 = (regs .x11).toNat by omega]
      at hj
    have e : ∀ c : Nat, c < 40 → (regs .x10 + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 c).toNat =
        (regs .x10).toNat + 40 * j + c := fun c hc => by
      rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have hown : (regs .x10).toNat + 40 * (regs .x11).toNat ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat := by
      rcases hpre_6 with h | ⟨-, -, h, -⟩
      · omega
      · rw [← hpre_2]; exact h
    rw [rd (by omega) (by have := e 16 (by omega); omega), rd (by omega) (by have := e 8 (by omega); omega)]
    exact hpre_7 j hj

end Rv64mc.Proof.Layout.FormEvaluateT

/-- info: 'Rv64mc.Proof.Layout.FormEvaluateT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FormEvaluateT.total
