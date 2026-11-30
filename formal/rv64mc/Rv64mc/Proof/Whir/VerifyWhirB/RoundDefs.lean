/-
  Rv64mc.Proof.Whir.VerifyWhirB.RoundDefs

  The round loop's join invariants in `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort proof, each the
  total one (`VerifyWhirT.Round*`'s) with `RB` (`XL`, `alphas`' length `A0 + a`, `XB` at `A0 + a` alphas with `k`
  bytes left) and, where it is known, no ground challenge waiting. The budget left in round `r` of level `lv` is
  `rk r + gaN L` after `next_scalars(4)` and `rk r` (`(F - (r + 1)) * rcN L` and what follows the rounds) once
  `alphas` has room; at the head it is `RInvB`'s `(F - r) * rcN L` and what follows.

  * `NInvB` (step 138, after `next_scalars(4)`): its result of four elements unless `Err`.
  * `SInvB` (step 164, after `grind_check(7)`): the tag not known.
  * `MInvB` (step 213, after the samples and the products), `GInvB` (step 222, `alphas` with room), `QInvB` (step
    227, the challenge's two stores over a memory with `RB`), `PInvB` (step 231), `TInvB` (step 109), `UInvB` (step
    127, the round's six stores over a memory with `RB`).

  ## Main definitions

  * `restOf`, `rk`, `RB`, `NInvB`, `SInvB`, `MInvB`, `GInvB`, `QInvB`, `PInvB`, `TInvB`, `UInvB`

  ## Main results

  * `rk_head`, `rb_keep`, `rb_frame`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.Level
import Rv64mc.Proof.Whir.VerifyWhirT.RoundL

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirT (NInv SInv SM RdW LvM)

/-- What follows level `lv`'s rounds (`restN` at the entry's size, claim count and queries' counts). -/
abbrev restOf (regs : Reg → Word) (m : MachineState) (lv : Nat) : Nat :=
  restN (LOf regs) (nOf regs m) lv (aOf (LOf regs) lv) (qsOf (LOf regs) (regs .x12).toNat)

/-- The budget left in round `r` of level `lv` once `alphas` has room: the later rounds, what follows them. -/
abbrev rk (regs : Reg → Word) (m : MachineState) (lv r : Nat) : Nat :=
  (FOf (LOf regs) lv - (r + 1)) * rcN (LOf regs) + restOf regs m lv

/-- **What the round's B invariants carry**: `XL`; `alphas`' length `A0 + a`; `XB` at `A0 + a` alphas, `k` left. -/
def RB (env : Env) (top : Word) (regs : Reg → Word) (fp : Word) (N0 lv a k : Nat) (M : MachineState) : Prop :=
  XL top (LOf regs) fp N0 lv (aOf (LOf regs) lv) M ∧
    (vecLen M (top + 18446744073709551296#64)).toNat = aOf (LOf regs) lv + a ∧
    XB env top (LOf regs) fp N0 (aOf (LOf regs) lv + a) k M

/-- The head's budget is the round's and the later rounds'. -/
theorem rk_head {regs : Reg → Word} {m : MachineState} {lv r : Nat} (hr : r < FOf (LOf regs) lv) :
    (FOf (LOf regs) lv - r) * rcN (LOf regs) + restOf regs m lv = nsN 4 + (rk regs m lv r + gaN (LOf regs)) := by
  have e : FOf (LOf regs) lv - r = (FOf (LOf regs) lv - (r + 1)) + 1 := by omega
  rw [e, Nat.add_mul, Nat.one_mul]
  unfold rk rcN
  generalize (FOf (LOf regs) lv - (r + 1)) * (nsN 4 + gaN (LOf regs)) = P
  omega

/-- **`RB` kept** by a memory with `NEXT` no lower, the budget spent at most what `NEXT` rose, agreeing on the folds,
    on the level's frame words (`[top - 600, top - 248)` outside the scratch `[top - 440, top - 320)`) and on `glued`'s
    buffer. -/
theorem rb_keep {env : Env} {top fp : Word} {regs : Reg → Word} {N0 lv a k k' : Nat} {M X : MachineState}
    (h : RB env top regs fp N0 lv a k M) (hG : VecT env M (top + 18446744073709551320#64) 80)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hb : (env.next X).toNat + k' ≤ (env.next M).toNat + k)
    (htop : 704 ≤ top.toNat)
    (hf : ∀ j, j < (foldsOf (LOf regs)).length →
      X.getMem (fp + BitVec.ofNat 64 (8 * j)) = M.getMem (fp + BitVec.ofNat 64 (8 * j)))
    (hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 440 ≤ a.toNat ∧ a.toNat < top.toNat - 320) → X.getMem a = M.getMem a)
    (hg : ∀ b : Word, (vecPtr M (top + 18446744073709551320#64)).toNat ≤ b.toNat →
      b.toNat < (vecPtr M (top + 18446744073709551320#64)).toNat +
        80 * (vecCap M (top + 18446744073709551320#64)).toNat → X.getMem b = M.getMem b) :
    RB env top regs fp N0 lv a k' X := by
  have kw : ∀ c : Word, 18446744073709551016 ≤ c.toNat → c.toNat < 18446744073709551368 →
      ¬ (18446744073709551176 ≤ c.toNat ∧ c.toNat < 18446744073709551296) →
      X.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 h3 => by
    have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by
      rw [BitVec.toNat_add]; have := c.isLt; omega
    exact hk _ (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega)
  obtain ⟨hl, ha, hx⟩ := h
  have k312 := kw 18446744073709551312#64 (by decide) (by decide) (by decide)
  obtain ⟨-, -, -, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  obtain ⟨-, -, -, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
  simp only [BitVec.reduceAdd] at lX lM
  refine ⟨xl_keep hl fun c hc => kw c ?_ ?_ ?_, by rw [lX, k312, ← lM]; exact ha,
    xb_keep hx hG hn hb (Nat.le_refl _) hf (fun c hc => kw c ?_ ?_ ?_) hg⟩
  iterate 3 rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  all_goals rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **`RB` across a frame** (a call from the stack pointer, or stores into the stack) whose `out` lies at or above
    the stack's limit, agreeing on the level's frame words. -/
theorem rb_frame {env : Env} {top fp sp : Word} {regs : Reg → Word} {N0 lv a k k' : Nat} {M X : MachineState}
    {out : Word → Prop} (h : RB env top regs fp N0 lv a k M) (hG : VecT env M (top + 18446744073709551320#64) 80)
    (hF : env.Frame sp out M X) (hout : ∀ b, out b → env.stackLimit.toNat ≤ b.toNat)
    (hb : (env.next X).toNat + k' ≤ (env.next M).toNat + k) (htop : 704 ≤ top.toNat)
    (hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 440 ≤ a.toNat ∧ a.toNat < top.toNat - 320) → X.getMem a = M.getMem a) :
    RB env top regs fp N0 lv a k' X :=
  rb_keep h hG hF.1 hb htop (folds_frame h.2.2 hF hout) hk (buf_frame hG hF hout)

/-! ## The join invariants -/

/-- **After `next_scalars(4)` with no abort** (step 138): `NInv`; `RB` with the round's push and the later rounds
    left; no ground challenge waiting; the result's four elements unless `Err`. -/
def NInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv r : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  NInv env ret top regs m lv r R M ∧ RB env top regs fp N0 lv r (rk regs m lv r + gaN (LOf regs)) M ∧
    Ground M (regs .x10) false ∧
    (M.getMem (top + 18446744073709551232#64) ≠ 18446744073709551615#64 →
      (M.getMem (top + 18446744073709551248#64)).toNat = 4) ∧
    GLen top regs lv M

/-- **After `grind_check(7)` with no abort** (step 164): `SInv`; `RB` as at `NInvB`. -/
def SInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv r : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  SInv env ret top regs m lv r R M ∧ RB env top regs fp N0 lv r (rk regs m lv r + gaN (LOf regs)) M ∧
    GLen top regs lv M

/-- **After the samples and the products** (step 213): the stack pointer, `SM`, `RB` as at `NInvB`, no ground
    challenge waiting. -/
def MInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv r : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ SM env ret top regs m lv r M ∧
    RB env top regs fp N0 lv r (rk regs m lv r + gaN (LOf regs)) M ∧ Ground M (regs .x10) false ∧
    GLen top regs lv M

/-- **`alphas` with room** (step 222): the stack pointer, `alphas`' length `x27`, `SM`, `RB` with the later rounds
    left, no ground challenge waiting. -/
def GInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv r : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ R .x27 = vecLen M (top + 18446744073709551296#64) ∧
    SM env ret top regs m lv r M ∧ RB env top regs fp N0 lv r (rk regs m lv r) M ∧ Ground M (regs .x10) false ∧
    GLen top regs lv M

/-- **After the challenge's two stores with no abort** (step 227): `QInv`'s memory, two stores over a memory with
    `SM`, `RB` as at `GInvB` and no ground challenge waiting. -/
def QInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv r : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  ∃ (M : MachineState) (v1 v2 : Word), R .x2 = top + 18446744073709550912#64 ∧
    R .x27 = vecLen M (top + 18446744073709551296#64) ∧
    R .x9 = BitVec.ofNat 64 (16 * (vecLen M (top + 18446744073709551296#64)).toNat) ∧
    vecLen M (top + 18446744073709551296#64) < vecCap M (top + 18446744073709551296#64) ∧
    SM env ret top regs m lv r M ∧ RB env top regs fp N0 lv r (rk regs m lv r) M ∧ Ground M (regs .x10) false ∧
    GLen top regs lv M ∧
    X = (M.setMem (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64))
      v1).setMem (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64) + 8#64) v2

/-- **After the challenge's push with no abort** (step 231): `PInv`; `RB` at one more alpha; no ground challenge
    waiting. -/
def PInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv r : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  VerifyWhirT.PInv env ret top regs m lv r R M ∧ RB env top regs fp N0 lv (r + 1) (rk regs m lv r) M ∧
    Ground M (regs .x10) false ∧
    GLen top regs lv M

/-- **The rounds' push with no abort** (step 109): `TInv`; `RB` as at `PInvB`; no ground challenge waiting. -/
def TInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv r : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  VerifyWhirT.TInv env ret top regs m lv r R M ∧ RB env top regs fp N0 lv (r + 1) (rk regs m lv r) M ∧
    Ground M (regs .x10) false ∧
    GLen top regs lv M

/-- **The round pushed with no abort** (step 127): `UInv`'s memory, the six stores over a memory with `LvM`, `RB` as
    at `PInvB` and no ground challenge waiting. -/
def UInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv r : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  ∃ (M : MachineState) (n : Nat) (a v0 v1 v2 v3 x k9 k18 : Word), R .x2 = top + 18446744073709550912#64 ∧
    R .x27 = BitVec.ofNat 64 (n + 1) ∧ vecLen M (top + 18446744073709551296#64) = BitVec.ofNat 64 (n + 1) ∧
    R .x9 = k9 + 16#64 ∧ k9 = BitVec.ofNat 64 (16 * n) ∧ R .x13 = M.getMem (top + 18446744073709551352#64) ∧
    x = BitVec.ofNat 64 r ∧ R .x22 = x + 1#64 ∧ R .x18 = k18 + 18446744073709551615#64 ∧
    k18 = BitVec.ofNat 64 ((vecCap M (top + 18446744073709551344#64)).toNat - r) ∧
    r < (vecCap M (top + 18446744073709551344#64)).toNat ∧
    vecLen M (top + 18446744073709551344#64) = BitVec.ofNat 64 r ∧ RdW top lv M ∧ LvM env ret top regs m lv M ∧
    RB env top regs fp N0 lv (r + 1) (rk regs m lv r) M ∧ Ground M (regs .x10) false ∧ GLen top regs lv M ∧
    X = (((((M.setMem (top + 18446744073709551224#64) a).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5) v0).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 8#64) v1).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 16#64) v2).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 24#64) v3).setMem
      (top + 18446744073709551360#64) (x + 1#64)

end Rv64mc.Proof.Whir.VerifyWhirB
