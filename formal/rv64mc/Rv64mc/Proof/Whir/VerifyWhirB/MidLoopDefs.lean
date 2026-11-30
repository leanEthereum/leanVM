/-
  Rv64mc.Proof.Whir.VerifyWhirB.MidLoopDefs

  The non-final level's query loop and glued pushes in `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort
  proof (`VerifyWhirT.MidI` to `MidX`): their join invariants, each the total one with `RB` at `F` alphas and the
  budget left, the ground tag, and the level's values (`VF`): `high`'s `F` elements live, the OOD point's `mu`, the
  queries' and weights' `q` live, the subspace's `mu + 1` roots and inverses, the rounds' `F` (full). In the loop the
  values are stated at the query's start `X0`, which the total invariants keep (`IT`); the rows (`wp`, `nw`) are
  `q`, each of `leafN lv F` words (`RowsW`).

  The budget of query `j` (`kJ j`) is `q - j` queries, the two pushes, the held-back `iwN` and the later levels; a
  query spends `Subspace::at`'s (`kA` left), `novel_eval`'s (`kL` left), then the lanes' (`ext_row`'s, or level `0`'s
  collection), leaving `kJ (j + 1)`. The first push leaves `kG1`, the second `remN` of the next level, its claim's
  `iwN` moved into `gSum`. Budgets may be lowered (`rb_mono`).

  ## Main definitions

  * `VF`, `RowsW`, `kJ`, `kA`, `kL`, `kG1`, `kG2`, `QHB`, `QLB`, `B0B`, `A1B`, `A2B`, `A3B`, `A5B`, `L1B`, `L1bB`,
    `L2B`, `LLB`, `LEB`, `QEB`, `KAB`, `KBB`, `KCB`, `KDB`

  ## Main results

  * `xb_mono`, `rb_mono`, `kJ_succ`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.MidDefs
import Rv64mc.Proof.Whir.VerifyWhirT.MidLevel

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.VerifyWhirT (QH QE B0 A1 A2 A3 A5 L1 L1b L2 LL LE KA KB KC KD)

/-- `XB` with less budget. -/
theorem xb_mono {env : Env} {top fp : Word} {L N0 A k k' : Nat} {M : MachineState}
    (h : XB env top L fp N0 A k M) (hk : k' ≤ k) : XB env top L fp N0 A k' M := by
  unfold XB at h ⊢
  exact ⟨by have := h.1; omega, h.2⟩

/-- `RB` with less budget. -/
theorem rb_mono {env : Env} {top fp : Word} {regs : Reg → Word} {N0 lv a k k' : Nat} {M : MachineState}
    (h : RB env top regs fp N0 lv a k M) (hk : k' ≤ k) : RB env top regs fp N0 lv a k' M :=
  ⟨h.1, h.2.1, xb_mono h.2.2 hk⟩

/-- **The level's values at `X`**: `high`'s `F` elements live; the OOD point's `mu`; the queries' (`sp + 0x18`,
    `sp + 0x10`) and weights' `q`, live; the subspace's `mu + 1` roots and inverses; the rounds' `F`. -/
def VF (env : Env) (top : Word) (regs : Reg → Word) (lv : Nat) (X : MachineState) : Prop :=
  (X.getMem (top + 18446744073709551064#64)).toNat = FOf (LOf regs) lv ∧
    ((X.getMem (top + 18446744073709551064#64)).toNat = 0 ∨
      (X.getMem (top + 18446744073709551072#64)).toNat + 16 * (X.getMem (top + 18446744073709551064#64)).toNat ≤
        (env.next X).toNat) ∧
    (X.getMem (top + 18446744073709551000#64)).toNat = muOf regs lv ∧
    (X.getMem (top + 18446744073709550928#64)).toNat = qOf regs lv ∧
    ((X.getMem (top + 18446744073709550928#64)).toNat = 0 ∨
      (X.getMem (top + 18446744073709550936#64)).toNat + 8 * (X.getMem (top + 18446744073709550928#64)).toNat ≤
        (env.next X).toNat) ∧
    (X.getMem (top + 18446744073709551504#64)).toNat = qOf regs lv ∧
    ((X.getMem (top + 18446744073709551504#64)).toNat = 0 ∨
      (X.getMem (top + 18446744073709551496#64)).toNat + 16 * (X.getMem (top + 18446744073709551504#64)).toNat ≤
        (env.next X).toNat) ∧
    (vecLen X (top + 18446744073709551232#64)).toNat = muOf regs lv + 1 ∧
    (vecLen X (top + 18446744073709551256#64)).toNat = muOf regs lv + 1 ∧
    (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv ∧
    (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv

/-- **The rows**: `nw = q` of them at `wp`, each of `leafN lv F` words. -/
def RowsW (regs : Reg → Word) (lv : Nat) (X : MachineState) (wp : Word) (nw : Nat) : Prop :=
  nw = qOf regs lv ∧ ∀ i < nw, (X.getMem (wp + BitVec.ofNat 64 (16 * i) + 8#64)).toNat = leafN lv (FOf (LOf regs) lv)

/-- After the queries: the two pushes, the held-back `iwN`, the later levels. -/
abbrev kE (regs : Reg → Word) (m : MachineState) (lv : Nat) : Nat :=
  2 * ggN + GluedWeightEvaluateB.iwN (muOf regs lv) (qOf regs lv) +
    remN (LOf regs) (nOf regs m) (lv + 1) (aOf (LOf regs) lv + FOf (LOf regs) lv) (qsOf (LOf regs) (regs .x12).toNat)

/-- **Query `j`'s budget**: `q - j` queries, then `kE`. -/
abbrev kJ (regs : Reg → Word) (m : MachineState) (lv j : Nat) : Nat :=
  (qOf regs lv - j) * queryN (muOf regs lv) (FOf (LOf regs) lv) (leafN lv (FOf (LOf regs) lv)) + kE regs m lv

/-- After `Subspace::at` in query `j`. -/
abbrev kA (regs : Reg → Word) (m : MachineState) (lv j : Nat) : Nat :=
  neN (FOf (LOf regs) lv) (muOf regs lv + 1) + loN (leafN lv (FOf (LOf regs) lv)) + kJ regs m lv (j + 1)

/-- After `novel_eval` in query `j`. -/
abbrev kL (regs : Reg → Word) (m : MachineState) (lv j : Nat) : Nat :=
  loN (leafN lv (FOf (LOf regs) lv)) + kJ regs m lv (j + 1)

/-- After the first push. -/
abbrev kG1 (regs : Reg → Word) (m : MachineState) (lv : Nat) : Nat :=
  ggN + GluedWeightEvaluateB.iwN (muOf regs lv) (qOf regs lv) +
    remN (LOf regs) (nOf regs m) (lv + 1) (aOf (LOf regs) lv + FOf (LOf regs) lv) (qsOf (LOf regs) (regs .x12).toNat)

/-- After the second push's grow: the claim's `iwN` and the later levels. -/
abbrev kG2 (regs : Reg → Word) (m : MachineState) (lv : Nat) : Nat :=
  GluedWeightEvaluateB.iwN (muOf regs lv) (qOf regs lv) +
    remN (LOf regs) (nOf regs m) (lv + 1) (aOf (LOf regs) lv + FOf (LOf regs) lv) (qsOf (LOf regs) (regs .x12).toNat)

theorem kJ_succ {regs : Reg → Word} {m : MachineState} {lv j : Nat} (hj : j < qOf regs lv) :
    kJ regs m lv j = saN (muOf regs lv) + kA regs m lv j := by
  unfold kA kJ
  have e : qOf regs lv - j = (qOf regs lv - (j + 1)) + 1 := by omega
  rw [e, Nat.succ_mul]
  generalize (qOf regs lv - (j + 1)) * queryN (muOf regs lv) (FOf (LOf regs) lv) (leafN lv (FOf (LOf regs) lv)) = P
  unfold queryN
  omega

theorem kJ_q {regs : Reg → Word} {m : MachineState} {lv : Nat} : kJ regs m lv (qOf regs lv) = kE regs m lv := by
  unfold kJ; simp

/-! ## The query loop -/

/-- **The query loop's head with no abort** (pc 748), query `j` of the rows `(wp, nw)`. -/
def QHB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv j nw : Nat)
    (wp : Word) (R : Reg → Word) (X : MachineState) : Prop :=
  QH env ret top regs m lv j nw wp R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (kJ regs m lv j) X ∧
    Ground X (regs .x10) false ∧ VF env top regs lv X ∧ RowsW regs lv X wp nw ∧
    GLen top regs lv X

/-- The loop's head at some query. -/
def QLB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  ∃ j nw : Nat, ∃ wp : Word, QHB env ret top regs m fp N0 lv j nw wp R X

/-- What the query's body carries besides its total invariant: `RB` with `k` left at `X`, the tag at `X`, the values
    and rows at the query's start `X0`. -/
def QXB (env : Env) (top : Word) (regs : Reg → Word) (fp : Word) (N0 lv k nw : Nat) (wp : Word)
    (X0 X : MachineState) : Prop :=
  RB env top regs fp N0 lv (FOf (LOf regs) lv) k X ∧ Ground X (regs .x10) false ∧ VF env top regs lv X0 ∧
    RowsW regs lv X0 wp nw ∧
    GLen top regs lv X

/-- Before `Subspace::at` (pc 782). -/
def B0B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv j nw : Nat)
    (wp : Word) (X0 : MachineState) (R : Reg → Word) (X : MachineState) : Prop :=
  B0 env ret top regs m lv j nw wp X0 R X ∧ QXB env top regs fp N0 lv (kJ regs m lv j) nw wp X0 X

/-- After `Subspace::at` (pc 786): the point `what` (`sp + 0x188`) of `mu + 1` words. -/
def A1B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv j nw : Nat)
    (wp : Word) (X0 : MachineState) (R : Reg → Word) (X : MachineState) : Prop :=
  A1 env ret top regs m lv j nw wp X0 R X ∧ QXB env top regs fp N0 lv (kA regs m lv j) nw wp X0 X ∧
    (vecLen X (top + 18446744073709551440#64)).toNat = muOf regs lv + 1

/-- After `novel_eval` (pc 802). -/
def A2B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv j nw : Nat)
    (wp : Word) (X0 : MachineState) (R : Reg → Word) (X : MachineState) : Prop :=
  A2 env ret top regs m lv j nw wp X0 R X ∧ QXB env top regs fp N0 lv (kL regs m lv j) nw wp X0 X ∧
    (vecLen X (top + 18446744073709551440#64)).toNat = muOf regs lv + 1

/-- After the correction (pc 836 or 864). -/
def A3B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv j nw : Nat)
    (wp : Word) (X0 : MachineState) (R : Reg → Word) (X : MachineState) : Prop :=
  A3 env ret top regs m lv j nw wp X0 R X ∧ QXB env top regs fp N0 lv (kL regs m lv j) nw wp X0 X

/-- After the lanes (pc 990): the lanes (`sp + 0x1a0`) `2^F` elements. -/
def A5B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv j nw : Nat)
    (wp : Word) (X0 : MachineState) (R : Reg → Word) (X : MachineState) : Prop :=
  A5 env ret top regs m lv j nw wp X0 R X ∧ QXB env top regs fp N0 lv (kJ regs m lv (j + 1)) nw wp X0 X ∧
    (vecLen X (top + 18446744073709551464#64)).toNat = 2 ^ FOf (LOf regs) lv

/-- Level `0`'s lanes, after `alloc` (pc 896): `16 W + 7` of `loN W` spent. -/
def L1B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv j nw : Nat)
    (wp : Word) (X0 : MachineState) (R : Reg → Word) (X : MachineState) : Prop :=
  L1 env ret top regs m lv j nw wp X0 R X ∧
    QXB env top regs fp N0 lv (loN (leafN lv (FOf (LOf regs) lv)) - (16 * leafN lv (FOf (LOf regs) lv) + 7) +
      kJ regs m lv (j + 1)) nw wp X0 X

/-- Level `0`'s lanes, before `reserve` (pc 908). -/
def L1bB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv j nw : Nat)
    (wp : Word) (X0 : MachineState) (R : Reg → Word) (X : MachineState) : Prop :=
  L1b env ret top regs m lv j nw wp X0 R X ∧
    QXB env top regs fp N0 lv (loN (leafN lv (FOf (LOf regs) lv)) - (16 * leafN lv (FOf (LOf regs) lv) + 7) +
      kJ regs m lv (j + 1)) nw wp X0 X

/-- Level `0`'s lanes, after `reserve` (pc 912). -/
def L2B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv j nw : Nat)
    (wp : Word) (X0 : MachineState) (R : Reg → Word) (X : MachineState) : Prop :=
  L2 env ret top regs m lv j nw wp X0 R X ∧ QXB env top regs fp N0 lv (kJ regs m lv (j + 1)) nw wp X0 X

/-- Level `0`'s copy loop (pc 944), `k` words left. -/
def LLB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv j nw : Nat)
    (wp : Word) (X0 : MachineState) (k : Nat) (R : Reg → Word) (X : MachineState) : Prop :=
  LL env ret top regs m lv j nw wp X0 k R X ∧ QXB env top regs fp N0 lv (kJ regs m lv (j + 1)) nw wp X0 X

/-- Level `0`'s copy done (pc 956). -/
def LEB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv j nw : Nat)
    (wp : Word) (X0 : MachineState) (R : Reg → Word) (X : MachineState) : Prop :=
  LE env ret top regs m lv j nw wp X0 R X ∧ QXB env top regs fp N0 lv (kJ regs m lv (j + 1)) nw wp X0 X

/-- **Past the query loop with no abort** (pc 1036). -/
def QEB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  QE env ret top regs m lv R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (kE regs m lv) X ∧
    Ground X (regs .x10) false ∧ VF env top regs lv X ∧
    GLen top regs lv X

/-! ## The glued pushes -/

/-- **`glued` with room for the `Ood` claim** (pc 1074). -/
def KAB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  KA env ret top regs m lv R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (kG1 regs m lv) X ∧
    Ground X (regs .x10) false ∧ VF env top regs lv X ∧
    GLen top regs lv X

/-- **The `Ood` claim pushed** (pc 1110). -/
def KBB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  KB env ret top regs m lv R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (kG1 regs m lv) X ∧
    Ground X (regs .x10) false ∧ VF env top regs lv X

/-- **`glued` with room for the `Queries` claim** (pc 1148). -/
def KCB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  KC env ret top regs m lv R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (kG2 regs m lv) X ∧
    Ground X (regs .x10) false ∧ VF env top regs lv X

/-- **The `Queries` claim pushed** (pc 1216): its `iwN` now in `gSum`, the later levels' budget left. -/
def KDB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  KD env ret top regs m lv R X ∧
    RB env top regs fp N0 lv (FOf (LOf regs) lv)
      (remN (LOf regs) (nOf regs m) (lv + 1) (aOf (LOf regs) lv + FOf (LOf regs) lv)
        (qsOf (LOf regs) (regs .x12).toNat)) X ∧
    Ground X (regs .x10) false

end Rv64mc.Proof.Whir.VerifyWhirB
