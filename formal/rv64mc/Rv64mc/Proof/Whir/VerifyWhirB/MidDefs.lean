/-
  Rv64mc.Proof.Whir.VerifyWhirB.MidDefs

  The non-final level's join invariants in `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort proof,
  from template step 260 (pc 520) to the query loop (`VerifyWhirT.MidA` to `MidI`): each the total one with `RB` at
  `F` alphas (the rounds done) and the budget left at its step, the ground tag where it is known, and the values the
  later steps need: `high`'s `F` elements (`novel_eval`'s count, `neN`), the OOD point's `mu` (the `Ood` claim's
  `GOk`), the queries' and their weights' `q` (`sqN`, `mkN`, `queryN`, the `Queries` claim's `iwN`), the subspace's
  `mu + 1` roots (`Subspace::at`'s budget, `novel_eval`'s point), the rows' `q` of `leafN lv F` words each (from
  `merkle`'s shape check, `MerkleRowsB`), which `fold_row`'s `2^F` lanes need; and `high`, the queries and their
  weights live (below `NEXT`), which `novel_eval`'s and the `Queries` claim's `Placed` need after the spills.

  The budget after `Subspace::new` (`midK`) is consumed in order: `next_scalars(2)` (`nsN 2`), `next_scalars(F)`
  (`kH`), `read_ood` (`kR`), `sample_queries` (`kS`), `powers` (`kP`), `merkle` (`kM`), leaving `kQ`, the query loop's
  `q` queries, the two glued pushes, `induced_weight`'s held-back `iwN` and the later levels.

  ## Main definitions

  * `kQ`, `kM`, `kP`, `kS`, `kR`, `kH`, `N1B`, `N2B`, `N3B`, `N4B`, `N5B`, `N6B`, `N7B`, `N8B`

  ## Main results

  * `midK_eq`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.After
import Rv64mc.Proof.Whir.VerifyWhirT.MidI

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.VerifyWhirT (N1 N2 N3 N4 N5 N6 N7 N8)

/-- After `merkle`: the queries, the two glued pushes, the held-back `iwN`, the later levels. -/
abbrev kQ (regs : Reg → Word) (m : MachineState) (lv : Nat) : Nat :=
  qOf regs lv * queryN (muOf regs lv) (FOf (LOf regs) lv) (leafN lv (FOf (LOf regs) lv)) + 2 * ggN +
    GluedWeightEvaluateB.iwN (muOf regs lv) (qOf regs lv) +
    remN (LOf regs) (nOf regs m) (lv + 1) (aOf (LOf regs) lv + FOf (LOf regs) lv) (qsOf (LOf regs) (regs .x12).toNat)

/-- Before `merkle`. -/
abbrev kM (regs : Reg → Word) (m : MachineState) (lv : Nat) : Nat :=
  mkN (qOf regs lv) (leafN lv (FOf (LOf regs) lv)) + kQ regs m lv

/-- Before `powers`. -/
abbrev kP (regs : Reg → Word) (m : MachineState) (lv : Nat) : Nat := pwN (qOf regs lv) + kM regs m lv

/-- Before `sample_queries`. -/
abbrev kS (regs : Reg → Word) (m : MachineState) (lv : Nat) : Nat := sqN (qOf regs lv) + kP regs m lv

/-- Before `read_ood`. -/
abbrev kR (regs : Reg → Word) (m : MachineState) (lv : Nat) : Nat := roN (muOf regs lv) + kS regs m lv

/-- Before `next_scalars(F)`. -/
abbrev kH (regs : Reg → Word) (m : MachineState) (lv : Nat) : Nat := nsN (FOf (LOf regs) lv) + kR regs m lv

/-- The non-final level's budget after `Subspace::new` is `next_scalars(2)`'s and `kH`. -/
theorem midK_eq (regs : Reg → Word) (m : MachineState) (lv : Nat) : midK regs m lv = nsN 2 + kH regs m lv := by
  unfold midK midS kH kR kS kP kM kQ
  simp only [Nat.add_assoc]

/-- **After `next_scalars(2)` with no abort** (pc 530): `N1`, `RB` at `F` alphas with `kH` left, the tag. -/
def N1B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  N1 env ret top regs m lv R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (kH regs m lv) X ∧
    Ground X (regs .x10) false ∧
    (X.getMem (top + 18446744073709551400#64) ≠ 18446744073709551615#64 →
      (X.getMem (top + 18446744073709551416#64)).toNat = 2) ∧
    ((vecLen X (top + 18446744073709551232#64)).toNat = muOf regs lv + 1 ∧
      (vecLen X (top + 18446744073709551256#64)).toNat = muOf regs lv + 1) ∧
    GLen top regs lv X

/-- **After the next root** (pc 558): `N2`, `RB` with `kH` left, the tag. -/
def N2B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  N2 env ret top regs m lv R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (kH regs m lv) X ∧
    Ground X (regs .x10) false ∧
    ((vecLen X (top + 18446744073709551232#64)).toNat = muOf regs lv + 1 ∧
      (vecLen X (top + 18446744073709551256#64)).toNat = muOf regs lv + 1) ∧
    GLen top regs lv X

/-- **After `next_scalars(F)`** (pc 570): `N3`, `RB` with `kR` left, the tag, `high`'s `F` elements unless `Err`. -/
def N3B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  N3 env ret top regs m lv R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (kR regs m lv) X ∧
    Ground X (regs .x10) false ∧
    (X.getMem (top + 18446744073709551400#64) ≠ 18446744073709551615#64 →
      (X.getMem (top + 18446744073709551416#64)).toNat = FOf (LOf regs) lv) ∧
    ((vecLen X (top + 18446744073709551232#64)).toNat = muOf regs lv + 1 ∧
      (vecLen X (top + 18446744073709551256#64)).toNat = muOf regs lv + 1) ∧
    GLen top regs lv X

/-- **After `read_ood`** (pc 592): `N4`, `RB` with `kS` left, `high`'s `F` elements (`sp + 0x98`), and unless `Err`
    the tag and the point's `mu` elements. -/
def N4B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  N4 env ret top regs m lv R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (kS regs m lv) X ∧
    (X.getMem (top + 18446744073709551064#64)).toNat = FOf (LOf regs) lv ∧
    (X.getMem (top + 18446744073709551400#64) ≠ 18446744073709551615#64 →
      Ground X (regs .x10) false ∧ (X.getMem (top + 18446744073709551416#64)).toNat = muOf regs lv) ∧
    ((vecLen X (top + 18446744073709551232#64)).toNat = muOf regs lv + 1 ∧
      (vecLen X (top + 18446744073709551256#64)).toNat = muOf regs lv + 1) ∧
    ((X.getMem (top + 18446744073709551064#64)).toNat = 0 ∨
      (X.getMem (top + 18446744073709551072#64)).toNat + 16 * (X.getMem (top + 18446744073709551064#64)).toNat ≤
        (env.next X).toNat) ∧
    GLen top regs lv X

/-- **After the query grind** (pc 620): `N5`, `RB` with `kS` left, `high`'s `F`, the point's `mu` (`sp + 0x58`). -/
def N5B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  N5 env ret top regs m lv R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (kS regs m lv) X ∧
    (X.getMem (top + 18446744073709551064#64)).toNat = FOf (LOf regs) lv ∧
    (X.getMem (top + 18446744073709551000#64)).toNat = muOf regs lv ∧
    ((vecLen X (top + 18446744073709551232#64)).toNat = muOf regs lv + 1 ∧
      (vecLen X (top + 18446744073709551256#64)).toNat = muOf regs lv + 1) ∧
    ((X.getMem (top + 18446744073709551064#64)).toNat = 0 ∨
      (X.getMem (top + 18446744073709551072#64)).toNat + 16 * (X.getMem (top + 18446744073709551064#64)).toNat ≤
        (env.next X).toNat) ∧
    GLen top regs lv X

/-- **After `sample_queries`** (pc 650): `N6`, `RB` with `kP` left, `high`'s `F`, the point's `mu`, and unless `Err`
    the tag and the queries' `q`. -/
def N6B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  N6 env ret top regs m lv R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (kP regs m lv) X ∧
    (X.getMem (top + 18446744073709551064#64)).toNat = FOf (LOf regs) lv ∧
    (X.getMem (top + 18446744073709551000#64)).toNat = muOf regs lv ∧
    (X.getMem (top + 18446744073709551400#64) ≠ 18446744073709551615#64 →
      Ground X (regs .x10) false ∧ (X.getMem (top + 18446744073709551416#64)).toNat = qOf regs lv) ∧
    ((vecLen X (top + 18446744073709551232#64)).toNat = muOf regs lv + 1 ∧
      (vecLen X (top + 18446744073709551256#64)).toNat = muOf regs lv + 1) ∧
    ((X.getMem (top + 18446744073709551064#64)).toNat = 0 ∨
      (X.getMem (top + 18446744073709551072#64)).toNat + 16 * (X.getMem (top + 18446744073709551064#64)).toNat ≤
        (env.next X).toNat) ∧
    GLen top regs lv X

/-- **After the sample and `powers`** (pc 686): `N7`, `RB` with `kM` left, the tag, `high`'s `F`, the point's `mu`,
    the queries' `q` (`x23`) and their weights' (`sp + 0x...`, `WS`'s length). -/
def N7B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  N7 env ret top regs m lv R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (kM regs m lv) X ∧
    Ground X (regs .x10) false ∧ (X.getMem (top + 18446744073709551064#64)).toNat = FOf (LOf regs) lv ∧
    (X.getMem (top + 18446744073709551000#64)).toNat = muOf regs lv ∧ (R .x23).toNat = qOf regs lv ∧
    (X.getMem (top + 18446744073709551504#64)).toNat = qOf regs lv ∧
    ((vecLen X (top + 18446744073709551232#64)).toNat = muOf regs lv + 1 ∧
      (vecLen X (top + 18446744073709551256#64)).toNat = muOf regs lv + 1) ∧
    ((X.getMem (top + 18446744073709551064#64)).toNat = 0 ∨
      (X.getMem (top + 18446744073709551072#64)).toNat + 16 * (X.getMem (top + 18446744073709551064#64)).toNat ≤
        (env.next X).toNat) ∧
    ((R .x23).toNat = 0 ∨ (R .x20).toNat + 8 * (R .x23).toNat ≤ (env.next X).toNat) ∧
    ((X.getMem (top + 18446744073709551504#64)).toNat = 0 ∨
      (X.getMem (top + 18446744073709551496#64)).toNat + 16 * (X.getMem (top + 18446744073709551504#64)).toNat ≤
        (env.next X).toNat) ∧
    GLen top regs lv X

/-- **After `merkle`** (pc 704): `N8`, `RB` with `kQ` left, the tag, `high`'s `F`, the point's `mu`, the queries'
    and weights' `q`, and unless `Err` the rows' `q`. -/
def N8B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  N8 env ret top regs m lv R X ∧ RB env top regs fp N0 lv (FOf (LOf regs) lv) (kQ regs m lv) X ∧
    Ground X (regs .x10) false ∧ (X.getMem (top + 18446744073709551064#64)).toNat = FOf (LOf regs) lv ∧
    (X.getMem (top + 18446744073709551000#64)).toNat = muOf regs lv ∧ (R .x23).toNat = qOf regs lv ∧
    (X.getMem (top + 18446744073709551504#64)).toNat = qOf regs lv ∧
    (X.getMem (top + 18446744073709551400#64) ≠ 18446744073709551615#64 →
      (X.getMem (top + 18446744073709551416#64)).toNat = qOf regs lv ∧
        ∀ j < qOf regs lv, (X.getMem (X.getMem (top + 18446744073709551408#64) + BitVec.ofNat 64 (16 * j) +
          8#64)).toNat = leafN lv (FOf (LOf regs) lv)) ∧
    ((vecLen X (top + 18446744073709551232#64)).toNat = muOf regs lv + 1 ∧
      (vecLen X (top + 18446744073709551256#64)).toNat = muOf regs lv + 1) ∧
    ((X.getMem (top + 18446744073709551064#64)).toNat = 0 ∨
      (X.getMem (top + 18446744073709551072#64)).toNat + 16 * (X.getMem (top + 18446744073709551064#64)).toNat ≤
        (env.next X).toNat) ∧
    ((R .x23).toNat = 0 ∨ (R .x20).toNat + 8 * (R .x23).toNat ≤ (env.next X).toNat) ∧
    ((X.getMem (top + 18446744073709551504#64)).toNat = 0 ∨
      (X.getMem (top + 18446744073709551496#64)).toNat + 16 * (X.getMem (top + 18446744073709551504#64)).toNat ≤
        (env.next X).toNat) ∧
    GLen top regs lv X

end Rv64mc.Proof.Whir.VerifyWhirB
