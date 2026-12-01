/-
  Rv64mc.Proof.Whir.VerifyWhirW.FinDefs

  The final level's part of `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof (track P7,
  batch 2), fixed before its parts: the mirror cut where the code cuts `MidDefs.fTail`, the level's values, and the
  join invariants, each its B twin (`VerifyWhirB.FinDefs`) with the run and the values.

  **The mirror cut** (`fTail_eq`, by `rfl`): `next_scalars(2^mu + F)` (the folded scalars), then `grind_check(17)`
  (`fG`), `sample_queries` (`fQ`), `merkle` (`fM`), the checks under `checked` (`fC`), `sumcheck` (`fS`), the test of
  `checked` (`fT`), the terminal weight (`fP`) and the final evaluation and comparison (`fR`).

  **The values** (`FinV`): `RdF` at `F` rounds (`alphas` `al`, the rounds `rs`, `WG`: the glued claims and the root)
  and the claim's limbs at `sp + 0x128` (stored at step 699) and `sp + 0x138`; the folded scalars (`FoldF`): their
  count at `sp + 0x118`, their pointer `x23` until step 715, then at `sp + 0x110`.

  **The joins**: `Fi4F` (step 711, after `merkle`), `FCF` (step 757, past the checked query loop), `GLF` (step 824,
  the glued loop's head, `n` claims left; the challenges `tail` at `x23` and `sp + 0x58`, the claim `cl` `sumcheck`
  left in `x18`/`x21`, the point `al ++ tail` at `x9`, `x19`; the basis' value `w0` and the first claims folded into
  `w`, in `x20`/`x24`), `Fc3F` (step 849, past the glued loop: the terminal weight `w`). An `Err` whose payload
  `verify_whir` returns is the run's failure and `ErrPay` of its slot.

  ## Main definitions

  * `fG`, `fQ`, `fM`, `fC`, `fS`, `fT`, `fP`, `fR`, `F0Of`
  * `FinV`, `FoldF`, `TailV`, `Fi4F`, `FCF`, `GLF`, `Fc3F`

  ## Main results

  * `fTail_eq`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.MidDefs
import Rv64mc.Proof.Whir.VerifyWhirB.FinDefs

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Whir.VerifyWhirB (Fi4B FCB GLB Fc3B LOf FOf)

/-! ## The mirror, cut where the code cuts the final level -/

section Model

open Model

/-- The terminal evaluation and the final comparison. -/
def fR (d : LvD) (folded tail : List E) (claim weight : E) : TM Unit := do
  let mu := d.logN - d.alphas.length
  let residual ← TM.ofOption (multilinearEvalRust (folded.take (2 ^ (mu % 64))) tail)
  TM.require (weight * residual = claim)

/-- The terminal weight, then `fR`. -/
def fP (d : LvD) (folded tail : List E) (claim : E) : TM Unit := do
  let point := d.alphas ++ tail
  let weight ← TM.ofOption (terminalWeightRust d.basis (d.config.folds.getD 0 0) d.s.glued point)
  fR d folded tail claim weight

/-- After `sumcheck`: the test of `checked`. -/
def fT (d : LvD) (folded tail : List E) (claim : E) : TM Unit := do
  let checked ← TM.checked
  if !checked then Pure.pure () else fP d folded tail claim

/-- After the checks: `sumcheck`. -/
def fS (d : LvD) (folded : List E) : TM Unit := do
  let (tail, claim) ← TM.sumcheck d.claim 3 (List.replicate (d.logN - d.alphas.length) none)
  fT d folded tail claim

/-- After `merkle`: the checks under `checked`. -/
def fC (d : LvD) (folded : List E) (queries : List (BitVec 64)) (words : List (List (BitVec 64))) : TM Unit := do
  TM.whenChecked (TM.ofOption
    (finalChecksRust d.subspace (lanesOfRust d.level) d.rounds folded queries words))
  fS d folded

/-- After `sample_queries`: `merkle`. -/
def fM (d : LvD) (folded : List E) (queries : List (BitVec 64)) : TM Unit := do
  let mu := d.logN - d.alphas.length
  let blockLength := 1#64 <<< ((mu + d.levelRate) % 64)
  let lanes := 2 ^ (d.foldCount % 64)
  let leafWords := if d.level = 0 then lanes else 2 * lanes
  let words ← TM.merkle d.s.currentRoot blockLength queries leafWords
  fC d folded queries words

/-- After the grind: `sample_queries`. -/
def fQ (d : LvD) (folded : List E) : TM Unit := do
  let mu := d.logN - d.alphas.length
  let blockLength := 1#64 <<< ((mu + d.levelRate) % 64)
  let queries ← sampleQueriesRust blockLength (d.config.queries.getD d.level 0)
  fM d folded queries

/-- After the folded scalars: the grind. -/
def fG (d : LvD) (folded : List E) : TM Unit := do
  TM.grindCheck 17
  fQ d folded

/-- **The final level after `Subspace::new` is the folded scalars, then `fG`.** -/
theorem fTail_eq (d : LvD) :
    fTail d = TM.nextScalars (2 ^ ((d.logN - d.alphas.length) % 64) + d.foldCount) >>= fG d := rfl

end Model

/-- The lane folds `folds[0]` the terminal weight rotates the point by. -/
abbrev F0Of (cfg : Model.WhirConfigRust) : Nat := cfg.folds.getD 0 0

/-! ## The values -/

/-- **The final level's values**: `RdF` at `F` rounds; the claim's limbs at `sp + 0x128` and `sp + 0x138`. -/
def FinV (env : Env) (top : Word) (regs : Reg → Word) (cfg : Model.WhirConfigRust) (lv : Nat) (s : Model.WhirLocals)
    (rate : Nat) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound) (M : MachineState) : Prop :=
  RdF env top regs cfg lv (FOf (LOf regs) lv) s rate rest al rs M ∧
    M.getMem (c1Slot top) = (Model.limbs c).1 ∧ M.getMem (c2Slot top) = (Model.limbs c).2

/-- **The folded scalars at `p`**: their count at `sp + 0x118`, their elements. -/
def FoldF (M : MachineState) (top p : Word) (folded : List E) : Prop :=
  (M.getMem (top + 18446744073709551192#64)).toNat = folded.length ∧ EListAt M p (folded.map Model.limbs)

/-! ## The joins -/

/-- **After `merkle` with values** (step 711): `Fi4B`; `FinV`; `SubF`; the folded scalars at `x23`; the queries at
    `x8`, live, their count in `x24`; on `Err` the run fails and the payload is not `Ok`'s niche, else the slot
    holds the rows and the run is `fC`'s. -/
def Fi4F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Fi4B env ret top regs m fp N0 lv R M ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (folded : List E) (qs : List (BitVec 64)),
    FinV env top regs cfg lv s rate rest c al rs M ∧ SubF env top regs al sub M ∧ FoldF M top (R .x23) folded ∧
    WordsAt M (R .x8) qs ∧ env.Live M (R .x8) (8 * qs.length) ∧ (R .x24).toNat = qs.length ∧
    (M.getMem (slTag top) = 18446744073709551615#64 → G = none ∧ ErrPay M (slTag top)) ∧
    (M.getMem (slTag top) ≠ 18446744073709551615#64 → ∃ words : List (List (BitVec 64)),
      (M.getMem (slLen top)).toNat = words.length ∧ ArrayAt 16 Merkle.SliceWordsAt M (M.getMem (slPtr top)) words ∧
      RunAt env M (regs .x10) G (fC (lvd regs cfg basis lv rate rest s c al rs sub) folded qs words))

/-- **Past the checked query loop with values** (step 757): `FCB`; `FinV`; the folded scalars at `sp + 0x110`; the
    run `fS`'s. -/
def FCF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  FCB env ret top regs m fp N0 lv R M ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (folded : List E),
    FinV env top regs cfg lv s rate rest c al rs M ∧
    FoldF M top (M.getMem (top + 18446744073709551184#64)) folded ∧
    RunAt env M (regs .x10) G (fS (lvd regs cfg basis lv rate rest s c al rs sub) folded)

/-- **What the glued loop and the final evaluation read**: `RdF` (the glued claims), the folded scalars at
    `sp + 0x110`, the challenges `tail` at `x23` (their length at `sp + 0x58`), `sumcheck`'s claim `cl` in
    `x18`/`x21`; `alphas`' length (the folds through level `lv`). -/
def TailV (env : Env) (top : Word) (regs : Reg → Word) (cfg : Model.WhirConfigRust) (lv : Nat) (s : Model.WhirLocals)
    (rate : Nat) (rest : List (ℕ × ℕ)) (al : List E) (rs : List FoldRound) (folded tail : List E) (cl : E)
    (R : Reg → Word) (M : MachineState) : Prop :=
  RdF env top regs cfg lv (FOf (LOf regs) lv) s rate rest al rs M ∧
    FoldF M top (M.getMem (top + 18446744073709551184#64)) folded ∧
    (M.getMem (top + 18446744073709551000#64)).toNat = tail.length ∧ EListAt M (R .x23) (tail.map Model.limbs) ∧
    R .x18 = (Model.limbs cl).1 ∧ R .x21 = (Model.limbs cl).2 ∧
    al.length = VerifyWhirB.aOf (LOf regs) lv + FOf (LOf regs) lv

/-- **The glued loop's head with values** (step 824), `n` claims left, `glued.len() - n` evaluated (`GLB`'s): `TailV`;
    the point `al ++ tail` at `x9` (`x19` its length), live; the closure's value `w0` at the rotated point; the first
    `glued.len() - n` claims folded from `w0` into `w`, in `x20`/`x24`; the run `fP`'s. -/
def GLF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv n : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  GLB env ret top regs m lv n ((vecLen M (hG top)).toNat - n) R M ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (folded tail : List E) (cl w0 w : E),
    TailV env top regs cfg lv s rate rest al rs folded tail cl R M ∧
    EListAt M (R .x9) ((al ++ tail).map Model.limbs) ∧ env.Live M (R .x9) (16 * (al ++ tail).length) ∧
    basis ((al ++ tail).drop (F0Of cfg) ++ (al ++ tail).take (F0Of cfg)) = some w0 ∧
    (s.glued.take ((vecLen M (hG top)).toNat - n)).foldlM (terminalFold (al ++ tail)) w0 = some w ∧
    R .x20 = (Model.limbs w).1 ∧ R .x24 = (Model.limbs w).2 ∧
    RunAt env M (regs .x10) G (fP (lvd regs cfg basis lv rate rest s c al rs sub) folded tail cl)

/-- **Past the glued loop with values** (step 849): `Fc3B`; `TailV`; the terminal weight `w` in `x20`/`x24`; the
    run `fR`'s at `w`. -/
def Fc3F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Fc3B env ret top regs m lv R M ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (folded tail : List E) (cl w : E),
    TailV env top regs cfg lv s rate rest al rs folded tail cl R M ∧
    Model.terminalWeightRust basis (F0Of cfg) s.glued (al ++ tail) = some w ∧
    R .x20 = (Model.limbs w).1 ∧ R .x24 = (Model.limbs w).2 ∧
    RunAt env M (regs .x10) G (fR (lvd regs cfg basis lv rate rest s c al rs sub) folded tail cl w)

end Rv64mc.Proof.Whir.VerifyWhirW
