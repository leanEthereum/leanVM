/-
  Rv64mc.Proof.Whir.VerifyWhirW.Defs

  The functional contract of `verify_whir::<verify_stacked_opening::{closure#1}>` (function 74) and what its parts
  share, fixed before the parts, as `VerifyLayerW.Model` and `VerifyWhirB.Inv` do.

  **The contract** (`FnB`): from `VerifyWhirB.PreB` (the no-abort precondition) and `StackedOpening.WhirPreAl` (the
  partial one, the transcript's leaves aligned), the run returns with `VerifyWhirT.PostT` and
  `StackedOpening.WhirPost`: `Ok` and the transcript at the mirror's last state exactly where `Model.verifyWhirRust`
  succeeds, an `Err` exactly where it fails. It never
  aborts (the parts are `VerifyWhirB`'s, with values), so `specW`, its windowed partial form, follows (`ofB`).

  `BasisOk` (the closure's mirror answers at every point of `log_n` coordinates) is what the final level needs of
  `evaluate_basis` (88), whose functional contract (`StackedOpening.BasisPost`) is one-directional; it holds at the
  entry (`Pay.basisOk_of_pre`, from `PreB`'s `CtxB.sc` and `WhirPreAl`'s captures).

  **The mirror cut where the code cuts it**: a level is its rounds then `levelTail` (`whirLevels_acc`, the rounds as
  `foldRoundsAcc`); a round is `next_scalars(4)`, then `afterNs` (the grind), then `afterGc` (the two samples and the
  folded claim, `roundVal`), then `roundK` (the push and the later rounds). `run_none`, `run_some` step a run past
  one call.

  **The run** (`RunAt`): the whole mirror run `G` from the entry's transcript is what is left (`k`) from the
  transcript in memory at `a`.

  **The locals in memory**: `alphas` (`EVecF` at `hA`), the rounds (`RVecF` at `hR`, each `FoldRound`'s `alpha` then
  `beta`), the glued claims (`GVecF` at `hG`: the scalar at `+56`, `fold_start` at `+72`, the weight at `+0` as
  `GluedWeightEvaluate.GluedWeightAt`), the root (`DigestAt` at the entry's `a5`). The level's sealed part `WG` holds
  the glued claims and the root with the glued claims' bytes apart from `alphas`' and the rounds' buffers (`GAp`,
  so that their pushes keep them).

  **The rates** (`RtAt`, `RtF`): `derive_config`'s rates at their pointer (`x25` at a level's head, `sp + 0x70`
  in a level), below every buffer the code pushes into, so that a level's start can load its rate and spill it to
  `sp + 0xb0` (step 65), which the round joins carry to step 255, where it gives the block length.

  **The join invariants**: `VInvF` (the level loop's head, step 51), `RInvF` (the round loop's head, step 130),
  `NInvF` (after `next_scalars(4)`, step 138), `SInvF` (after `grind_check(7)`, step 164), `MInvF` (after the
  products, step 213), `GInvF` (`alphas` with room, step 222), `AInvF` (after the rounds, step 241), each its B twin
  with the run and the locals (a round's: `RdF`, and `RvF` once the round's value is known; the rate at
  `sp + 0xb0`); and `XF`, the exit
  (step 625) with the result in `x25` matching the run.

  **`Err` payloads** (`ErrPay`): `verify_whir` returns a slot-returning callee's `VerifierError` payload as its own
  result, so its `Err` is not `Ok`'s niche only where that payload is not; the callees' contracts state the slot's
  tag alone, so the parts take the payload fact as a callee obligation, discharged in `Pay` from the callees'
  second contracts (track P3q).

  ## Main definitions

  * `BasisOk`, `PreF`, `PostF`, `FnB`, `specW`
  * `pairsOf`, `levelTail`, `roundK`, `afterNs`, `afterGc`, `roundVal`, `RunAt`
  * `rpSlot`, `rtSlot`, `RtAt`, `RtF`, `FreshUp`
  * `hA`, `hG`, `hR`, `EVecF`, `foldWords`, `RVecF`, `GluedClaimAt`, `GVecF`, `WFoot`, `GAp`, `GOwn`, `GSmall`, `WG`
  * `VInvF`, `RdF`, `tailOf`, `kOf`, `ErrPay`, `RInvF`, `NInvF`, `SInvF`, `RvF`, `MInvF`, `GInvF`, `AInvF`, `XF`

  ## Main results

  * `ofB`, `whirLevels_nil`, `whirLevels_acc`, `acc_zero`, `acc_succ`, `foldRound_eq`, `afterNs_eq`, `afterGc_eq`,
    `run_none`, `run_some`, `runAt_none`, `runAt_some`
  * `rtAt_word`, `rtAt_live`, `rtAt_below`, `freshUp_eq`, `rtAt_keep`, `rtAt_heap`, `rtAt_store`
  * `wg_get`, `wg_own`, `wg_small`, `wg_of`, `gOwn_keep`, `foldWords_append`, `foldWords_length`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.RoundDefs
import Rv64mc.Proof.Whir.VerifyWhirW.Model
import Rv64mc.Spec.Whir.StackedOpeningAl
import Rv64mc.Spec.Whir.GluedWeightEvaluate

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Whir.VerifyWhirB (PreB VInvB RInvB AInvB LOf FOf aOf)
open Rv64mc.Proof.Whir.VerifyWhirT (BaseM)

/-! ## The contract -/

/-- **The closure's mirror answers at every point of `L` coordinates.** -/
def BasisOk (cs : List (Model.StackWeightRust × E)) (scales : List E) (L : Nat) : Prop :=
  ∀ pt : List E, pt.length = L → (StackedOpening.basisRust cs scales pt).isSome

/-- **The functional precondition**: the no-abort one and the partial one. -/
def PreF (env : Env) (t : Model.TState) (target : E) (root : List (BitVec 8)) (cs : List (Model.StackWeightRust × E))
    (scales : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreB env regs m ∧ StackedOpening.WhirPreAl env t target root cs scales regs m

/-- **The functional postcondition**: the total one and the partial one. -/
def PostF (env : Env) (t : Model.TState) (target : E) (root : List (BitVec 8))
    (cs : List (Model.StackWeightRust × E)) (scales : List E) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  VerifyWhirT.PostT env regs m r' m' ∧ StackedOpening.WhirPost env t target root cs scales regs m r' m'

/-- **`verify_whir`'s functional contract with no abort**: `PreF` to `PostF`, writing at most the transcript and
    the root. -/
def FnB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t target root cs scales, HoldsT env p i need (PreF env t target root cs scales)
    (PostF env t target root cs scales) VerifyWhirT.Out

/-- **`verify_whir`'s windowed partial contract** under `PreF`: `StackedOpening.WhirPost`. -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t target root cs scales, HoldsW env p i need (PreF env t target root cs scales)
    (StackedOpening.WhirPost env t target root cs scales) StackedOpening.OutWhirR

theorem ofB {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnB env p i need) : specW env p i need :=
  fun t target root cs scales =>
    ((h t target root cs scales).holds_stop_code fun _ _ _ _ _ h => h.elim).mono (fun _ _ h => h)
      (fun _ _ _ _ _ h => ⟨h.1.2, h.2⟩) fun _ _ _ _ h => h

/-! ## The mirror, cut where the code cuts it -/

section Model

open Model

/-- The levels' `(fold, rate)` pairs. -/
abbrev pairsOf (c : WhirConfigRust) : List (ℕ × ℕ) := c.folds.zip c.logInvRates

/-- **A level after its rounds** (`Model.whirLevelsRust`'s body from the subspace on): the claim, `alphas` and the
    rounds the rounds left. -/
def levelTail (logN : ℕ) (config : WhirConfigRust) (basis : List E → Option E) (level foldCount levelRate : ℕ)
    (rest : List (ℕ × ℕ)) (s : WhirLocals) : E × List E × List FoldRound → TM Unit
  | (claim, alphas, rounds) => do
    let mu := logN - alphas.length
    let subspace ← TM.ofOption (SubspaceRust.new mu)
    let blockLength := 1#64 <<< ((mu + levelRate) % 64)
    let lanes := 2 ^ (foldCount % 64)
    let leafWords := if level = 0 then lanes else 2 * lanes
    if level = config.folds.length - 1 then do
      let folded ← TM.nextScalars (2 ^ (mu % 64) + foldCount)
      TM.grindCheck 17
      let queries ← sampleQueriesRust blockLength (config.queries.getD level 0)
      let words ← TM.merkle s.currentRoot blockLength queries leafWords
      TM.whenChecked (TM.ofOption
        (finalChecksRust subspace (lanesOfRust level) rounds folded queries words))
      let (tail, claim) ← TM.sumcheck claim 3 (List.replicate mu none)
      let checked ← TM.checked
      if !checked then Pure.pure () else do
        let point := alphas ++ tail
        let weight ← TM.ofOption (terminalWeightRust basis (config.folds.getD 0 0) s.glued point)
        let residual ← TM.ofOption (multilinearEvalRust (folded.take (2 ^ (mu % 64))) tail)
        TM.require (weight * residual = claim)
    else do
      let nextFold := config.folds.getD (level + 1) 0
      let nextRate := config.logInvRates.getD (level + 1) 0
      let nextRoot ← TM.commit (mu - nextFold + nextRate) (2 * 2 ^ nextFold)
      let high ← TM.nextScalars foldCount
      let (oodPoint, oodValue) ← readOodRust mu 15
      TM.grindCheck 17
      let queries ← sampleQueriesRust blockLength (config.queries.getD level 0)
      let lambda ← TM.sample
      let queryWeights := (powersM (limbs lambda) queries.length).map ofLimbsW
      let words ← TM.merkle s.currentRoot blockLength queries leafWords
      let batched ← TM.ofOption
        (batchedRust subspace mu (lanesOfRust level) rounds high queries words queryWeights)
      let claim := claim + lambda * oodValue
      let glued := s.glued ++ [⟨lambda, alphas.length, .ood oodPoint⟩]
      let lambda2 := lambda * lambda
      let claim := claim + lambda2 * batched
      let glued := glued ++ [⟨lambda2, alphas.length, .queries mu queries queryWeights⟩]
      whirLevelsRust logN config basis (level + 1) rest ⟨claim, alphas, glued, nextRoot⟩

theorem whirLevels_nil (logN : ℕ) (config : WhirConfigRust) (basis : List E → Option E) (level : ℕ)
    (s : WhirLocals) : whirLevelsRust logN config basis level [] s = TM.fail := rfl

/-- **A level is its rounds, then `levelTail`.** -/
theorem whirLevels_cons (logN : ℕ) (config : WhirConfigRust) (basis : List E → Option E) (level F rate : ℕ)
    (rest : List (ℕ × ℕ)) (s : WhirLocals) :
    whirLevelsRust logN config basis level ((F, rate) :: rest) s =
      foldRoundsRust F s.claim s.alphas >>= levelTail logN config basis level F rate rest s := rfl

/-- **A level is its rounds as the code runs them, then `levelTail`.** -/
theorem whirLevels_acc (logN : ℕ) (config : WhirConfigRust) (basis : List E → Option E) (level F rate : ℕ)
    (rest : List (ℕ × ℕ)) (s : WhirLocals) :
    whirLevelsRust logN config basis level ((F, rate) :: rest) s =
      foldRoundsAcc F s.claim s.alphas [] >>= levelTail logN config basis level F rate rest s := by
  rw [whirLevels_cons, foldRoundsRust_eq_acc]

/-- The rounds' continuation once a round returns its folded claim and its round: the push, the later rounds. -/
def roundK (n : ℕ) (alphas : List E) (rs : List FoldRound) (k : E × List E × List FoldRound → TM Unit)
    (x : E × FoldRound) : TM Unit :=
  foldRoundsAcc n x.1 (alphas ++ [x.2.alpha]) (rs ++ [x.2]) >>= k

theorem acc_zero (claim : E) (alphas : List E) (rs : List FoldRound) (k : E × List E × List FoldRound → TM Unit) :
    foldRoundsAcc 0 claim alphas rs >>= k = k (claim, alphas, rs) := by
  simp [foldRoundsAcc]

/-- **A round, then the rest.** -/
theorem acc_succ (n : ℕ) (claim : E) (alphas : List E) (rs : List FoldRound)
    (k : E × List E × List FoldRound → TM Unit) :
    foldRoundsAcc (n + 1) claim alphas rs >>= k = foldRoundRust claim >>= roundK n alphas rs k := by
  simp only [foldRoundsAcc, bind_assoc]; rfl

/-- The round's folded claim and its round, from the claim, `next_scalars(4)`'s table and the two samples. -/
def roundVal (claim : E) (table : List E) (alpha beta : E) : E × FoldRound :=
  (table.getD 0 0 + beta * table.getD 2 0 + alpha * (table.getD 0 0 + claim + alpha * table.getD 1 0 +
    beta * (table.getD 2 0 + table.getD 3 0)), ⟨alpha, beta⟩)

/-- A round after its two samples. -/
def afterGc (claim : E) (table : List E) : TM (E × FoldRound) := do
  let alpha ← TM.sample
  let beta ← TM.sample
  Pure.pure (roundVal claim table alpha beta)

/-- A round after `next_scalars(4)`. -/
def afterNs (claim : E) (table : List E) : TM (E × FoldRound) := do
  TM.grindCheck 7
  afterGc claim table

theorem foldRound_eq (claim : E) : foldRoundRust claim = TM.nextScalars 4 >>= afterNs claim := rfl

theorem afterNs_eq (claim : E) (table : List E) :
    afterNs claim table = TM.grindCheck 7 >>= fun _ => afterGc claim table := rfl

theorem afterGc_eq (claim : E) (table : List E) :
    afterGc claim table = TM.sample >>= fun a => TM.sample >>= fun b => Pure.pure (roundVal claim table a b) := rfl

variable {α β : Type}

/-- A run past a failing call fails. -/
theorem run_none {x : TM α} {f : α → TM β} {t : TState} (h : x.run t = none) : (x >>= f).run t = none := by
  rw [StateT.run_bind, h]; rfl

/-- A run past a returning call is the rest's from the call's state. -/
theorem run_some {x : TM α} {f : α → TM β} {t t' : TState} {a : α} (h : x.run t = some (a, t')) :
    (x >>= f).run t = (f a).run t' := by
  rw [StateT.run_bind, h]; rfl

end Model

/-- **What is left to run**: the whole run `G` is `k`'s from the transcript at `a`. -/
def RunAt (env : Env) (M : MachineState) (a : Word) (G : Option (Unit × Model.TState)) (k : Model.TM Unit) : Prop :=
  ∃ tk, G = k.run tk ∧ TranscriptAt env M a tk

theorem runAt_none {env : Env} {M : MachineState} {a : Word} {G : Option (Unit × Model.TState)} {α : Type}
    {x : Model.TM α} {f : α → Model.TM Unit} (h : RunAt env M a G (x >>= f))
    (hx : ∀ tk, TranscriptAt env M a tk → x.run tk = none) : G = none := by
  obtain ⟨tk, hG, hT⟩ := h
  rw [hG, run_none (hx tk hT)]

theorem runAt_some {env : Env} {M' : MachineState} {a : Word} {G : Option (Unit × Model.TState)} {α : Type}
    {x : Model.TM α} {f : α → Model.TM Unit} {tk t' : Model.TState} {v : α}
    (hG : G = (x >>= f).run tk) (hx : x.run tk = some (v, t')) (hT : TranscriptAt env M' a t') :
    RunAt env M' a G (f v) :=
  ⟨t', by rw [hG, run_some hx], hT⟩

/-! ## The locals in memory -/

/-- `alphas`' header (`sp + 0x180`). -/
abbrev hA (top : Word) : Word := top + 18446744073709551296#64

/-- `glued`'s header (`sp + 0x198`). -/
abbrev hG (top : Word) : Word := top + 18446744073709551320#64

/-- The rounds' header (`sp + 0x1b0`). -/
abbrev hR (top : Word) : Word := top + 18446744073709551344#64

/-- **The `Vec<E>` at `h` holds `xs`.** -/
def EVecF (M : MachineState) (h : Word) (xs : List E) : Prop :=
  (vecLen M h).toNat = xs.length ∧ EListAt M (vecPtr M h) (xs.map Model.limbs)

/-- A `FoldRound`'s two elements, `alpha` then `beta`. -/
def foldWords (rs : List FoldRound) : List (Word × Word) :=
  rs.flatMap fun r => [Model.limbs r.alpha, Model.limbs r.beta]

theorem foldWords_append (rs : List FoldRound) (r : FoldRound) :
    foldWords (rs ++ [r]) = foldWords rs ++ [Model.limbs r.alpha, Model.limbs r.beta] := by
  simp [foldWords]

theorem foldWords_length (rs : List FoldRound) : (foldWords rs).length = 2 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [foldWords, List.flatMap_cons, List.length_append] at ih ⊢; simp [ih]; omega

/-- **The `Vec<FoldRound>` at `h` holds `rs`.** -/
def RVecF (M : MachineState) (h : Word) (rs : List FoldRound) : Prop :=
  (vecLen M h).toNat = rs.length ∧ EListAt M (vecPtr M h) (foldWords rs)

/-- **The `GluedClaim` `g` at `a`**: its scalar at `+56`, `fold_start` at `+72`, its weight at `+0`. -/
def GluedClaimAt (env : Env) (M : MachineState) (a : Word) (g : Model.GluedClaimRust) : Prop :=
  EAt M (a + BitVec.ofNat 64 Layouts.GluedClaim.scalar) (Model.limbs g.scalar) ∧
    M.getMem (a + BitVec.ofNat 64 Layouts.GluedClaim.fold_start) = BitVec.ofNat 64 g.foldStart ∧
    GluedWeightEvaluate.GluedWeightAt env M a g.weight

/-- **The `Vec<GluedClaim>` at `h` holds `gs`.** -/
def GVecF (env : Env) (M : MachineState) (h : Word) (gs : List Model.GluedClaimRust) : Prop :=
  (vecLen M h).toNat = gs.length ∧
    ∀ j (hj : j < gs.length), GluedClaimAt env M (vecPtr M h + BitVec.ofNat 64 (80 * j)) gs[j]

/-- **A weight's buffers** at `a` (`GluedWeightAt`'s: an `Ood` point's elements, a `Queries` weight's positions and
    weights). -/
def WFoot (M : MachineState) (a : Word) : Model.GluedWeightRust → Word → Prop
  | .ood point, b => InRange (vecPtr M (a + BitVec.ofNat 64 Layouts.GluedWeight.Ood.f0)) (16 * point.length) b
  | .queries _ qs qw, b =>
    InRange (vecPtr M (a + BitVec.ofNat 64 Layouts.GluedWeight.Queries.queries)) (8 * qs.length) b ∨
      InRange (vecPtr M (a + BitVec.ofNat 64 Layouts.GluedWeight.Queries.query_weights)) (16 * qw.length) b

/-- **The glued claims' bytes** (their 80 bytes and their weights' buffers) **miss `[x, x + n)`.** -/
def GAp (M : MachineState) (h : Word) (gs : List Model.GluedClaimRust) (x : Word) (n : Nat) : Prop :=
  ∀ j (hj : j < gs.length) (b : Word),
    (InRange (vecPtr M h + BitVec.ofNat 64 (80 * j)) 80 b ∨
      WFoot M (vecPtr M h + BitVec.ofNat 64 (80 * j)) gs[j].weight b) →
      ¬ InRange x n b

/-- **The glued claims' weights' buffers miss `glued`'s own buffer** (`[ptr, ptr + 80 cap)`), so that a push into
    it keeps them. -/
def GOwn (M : MachineState) (h : Word) (gs : List Model.GluedClaimRust) : Prop :=
  ∀ j (hj : j < gs.length) (b : Word), WFoot M (vecPtr M h + BitVec.ofNat 64 (80 * j)) gs[j].weight b →
    ¬ InRange (vecPtr M h) (80 * (vecCap M h).toNat) b

/-- **The glued claims' numbers are small**: each `fold_start` a word's, each `Queries` weight's `message_log` below
    `64` (what `GluedWeight::evaluate`'s `Shape` asks). -/
def GSmall (gs : List Model.GluedClaimRust) : Prop :=
  ∀ g ∈ gs, g.foldStart < 2 ^ 64 ∧ ∀ ml qs qw, g.weight = .queries ml qs qw → ml < 64

/-- **The level's sealed locals**: the glued claims `gs` at `glued`'s header, their bytes apart from `alphas`' and
    the rounds' buffers, their weights' buffers apart from `glued`'s, their numbers small, the root's bytes `rt` at
    `root`. -/
@[irreducible] def WG (env : Env) (top root : Word) (gs : List Model.GluedClaimRust) (rt : List (BitVec 8))
    (M : MachineState) : Prop :=
  GVecF env M (hG top) gs ∧
    GAp M (hG top) gs (vecPtr M (hA top)) (16 * (vecCap M (hA top)).toNat) ∧
    GAp M (hG top) gs (vecPtr M (hR top)) (32 * (vecCap M (hR top)).toNat) ∧
    DigestAt M root rt ∧ GOwn M (hG top) gs ∧ GSmall gs

section WG

variable {env : Env} {top root : Word} {gs : List Model.GluedClaimRust} {rt : List (BitVec 8)} {M : MachineState}

theorem wg_get (h : WG env top root gs rt M) :
    GVecF env M (hG top) gs ∧
      GAp M (hG top) gs (vecPtr M (hA top)) (16 * (vecCap M (hA top)).toNat) ∧
      GAp M (hG top) gs (vecPtr M (hR top)) (32 * (vecCap M (hR top)).toNat) ∧
      DigestAt M root rt := by
  unfold WG at h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem wg_own (h : WG env top root gs rt M) : GOwn M (hG top) gs := by
  unfold WG at h; exact h.2.2.2.2.1

theorem wg_small (h : WG env top root gs rt M) : GSmall gs := by
  unfold WG at h; exact h.2.2.2.2.2

theorem wg_of (h1 : GVecF env M (hG top) gs)
    (h2 : GAp M (hG top) gs (vecPtr M (hA top)) (16 * (vecCap M (hA top)).toNat))
    (h3 : GAp M (hG top) gs (vecPtr M (hR top)) (32 * (vecCap M (hR top)).toNat)) (h4 : DigestAt M root rt)
    (h5 : GOwn M (hG top) gs) (h6 : GSmall gs) : WG env top root gs rt M := by
  unfold WG; exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **`GOwn` kept** by a memory agreeing on `glued`'s pointer and capacity, the weights' buffers read alike. -/
theorem gOwn_keep {X : MachineState} {h : Word} (hO : GOwn M h gs) (hp : vecPtr X h = vecPtr M h)
    (hc : vecCap X h = vecCap M h)
    (hw : ∀ j (hj : j < gs.length) (b : Word), WFoot X (vecPtr M h + BitVec.ofNat 64 (80 * j)) gs[j].weight b →
      WFoot M (vecPtr M h + BitVec.ofNat 64 (80 * j)) gs[j].weight b) : GOwn X h gs := by
  intro j hj b hb
  rw [hp, hc]
  rw [hp] at hb
  exact hO j hj b (hw j hj b hb)

end WG

/-! ## The rates -/

/-- The rates' pointer, spilled at `sp + 0x70` (step 91) and reloaded into `x25` at the back edge (step 619). -/
abbrev rpSlot (top : Word) : Word := top + 18446744073709551024#64

/-- The level's rate, spilled at `sp + 0xb0` (step 65), read back for the block length (step 251). -/
abbrev rtSlot (top : Word) : Word := top + 18446744073709551088#64

/-- **`derive_config`'s rates at `rp`**, below a bound `N` at most `NEXT` at or below which `alphas`' and `glued`'s
    buffers (and, with `rd`, the rounds') start unless empty: so that `verify_whir`'s pushes into those buffers and
    its callees, which write only fresh blocks, keep them. -/
@[irreducible] def RtAt (env : Env) (top rp : Word) (rates : List Nat) (rd : Bool) (M : MachineState) : Prop :=
  ∃ N : Nat, (∀ j (hj : j < rates.length), M.getMem (rp + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 rates[j]) ∧
    rp.toNat + 8 * rates.length ≤ N ∧ N ≤ (env.next M).toNat ∧ VerifyWhirB.FreshN N M (hA top) ∧
    VerifyWhirB.FreshN N M (hG top) ∧ (rd = true → VerifyWhirB.FreshN N M (hR top))

/-- **The rates in the round invariants**: `cfg`'s rates at the pointer spilled at `sp + 0x70`. -/
abbrev RtF (env : Env) (top : Word) (cfg : Model.WhirConfigRust) (M : MachineState) : Prop :=
  RtAt env top (M.getMem (rpSlot top)) cfg.logInvRates true M

/-- **A buffer's header carried** from `M` to `X`: unchanged, or a block at or above `M`'s `NEXT`. -/
def FreshUp (env : Env) (M X : MachineState) (h : Word) : Prop :=
  (vecCap X h = vecCap M h ∧ vecPtr X h = vecPtr M h) ∨ (env.next M).toNat ≤ (vecPtr X h).toNat

section Rt

variable {env : Env} {top rp : Word} {rates : List Nat} {rd : Bool} {M X : MachineState}

theorem rtAt_word (h : RtAt env top rp rates rd M) {j : Nat} (hj : j < rates.length) :
    M.getMem (rp + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 rates[j] := by
  unfold RtAt at h; obtain ⟨N, hw, -⟩ := h; exact hw j hj

theorem rtAt_live (h : RtAt env top rp rates rd M) : rp.toNat + 8 * rates.length ≤ (env.next M).toNat := by
  unfold RtAt at h; obtain ⟨N, -, h1, h2, -⟩ := h; omega

/-- **The rates lie below each of the buffers** `verify_whir` pushes into, unless empty. -/
theorem rtAt_below (h : RtAt env top rp rates rd M) :
    (vecCap M (hA top) = 0#64 ∨ rp.toNat + 8 * rates.length ≤ (vecPtr M (hA top)).toNat) ∧
      (vecCap M (hG top) = 0#64 ∨ rp.toNat + 8 * rates.length ≤ (vecPtr M (hG top)).toNat) ∧
      (rd = true → vecCap M (hR top) = 0#64 ∨ rp.toNat + 8 * rates.length ≤ (vecPtr M (hR top)).toNat) := by
  unfold RtAt at h
  obtain ⟨N, -, h1, -, hA', hG', hR'⟩ := h
  unfold VerifyWhirB.FreshN at hA' hG' hR'
  refine ⟨hA'.imp_right fun h => by omega, hG'.imp_right fun h => by omega, fun hr => (hR' hr).imp_right
    fun h => by omega⟩

theorem freshUp_eq {h : Word} (hc : vecCap X h = vecCap M h) (hp : vecPtr X h = vecPtr M h) :
    FreshUp env M X h :=
  .inl ⟨hc, hp⟩

/-- **The rates kept** by a memory with `NEXT` no lower, keeping their words, each buffer's header carried (the
    rounds' with `rd'`, from `rd` or fresh). -/
theorem rtAt_keep {rd' : Bool} (h : RtAt env top rp rates rd M) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hw : ∀ j, j < rates.length →
      X.getMem (rp + BitVec.ofNat 64 (8 * j)) = M.getMem (rp + BitVec.ofNat 64 (8 * j)))
    (hA' : FreshUp env M X (hA top)) (hG' : FreshUp env M X (hG top))
    (hR' : rd' = true → (rd = true ∧ FreshUp env M X (hR top)) ∨ (env.next M).toNat ≤ (vecPtr X (hR top)).toNat) :
    RtAt env top rp rates rd' X := by
  unfold RtAt at h ⊢
  obtain ⟨N, h0, h1, h2, h3, h4, h5⟩ := h
  have up : ∀ {g : Word}, VerifyWhirB.FreshN N M g → FreshUp env M X g → VerifyWhirB.FreshN N X g :=
    fun {g} hf hu => by
      unfold VerifyWhirB.FreshN at hf ⊢
      rcases hu with ⟨hc, hp⟩ | hu
      · rw [hc, hp]; exact hf
      · exact .inr (by omega)
  refine ⟨N, fun j hj => (hw j hj).trans (h0 j hj), h1, by omega, up h3 hA', up h4 hG', fun hr => ?_⟩
  rcases hR' hr with ⟨hr', hu⟩ | hu
  · exact up (h5 hr') hu
  · unfold VerifyWhirB.FreshN; exact .inr (by omega)

/-- **The rates kept** by a memory keeping the heap below `NEXT`, each buffer's header carried. -/
theorem rtAt_heap {rd' : Bool} (h : RtAt env top rp rates rd M) (hH : HeapKept env M X)
    (hA' : FreshUp env M X (hA top)) (hG' : FreshUp env M X (hG top))
    (hR' : rd' = true → (rd = true ∧ FreshUp env M X (hR top)) ∨ (env.next M).toNat ≤ (vecPtr X (hR top)).toNat) :
    RtAt env top rp rates rd' X := by
  have hl := rtAt_live h
  refine rtAt_keep h hH.1 (fun j hj => hH.2 _ ?_) hA' hG' hR'
  rw [toNat_add_ofNat (by have := (env.next M).isLt; omega)]
  omega

/-- **The rates kept by a store** `v` at `a` inside one of the buffers (`alphas`' with `s = 16`, `glued`'s with
    `80`, the rounds' with `32` and `rd`), not empty, the headers carried. -/
theorem rtAt_store {g a v : Word} (h : RtAt env top rp rates rd M)
    (hg : g = hA top ∨ g = hG top ∨ (g = hR top ∧ rd = true))
    (hc : vecCap M g ≠ 0#64) (ha : (vecPtr M g).toNat ≤ a.toNat) (hX : X = M.setMem a v)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hA' : FreshUp env M X (hA top))
    (hG' : FreshUp env M X (hG top)) (hR' : rd = true → FreshUp env M X (hR top)) :
    RtAt env top rp rates rd X := by
  have hl := rtAt_live h
  obtain ⟨bA, bG, bR⟩ := rtAt_below h
  have hb : rp.toNat + 8 * rates.length ≤ a.toNat := by
    rcases hg with rfl | rfl | ⟨rfl, hr⟩
    · rcases bA with h0 | h0
      · exact absurd h0 hc
      · omega
    · rcases bG with h0 | h0
      · exact absurd h0 hc
      · omega
    · rcases bR hr with h0 | h0
      · exact absurd h0 hc
      · omega
  refine rtAt_keep h hn (fun j hj => ?_) hA' hG' fun hr => .inl ⟨hr, hR' hr⟩
  have e : (rp + BitVec.ofNat 64 (8 * j)).toNat = rp.toNat + 8 * j :=
    toNat_add_ofNat (by have := (env.next M).isLt; omega)
  rw [hX, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e]; omega))]

end Rt

/-! ## The join invariants -/

/-- The claim's first limb at a level's head (`sp + 0x128`). -/
abbrev c1Slot (top : Word) : Word := top + 18446744073709551208#64

/-- The claim's second limb in the round loop (`sp + 0x138`). -/
abbrev c2Slot (top : Word) : Word := top + 18446744073709551224#64

/-- The mirror's run of the entry: `G`, at `log_n` `L`, the rate `r`, the closure `basisRust cs scales`. -/
abbrev runOf (t : Model.TState) (target : E) (root : List (BitVec 8)) (cs : List (Model.StackWeightRust × E))
    (scales : List E) (regs : Reg → Word) : Option (Unit × Model.TState) :=
  (Model.verifyWhirRust (regs .x11).toNat (regs .x12).toNat target root (StackedOpening.basisRust cs scales)).run t

/-- **The level loop's head with values** (step 51): `VInvB`; the run `G` is level `lv`'s from the locals `s` on:
    the claim's limbs at `sp + 0x128` and in `x23`, `alphas`, the glued claims and the root (`WG`, `alphas`' and the
    rounds' buffers apart from the glued claims); the rates at `x25` (`RtAt`). -/
def VInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  VInvB env ret top regs m fp N0 lv R M ∧ ∃ s : Model.WhirLocals,
    RunAt env M (regs .x10) G (Model.whirLevelsRust (LOf regs) cfg basis lv ((pairsOf cfg).drop lv) s) ∧
    M.getMem (c1Slot top) = (Model.limbs s.claim).1 ∧ R .x23 = (Model.limbs s.claim).2 ∧
    EVecF M (hA top) s.alphas ∧ WG env top (regs .x15) s.glued s.currentRoot M ∧
    RtAt env top (R .x25) cfg.logInvRates false M

/-- **What every round invariant carries** in round `r` of level `lv`: the level's pair `(F, rate)` and the levels
    after it, `alphas` `al` (`r` more than the locals `s`'), the rounds `rs`, their buffers apart, `WG`, the rates
    (`RtF`). -/
def RdF (env : Env) (top : Word) (regs : Reg → Word) (cfg : Model.WhirConfigRust) (lv r : Nat) (s : Model.WhirLocals)
    (rate : Nat) (rest : List (ℕ × ℕ)) (al : List E) (rs : List FoldRound) (M : MachineState) : Prop :=
  (pairsOf cfg).drop lv = (FOf (LOf regs) lv, rate) :: rest ∧ EVecF M (hA top) al ∧ RVecF M (hR top) rs ∧
    al.length = s.alphas.length + r ∧ VerifyWhirT.ApartV M (hA top) 16 (hR top) 32 ∧
    WG env top (regs .x15) s.glued s.currentRoot M ∧ RtF env top cfg M

/-- Level `lv`'s tail. -/
abbrev tailOf (regs : Reg → Word) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (lv rate : Nat)
    (rest : List (ℕ × ℕ)) (s : Model.WhirLocals) : E × List E × List FoldRound → Model.TM Unit :=
  levelTail (LOf regs) cfg basis lv (FOf (LOf regs) lv) rate rest s

/-- What follows round `r` of level `lv` once it returns: the push, the later rounds, the tail. -/
abbrev kOf (regs : Reg → Word) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (lv r rate : Nat)
    (rest : List (ℕ × ℕ)) (s : Model.WhirLocals) (al : List E) (rs : List FoldRound) : E × FoldRound → Model.TM Unit :=
  roundK (FOf (LOf regs) lv - (r + 1)) al rs (tailOf regs cfg basis lv rate rest s)

/-- **An `Err` slot's payload is not `Ok`'s niche**: where the word at `a` is the `Err` tag (`-1`, every
    `Result<_, VerifierError>` slot's here), the `VerifierError` at `a + 8` is not `Result<(), VerifierError>`'s
    `Ok` tag, which `verify_whir` returns it as. -/
def ErrPay (M : MachineState) (a : Word) : Prop :=
  M.getMem a = 18446744073709551615#64 → M.getMem (a + 8#64) ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag

/-- **The round loop's head with values** (step 130), `r` rounds of level `lv` done: `RInvB`; `RdF`; the run `G`
    is the `F - r` rounds left from the claim `c` (`x25`, `sp + 0x138`), `alphas` `al` and the rounds `rs`, then
    the tail; the level's rate at `sp + 0xb0` (as in every round join). -/
def RInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv r : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  RInvB env ret top regs m fp N0 lv r R M ∧ ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E)
      (al : List E) (rs : List FoldRound),
    RdF env top regs cfg lv r s rate rest al rs M ∧
    RunAt env M (regs .x10) G (foldRoundsAcc (FOf (LOf regs) lv - r) c al rs >>= tailOf regs cfg basis lv rate rest s) ∧
    R .x25 = (Model.limbs c).1 ∧ M.getMem (c2Slot top) = (Model.limbs c).2 ∧
    M.getMem (rtSlot top) = BitVec.ofNat 64 rate

/-- `next_scalars(4)`'s slot (`sp + 0x140`): its tag (or capacity), pointer and length. -/
abbrev nsTag (top : Word) : Word := top + 18446744073709551232#64
abbrev nsPtr (top : Word) : Word := top + 18446744073709551240#64
abbrev nsLen (top : Word) : Word := top + 18446744073709551248#64

/-- **After `next_scalars(4)` with values** (step 138): `NInvB`; `RdF`; the claim `c` (`x25`, `sp + 0x138`); on
    `Err` the run fails and the payload is not `Ok`'s niche, else the slot holds the table `tbl` and the run is
    `afterNs`' then `kOf`'s. -/
def NInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv r : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  VerifyWhirB.NInvB env ret top regs m fp N0 lv r R M ∧ ∃ (s : Model.WhirLocals) (rate : ℕ)
      (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound),
    RdF env top regs cfg lv r s rate rest al rs M ∧
    R .x25 = (Model.limbs c).1 ∧ M.getMem (c2Slot top) = (Model.limbs c).2 ∧
    (M.getMem (nsTag top) = 18446744073709551615#64 → G = none ∧ ErrPay M (nsTag top)) ∧
    (M.getMem (nsTag top) ≠ 18446744073709551615#64 → ∃ tbl : List E,
      (M.getMem (nsLen top)).toNat = tbl.length ∧ EListAt M (M.getMem (nsPtr top)) (tbl.map Model.limbs) ∧
      RunAt env M (regs .x10) G (afterNs c tbl >>= kOf regs cfg basis lv r rate rest s al rs)) ∧
    M.getMem (rtSlot top) = BitVec.ofNat 64 rate

/-- **After `grind_check(7)` with values** (step 164): `SInvB`; `RdF`; the claim's first limb in `x18`, its second
    at `sp + 0x138`; the table's four elements in `x22`/`x25`, `x19`/`x20`, `x26`/`x27`, `x23`/`x24`; the run is
    `afterGc`'s then `kOf`'s. -/
def SInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv r : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  VerifyWhirB.SInvB env ret top regs m fp N0 lv r R M ∧ ∃ (s : Model.WhirLocals) (rate : ℕ)
      (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound) (tbl : List E),
    RdF env top regs cfg lv r s rate rest al rs M ∧
    R .x18 = (Model.limbs c).1 ∧ M.getMem (c2Slot top) = (Model.limbs c).2 ∧
    R .x22 = (Model.limbs (tbl.getD 0 0)).1 ∧ R .x25 = (Model.limbs (tbl.getD 0 0)).2 ∧
    R .x19 = (Model.limbs (tbl.getD 1 0)).1 ∧ R .x20 = (Model.limbs (tbl.getD 1 0)).2 ∧
    R .x26 = (Model.limbs (tbl.getD 2 0)).1 ∧ R .x27 = (Model.limbs (tbl.getD 2 0)).2 ∧
    R .x23 = (Model.limbs (tbl.getD 3 0)).1 ∧ R .x24 = (Model.limbs (tbl.getD 3 0)).2 ∧
    RunAt env M (regs .x10) G (afterGc c tbl >>= kOf regs cfg basis lv r rate rest s al rs) ∧
    M.getMem (rtSlot top) = BitVec.ofNat 64 rate

/-- The scratch words `sp + 0x110`, `sp + 0x108` (`beta * c0`'s limbs). -/
abbrev p1Lo (top : Word) : Word := top + 18446744073709551184#64
abbrev p1Hi (top : Word) : Word := top + 18446744073709551176#64

/-- **The round's values once its products are taken**: the run is `kOf`'s at the round's value; `alpha` in
    `x8`/`x21`, `beta` in `x24`/`x26`; the folded claim's limbs the XOR of `sp + 0x110`/`sp + 0x108`,
    `x22`/`x25` and `x19`/`y` (`y` the register holding the last product's second limb). -/
def RvF (env : Env) (top : Word) (regs : Reg → Word) (G : Option (Unit × Model.TState))
    (k : E × FoldRound → Model.TM Unit) (c : E) (tbl : List E) (alpha beta : E) (y : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  RunAt env M (regs .x10) G (k (roundVal c tbl alpha beta)) ∧
    R .x8 = (Model.limbs alpha).1 ∧ R .x21 = (Model.limbs alpha).2 ∧
    R .x24 = (Model.limbs beta).1 ∧ R .x26 = (Model.limbs beta).2 ∧
    (Model.limbs (roundVal c tbl alpha beta).1).1 = M.getMem (p1Lo top) ^^^ R .x22 ^^^ R .x19 ∧
    (Model.limbs (roundVal c tbl alpha beta).1).2 = M.getMem (p1Hi top) ^^^ R .x25 ^^^ y

/-- **After the samples and the products with values** (step 213): `MInvB`; `RdF`; `RvF` with the last product's
    second limb in `x11`. -/
def MInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv r : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  VerifyWhirB.MInvB env ret top regs m fp N0 lv r R M ∧ ∃ (s : Model.WhirLocals) (rate : ℕ)
      (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound) (tbl : List E) (alpha beta : E),
    RdF env top regs cfg lv r s rate rest al rs M ∧
    RvF env top regs G (kOf regs cfg basis lv r rate rest s al rs) c tbl alpha beta (R .x11) R M ∧
    M.getMem (rtSlot top) = BitVec.ofNat 64 rate

/-- **`alphas` with room, with values** (step 222): `GInvB`; `RdF`; `RvF` with the last product's second limb in
    `x20`. -/
def GInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv r : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  VerifyWhirB.GInvB env ret top regs m fp N0 lv r R M ∧ ∃ (s : Model.WhirLocals) (rate : ℕ)
      (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound) (tbl : List E) (alpha beta : E),
    RdF env top regs cfg lv r s rate rest al rs M ∧
    RvF env top regs G (kOf regs cfg basis lv r rate rest s al rs) c tbl alpha beta (R .x20) R M ∧
    M.getMem (rtSlot top) = BitVec.ofNat 64 rate

/-- **After the rounds with values** (step 241): `AInvB`; `RdF` at `F` rounds; the run is the tail's from the
    claim `c` (`x25`, `sp + 0x138`), `alphas` `al` and the rounds `rs`; the rate at `sp + 0xb0`. -/
def AInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  AInvB env ret top regs m fp N0 lv R M ∧ ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E)
      (al : List E) (rs : List FoldRound),
    RdF env top regs cfg lv (FOf (LOf regs) lv) s rate rest al rs M ∧
    RunAt env M (regs .x10) G (tailOf regs cfg basis lv rate rest s (c, al, rs)) ∧
    R .x25 = (Model.limbs c).1 ∧ M.getMem (c2Slot top) = (Model.limbs c).2 ∧
    M.getMem (rtSlot top) = BitVec.ofNat 64 rate

/-- **The exit with values** (step 625): the stack pointer, `BaseM`, and the result `x25` the run's: an `Err` (not
    `Ok`'s niche) where `G` fails, `Ok` and the transcript at `G`'s last state where it returns. -/
def XF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (G : Option (Unit × Model.TState))
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M ∧
    match G with
    | none => R .x25 ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag
    | some ((), t') => R .x25 = BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag ∧ TranscriptAt env M (regs .x10) t'

end Rv64mc.Proof.Whir.VerifyWhirW
