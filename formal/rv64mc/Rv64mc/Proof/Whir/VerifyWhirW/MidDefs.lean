/-
  Rv64mc.Proof.Whir.VerifyWhirW.MidDefs

  What the parts of `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof after a level's rounds
  share (track P7, batch 2), fixed before them as `Defs` is: the mirror cut where the code cuts a level's tail, the
  level's values in memory, and the join invariants of the non-final level, each its B twin
  (`VerifyWhirB.MidDefs`, `MidLoopDefs`) with the run and the values.

  **The mirror cut.** `levelTail` is `Subspace::new(mu)`, then the final branch (`fTail`) or the non-final one
  (`mTail`), by `rfl` (`levelTail_eq`). The non-final branch is cut at each call: the commit (`mTail`), then
  `next_scalars(F)` (`mR`), `read_ood` (`mH`), `grind_check(17)` (`mO`), `sample_queries` (`mG`), the sample
  (`mQ`), `merkle` (`mL`), the batched queries (`mW`) and the level's end (`mE`). A level's data is one structure
  (`LvD`), built from the invariants' values by `lvd`.

  **The level's values in memory.** `LvC`: `RdF` at `F` rounds, the claim's second limb (`sp + 0x138`), and the
  buffers of `alphas`, the rounds and `glued` below a bound `nb` (`BufBelow`) that every buffer allocated later in
  the level lies at or above (`SV`'s last conjunct), so that the glued pushes, which write into `glued`'s buffer,
  keep those buffers and the next level's `GAp` holds. `SubF`: `Subspace::new(mu)`'s subspace at `sp + 0x140`.
  `SV`: a vector whose capacity, pointer and length are three words (frame words or registers), live, at or above
  `nb`; the OOD point (`sp + 0x38`, `0x50`, `0x58`, its value at `0x48`, `0x40`: `OodF`), the queries (`sp + 0x30`,
  `0x18`, `0x10`: `QsF`) and the query weights (`sp + 0x240`: `WtF`, `powers(lambda, q)`'s, `qwOf`). `HighF`: `high`
  (`sp + 0xa0`, `0x98`). `LamF`: the sample `lambda` (`sp + 0x28`, `0x20`). `QV`: all of them and the next root
  (`sp + 0x1c8`).

  **The joins.** `BMF` (step 260, the non-final level after `Subspace::new`) and `BFF` (step 649, the final one),
  `N3F` (step 285, after `next_scalars(F)`), `N8F` (step 352, after `merkle`), `QHF` (step 374, the query loop's head
  at query `j`, the batched value of the first `j` queries in `x13`/`x21`), `A3F` (steps 418 and 432, query `j` after
  its correction: the level's values at the query's start `X0`, the words at or above `top` kept since, `HiKept`)
  and `QEF` (step 518, past the query loop, the batched value in `x13`/`x21`). An `Err` of a callee whose payload
  `verify_whir` returns is the run's failure and `ErrPay` of its slot.

  **Open callee obligations** (finding F1 of batch 1): `RoPay`, `MkPay`, the `Err` payloads of `read_ood` and
  `merkle` not `Ok`'s niche, beside batch 1's `NsPay`.

  ## Main definitions

  * `LvD`, `lvd`, `fTail`, `mTail`, `mR`, `mH`, `mO`, `mG`, `mQ`, `mL`, `mW`, `mE`, `qwOf`
  * `BufBelow`, `LvC`, `SubF`, `SV`, `HighF`, `OodF`, `QsF`, `LamF`, `WtF`, `QV`, `HiKept`
  * `BMF`, `BFF`, `N3F`, `N8F`, `QHF`, `A3F`, `QEF`
  * `RoPay`, `MkPay`

  ## Main results

  * `levelTail_eq`, `transcriptAt_roots`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.Defs
import Rv64mc.Proof.Whir.VerifyWhirB.MidLoopDefs
import Rv64mc.Spec.Whir.Subspace
import Rv64mc.Spec.Whir.Transcript
import Rv64mc.Spec.Transcript.MerkleAlN

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Whir.VerifyWhirB (BInvB N3B N8B QHB A3B QEB midK finK muOf LOf FOf)

/-! ## The mirror, cut where the code cuts a level's tail -/

section Model

open Model

/-- **A level's data after its rounds**: `log_n`, the configuration, the closure, the level, its fold and rate, the
    pairs after it, the locals at its start, the claim, `alphas` and the rounds the rounds left, the subspace. -/
structure LvD where
  logN : ℕ
  config : WhirConfigRust
  basis : List E → Option E
  level : ℕ
  foldCount : ℕ
  levelRate : ℕ
  rest : List (ℕ × ℕ)
  s : WhirLocals
  claim : E
  alphas : List E
  rounds : List FoldRound
  subspace : SubspaceRust

namespace LvD

variable (d : LvD)

/-- The variables left. -/
abbrev mu : ℕ := d.logN - d.alphas.length

/-- The level's block length. -/
abbrev blockLength : BitVec 64 := 1#64 <<< ((d.mu + d.levelRate) % 64)

/-- The words of a leaf. -/
abbrev leafWords : ℕ := if d.level = 0 then 2 ^ (d.foldCount % 64) else 2 * 2 ^ (d.foldCount % 64)

end LvD

/-- The query weights of `powers(lambda, q)`. -/
abbrev qwOf (lambda : E) (queries : List (BitVec 64)) : List E :=
  (powersM (limbs lambda) queries.length).map ofLimbsW

/-- **The final level after `Subspace::new`.** -/
def fTail (d : LvD) : TM Unit := do
  let mu := d.logN - d.alphas.length
  let blockLength := 1#64 <<< ((mu + d.levelRate) % 64)
  let lanes := 2 ^ (d.foldCount % 64)
  let leafWords := if d.level = 0 then lanes else 2 * lanes
  let folded ← TM.nextScalars (2 ^ (mu % 64) + d.foldCount)
  TM.grindCheck 17
  let queries ← sampleQueriesRust blockLength (d.config.queries.getD d.level 0)
  let words ← TM.merkle d.s.currentRoot blockLength queries leafWords
  TM.whenChecked (TM.ofOption
    (finalChecksRust d.subspace (lanesOfRust d.level) d.rounds folded queries words))
  let (tail, claim) ← TM.sumcheck d.claim 3 (List.replicate mu none)
  let checked ← TM.checked
  if !checked then Pure.pure () else do
    let point := d.alphas ++ tail
    let weight ← TM.ofOption (terminalWeightRust d.basis (d.config.folds.getD 0 0) d.s.glued point)
    let residual ← TM.ofOption (multilinearEvalRust (folded.take (2 ^ (mu % 64))) tail)
    TM.require (weight * residual = claim)

/-- **A non-final level's end**: the claim and `glued` updated, the next level. -/
def mE (d : LvD) (nextRoot : List (BitVec 8)) (oodPoint : List E) (oodValue : E) (queries : List (BitVec 64))
    (lambda batched : E) : TM Unit :=
  let mu := d.logN - d.alphas.length
  let queryWeights := (powersM (limbs lambda) queries.length).map ofLimbsW
  let claim := d.claim + lambda * oodValue
  let glued := d.s.glued ++ [⟨lambda, d.alphas.length, .ood oodPoint⟩]
  let lambda2 := lambda * lambda
  let claim := claim + lambda2 * batched
  let glued := glued ++ [⟨lambda2, d.alphas.length, .queries mu queries queryWeights⟩]
  whirLevelsRust d.logN d.config d.basis (d.level + 1) d.rest ⟨claim, d.alphas, glued, nextRoot⟩

/-- After `merkle`: the batched queries, then the end. -/
def mW (d : LvD) (nextRoot : List (BitVec 8)) (high oodPoint : List E) (oodValue : E) (queries : List (BitVec 64))
    (lambda : E) (words : List (List (BitVec 64))) : TM Unit := do
  let mu := d.logN - d.alphas.length
  let queryWeights := (powersM (limbs lambda) queries.length).map ofLimbsW
  let batched ← TM.ofOption
    (batchedRust d.subspace mu (lanesOfRust d.level) d.rounds high queries words queryWeights)
  mE d nextRoot oodPoint oodValue queries lambda batched

/-- After the sample: `merkle`. -/
def mL (d : LvD) (nextRoot : List (BitVec 8)) (high oodPoint : List E) (oodValue : E) (queries : List (BitVec 64))
    (lambda : E) : TM Unit := do
  let mu := d.logN - d.alphas.length
  let blockLength := 1#64 <<< ((mu + d.levelRate) % 64)
  let lanes := 2 ^ (d.foldCount % 64)
  let leafWords := if d.level = 0 then lanes else 2 * lanes
  let words ← TM.merkle d.s.currentRoot blockLength queries leafWords
  mW d nextRoot high oodPoint oodValue queries lambda words

/-- After `sample_queries`: the sample. -/
def mQ (d : LvD) (nextRoot : List (BitVec 8)) (high oodPoint : List E) (oodValue : E)
    (queries : List (BitVec 64)) : TM Unit := do
  let lambda ← TM.sample
  mL d nextRoot high oodPoint oodValue queries lambda

/-- After the query grind: `sample_queries`. -/
def mG (d : LvD) (nextRoot : List (BitVec 8)) (high oodPoint : List E) (oodValue : E) : TM Unit := do
  let mu := d.logN - d.alphas.length
  let blockLength := 1#64 <<< ((mu + d.levelRate) % 64)
  let queries ← sampleQueriesRust blockLength (d.config.queries.getD d.level 0)
  mQ d nextRoot high oodPoint oodValue queries

/-- After `read_ood`: the query grind. -/
def mO (d : LvD) (nextRoot : List (BitVec 8)) (high oodPoint : List E) (oodValue : E) : TM Unit := do
  TM.grindCheck 17
  mG d nextRoot high oodPoint oodValue

/-- After `next_scalars(F)`: `read_ood`. -/
def mH (d : LvD) (nextRoot : List (BitVec 8)) (high : List E) : TM Unit := do
  let (oodPoint, oodValue) ← readOodRust (d.logN - d.alphas.length) 15
  mO d nextRoot high oodPoint oodValue

/-- After the commit: `next_scalars(F)`. -/
def mR (d : LvD) (nextRoot : List (BitVec 8)) : TM Unit := do
  let high ← TM.nextScalars d.foldCount
  mH d nextRoot high

/-- **A non-final level after `Subspace::new`**: the next root's commit, then the rest. -/
def mTail (d : LvD) : TM Unit := do
  let mu := d.logN - d.alphas.length
  let nextFold := d.config.folds.getD (d.level + 1) 0
  let nextRate := d.config.logInvRates.getD (d.level + 1) 0
  let nextRoot ← TM.commit (mu - nextFold + nextRate) (2 * 2 ^ nextFold)
  mR d nextRoot

/-- **A level after its rounds is `Subspace::new`, then the final or the non-final branch.** -/
theorem levelTail_eq (logN : ℕ) (config : WhirConfigRust) (basis : List E → Option E) (level F rate : ℕ)
    (rest : List (ℕ × ℕ)) (s : WhirLocals) (claim : E) (alphas : List E) (rounds : List FoldRound) :
    levelTail logN config basis level F rate rest s (claim, alphas, rounds) =
      TM.ofOption (SubspaceRust.new (logN - alphas.length)) >>= fun sub =>
        if level = config.folds.length - 1 then fTail ⟨logN, config, basis, level, F, rate, rest, s, claim, alphas,
          rounds, sub⟩
        else mTail ⟨logN, config, basis, level, F, rate, rest, s, claim, alphas, rounds, sub⟩ := rfl

end Model

/-- **The transcript at `a` is `t` whatever its ghost roots.** -/
theorem transcriptAt_roots {env : Env} {M : MachineState} {a : Word} {t : Model.TState}
    (h : TranscriptAt env M a t) (rs : Model.Roots) : TranscriptAt env M a { t with roots := rs } :=
  ⟨h.stream_le, h.opening_le, h.sponge, h.proof, h.proof_apart, h.streamOffset, h.openingOffset, h.checked⟩

/-- The level's data from the invariants' values. -/
abbrev lvd (regs : Reg → Word) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (lv rate : Nat)
    (rest : List (ℕ × ℕ)) (s : Model.WhirLocals) (c : E) (al : List E) (rs : List FoldRound)
    (sub : Model.SubspaceRust) : LvD :=
  ⟨LOf regs, cfg, basis, lv, FOf (LOf regs) lv, rate, rest, s, c, al, rs, sub⟩

/-! ## The level's values in memory -/

/-- **`alphas`', the rounds' and `glued`'s buffers end at or below `nb`**, unless they have no capacity. -/
def BufBelow (M : MachineState) (top : Word) (nb : Nat) : Prop :=
  (vecCap M (hA top) = 0#64 ∨ (vecPtr M (hA top)).toNat + 16 * (vecCap M (hA top)).toNat ≤ nb) ∧
    (vecCap M (hR top) = 0#64 ∨ (vecPtr M (hR top)).toNat + 32 * (vecCap M (hR top)).toNat ≤ nb) ∧
    (vecCap M (hG top) = 0#64 ∨ (vecPtr M (hG top)).toNat + 80 * (vecCap M (hG top)).toNat ≤ nb)

/-- **The level's common values after its rounds**: `RdF` at `F` rounds (`alphas` `al`, the rounds `rs`, `WG`), the
    claim's second limb at `sp + 0x138`, the three buffers below `nb`. -/
def LvC (env : Env) (top : Word) (regs : Reg → Word) (cfg : Model.WhirConfigRust) (lv : Nat) (s : Model.WhirLocals)
    (rate : Nat) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound) (nb : Nat)
    (M : MachineState) : Prop :=
  RdF env top regs cfg lv (FOf (LOf regs) lv) s rate rest al rs M ∧ M.getMem (c2Slot top) = (Model.limbs c).2 ∧
    BufBelow M top nb

/-- **The subspace** `sub`, `Subspace::new(mu)`'s, at `sp + 0x140`. -/
def SubF (env : Env) (top : Word) (regs : Reg → Word) (al : List E) (sub : Model.SubspaceRust)
    (M : MachineState) : Prop :=
  Model.SubspaceRust.new (LOf regs - al.length) = some sub ∧
    Subspace.SubspaceAt env M (top + 18446744073709551232#64) sub

/-- **A vector of three words**: capacity `cap`, pointer `ptr`, length `len`, holding `xs` (`El`, `sz`-byte
    elements), live, its buffer at or above `nb` unless it has no capacity. -/
def SV {α : Type} (env : Env) (El : MachineState → Word → List α → Prop) (sz : Nat) (M : MachineState)
    (cap ptr len : Word) (nb : Nat) (xs : List α) : Prop :=
  len.toNat = xs.length ∧ xs.length ≤ cap.toNat ∧ cap.toNat < 2 ^ 63 ∧ El M ptr xs ∧
    env.Live M ptr (sz * xs.length) ∧ (cap.toNat = 0 ∨ nb ≤ ptr.toNat)

/-- **`high`**, `next_scalars(F)`'s, its pointer at `sp + 0xa0`, its length at `sp + 0x98`. -/
def HighF (M : MachineState) (top : Word) (high : List E) : Prop :=
  (M.getMem (top + 18446744073709551064#64)).toNat = high.length ∧
    EListAt M (M.getMem (top + 18446744073709551072#64)) (high.map Model.limbs)

/-- **The OOD point and value**: the point's capacity, pointer and length at `sp + 0x38`, `0x50`, `0x58`, the
    value's limbs at `sp + 0x48`, `0x40`. -/
def OodF (env : Env) (M : MachineState) (top : Word) (nb : Nat) (op : List E) (ov : E) : Prop :=
  SV env EListAt 16 M (M.getMem (top + 18446744073709550968#64)) (M.getMem (top + 18446744073709550992#64))
      (M.getMem (top + 18446744073709551000#64)) nb
      (op.map Model.limbs) ∧
    M.getMem (top + 18446744073709550984#64) = (Model.limbs ov).1 ∧
    M.getMem (top + 18446744073709550976#64) = (Model.limbs ov).2

/-- **The queries**: capacity, pointer and length at `sp + 0x30`, `0x18`, `0x10`. -/
def QsF (env : Env) (M : MachineState) (top : Word) (nb : Nat) (qs : List (BitVec 64)) : Prop :=
  SV env WordsAt 8 M (M.getMem (top + 18446744073709550960#64)) (M.getMem (top + 18446744073709550936#64))
    (M.getMem (top + 18446744073709550928#64)) nb qs

/-- **The sample `lambda`**, its limbs at `sp + 0x28`, `0x20`. -/
def LamF (M : MachineState) (top : Word) (lam : E) : Prop :=
  M.getMem (top + 18446744073709550952#64) = (Model.limbs lam).1 ∧
    M.getMem (top + 18446744073709550944#64) = (Model.limbs lam).2

/-- **The query weights** `qw`, the vector at `sp + 0x240`. -/
def WtF (env : Env) (M : MachineState) (top : Word) (nb : Nat) (qw : List E) : Prop :=
  SV env EListAt 16 M (M.getMem (top + 18446744073709551488#64)) (M.getMem (top + 18446744073709551496#64))
    (M.getMem (top + 18446744073709551504#64)) nb
    (qw.map Model.limbs)

/-- **The level's values once the queries are opened**: `LvC`, `SubF`, the next root at `sp + 0x1c8`, `HighF`,
    `OodF`, `QsF`, `LamF`, `WtF` at `powers(lambda, q)`. -/
def QV (env : Env) (top : Word) (regs : Reg → Word) (cfg : Model.WhirConfigRust) (lv : Nat) (s : Model.WhirLocals)
    (rate : Nat) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust)
    (nb : Nat) (nr : List (BitVec 8)) (high op : List E) (ov : E) (qs : List (BitVec 64)) (lam : E)
    (M : MachineState) : Prop :=
  LvC env top regs cfg lv s rate rest c al rs nb M ∧ SubF env top regs al sub M ∧
    DigestAt M (top + 18446744073709551368#64) nr ∧
    HighF M top high ∧ OodF env M top nb op ov ∧ QsF env M top nb qs ∧ LamF M top lam ∧
    WtF env M top nb (qwOf lam qs)

/-- **The words at or above `top` kept** from `X0` to `X` (the transcript, the root, the caller's frames). -/
def HiKept (top : Word) (X0 X : MachineState) : Prop :=
  ∀ a : Word, top.toNat ≤ a.toNat → X.getMem a = X0.getMem a

/-! ## The joins -/

/-- The level `sp + 0xf0`, the last level's index `sp + 0xd8`. -/
abbrev lvSlot (top : Word) : Word := top + 18446744073709551152#64
abbrev lastSlot (top : Word) : Word := top + 18446744073709551128#64

/-- The slot `sp + 0x1e8`: its tag (or capacity), pointer and length. -/
abbrev slTag (top : Word) : Word := top + 18446744073709551400#64
abbrev slPtr (top : Word) : Word := top + 18446744073709551408#64
abbrev slLen (top : Word) : Word := top + 18446744073709551416#64

/-- **A non-final level after `Subspace::new`, with values** (step 260): `BInvB` with `midK` left, the level not
    the last; `LvC` at `NEXT`'s bound; `SubF`; the claim's first limb in `x25`; the block length in `x8` (step 255);
    the run `mTail`'s. -/
def BMF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  (BInvB env ret top regs m fp N0 lv (midK regs m lv) R M ∧ M.getMem (lvSlot top) ≠ M.getMem (lastSlot top)) ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust),
    LvC env top regs cfg lv s rate rest c al rs (env.next M).toNat M ∧ SubF env top regs al sub M ∧
    R .x25 = (Model.limbs c).1 ∧ R .x8 = (lvd regs cfg basis lv rate rest s c al rs sub).blockLength ∧
    RunAt env M (regs .x10) G (mTail (lvd regs cfg basis lv rate rest s c al rs sub))

/-- **The final level after `Subspace::new`, with values** (step 649): `BInvB` with `finK` left, the level the
    last; `LvC`; `SubF`; the claim's first limb in `x25`; the block length in `x8`; the run `fTail`'s. -/
def BFF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  (BInvB env ret top regs m fp N0 lv (finK regs m lv) R M ∧ M.getMem (lvSlot top) = M.getMem (lastSlot top)) ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust),
    LvC env top regs cfg lv s rate rest c al rs (env.next M).toNat M ∧ SubF env top regs al sub M ∧
    R .x25 = (Model.limbs c).1 ∧ R .x8 = (lvd regs cfg basis lv rate rest s c al rs sub).blockLength ∧
    RunAt env M (regs .x10) G (fTail (lvd regs cfg basis lv rate rest s c al rs sub))

/-- **After `next_scalars(F)` with values** (step 285): `N3B` and `ns3_okB`'s side facts (`mu` at `sp + 0x120`, the
    leaf words in `x9`, the rounds' length `F`); `LvC`, `SubF`, `x25`; the next root at `sp + 0x1c8`; the block
    length in `x8`; on `Err` (the slot's tag) the run fails and the payload is not `Ok`'s niche, else the slot holds
    `high` and the run is `mH`'s. -/
def N3F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  (N3B env ret top regs m fp N0 lv R M ∧ (M.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
    (R .x9).toNat = VerifyWhirB.leafN lv (FOf (LOf regs) lv) ∧
    (vecLen M (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv) ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (nb : Nat) (nr : List (BitVec 8)),
    LvC env top regs cfg lv s rate rest c al rs nb M ∧ SubF env top regs al sub M ∧ R .x25 = (Model.limbs c).1 ∧
    DigestAt M (top + 18446744073709551368#64) nr ∧
    R .x8 = (lvd regs cfg basis lv rate rest s c al rs sub).blockLength ∧
    (M.getMem (slTag top) = 18446744073709551615#64 → G = none ∧ ErrPay M (slTag top)) ∧
    (M.getMem (slTag top) ≠ 18446744073709551615#64 → ∃ high : List E,
      (M.getMem (slLen top)).toNat = high.length ∧ EListAt M (M.getMem (slPtr top)) (high.map Model.limbs) ∧
      RunAt env M (regs .x10) G (mH (lvd regs cfg basis lv rate rest s c al rs sub) nr high))

/-- **After `merkle` with values** (step 352): `N8B` and `mk_okB`'s side facts (`mu`, the rounds' length); `LvC`,
    `SubF`, `x25`, the next root, `HighF`, `OodF`; the queries' pointer `x20` and length `x23`, their capacity at
    `sp + 0x30`; `LamF`; `WtF`; on `Err` the run fails and the payload is not `Ok`'s niche, else the slot holds the
    rows and the run is `mW`'s. -/
def N8F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  (N8B env ret top regs m fp N0 lv R M ∧ (M.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
    (vecLen M (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv) ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (nb : Nat) (nr : List (BitVec 8)) (high op : List E) (ov : E)
      (qs : List (BitVec 64)) (lam : E),
    LvC env top regs cfg lv s rate rest c al rs nb M ∧ SubF env top regs al sub M ∧ R .x25 = (Model.limbs c).1 ∧
    DigestAt M (top + 18446744073709551368#64) nr ∧ HighF M top high ∧ OodF env M top nb op ov ∧
    SV env WordsAt 8 M (M.getMem (top + 18446744073709550960#64)) (R .x20) (R .x23) nb qs ∧ LamF M top lam ∧
    WtF env M top nb (qwOf lam qs) ∧
    (M.getMem (slTag top) = 18446744073709551615#64 → G = none ∧ ErrPay M (slTag top)) ∧
    (M.getMem (slTag top) ≠ 18446744073709551615#64 → ∃ words : List (List (BitVec 64)),
      (M.getMem (slLen top)).toNat = words.length ∧ ArrayAt 16 Merkle.SliceWordsAt M (M.getMem (slPtr top)) words ∧
      RunAt env M (regs .x10) G (mW (lvd regs cfg basis lv rate rest s c al rs sub) nr high op ov qs lam words))

/-- The batched value of the first `j` queries. -/
abbrev bOf (regs : Reg → Word) (lv : Nat) (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust)
    (high : List E) (qs : List (BitVec 64)) (lam : E) (words : List (List (BitVec 64))) (j : Nat) : Option E :=
  (((qs.zip words).zip (qwOf lam qs)).take j).foldlM
    (Model.batchedStep sub (LOf regs - al.length) (Model.lanesOfRust lv) rs high) 0

/-- **The query loop's head with values** (step 374), query `j` of the rows `(wp, nw)`: `QHB`; `QV`; the claim's
    first limb in `x25`; the rows `words` at `wp`; the run `mW`'s; the first `j` queries batched to `b`, in
    `x13`/`x21`. -/
def QHF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv j nw : Nat)
    (wp : Word) (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E)
    (R : Reg → Word) (M : MachineState) : Prop :=
  QHB env ret top regs m fp N0 lv j nw wp R M ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (nb : Nat) (nr : List (BitVec 8)) (high op : List E) (ov : E)
      (qs : List (BitVec 64)) (lam : E) (words : List (List (BitVec 64))) (b : E),
    QV env top regs cfg lv s rate rest c al rs sub nb nr high op ov qs lam M ∧ R .x25 = (Model.limbs c).1 ∧
    nw = words.length ∧ ArrayAt 16 Merkle.SliceWordsAt M wp words ∧
    RunAt env M (regs .x10) G (mW (lvd regs cfg basis lv rate rest s c al rs sub) nr high op ov qs lam words) ∧
    bOf regs lv al rs sub high qs lam words j = some b ∧ R .x13 = (Model.limbs b).1 ∧ R .x21 = (Model.limbs b).2

/-- The query's point `x`, its subspace element `what`, and its correction `novel_eval(high, what) * what[mu]`. -/
abbrev whatOf (sub : Model.SubspaceRust) (qs : List (BitVec 64)) (j : Nat) : List K :=
  sub.at (BF64.ofBitVec (qs.getD j 0))

/-- **Query `j` after its correction, with values** (steps 418 and 432), its iteration from `X0`: `A3B`; at `X0`
    `QV`, the rows, the run and the first `j` queries batched to `b`; the words at or above `top` kept since `X0`;
    at `M`: `b`'s limbs at `sp + 0x128`, `0x118`, the claim's first limb in `x24`, the query's word in `x21`, its
    weight's limbs at `sp + 0x110`, `0x108`; `novel_eval(high, what)` is `nev`, the correction's limbs at
    `sp + 0xe8` and in `x8`. -/
def A3F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv j nw : Nat)
    (wp : Word) (X0 : MachineState) (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust)
    (basis : List E → Option E) (R : Reg → Word) (M : MachineState) : Prop :=
  A3B env ret top regs m fp N0 lv j nw wp X0 R M ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (nb : Nat) (nr : List (BitVec 8)) (high op : List E) (ov : E)
      (qs : List (BitVec 64)) (lam : E) (words : List (List (BitVec 64))) (b nev : E),
    (QV env top regs cfg lv s rate rest c al rs sub nb nr high op ov qs lam X0 ∧
      nw = words.length ∧ ArrayAt 16 Merkle.SliceWordsAt X0 wp words ∧
      RunAt env X0 (regs .x10) G (mW (lvd regs cfg basis lv rate rest s c al rs sub) nr high op ov qs lam words) ∧
      bOf regs lv al rs sub high qs lam words j = some b ∧ HiKept top X0 M) ∧
    M.getMem (top + 18446744073709551208#64) = (Model.limbs b).1 ∧
    M.getMem (top + 18446744073709551192#64) = (Model.limbs b).2 ∧
    R .x24 = (Model.limbs c).1 ∧ R .x21 = qs.getD j 0 ∧
    M.getMem (top + 18446744073709551184#64) = (Model.limbs ((qwOf lam qs).getD j 0)).1 ∧
    M.getMem (top + 18446744073709551176#64) = (Model.limbs ((qwOf lam qs).getD j 0)).2 ∧
    Model.novelEvalRust high (whatOf sub qs j) = some nev ∧
    M.getMem (top + 18446744073709551144#64) =
      (Model.limbs (Model.mulKE nev ((whatOf sub qs j).getD (LOf regs - al.length) 0))).1 ∧
    R .x8 = (Model.limbs (Model.mulKE nev ((whatOf sub qs j).getD (LOf regs - al.length) 0))).2

/-- **Past the query loop with values** (step 518): `QEB`; `LvC`, `x25`, the next root, `OodF`, `QsF`, `LamF`,
    `WtF`; the batched value `b` in `x13`/`x21`; the run `mE`'s at `b`. -/
def QEF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  QEB env ret top regs m fp N0 lv R M ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (nb : Nat) (nr : List (BitVec 8)) (op : List E) (ov : E)
      (qs : List (BitVec 64)) (lam b : E),
    LvC env top regs cfg lv s rate rest c al rs nb M ∧ R .x25 = (Model.limbs c).1 ∧
    DigestAt M (top + 18446744073709551368#64) nr ∧
    OodF env M top nb op ov ∧ QsF env M top nb qs ∧ LamF M top lam ∧ WtF env M top nb (qwOf lam qs) ∧
    R .x13 = (Model.limbs b).1 ∧ R .x21 = (Model.limbs b).2 ∧
    RunAt env M (regs .x10) G (mE (lvd regs cfg basis lv rate rest s c al rs sub) nr op ov qs lam b)

/-! ## Open callee obligations -/

/-- **A callee obligation, discharged in `Pay`**: where `read_ood` returns `Err`, its payload is not
    `Result<(), VerifierError>`'s `Ok` niche. -/
def RoPay (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, Holds env p i need (Rv64mc.Spec.Whir.Transcript.TPre env Layouts.ResultVecEE.byteSize t)
    (fun regs _ _ m' => ErrPay m' (regs .x10)) (Rv64mc.Spec.Whir.Transcript.TOut Layouts.ResultVecEE.byteSize)

/-- **A callee obligation, discharged in `Pay`**: `Transcript::merkle`'s `Err` payload is not `Ok`'s niche. -/
def MkPay (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t root qs, Holds env p i need (Merkle.PreAlN env t root qs) (fun regs _ _ m' => ErrPay m' (regs .x10))
    Merkle.Out

end Rv64mc.Proof.Whir.VerifyWhirW
