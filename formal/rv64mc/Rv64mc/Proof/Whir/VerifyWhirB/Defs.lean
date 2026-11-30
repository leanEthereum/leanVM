/-
  Rv64mc.Proof.Whir.VerifyWhirB.Defs

  What the no-abort contract of `verify_whir::<verify_stacked_opening::{closure#1}>` (function 74) adds to the total
  one (`VerifyWhirT.Defs`), before its parts: the heap budget in closed form, the glued claims' invariant
  `GluedEvaluate` asks of each claim, and the transcript's tag and stream carried through the level loop.

  **The budget.** Under the bump allocator nothing is freed, so the heap the function uses is the sum of its calls'
  budgets (`whir.rs` `verify_whir`, per level): a level's rounds (`roundsN`: the rounds' block, per round
  `next_scalars(4)` and one push into `alphas`), then at a non-final level (`midN`) `Subspace::new(mu)`,
  `next_scalars(2)` and `(fold)`, `read_ood(mu)`, `sample_queries`, `powers`, `merkle`, per query `Subspace::at`,
  `novel_eval` and `lanes_of` (`queryN`), two pushes into `glued`, and `induced_weight`'s budget at `(mu, q)` held back
  for the `Queries` claim's evaluation at the end; at the final level (`finN`) `Subspace::new(mu)`,
  `next_scalars(2^mu + fold)`, the queries as above, `sumcheck(mu)`, `vec![None; mu]`, the two `concat`s of `log_n`,
  `evaluate_basis` and `multilinear_eval`. `levelsN` sums them over `derive_config`'s ladder
  (`DeriveConfigW.foldsOf`, the queries' counts `qs`); `vwN` adds `derive_config`'s own. Each term is the callee's
  stated budget at the arguments the Rust source passes (the `_eq` lemmas check the closed forms against the budget
  definitions; which register holds which argument at each call is the parts' to check). A `grow_one` is bounded at
  capacity at most `2 len + 8` (`gaN`, `ggN`, `grow_le`).

  **The glued claims.** `GOk` per claim (`GluedClaim`, 80 bytes: the weight at `0`, `fold_start` at `72`): its
  `fold_start` at most the alphas drawn (`A`); an `Ood` claim's point (`+ 16`, `+ 24`) of `log_n - fold_start`
  elements, what `eq_eval` asserts; a `Queries` claim's two slices `PlacedS` and its `message_log` (`+ 48`)
  `log_n - fold_start`. With `point.len() = log_n` (`alphas ++ tail`) it gives `GluedWeightEvaluateB.PreB` at
  `point[fold_start..]` but for its `Fits`, which `gSum` (the claims' `gwBudget`s) accounts; it says more than that
  precondition (`GOk`'s docstring). `GluedB` is `GluedT` and
  `GOk` of every claim; it is kept by a push (`gluedB_push`), a grow (`gluedB_grown`) and any memory agreeing on the
  claims (`gOk_of_words`).

  **The tag and the stream.** `BaseB` adds to `VerifyWhirT.BaseM` the ground tag `none` and the heap left after
  `NEXT`; the stream's `Placed` at any part's memory is the entry's, through `BaseM` (`sp_base`).

  ## Main definitions

  * `nsN`, `snN`, `roN`, `sqN`, `pwN`, `mkN`, `saN`, `neN`, `loN`, `gaN`, `ggN`, `scN`, `feoN`, `catN`, `ebN`,
    `mleN`, `roundsN`, `queryN`, `midN`, `finN`, `leafN`, `levelsN`, `vwN`
  * `GOk`, `GluedB`, `gwN`, `gSum`, `BaseB`

  ## Main results

  * `nsN_eq`, `snN_eq`, `roN_eq`, `sqN_eq`, `pwN_eq`, `mkN_eq`, `saN_eq`, `neN_eq`, `loN_eq`, `scN_eq`, `feoN_eq`,
    `catN_eq`, `ebN_eq`, `mleN_eq`, `grow_le`
  * `gOk_of_words`, `gluedB_push`, `gluedB_grown`, `gwBudget_eq`, `gwN_of_words`, `gSum_congr`, `sp_base`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidJ
import Rv64mc.Proof.Whir.GluedWeightEvaluateB
import Rv64mc.Proof.Whir.EvaluateBasisB
import Rv64mc.Proof.Whir.LanesOfB
import Rv64mc.Proof.Whir.ReadOodB
import Rv64mc.Proof.Whir.SubspaceNewB
import Rv64mc.Proof.Whir.SubspaceAtB
import Rv64mc.Proof.Whir.NovelEvalB
import Rv64mc.Proof.Whir.SampleQueriesB
import Rv64mc.Proof.Whir.DeriveConfigB
import Rv64mc.Proof.Transcript.NextScalarsB
import Rv64mc.Proof.Transcript.MerkleB
import Rv64mc.Proof.Transcript.SumcheckB.Parts
import Rv64mc.Proof.Field.PowersB
import Rv64mc.Proof.Runtime.FromElemOptB
import Rv64mc.Proof.Runtime.ConcatSliceEB
import Rv64mc.Proof.Runtime.GrowOneB
import Rv64mc.Proof.Multilinear.MultilinearEvalEB

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Whir.InducedWeightB (PlacedS)
open Rv64mc.Proof.Whir.VerifyWhirT (GElemT GluedT BaseM PreT gluedT_push gluedT_grown)

/-! ## The heap budget -/

/-- `next_scalars(k)`. -/
def nsN (k : Nat) : Nat := 71 + (48 * k + 151) * k

/-- `Subspace::new(mu)`: `subspace_roots`' and the subspace's. -/
def snN (mu : Nat) : Nat := 32 * mu + 101 + 100 * ((mu + 1) * (mu + 1)) + 32 * (mu + 1) + 78

/-- `read_ood(mu)`. -/
def roN (mu : Nat) : Nat := 64 * mu + 160

/-- `sample_queries` of `q` queries. -/
def sqN (q : Nat) : Nat := 8 * q + 7

/-- `powers(lambda, q)`. -/
def pwN (q : Nat) : Nat := 16 * q + 7

/-- `merkle` of `q` queries and `W` leaf words. -/
def mkN (q W : Nat) : Nat := q * (32 * W + 32) + 16 * q + 7

/-- `Subspace::at` on a subspace of `mu + 1` roots. -/
def saN (mu : Nat) : Nat := 8 * (mu + 1) + 7

/-- `novel_eval` of `c` coefficients at `w` values. -/
def neN (c w : Nat) : Nat := 400 * c + 160 * w + 16

/-- `lanes_of` of a row of `W` words (`LanesOfB.loBudget`). -/
def loN (W : Nat) : Nat := 64 * W + 142

/-- One push into `alphas` (`E`, 16 bytes): `grow_one` at capacity at most `2 log_n + 8`. -/
def gaN (L : Nat) : Nat := (6 * L + 33) * 16 + 7

/-- One push into `glued` (80 bytes): `grow_one` at capacity at most `2 * 12 + 8`, at most twelve claims. -/
def ggN : Nat := 8407

/-- `sumcheck(mu)` of degree `3`. -/
def scN (mu : Nat) : Nat := 16 * mu + 7 + mu * Transcript.SumcheckB.srpS 3

/-- `vec![None; mu]`. -/
def feoN (mu : Nat) : Nat := 96 * mu + 224

/-- `concat` of two slices, `L` elements in all. -/
def catN (L : Nat) : Nat := 16 * L + 7 + 2 * Runtime.ConcatSliceEB.csQ L 2

/-- `evaluate_basis` of `n` claims at a point of `L`. -/
def ebN (n L : Nat) : Nat := 64 * n + 142 + n * StackClaimsOkB.wBudget L

/-- `multilinear_eval` of `2^mu` values at a point of `mu`. -/
def mleN (mu : Nat) : Nat := 64 * 2 ^ mu + 160 + Field.ScaledNewB.scaledBudget * mu

/-- A level's rounds: the rounds' block (none at `F = 0`), per round `next_scalars(4)` and a push into `alphas`. -/
def roundsN (L F : Nat) : Nat := (if F = 0 then 0 else 32 * F + 7) + F * (nsN 4 + gaN L)

/-- One query's: `Subspace::at`, `novel_eval` of `c` coefficients at `mu + 1` values, `lanes_of`. -/
def queryN (mu c W : Nat) : Nat := saN mu + neN c (mu + 1) + loN W

/-- **A non-final level's heap**, `F` folds, `mu` variables left, `q` queries, `W` leaf words; `induced_weight`'s at
    `(mu, q)` held back for the `Queries` claim's evaluation. -/
def midN (L F mu q W : Nat) : Nat :=
  roundsN L F + snN mu + nsN 2 + nsN F + roN mu + sqN q + pwN q + mkN q W + q * queryN mu F W + 2 * ggN +
    GluedWeightEvaluateB.iwN mu q

/-- **The final level's heap**, `n` claims for `evaluate_basis`. -/
def finN (L F mu q W n : Nat) : Nat :=
  roundsN L F + snN mu + nsN (2 ^ mu + F) + sqN q + mkN q W + q * queryN mu (2 ^ mu + F) W + scN mu + feoN mu +
    2 * catN L + ebN n L + mleN mu

/-- The leaf words at level `lv` of `F` folds: one per lane at level `0`, two deeper. -/
def leafN (lv F : Nat) : Nat := if lv = 0 then 2 ^ F else 2 ^ (F + 1)

/-- **The levels' heap** from level `lv`, `a` alphas drawn, the folds and the queries' counts left. -/
def levelsN (L n : Nat) : Nat → Nat → List Nat → List Nat → Nat
  | lv, a, [F], q :: _ => finN L F (L - (a + F)) q (leafN lv F) n
  | lv, a, F :: F' :: fs, q :: qs =>
      midN L F (L - (a + F)) q (leafN lv F) + levelsN L n (lv + 1) (a + F) (F' :: fs) qs
  | _, _, _, _ => 0

/-- **`verify_whir`'s heap**: `derive_config`'s and the ladder's (`log_n = L`, queries' counts `qs`, `n` claims). -/
def vwN (L n : Nat) (qs : List Nat) : Nat := DeriveConfigB.dcBudget + levelsN L n 0 0 (DeriveConfigW.foldsOf L) qs

theorem nsN_eq {R : Reg → Word} {M : MachineState} {k : Nat} (h : (R .x12).toNat = k) :
    Transcript.NextScalarsB.nsBudget R M = nsN k := by
  unfold Transcript.NextScalarsB.nsBudget nsN; rw [h]

theorem snN_eq {R : Reg → Word} {M : MachineState} {mu : Nat} (h : (R .x11).toNat = mu) :
    SubspaceNewB.snBudget R M = snN mu := by
  unfold SubspaceNewB.snBudget SubspaceRootsB.srBudget SubspaceRootsB.srTotal SubspaceRootsB.srA snN; rw [h]

theorem roN_eq {R : Reg → Word} {M : MachineState} {mu : Nat} (h : (R .x12).toNat = mu) :
    ReadOodB.roBudget R M = roN mu := by
  unfold ReadOodB.roBudget roN; rw [h]

theorem sqN_eq {R : Reg → Word} {M : MachineState} {q : Nat} (h : (R .x13).toNat = q) :
    SampleQueriesB.sqBudget R M = sqN q := by
  unfold SampleQueriesB.sqBudget sqN; rw [h]

theorem pwN_eq {R : Reg → Word} {M : MachineState} {q : Nat} (h : (R .x13).toNat = q) :
    Field.PowersB.powBudget R M = pwN q := by
  unfold Field.PowersB.powBudget pwN; rw [h]

theorem mkN_eq {R : Reg → Word} {M : MachineState} {q W : Nat} (hq : (R .x15).toNat = q) (hw : (R .x16).toNat = W) :
    Transcript.MerkleB.merkleBudget R M = mkN q W := by
  unfold Transcript.MerkleB.merkleBudget mkN; rw [hq, hw]

theorem saN_eq {R : Reg → Word} {M : MachineState} {mu : Nat} (h : (M.getMem (R .x11 + 16#64)).toNat = mu + 1) :
    SubspaceAtB.saBudget R M = saN mu := by
  unfold SubspaceAtB.saBudget saN; rw [h]

theorem neN_eq {R : Reg → Word} {M : MachineState} {c w : Nat} (hc : (R .x11).toNat = c) (hw : (R .x13).toNat = w) :
    NovelEvalB.neBudget R M = neN c w := by
  unfold NovelEvalB.neBudget neN; rw [hc, hw]

theorem loN_eq {R : Reg → Word} {M : MachineState} {W : Nat} (h : (R .x13).toNat = W) :
    LanesOfB.loBudget R M = loN W := by
  unfold LanesOfB.loBudget loN; rw [h]

theorem scN_eq {R : Reg → Word} {M : MachineState} {mu : Nat} (h : (R .x16).toNat = mu) (h3 : (R .x14).toNat = 3) :
    Transcript.SumcheckB.scBudget R M = scN mu := by
  unfold Transcript.SumcheckB.scBudget scN; rw [h, h3]

theorem feoN_eq {R : Reg → Word} {M : MachineState} {mu : Nat} (h : (R .x12).toNat = mu) :
    Runtime.FromElemOptB.feoBudget R M = feoN mu := by
  unfold Runtime.FromElemOptB.feoBudget feoN; rw [h]

theorem catN_eq {R : Reg → Word} {M : MachineState} {L : Nat} (h2 : (R .x12).toNat = 2)
    (hL : Runtime.ConcatSliceET.lenSum M (R .x11) 2 = L) : Runtime.ConcatSliceEB.csBudget R M = catN L := by
  unfold Runtime.ConcatSliceEB.csBudget catN; rw [h2, hL]

theorem ebN_eq {R : Reg → Word} {M : MachineState} {n L : Nat} (hn : (M.getMem (R .x10 + 8#64)).toNat = n)
    (hL : (R .x12).toNat = L) : EvaluateBasisB.ebBudget R M = ebN n L := by
  unfold EvaluateBasisB.ebBudget ebN; rw [hn, hL]

theorem mleN_eq {R : Reg → Word} {M : MachineState} {mu : Nat} (hN : (R .x12).toNat = 2 ^ mu)
    (h : (R .x14).toNat = mu) : Multilinear.MultilinearEvalEB.mleBudget R M = mleN mu := by
  unfold Multilinear.MultilinearEvalEB.mleBudget mleN; rw [hN, h]

/-- **A `grow_one` within its bound**: at capacity at most `2 L + 8`, an `E` vector's within `gaN L`; at capacity at
    most `24`, a glued claims' within `ggN`. -/
theorem grow_le {R : Reg → Word} {M : MachineState} {L : Nat} :
    ((M.getMem (rvCapAt (R .x10))).toNat ≤ 2 * L + 8 → Runtime.GrowOneB.growOneBudget 16 R M ≤ gaN L) ∧
      ((M.getMem (rvCapAt (R .x10))).toNat ≤ 24 → Runtime.GrowOneB.growOneBudget 80 R M ≤ ggN) := by
  unfold Runtime.GrowOneB.growOneBudget gaN ggN
  constructor <;> intro h <;> omega

/-! ## The glued claims -/

/-- **A glued claim fits the terminal point** of `L` coordinates, `A` alphas drawn: its `fold_start` at most `A`; an
    `Ood` claim's point of `L - fold_start` elements; a `Queries` claim's slices `PlacedS`, its `message_log`
    `L - fold_start`. Two of these go beyond `GluedWeightEvaluateB.PreB`: `fold_start ≤ A`, for the slice
    `point[fold_start..]` itself, and the `Queries` claim's `message_log + fold_start = L`, for `iwN`'s bound in
    `gSum` (and `induced_weight`'s dimension check). -/
def GOk (env : Env) (M : MachineState) (L A : Nat) (g : Word) : Prop :=
  (M.getMem (g + 72#64)).toNat ≤ A ∧
    (M.getMem g = 18446744073709551615#64 → (M.getMem (g + 24#64)).toNat + (M.getMem (g + 72#64)).toNat = L) ∧
    (M.getMem g ≠ 18446744073709551615#64 →
      PlacedS env M (M.getMem (g + 8#64)) (M.getMem (g + 16#64)) 8 ∧
        PlacedS env M (M.getMem (g + 32#64)) (M.getMem (g + 40#64)) 16 ∧
        (M.getMem (g + 48#64)).toNat + (M.getMem (g + 72#64)).toNat = L)

/-- **The glued claims' vector at `h`**: `GluedT`, every claim `GOk`. -/
def GluedB (env : Env) (M : MachineState) (top h : Word) (L A : Nat) : Prop :=
  GluedT env M top h ∧ ∀ k, k < (vecLen M h).toNat → GOk env M L A (vecPtr M h + BitVec.ofNat 64 (80 * k))

/-- **A glued claim's `GOk` at `g'` in `X`** from its words at `g` in `M`, `NEXT` no lower, more alphas drawn. -/
theorem gOk_of_words {env : Env} {M X : MachineState} {L A A' : Nat} {g g' : Word} (h : GOk env M L A g)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hA : A ≤ A')
    (hk : ∀ c : Nat, c ≤ 72 → c % 8 = 0 → X.getMem (g' + BitVec.ofNat 64 c) = M.getMem (g + BitVec.ofNat 64 c)) :
    GOk env X L A' g' := by
  have k0 : X.getMem g' = M.getMem g := by simpa using hk 0 (by omega) (by omega)
  have e8 : X.getMem (g' + 8#64) = M.getMem (g + 8#64) := hk 8 (by omega) (by omega)
  have e16 : X.getMem (g' + 16#64) = M.getMem (g + 16#64) := hk 16 (by omega) (by omega)
  have e24 : X.getMem (g' + 24#64) = M.getMem (g + 24#64) := hk 24 (by omega) (by omega)
  have e32 : X.getMem (g' + 32#64) = M.getMem (g + 32#64) := hk 32 (by omega) (by omega)
  have e40 : X.getMem (g' + 40#64) = M.getMem (g + 40#64) := hk 40 (by omega) (by omega)
  have e48 : X.getMem (g' + 48#64) = M.getMem (g + 48#64) := hk 48 (by omega) (by omega)
  have e72 : X.getMem (g' + 72#64) = M.getMem (g + 72#64) := hk 72 (by omega) (by omega)
  have pm : ∀ {a n : Word} {w : Nat}, PlacedS env M a n w → PlacedS env X a n w := fun hp =>
    hp.imp id fun hp => hp.imp (fun h => by omega) id
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [e72]; omega, fun e => ?_, fun e => ?_⟩
  · rw [k0] at e; rw [e24, e72]; exact h2 e
  · rw [k0] at e
    obtain ⟨p1, p2, p3⟩ := h3 e
    rw [e8, e16, e32, e40, e48, e72]
    exact ⟨pm p1, pm p2, p3⟩

/-- **A glued claim pushed** (`gluedT_push`'s hypotheses), the new claim `GOk`, more alphas drawn: `GluedB`. -/
theorem gluedB_push {env : Env} {M X : MachineState} {top h : Word} {L A A' : Nat} (hg : GluedB env M top h L A)
    (hlt : (vecLen M h).toNat < (vecCap M h).toNat) (hc : X.getMem h = M.getMem h)
    (hp : X.getMem (h + 8#64) = M.getMem (h + 8#64)) (hl : (vecLen X h).toNat = (vecLen M h).toNat + 1)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, (vecPtr M h).toNat ≤ b.toNat → b.toNat < (vecPtr M h).toNat + 80 * (vecLen M h).toNat →
      X.getMem b = M.getMem b)
    (hnew : GElemT env X top (vecPtr M h + BitVec.ofNat 64 (80 * (vecLen M h).toNat)))
    (hok : GOk env X L A' (vecPtr M h + BitVec.ofNat 64 (80 * (vecLen M h).toNat))) (hA : A ≤ A') :
    GluedB env X top h L A' := by
  refine ⟨gluedT_push hg.1 hlt hc hp hl hn hk hnew, fun k hk' => ?_⟩
  have kP : vecPtr X h = vecPtr M h := by rw [vecPtr_eq, vecPtr_eq]; exact hp
  rw [hl] at hk'
  rw [kP]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
  · obtain ⟨⟨-, ⟨-, -, hb, -⟩, -⟩, -⟩ := hg.1
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
    rcases hb with hb | ⟨-, hb, -⟩
    · omega
    unfold Env.Live at hb
    have hlay := env.layout
    have hnx := env.heapEnd.isLt
    have hle := Nat.mul_le_mul_left 80 hlt.le
    have e : (vecPtr M h + BitVec.ofNat 64 (80 * k)).toNat = (vecPtr M h).toNat + 80 * k :=
      toNat_add_ofNat (by omega)
    refine gOk_of_words (hg.2 k hk') hn hA fun c hc _ => hk _ ?_ ?_
    · rw [toNat_add_ofNat (by omega), e]; omega
    · rw [toNat_add_ofNat (by omega), e]; omega
  · exact hok

/-- **The glued claims across a grow** of their buffer (`gluedT_grown`'s hypotheses): `GluedB`. -/
theorem gluedB_grown {env : Env} {M M' : MachineState} {top h : Word} {need L A : Nat}
    (hg : GluedB env M top h L A) (hG : Grown env M M' h need 80) (hR : RawVecT env M' h 80)
    (hl : M'.getMem (h + 16#64) = M.getMem (h + 16#64)) (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hnx : (env.next M').toNat ≤ env.heapEnd.toNat) (hcap : (vecCap M h).toNat ≤ (vecCap M' h).toNat) :
    GluedB env M' top h L A := by
  refine ⟨gluedT_grown hg.1 hG hR hl hn hnx hcap, fun k hk => ?_⟩
  obtain ⟨⟨⟨-, ⟨-, -, hb, -⟩, hlc⟩, -⟩, he⟩ := hg
  obtain ⟨-, -, hb', -⟩ := id hR
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb hb'
  obtain ⟨-, -, hby⟩ := hG
  change ∀ k, k < (vecCap M h).toNat * 80 →
    M'.getByte (vecPtr M' h + BitVec.ofNat 64 k) = M.getByte (vecPtr M h + BitVec.ofNat 64 k) at hby
  have kL : vecLen M' h = vecLen M h := hl
  rw [kL] at hk
  have hlay := env.layout
  have hkc : k < (vecCap M h).toNat := by omega
  rcases hb with hb | ⟨-, hb, ha⟩
  · omega
  rcases hb' with hb' | ⟨h0', hb', ha'⟩
  · omega
  unfold Env.Live at hb hb'
  have hw' := (BufT.inWin (.inr ⟨h0', hb', ha'⟩) hnx).resolve_left (by
    intro h0; rcases Nat.mul_eq_zero.1 h0 with h0 | h0 <;> omega)
  unfold InWin at hw'
  have e : (vecPtr M' h + BitVec.ofNat 64 (80 * k)).toNat = (vecPtr M' h).toNat + 80 * k :=
    toNat_add_ofNat (by omega)
  have eo : (vecPtr M h + BitVec.ofNat 64 (80 * k)).toNat = (vecPtr M h).toNat + 80 * k :=
    toNat_add_ofNat (by omega)
  refine gOk_of_words (he k hk) hn (Nat.le_refl _) fun c hc hc8 => ?_
  have e1 : (vecPtr M' h + BitVec.ofNat 64 (80 * k) + BitVec.ofNat 64 c).toNat =
      (vecPtr M' h).toNat + 80 * k + c := by rw [toNat_add_ofNat (by omega), e]
  have e2 : (vecPtr M h + BitVec.ofNat 64 (80 * k) + BitVec.ofNat 64 c).toNat =
      (vecPtr M h).toNat + 80 * k + c := by rw [toNat_add_ofNat (by omega), eo]
  refine Transcript.getMem_of_bytes (by rw [e1]; omega) (by rw [e2]; omega) fun b hb8 => ?_
  have := hby (80 * k + c + b) (by omega)
  rwa [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc, ← BitVec.add_assoc,
    ← BitVec.add_assoc] at this

/-- A glued claim's evaluation budget (`GluedWeightEvaluateB.gwBudget` at the claim). -/
def gwN (M : MachineState) (g : Word) : Nat :=
  if M.getMem g = 18446744073709551615#64 then 0
  else GluedWeightEvaluateB.iwN (M.getMem (g + 48#64)).toNat (M.getMem (g + 16#64)).toNat

/-- **The claims' evaluation budgets**, the first `k` claims of the buffer at `p`. -/
def gSum (M : MachineState) (p : Word) : Nat → Nat
  | 0 => 0
  | k + 1 => gSum M p k + gwN M (p + BitVec.ofNat 64 (80 * k))

theorem gwBudget_eq (R : Reg → Word) (M : MachineState) : GluedWeightEvaluateB.gwBudget R M = gwN M (R .x11) := rfl

/-- `gwN` reads the claim's words at `0`, `16` and `48` only. -/
theorem gwN_of_words {M X : MachineState} {g g' : Word} (h0 : X.getMem g' = M.getMem g)
    (h16 : X.getMem (g' + 16#64) = M.getMem (g + 16#64)) (h48 : X.getMem (g' + 48#64) = M.getMem (g + 48#64)) :
    gwN X g' = gwN M g := by
  unfold gwN; rw [h0, h16, h48]

/-- `gSum` of claims whose budgets agree. -/
theorem gSum_congr {M X : MachineState} {p p' : Word} :
    ∀ {k : Nat}, (∀ j, j < k → gwN X (p' + BitVec.ofNat 64 (80 * j)) = gwN M (p + BitVec.ofNat 64 (80 * j))) →
      gSum X p' k = gSum M p k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [gSum]
    rw [gSum_congr fun j hj => h j (by omega), h k (by omega)]

/-! ## The tag and the stream -/

/-- **What the B parts keep**: `BaseM`, no ground challenge waiting, `k` bytes of heap after `NEXT`. -/
def BaseB (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) (k : Nat) : Prop :=
  BaseM env ret top regs m M ∧ Ground M (regs .x10) false ∧ (env.next M).toNat + k ≤ env.heapEnd.toNat

/-- **The stream `Placed` at any later memory**, from the entry's: `BaseM` keeps the proof's address, the stream's
    two words (the proof is apart from the transcript and the root, the only words besides the frame and the
    allocations written) and `NEXT` no lower. -/
theorem sp_base {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hpre : PreT env regs m) (hre : regs .x2 = top)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hsp : StreamPlaced env m (regs .x10)) : StreamPlaced env M (regs .x10) := by
  obtain ⟨hTr, hO, htr, -, hrw, -, hro, hrT, hrP, -⟩ := hpre
  rw [hre] at hO htr hro
  have hF := hB.1.1
  have hlay := env.layout
  obtain ⟨⟨-, -⟩, ⟨hP1, hP2⟩⟩ := id hO
  have hq := hTr.2.2.2.2.1.lt
  unfold Apart at hrP
  simp only [Layouts.Proof.byteSize] at hP1 hP2 hq hrP
  have kq : ∀ c : Nat, c + 8 ≤ 48 → M.getMem (m.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c) =
      m.getMem (m.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c) := fun c hc =>
    Runtime.ReserveT.getMem_owned hF ⟨hP1, hP2⟩ hnx hlim
      ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩ fun h => by
        rcases h with h | h
        · obtain ⟨⟨hO1, -⟩, -⟩ := hO
          have hA := hTr.2.2.1
          unfold Apart at hA
          unfold InRange at h
          simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at h hA
          rw [toNat_add_ofNat (by omega)] at h; omega
        · unfold InRange at h; rw [toNat_add_ofNat (by omega)] at h; omega
  have k8 : M.getMem (m.getMem (regs .x10 + 328#64) + 8#64) = m.getMem (m.getMem (regs .x10 + 328#64) + 8#64) :=
    kq 8 (by omega)
  have k16 : M.getMem (m.getMem (regs .x10 + 328#64) + 0x10#64) =
      m.getMem (m.getMem (regs .x10 + 328#64) + 0x10#64) := kq 16 (by omega)
  have hn := hF.1
  unfold StreamPlaced Placed at hsp ⊢
  rw [hB.2.2.2, k8, k16]
  exact hsp.imp id fun h => h.imp (fun h => by omega) id

end Rv64mc.Proof.Whir.VerifyWhirB
