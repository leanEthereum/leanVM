/-
  Rv64mc.Proof.Whir.VerifyWhirB.Inv

  What every part of the no-abort proof of `verify_whir::<verify_stacked_opening::{closure#1}>` (function 74) carries
  besides its total invariant (`VerifyWhirT`'s), fixed before the parts, as `VerifyLayerB.Defs` does for
  `keccak::verify_layer`.

  **The entry's facts** (`CtxB`): the stream `Placed`, no ground challenge waiting, the captures' stacked claims fit a
  point of `log_n` (`evaluate_basis`' `StackClaimsOk`), and the heap holding `vwN` at `log_n`, the captures' claim
  count and the queries' counts (`qsOf`, `whir_queries`' table).

  **The budget left** at a level `lv`, `a` alphas drawn before it (`remN`, `levelsN` from the level), split into the
  level's rounds (`roundsN`) and what follows them (`restN`: the rest of the level, `midR` or `finR`, and the later
  levels). A round costs at most `rcN` (`next_scalars(4)`, a push into `alphas`).

  **The sealed extension** (`XB`, irreducible, read and kept by lemmas): `NEXT` with `k` bytes of heap after it and
  the glued claims' evaluation budgets (`gSum`, the final level's `GluedWeight::evaluate` spends them); every
  glued claim `GOk` at `A` alphas; `derive_config`'s folds at `fp` (`FoldsAt`, `foldsOf log_n`), below a mark `N0` at
  most `NEXT` above which `alphas`' and `glued`'s buffers lie (`FreshN`), so that no store of the function and no
  callee writes them. The ground tag is stated beside `XB`, since it is not known between a nonzero grind and the
  sample after it.

  **The level's extension** (`XL`, irreducible): the folds' pointer in the frame (`sp + 0x80`), the levels' count
  (`sp + 0x68`) the folds' count, the rounds' capacity the level's fold, the rounds' buffer above `N0`, `lv` below the
  levels' count, `A0` the folds before `lv`, the last level's index (`sp + 0xd8`), which decides the final level.

  The join invariants: `VInvB` (the level loop's head), `RInvB` (the round loop's head), `AInvB` (after the rounds).

  ## Main definitions

  * `qsOf`, `LOf`, `nOf`, `vwBudget`, `CtxB`, `PreB`, `remN`, `midR`, `finR`, `restN`, `rcN`, `FOf`, `aOf`,
    `FoldsAt`, `FreshN`, `XB`, `XL`, `VInvB`, `RInvB`, `AInvB`

  ## Main results

  * `qs_len`, `vwN_eq`, `midN_eq`, `finN_eq`, `remN_split`, `restN_mid`, `restN_fin`
  * `xb_fitG`, `xb_fit`, `gsum_keep`, `xb_gok`, `xb_folds`, `xb_n0`, `xb_freshA`, `xb_freshG`, `xb_of`, `xb_keep`,
    `folds_frame`, `folds_store`, `buf_frame`, `xb_frame`, `get_slot_hi`, `get_slot_lo`
  * `xl_of`, `xl_get`, `xl_keep`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.Defs
import Rv64mc.Proof.Whir.VerifyWhirT.Level

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Whir.StackClaimsOkB (StackClaimsOk)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirT (VInv RInv AInv)

/-! ## The entry's facts -/

/-- The queries' counts at `log_n = L` and rate `r` (none where `whir_queries` has no row). -/
def qsOf (L r : Nat) : List Nat := (Model.whirQueriesRust L r).getD []

/-- `log_n` (`a1`). -/
abbrev LOf (regs : Reg → Word) : Nat := (regs .x11).toNat

/-- The captures' claim count (the word at `a6 + 8`). -/
abbrev nOf (regs : Reg → Word) (m : MachineState) : Nat := (m.getMem (regs .x16 + 8#64)).toNat

/-- **`verify_whir`'s budget at the entry**: `vwN` at `log_n`, the claim count and the queries' counts. -/
def vwBudget (regs : Reg → Word) (m : MachineState) : Nat :=
  vwN (LOf regs) (nOf regs m) (qsOf (LOf regs) (regs .x12).toNat)

/-- **The entry's facts with no abort**: the stream `Placed`, no ground challenge waiting, the captures' claims fit a
    point of `log_n`, the heap holding `vwBudget`. -/
structure CtxB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop where
  sp : StreamPlaced env m (regs .x10)
  gr : Ground m (regs .x10) false
  sc : StackClaimsOk (LOf regs) (m.getMem (regs .x16)) (nOf regs m) m
  fit : Fits env vwBudget regs m

/-- **The no-abort precondition**: `PreT`, `CtxB`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  VerifyWhirT.PreT env regs m ∧ CtxB env regs m

/-! ## The budget left -/

/-- **The budget left at level `lv`**, `a` alphas drawn before it. -/
def remN (L n lv a : Nat) (qs : List Nat) : Nat := levelsN L n lv a ((foldsOf L).drop lv) (qs.drop lv)

/-- A non-final level's heap after its rounds. -/
def midR (F mu q W : Nat) : Nat :=
  snN mu + nsN 2 + nsN F + roN mu + sqN q + pwN q + mkN q W + q * queryN mu F W + 2 * ggN +
    GluedWeightEvaluateB.iwN mu q

/-- The final level's heap after its rounds. -/
def finR (L F mu q W n : Nat) : Nat :=
  snN mu + nsN (2 ^ mu + F) + sqN q + mkN q W + q * queryN mu (2 ^ mu + F) W + scN mu + feoN mu + 2 * catN L +
    ebN n L + mleN mu

/-- One round's heap: `next_scalars(4)`, a push into `alphas`. -/
def rcN (L : Nat) : Nat := nsN 4 + gaN L

/-- The fold of level `lv`. -/
abbrev FOf (L lv : Nat) : Nat := (foldsOf L).getD lv 0

/-- The alphas drawn before level `lv`. -/
abbrev aOf (L lv : Nat) : Nat := ((foldsOf L).take lv).sum

/-- **What level `lv` spends after its rounds**, and the later levels, `a` alphas drawn before it. -/
def restN (L n lv a : Nat) (qs : List Nat) : Nat :=
  match (foldsOf L).drop lv, qs.drop lv with
  | [F], q :: _ => finR L F (L - (a + F)) q (leafN lv F) n
  | F :: _ :: _, q :: _ => midR F (L - (a + F)) q (leafN lv F) + remN L n (lv + 1) (a + F) qs
  | _, _ => 0

/-- Where `whir_queries` answers, as many queries' counts as folds. -/
theorem qs_len {env : Env} {L r : Nat} {qp ql : Word} (h : DeriveConfigT.QueriesOk env L r qp ql) :
    (qsOf L r).length = (foldsOf L).length := by
  obtain ⟨qs, hq, -, -⟩ := h
  rw [qsOf, hq]
  exact (DeriveConfigW.of_queries hq).2.1

theorem vwN_eq (L n : Nat) (qs : List Nat) : vwN L n qs = DeriveConfigB.dcBudget + remN L n 0 0 qs := rfl

theorem midN_eq (L F mu q W : Nat) : midN L F mu q W = roundsN L F + midR F mu q W := by
  unfold midN midR; simp only [Nat.add_assoc]

theorem finN_eq (L F mu q W n : Nat) : finN L F mu q W n = roundsN L F + finR L F mu q W n := by
  unfold finN finR; simp only [Nat.add_assoc]

/-- **The budget left splits** into the level's rounds and what follows them. -/
theorem remN_split {L n lv a : Nat} {qs : List Nat} (hl : lv < (foldsOf L).length) (hq : lv < qs.length) :
    remN L n lv a qs = roundsN L (FOf L lv) + restN L n lv a qs := by
  unfold remN restN
  rw [List.drop_eq_getElem_cons hl, List.drop_eq_getElem_cons hq,
    show FOf L lv = (foldsOf L)[lv] from by simp [FOf, hl]]
  rcases e : (foldsOf L).drop (lv + 1) with _ | ⟨F', fs⟩
  · simp only [levelsN, finN_eq]
  · simp only [levelsN, midN_eq, Nat.add_assoc]
    rw [remN, e]

/-- What follows a non-final level's rounds. -/
theorem restN_mid {L n lv a : Nat} {qs : List Nat} (hl : lv + 1 < (foldsOf L).length) (hq : lv < qs.length) :
    restN L n lv a qs = midR (FOf L lv) (L - (a + FOf L lv)) (qs.getD lv 0) (leafN lv (FOf L lv)) +
      remN L n (lv + 1) (a + FOf L lv) qs := by
  unfold restN
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hl, List.drop_eq_getElem_cons hq,
    show FOf L lv = (foldsOf L)[lv] from by simp [FOf, show lv < (foldsOf L).length by omega],
    show qs.getD lv 0 = qs[lv] from by simp [hq]]

/-- What follows the final level's rounds. -/
theorem restN_fin {L n lv a : Nat} {qs : List Nat} (hl : lv + 1 = (foldsOf L).length) (hq : lv < qs.length) :
    restN L n lv a qs = finR L (FOf L lv) (L - (a + FOf L lv)) (qs.getD lv 0) (leafN lv (FOf L lv)) n := by
  unfold restN
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hq,
    show FOf L lv = (foldsOf L)[lv] from by simp [FOf, show lv < (foldsOf L).length by omega],
    show qs.getD lv 0 = qs[lv] from by simp [hq], List.drop_eq_nil_of_le (by omega)]

/-! ## The sealed extension -/

/-- **The folds' words at `fp`**: `derive_config`'s ladder of size `L`. -/
def FoldsAt (M : MachineState) (fp : Word) (L : Nat) : Prop :=
  ∀ j, j < (foldsOf L).length → M.getMem (fp + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (FOf L j)

/-- A vector's buffer at or above `N0`, unless it has no capacity. -/
def FreshN (N0 : Nat) (M : MachineState) (h : Word) : Prop :=
  vecCap M h = 0#64 ∨ N0 ≤ (vecPtr M h).toNat

/-- **What every part carries besides its total invariant**, sealed: `k` bytes of heap after `NEXT` besides the
    glued claims' evaluation budgets (`gSum`, held back for the final level's `GluedWeight::evaluate`); every glued
    claim (`sp + 0x198`) `GOk` at `L` coordinates and `A` alphas; the folds at `fp` below `N0`, at most `NEXT`;
    `alphas`' (`sp + 0x180`) and `glued`'s buffers at or above `N0`. -/
@[irreducible] def XB (env : Env) (top : Word) (L : Nat) (fp : Word) (N0 A k : Nat) (M : MachineState) : Prop :=
  (env.next M).toNat + k + gSum M (vecPtr M (top + 18446744073709551320#64))
      (vecLen M (top + 18446744073709551320#64)).toNat ≤ env.heapEnd.toNat ∧
    (∀ j, j < (vecLen M (top + 18446744073709551320#64)).toNat →
      GOk env M L A (vecPtr M (top + 18446744073709551320#64) + BitVec.ofNat 64 (80 * j))) ∧
    FoldsAt M fp L ∧ fp.toNat + 8 * (foldsOf L).length ≤ N0 ∧ N0 ≤ (env.next M).toNat ∧
    FreshN N0 M (top + 18446744073709551296#64) ∧ FreshN N0 M (top + 18446744073709551320#64)

section XB

variable {env : Env} {top fp : Word} {L N0 A k : Nat} {M : MachineState}

theorem xb_fitG (h : XB env top L fp N0 A k M) :
    (env.next M).toNat + k + gSum M (vecPtr M (top + 18446744073709551320#64))
      (vecLen M (top + 18446744073709551320#64)).toNat ≤ env.heapEnd.toNat := by
  unfold XB at h; exact h.1

theorem xb_fit (h : XB env top L fp N0 A k M) : (env.next M).toNat + k ≤ env.heapEnd.toNat := by
  have := xb_fitG h; omega

theorem xb_gok (h : XB env top L fp N0 A k M) :
    ∀ j, j < (vecLen M (top + 18446744073709551320#64)).toNat →
      GOk env M L A (vecPtr M (top + 18446744073709551320#64) + BitVec.ofNat 64 (80 * j)) := by
  unfold XB at h; exact h.2.1

theorem xb_folds (h : XB env top L fp N0 A k M) : FoldsAt M fp L := by
  unfold XB at h; exact h.2.2.1

theorem xb_n0 (h : XB env top L fp N0 A k M) :
    fp.toNat + 8 * (foldsOf L).length ≤ N0 ∧ N0 ≤ (env.next M).toNat := by
  unfold XB at h; exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩

theorem xb_freshA (h : XB env top L fp N0 A k M) : FreshN N0 M (top + 18446744073709551296#64) := by
  unfold XB at h; exact h.2.2.2.2.2.1

theorem xb_freshG (h : XB env top L fp N0 A k M) : FreshN N0 M (top + 18446744073709551320#64) := by
  unfold XB at h; exact h.2.2.2.2.2.2

theorem xb_of (h1 : (env.next M).toNat + k + gSum M (vecPtr M (top + 18446744073709551320#64))
      (vecLen M (top + 18446744073709551320#64)).toNat ≤ env.heapEnd.toNat)
    (h2 : ∀ j, j < (vecLen M (top + 18446744073709551320#64)).toNat →
      GOk env M L A (vecPtr M (top + 18446744073709551320#64) + BitVec.ofNat 64 (80 * j)))
    (h3 : FoldsAt M fp L) (h4 : fp.toNat + 8 * (foldsOf L).length ≤ N0) (h5 : N0 ≤ (env.next M).toNat)
    (h6 : FreshN N0 M (top + 18446744073709551296#64)) (h7 : FreshN N0 M (top + 18446744073709551320#64)) :
    XB env top L fp N0 A k M := by
  unfold XB; exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- **The glued claims' evaluation budgets kept** by a memory agreeing on `glued`'s length, pointer and buffer. -/
theorem gsum_keep {X : MachineState} {h : Word} (hG : VecT env M h 80) (hl : vecLen X h = vecLen M h)
    (hp : vecPtr X h = vecPtr M h)
    (hg : ∀ b : Word, (vecPtr M h).toNat ≤ b.toNat → b.toNat < (vecPtr M h).toNat + 80 * (vecCap M h).toNat →
      X.getMem b = M.getMem b) :
    gSum X (vecPtr X h) (vecLen X h).toNat = gSum M (vecPtr M h) (vecLen M h).toNat := by
  rw [hl, hp]
  obtain ⟨-, ⟨-, -, hb', -⟩, hlc⟩ := hG
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb'
  refine gSum_congr fun j hj => ?_
  have hjc : j < (vecCap M h).toNat := by omega
  rcases hb' with hb' | ⟨-, hb', -⟩
  · omega
  unfold Env.Live at hb'
  have hlay := env.layout
  have hnx := env.heapEnd.isLt
  have e : (vecPtr M h + BitVec.ofNat 64 (80 * j)).toNat = (vecPtr M h).toNat + 80 * j :=
    toNat_add_ofNat (by omega)
  have kc : ∀ c : Nat, c ≤ 72 → X.getMem (vecPtr M h + BitVec.ofNat 64 (80 * j) + BitVec.ofNat 64 c) =
      M.getMem (vecPtr M h + BitVec.ofNat 64 (80 * j) + BitVec.ofNat 64 c) := fun c hc =>
    hg _ (by rw [toNat_add_ofNat (by omega), e]; omega) (by rw [toNat_add_ofNat (by omega), e]; omega)
  exact gwN_of_words (by simpa using kc 0 (by omega)) (kc 16 (by omega)) (kc 48 (by omega))

/-- **`XB` kept** by a memory with `NEXT` no lower, the budget spent at most what `NEXT` rose, more alphas drawn,
    agreeing on the folds, on the two headers (`sp + 0x180`, `sp + 0x198`) and on `glued`'s buffer. -/
theorem xb_keep {A' k' : Nat} {X : MachineState} (h : XB env top L fp N0 A k M)
    (hG : VecT env M (top + 18446744073709551320#64) 80) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hb : (env.next X).toNat + k' ≤ (env.next M).toNat + k) (hA : A ≤ A')
    (hf : ∀ j, j < (foldsOf L).length →
      X.getMem (fp + BitVec.ofNat 64 (8 * j)) = M.getMem (fp + BitVec.ofNat 64 (8 * j)))
    (hh : ∀ c : Word, (c = 18446744073709551296#64 ∨ c = 18446744073709551304#64 ∨ c = 18446744073709551312#64 ∨
      c = 18446744073709551320#64 ∨ c = 18446744073709551328#64 ∨ c = 18446744073709551336#64) →
      X.getMem (top + c) = M.getMem (top + c))
    (hg : ∀ b : Word, (vecPtr M (top + 18446744073709551320#64)).toNat ≤ b.toNat →
      b.toNat < (vecPtr M (top + 18446744073709551320#64)).toNat +
        80 * (vecCap M (top + 18446744073709551320#64)).toNat → X.getMem b = M.getMem b) :
    XB env top L fp N0 A' k' X := by
  unfold XB at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hd : ∀ c : Word, (c = 18446744073709551296#64 ∨ c = 18446744073709551320#64) →
      vecCap X (top + c) = vecCap M (top + c) ∧ vecPtr X (top + c) = vecPtr M (top + c) ∧
        vecLen X (top + c) = vecLen M (top + c) := by
    intro c hc
    obtain ⟨-, -, cM, pM, lM⟩ := Runtime.SavedT.hdr_at top c M
    obtain ⟨-, -, cX, pX, lX⟩ := Runtime.SavedT.hdr_at top c X
    rw [cX, cM, pX, pM, lX, lM]
    rcases hc with rfl | rfl
    · exact ⟨hh _ (.inl rfl), hh _ (.inr (.inl rfl)), hh _ (.inr (.inr (.inl rfl)))⟩
    · exact ⟨hh _ (.inr (.inr (.inr (.inl rfl)))), hh _ (.inr (.inr (.inr (.inr (.inl rfl))))),
        hh _ (.inr (.inr (.inr (.inr (.inr rfl)))))⟩
  obtain ⟨cA, pA, -⟩ := hd _ (.inl rfl)
  obtain ⟨cG, pG, lG⟩ := hd _ (.inr rfl)
  have hgs := gsum_keep hG lG pG hg
  unfold XB FreshN at *
  refine ⟨by rw [hgs]; omega, fun j hj => ?_, fun j hj => (hf j hj).trans (h3 j hj), h4, by omega,
    by rw [cA, pA]; exact h6, by rw [cG, pG]; exact h7⟩
  rw [lG] at hj
  rw [pG]
  obtain ⟨-, ⟨-, -, hb', -⟩, hlc⟩ := hG
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb'
  have hjc : j < (vecCap M (top + 18446744073709551320#64)).toNat := by omega
  rcases hb' with hb' | ⟨-, hb', -⟩
  · omega
  unfold Env.Live at hb'
  have hlay := env.layout
  have hnx := env.heapEnd.isLt
  have e : (vecPtr M (top + 18446744073709551320#64) + BitVec.ofNat 64 (80 * j)).toNat =
      (vecPtr M (top + 18446744073709551320#64)).toNat + 80 * j := toNat_add_ofNat (by omega)
  refine gOk_of_words (h2 j hj) hn hA fun c hc _ => hg _ ?_ ?_
  · rw [toNat_add_ofNat (by omega), e]; omega
  · rw [toNat_add_ofNat (by omega), e]; omega

/-- **The folds kept by a call** whose `out` lies at or above the stack's limit. -/
theorem folds_frame {sp : Word} {out : Word → Prop} {X : MachineState} (h : XB env top L fp N0 A k M)
    (hF : env.Frame sp out M X) (hout : ∀ b, out b → env.stackLimit.toNat ≤ b.toNat) :
    ∀ j, j < (foldsOf L).length →
      X.getMem (fp + BitVec.ofNat 64 (8 * j)) = M.getMem (fp + BitVec.ofNat 64 (8 * j)) := by
  intro j hj
  obtain ⟨h4, h5⟩ := xb_n0 h
  have hlay := env.layout
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := le_trans hF.1 hF.2.1
  have e : (fp + BitVec.ofNat 64 (8 * j)).toNat = fp.toNat + 8 * j := toNat_add_ofNat (by omega)
  exact hF.getMem_below_next hnx (by rw [e]; omega) fun ho => by have := hout _ ho; omega

/-- **The folds kept by a store** at or above `N0`. -/
theorem folds_store {a v : Word} (h : XB env top L fp N0 A k M) (ha : N0 ≤ a.toNat) :
    ∀ j, j < (foldsOf L).length →
      (M.setMem a v).getMem (fp + BitVec.ofNat 64 (8 * j)) = M.getMem (fp + BitVec.ofNat 64 (8 * j)) := by
  intro j hj
  obtain ⟨h4, h5⟩ := xb_n0 h
  have hlay := env.layout
  have := env.heapEnd.isLt
  have hnM : (env.next M).toNat < 2 ^ 64 := (env.next M).isLt
  have e : (fp + BitVec.ofNat 64 (8 * j)).toNat = fp.toNat + 8 * j := toNat_add_ofNat (by omega)
  exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e]; omega))

/-- **A vector's buffer kept by a call** whose `out` lies at or above the stack's limit: it is live. -/
theorem buf_frame {X : MachineState} {h sp : Word} {s : Nat} {out : Word → Prop}
    (hG : VecT env M h s) (hF : env.Frame sp out M X) (hout : ∀ b, out b → env.stackLimit.toNat ≤ b.toNat) :
    ∀ b : Word, (vecPtr M h).toNat ≤ b.toNat → b.toNat < (vecPtr M h).toNat + s * (vecCap M h).toNat →
      X.getMem b = M.getMem b := by
  intro b h1 h2
  have hlay := env.layout
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := le_trans hF.1 hF.2.1
  obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hG
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
  rcases hb with hb | ⟨-, hb, -⟩
  · rw [hb, Nat.mul_zero] at h2; omega
  · unfold Env.Live at hb
    have hle : (vecPtr M h).toNat + s * (vecCap M h).toNat ≤ (env.next M).toNat := by rw [Nat.mul_comm]; exact hb
    exact hF.getMem_below_next hnx (by omega) fun ho => by have := hout b ho; omega

/-- **`XB` across a frame** whose `out` lies at or above the stack's limit (a call, or stores into the stack), the
    two headers agreeing, the budget spent at most what `NEXT` rose. -/
theorem xb_frame {A' k' : Nat} {X : MachineState} {sp : Word} {out : Word → Prop} (h : XB env top L fp N0 A k M)
    (hG : VecT env M (top + 18446744073709551320#64) 80) (hF : env.Frame sp out M X)
    (hout : ∀ b, out b → env.stackLimit.toNat ≤ b.toNat)
    (hb : (env.next X).toNat + k' ≤ (env.next M).toNat + k) (hA : A ≤ A')
    (hh : ∀ c : Word, (c = 18446744073709551296#64 ∨ c = 18446744073709551304#64 ∨ c = 18446744073709551312#64 ∨
      c = 18446744073709551320#64 ∨ c = 18446744073709551328#64 ∨ c = 18446744073709551336#64) →
      X.getMem (top + c) = M.getMem (top + c)) : XB env top L fp N0 A' k' X :=
  xb_keep h hG hF.1 hb hA (folds_frame h hF hout) hh (buf_frame hG hF hout)

end XB

/-- A store into the frame below `top` misses a word at or above `top`. -/
theorem get_slot_hi {M : MachineState} {top c v b : Word} (hc : 18446744073709550912 ≤ c.toNat)
    (htop : 704 ≤ top.toNat) (hb : top.toNat ≤ b.toNat) : (M.setMem (top + c) v).getMem b = M.getMem b :=
  MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add]; have := c.isLt; omega))

/-- A store into the frame below `top` misses a word below `top - 704`. -/
theorem get_slot_lo {M : MachineState} {top c v b : Word} (hc : 18446744073709550912 ≤ c.toNat)
    (htop : 704 ≤ top.toNat) (hb : b.toNat + 704 < top.toNat) : (M.setMem (top + c) v).getMem b = M.getMem b :=
  MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add]; have := c.isLt; omega))

/-! ## The level's extension -/

/-- **What the level keeps besides `XB`**, sealed: the folds' pointer `fp` at `sp + 0x80`; the levels' count at
    `sp + 0x68` the folds' count, above `lv`; the rounds' capacity (`sp + 0x1b0`) the level's fold; their buffer at
    or above `N0`; `A0` the folds before `lv`; the last level's index at `sp + 0xd8`. -/
@[irreducible] def XL (top : Word) (L : Nat) (fp : Word) (N0 lv A0 : Nat) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551040#64) = fp ∧
    (M.getMem (top + 18446744073709551016#64)).toNat = (foldsOf L).length ∧ lv < (foldsOf L).length ∧
    (vecCap M (top + 18446744073709551344#64)).toNat = FOf L lv ∧ FreshN N0 M (top + 18446744073709551344#64) ∧
    A0 = aOf L lv ∧ M.getMem (top + 18446744073709551128#64) = BitVec.ofNat 64 ((foldsOf L).length - 1)

section XL

variable {top fp : Word} {L N0 lv A0 : Nat} {M : MachineState}

theorem xl_get (h : XL top L fp N0 lv A0 M) :
    M.getMem (top + 18446744073709551040#64) = fp ∧
      (M.getMem (top + 18446744073709551016#64)).toNat = (foldsOf L).length ∧ lv < (foldsOf L).length ∧
      (vecCap M (top + 18446744073709551344#64)).toNat = FOf L lv ∧ FreshN N0 M (top + 18446744073709551344#64) ∧
      A0 = aOf L lv ∧ M.getMem (top + 18446744073709551128#64) = BitVec.ofNat 64 ((foldsOf L).length - 1) := by
  unfold XL at h; exact h

theorem xl_of (h1 : M.getMem (top + 18446744073709551040#64) = fp)
    (h2 : (M.getMem (top + 18446744073709551016#64)).toNat = (foldsOf L).length) (h3 : lv < (foldsOf L).length)
    (h4 : (vecCap M (top + 18446744073709551344#64)).toNat = FOf L lv)
    (h5 : FreshN N0 M (top + 18446744073709551344#64)) (h6 : A0 = aOf L lv)
    (h7 : M.getMem (top + 18446744073709551128#64) = BitVec.ofNat 64 ((foldsOf L).length - 1)) :
    XL top L fp N0 lv A0 M := by
  unfold XL; exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- **`XL` kept** by a memory agreeing on its frame words: `sp + 0x80`, `sp + 0x68` and the rounds' header. -/
theorem xl_keep {X : MachineState} (h : XL top L fp N0 lv A0 M)
    (hh : ∀ c : Word, (c = 18446744073709551040#64 ∨ c = 18446744073709551016#64 ∨ c = 18446744073709551344#64 ∨
      c = 18446744073709551352#64 ∨ c = 18446744073709551128#64) → X.getMem (top + c) = M.getMem (top + c)) :
    XL top L fp N0 lv A0 X := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := xl_get h
  obtain ⟨-, -, cM, pM, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
  obtain ⟨-, -, cX, pX, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 X
  simp only [BitVec.reduceAdd] at pM pX
  have kc : vecCap X (top + 18446744073709551344#64) = vecCap M (top + 18446744073709551344#64) := by
    rw [cX, cM]; exact hh _ (.inr (.inr (.inl rfl)))
  have kp : vecPtr X (top + 18446744073709551344#64) = vecPtr M (top + 18446744073709551344#64) := by
    rw [pX, pM]; exact hh _ (.inr (.inr (.inr (.inl rfl))))
  refine xl_of ((hh _ (.inl rfl)).trans h1) (by rw [hh _ (.inr (.inl rfl))]; exact h2) h3 (by rw [kc]; exact h4)
    ?_ h6 ((hh _ (.inr (.inr (.inr (.inr rfl))))).trans h7)
  unfold FreshN at h5 ⊢
  rw [kc, kp]; exact h5

end XL

/-! ## The join invariants -/

/-- **`glued`'s length at most half the alphas drawn before level `lv`** (two claims per finished level, at least
    four alphas each): what bounds `glued`'s capacity at its grows (`grow_le`). -/
abbrev GLen (top : Word) (regs : Reg → Word) (lv : Nat) (M : MachineState) : Prop :=
  2 * (vecLen M (top + 18446744073709551320#64)).toNat ≤ aOf (LOf regs) lv

/-- **The level loop's head with no abort**, the folds at `fp` below `N0`: `VInv`; the folds' pointer `x6`; the
    levels' count `x12` the folds' count; no ground challenge waiting; `alphas`' length `x27` the folds before `lv`;
    `XB` at `x27` alphas with the budget left at `lv`; the last level's index `x20`. -/
def VInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  VInv env ret top regs m lv R M ∧ R .x6 = fp ∧ (R .x12).toNat = (foldsOf (LOf regs)).length ∧
    Ground M (regs .x10) false ∧ (R .x27).toNat = aOf (LOf regs) lv ∧
    XB env top (LOf regs) fp N0 (R .x27).toNat
      (remN (LOf regs) (nOf regs m) lv (R .x27).toNat (qsOf (LOf regs) (regs .x12).toNat)) M ∧
    R .x20 = BitVec.ofNat 64 ((foldsOf (LOf regs)).length - 1) ∧
    GLen top regs lv M

/-- **The round loop's head with no abort**, `r` rounds of level `lv` done: `RInv`; `XL`; no ground challenge
    waiting; `alphas`' length `A0 + r`; `XB` at `A0 + r` alphas with the level's `F - r` rounds and what follows
    them left. -/
def RInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv r : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  RInv env ret top regs m lv r R M ∧ XL top (LOf regs) fp N0 lv (aOf (LOf regs) lv) M ∧
    Ground M (regs .x10) false ∧
    (vecLen M (top + 18446744073709551296#64)).toNat = aOf (LOf regs) lv + r ∧
    XB env top (LOf regs) fp N0 (aOf (LOf regs) lv + r)
      ((FOf (LOf regs) lv - r) * rcN (LOf regs) +
        restN (LOf regs) (nOf regs m) lv (aOf (LOf regs) lv) (qsOf (LOf regs) (regs .x12).toNat)) M ∧
    GLen top regs lv M

/-- **After the rounds with no abort**: `AInv`; `XL`; no ground challenge waiting; `alphas`' length `A0 + F`; `XB`
    at `A0 + F` alphas with what follows the rounds left. -/
def AInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  AInv env ret top regs m lv R M ∧ XL top (LOf regs) fp N0 lv (aOf (LOf regs) lv) M ∧
    Ground M (regs .x10) false ∧
    (vecLen M (top + 18446744073709551296#64)).toNat = aOf (LOf regs) lv + FOf (LOf regs) lv ∧
    XB env top (LOf regs) fp N0 (aOf (LOf regs) lv + FOf (LOf regs) lv)
      (restN (LOf regs) (nOf regs m) lv (aOf (LOf regs) lv) (qsOf (LOf regs) (regs .x12).toNat)) M ∧
    GLen top regs lv M

end Rv64mc.Proof.Whir.VerifyWhirB
