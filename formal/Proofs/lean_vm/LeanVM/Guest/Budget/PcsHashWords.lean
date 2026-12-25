/-
  LeanVM.Guest.Budget.PcsHashWords

  The exact words of the leanPCS hashes' leaves (`pcs_keccak`, `pcs_shake`, `pcs_statement`),
  within the bounds those leaves have in the shapes, and their callees' words by certificate.
-/

module

public import LeanVM.Guest.Budget.PcsCount
public import LeanVM.Guest.B1.Pcs.Tail
public import LeanVM.Guest.B1.Pcs.HashShape
public import LeanVM.Guest.B1.Pcs.Interface
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` and `param%` insert literals, so importers need not see the guest.
import LeanVM.Guest.CoreMode.Fam.ParamRef
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Program.LeanPcsClaim
import Mathlib.Data.List.GetD

/-!
# The hashes' words

A claim's and a statement's hashes are leaves of the shapes (`Budget/PcsShape.lean`), placed by
hand: their completeness counts their words before a memory exists. The counts are their frames,
their `HeapBuf`s and their callees' words, a callee that places nothing by its own certificate.

* `absorbLoop_total_le`, `tail_total_le`, `pack_total_le`: the words of the callees that place
  nothing, by their certificates (`absorbIter` a pair of blocks, `tailWords` the largest tail,
  `packC`, `packS` for `pcs_pack`).
* `hashEntry`, `statementEntry`: the three leaves' counts, `hashC + hashS * p` for a hash of `p`
  pairs of blocks. The kernel compares them with the certificates once (`hashWords_ok`).
* `keccak_words_le`, `shake_words_le`, `pcsStatement_words_le`: each count is at most its leaf's
  bound in a shape.
-/

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest
open LeanVM.Guest.Data LeanVM.Guest.Budget LeanVM.Guest.B1.Pcs

@[expose] public section

/-- `PCS_CHAIN_CELLS`: the cells of `pcs_absorb`'s chain of records. -/
abbrev pcsChainCells : ℕ := guest_const% PCS_CHAIN_CELLS

/-- `PCS_STMT_CELLS + 3`: the cells of `pcs_statement`'s message. -/
abbrev pcsStmtMsg : ℕ := guest_const% PCS_STMT_CELLS + 3

/-- The most pairs of whole blocks of a statement's hashes. -/
def stmtPairsMax : ℕ := statementWhole pcsMaxClaims / 2

/-! ## Certificates' forms -/

/-- A loop helper's certificate ending at its argument `1`, constant an iteration. -/
def isPlainLoop : Cert → Bool
  | .loop none [] ⟨_, []⟩ _ => true
  | _ => false

/-- A loop certificate's words an iteration. -/
def loopK : Cert → ℕ
  | .loop _ _ b _ => b.c
  | _ => 0

theorem loopEval_plain {c : Cert} {a e : ℕ} (h : isPlainLoop c = true) (hae : a < e)
    (he : e < 2 ^ 64 - 1) : loopEval c a e = some ((e - a) * loopK c) := by
  rcases c with _ | _ | ⟨_ | _, _ | _, ⟨K, _ | _⟩, ks⟩ <;> simp [isPlainLoop] at h
  show (bif Nat.blt a e && Nat.blt e (2 ^ 64 - 1) then some ((e - a) * K) else none) = _
  rw [Nat.blt_eq.mpr hae, Nat.blt_eq.mpr he]
  rfl

/-! ## The counts -/

/-- **A hash of pairs of blocks** (`pcs_keccak`, `pcs_shake`), counted in its `pairs_g`: its
frame, `pcs_absorb`'s frame and chain, the loop's frame once (the frame of the call not entered is
at most it), the largest tail, and an iteration of the loop a pair. -/
noncomputable def hashEntry (fs : FnId → ℕ) (cert : FnId → Cert) (f : FnId) (tails : List FnId) :
    LeafWords :=
  ⟨f, some (param% pcs_keccak "pairs_g"), 0,
    fs f + (fs fn_idx% «pcs_absorb» + pcsChainCells + fs fn_idx% «pcs_absorb_loop0») +
      B1.lmax (tails.map fun g ↦ (affOf (cert g)).1),
    loopK (cert fn_idx% «pcs_absorb_loop0»)⟩

/-- **`pcs_statement`**: its frame and message, `pcs_pack` on the most cells, `pcs_keccak` on the
most pairs. -/
noncomputable def statementEntry (fs : FnId → ℕ) (cert : FnId → Cert) : LeafWords :=
  ⟨fn_idx% «pcs_statement», none, 0,
    fs fn_idx% «pcs_statement» + pcsStmtMsg +
      ((affOf (cert fn_idx% «pcs_pack»)).1 +
        (affOf (cert fn_idx% «pcs_pack»)).2 * guest_const% PCS_STMT_CELLS) +
      ((hashEntry fs cert fn_idx% «pcs_keccak» ktailFns).c +
        (hashEntry fs cert fn_idx% «pcs_keccak» ktailFns).s * stmtPairsMax), 0⟩

/-- Every count's constant and slope are at most its words certificate's. -/
theorem hashWords_ok : ([hashEntry fsFast wcertFast fn_idx% «pcs_keccak» ktailFns,
    hashEntry fsFast wcertFast fn_idx% «pcs_shake» stailFns,
    statementEntry fsFast wcertFast]).all (LeafWords.ok wcertFast) = true := by
  decide +kernel

/-- The forms of the callees' certificates: the tails' constant, the loop's plain, `pcs_pack`'s
affine in its count from one cell on. -/
theorem hashCerts_ok : ((ktailFns ++ stailFns).all fun g ↦ constCert (wcertFast g)) = true ∧
    isPlainLoop (wcertFast fn_idx% «pcs_absorb_loop0») = true ∧
    affAt (wcertFast fn_idx% «pcs_pack») (param% pcs_pack "n_g") 1 = true := by
  decide +kernel

/-! ## The callees' words -/

/-- The words of a pair of blocks: an iteration of `pcs_absorb`'s loop. -/
noncomputable def absorbIter : ℕ := loopK (wcertOf fn_idx% «pcs_absorb_loop0»)

/-- The largest tail's words, among `tails`. -/
noncomputable def tailWords (tails : List FnId) : ℕ :=
  B1.lmax (tails.map fun g ↦ (affOf (wcertOf g)).1)

/-- `pcs_pack`'s words: the constant and a cell's. -/
noncomputable def packC : ℕ := (affOf (wcertOf fn_idx% «pcs_pack»)).1

@[inherit_doc packC]
noncomputable def packS : ℕ := (affOf (wcertOf fn_idx% «pcs_pack»)).2

/-- **`pcs_absorb`'s loop from `1` to `g^p`**: `p` pairs and its frame. -/
theorem absorbLoop_total_le {p : ℕ} (hp0 : 0 < p) (hp : p < 2 ^ 64 - 1) {rd : Reader} {t : Tree}
    {args rets : List E} (hn : t.name = fn_idx% «pcs_absorb_loop0»)
    (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram)
    (ha : args.getD 0 0 = ofK (addressOfIndex 0)) (he : args.getD 1 0 = ofK (addressOfIndex p)) :
    t.total Deployed.fs ≤ p * absorbIter + Deployed.fs fn_idx% «pcs_absorb_loop0» := by
  have h := hashCerts_ok.2.1
  rw [wcertFast_eq] at h
  refine Shp.loop_total_le Deployed.fs_tailKey_le w_checked w_handOk ?_ hn hv hb ha he
  rw [Shp.eval, loopEval_plain h hp0 hp, Nat.sub_zero]
  rfl

/-- **A tail's words** are at most the largest tail's. -/
theorem tail_total_le {tails : List FnId} (hsub : ∀ g ∈ tails, g ∈ ktailFns ++ stailFns) {s : ℕ}
    (hs : s < tails.length) {rd : Reader} {t : Tree} {args rets : List E}
    (hn : t.name = tails.getD s 0) (hv : t.Valid coreProgram rd args rets)
    (hb : t.BufsOk coreProgram) : t.total Deployed.fs ≤ tailWords tails := by
  have hmem : tails.getD s 0 ∈ tails := by
    rw [List.getD_eq_getElem _ _ hs]
    exact List.getElem_mem hs
  have h := hashCerts_ok.1
  rw [wcertFast_eq] at h
  have hc := List.all_eq_true.mp h _ (hsub _ hmem)
  refine (Shp.leaf_total_le (es := []) Deployed.fs_tailKey_le w_checked w_handOk
    (by rw [Shp.eval]; exact leafEval_const hc) hn hv hb fun _ hq ↦
        absurd hq List.not_mem_nil).trans
    (B1.le_lmax (List.mem_map.mpr ⟨_, hmem, rfl⟩))

/-- **`pcs_pack` on `m ≥ 1` cells.** -/
theorem pack_total_le {m : ℕ} (hm0 : 1 ≤ m) (hm : m < 2 ^ 64 - 1) {rd : Reader} {t : Tree}
    {args rets : List E} (hn : t.name = fn_idx% «pcs_pack») (hv : t.Valid coreProgram rd args rets)
    (hb : t.BufsOk coreProgram)
    (ha : args.getD (param% pcs_pack "n_g") 0 = ofK (addressOfIndex m)) :
    t.total Deployed.fs ≤ packC + packS * m := by
  have h := hashCerts_ok.2.2
  rw [wcertFast_eq] at h
  exact Shp.leaf_total_le (es := [(param% pcs_pack "n_g", m)]) Deployed.fs_tailKey_le w_checked
    w_handOk
    (by rw [Shp.eval]; exact leafEval_affAt h hm0 hm) hn hv hb fun q hq ↦ by
      rw [List.mem_singleton.mp hq]; exact ha

/-! ## The leaves' counts within their bounds -/

/-- A hash's words but the pairs': its frame, `pcs_absorb`'s frame and chain, the loop's frame
and the largest tail. -/
noncomputable def hashC (f : FnId) (tails : List FnId) : ℕ :=
  Deployed.fs f + (Deployed.fs fn_idx% «pcs_absorb» + pcsChainCells + Deployed.fs fn_idx% «pcs_absorb_loop0») +
    tailWords tails

private theorem hashEntry_eq (f : FnId) (tails : List FnId) :
    hashEntry Deployed.fs wcertOf f tails =
      ⟨f, some (param% pcs_keccak "pairs_g"), 0, hashC f tails, absorbIter⟩ := rfl

/-- **`pcs_keccak`'s words at `p` pairs within its leaf's bound.** -/
theorem keccak_words_le {p : ℕ} (hp : p < 2 ^ 64 - 1) :
    ∃ v, (Shp.leaf fn_idx% «pcs_keccak» [(param% pcs_keccak "pairs_g", p)]).eval true wcertOf
        Deployed.fs = some v ∧
      hashC fn_idx% «pcs_keccak» ktailFns + absorbIter * p ≤ v := by
  have h := hashWords_ok
  rw [fsFast_eq, wcertFast_eq] at h
  exact LeafWords.le (e := hashEntry Deployed.fs wcertOf fn_idx% «pcs_keccak» ktailFns)
    (List.all_eq_true.mp h _ (by simp)) true Deployed.fs (Nat.zero_le p) hp

/-- **`pcs_shake`'s words at `p` pairs within its leaf's bound.** -/
theorem shake_words_le {p : ℕ} (hp : p < 2 ^ 64 - 1) :
    ∃ v, (Shp.leaf fn_idx% «pcs_shake» [(param% pcs_shake "pairs_g", p)]).eval true wcertOf
        Deployed.fs = some v ∧
      hashC fn_idx% «pcs_shake» stailFns + absorbIter * p ≤ v := by
  have h := hashWords_ok
  rw [fsFast_eq, wcertFast_eq] at h
  exact LeafWords.le (e := hashEntry Deployed.fs wcertOf fn_idx% «pcs_shake» stailFns)
    (List.all_eq_true.mp h _ (by simp)) true Deployed.fs (Nat.zero_le p) hp

/-- **`pcs_statement`'s words within its leaf's bound**: at most `PCS_STMT_CELLS` cells packed
and `stmtPairsMax` pairs hashed. -/
theorem pcsStatement_words_le :
    ∃ v, (Shp.leaf fn_idx% «pcs_statement» []).eval true wcertOf Deployed.fs = some v ∧
      Deployed.fs fn_idx% «pcs_statement» + pcsStmtMsg +
          (packC + packS * guest_const% PCS_STMT_CELLS) +
          (hashC fn_idx% «pcs_keccak» ktailFns + absorbIter * stmtPairsMax) ≤ v := by
  have h := hashWords_ok
  rw [fsFast_eq, wcertFast_eq] at h
  obtain ⟨v, hv, hle⟩ := LeafWords.le (e := statementEntry Deployed.fs wcertOf)
    (List.all_eq_true.mp h _ (by simp)) true Deployed.fs (n := 0) (Nat.le_refl _) (by decide)
  exact ⟨v, hv, by simpa only [statementEntry, hashEntry_eq, packC, packS, Nat.zero_mul,
      Nat.add_zero] using hle⟩

end
end LeanVM.Guest.Count
