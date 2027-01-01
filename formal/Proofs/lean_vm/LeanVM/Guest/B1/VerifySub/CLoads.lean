/-
  LeanVM.Guest.B1.VerifySub.CLoads

  `verify_sub`'s loads on its honest valuation read the regions its pointers name.
-/

module

public import LeanVM.Guest.B1.VerifySub.C.Body
public import LeanVM.Guest.B1.KeccakGkr.WinTab
import LeanVM.Guest.Memory.Uniform
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»
import LeanVM.Guest.LitRef

/-!
# The loads' regions

`vsReadPtrs`: the pointers `verify_sub` reads through, each an oracle's word, with the number of words it
reads there: the stream, `table_rows`, `dims_g`, `kappa_base`, `bc_point`, the slot weights' tree
`fp_tree`, the state `squeeze_point_from` returns, `idx_tab`, the state
`verify_keccak` returns, the ring map's challenges, `c_table`, `claim_pool`, `col_eval_words`,
`zeta`. Its other loads: the deferred claim's cells
(`defer_out`) and the push blocks' squares in the exponent tables.

`vs_loadsIn`: on the honest valuation every load of the body reads an address of a region `R` holding
those (`VsReadsIn`).
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_sub"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Fwd LeanVM.Guest.B1.Tables
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The pointers read through, each an oracle's word, and how many words each is read at. -/
def vsReadPtrs : List (ℕ × ℕ) :=
  [(v% "stream", 11), (v% "table_rows", 6), (v% "dims_g", 7), (v% "kappa_base", 8), (v% "bc_point", 4),
      (v% "fp_tree", 30), (v% "fs0@1", 12),
    (v% "idx_tab", 34), (v% "sp", 12),
    (v% "map_challenges", 16), (v% "c_table", 64), (6, lit% Tables.nClaims),
        (v% "col_eval_words", lit% Tables.nColEvals), (v% "zeta", 19)]

/-- A load's class: through an oracle's pointer, into the deferred claim's cells, a push block's
square. -/
def VsLoadOk (q : V × ℕ) : Prop :=
  (∃ r ∈ vsReadPtrs, q.1 = .n r.1 ∧ q.2 < r.2) ∨ (q.1 = .n v% "defer_out" ∧ q.2 < 24) ∨
    (∃ b < nPush, q.1 = .n (vsPushP b) ∧ q.2 = Tables.blockKappaAdj b)

instance (q : V × ℕ) : Decidable (VsLoadOk q) := by unfold VsLoadOk; infer_instance

theorem vs_loadCls : ∀ q ∈ vsCPre.filterMap Stmt.loadS, VsLoadOk q := by decide +kernel

theorem vs_readPtrs_w : ∀ r ∈ vsReadPtrs, r.1 ∈ vsWVars := by decide +kernel

/-- **The regions a valuation's loads read**: the words at the oracle's pointers, the deferred claim's
cells, the push blocks' squares. -/
structure VsReadsIn (w : ℕ → E) (args : List E) (hsW : List E) (R : ℕ → Prop) : Prop where
  buf : ∀ r ∈ vsReadPtrs, ∃ x, w r.1 = ptr x ∧ ∀ k < r.2, R (x + k)
  out : ∃ x, args.getD 5 0 = ptr x ∧ ∀ k < 24, R (x + k)
  push : ∀ b < nPush, ∃ i, (args.getD 4 0 * (1 :: w v% "g_log_mem" :: hsW).getD (Tables.blockKappaSrc.getD b 0) 0).limb
      0 *
    addressOfIndex (Tables.blockKappaAdj b) = addressOfIndex i ∧ R i

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "ς" => vsσ rd w args

/-- **Every load reads an address of `R`.** -/
theorem vs_loadsIn (D : VsSecData rd w args) {R : ℕ → Prop} (hR : VsReadsIn w args D.hsW R) :
    ∀ q ∈ vsCPre.filterMap Stmt.loadS, ∃ i, (ς q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧ R i := by
  intro q hq
  rcases vs_loadCls q hq with ⟨r, hr, h1, h2⟩ | ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
  · obtain ⟨x, hx, hR'⟩ := hR.buf r hr
    refine ⟨x + q.2, ?_, hR' _ h2⟩
    rw [h1, vs_w D.hl (vs_readPtrs_w r hr), hx, Main.addr_ofK]
  · obtain ⟨x, hx, hR'⟩ := hR.out
    refine ⟨x + q.2, ?_, hR' _ h2⟩
    rw [h1, vs_p5 D.hl, hx, Main.addr_ofK]
  · have hsrc : ∀ b < nPush, Tables.blockKappaSrc.getD b 0 < 8 := by decide +kernel
    obtain ⟨i, hi, hR'⟩ := hR.push b hb
    refine ⟨i, ?_, hR'⟩
    rw [h1, h2, vs_pushP D.hl hb, vs_kbV D _ (hsrc b hb), vs_p4 D.hl, hi]

end

end
end LeanVM.Guest.B1.VerifySub
