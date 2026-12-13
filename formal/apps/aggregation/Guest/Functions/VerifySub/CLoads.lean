/-
  Guest.Functions.VerifySub.CLoads

  `verify_sub`'s loads on its honest valuation read the regions its pointers name.
-/

module

public import Guest.Functions.VerifySub.Completeness.Body
public import Guest.Functions.KeccakGkr.WinTab
import Guest.Functions.Bits.GrindRc
import Guest.Memory.Uniform

/-!
# The loads' regions

`vsReadPtrs`: the pointers `verify_sub` reads through, each an oracle's word, with the number of words it
reads there: the stream, `table_rows`, `dims_g`, `kappa_base`, `fp_w`, the state `opening_message` returns,
`idx_tab`, the cursor and the state `verify_keccak` returns, the ring map's challenges, `c_table`,
`claim_pool`, `col_eval_words`, `ood_value`, `zeta`, `bc_point`. Its other loads: the deferred claim's
cells (`defer_out`), the push blocks' squares in the exponent tables and the inlined grinds' window
tables at `g_squares·g^e·g^WIN_TAB_AT`.

`vs_loadsIn`: on the honest valuation every load of the body reads an address of a region `R` holding
those (`VsReadsIn`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Guest.Functions.ForwardEval LeanVM.Guest.Functions.Tables LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Pcs.Verifier Common Common.Parameters
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

/-- The pointers read through, each an oracle's word, and how many words each is read at. -/
def vsReadPtrs : List (ℕ × ℕ) :=
  [(25, 11), (26, 6), (71, 7), (83, 8), (388, 16), (377, 13), (609, 34), (669, 1), (668, 13), (956, 16),
    (957, 64), (6, 195), (652, 189), (372, 1), (266, 19), (644, 4)]

/-- The pointers of an inlined grind's window-table reads, `o` its first value, `n` its windows. -/
def vsGPtr (o n : ℕ) : List ℕ := (o + n + 5) :: (List.range n).map fun i ↦ o + n + 9 * (i + 1) + 4

/-- The two inlined grinds' window-table pointers. -/
def vsGPtrs : List ℕ := vsGPtr 315 (gcW 15) ++ vsGPtr 691 (gcW 13)

/-- A load's class: through an oracle's pointer, into the deferred claim's cells, a push block's square,
a grind's window table. -/
def VsLoadOk (q : V × ℕ) : Prop :=
  (∃ r ∈ vsReadPtrs, q.1 = .n r.1 ∧ q.2 < r.2) ∨ (q.1 = .n 5 ∧ q.2 < 24) ∨
    (∃ b < nPush, q.1 = .n (vsPushP b) ∧ q.2 = Tables.blockKappaAdj b) ∨
    (∃ x ∈ vsGPtrs, q.1 = .n x ∧ q.2 = winTabAt)

instance (q : V × ℕ) : Decidable (VsLoadOk q) := by unfold VsLoadOk; infer_instance

theorem vs_loadCls : ∀ q ∈ vsCPre.filterMap Stmt.loadS, VsLoadOk q := by decide +kernel

theorem vs_readPtrs_w : ∀ r ∈ vsReadPtrs, r.1 ∈ vsWVars := by decide +kernel

/-- **The regions a valuation's loads read**: the words at the oracle's pointers, the deferred claim's
cells, the window tables, the push blocks' squares. -/
structure VsReadsIn (w : ℕ → E) (args : List E) (hsW : List E) (R : ℕ → Prop) : Prop where
  buf : ∀ r ∈ vsReadPtrs, ∃ x, w r.1 = ptr x ∧ ∀ k < r.2, R (x + k)
  out : ∃ x, args.getD 5 0 = ptr x ∧ ∀ k < 24, R (x + k)
  win : ∃ x, args.getD 4 0 = ptr x ∧ ∀ e < 2 ^ 11, R (x + e + winTabAt)
  push : ∀ b < nPush, ∃ i, (args.getD 4 0 * (1 :: w 72 :: hsW).getD (Tables.blockKappaSrc.getD b 0) 0).limb 0 *
    addressOfIndex (Tables.blockKappaAdj b) = addressOfIndex i ∧ R i

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "ς" => vsσ rd w args

/-- The grinds' window-table pointers: `g_squares·g^e`, `e < 2^11`. -/
theorem vs_gptrs (D : VsSecData rd w args) : ∀ x ∈ vsGPtrs, ∃ e < 2 ^ 11, ς (.n x) = args.getD 4 0 * gen ^ e := by
  have hrc := gcRc_of_lowDef (by have := D.hκ; omega) D.hlow
  have ht : WinTabs rd (ς (.n 4) * gen ^ winTabAt) := by rw [vs_p4 (rd := rd) (w := w) D.hl]; exact D.hwt
  obtain ⟨a0, ai⟩ := gcInlineO_ptrs_of_good (b := 15) (o := 315) (off := winTabAt) (w := .n 303) (tabs := .n 4)
    (by decide) (by decide) (by decide) (vs_goodL (rd := rd) (w := w) D.hl (n := 269) (by decide +kernel))
    (by decide +kernel) hrc ht D.hgw1
  obtain ⟨b0, bi⟩ := gcInlineO_ptrs_of_good (b := 13) (o := 691) (off := winTabAt) (w := .n 679) (tabs := .n 4)
    (by decide) (by decide) (by decide) (vs_goodL (rd := rd) (w := w) D.hl (n := 465) (by decide +kernel))
    (by decide +kernel) hrc ht D.hgw2
  rw [vs_p4 (rd := rd) (w := w) D.hl] at a0 ai b0 bi
  intro x hx
  simp only [vsGPtrs, vsGPtr, List.mem_append, List.mem_cons, List.mem_map, List.mem_range] at hx
  rcases hx with (rfl | ⟨i, hi, rfl⟩) | (rfl | ⟨i, hi, rfl⟩)
  exacts [a0, ai i hi, b0, bi i hi]

/-- **Every load reads an address of `R`.** -/
theorem vs_loadsIn (D : VsSecData rd w args) {R : ℕ → Prop} (hR : VsReadsIn w args D.hsW R) :
    ∀ q ∈ vsCPre.filterMap Stmt.loadS, ∃ i, (ς q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧ R i := by
  intro q hq
  rcases vs_loadCls q hq with ⟨r, hr, h1, h2⟩ | ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩ | ⟨x, hx, h1, h2⟩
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
  · obtain ⟨e, he, hp⟩ := vs_gptrs D x hx
    obtain ⟨y, hy, hR'⟩ := hR.win
    refine ⟨y + e + winTabAt, ?_, hR' e he⟩
    rw [h1, h2, hp, hy, ptr_mul_gen_limb]

end

end
end LeanVM.Guest.Functions.VerifySub
