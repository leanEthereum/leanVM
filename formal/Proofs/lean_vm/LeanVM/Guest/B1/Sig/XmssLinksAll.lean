/-
  LeanVM.Guest.B1.Sig.XmssLinksAll

  `verify_lean_xmss`'s statements in `main_loop3` are its reference commands: the pieces of its
  link, assembled.
-/

module

import LeanVM.Guest.B1.Sig.XmssLinks0
import LeanVM.Guest.B1.Sig.XmssLinks1
import LeanVM.Guest.B1.Sig.XmssLinks2
import LeanVM.Guest.B1.Sig.XmssLinks3
import LeanVM.Guest.B1.Sig.XmssLinks4
import LeanVM.Guest.B1.Sig.XmssLinks5
public import LeanVM.Guest.B1.Sig.XmssLinks
import LeanVM.Guest.B1.Sig.Segments
import LeanVM.Core.Lemmas
import Mathlib.Tactic.IntervalCases

/-!
# `verify_lean_xmss`, linked

`xmss_fwd`: whenever `xSeg` holds of a valuation `σ` before the rest of `main_loop3`'s body, the
rest holds, and the names' words (`Map.rho σ` of `xMap`, each name its owner's word) satisfy
`xmssRef`, the starting names (`xPreNames`) taking their values' words (`xPre`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref

public section

variable {C : CallRel} {rd : Reader}

private theorem x_piece {i : ℕ} (hi : i < 27) : xPiece i = true := by
  interval_cases i
  exacts [x_piece_0, x_piece_1, x_piece_2, x_piece_3, x_piece_4, x_piece_5, x_piece_6, x_piece_7, x_piece_8,
    x_piece_9, x_piece_10, x_piece_11, x_piece_12, x_piece_13, x_piece_14, x_piece_15, x_piece_16, x_piece_17,
    x_piece_18, x_piece_19, x_piece_20, x_piece_21, x_piece_22, x_piece_23, x_piece_24, x_piece_25, x_piece_26]

/-- A piece's check, in its parts (unfolded by rewriting: the kernel would evaluate the check). -/
private theorem x_parts {i : ℕ} (hi : i < 27) :
    xMap.segOk (xKs.getD i 0) (xKs.getD (i + 1) 0) (xSP i) (xCmds i) = true ∧ Cmd.noCalls (xCmds i) = true := by
  have h := x_piece hi
  rwa [xPiece, xPieceQ, Bool.and_eq_true] at h

/-- The pieces, together. -/
private theorem x_link :
    SegLink xMap (fun i => xKs.getD i 0) xPre xPreOwners (cutAt xCuts xSeg) (cutAt xRefCuts xmssRef) :=
  ⟨x_distinct, x_pre.1, x_pre.2, segsOk_of xMap _ 27 0 _ _ (by rw [length_cutAt]; rfl) (by rw [length_cutAt]; rfl)
    fun i hi => by rw [Nat.zero_add]; exact (x_parts hi).1⟩

/-- `xmssRef` calls nothing. -/
private theorem x_calls : Cmd.CallsOk C rd xmssRef := by
  rw [← flatten_cutAt xRefCuts xmssRef]
  exact callsOk_flatten _ fun i hi => (x_parts (by rw [length_cutAt] at hi; exact hi)).2

/-- **`verify_lean_xmss`'s statements hold as its reference commands**: whenever they hold of `σ`
before `rest`, `rest` holds, the names' words satisfy `xmssRef`, and the starting names take their
values' words. -/
theorem xmss_fwd {σ : Val} {rest : List Stmt} {next : Prop} {kret : List E → Prop}
    (hb : Stmt.HoldsList C rd σ (xSeg ++ rest) next kret) :
    Stmt.HoldsList C rd σ rest next kret ∧ Cmd.SatList rd (xMap.rho σ) xmssRef ∧
      ∀ p ∈ xPreOwners, xMap.rho σ p.2 = σ (.n p.1) := by
  rw [← flatten_cutAt xCuts xSeg] at hb
  obtain ⟨h1, h2, h3⟩ := x_link.fwd hb
  rw [flatten_cutAt] at h2
  exact ⟨h1, (Cmd.satListC_iff _ x_calls).mp h2, h3⟩

/-- **`verify_lean_xmss`'s statements, backward**: names satisfying `xmssRef` make the statements
hold of their values' words (`Map.sig`) before any `rest` that does. -/
theorem xmss_bwd {ρ : XName → E} {rest : List Stmt} {next : Prop} {kret : List E → Prop}
    (hs : Cmd.SatList rd ρ xmssRef) (hr : Stmt.HoldsList C rd (xMap.sig ρ) rest next kret) :
    Stmt.HoldsList C rd (xMap.sig ρ) (xSeg ++ rest) next kret := by
  rw [← flatten_cutAt xCuts xSeg]
  exact x_link.bwd (by rw [flatten_cutAt]; exact (Cmd.satListC_iff _ x_calls).mpr hs) hr

/-- The starting values' words are their names'. -/
theorem xmss_sig_pre {ρ : XName → E} : ∀ p ∈ xPreOwners, xMap.sig ρ (.n p.1) = ρ p.2 := fun _ hp =>
  x_link.sig_pre hp

end
end LeanVM.Guest.B1.Sig
