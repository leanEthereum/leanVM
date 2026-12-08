/-
  LeanVM.Guest.B1.Sig.SphincsLinksAll

  `verify_sig_lean_sphincs`'s compiled function is its segmented reference function, with the
  values its signature's decoder reads owning their names: the pieces of its link, assembled.
-/

module

import LeanVM.Guest.B1.Sig.SphincsLinks0
import LeanVM.Guest.B1.Sig.SphincsLinks1
import LeanVM.Guest.B1.Sig.SphincsLinks2
import LeanVM.Guest.B1.Sig.SphincsLinks3
import LeanVM.Guest.B1.Sig.SphincsLinks4
import LeanVM.Guest.B1.Sig.SphincsLinks5
import LeanVM.Guest.B1.Sig.SphincsLinks6
import LeanVM.Guest.B1.Sig.SphincsLinks7
import LeanVM.Guest.B1.Sig.SphincsLinksOwn
public import LeanVM.Guest.B1.Sig.SphincsLinks

/-!
# `verify_sig_lean_sphincs`, linked

`sphincs_fwd` and `sphincs_bwd` are what the pieces of `SphincsLinks0` to `SphincsLinks7` give
(`Map.piecesS_fwd_at`, `Map.piecesS_bwd_at`): every segment of `sphincsRef` (its runs of commands,
its three `sp_wots` calls, its `assert_in_k`) holds at the names' words exactly when the body holds
at the values' words.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

public section

private theorem sph_piece {i : ℕ} (hi : i < 40) : sphPiece i = true := by
  interval_cases i
  exacts [sph_piece_0, sph_piece_1, sph_piece_2, sph_piece_3, sph_piece_4, sph_piece_5,
    sph_piece_6, sph_piece_7, sph_piece_8, sph_piece_9, sph_piece_10, sph_piece_11, sph_piece_12,
    sph_piece_13, sph_piece_14, sph_piece_15, sph_piece_16, sph_piece_17, sph_piece_18,
    sph_piece_19, sph_piece_20, sph_piece_21, sph_piece_22, sph_piece_23, sph_piece_24,
    sph_piece_25, sph_piece_26, sph_piece_27, sph_piece_28, sph_piece_29, sph_piece_30,
    sph_piece_31, sph_piece_32, sph_piece_33, sph_piece_34, sph_piece_35, sph_piece_36,
    sph_piece_37, sph_piece_38, sph_piece_39]

theorem sphN_eq : sphN = 40 := by decide +kernel

theorem sphKs_length : sphKs.length = 41 := by decide +kernel

/-- The pieces, together. -/
theorem sph_pieces : sphMap.PiecesS sphincsRef.rets sphKs
    (cutAt sphCuts Fn.«verify_sig_lean_sphincs».core.body) (segPieces sphincsRef.segs sphSegCuts) := by
  refine Map.piecesS_of sphMap 40 _ _ _ sphKs_length
    (by rw [length_cutAt, ← sphN_eq]; rfl) (by decide +kernel) (fun i hi => ?_) ?_
  · have h := sph_piece hi
    rw [sphPiece, sphPieceQ, sphQ] at h
    exact h
  · have h := sph_piece_last
    unfold sphPieceLast sphPieceLastQ at h
    rw [sphN_eq] at h
    revert h
    generalize hq : sphQ 40 = q
    cases q with
    | cmds rs => exact fun h => ⟨rs, hq, h⟩
    | call f a r => exact fun h => absurd h (by simp)
    | inK a b => exact fun h => absurd h (by simp)

private theorem sphKs_cons : sphKs = sphKs.getD 0 0 :: sphKs.tail := by
  have := sphKs_length
  match sphKs, this with
  | k :: ks, _ => rfl

/-- **A valuation of `verify_sig_lean_sphincs`'s body is one of its reference function's names**,
their owners' words (`Map.rho`): every segment holds there, the decoder's values owning theirs, and
each call's values pass its segment's words (`Seg.Agrees`). -/
theorem sphincs_fwd {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop}
    (hb : Stmt.HoldsList C rd σ Fn.«verify_sig_lean_sphincs».core.body False kret) :
    Fn.«verify_sig_lean_sphincs».core.params.map σ = sphincsRef.params.map (sphMap.rho σ) ∧
      (∀ p ∈ sphPositions, sphMap.rho σ p.2 = σ (.n p.1)) ∧
      (∀ s ∈ sphincsRef.segs, s.Sat C rd (sphMap.rho σ)) ∧
        kret (sphincsRef.rets.map (Tm.eval (sphMap.rho σ))) ∧
          ∀ i, Seg.Agrees σ (sphMap.rho σ) (sphP i) (sphQ i) :=
  Map.piecesS_fwd_at sphMap sph_distinct sph_params.1 (Tm.eqbs_sound sph_params.2)
    (flatten_cutAt _ _).symm (sphKs_cons ▸ sph_pieces) sph_owners hb

/-- **A valuation of `verify_sig_lean_sphincs`'s reference function's names is one of its body**,
the values' words their terms' (`Map.sig`), the decoder's values taking their names' words. -/
theorem sphincs_bwd {C : CallRel} {rd : Reader} {ρ : SphName → E}
    (hsat : ∀ s ∈ sphincsRef.segs, s.Sat C rd ρ) :
    Fn.«verify_sig_lean_sphincs».core.params.map (sphMap.sig ρ) = sphincsRef.params.map ρ ∧
      (∀ p ∈ sphPositions, sphMap.sig ρ (.n p.1) = ρ p.2) ∧
        Stmt.HoldsList C rd (sphMap.sig ρ) Fn.«verify_sig_lean_sphincs».core.body False
          (· = sphincsRef.rets.map (Tm.eval ρ)) :=
  Map.piecesS_bwd_at sphMap (Tm.eqbs_sound sph_params.2) (flatten_cutAt _ _).symm
    (sphKs_cons ▸ sph_pieces) sph_owners hsat rfl

end
end LeanVM.Guest.B1.Sig
