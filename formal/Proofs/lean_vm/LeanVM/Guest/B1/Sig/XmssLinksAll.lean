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
import LeanVM.Guest.CoreLemmas
import Mathlib.Tactic.IntervalCases

/-!
# `verify_lean_xmss`, linked

`xmss_fwd`: whenever `xSeg` holds of a valuation `σ` before the rest of `main_loop3`'s body, the
rest holds, and the names' words (`Map.rho σ` of `xMap`, each name its owner's word) satisfy
`xmssRef`, the starting names (`xPreNames`) taking their values' words (`xPre`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

public section

variable {X : Type} [DecidableEq X] [Coded X] (m : Map X)

/-- Pieces of a block from piece `j` on, piece `i` answering its commands exactly from the known
values `Kf i`, leaving those of `Kf (i + 1)` known, each without calls. -/
def SegsOk (Kf : ℕ → ℕ) : ℕ → List (List Stmt) → List (List (Cmd X)) → Prop
  | _, [], [] => True
  | j, p :: P, q :: Q => (m.segOk (Kf j) (Kf (j + 1)) p q && Cmd.noCalls q) = true ∧ SegsOk Kf (j + 1) P Q
  | _, _, _ => False

omit [Coded X] in
theorem segsOk_of (Kf : ℕ → ℕ) : ∀ (P : List (List Stmt)) (Q : List (List (Cmd X))) (j : ℕ),
    P.length = Q.length →
    (∀ i < P.length, (m.segOk (Kf (j + i)) (Kf (j + i + 1)) (P.getD i []) (Q.getD i []) &&
      Cmd.noCalls (Q.getD i [])) = true) →
    SegsOk m Kf j P Q
  | [], [], _, _, _ => trivial
  | p :: P, q :: Q, j, hl, hs =>
    ⟨by simpa using hs 0 (by simp), segsOk_of Kf P Q (j + 1) (by simpa using hl) fun i hi => by
      have h := hs (i + 1) (by simp; omega)
      rw [show j + (i + 1) = j + 1 + i by omega] at h
      simpa using h⟩
  | [], _ :: _, _, hl, _ | _ :: _, [], _, hl, _ => by simp at hl

variable {C : CallRel} {rd : Reader}

omit [Coded X] in
/-- **Pieces that check hold as their commands**: from the known values, the rest of the body
holds and the names' words satisfy the commands. -/
theorem segs_fwd {σ : Val} {Kf : ℕ → ℕ} {rest : List Stmt} {next : Prop} {kret : List E → Prop} :
    ∀ (j : ℕ) (P : List (List Stmt)) (Q : List (List (Cmd X))), SegsOk m Kf j P Q →
      m.Known σ (Kf j) → Stmt.HoldsList C rd σ (P.flatten ++ rest) next kret →
      Stmt.HoldsList C rd σ rest next kret ∧ Cmd.SatList rd (m.rho σ) Q.flatten
  | _, [], [], _, _, hb => ⟨by simpa using hb, trivial⟩
  | j, p :: P, q :: Q, h, hK, hb => by
    obtain ⟨hs, hr⟩ := h
    obtain ⟨hs, hnc⟩ := (Bool.and_eq_true _ _).mp hs
    obtain ⟨k, hk, hkc⟩ := Map.segOk_eq hs
    rw [List.flatten_cons, List.append_assoc, holdsList_append] at hb
    obtain ⟨hK', hn, i⟩ := Map.stmts_fwd (m := m) kret p _ _ _ _ _ hk hK hb
    obtain ⟨h1, h2⟩ := segs_fwd (j + 1) P Q hr (Map.known_mono hkc hK') hn
    refine ⟨h1, ?_⟩
    rw [List.flatten_cons, Cmd.satList_append]
    exact ⟨(Cmd.satListC_iff q (Cmd.callsOk_of_noCalls q hnc)).mp (i Cmd.satListC_nil), h2⟩
  | _, [], _ :: _, h, _, _ | _, _ :: _, [], h, _, _ => h.elim

omit [Coded X] in
/-- **Pieces that check, backward**: commands that hold make the pieces hold of the words' values
(`Map.sig`) before any `rest` that does. -/
theorem segs_bwd {ρ : X → E} {Kf : ℕ → ℕ} {rest : List Stmt} {next : Prop} {kret : List E → Prop} :
    ∀ (j : ℕ) (P : List (List Stmt)) (Q : List (List (Cmd X))), SegsOk m Kf j P Q →
      Cmd.SatList rd ρ Q.flatten → Stmt.HoldsList C rd (m.sig ρ) rest next kret →
      Stmt.HoldsList C rd (m.sig ρ) (P.flatten ++ rest) next kret
  | _, [], [], _, _, hr => by simpa using hr
  | j, p :: P, q :: Q, h, hs, hr => by
    obtain ⟨hs0, hrP⟩ := h
    obtain ⟨hs0, hnc⟩ := (Bool.and_eq_true _ _).mp hs0
    obtain ⟨k, hk, -⟩ := Map.segOk_eq hs0
    rw [List.flatten_cons, Cmd.satList_append] at hs
    rw [List.flatten_cons, List.append_assoc, holdsList_append]
    exact Map.stmts_bwd (m := m) kret p _ _ _ _ _ hk
      ((Cmd.satListC_iff q (Cmd.callsOk_of_noCalls q hnc)).mpr hs.1)
      fun _ => segs_bwd (j + 1) P Q hrP hs.2 hr
  | _, [], _ :: _, h, _, _ | _, _ :: _, [], h, _, _ => h.elim

private theorem x_piece {i : ℕ} (hi : i < 27) : xPiece i = true := by
  interval_cases i
  exacts [x_piece_0, x_piece_1, x_piece_2, x_piece_3, x_piece_4, x_piece_5, x_piece_6, x_piece_7, x_piece_8, x_piece_9, x_piece_10, x_piece_11, x_piece_12, x_piece_13, x_piece_14, x_piece_15, x_piece_16, x_piece_17, x_piece_18, x_piece_19, x_piece_20, x_piece_21, x_piece_22, x_piece_23, x_piece_24, x_piece_25, x_piece_26]

/-- The pieces, together. -/
theorem x_segs : SegsOk xMap (fun i => xKs.getD i 0) 0 (cutAt xCuts xSeg) (cutAt xRefCuts xmssRef) :=
  segsOk_of xMap _ _ _ 0 (by rw [length_cutAt, length_cutAt]; rfl) fun i hi => by
    rw [length_cutAt] at hi
    simp only [Nat.zero_add]
    exact x_piece (by simpa [xCuts] using hi)

/-- **`verify_lean_xmss`'s statements hold as its reference commands**: whenever they hold of `σ`
before `rest`, `rest` holds, the names' words satisfy `xmssRef`, and the starting names take their
values' words. -/
theorem xmss_fwd {σ : Val} {rest : List Stmt} {next : Prop} {kret : List E → Prop}
    (hb : Stmt.HoldsList C rd σ (xSeg ++ rest) next kret) :
    Stmt.HoldsList C rd σ rest next kret ∧ Cmd.SatList rd (xMap.rho σ) xmssRef ∧
      ∀ p ∈ xPreOwners, xMap.rho σ p.2 = σ (.n p.1) := by
  have hK0 : xMap.Known σ 0 := ⟨fun _ _ => Map.rho_owner (m := xMap) x_distinct σ, fun k hk => by simp at hk⟩
  obtain ⟨hK, -⟩ := Map.uses_fwd (m := xMap) x_pre.1 hK0
  rw [← flatten_cutAt xCuts xSeg] at hb
  obtain ⟨h1, h2⟩ := segs_fwd xMap 0 _ _ x_segs hK hb
  refine ⟨h1, by rwa [flatten_cutAt] at h2, fun p hp => ?_⟩
  have := List.all_eq_true.mp x_pre.2 p hp
  split at this
  · rename_i x he
    rw [← of_decide_eq_true this]
    exact Map.rho_owner (m := xMap) x_distinct σ he
  · cases this

/-- **`verify_lean_xmss`'s statements, backward**: names satisfying `xmssRef` make the statements
hold of their values' words (`Map.sig`) before any `rest` that does. -/
theorem xmss_bwd {ρ : XName → E} {rest : List Stmt} {next : Prop} {kret : List E → Prop}
    (hs : Cmd.SatList rd ρ xmssRef) (hr : Stmt.HoldsList C rd (xMap.sig ρ) rest next kret) :
    Stmt.HoldsList C rd (xMap.sig ρ) (xSeg ++ rest) next kret := by
  rw [← flatten_cutAt xCuts xSeg]
  exact segs_bwd xMap 0 _ _ x_segs (by rwa [flatten_cutAt]) hr

/-- The starting values' words are their names'. -/
theorem xmss_sig_pre {ρ : XName → E} : ∀ p ∈ xPreOwners, xMap.sig ρ (.n p.1) = ρ p.2 := by
  intro p hp
  have := List.all_eq_true.mp x_pre.2 p hp
  split at this
  · rename_i x he
    rw [← of_decide_eq_true this]
    show (xMap.e p.1).1.eval ρ = ρ x
    rw [he]
    rfl
  · cases this

end
end LeanVM.Guest.B1.Sig
