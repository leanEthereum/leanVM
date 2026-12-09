/-
  LeanVM.Guest.B1.Sig.XmssLinksAll

  `verify_lean_xmss`'s statements in `main_loop2` are its reference commands: the pieces of its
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

`xmss_fwd`: whenever `xSeg` holds of a valuation `σ` before the rest of `main_loop2`'s body, the
rest holds, and the names' words (`Map.rho σ` of `xMap`, each name its owner's word) satisfy
`xmssRef`, the starting names (`xPreNames`) taking their values' words (`xPre`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

public section

variable {X : Type} [DecidableEq X] [Coded X] (m : Map X)

/-- Pieces of a block, each answering its commands exactly from the known values `K` (the first) or
`Kc` (the others), leaving those of `Kc` known, each without calls. -/
def SegsOk (Kc : ℕ) : ℕ → List (List Stmt) → List (List (Cmd X)) → Prop
  | _, [], [] => True
  | K, p :: P, q :: Q => (m.segOk K Kc p q && Cmd.noCalls q) = true ∧ SegsOk Kc Kc P Q
  | _, _, _ => False

omit [Coded X] in
theorem segsOk_of {Kc : ℕ} : ∀ (n K : ℕ) (P : List (List Stmt)) (Q : List (List (Cmd X))),
    P.length = n → Q.length = n →
    (∀ i < n, (m.segOk (if i = 0 then K else Kc) Kc (P.getD i []) (Q.getD i []) &&
      Cmd.noCalls (Q.getD i [])) = true) →
    SegsOk m Kc K P Q
  | 0, _, [], [], _, _, _ => trivial
  | n + 1, K, p :: P, q :: Q, hP, hQ, hs =>
    ⟨by simpa using hs 0 (by omega), segsOk_of n Kc P Q (by simpa using hP) (by simpa using hQ)
      fun i hi => by simpa using hs (i + 1) (by omega)⟩

variable {C : CallRel} {rd : Reader}

omit [Coded X] in
/-- **Pieces that check hold as their commands**: from the known values, the rest of the body
holds and the names' words satisfy the commands. -/
theorem segs_fwd {σ : Val} {Kc : ℕ} {rest : List Stmt} {next : Prop} {kret : List E → Prop} :
    ∀ (K : ℕ) (P : List (List Stmt)) (Q : List (List (Cmd X))), SegsOk m Kc K P Q →
      m.Known σ K → Stmt.HoldsList C rd σ (P.flatten ++ rest) next kret →
      Stmt.HoldsList C rd σ rest next kret ∧ Cmd.SatList rd (m.rho σ) Q.flatten
  | _, [], [], _, _, hb => ⟨by simpa using hb, trivial⟩
  | K, p :: P, q :: Q, h, hK, hb => by
    obtain ⟨hs, hr⟩ := h
    obtain ⟨hs, hnc⟩ := (Bool.and_eq_true _ _).mp hs
    unfold Map.segOk at hs
    split at hs
    · rename_i k hk
      have hkc : k &&& Kc = Kc := by simpa using hs
      rw [List.flatten_cons, List.append_assoc, holdsList_append] at hb
      obtain ⟨hK', hn, i⟩ := Map.stmts_fwd (m := m) kret p _ _ _ _ _ hk hK hb
      have hKc : m.Known σ Kc := ⟨hK'.1, fun j hj => hK'.2 j (by
        rw [← hkc, Nat.testBit_and] at hj; exact ((Bool.and_eq_true _ _).mp hj).1)⟩
      obtain ⟨h1, h2⟩ := segs_fwd Kc P Q hr hKc hn
      refine ⟨h1, ?_⟩
      rw [List.flatten_cons, Cmd.satList_append]
      exact ⟨(Cmd.satListC_iff q (Cmd.callsOk_of_noCalls q hnc)).mp (i Cmd.satListC_nil), h2⟩
    · cases hs
  | _, [], _ :: _, h, _, _ | _, _ :: _, [], h, _, _ => h.elim

omit [Coded X] in
/-- **Pieces that check, backward**: commands that hold make the pieces hold of the words' values
(`Map.sig`) before any `rest` that does. -/
theorem segs_bwd {ρ : X → E} {Kc : ℕ} {rest : List Stmt} {next : Prop} {kret : List E → Prop} :
    ∀ (K : ℕ) (P : List (List Stmt)) (Q : List (List (Cmd X))), SegsOk m Kc K P Q →
      Cmd.SatList rd ρ Q.flatten → Stmt.HoldsList C rd (m.sig ρ) rest next kret →
      Stmt.HoldsList C rd (m.sig ρ) (P.flatten ++ rest) next kret
  | _, [], [], _, _, hr => by simpa using hr
  | K, p :: P, q :: Q, h, hs, hr => by
    obtain ⟨hs0, hrP⟩ := h
    obtain ⟨hs0, hnc⟩ := (Bool.and_eq_true _ _).mp hs0
    unfold Map.segOk at hs0
    split at hs0
    · rename_i k hk
      rw [List.flatten_cons, Cmd.satList_append] at hs
      rw [List.flatten_cons, List.append_assoc, holdsList_append]
      exact Map.stmts_bwd (m := m) kret p _ _ _ _ _ hk
        ((Cmd.satListC_iff q (Cmd.callsOk_of_noCalls q hnc)).mpr hs.1)
        fun _ => segs_bwd Kc P Q hrP hs.2 hr
    · cases hs0
  | _, [], _ :: _, h, _, _ | _, _ :: _, [], h, _, _ => h.elim

private theorem x_piece {i : ℕ} (hi : i < 23) : xPiece i = true := by
  interval_cases i
  exacts [x_piece_0, x_piece_1, x_piece_2, x_piece_3, x_piece_4, x_piece_5, x_piece_6, x_piece_7,
    x_piece_8, x_piece_9, x_piece_10, x_piece_11, x_piece_12, x_piece_13, x_piece_14, x_piece_15,
    x_piece_16, x_piece_17, x_piece_18, x_piece_19, x_piece_20, x_piece_21, x_piece_22]

/-- The pieces, together. -/
theorem x_segs : SegsOk xMap xKc xK0 (cutAt xCuts xSeg) (cutAt xRefCuts xmssRef) :=
  segsOk_of xMap 23 _ _ _ (by rw [length_cutAt]; rfl) (by rw [length_cutAt]; rfl)
    fun _ hi => x_piece hi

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
  obtain ⟨h1, h2⟩ := segs_fwd xMap xK0 _ _ x_segs hK hb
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
  exact segs_bwd xMap xK0 _ _ x_segs (by rwa [flatten_cutAt]) hr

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
