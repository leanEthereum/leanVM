/-
  LeanVM.Guest.B1.Sig.SphincsLinksAll

  `verify_lean_sphincs`'s statements in `main_loop3` are its reference commands: the pieces of its
  link, assembled.
-/

module

import LeanVM.Guest.B1.Sig.SphincsLinks0
import LeanVM.Guest.B1.Sig.SphincsLinks1
import LeanVM.Guest.B1.Sig.SphincsLinks2
public import LeanVM.Guest.B1.Sig.SphincsLinks
import LeanVM.Guest.CoreLemmas
import Mathlib.Tactic.IntervalCases

/-!
# `verify_lean_sphincs`, linked

`sphincs_fwd`: whenever `sphSeg` holds of a valuation `σ` before the rest of `main_loop3`'s body,
under a call relation `C`, the rest holds, and the names' words (`Map.rho σ` of `sphMap`, each name
its owner's word) satisfy `sphincsRef` with each call of `sp_layer` read as `C`'s
(`Cmd.SatListC`), the starting names (`spPreNames`) taking their values' words (`sphPre`).
`sphincs_fwd_layer`: where `C` relates `sp_layer`'s words as `spLayerR` does, they satisfy
`sphincsRef` itself (`Cmd.SatList`); `sphincs_fwd_le`: so do they where `C`'s calls of `sp_layer` are
in `spLayerR`. `sphincs_bwd`, `sphincs_bwd_layer`: names satisfying the
commands make the statements hold of their values' words (`Map.sig`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

public section

variable {X : Type} [DecidableEq X] [Coded X] (m : Map X)

/-- Pieces of a block, calls allowed, each answering its commands exactly from the known values
`K` (the first) or `Kc` (the others), leaving those of `Kc` known. -/
def SegsOkC (Kc : ℕ) : ℕ → List (List Stmt) → List (List (Cmd X)) → Prop
  | _, [], [] => True
  | K, p :: P, q :: Q => m.segOk K Kc p q = true ∧ SegsOkC Kc Kc P Q
  | _, _, _ => False

omit [Coded X] in
theorem segsOkC_of {Kc : ℕ} : ∀ (n K : ℕ) (P : List (List Stmt)) (Q : List (List (Cmd X))),
    P.length = n → Q.length = n →
    (∀ i < n, m.segOk (if i = 0 then K else Kc) Kc (P.getD i []) (Q.getD i []) = true) →
    SegsOkC m Kc K P Q
  | 0, _, [], [], _, _, _ => trivial
  | n + 1, K, p :: P, q :: Q, hP, hQ, hs =>
    ⟨by simpa using hs 0 (by omega), segsOkC_of n Kc P Q (by simpa using hP) (by simpa using hQ)
      fun i hi => by simpa using hs (i + 1) (by omega)⟩

variable {C : CallRel} {rd : Reader}

omit [Coded X] in
/-- **Pieces that check hold as their commands**, calls under `C`: from the known values, the rest
of the body holds and the names' words satisfy the commands. -/
theorem segsC_fwd {σ : Val} {Kc : ℕ} {rest : List Stmt} {next : Prop} {kret : List E → Prop} :
    ∀ (K : ℕ) (P : List (List Stmt)) (Q : List (List (Cmd X))), SegsOkC m Kc K P Q →
      m.Known σ K → Stmt.HoldsList C rd σ (P.flatten ++ rest) next kret →
      Stmt.HoldsList C rd σ rest next kret ∧ Cmd.SatListC C rd (m.rho σ) Q.flatten
  | _, [], [], _, _, hb => ⟨by simpa using hb, trivial⟩
  | K, p :: P, q :: Q, h, hK, hb => by
    obtain ⟨hs, hr⟩ := h
    obtain ⟨k, hk, hkc⟩ := Map.segOk_eq (m := m) hs
    rw [List.flatten_cons, List.append_assoc, holdsList_append] at hb
    obtain ⟨hK', hn, i⟩ := Map.stmts_fwd (m := m) kret p _ _ _ _ _ hk hK hb
    obtain ⟨h1, h2⟩ := segsC_fwd Kc P Q hr (Map.known_mono (m := m) hkc hK') hn
    exact ⟨h1, by rw [List.flatten_cons, Cmd.satListC_append]; exact ⟨i Cmd.satListC_nil, h2⟩⟩
  | _, [], _ :: _, h, _, _ | _, _ :: _, [], h, _, _ => h.elim

omit [Coded X] in
/-- **Pieces that check, backward**, calls under `C`: commands that hold make the pieces hold of
the words' values (`Map.sig`) before any `rest` that does. -/
theorem segsC_bwd {ρ : X → E} {Kc : ℕ} {rest : List Stmt} {next : Prop} {kret : List E → Prop} :
    ∀ (K : ℕ) (P : List (List Stmt)) (Q : List (List (Cmd X))), SegsOkC m Kc K P Q →
      Cmd.SatListC C rd ρ Q.flatten → Stmt.HoldsList C rd (m.sig ρ) rest next kret →
      Stmt.HoldsList C rd (m.sig ρ) (P.flatten ++ rest) next kret
  | _, [], [], _, _, hr => by simpa using hr
  | K, p :: P, q :: Q, h, hs, hr => by
    obtain ⟨hs0, hrP⟩ := h
    obtain ⟨k, hk, -⟩ := Map.segOk_eq (m := m) hs0
    rw [List.flatten_cons, Cmd.satListC_append] at hs
    rw [List.flatten_cons, List.append_assoc, holdsList_append]
    exact Map.stmts_bwd (m := m) kret p _ _ _ _ _ hk hs.1 fun _ => segsC_bwd Kc P Q hrP hs.2 hr
  | _, [], _ :: _, h, _, _ | _, _ :: _, [], h, _, _ => h.elim

private theorem sph_piece {i : ℕ} (hi : i < sphN) : sphPiece i = true := by
  interval_cases i
  exacts [sph_piece_0, sph_piece_1, sph_piece_2, sph_piece_3, sph_piece_4, sph_piece_5, sph_piece_6]

/-- The pieces, together. -/
theorem sph_segs : SegsOkC sphMap sphKc sphK0 (cutAt sphCuts sphSeg) (cutAt sphRefCuts sphincsRef) :=
  segsOkC_of sphMap sphN _ _ _ (by rw [length_cutAt]; rfl) (by rw [length_cutAt]; rfl)
    fun _ hi => sph_piece hi

/-- The starting names' words are their values'. -/
private theorem sph_rho_pre (σ : Val) : ∀ p ∈ sphPreOwners, sphMap.rho σ p.2 = σ (.n p.1) := by
  intro p hp
  have := List.all_eq_true.mp sph_pre.2 p hp
  split at this
  · rename_i x he
    rw [← of_decide_eq_true this]
    exact Map.rho_owner (m := sphMap) sph_distinct σ he
  · cases this

/-- **`verify_lean_sphincs`'s statements hold as its reference commands**: whenever they hold of
`σ` before `rest`, `rest` holds, the names' words satisfy `sphincsRef` (calls under `C`), and the
starting names take their values' words. -/
theorem sphincs_fwd {σ : Val} {rest : List Stmt} {next : Prop} {kret : List E → Prop}
    (hb : Stmt.HoldsList C rd σ (sphSeg ++ rest) next kret) :
    Stmt.HoldsList C rd σ rest next kret ∧ Cmd.SatListC C rd (sphMap.rho σ) sphincsRef ∧
      ∀ p ∈ sphPreOwners, sphMap.rho σ p.2 = σ (.n p.1) := by
  have hK0 : sphMap.Known σ 0 :=
    ⟨fun _ _ => Map.rho_owner (m := sphMap) sph_distinct σ, fun k hk => by simp at hk⟩
  obtain ⟨hK, -⟩ := Map.uses_fwd (m := sphMap) sph_pre.1 hK0
  rw [← flatten_cutAt sphCuts sphSeg] at hb
  obtain ⟨h1, h2⟩ := segsC_fwd sphMap sphK0 _ _ sph_segs hK hb
  exact ⟨h1, by rwa [flatten_cutAt] at h2, sph_rho_pre σ⟩

/-- **`verify_lean_sphincs`'s statements, backward**: names satisfying `sphincsRef` (calls under
`C`) make the statements hold of their values' words before any `rest` that does. -/
theorem sphincs_bwd {ρ : SphName → E} {rest : List Stmt} {next : Prop} {kret : List E → Prop}
    (hs : Cmd.SatListC C rd ρ sphincsRef) (hr : Stmt.HoldsList C rd (sphMap.sig ρ) rest next kret) :
    Stmt.HoldsList C rd (sphMap.sig ρ) (sphSeg ++ rest) next kret := by
  rw [← flatten_cutAt sphCuts sphSeg]
  exact segsC_bwd sphMap sphK0 _ _ sph_segs (by rwa [flatten_cutAt]) hr

/-- The starting values' words are their names'. -/
theorem sphincs_sig_pre {ρ : SphName → E} : ∀ p ∈ sphPreOwners, sphMap.sig ρ (.n p.1) = ρ p.2 := by
  intro p hp
  have := List.all_eq_true.mp sph_pre.2 p hp
  split at this
  · rename_i x he
    rw [← of_decide_eq_true this]
    show (sphMap.e p.1).1.eval ρ = ρ x
    rw [he]
    rfl
  · cases this

/-- The commands call nothing but `sp_layer`, whose relation is `spLayerR`: they mean their core
function's statements wherever `C` relates `sp_layer`'s words as `spLayerR` does. -/
theorem sphincs_callsOk (hC : ∀ args rets, C fn_idx% «sp_layer» args rets ↔ spLayerR rd args rets) :
    Cmd.CallsOk C rd sphincsRef := by
  have h1 : Cmd.noCalls (spPrologue ++ unroll 0 spTrees spForsTree ++ spForsKey) = true := by
    decide +kernel
  have h2 : Cmd.noCalls (unroll 0 3 (fun w => [Cmd.match_ (sv (.win (w + 2)))
      ((List.range (spTopArms w)).map (spTopArm w))]) ++ spDigest) = true := by
    decide +kernel
  have a0 : Cmd.noCallsArms ((List.range 256).map (spLowArm 0)) = true := by decide +kernel
  have a1 : Cmd.noCallsArms ((List.range 32).map (spLowArm 1)) = true := by decide +kernel
  have he : sphincsRef = (spPrologue ++ unroll 0 spTrees spForsTree ++ spForsKey) ++
      ([spLayerCall 0, .match_ (sv (.win 0)) ((List.range 256).map (spLowArm 0)), spLayerCall 1,
        .match_ (sv (.win 1)) ((List.range 32).map (spLowArm 1)), spLayerCall 2] ++
      (unroll 0 3 (fun w => [Cmd.match_ (sv (.win (w + 2)))
        ((List.range (spTopArms w)).map (spTopArm w))]) ++ spDigest)) := by
    simp only [sphincsRef, spLayers, List.append_assoc]
  rw [he]
  refine (Cmd.callsOk_append _ _).mpr ⟨Cmd.callsOk_of_noCalls _ h1,
    (Cmd.callsOk_append _ _).mpr ⟨?_, Cmd.callsOk_of_noCalls _ h2⟩⟩
  simp only [Cmd.CallsOk, Cmd.CallOk, spLayerCall, and_true]
  exact ⟨hC, Cmd.callsOkArms_of_noCallsArms _ a0, hC, Cmd.callsOkArms_of_noCallsArms _ a1, hC⟩

/-- **`sphincs_fwd`, `sp_layer` read as its reference function**. -/
theorem sphincs_fwd_layer (hC : ∀ args rets, C fn_idx% «sp_layer» args rets ↔ spLayerR rd args rets)
    {σ : Val} {rest : List Stmt} {next : Prop} {kret : List E → Prop}
    (hb : Stmt.HoldsList C rd σ (sphSeg ++ rest) next kret) :
    Stmt.HoldsList C rd σ rest next kret ∧ Cmd.SatList rd (sphMap.rho σ) sphincsRef ∧
      ∀ p ∈ sphPreOwners, sphMap.rho σ p.2 = σ (.n p.1) := by
  obtain ⟨h1, h2, h3⟩ := sphincs_fwd hb
  exact ⟨h1, (Cmd.satListC_iff _ (sphincs_callsOk hC)).mp h2, h3⟩

/-- **`sphincs_fwd_layer` where `C`'s calls of `sp_layer` are in `spLayerR`**: `C` with `sp_layer`'s
relation widened to `spLayerR` relates it as `spLayerR` does. -/
theorem sphincs_fwd_le (hC : ∀ args rets, C fn_idx% «sp_layer» args rets → spLayerR rd args rets)
    {σ : Val} {rest : List Stmt} {next : Prop} {kret : List E → Prop}
    (hb : Stmt.HoldsList C rd σ (sphSeg ++ rest) next kret) :
    Stmt.HoldsList C rd σ rest next kret ∧ Cmd.SatList rd (sphMap.rho σ) sphincsRef ∧
      ∀ p ∈ sphPreOwners, sphMap.rho σ p.2 = σ (.n p.1) := by
  let C' : CallRel := fun f args rets => if f = fn_idx% «sp_layer» then spLayerR rd args rets else C f args rets
  have hle : CallRel.Le C C' := fun f args rets h => by
    show ite _ _ _
    split
    · rename_i e
      subst e
      exact hC args rets h
    · exact h
  have hC' : ∀ args rets, C' fn_idx% «sp_layer» args rets ↔ spLayerR rd args rets := fun _ _ => by
    simp only [C', ↓reduceIte]
  obtain ⟨-, h2, h3⟩ := sphincs_fwd_layer hC' (holdsList_mono hle _ id (fun _ h => h) hb)
  exact ⟨(sphincs_fwd hb).1, h2, h3⟩

/-- **`sphincs_bwd`, `sp_layer` read as its reference function**. -/
theorem sphincs_bwd_layer (hC : ∀ args rets, C fn_idx% «sp_layer» args rets ↔ spLayerR rd args rets)
    {ρ : SphName → E} {rest : List Stmt} {next : Prop} {kret : List E → Prop}
    (hs : Cmd.SatList rd ρ sphincsRef) (hr : Stmt.HoldsList C rd (sphMap.sig ρ) rest next kret) :
    Stmt.HoldsList C rd (sphMap.sig ρ) (sphSeg ++ rest) next kret :=
  sphincs_bwd ((Cmd.satListC_iff _ (sphincs_callsOk hC)).mpr hs) hr

end
end LeanVM.Guest.B1.Sig
