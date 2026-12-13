/-
  Guest.Functions.Sig.SpLayerLinksAll

  `sp_layer`'s compiled function is its reference function: the pieces of its link, assembled, and
  a call of it at a frame map.
-/

module

import Guest.Functions.Sig.SpLayerLinks0
import Guest.Functions.Sig.SpLayerLinks1
import Guest.Functions.Sig.SpLayerLinks2
import Guest.Functions.Sig.SpLayerLinks3
public import Guest.Functions.Sig.SpLayerLinks
public import Guest.Functions.Main.FramesP
public import Guest.Data.NameStrings
import Mathlib.Tactic.IntervalCases

/-!
# `sp_layer`, linked

`sp_layer_fwd`, `sp_layer_bwd` and `sp_layer_sem_iff` are what the pieces of `SpLayerLinks0` to
`SpLayerLinks3` give (`Map.pieces_fwd_at`, `Map.pieces_bwd_at`, `Map.pieces_sem_iff`), at any
reader. `sp_layer_frame`: a call of `sp_layer` under a call relation that unfolds at a frame map
`V` is its reference function at the names of its frame's valuation, `slMap.rho (V f args rets)`;
`sp_layer_call`: so the call's words are in `spLayerR`.
-/

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open Common.Parameters

public section

private theorem sl_piece {i : ℕ} (hi : i < 9) : slPiece i = true := by
  interval_cases i
  exacts [sl_piece_0, sl_piece_1, sl_piece_2, sl_piece_3, sl_piece_4, sl_piece_5, sl_piece_6,
    sl_piece_7, sl_piece_8]

/-- The pieces, together. -/
theorem sl_pieces : slMap.Pieces slKc spLayerRef.rets slK0 (cutAt slCuts Fn.«sp_layer».core.body)
    (cutAt slRefCuts spLayerRef.body) :=
  Map.pieces_of 9 _ _ _ (length_cutAt _ _) (length_cutAt _ _)
    (fun _ hi => (slPiece_parts (sl_piece hi)).1)
    (show slMap.body slKc _ _ _ = true from (slPieceLast_parts sl_piece_last).1)

private theorem callsOk_flatten {C : CallRel} {rd : Reader} :
    ∀ Q : List (List (Cmd LName)), (∀ i < Q.length, Cmd.noCalls (Q.getD i []) = true) →
      Cmd.CallsOk C rd Q.flatten
  | [], _ => trivial
  | q :: Q, h => by
    rw [List.flatten_cons, Cmd.callsOk_append]
    exact ⟨Cmd.callsOk_of_noCalls q (by simpa using h 0 (by simp)),
      callsOk_flatten Q fun i hi => by simpa using h (i + 1) (by simpa using hi)⟩

/-- `spLayerRef` calls nothing. -/
theorem sl_calls {C : CallRel} {rd : Reader} : Cmd.CallsOk C rd spLayerRef.body := by
  rw [← flatten_cutAt slRefCuts spLayerRef.body]
  refine callsOk_flatten _ fun i hi => ?_
  rw [length_cutAt] at hi
  by_cases h : i < 9
  · exact (slPiece_parts (sl_piece h)).2
  · obtain rfl : i = 9 := by have : slRefCuts.length = 9 := rfl; omega
    exact (slPieceLast_parts sl_piece_last).2

/-- **A valuation of `sp_layer`'s body is one of its reference function's names.** -/
theorem sp_layer_fwd {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop}
    (hb : Stmt.HoldsList C rd σ Fn.«sp_layer».core.body False kret) :
    ∃ ρ : LName → E, Fn.«sp_layer».core.params.map σ = spLayerRef.params.map ρ ∧
      Cmd.SatList rd ρ spLayerRef.body ∧ kret (spLayerRef.rets.map (Tm.eval ρ)) := by
  obtain ⟨h1, -, h3, h4⟩ := Map.pieces_fwd_at (pos := []) sl_distinct sl_params.1
    (Tm.eqbs_sound sl_params.2) (flatten_cutAt _ _).symm (flatten_cutAt _ _).symm sl_pieces rfl hb
    sl_calls
  exact ⟨_, h1, h3, h4⟩

/-- **A valuation of `sp_layer`'s reference function's names is one of its body.** -/
theorem sp_layer_bwd {C : CallRel} {rd : Reader} {ρ : LName → E}
    (hsat : Cmd.SatList rd ρ spLayerRef.body) :
    ∃ σ : Val, Fn.«sp_layer».core.params.map σ = spLayerRef.params.map ρ ∧
      Stmt.HoldsList C rd σ Fn.«sp_layer».core.body False (· = spLayerRef.rets.map (Tm.eval ρ)) := by
  obtain ⟨h1, -, h3⟩ := Map.pieces_bwd_at (C := C) (pos := [])
    (kret := (· = spLayerRef.rets.map (Tm.eval ρ))) (Tm.eqbs_sound sl_params.2)
    (flatten_cutAt _ _).symm (flatten_cutAt _ _).symm sl_pieces rfl hsat rfl sl_calls
  exact ⟨_, h1, h3⟩

/-- **`sp_layer`'s core IR is its reference function**: the same relation, at any reader. -/
theorem sp_layer_sem_iff {C : CallRel} {rd : Reader} (args rets : List E) :
    Fn.«sp_layer».core.Sem C rd args rets ↔ spLayerR rd args rets :=
  Map.pieces_sem_iff sl_distinct sl_params.1 (Tm.eqbs_sound sl_params.2) (flatten_cutAt _ _).symm
    (flatten_cutAt _ _).symm sl_pieces args rets sl_calls

/-- **A call of `sp_layer` at a frame map**: under a call relation that unfolds at `V` in a program
where `sp_layer` is its core function, the frame's names hold the arguments, the commands and the
return words. -/
theorem sp_layer_frame {P : Program} {C : CallRel} {rd : Reader} {V : Functions.FrameMap}
    (hP : P.find? fn_idx% «sp_layer» = some Fn.«sp_layer».core) (hU : Functions.UnfoldsVP P rd C V)
    {args rets : List E} (h : C fn_idx% «sp_layer» args rets) :
    spLayerRef.params.map (slMap.rho (V fn_idx% «sp_layer» args rets)) = args ∧
      Cmd.SatList rd (slMap.rho (V fn_idx% «sp_layer» args rets)) spLayerRef.body ∧
      spLayerRef.rets.map (Tm.eval (slMap.rho (V fn_idx% «sp_layer» args rets))) = rets := by
  obtain ⟨fn, hf, hpar, hb⟩ := hU _ _ _ h
  rw [hP, Option.some.injEq] at hf
  subst hf
  obtain ⟨h1, -, h3, h4⟩ := Map.pieces_fwd_at (pos := []) sl_distinct sl_params.1
    (Tm.eqbs_sound sl_params.2) (flatten_cutAt _ _).symm (flatten_cutAt _ _).symm sl_pieces rfl hb
    sl_calls
  exact ⟨h1.symm.trans hpar, h3, h4⟩

/-- **A call of `sp_layer` is in its reference function's relation**, at a frame map. -/
theorem sp_layer_call {P : Program} {C : CallRel} {rd : Reader} {V : Functions.FrameMap}
    (hP : P.find? fn_idx% «sp_layer» = some Fn.«sp_layer».core) (hU : Functions.UnfoldsVP P rd C V)
    {args rets : List E} (h : C fn_idx% «sp_layer» args rets) : spLayerR rd args rets :=
  let ⟨h1, h2, h3⟩ := sp_layer_frame hP hU h
  ⟨_, h1, h2, h3⟩

end
end LeanVM.Guest.Functions.Sig
