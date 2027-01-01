/-
  LeanVM.Guest.B1.Sig.SphincsLinksAll

  `verify_lean_sphincs`'s statements in `main_loop4` are its reference commands: the pieces of its
  link, assembled.
-/

module

import LeanVM.Guest.B1.Sig.SphincsLinks0
import LeanVM.Guest.B1.Sig.SphincsLinks1
import LeanVM.Guest.B1.Sig.SphincsLinks2
import LeanVM.Guest.B1.Sig.SphincsLinks3
import LeanVM.Guest.B1.Sig.SphincsLinks4
import LeanVM.Guest.B1.Sig.SphincsLinks5
public import LeanVM.Guest.B1.Sig.SphincsLinks
import LeanVM.Guest.B1.Sig.Segments
import LeanVM.Core.Lemmas
import Mathlib.Tactic.IntervalCases

/-!
# `verify_lean_sphincs`, linked

`sphincs_fwd`: whenever `sphSeg` holds of a valuation `σ` before the rest of `main_loop4`'s body,
under a call relation `C`, the rest holds, and the names' words (`Map.rho σ` of `sphMap`, each name
its owner's word) satisfy `sphincsRef` with each call of `sp_layer` read as `C`'s
(`Cmd.SatListC`), the starting names (`spPreNames`) taking their values' words (`sphPre`).
`sphincs_calls`: so each layer's call is in `C` at the names' words. `sphincs_fwd_layer`: where `C`
relates `sp_layer`'s words as `spLayerR` does, they satisfy `sphincsRef` itself (`Cmd.SatList`);
`sphincs_fwd_le`: so do they where `C`'s calls of `sp_layer` are in `spLayerR`. `sphincs_bwd`,
`sphincs_bwd_layer`: names satisfying the commands make the statements hold of their values' words
(`Map.sig`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref

public section

variable {C : CallRel} {rd : Reader}

private theorem sph_piece {i : ℕ} (hi : i < sphN) : sphPiece i = true := by
  interval_cases i
  exacts [sph_piece_0, sph_piece_1, sph_piece_2, sph_piece_3, sph_piece_4, sph_piece_5, sph_piece_6,
    sph_piece_7, sph_piece_8, sph_piece_9, sph_piece_10, sph_piece_11]

/-- The pieces, together. -/
private theorem sph_link : SegLink sphMap (fun i => sphKs.getD i 0) sphPre sphPreOwners (cutAt sphCuts sphSeg)
    (cutAt sphRefCuts sphincsRef) :=
  ⟨sph_distinct, sph_pre.1, sph_pre.2, segsOk_of sphMap _ sphN 0 _ _ (by rw [length_cutAt]; rfl)
    (by rw [length_cutAt]; rfl) fun i hi => by rw [Nat.zero_add]; exact sph_piece hi⟩

/-- **`verify_lean_sphincs`'s statements hold as its reference commands**: whenever they hold of
`σ` before `rest`, `rest` holds, the names' words satisfy `sphincsRef` (calls under `C`), and the
starting names take their values' words. -/
theorem sphincs_fwd {σ : Val} {rest : List Stmt} {next : Prop} {kret : List E → Prop}
    (hb : Stmt.HoldsList C rd σ (sphSeg ++ rest) next kret) :
    Stmt.HoldsList C rd σ rest next kret ∧ Cmd.SatListC C rd (sphMap.rho σ) sphincsRef ∧
      ∀ p ∈ sphPreOwners, sphMap.rho σ p.2 = σ (.n p.1) := by
  rw [← flatten_cutAt sphCuts sphSeg] at hb
  have h := sph_link.fwd hb
  rwa [flatten_cutAt] at h

/-- `sphincsRef` around its layers' calls. -/
private theorem sph_ref_split : sphincsRef = (spPrologue ++ unroll 0 spTrees spForsTree ++ spForsKey) ++
    ([spLayerCall 0, .match_ (sv (.win 0)) ((List.range 32).map (spLowArm 0)), spLayerCall 1,
      .match_ (sv (.win 1)) ((List.range 32).map (spLowArm 1)), spLayerCall 2] ++
    (unroll 0 3 (fun w => [Cmd.match_ (sv (.win (w + 2)))
      ((List.range (spWinArms (w + 2))).map (spTopArm w))]) ++ spDigest)) := by
  simp only [sphincsRef, spLayers, List.append_assoc]

/-- The pointer and the window table are the first starting values. -/
private theorem sph_pre_take : sphPreOwners.take 2 = [(sphSigner.idx, .signer), (sphBb.idx, .bb)] := rfl

private theorem sph_signer_mem : (sphSigner.idx, SphName.signer) ∈ sphPreOwners :=
  List.mem_of_mem_take (by rw [sph_pre_take]; exact List.mem_cons_self ..)

private theorem sph_bb_mem : (sphBb.idx, SphName.bb) ∈ sphPreOwners :=
  List.mem_of_mem_take (by rw [sph_pre_take]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- A layer's call command holds as its call. -/
private theorem sph_call_sat {ρ : SphName → E} {l : ℕ} (h : Cmd.SatC C rd ρ (spLayerCall l)) :
    C fn_idx% «sp_layer» ((spLayerArgs l).map (Tm.eval ρ)) ((spLayerRetNames l).map ρ) := by
  simp only [spLayerCall, Cmd.SatC, List.map_map] at h
  exact h

/-- The pointer's and the window table's names take their values' words. -/
private theorem sph_pre_two {ρ : SphName → E} {σ : Val} (h : ∀ p ∈ sphPreOwners, ρ p.2 = σ (.n p.1)) :
    ρ .signer = σ sphSigner ∧ ρ .bb = σ sphBb :=
  ⟨h _ sph_signer_mem, h _ sph_bb_mem⟩

/-- **Each layer's call holds** at the names' words, under `C`. -/
theorem sphincs_calls {σ : Val} {rest : List Stmt} {next : Prop} {kret : List E → Prop}
    (hb : Stmt.HoldsList C rd σ (sphSeg ++ rest) next kret) :
    ∀ l < 3, C fn_idx% «sp_layer» ((spLayerArgs l).map (Tm.eval (sphMap.rho σ)))
      ((spLayerRetNames l).map (sphMap.rho σ)) := by
  have h := (sphincs_fwd hb).2.1
  rw [sph_ref_split] at h
  obtain ⟨-, h⟩ := (Cmd.satListC_append _ _).mp h
  obtain ⟨⟨h0, -, h1, -, h2, -⟩, -⟩ := (Cmd.satListC_append _ _).mp h
  intro l hl
  interval_cases l
  exacts [sph_call_sat h0, sph_call_sat h1, sph_call_sat h2]

/-- **`verify_lean_sphincs`'s statements, backward**: names satisfying `sphincsRef` (calls under
`C`) make the statements hold of their values' words before any `rest` that does. -/
theorem sphincs_bwd {ρ : SphName → E} {rest : List Stmt} {next : Prop} {kret : List E → Prop}
    (hs : Cmd.SatListC C rd ρ sphincsRef) (hr : Stmt.HoldsList C rd (sphMap.sig ρ) rest next kret) :
    Stmt.HoldsList C rd (sphMap.sig ρ) (sphSeg ++ rest) next kret := by
  rw [← flatten_cutAt sphCuts sphSeg]
  exact sph_link.bwd (by rwa [flatten_cutAt]) hr

/-- The pointer's word is its name's. -/
theorem sphincs_sig_signer {ρ : SphName → E} : sphMap.sig ρ sphSigner = ρ .signer :=
  sph_link.sig_pre sph_signer_mem

/-- The window table's word is its name's. -/
theorem sphincs_sig_bb {ρ : SphName → E} : sphMap.sig ρ sphBb = ρ .bb :=
  sph_link.sig_pre sph_bb_mem

/-- The commands call nothing but `sp_layer`, whose relation is `spLayerR`: they mean their core
function's statements wherever `C` relates `sp_layer`'s words as `spLayerR` does. -/
theorem sphincs_callsOk (hC : ∀ args rets, C fn_idx% «sp_layer» args rets ↔ spLayerR rd args rets) :
    Cmd.CallsOk C rd sphincsRef := by
  have h1 : Cmd.noCalls (spPrologue ++ unroll 0 spTrees spForsTree ++ spForsKey) = true := by
    decide +kernel
  have h2 : Cmd.noCalls (unroll 0 3 (fun w => [Cmd.match_ (sv (.win (w + 2)))
      ((List.range (spWinArms (w + 2))).map (spTopArm w))]) ++ spDigest) = true := by
    decide +kernel
  have a0 : Cmd.noCallsArms ((List.range 32).map (spLowArm 0)) = true := by decide +kernel
  have a1 : Cmd.noCallsArms ((List.range 32).map (spLowArm 1)) = true := by decide +kernel
  rw [sph_ref_split]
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
      sphMap.rho σ .signer = σ sphSigner ∧ sphMap.rho σ .bb = σ sphBb := by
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
  exact ⟨(sphincs_fwd hb).1, h2, sph_pre_two h3⟩

/-- **`sphincs_bwd`, `sp_layer` read as its reference function**. -/
theorem sphincs_bwd_layer (hC : ∀ args rets, C fn_idx% «sp_layer» args rets ↔ spLayerR rd args rets)
    {ρ : SphName → E} {rest : List Stmt} {next : Prop} {kret : List E → Prop}
    (hs : Cmd.SatList rd ρ sphincsRef) (hr : Stmt.HoldsList C rd (sphMap.sig ρ) rest next kret) :
    Stmt.HoldsList C rd (sphMap.sig ρ) (sphSeg ++ rest) next kret :=
  sphincs_bwd ((Cmd.satListC_iff _ (sphincs_callsOk hC)).mpr hs) hr

end
end LeanVM.Guest.B1.Sig
