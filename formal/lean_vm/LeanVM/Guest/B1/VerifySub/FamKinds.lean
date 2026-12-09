/-
  LeanVM.Guest.B1.VerifySub.FamKinds

  The kinds hypotheses of `verify_sub`'s families' `KNode` lemmas on the guest's token values (`guestTk`).
-/

module

public import LeanVM.Guest.B1.VerifySub.SubKNode
public import LeanVM.Guest.B1.Tables.VtKNode
public import LeanVM.Guest.B1.Shift.ShiftKNode
public import LeanVM.Guest.B1.Gkr.GkrKNode
public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs

/-!
# Kinds on the guest

For each `KNode` lemma of `verify_sub`, `verify_tables` (and its table sumcheck), `verify_shift`, `gkr_layer` (and
its loops) and `verify_bus_gkr`: the values its data facts read are neither the guest's token values nor
temporaries, its chains' tokens are token values. Each by the kernel.
-/

namespace LeanVM.Guest.B1

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec LeanVM.Guest.B1.Tables
open LeanVM.Guest.B1.VerifySub

@[expose] public section

theorem vs_keep_guest : ∀ v ∈ vsKeep, guestTk fn_idx% «verify_sub» v = false ∧
    v ∉ coreProgram.temps fn_idx% «verify_sub» := by decide +kernel

theorem vs_tok_guest : ∀ p ∈ vsChains.flatten, guestTk fn_idx% «verify_sub» p.tok = true ∧
    guestTk fn_idx% «verify_sub» p.t' = true := by decide +kernel

theorem vt_keep_guest : ∀ v ∈ permKeep [] vtChains, guestTk fn_idx% «verify_tables» v = false ∧
    v ∉ coreProgram.temps fn_idx% «verify_tables» := by decide +kernel

theorem vt_tok_guest : ∀ p ∈ vtChains.flatten, guestTk fn_idx% «verify_tables» p.tok = true ∧
    guestTk fn_idx% «verify_tables» p.t' = true := by decide +kernel

theorem vtL0_keep_guest : ∀ v ∈ permKeep [] vtLoop0Chains, guestTk fn_idx% «verify_tables_loop0» v = false ∧
    v ∉ coreProgram.temps fn_idx% «verify_tables_loop0» := by decide +kernel

theorem vtL0_tok_guest : ∀ p ∈ vtLoop0Chains.flatten, guestTk fn_idx% «verify_tables_loop0» p.tok = true ∧
    guestTk fn_idx% «verify_tables_loop0» p.t' = true := by decide +kernel

theorem vsh_keep_guest : ∀ v ∈ permKeep [] vshChains, guestTk fn_idx% «verify_shift» v = false ∧
    v ∉ coreProgram.temps fn_idx% «verify_shift» := by decide +kernel

theorem vsh_tok_guest : ∀ p ∈ vshChains.flatten, guestTk fn_idx% «verify_shift» p.tok = true ∧
    guestTk fn_idx% «verify_shift» p.t' = true := by decide +kernel

theorem gkrLayer_keep_guest : ∀ q ∈ gkrLayerFam, ∀ v ∈ permKeep q.ext q.cs, guestTk q.f v = false ∧
    v ∉ coreProgram.temps q.f := by decide +kernel

theorem gkrLayer_tok_guest : ∀ q ∈ gkrLayerFam, ∀ p ∈ q.cs.flatten, guestTk q.f p.tok = true ∧
    guestTk q.f p.t' = true := by decide +kernel

theorem gkrLayerLoop_keep_guest : ∀ q ∈ gkrLayerLoopFam, ∀ v ∈ permKeep q.ext q.cs, guestTk q.f v = false ∧
    v ∉ coreProgram.temps q.f := by decide +kernel

theorem gkrLayerLoop_tok_guest : ∀ q ∈ gkrLayerLoopFam, ∀ p ∈ q.cs.flatten, guestTk q.f p.tok = true ∧
    guestTk q.f p.t' = true := by decide +kernel

theorem vbg_keep_guest : ∀ v ∈ vbgKeep, guestTk fn_idx% «verify_bus_gkr» v = false ∧
    v ∉ coreProgram.temps fn_idx% «verify_bus_gkr» := by decide +kernel

theorem vbg_tok_guest : ∀ p ∈ vbgAll.flatten, guestTk fn_idx% «verify_bus_gkr» p.tok = true ∧
    guestTk fn_idx% «verify_bus_gkr» p.t' = true := by decide +kernel

end
end LeanVM.Guest.B1
