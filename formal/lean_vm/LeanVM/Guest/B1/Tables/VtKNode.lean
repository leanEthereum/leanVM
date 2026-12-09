/-
  LeanVM.Guest.B1.Tables.VtKNode

  `verify_tables`' and its table sumcheck's nodes at every re-choice of their token values and temporaries
  (`KNode`).
-/

module

public import LeanVM.Guest.B1.Fs.PermKNode
public import LeanVM.Guest.B1.Tables.VtKeccak
import LeanVM.Guest.B1.Tables.VtKeccakT
import LeanVM.Guest.B1.Tables.VtLoopKeccakT

/-!
# `verify_tables`, `KNode`

Both nodes' `KECCAK`s are chains of permutations (`vtChains`, `vtLoop0Chains`): `knode_chains` on a decoration of
the chains from `S`, their data words written, when the values their data facts read are neither tokens nor
temporaries and the chains' tokens are tokens.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol.KeccakHash LeanVM.Guest.B1

@[expose] public section

variable {tk : FnId → V → Bool} {σ : Val} {sp : V → KeccakState} {S : ℕ → KeccakState}

theorem vt_not_free : fn_idx% «verify_tables» ∉ freeFns := by decide

theorem vtL0_not_free : fn_idx% «verify_tables_loop0» ∉ freeFns := by decide

/-- **`verify_tables` is `KNode`** on a decoration of its chains from `S`, its chains' data words written. -/
theorem verify_tables_knode
    (hkeep : ∀ v ∈ permKeep [] vtChains, tk fn_idx% «verify_tables» v = false ∧
      v ∉ coreProgram.temps fn_idx% «verify_tables»)
    (htok : ∀ p ∈ vtChains.flatten, tk fn_idx% «verify_tables» p.tok = true ∧
      tk fn_idx% «verify_tables» p.t' = true)
    (hd : ChainsData σ S vtChains) (hsp : ChainsSp sp σ S vtChains) :
    KNode coreProgram tk fn_idx% «verify_tables» σ sp [] :=
  knode_chains find_vtT vt_not_free vtChains_ok hkeep htok
    (fun _ _ _ _ _ _ _ _ _ _ ha => absurd ha List.not_mem_nil) (fun _ _ ha => absurd ha List.not_mem_nil) hd hsp

/-- **An iteration of the table sumcheck is `KNode`** on a decoration of its chain from `S`, its data words
written. -/
theorem verify_tables_loop0_knode
    (hkeep : ∀ v ∈ permKeep [] vtLoop0Chains, tk fn_idx% «verify_tables_loop0» v = false ∧
      v ∉ coreProgram.temps fn_idx% «verify_tables_loop0»)
    (htok : ∀ p ∈ vtLoop0Chains.flatten, tk fn_idx% «verify_tables_loop0» p.tok = true ∧
      tk fn_idx% «verify_tables_loop0» p.t' = true)
    (hd : ChainsData σ S vtLoop0Chains) (hsp : ChainsSp sp σ S vtLoop0Chains) :
    KNode coreProgram tk fn_idx% «verify_tables_loop0» σ sp [] :=
  knode_chains find_l10 vtL0_not_free vtLoop0Chains_ok hkeep htok
    (fun _ _ _ _ _ _ _ _ _ _ ha => absurd ha List.not_mem_nil) (fun _ _ ha => absurd ha List.not_mem_nil) hd hsp

end
end LeanVM.Guest.B1.Tables
