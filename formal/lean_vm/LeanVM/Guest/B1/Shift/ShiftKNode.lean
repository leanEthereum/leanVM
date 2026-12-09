/-
  LeanVM.Guest.B1.Shift.ShiftKNode

  `verify_shift`'s node at every re-choice of its token values and temporaries (`KNode`).
-/

module

public import LeanVM.Guest.B1.Fs.PermKNode
public import LeanVM.Guest.B1.Shift.ShiftKeccak
import LeanVM.Guest.B1.Common.Find

/-!
# `verify_shift`, `KNode`

Its `KECCAK`s are chains of permutations (`vshChains`): `knode_chains` on a decoration of the chains from `S`, their
data words written, when the values their data facts read are neither tokens nor temporaries and the chains'
tokens are tokens.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol.KeccakHash

@[expose] public section

theorem vsh_not_free : fn_idx% «verify_shift» ∉ freeFns := by decide

/-- **`verify_shift` is `KNode`** on a decoration of its chains from `S`, its chains' data words written. -/
theorem verify_shift_knode {tk : FnId → V → Bool} {σ : Val} {sp : V → KeccakState} {S : ℕ → KeccakState}
    (hkeep : ∀ v ∈ permKeep [] vshChains, tk fn_idx% «verify_shift» v = false ∧
      v ∉ coreProgram.temps fn_idx% «verify_shift»)
    (htok : ∀ p ∈ vshChains.flatten, tk fn_idx% «verify_shift» p.tok = true ∧ tk fn_idx% «verify_shift» p.t' = true)
    (hd : ChainsData σ S vshChains) (hsp : ChainsSp sp σ S vshChains) :
    KNode coreProgram tk fn_idx% «verify_shift» σ sp [] :=
  knode_chains (coreProgram_find?_at (j := idx% «verify_shift») rfl) vsh_not_free vshChains_ok hkeep htok
    (fun _ _ _ _ _ _ _ _ _ _ ha => absurd ha List.not_mem_nil) (fun _ _ ha => absurd ha List.not_mem_nil) hd hsp

end
end LeanVM.Guest.B1
