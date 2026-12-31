/-
  LeanVM.Guest.B1.Sig.SpLayerKey

  `sp_layer`'s key: its blocks hash the prefix and the chain ends.
-/

module

public import LeanVM.Guest.B1.Sig.SharedSpl
public import LeanVM.Guest.B1.Sig.KeyStream
public import LeanVM.Guest.B1.Sig.SpTop

/-!
# `sp_layer`'s key

The key hashes `P ‖ ADRS ‖ values` (`values` the 40 chain ends) in seven blocks, the shared
`stream_hash` (`slKey`, `streamHash_sound`): the leaf holds the truncated hash of the input (`sl_key`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Core.Value.Keccak LeanVM.Guest.Ref

@[expose] public section

/-- **The key's rows are sound**: the leaf holds the truncated hash of the prefix and the chain ends. -/
theorem sl_key {rd : Reader} {ρ : LName → E} (hs : Cmd.SatList rd ρ slKey) :
    wordValue (ρ .leaf) =
      kHash (thPre (ρ .c0) (ρ .t + wordN spPkType) 0 ++ (List.range spV).flatMap (slEnd ρ)) := by
  have h : ρ .leaf = _ := streamHash_sound streamOk_40 hs
  rw [h, wordValue_valueWord (length_kHash _)]
  rfl

end
end LeanVM.Guest.B1.Sig
