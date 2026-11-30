/-
  Guest.EndSound

  The bytecode level for the deployed bytecode, from the certificates (`Sound.lean`), the function level's statements about the
  core IR and the walks' cut obligations.
-/

module

public import Guest.EndKnow
public import Guest.BytecodeLevel.Sound
public import Guest.Functions.Bits.Tables
public import Guest.Functions.VerifySub.Sound
public import Guest.Functions.VerifySub.KnownAll
public import Guest.VsTabs
public import Guest.WalkKnownAll
public import Guest.Data.NameStrings

/-!
# The bytecode level, proved, and the end theorems from the function level's statements

* `expTablesSound`: `exponent_tables`' returns are the exponent tables (the function level's
  `exponent_tables_holds`).
* `vsDimsKnown_proved`: `verify_sub`'s `dims_g[g^0]` below `g^34`, an arm `verify_tables`
  dispatches on (the function level's `VerifySub.vsDimsKnown0_holds`).
* `vsKnown_proved`: `verify_sub`'s `kappa_base` entries below `vsKbBound`, the arms
  `check_opening_terminal` dispatches on (the function level's `VerifySub.vsKnown_holds`), and the window table
  it hands `open_stacked` (`vsTabsKnown_proved`, `VsTabs.lean`).
* `EndPending`, `endPending_proved`: the walks' cut obligations (`WalkKnown`; `walkKnown_proved`,
  `WalkKnownAll.lean`: whir's `QueriesWalk` and ostack's `oqMainWins_of_queryWinsOk` through the
  certificates' cells, and the GKR layers' parities); `verify_sub`'s statement is
  `VerifySub.verify_sub_sound_w`.
* `bytecodeSoundL_of`, `bytecodeSoundL`: the bytecode level by checker K (`bytecode_step`, `bytecode_mainL`), `bytecodeSoundL` from
  `EndPending`.
-/

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Node LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **`exponent_tables`' relation is the exponent tables** (the function level's `exponent_tables_holds`). -/
theorem expTablesSound : ExpTablesSound := fun rd q h ↦
  (exponent_tables_holds rd [] [q]).mp h

/-- **`verify_sub`'s `kappa_base`** below `vsKbBound` (the function level's `VerifySub.vsKnown_holds`;
`coreOf (fn_idx% «verify_sub»)` is `fn% «verify_sub»`), and its window table at `tabs`. -/
theorem vsKnown_proved : VsKnown :=
  ⟨fun L h16 h32 σ hexp h ↦ VerifySub.vsKnown_holds L h16 h32 σ hexp h, vsTabsKnown_proved⟩

/-- **`verify_sub`'s `dims_g[g^0]`** below `g^34`, an arm `verify_tables` dispatches on (the function level's
`VerifySub.vsDimsKnown0_holds`). -/
theorem vsDimsKnown_proved : VsDimsKnown := fun L h16 h32 σ h ↦
  VerifySub.vsDimsKnown0_holds L h16 h32 σ h

/-- **The walks' cut obligations**, what the bytecode level takes beyond `verify_sub`'s. -/
structure EndPending : Prop where
  /-- The walks' cut obligations. -/
  walk : WalkKnown

/-- **The walks' cut obligations hold** (`walkKnown_proved`). -/
theorem endPending_proved : EndPending := ⟨walkKnown_proved⟩

/-- **The bytecode level, proved**, given `verify_sub`'s `dims_g` and `kappa_base` bounds and the walks'
obligations. -/
theorem bytecodeSoundL_of (hvd : VsDimsKnown) (hvs : VsKnown) (hwalk : WalkKnown) : BytecodeSoundL :=
  ⟨bytecode_step fun _ h2 hj ↦ cutsKnown_of hvd hvs hwalk h2 hj, bytecode_mainL expTablesSound⟩

/-- **The bytecode level, proved**, given `verify_sub`'s obligations. -/
theorem bytecodeSoundL (h : EndPending) : BytecodeSoundL := bytecodeSoundL_of vsDimsKnown_proved vsKnown_proved h.walk

variable {piOf : Reader → Val → FrameMap → Protocol.Compile.Proof}

end
end LeanVM.Guest.End
