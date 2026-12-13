module

public import HashSignatures.Statement.HashSignatures
public import Mathlib.Data.Fintype.EquivFin
public import VCVio.OracleComp.Constructions.SampleableType.Basic

@[expose] public section

/-!
# A message is its bytes

A message is determined by its bytes (`bytes_injective`) and by their list
(`toList_bytes_injective`), and the messages are finitely many.
-/

namespace HashSig.Message

theorem bytes_injective : Function.Injective bytes := fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h

theorem toList_bytes_injective :
    Function.Injective fun message : Message ↦ message.bytes.toList :=
  fun _ _ h ↦ bytes_injective (Vector.toList_inj.mp h)

/-- The messages are finitely many. Not `Fintype.ofEquiv` of the vectors, whose `Finset.univ` the
unifier unfolds through the maps from the byte positions. -/
noncomputable instance : Fintype Message :=
  have : Finite Message := .of_injective _ bytes_injective
  .ofFinite _

end HashSig.Message
