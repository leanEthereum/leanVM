module

public import Common.TwoHash.Defs

@[expose] public section

/-!
# The laws of a padding

The laws of a padding with several outputs (`Padding.Lawful`), and the sponge's absorbed states.
-/

set_option linter.unusedSectionVars false

namespace Common.TwoHash

variable {Dg E C : Type}

section States

variable [XorOp Dg] [XorOp E]

@[simp] theorem absorbStates_nil {m : Type → Type} [Monad m]
    (π : SpState Dg E C → m (SpState Dg E C)) (s : SpState Dg E C) :
    absorbStates π s [] = pure [] := rfl

end States

namespace Padding

variable {Msg Blk : Type}

/-- The laws of a padding. -/
class Lawful (P : Padding Msg Blk) : Prop where
  unpad_eq_some_iff : ∀ β m, P.unpad β = some m ↔ P.pad m = β
  pad_ne_nil : ∀ m, P.pad m ≠ []
  /-- Every message whose digest the sponge of `m` outputs pads to a prefix of the padding of `m`. -/
  outs_prefix : ∀ m m', m' ∈ P.outs m → P.pad m' <+: P.pad m

variable (P : Padding Msg Blk) [P.Lawful]

theorem unpad_eq_some_iff (β : List Blk) (m : Msg) : P.unpad β = some m ↔ P.pad m = β :=
  Lawful.unpad_eq_some_iff β m

theorem pad_ne_nil (m : Msg) : P.pad m ≠ [] := Lawful.pad_ne_nil m

theorem outs_prefix {m m' : Msg} (h : m' ∈ P.outs m) : P.pad m' <+: P.pad m :=
  Lawful.outs_prefix m m' h

@[simp] theorem unpad_pad (m : Msg) : P.unpad (P.pad m) = some m :=
  (P.unpad_eq_some_iff _ m).mpr rfl

end Padding

end Common.TwoHash
