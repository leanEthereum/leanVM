module

public import X86.Auto.KOf
public import X86.Code.Placed

/-!
# `KeccakOp::of` in the program

`Of_6f595a76`: an `Op::Keccak`'s fields as a `KeccakOp` record (`KOf.spec` at its address). Its callers are
`Execute_step_88c25ad2`, `New_call_8c44fde2` and `Row_c3dbd61a`.
-/

namespace X86.Pilot

@[expose] public section

/-- `KeccakOp::of(&op)` for a `KECCAK` instruction: the record holds the instruction's operands and flags; only the
record's slot written. -/
theorem keccakOpOf [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Of_6f595a76.offset) X86.Auto.KOf.Pre X86.Auto.KOf.Post :=
  X86.Auto.KOf.spec (X86.Code.F.Of_6f595a76.placed h)

end

end X86.Pilot
