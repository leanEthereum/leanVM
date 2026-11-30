module

public import X86Bridge.EndSpec
public import X86Bridge.GuestProgram

/-!
# The end statement with the guest's decoding discharged (H7)

`EndSpec.fvEndStatement` with `compiledOf Decode.guestBytes = some c` given by `GuestProgram.compiledOf_guest`: the
node's obligation is then at the deployed guest as `prove` keeps it, `cvOf Decode.guestW`.
-/

@[expose] public section

namespace X86Bridge.EndSpec

open X86 X86.Alloc X86.AllocModel X86.End X86.Pilot X86.Pilot.FvPModel
open X86Bridge.EndModel (NodeRel DecodeOk)
open X86Bridge.GuestProgram (cvOf compiledOf_guest)

/-- **`FvEndStatement`** for the canonical guest's bytes, H7 discharged: the x86 side's open parts, `count` the
image's `g_pow`, `da::digest` pinned (`DaPin`), the node's obligation at the deployed guest, `DecodeOk` on every input.
`hD` is false today, so this holds vacuously: `formal/`'s `readProof` refuses a child whose point is not `vars0` long,
which the binary decodes (`EndModel.DecodeOk`); the fix (the same check in `fv_entry`, or none in `readProof`) is
pending. -/
theorem fvEndStatementG {M : Ms} {Kn Kc D : Nat} (hKn : 1800 ≤ Kn) (hKf : FvPDefs.frame + 8 + Kn ≤ kEnd)
    (hx : ∀ (hX : XHost) (hAl : AllocModel), Host.prog = X86.Code.prog → Assumptions →
      @X86Open hX hAl M kEnd Kn Kc D)
    (hI : ImageEnds) (hC : CountOk M.F) (hDa : X86Bridge.Digest.DaPin M.F) (hN : NodeRel M.F (cvOf Decode.guestW))
    (hD : ∀ input, DecodeOk input) : FvEndStatement Decode.guestBytes :=
  fvEndStatement hKn hKf hx hI hC hDa compiledOf_guest hN hD

end X86Bridge.EndSpec

end
