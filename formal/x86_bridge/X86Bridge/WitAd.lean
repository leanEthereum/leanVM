module

public import X86Bridge.WitSStrm
public import X86.Pilot.NewCall0AdWit

/-!
# `New_call`'s signer tasks as functions of the elements' bytes are `formal/`'s hints

`NewCall0AdWit.witXc` and `witSc` (the arms' models as functions of an element's bytes) read as `E` are the streams of
`formal/`'s `xmssHints` and `sphincsHints` on the decoded signer, failing exactly where `xmssHintsBuild` and
`sphincsHintsBuild` do, for any element some memory with the image loaded holds.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM.FvEntry LeanVM.Guest.Prover
open X86.Pilot.NewCall0AdWit (witXc witSc witXc_eq witSc_eq)
open X86.Pilot.FvPModel (xElem sElem)

section
variable {hHost : XHost} {s : List UInt8 × List UInt8 × List UInt8}

/-- **`witXc` is `xmssHints`.** -/
theorem witXc_formal (h1 : s.1.length = 32) (h2 : s.2.1.length = 32) (h3 : s.2.2.length = 2404)
    (hex : ∃ p : MachineData × BitVec 64, X86.Code.ImageLoaded p.1 ∧ Mapped p.1.dmem p.2 2468 ∧
      X86.Pilot.ADCallees.bytesAt p.1.dmem p.2 2468 = xElem s) :
    (witXc (xElem s)).map strmE =
      if xmssHintsBuild (xSigner s) then some (pushStrm (xmssHints (xSigner s).1 (xSigner s).2.1 (xSigner s).2.2))
      else none := by
  obtain ⟨⟨m, T⟩, hi, hM, hb⟩ := hex
  rw [← hb, witXc_eq hi hM]
  exact lxHs_formal hi hM hb h1 h2 h3

/-- **`witSc` is `sphincsHints`.** -/
theorem witSc_formal (h1 : s.1.length = 32) (h2 : s.2.1.length = 32) (h3 : s.2.2.length = 7740)
    (hex : ∃ p : MachineData × BitVec 64, X86.Code.ImageLoaded p.1 ∧ Mapped p.1.dmem p.2 7804 ∧
      X86.Pilot.ADCallees.bytesAt p.1.dmem p.2 7804 = sElem s) :
    (witSc (sElem s)).map strmE =
      if sphincsHintsBuild (sSigner s) then
        some (pushStrm (sphincsHints (sSigner s).1 (sSigner s).2.1 (sSigner s).2.2))
      else none := by
  obtain ⟨⟨m, T⟩, hi, hM, hb⟩ := hex
  rw [← hb, witSc_eq hi hM]
  exact lsHs_formal hi hM hb h1 h2 h3

end

end X86Bridge.Wit

end
