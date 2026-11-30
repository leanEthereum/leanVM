module

public import X86Bridge.EndSpec
public import X86Bridge.GuestTable

/-!
# The end statement with the guest's decoding discharged (H7)

`EndSpec.fvEndStatement` with `compiledOf Decode.guestBytes = some c` given by `GuestProgram.compiledOf_guest` and
its number of variables `formal/`'s (`varsOf_guest`, from `GuestTable.progOf_guest`): the node's obligation is then
at the deployed guest as `prove` keeps it, `cvOf Decode.guestW`.
-/

@[expose] public section

namespace X86Bridge.EndSpec

open X86 X86.Alloc X86.AllocModel X86.End X86.Pilot X86.Pilot.FvPModel
open LeanVM LeanVM.Guest
open X86Bridge.EndModel (NodeRel vars0)
open X86Bridge.GuestProgram (cvOf compiledOf_guest)

/-- **The deployed guest's number of variables is `formal/`'s** (`vars0`): the stacked bytecode's `16 * 2 ^ 19`
words. -/
theorem varsOf_guest : varsOf (cvOf Decode.guestW) = vars0 := by
  have h := GuestTable.progOf_guest
  have ht : (progOf (cvOf Decode.guestW)).table.length = (bytecodeWords guestProgram).length := by
    simp only [h, List.length_map]
  have e : (progOf (cvOf Decode.guestW)).table.length = (progOf (cvOf Decode.guestW)).nTable := by
    simp [progOf, stackedM]
  unfold varsOf vars0
  rw [List.size_toArray, ← ht, e]

/-- **`FvEndStatement`** for the canonical guest's bytes, the guest's decoding discharged. Assumed:
`leanvm_fv_prove`'s whole contract at every host of the program (`hx`, `EndSpec.X86Open`, over `FvPDefs.Pre` with
the single-thread ambient state `dispatch` needs), the node's obligation
at the deployed guest (`NodeRel`), `count` the image's `g_pow` (`CountOk`, a choice of the model), the node's stack
`Kn` (`hKn`, `hKf`). -/
theorem fvEndStatementG {M : Ms} {Kn : Nat} (hKn : 1800 ≤ Kn) (hKf : FvPDefs.frame + 8 + Kn ≤ kEnd)
    (hx : ∀ (hX : XHost) (hAl : AllocModel), Host.prog = X86.Code.prog → Assumptions → @X86Open hX hAl M kEnd Kn)
    (hC : CountOk M.F) (hN : NodeRel M.F (cvOf Decode.guestW)) : FvEndStatement Decode.guestBytes :=
  fvEndStatement hKn hKf hx hC compiledOf_guest varsOf_guest hN

end X86Bridge.EndSpec

end
