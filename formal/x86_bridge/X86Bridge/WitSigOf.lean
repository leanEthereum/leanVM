module

public import X86Bridge.WitAd

/-!
# The raw signers' streams under the model's pin

`WitPin F`: the node's signer tasks are the `New_call` arms' models over an element's bytes (`witXc`, `witSc`), a
choice of the model as `CountOk` is. Then a raw signer's task that succeeds built its scheme's hints (`xmssHintsBuild`,
`sphincsHintsBuild`), and its streams are those of `formal/`'s `xmssHints` / `sphincsHints` (`sigX_of`, `sigS_of`): the
`hsig` of `allHints_honest`, signer by signer.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM.FvEntry LeanVM.Guest.Prover
open X86.Pilot.NewCall0AdWit (witXc witSc)
open X86.Pilot.FvPModel (xElem sElem)

/-- **The signer tasks pinned** to the `New_call` arms' models. -/
def WitPin (hHost : XHost) (F : X86.Pilot.NodeAggModel.Fns) : Prop := F.witX = witXc ∧ F.witS = witSc

section
variable {hHost : XHost} {F : X86.Pilot.NodeAggModel.Fns} (hp : WitPin hHost F)
  {s : List UInt8 × List UInt8 × List UInt8}
include hp

/-- **A raw leanXMSS signer's streams** are `xmssHints`' where its task succeeds. -/
theorem sigX_of (h1 : s.1.length = 32) (h2 : s.2.1.length = 32) (h3 : s.2.2.length = 2404)
    (hex : ∃ p : MachineData × BitVec 64, X86.Code.ImageLoaded p.1 ∧ Mapped p.1.dmem p.2 2468 ∧
      X86.Pilot.ADCallees.bytesAt p.1.dmem p.2 2468 = xElem s)
    {hs : List X86.Pilot.ADCallees.Strm} (hw : F.witX (xElem s) = some hs) :
    xmssHintsBuild (xSigner s) = true ∧
      strmE hs = pushStrm (xmssHints (xSigner s).1 (xSigner s).2.1 (xSigner s).2.2) := by
  have e := witXc_formal h1 h2 h3 hex
  rw [← hp.1, hw, Option.map_some] at e
  cases hb : xmssHintsBuild (xSigner s)
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at e
    exact absurd e (Option.some_ne_none _)
  · simp only [hb, ↓reduceIte] at e
    exact ⟨rfl, Option.some.inj e⟩

/-- **A raw leanSPHINCS signer's streams** are `sphincsHints`' where its task succeeds. -/
theorem sigS_of (h1 : s.1.length = 32) (h2 : s.2.1.length = 32) (h3 : s.2.2.length = 7740)
    (hex : ∃ p : MachineData × BitVec 64, X86.Code.ImageLoaded p.1 ∧ Mapped p.1.dmem p.2 7804 ∧
      X86.Pilot.ADCallees.bytesAt p.1.dmem p.2 7804 = sElem s)
    {hs : List X86.Pilot.ADCallees.Strm} (hw : F.witS (sElem s) = some hs) :
    sphincsHintsBuild (sSigner s) = true ∧
      strmE hs = pushStrm (sphincsHints (sSigner s).1 (sSigner s).2.1 (sSigner s).2.2) := by
  have e := witSc_formal h1 h2 h3 hex
  rw [← hp.2, hw, Option.map_some] at e
  cases hb : sphincsHintsBuild (sSigner s)
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at e
    exact absurd e (Option.some_ne_none _)
  · simp only [hb, ↓reduceIte] at e
    exact ⟨rfl, Option.some.inj e⟩

end

end X86Bridge.Wit

end
