/-
  LeanVM.Guest.B1.Sig.XmssEnd

  `verify_lean_xmss` inline in `main_loop2` is sound: its statements hash the claim's cells into
  the claim, and, the cells a key's and a message's, every signature their rows fit verifies.
-/

module

public import LeanVM.Guest.B1.Sig.XmssLinks
public import LeanVM.Guest.B1.Sig.XmssMeaning
import LeanVM.Guest.B1.Sig.XmssLinksAll

/-!
# `verify_lean_xmss`, sound

`verify_lean_xmss_sound`: `xSeg`, `verify_lean_xmss(signer)`'s statements in `main_loop2`, is sound
(`verify_lean_xmss_sound_Spec`) for the claim's cells `xCs`, the rows' fit `XFits` and the signature
`xSigOf` of the names' words `xMap.rho σ`: the link (`xmss_fwd`) makes the words satisfy `xmssRef`,
whose meaning is `xmss_out`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

public section

/-- **`verify_lean_xmss` is sound.** -/
theorem verify_lean_xmss_sound :
    verify_lean_xmss_sound_Spec xSeg xSigner (fun σ => xCs (xMap.rho σ))
      (fun rd σ vals => XFits rd (xMap.rho σ) vals) (fun σ vals => xSigOf (xMap.rho σ) vals) := by
  intro C rd hfree hrows σ rest next kret hb
  obtain ⟨hr, hs, hp⟩ := xmss_fwd hb
  have he : xMap.rho σ .signer = σ xSigner := hp (xSigner.idx, .signer) (List.mem_cons_self ..)
  obtain ⟨hc, hv⟩ := xmss_out hfree hrows hs
  refine ⟨hr, ?_, hv⟩
  rw [← he]
  exact hc

end
end LeanVM.Guest.B1.Sig
