/-
  LeanVM.Guest.B1.Sig.XmssEnd

  `verify_lean_xmss`'s statements in `main_loop2` are sound.
-/

module

public import LeanVM.Guest.B1.Sig.XmssLinksAll
public import LeanVM.Guest.B1.Sig.XmssSig

/-!
# `verify_lean_xmss`, sound

`verify_lean_xmss_sound`: `xSeg`, `verify_lean_xmss(signer, tabs)`'s statements in `main_loop2`, is
sound (`verify_lean_xmss_sound_Spec`) for the claim, the leaf index and the signature the names'
words `xMap.rho σ` hold: the link (`xmss_fwd`) makes the words satisfy `xmssRef`, whose meaning is
`xmssRef_out`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

public section

/-- **`verify_lean_xmss` is sound.** -/
theorem verify_lean_xmss_sound :
    verify_lean_xmss_sound_Spec xSeg xSigner (fun σ => xClaimOf (xMap.rho σ))
      (fun σ => xIndexOf (xMap.rho σ)) (fun σ => xSigOf (xMap.rho σ)) := by
  intro C rd σ rest next kret hb
  obtain ⟨hr, hs, hp⟩ := xmss_fwd hb
  have he : xMap.rho σ .signer = σ xSigner := hp (xSigner.idx, .signer) (List.mem_cons_self ..)
  refine ⟨hr, ?_⟩
  have := xmssRef_out hs
  rwa [he] at this

end
end LeanVM.Guest.B1.Sig
