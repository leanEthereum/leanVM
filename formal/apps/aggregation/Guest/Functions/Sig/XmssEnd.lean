/-
  Guest.Functions.Sig.XmssEnd

  `verify_lean_xmss` inline in `main_loop2` is sound: its statements hash the claim's cells into
  the claim, and, the cells a key's and a message's, every signature their rows fit verifies.
-/

module

public import Guest.Functions.Sig.XmssLinks
public import Guest.Functions.Sig.XmssMeaning
import Guest.Functions.Sig.XmssLinksAll

/-!
# `verify_lean_xmss`, sound

`verify_lean_xmss_sound`: `xSeg`, `verify_lean_xmss(signer, tabs)`'s statements in `main_loop2`, is
sound (`verify_lean_xmss_sound_Spec`) for the claim's cells `xCs` and the signature `xSigOf` of the
names' words `xMap.rho σ`: the link (`xmss_fwd`) makes the words satisfy `xmssRef`, whose meaning is
`xmssRef_out`.
-/

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

public section

/-- **`verify_lean_xmss` is sound.** -/
theorem verify_lean_xmss_sound :
    verify_lean_xmss_sound_Spec xSeg xSigner xBb (fun σ => xCs (xMap.rho σ))
      (fun σ => xSigOf (xMap.rho σ)) := by
  intro C rd σ rest next kret hb
  obtain ⟨hr, hs, hp⟩ := xmss_fwd hb
  have he : xMap.rho σ .signer = σ xSigner := hp (xSigner.idx, .signer) (List.mem_cons_self ..)
  have hbb : xMap.rho σ .bb = σ xBb :=
    hp (xBb.idx, .bb) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨hc, hcl, hv⟩ := xmssRef_out hs
  refine ⟨hr, he ▸ hc, hcl, fun pk m h hi hB => hv pk m h hi (hbb ▸ hB)⟩

end
end LeanVM.Guest.Functions.Sig
