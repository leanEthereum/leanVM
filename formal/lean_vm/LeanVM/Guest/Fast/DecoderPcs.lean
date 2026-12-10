module

public import LeanVM.Guest.Fast.Sphincs
public import LeanVM.Guest.Data.DecoderPcs

/-!
# The decoders' positions

`xmssPcs` and `sphincsPcs` are the bytecode positions of the `KECCAK` instructions taking the
signature checks' hinted values, generated from the core IR and the compiled code
(`scripts/decoder-pcs`, `Data/DecoderPcs.lean`), each in its decoder's layout (`xPcIdx`,
`spPcIdx`). The generator writes the layout it read off the code too: below, the index functions
are that layout.
-/

namespace LeanVM.Guest.Fast

@[expose] public section

/-- **leanXMSS's positions**, by `xPcIdx`. -/
abbrev xmssPcs : Array ℕ := Data.xmssPcs

/-- **leanSPHINCS's positions**, by `spPcIdx`. -/
abbrev sphincsPcs : Array ℕ := Data.sphincsPcs

/-! ## `xPcIdx` is the generated layout -/

theorem xPcIdx_rand (k : ℕ) : xPcIdx .rand k = 0 := rfl

theorem xPcIdx_sib (z k : ℕ) : xPcIdx (.sib z) k = Data.xmssSibBase + Data.xmssArms * z + k := rfl

theorem xPcIdx_chain (i k : ℕ) : xPcIdx (.chain i) k = Data.xmssChainBase + Data.xmssArms * i + k := rfl

/-! ## `spPcIdx` is the generated layout -/

theorem spPcIdx_rand (k : ℕ) : spPcIdx .rand k = 0 := rfl

theorem spPcIdx_forsSecret (ch k : ℕ) : spPcIdx (.forsSecret ch) k = 1 + Data.spForsArms * ch + k := rfl

theorem spPcIdx_forsSib (ch z k : ℕ) :
    spPcIdx (.forsSib ch z) k =
      1 + Data.spForsArms * (Data.spForsTrees + Data.spForsHeight * ch + z) + k := rfl

theorem spPcIdx_sib (l z k : ℕ) : spPcIdx (.sib l z) k = Data.spSibBase + Data.spSibArms * (5 * l + z) + k := rfl

theorem spPcIdx_ctr (l k : ℕ) : spPcIdx (.ctr l) k = Data.spCtrIdx := rfl

theorem spPcIdx_chain (l i k : ℕ) : spPcIdx (.chain l i) k = Data.spChainBase + Data.spChainArms * i + k := rfl

end

end LeanVM.Guest.Fast
