/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.Data

  **The static data `verify_layer` reads** (wave K2; the shape of `LinearTranspose.LtData` and `Keccak.DivFiveData`):
  the twelve `RMFE_PROJECT` masks the prologue copies to its frame or the projected loop loads (labels 47 to 78 and
  in the diamonds), `KECCAK_RC` (24 words, the `iota` loop, label 436), the `isize` bound `0x0555555555555555` that
  `equalities`' allocation compares `point.len` with (labels 1186 to 1190, before `capacity_overflow`), and the
  second `sumcheck`'s eleven `None`s (`[None; LOCAL_BITS]`, 33 words of zeros, its `a5` at label 1277). An
  environment fact, which the image's static data discharge: each word in `env.data` at the address the link gives.

  ## Main definitions

  * `VlDataAt`, `VlData`
-/

import Rv64mcFaithful.ProofF.Keccak.LinearTranspose.Defs
import Rv64mcFaithful.ProofF.Shared.Contracts.Hash
import Rv64mc.GenF.Link.Verifier.Keccak

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64
open Rv64mc.ProofF.Shared (DataWords)

namespace TV
export _root_.Rv64mc.GenF.Verifier.Keccak.VerifyLayer (link d_c8_d403398f_words d_c8_c68c9e46_words
  d_c8_643ade9a_words d_c8_5a825392_words d_c8_f070df58_words d_c8_b6ddaff9_words d_c8_9f8f4f66_words
  d_c8_7de68d47_words d_c8_1367658d_words d_c8_31a4ce0e_words d_c8_b6a62acd_words d_c8_709dd58d_words
  d_c192_f8e6964a_words d_c8_d6dfd6bc_words d_c264_44b8aa4d_words)
end TV

/-- **`verify_layer`'s static data at a link `L`**, with the image's words. -/
def VlDataAt (env : EnvH) (L : GenF.Verifier.Keccak.VerifyLayer.Link) : Prop :=
  DataWords env L.d_c8_d403398f.addr TV.d_c8_d403398f_words ∧
    DataWords env L.d_c8_c68c9e46.addr TV.d_c8_c68c9e46_words ∧
    DataWords env L.d_c8_643ade9a.addr TV.d_c8_643ade9a_words ∧
    DataWords env L.d_c8_5a825392.addr TV.d_c8_5a825392_words ∧
    DataWords env L.d_c8_f070df58.addr TV.d_c8_f070df58_words ∧
    DataWords env L.d_c8_b6ddaff9.addr TV.d_c8_b6ddaff9_words ∧
    DataWords env L.d_c8_9f8f4f66.addr TV.d_c8_9f8f4f66_words ∧
    DataWords env L.d_c8_7de68d47.addr TV.d_c8_7de68d47_words ∧
    DataWords env L.d_c8_1367658d.addr TV.d_c8_1367658d_words ∧
    DataWords env L.d_c8_31a4ce0e.addr TV.d_c8_31a4ce0e_words ∧
    DataWords env L.d_c8_b6a62acd.addr TV.d_c8_b6a62acd_words ∧
    DataWords env L.d_c8_709dd58d.addr TV.d_c8_709dd58d_words ∧
    DataWords env L.d_c192_f8e6964a.addr TV.d_c192_f8e6964a_words ∧
    DataWords env L.d_c8_d6dfd6bc.addr TV.d_c8_d6dfd6bc_words ∧
    DataWords env L.d_c264_44b8aa4d.addr TV.d_c264_44b8aa4d_words

/-- **`verify_layer`'s static data in the image**, at the image's link. An environment fact. -/
def VlData (env : EnvH) : Prop :=
  DataWords env TV.link.d_c8_d403398f.addr TV.d_c8_d403398f_words ∧
    DataWords env TV.link.d_c8_c68c9e46.addr TV.d_c8_c68c9e46_words ∧
    DataWords env TV.link.d_c8_643ade9a.addr TV.d_c8_643ade9a_words ∧
    DataWords env TV.link.d_c8_5a825392.addr TV.d_c8_5a825392_words ∧
    DataWords env TV.link.d_c8_f070df58.addr TV.d_c8_f070df58_words ∧
    DataWords env TV.link.d_c8_b6ddaff9.addr TV.d_c8_b6ddaff9_words ∧
    DataWords env TV.link.d_c8_9f8f4f66.addr TV.d_c8_9f8f4f66_words ∧
    DataWords env TV.link.d_c8_7de68d47.addr TV.d_c8_7de68d47_words ∧
    DataWords env TV.link.d_c8_1367658d.addr TV.d_c8_1367658d_words ∧
    DataWords env TV.link.d_c8_31a4ce0e.addr TV.d_c8_31a4ce0e_words ∧
    DataWords env TV.link.d_c8_b6a62acd.addr TV.d_c8_b6a62acd_words ∧
    DataWords env TV.link.d_c8_709dd58d.addr TV.d_c8_709dd58d_words ∧
    DataWords env TV.link.d_c192_f8e6964a.addr TV.d_c192_f8e6964a_words ∧
    DataWords env TV.link.d_c8_d6dfd6bc.addr TV.d_c8_d6dfd6bc_words ∧
    DataWords env TV.link.d_c264_44b8aa4d.addr TV.d_c264_44b8aa4d_words

/-- `VlData` is `VlDataAt` at the image's link. -/
theorem VlData.at {env : EnvH} (h : VlData env) : VlDataAt env TV.link := h

end Rv64mc.ProofF.Keccak.VerifyLayer
