/-
  Rv64mcFaithful.ProofF.Shared.Contracts.LayoutData

  **`tables`' environment fact** (beside `Hash.lean`'s `KeccakFData`): `TablesData`, the constant arrays `tables`
  reads (`O_M` and the `memory_cols` column slices) in `env.data` at the image's link addresses, which
  `Layout.Tables.total_image` takes as a hypothesis, never the contract. E3's `envF` discharges it by the kernel
  check against `GenF.image.data`, as for `KeccakFData`.

  ## Main definitions

  * `TablesData`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Hash
import Rv64mc.GenF.Link.Verifier.Layout

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Model

/-- **`tables`' constant arrays in the image's static data**: `O_M` and the `memory_cols` column slices at the
addresses the image's link gives them, with the words the image holds there. An environment fact. -/
def TablesData (env : EnvH) : Prop :=
  DataWords env GenF.Verifier.Layout.Tables.link.d_c32_b0e6f25f.addr
      GenF.Verifier.Layout.Tables.d_c32_b0e6f25f_words ∧
    DataWords env GenF.Verifier.Layout.Tables.link.d_c16_fd223b85.addr
      GenF.Verifier.Layout.Tables.d_c16_fd223b85_words ∧
    DataWords env GenF.Verifier.Layout.Tables.link.d_c8_aae89fc0.addr
      GenF.Verifier.Layout.Tables.d_c8_aae89fc0_words ∧
    DataWords env GenF.Verifier.Layout.Tables.link.d_c16_5ec0616d.addr
      GenF.Verifier.Layout.Tables.d_c16_5ec0616d_words ∧
    DataWords env GenF.Verifier.Layout.Tables.link.d_c8_f13ee6ed.addr
      GenF.Verifier.Layout.Tables.d_c8_f13ee6ed_words ∧
    DataWords env GenF.Verifier.Layout.Tables.link.d_c8_23d7f42b.addr
      GenF.Verifier.Layout.Tables.d_c8_23d7f42b_words ∧
    DataWords env GenF.Verifier.Layout.Tables.link.d_c8_aae89fc0_1.addr
      GenF.Verifier.Layout.Tables.d_c8_aae89fc0_1_words

end Rv64mc.ProofF.Shared
