/-
  Rv64mc.Proof.Shared.Contracts.LayoutData

  **`tables`' environment fact** (beside `Hash.lean`'s `KeccakFData`): `TablesData`, the constant arrays `tables` reads
  (`O_M` and the `memory_cols` column slices), `flushes_arith`'s two constant arrays and the concatenation's capacity
  bound (`0x0555555555555555`, read by `concat`, `counted` and `bytecode`) in `env.data` at the image's link addresses,
  which `Layout.Tables.total_image` takes as a hypothesis, never the contract. `Final/Env.lean`'s `envF` discharges it
  by the kernel check against `image.data`, as for `KeccakFData`.

  ## Main definitions

  * `TablesData`
-/

import Rv64mc.Proof.Shared.Contracts.Hash
import Rv64mc.Gen.Link.Verifier.Layout

namespace Rv64mc.Proof.Shared

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Model

/-- **`tables`' constant arrays in the image's static data**: `O_M` and the `memory_cols` column slices,
`flushes_arith`'s two arrays and the concatenation's capacity bound, at the addresses the image's link gives them,
with the words the image holds there. An environment fact. -/
def TablesData (env : EnvH) : Prop :=
  DataWords env Gen.Verifier.Layout.Tables.link.d_c32_b0e6f25f.addr
      Gen.Verifier.Layout.Tables.d_c32_b0e6f25f_words ∧
    DataWords env Gen.Verifier.Layout.Tables.link.d_c16_fd223b85.addr
      Gen.Verifier.Layout.Tables.d_c16_fd223b85_words ∧
    DataWords env Gen.Verifier.Layout.Tables.link.d_c8_aae89fc0.addr
      Gen.Verifier.Layout.Tables.d_c8_aae89fc0_words ∧
    DataWords env Gen.Verifier.Layout.Tables.link.d_c16_5ec0616d.addr
      Gen.Verifier.Layout.Tables.d_c16_5ec0616d_words ∧
    DataWords env Gen.Verifier.Layout.Tables.link.d_c8_f13ee6ed.addr
      Gen.Verifier.Layout.Tables.d_c8_f13ee6ed_words ∧
    DataWords env Gen.Verifier.Layout.Tables.link.d_c8_23d7f42b.addr
      Gen.Verifier.Layout.Tables.d_c8_23d7f42b_words ∧
    DataWords env Gen.Verifier.Layout.Tables.link.d_c8_aae89fc0_1.addr
      Gen.Verifier.Layout.Tables.d_c8_aae89fc0_1_words ∧
    DataWords env Gen.Verifier.Layout.FlushesArith.link.d_c16_493630ab.addr
      Gen.Verifier.Layout.FlushesArith.d_c16_493630ab_words ∧
    DataWords env Gen.Verifier.Layout.FlushesArith.link.d_c16_1f281a4e.addr
      Gen.Verifier.Layout.FlushesArith.d_c16_1f281a4e_words ∧
    (0xa0000388#64, 0x0555555555555555#64) ∈ env.data

end Rv64mc.Proof.Shared
