/-
  Rv64mcFaithful.ProofF.Whir.DeriveConfigImage

  **`derive_config` of the faithful image meets `DeriveConfigC`** (`total_image`), from the image's allocator, the
  static data it reads (`DeriveConfig.data`: `WHIR_QUERIES`' 120 words at `0xa0001928` and its 46 slices, as the
  image holds them, in `env.data`; the slices, `[0xa0000bb8, 0xa0001928)`, inside `[staticLo, staticHi)`, which
  `WhirConfigAtH` asks of the returned `queries`) and `memcpy`'s contract (`MemcpyGH`, which the allocator's grows
  use). The allocator's contracts come from `Alloc.alloc_image_m` (`grow_one` for `RawVec<usize>` is the `(8, 8)`
  template, `RawVecK`), `halt`'s from `Alloc.Halt.halt_image`.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Whir.DeriveConfig
import Rv64mcFaithful.ProofF.Alloc.ImageM
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Whir.DeriveConfig

open MachineChecked.RiscV.Lift
open Rv64mc.ProofF.BytecodeNew (MemcpyGH memcpyH_of_G)

/-- **`derive_config` of the faithful image** at every stack of at least `208` bytes above the allocator's grows'
(`max 224 (144 + needG)`, `memcpy` at `needG`); `GenF.Needs.Verifier.Whir.DeriveConfig` is `208 + 224`. -/
theorem total_image {env : EnvH} (hae : env.alloc = AllocEnv.image) (hdata : ∀ q ∈ data, q ∈ env.data)
    (hlo : env.staticLo.toNat ≤ 0xa0000bb8) (hhi : 0xa0001928 ≤ env.staticHi.toNat) {needG : Nat}
    (hcpyG : MemcpyGH env (liftProg GenF.fns) GenF.Idx.Memcpy needG) {need : Nat}
    (hneed : 208 + max 224 (144 + needG) ≤ need) :
    DeriveConfigC env (liftProg GenF.fns) GenF.Idx.Verifier.Whir.DeriveConfig need := by
  have hcpy := memcpyH_of_G (by rw [hae]; decide) hcpyG
  obtain ⟨haff, -, -, -, hgro⟩ := Alloc.alloc_image_m env hcpy
  obtain ⟨-, hgK, -⟩ := hgro (max 224 (144 + needG)) (by omega) (by omega)
  have h := total (L := GenF.Verifier.Whir.DeriveConfig.link) GenF.Verifier.Whir.DeriveConfig.tmpl_eq
    GenF.Verifier.Whir.DeriveConfig.wf hae rfl rfl hdata hlo hhi haff hgK (Alloc.Halt.halt_image env)
  exact fun live own τ => (h live own τ).mono_need hneed

end Rv64mc.ProofF.Whir.DeriveConfig

/-- info: 'Rv64mc.ProofF.Whir.DeriveConfig.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Whir.DeriveConfig.total_image
