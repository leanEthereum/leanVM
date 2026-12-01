/-
  Rv64mc.Spec.Whir.SampleQueriesN

  `sample_queries`' contract with a block length that is not zero (`sampleQueriesSpecN`). The Model's
  `log2_strict` (`Model.log2StrictRust`) rejects `0`, so `Model.sampleQueriesRust 0 count` is `none` and
  `QueriesPost` asks for `Err` in the slot, while the compiled code tests only `x & (x - 1) == 0` (template steps
  15 to 18), which `0` passes: with `count = 0` it skips the allocation (step 37), finds no query to sample
  (step 56) and writes `Vec { cap: 0, ptr: 8, len: 0 }` into the slot (steps 51 to 55, 117 to 123), whose first
  word `0` is not `Err`'s niche. So `sampleQueriesSpec` cannot hold at block length `0`, as `Transcript::merkle`'s
  `specAl` (`Spec/Transcript/MerkleAlN`). `sampleQueriesSpecN` adds `regs .x12 ≠ 0`. At `verify_whir`'s closure,
  steps 324 and 693 pass `x8`, the level's block length, which steps 351 and 710 pass to `merkle` (row 78: written
  only at label 255, `1 << (s & 63)`, never `0`). It is implied by `sampleQueriesSpec`.

  ## Main definitions

  * `sampleQueriesSpecN`

  ## Main results

  * `sampleQueriesSpecN_of_spec`
-/

import Rv64mc.Spec.Whir.Transcript

namespace Rv64mc.Spec.Whir.Transcript

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- **The contract of `sample_queries` with a block length that is not zero**, for every transcript state. -/
def sampleQueriesSpecN (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, Holds env p i need (fun regs m => TPre env Layouts.ResultVecU64.byteSize t regs m ∧ regs .x12 ≠ 0)
    (QueriesPost env t) (TOut Layouts.ResultVecU64.byteSize)

theorem sampleQueriesSpecN_of_spec {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : sampleQueriesSpec env p i need) : sampleQueriesSpecN env p i need :=
  fun t G n Q ret top rest regs m ⟨he, hs, hst, hn, hP, hal⟩ hk =>
    h t G n Q ret top rest regs m ⟨he, hs, hst, hn, hP.1, hal⟩ hk

end Rv64mc.Spec.Whir.Transcript
