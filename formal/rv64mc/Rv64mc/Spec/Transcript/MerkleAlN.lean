/-
  Rv64mc.Spec.Transcript.MerkleAlN

  `Transcript::merkle`'s contract with its leaves aligned and a block length that is not zero (`specAlN`). The
  Model's `log2_strict` (`Model.log2StrictRust`) rejects `0`, while the compiled code tests only
  `x & (x - 1) == 0` (template steps 7 to 9; the Model's docstring says so: LTO knows the block length is not zero
  at every call), which `0` passes. From `0` the code's height is the de Bruijn table's entry for `0`, which is `0`,
  so on a phase whose paths have no siblings, the requested leaf length and the queries' positions (an empty
  phase with no queries, for one) the code returns `Ok` where the Model returns `none`, and `Merkle.Post` asks
  for `Err`: `specAl` cannot hold at block length `0`. `PreAlN` adds `regs .x13 ≠ 0`. At `verify_whir`'s
  closure, step 351 passes `1 << (s & 63)` (label 255), never `0`. It is implied by `specAl`.

  ## Main definitions

  * `PreAlN`, `specAlN`

  ## Main results

  * `specAlN_of_specAl`
-/

import Rv64mc.Spec.Transcript.MerkleAl

namespace Rv64mc.Spec.Transcript.Merkle

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- `PreAl`, the block length not zero. -/
def PreAlN (env : Env) (t : Model.TState) (root : List (BitVec 8)) (qs : List Word) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreAl env t root qs regs m ∧ regs .x13 ≠ 0

/-- **`Transcript::merkle`'s contract, the leaves aligned and the block length not zero.** -/
def specAlN (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t root qs, Holds env p i need (PreAlN env t root qs) (Post env t root qs) Out

theorem specAlN_of_specAl {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specAl env p i need) :
    specAlN env p i need :=
  fun t root qs G n Q ret top rest regs m ⟨he, hs, hst, hn, hP, hal⟩ hk =>
    h t root qs G n Q ret top rest regs m ⟨he, hs, hst, hn, hP.1, hal⟩ hk

end Rv64mc.Spec.Transcript.Merkle
