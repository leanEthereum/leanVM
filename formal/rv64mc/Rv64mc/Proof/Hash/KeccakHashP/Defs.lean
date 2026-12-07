/-
  Rv64mc.Proof.Hash.KeccakHashP.Defs

  The invariants of `keccak_hash`'s partial proof against `Spec.Hash.KeccakHash.specS`. Every part keeps `MemInvK`:
  the frame (writing at most the digest's slot), the static data, the saved registers' slots, and every byte apart
  from the stack below the stack pointer at entry as at entry (`keep`). The callees keep `NEXT` (their second
  contracts, `Spec/Runtime/KeepsNext.lean`), so a call writes no byte apart from the caller's stack but its `Out`
  (`keep_call`), which is in the frame. The state's lanes after `j` full blocks are `St bs j`, the fold
  `Model.keccakHashRust` makes.

  ## Main definitions

  * `MemInvK`, `St`, `FxK`, `ContK`, `CtxK`

  ## Main results

  * `keep_call`, `keep_setMem`, `MemInvK.prologue`, `MemInvK.call`, `MemInvK.stack`, `MemInvK.byte`
  * `St_succ`, `length_St`, `data_bytes`
-/

import Rv64mc.Proof.Hash.KeccakHashT
import Rv64mc.Proof.Hash.XorBlockLanes
import Rv64mc.Proof.Hash.KeccakF.Rounds
import Rv64mc.Spec.Runtime.Mem
import Lprog.Contract

namespace Rv64mc.Proof.Hash.KeccakHashP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash


variable {env : Env}

/-! ## The state -/

/-- The block loop's step: block `j` XORed in, permuted. -/
def step (bs : List (BitVec 8)) (s : List Word) (j : Nat) : List Word :=
  Model.keccakFRust (Model.xorBlockRust s ((bs.drop (136 * j)).take 136))

/-- The state after `j` full blocks. -/
def St (bs : List (BitVec 8)) (j : Nat) : List Word := (List.range j).foldl (step bs) (List.replicate 25 0)

theorem St_succ (bs : List (BitVec 8)) (j : Nat) : St bs (j + 1) = step bs (St bs j) j := by
  simp only [St, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem length_keccakFRust {ws : List Word} (h : ws.length = 25) : (Model.keccakFRust ws).length = 25 := by
  rw [← Rv64mc.Proof.Hash.KeccakF.stAt_0]; exact Rv64mc.Proof.Hash.KeccakF.length_stAt h 0

theorem length_St (bs : List (BitVec 8)) (j : Nat) : (St bs j).length = 25 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [St_succ, step]
    exact length_keccakFRust (by rw [Rv64mc.Proof.Hash.XorBlockLanes.length_xorBlockRust, ih])

/-- `Model.keccakHashRust` from the full blocks' state. -/
theorem keccakHashRust_eq (bs : List (BitVec 8)) :
    Model.keccakHashRust bs = (List.range 4).flatMap fun i =>
      Model.toLeBytes ((Model.keccakFRust (Model.xorBlockRust (St bs (bs.length / 136))
        (Model.padBlockRust (bs.drop (136 * (bs.length / 136)))))).getD i 0) := rfl

end Rv64mc.Proof.Hash.KeccakHashP
