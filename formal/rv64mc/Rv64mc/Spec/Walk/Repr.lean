/-
  Rv64mc.Spec.Walk.Repr

  How `walk`'s and `verify_execution`'s arguments and result sit in memory, as the Model holds them
  (`Model.BytecodeRust`, `Proof`), for objects in a caller's frame or the heap: the headers anywhere the caller
  owns (`Env.Owned`), everything they point to allocated before (`LiveVecAt`), so that every call keeps it.

  * `BytecodeAt env m a bc`: the `Bytecode` at `a` (`Layouts.Bytecode`): its length, its IV's 32 bytes, and its
    blocks, a `Vec<Vec<(K, Vec<u16>)>>` of each block's members (`Layouts.KVecU16`).
  * `ProofBodyAt env m q pf`: the `Proof` at `q`, its stream and openings as `Spec.Transcript.ProofAt` reads them,
    without `ProofAt.live`: `main` keeps its `Proof` in its frame, not in the heap.
  * `ResultOkAt m a`: the `Result<Summary, VerifierError>` at `a` is `Ok` (`Layouts.ResultSummary`, niche-encoded in
    the summary's first capacity: `Err` is the one tag `2^64 - 1`).
-/

import Rv64mc.Spec.Transcript.Repr
import Rv64mc.Model.Walk

namespace Rv64mc.Spec.Walk

open RiscvZkvm.Rv64 LeanVM.Parameters LeanVM.Protocol.Compile Rv64mc.Spec.Transcript

/-- **The `u16`s `hs` from `a`**, half `k` at `a + 2k`, little-endian. -/
def HalvesAt (m : MachineState) (a : Word) (hs : List (BitVec 16)) : Prop :=
  a.toNat + 2 * hs.length < 2 ^ 64 ∧ ∀ k (h : k < hs.length),
    m.getByte (a + BitVec.ofNat 64 (2 * k + 1)) ++ m.getByte (a + BitVec.ofNat 64 (2 * k)) = hs[k]

end Rv64mc.Spec.Walk
