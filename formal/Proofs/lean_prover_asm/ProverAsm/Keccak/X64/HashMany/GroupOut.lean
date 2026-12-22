module

public import ProverAsm.Keccak.X64.HashMany.TlLoop

/-!
# A group's digests, in the model

What the last block's 4-way Keccak-f leaves in `out` (`tl_loop`) is the next group's digests:

- `stW_eq`: the state as the machine reads it (`stW`) is the statement's (`stateK`);
- `padSt_hash`: the first four lanes of `keccakF1600` of `padSt` are an input's digest
  (`hashFromState`);
- `groupsOut_succ`: the digests of `G + 1` groups are those of `G` and group `G`'s four.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 ProverAsm.Statement.Keccak
open ProverAsm.Model.Keccak ProverAsm.Model.Keccak.Sponge
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

public section

variable {m0 : MachineData}

/-- **The state as the machine reads it is the statement's.** -/
theorem stW_eq (m0 : MachineData) : stW m0 = stateK m0 := by
  refine Vector.ext fun i hi => ?_
  simp only [stW, stateK, lanesOf, Vector.getElem_ofFn]
  rw [ldOff, laneOf_load, littleEndianLane_eq]
  exact laneOf_congr fun k hk => by
    simp [NativeRustcX64.bytesOf, List.getD_eq_getElem?_getD, show 8 * i + k < 200 by omega]

/-- **The digest of an input**: the first four lanes of `keccakF1600` of its state before the last
permutation. -/
theorem padSt_hash {G j : Nat} (hlen : (inputJ m0 G j).length = lenN m0) :
    digestOf (keccakF1600 (padSt m0 G j)) = hashFromState keccakF (inputJ m0 G j) (stW m0) := by
  unfold hashFromState absorb padSt tailSt
  rw [hlen, keccakF_eq]
  show _ = digestOf (keccakF1600 (xorRate (absorbBlocks keccakF1600 (inputJ m0 G j) (lenN m0 / 136)
    (stW m0)) (finalBlock (List.drop (lenN m0 / 136 * 136) (inputJ m0 G j)) padFirst)))
  rw [show lenN m0 / 136 * 136 = blkN m0 from Nat.mul_comm _ _]

/-- **The digests of `G + 1` groups**: those of `G`, then group `G`'s four inputs' digests. -/
theorem groupsOut_succ {G : Nat} (h : 4 * lenN m0 * G + 4 * lenN m0 ≤ (reg m0 .rsi).toNat) :
    groupsOut m0 (G + 1) = groupsOut m0 G ++
      (List.range 4).flatMap fun j => hashFromState keccakF (inputJ m0 G j) (stateK m0) := by
  have hd : (dataB m0).length = (reg m0 .rsi).toNat := by simp [dataB, NativeRustcX64.bytesOf]
  have hl : (((dataB m0).drop (G * 4 * lenN m0)).take (4 * lenN m0)).length = 4 * lenN m0 := by
    rw [List.length_take, List.length_drop, hd]
    have : G * 4 * lenN m0 = 4 * lenN m0 * G := by
      rw [Nat.mul_comm G 4, Nat.mul_assoc, Nat.mul_comm G, ← Nat.mul_assoc]
    omega
  rw [groupsOut, List.range_succ, List.flatMap_append, List.flatMap_singleton, hashGroup_eq _ _ _ hl]
  refine congrArg _ (congrArg List.flatten (List.map_congr_left fun l hl4 => ?_))
  rw [input_group _ _ _ _ _ (List.mem_range.mp hl4), inputJ, Nat.mul_comm G 4]

end

end ProverAsm.Keccak.X64.HashMany
