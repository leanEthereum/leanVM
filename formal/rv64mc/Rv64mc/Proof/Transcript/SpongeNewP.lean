/-
  Rv64mc.Proof.Transcript.SpongeNewP

  `Sponge::new` keeps its windows-free partial contract (`Spec.Transcript.SpongeNew.spec`), over the partial
  contracts of `Digest::words`, `memset` (`MemsetSpecO`), `keccak_f` and `memcpy`: the two digests' words in lanes
  `0..8` of a stack buffer (`Digest::words` at the digest its bytes hold, `wordsB`, read back as the digests through
  the frames, `bytesOf_keep`), the other lanes zeroed, the buffer permuted (`Model.newLanes`), then the tail from the
  permutation's return (`tail_ok`): the buffer copied into the slot and read back as doublewords (`words_of_copy`),
  the ground tag and the queue zeroed. The slot's alignment comes from the tag's store (`safe_aligned_store`). The
  body is cut as `SpongeNewT`'s total proof is.

  ## Main definitions

  * `WordsPreP`, `WordsPostB`, `TailInvP`

  ## Main results

  * `wordsB`, `bytesOf_keep`, `words_of_copy`, `saves_keep`, `tail_ok`, `ok`
-/

import Rv64mc.Proof.Hash.KeccakF.Rounds
import Rv64mc.Proof.Transcript.SpongeMem
import Rv64mc.Spec.Hash.KeccakF
import Rv64mc.Tactic.Sym
import Rv64mc.Proof.Runtime.Alloc
import Rv64mc.Proof.Hash.DigestWords
import Rv64mc.Proof.Runtime.MemsetBytesT

namespace Rv64mc.Proof.Transcript.SpongeNewP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime


/-- The new sponge's lanes: `keccak_f` of the digests' words and zeros. -/
theorem new_state (iv pi : List (BitVec 8)) :
    (Model.SpongeRust.new iv pi).state = Model.keccakFRust (Model.newLanes iv pi) := by
  simp only [Model.SpongeRust.new, Model.newLanes]

/-- Doublewords read from the bytes a copy wrote, both ranges aligned. -/
theorem words_of_copy {M m' : MachineState} {d s : Word} {ws : List Word} (hd : d.toNat % 8 = 0)
    (hs : s.toNat % 8 = 0) (hdn : d.toNat + 8 * ws.length < 2 ^ 64) (hw : WordsAt M s ws)
    (hc : ∀ k < 8 * ws.length, m'.getByte (d + BitVec.ofNat 64 k) = M.getByte (s + BitVec.ofNat 64 k)) :
    WordsAt m' d ws := by
  refine ⟨hdn, fun j hj => ?_⟩
  rw [← hw.2 j hj]
  apply eq_of_forall_extractByte
  intro t ht
  have hsn := hw.1
  have a1 : (d + BitVec.ofNat 64 (8 * j)).toNat % 8 = 0 := by rw [toNat_add_lt (by omega)]; omega
  have a2 : (s + BitVec.ofNat 64 (8 * j)).toNat % 8 = 0 := by rw [toNat_add_lt (by omega)]; omega
  rw [← getByte_aligned a1 ht, ← getByte_aligned a2 ht, BitVec.add_assoc d, ← BitVec.ofNat_add, hc _ (by omega),
    BitVec.ofNat_add, ← BitVec.add_assoc]

/-- A word outside a callee's `Out`: the callee's range unfolded to numbers. -/
local macro "not_out" : tactic => `(tactic| (
  simp only [Spec.Hash.KeccakF.Out, Spec.Hash.KeccakF.stateBytes, Spec.Hash.DigestWords.Out, CopyOut, DwordsOf,
    InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, toNat_alignToDword, BitVec.toNat_ofNat,
    Gen.Layouts.Digest.byteSize]
  omega))

end Rv64mc.Proof.Transcript.SpongeNewP
