/-
  Rv64mc.Proof.Transcript.SpongeNewP

  For `Sponge::new`'s proof: the new sponge's lanes, `keccak_f` of the digests' words and zeros (`new_state`), and
  doublewords read from the bytes a copy wrote (`words_of_copy`).

  ## Main results

  * `new_state`, `words_of_copy`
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

end Rv64mc.Proof.Transcript.SpongeNewP
