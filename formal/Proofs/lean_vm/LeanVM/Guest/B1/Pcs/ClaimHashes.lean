/-
  LeanVM.Guest.B1.Pcs.ClaimHashes

  A claim's two hashes: the seed's SHAKE256-320 of the claim and the claim hash's of the tag and
  the claim, from the claim's cells.
-/

module

public import LeanVM.Guest.B1.Pcs.TaggedHash
public import LeanVM.Guest.B1.Pcs.Roles
import Mathlib.Data.List.GetD

/-!
# A claim's hashes

`pcs_claim` (`LeanVM/Guest/Program/`) writes the claim tag's two cells, then the claim's cells,
and hashes them with `pcs_shake` twice: over the tag and the claim, for the claim's hash, and over
the claim, for the transcript seed, each at the constants of the claim's size (`claimShape`,
`B1/Pcs/HashShape.lean`) and with the one pad, `0x1F` at the byte after the claim.

* `claimTagCells_bytes`: the tag's two cells (`claimTagCells`, `HashShape.lean`) hold the tag
  padded to `32` bytes.
* `claimHashWords`: the words the calls return.
* **`claim_hashes_sound`**: on the tag's cells and cells that hold a claim's bytes `b`, the two
  calls at `claimShape n`'s words return words of `MeaningClaimHashes b` (`Roles.lean`), for every
  size `16 ≤ n ≤ 32`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1 LeanVM.Guest.B1.Digest
open LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)
open LeanVM.Protocol.Verifier (gen)
open LeanPcs (h40 tag32 shake256_320)

@[expose] public section

/-- The claim tag's cells hold the tag padded to `32` bytes. -/
theorem claimTagCells_bytes : cellsBytes claimTagCells = tag32 claimTag := by decide +kernel

/-- The tag's cells have zero top limbs. -/
theorem claimTagCells_tops : ∀ c ∈ claimTagCells, c.limb 2 = 0 := by
  intro c hc
  simp only [claimTagCells, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rfl

/-- **The tag's cells then a claim's hold the padded tag and the claim's bytes.** -/
theorem claim_holdsBytes {cells : List E} {b : Bytes} (hcb : HoldsBytes cells b)
    (hle : b.length ≤ 16 * cells.length) :
    HoldsBytes (claimTagCells ++ cells) (tag32 claimTag ++ b) :=
  HoldsBytes.append claimTagCells_bytes hcb hle

private theorem tag32_length : (tag32 claimTag).length = 32 := by decide +kernel

/-- The five words of a claim's shape its hashes take. -/
theorem claimShape_drop (n : ℕ) :
    (claimShape n).drop 3 = [word (2 ^ (claimWhole n / 2)) 0, word (2 ^ claimSel n) 0,
      word (2 ^ (seedWhole n / 2)) 0, word (2 ^ seedSel n) 0,
      litField (31 * 2 ^ (8 * claimOff n))] := rfl

/-- **A claim's shape, as the hashes read it**: for a claim of `b.length = 90 + 24 n` bytes, the
five words are `g` to the pairs and to the tail of each hash, and `0x1F` after the claim. -/
theorem claimShape_words {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {b : Bytes}
    (hb : b.length = 90 + 24 * n) :
    (claimShape n).drop 3 = [gen ^ (claimWhole n / 2), gen ^ claimSel n,
      gen ^ (seedWhole n / 2), gen ^ seedSel n, byteCell b.length 0x1F] := by
  obtain ⟨hK, -, hS, -, -, hoff, hov, hsel, hssel⟩ := claimShape_ok h16 h32
  have ho : claimOff n = 0 ∨ claimOff n = 2 ∨ claimOff n = 8 ∨ claimOff n = 10 := by
    rcases hov with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  rw [claimShape_drop, word_two_pow (lt_of_lt_of_le hK.2.1 le_rfl), word_two_pow hsel,
    word_two_pow (lt_of_lt_of_le hS.2.1 le_rfl), word_two_pow hssel,
    pad_eq (D := 90 + 24 * n) hoff ho, hb]

/-- The pad after the tag and a claim is the pad after the claim: the tag is two cells. -/
theorem claimPad_eq (b : Bytes) :
    byteCell (tag32 claimTag ++ b).length 0x1F = byteCell b.length 0x1F :=
  byteCell_congr _ (by rw [List.length_append, tag32_length]; omega)

/-- **The words a claim's hashes return**, for the claim's bytes `b`: the first three cells of
SHAKE256's state of `b`, then the first three of its state of the padded tag and `b`. -/
def claimHashWords (b : Bytes) : List E :=
  [cellN (spongeState 0x1F b) false 0, cellN (spongeState 0x1F b) false 1,
    cellN (spongeState 0x1F b) false 2,
    cellN (spongeState 0x1F (tag32 claimTag ++ b)) false 0,
    cellN (spongeState 0x1F (tag32 claimTag ++ b)) false 1,
    cellN (spongeState 0x1F (tag32 claimTag ++ b)) false 2]

/-- The honest words are a claim's hashes. -/
theorem meaningClaimHashes_words (b : Bytes) : MeaningClaimHashes b (claimHashWords b) :=
  ⟨by rw [shake256_320_eq_spongeState]; rfl, by rw [shake256_320_eq_spongeState]; rfl,
    (LeanPcs.digestOfBytes_h40 claimTag b).trans (shake256_320_cells _)⟩

/-- **A claim's hashes are its two** (`MeaningClaimHashes`): on the tag's two cells at `msg` and
cells after them that hold the claim's bytes `b`, of `90 + 24 n` bytes, `pcs_shake` over the tag
and the claim and `pcs_shake` over the claim, at the words of `claimShape n`, return the claim
hash's five words and the seed's. -/
theorem claim_hashes_sound {rd : Reader} {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {msg : E}
    {b : Bytes} (hb : b.length = 90 + 24 * n) {cells : List E}
    (hl : cells.length = (11 + 3 * n) / 2 + 1) (htag : ReadsAt rd msg claimTagCells)
    (hrd : ReadsAt rd (msg * gen ^ 2) cells) (hcb : HoldsBytes cells b)
    {kp ks sp ss pad h01 h23 h45 s01 s23 s45 : E}
    (hshape : (claimShape n).drop 3 = [kp, ks, sp, ss, pad])
    (hk : coreProgram.Rel rd fn_idx% «pcs_shake» [msg, kp, ks, pad] [h01, h23, h45])
    (hs : coreProgram.Rel rd fn_idx% «pcs_shake» [msg * gen ^ 2, sp, ss, pad] [s01, s23, s45]) :
    MeaningClaimHashes b [s01, s23, s45, h01, h23, h45] := by
  obtain ⟨hK, hKl, hS, hSl, -⟩ := claimShape_ok h16 h32
  rw [claimShape_words h16 h32 hb] at hshape
  simp only [List.cons.injEq, and_true] at hshape
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hshape
  have hD : (tag32 claimTag ++ b).length = 122 + 24 * n := by
    rw [List.length_append, tag32_length, hb]; omega
  have hle : b.length ≤ 16 * cells.length := by rw [hb, hl]; omega
  have hall : ReadsAt rd msg (claimTagCells ++ cells) := readsAt_append.mpr ⟨htag, hrd⟩
  rw [← claimPad_eq] at hk
  have hkr := pcs_shake_sponge (by rw [hD]; exact hK)
    (by rw [List.length_append, hl, hKl]; simp [claimTagCells, claimLast]; omega) hall
    (claim_holdsBytes hcb hle) hk
  have hsr := pcs_shake_sponge (by rw [hb]; exact hS) (by rw [hl, hSl]; rfl) hrd hcb hs
  simp only [List.cons.injEq, and_true] at hkr hsr
  obtain ⟨rfl, rfl, rfl⟩ := hkr
  obtain ⟨rfl, rfl, rfl⟩ := hsr
  exact meaningClaimHashes_words b

end
end LeanVM.Guest.B1.Pcs
