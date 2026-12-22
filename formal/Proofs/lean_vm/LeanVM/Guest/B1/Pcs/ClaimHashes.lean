/-
  LeanVM.Guest.B1.Pcs.ClaimHashes

  A claim's three hashes: the seed's SHAKE256-320 and the two Keccak-256 hashes of the claim hash,
  from the claim's cells.
-/

module

public import LeanVM.Guest.B1.Pcs.TaggedHash
public import LeanVM.Guest.B1.Pcs.Roles
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import Mathlib.Data.List.GetD

/-!
# A claim's hashes

`pcs_claim` (`guests/lean_ethereum.py`) writes the claim tag's two cells, then the claim's cells,
and hashes them: `pcs_keccak` over the tag and the claim, for the claim hash's two Keccak-256
hashes, and `pcs_shake` over the claim, for the transcript seed, each at the constants of the
claim's size (`claimShape`, `B1/Pcs/HashShape.lean`).

* `claimTagCells`: the tag's two cells, which hold the tag padded to `32` bytes
  (`claimTagCells_bytes`).
* **`claim_hashes_sound`**: on the tag's cells and cells that hold a claim's bytes `b`, the two
  calls at `claimShape n`'s words return words of `MeaningClaimHashes b` (`Roles.lean`), for every
  size `16 ≤ n ≤ 32`.
* `claimHashWords`, **`claim_hashes_complete`**: the words the calls return, and the calls on
  record chains that hold their pairs' states.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.B1 LeanVM.Guest.B1.Digest
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)
open LeanVM.Protocol.Verifier (gen)
open LeanPcs (h40 tag32 shake256_320)

@[expose] public section

/-- `PCS_CLAIM_TAG_0`, `PCS_CLAIM_TAG_1`: the claim tag's two cells. -/
def claimTagCells : List E :=
  [litField (guest_const% PCS_CLAIM_TAG_0), litField (guest_const% PCS_CLAIM_TAG_1)]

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

/-- The seven words of a claim's shape its hashes take. -/
theorem claimShape_drop (n : ℕ) :
    (claimShape n).drop 3 = [word (2 ^ (claimWhole n / 2)) 0, word (2 ^ claimSel n) 0,
      word (2 ^ (claimShakeWhole n / 2)) 0, word (2 ^ claimShakeSel n) 0,
      litField (2 ^ (8 * claimOff n + 8)),
      litField (2 ^ (8 * claimOff n) + 2 ^ (8 * claimOff n + 8)),
      litField (31 * 2 ^ (8 * claimOff n))] := rfl

/-- **A claim's shape, as the hashes read it**: for a claim of `b.length = 90 + 24 n` bytes, the
seven words are `g` to the pairs and to the tail of each hash, the two counter pads after the tag
and the claim, and `0x1F` after the claim. -/
theorem claimShape_words {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {b : Bytes}
    (hb : b.length = 90 + 24 * n) :
    (claimShape n).drop 3 = [gen ^ (claimWhole n / 2), gen ^ claimSel n,
      gen ^ (claimShakeWhole n / 2), gen ^ claimShakeSel n,
      counterPad (tag32 claimTag ++ b).length 0, counterPad (tag32 claimTag ++ b).length 1,
      byteCell b.length 0x1F] := by
  obtain ⟨hK, -, hS, -, hoff, hoff', hov, hsel, hssel⟩ := claimShape_ok h16 h32
  have hD : (tag32 claimTag ++ b).length = 122 + 24 * n := by
    rw [List.length_append, tag32_length, hb]; omega
  have ho : claimOff n = 0 ∨ claimOff n = 2 ∨ claimOff n = 8 ∨ claimOff n = 10 := by
    rcases hov with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  obtain ⟨p0, p1, -⟩ := pads_eq (D := 122 + 24 * n) hoff ho
  obtain ⟨-, -, p2⟩ := pads_eq (D := 90 + 24 * n) hoff' ho
  rw [claimShape_drop, word_two_pow (lt_of_lt_of_le hK.2.1 le_rfl), word_two_pow hsel,
    word_two_pow (lt_of_lt_of_le hS.2.1 le_rfl), word_two_pow hssel, p0, p1, p2, counterPad,
    counterPad, hD, hb]

/-- **A claim's hashes are its three** (`MeaningClaimHashes`): on the tag's two cells at `msg` and
cells after them that hold the claim's bytes `b`, of `90 + 24 n` bytes, `pcs_keccak` over the tag
and the claim and `pcs_shake` over the claim, at the words of `claimShape n`, return the claim
hash's five words and the seed's. -/
theorem claim_hashes_sound {rd : Reader} {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {msg : E}
    {b : Bytes} (hb : b.length = 90 + 24 * n) {cells : List E}
    (hl : cells.length = (11 + 3 * n) / 2 + 1) (htag : ReadsAt rd msg claimTagCells)
    (hrd : ReadsAt rd (msg * gen ^ 2) cells) (hcb : HoldsBytes cells b)
    {kp ks sp ss pad0 pad1 spad h01 h23 h45 s01 s23 s45 : E}
    (hshape : (claimShape n).drop 3 = [kp, ks, sp, ss, pad0, pad1, spad])
    (hk : coreProgram.Rel rd fn_idx% «pcs_keccak» [msg, kp, ks, pad0, pad1] [h01, h23, h45])
    (hs : coreProgram.Rel rd fn_idx% «pcs_shake» [msg * gen ^ 2, sp, ss, spad] [s01, s23, s45]) :
    MeaningClaimHashes b [s01, s23, s45, h01, h23, h45] := by
  obtain ⟨hK, hKl, hS, hSl, -⟩ := claimShape_ok h16 h32
  rw [claimShape_words h16 h32 hb] at hshape
  simp only [List.cons.injEq, and_true] at hshape
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hshape
  have hD : (tag32 claimTag ++ b).length = 122 + 24 * n := by
    rw [List.length_append, tag32_length, hb]; omega
  have hle : b.length ≤ 16 * cells.length := by rw [hb, hl]; omega
  have hall : ReadsAt rd msg (claimTagCells ++ cells) := readsAt_append.mpr ⟨htag, hrd⟩
  have hkr := pcs_keccak_counter (by rw [hD]; exact hK)
    (by rw [List.length_append, hl, hKl]; simp [claimTagCells, claimLast]; omega) hall
    (claim_holdsBytes hcb hle) hk
  have hsr := pcs_shake_sponge (by rw [hb]; exact hS) (by rw [hl, hSl]; rfl) hrd hcb hs
  simp only [List.cons.injEq, and_true] at hkr hsr
  obtain ⟨rfl, rfl, rfl⟩ := hkr
  obtain ⟨rfl, rfl, rfl⟩ := hsr
  refine ⟨?_, ?_, ?_⟩
  · rw [shake256_320_eq_spongeState]
    rfl
  · rw [shake256_320_eq_spongeState]
    rfl
  · exact digestOfBytes_h40 claimTag b

/-- **The words a claim's hashes return**, for the claim's bytes `b`: the first three cells of
SHAKE256's state of `b`, then the first two cells of the state of Keccak-256 of the padded tag, `b`
and the byte `0`, and the first of that of the padded tag, `b` and the byte `1`. -/
def claimHashWords (b : Bytes) : List E :=
  [cellN (spongeState 0x1F b) false 0, cellN (spongeState 0x1F b) false 1,
    cellN (spongeState 0x1F b) false 2,
    cellN (spongeState 0x01 (tag32 claimTag ++ b ++ [0])) false 0,
    cellN (spongeState 0x01 (tag32 claimTag ++ b ++ [0])) false 1,
    cellN (spongeState 0x01 (tag32 claimTag ++ b ++ [1])) false 0]

/-- The honest words are a claim's hashes. -/
theorem meaningClaimHashes_words (b : Bytes) : MeaningClaimHashes b (claimHashWords b) :=
  ⟨by rw [shake256_320_eq_spongeState]; rfl, by rw [shake256_320_eq_spongeState]; rfl,
    digestOfBytes_h40 claimTag b⟩

/-- **The honest hashes of a claim**: on the tag's cells and cells with zero top limbs that hold
the claim's bytes, and record chains that hold the pairs' states of each hash, the two calls at
`claimShape n`'s words return `claimHashWords b`. -/
theorem claim_hashes_complete {rd : Reader} {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {msg : E}
    {b : Bytes} (hb : b.length = 90 + 24 * n) {cells : List E}
    (hl : cells.length = (11 + 3 * n) / 2 + 1) (htag : ReadsAt rd msg claimTagCells)
    (hrd : ReadsAt rd (msg * gen ^ 2) cells) (htop : ∀ c ∈ cells, c.limb 2 = 0)
    (hcb : HoldsBytes cells b) {kchain schain : E}
    (hkc : HashChainAt rd (claimTagCells ++ cells) (claimWhole n / 2) (claimSel n) kchain)
    (hsc : HashChainAt rd cells (claimShakeWhole n / 2) (claimShakeSel n) schain)
    {kp ks sp ss pad0 pad1 spad : E}
    (hshape : (claimShape n).drop 3 = [kp, ks, sp, ss, pad0, pad1, spad]) :
    coreProgram.Rel rd fn_idx% «pcs_keccak» [msg, kp, ks, pad0, pad1]
        ((claimHashWords b).drop 3) ∧
      coreProgram.Rel rd fn_idx% «pcs_shake» [msg * gen ^ 2, sp, ss, spad]
        ((claimHashWords b).take 3) := by
  obtain ⟨hK, hKl, hS, hSl, -⟩ := claimShape_ok h16 h32
  rw [claimShape_words h16 h32 hb] at hshape
  simp only [List.cons.injEq, and_true] at hshape
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hshape
  have hD : (tag32 claimTag ++ b).length = 122 + 24 * n := by
    rw [List.length_append, tag32_length, hb]; omega
  have hle : b.length ≤ 16 * cells.length := by rw [hb, hl]; omega
  have hall : ReadsAt rd msg (claimTagCells ++ cells) := readsAt_append.mpr ⟨htag, hrd⟩
  have htops : ∀ c ∈ claimTagCells ++ cells, c.limb 2 = 0 := fun c hm => by
    rcases List.mem_append.mp hm with h | h
    · exact claimTagCells_tops c h
    · exact htop c h
  exact ⟨pcs_keccak_counter_of (by rw [hD]; exact hK)
      (by rw [List.length_append, hl, hKl]; simp [claimTagCells, claimLast]; omega) hall htops
      (claim_holdsBytes hcb hle) hkc,
    pcs_shake_sponge_of (by rw [hb]; exact hS) (by rw [hl, hSl]; rfl) hrd htop hcb hsc⟩

end
end LeanVM.Guest.B1.Pcs
