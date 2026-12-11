/-
  LeanVM.Guest.B1.Sig.SphincsDigest

  `verify_lean_sphincs`'s claim cells and `H_msg`: a canonical claim's cells hold `P` and the
  digest input's block, `H_msg`'s row writes the message digest, whose bits the windows' index and
  the FORS leaf indices are.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsMdBits
public import LeanVM.Guest.B1.Sig.KDigest
public import LeanVM.Guest.B1.Sig.ByteValue
public import LeanVM.Guest.B1.Sig.SphincsSig
import LeanVM.Guest.Value.Tower
import LeanVM.Parameters.Field
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The claim's cells and `H_msg`

The two words at `signer` are the digest of the claim's hinted cells (`sp_claim_sound`). A
canonical claim's cells (`Node.LeanSphincsClaim.cells`) hold `P`'s lanes `0` to `2` in cells `0`
and `1`, and the lane pairs of the claim's block, the padded `0^18 ‖ P ‖ root ‖ M'`
(`KDigest.spBlock`), in cells `2` to `7` (`spCell_canon`). So `EP0` holds `P`'s first sixteen bytes
(`sp_c0_bytes`), `c[1] + l·2^16` its last two and the layer (`sp_ep_bytes`), and cells `3`, `4` the
key's root at byte `4` (`sp_root_canon`).

`H_msg`'s row (`spDigCmd`) reads `rand[0]`, the claim's cell `2` plus `R`'s last two bytes through
the window table, the claim's cells `3`, `4`, the frame's two cells and the claim's cells `5` to `7`:
its two cells are Keccak-256 of `R ‖ P ‖ root ‖ M'` for the signature's `R` (`KDigest.sphincsDigest_row`),
so the message digest is the windows' index and the FORS leaf indices (`sp_messageDigest`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-! ## The claim -/

/-- **The claim at the pointer is the digest of the hinted cells**: the prologue's two loads and the
cells' sponge. -/
theorem sp_claim_sound (hs : Cmd.SatList rd ρ sphincsRef) : ClaimAt rd (ρ .signer) (Node.cellsDigest (spCs ρ)) := by
  obtain ⟨hpro, -⟩ := sp_ref_parts hs
  simp only [spPrologue, Cmd.satList_append] at hpro
  obtain ⟨⟨⟨⟨⟨⟨hl, hk⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hpro
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true] at hl
  obtain ⟨hl0, hl1⟩ := hl
  have hd := sponge_digest (fun _ => kn 0) ((List.range 8).map fun i => sv (.c i)) (m := 8) (by simp)
    [sv (.sk 0), sv (.sk 1)] (Or.inr rfl) hk
  have hcs : ((List.range 8).map fun i => sv (.c i)).map (Tm.eval ρ) = spCs ρ := by
    simp [spCs, Tm.eval]
  have hb : cellsBytes (spCs ρ) = (spCs ρ).flatMap E.toBytes := rfl
  rw [hcs, hb] at hd
  simp only [List.map_cons, List.map_nil, Tm.eval, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.cons.injEq, and_true] at hd
  change LoadHolds rd (ρ .signer) 0 (ρ (.sk 0)) at hl0
  change LoadHolds rd (ρ .signer) 1 (ρ (.sk 1)) at hl1
  refine ⟨?_, ?_⟩
  · simp only [digestCells, Node.cellsDigest, List.getD_cons_zero]
    rw [← hd.1]; exact hl0
  · simp only [digestCells, Node.cellsDigest, List.getD_cons_succ, List.getD_cons_zero]
    rw [← hd.2]; exact hl1

/-! ## The canonical claim's cells -/

/-- The key's `P`, its first 18 bytes, and its root, the rest. -/
abbrev spP (pk : Sphincs.PublicKey) : List UInt8 := pk.bytes.toList.take 18
abbrev spPkRoot (pk : Sphincs.PublicKey) : List UInt8 := pk.bytes.toList.drop 18

theorem length_spP (pk : Sphincs.PublicKey) : (spP pk).length = 18 := by simp
theorem length_spPkRoot (pk : Sphincs.PublicKey) : (spPkRoot pk).length = 18 := by simp

/-- The claim's block: `0^18 ‖ P ‖ root ‖ M'`, padded. -/
abbrev spB0 (pk : Sphincs.PublicKey) (m : HashSig.Message) : List UInt8 :=
  spBlock (spP pk) (spPkRoot pk) m.bytes.toList

/-- **A canonical claim's cells**: `P`'s lanes `0`, `1` and `2`, then the block's lane pairs `1` to
`3` and `6` to `8`. -/
theorem spCell_canon {pk : Sphincs.PublicKey} {m : HashSig.Message}
    (hc : spCs ρ = Node.LeanSphincsClaim.cells (pk, m)) :
    ρ (.c 0) = lanePair (spP pk) 0 ∧ ρ (.c 1) = E.ofLimbs (K.ofLane (littleEndianLane (spP pk) 2)) 0 ∧
      ρ (.c 2) = lanePair (spB0 pk m) 1 ∧ ρ (.c 3) = lanePair (spB0 pk m) 2 ∧ ρ (.c 4) = lanePair (spB0 pk m) 3 ∧
      ρ (.c 5) = lanePair (spB0 pk m) 6 ∧ ρ (.c 6) = lanePair (spB0 pk m) 7 ∧ ρ (.c 7) = lanePair (spB0 pk m) 8 := by
  have hl : (Sphincs.messageDigestInput (List.replicate 18 0) (spP pk) (spPkRoot pk) m.bytes.toList).length < rate := by
    simp [Sphincs.messageDigestInput, length_messageFrame, rate]
  have e : ∀ i < 8, ρ (.c i) = (Node.LeanSphincsClaim.cells (pk, m)).getD i 0 := fun i hi => by
    have := congrArg (fun l : List E => l.getD i 0) hc
    simpa [spCs, hi] using this
  have hcells : Node.LeanSphincsClaim.cells (pk, m) = [lanePair (spP pk) 0,
      E.ofLimbs (K.ofLane (littleEndianLane (spP pk) 2)) 0, lanePair (spB0 pk m) 1, lanePair (spB0 pk m) 2,
      lanePair (spB0 pk m) 3, lanePair (spB0 pk m) 6, lanePair (spB0 pk m) 7, lanePair (spB0 pk m) 8] := by
    unfold Node.LeanSphincsClaim.cells Node.packedClaimCells
    dsimp only
    split
    · rfl
    · exact absurd hl ‹_›
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e _ (by omega), hcells] <;> rfl

/-- A lane's eight bytes. -/
theorem wordBytes_leLane_take {B : List UInt8} {a : ℕ} (h : 8 * a + 8 ≤ B.length) :
    wordBytes (littleEndianLane B a) = (B.drop (8 * a)).take 8 := by
  refine List.ext_getElem (by simp [wordBytes_eq_map]; omega) fun k h1 h2 => ?_
  have hk : k < 8 := by simpa [wordBytes_eq_map] using h1
  simp only [wordBytes_eq_map, List.getElem_map, List.getElem_range, byteOf_lane _ _ hk, List.getElem_take,
    List.getElem_drop]
  rw [List.getD_eq_getElem _ _ (by omega)]

/-- **`EP0` holds `P`'s first sixteen bytes.** -/
theorem sp_c0_bytes {pk : Sphincs.PublicKey} {m : HashSig.Message}
    (hc : spCs ρ = Node.LeanSphincsClaim.cells (pk, m)) : cellBytes (ρ (.c 0)) = (spP pk).take 16 := by
  rw [(spCell_canon hc).1]
  have hP := length_spP pk
  show wordBytes (littleEndianLane (spP pk) 0) ++ wordBytes (littleEndianLane (spP pk) 1) = _
  rw [wordBytes_leLane_take (a := 0) (by omega), wordBytes_leLane_take (a := 1) (by omega),
    show (8 : ℕ) * 0 = 0 from rfl, List.drop_zero, show (8 : ℕ) * 1 = 8 from rfl, show (16 : ℕ) = 8 + 8 from rfl,
    List.take_add]

/-- **A layer's `ep`, `c[1] + l·2^16`, holds `P`'s last two bytes and the layer**, its high limb
zero. -/
theorem sp_ep_bytes {pk : Sphincs.PublicKey} {m : HashSig.Message}
    (hc : spCs ρ = Node.LeanSphincsClaim.cells (pk, m)) {l : ℕ} (hl : l < 3) :
    K.toBytes (((spEpTm l).eval ρ).limb 0) = (spP pk).drop 16 ++ Sphincs.bigEndian 1 l ++ List.replicate 5 0 ∧
      ((spEpTm l).eval ρ).limb 1 = 0 := by
  have h1 := (spCell_canon hc).2.1
  have e : (spEpTm l).eval ρ = E.ofLimbs (K.ofLane (littleEndianLane (spP pk) 2) + K.ofBits (l * 2 ^ 16)) 0 := by
    unfold spEpTm
    split
    · rename_i h
      subst h
      rw [show K.ofBits (0 * 2 ^ 16) = 0 from rfl, add_zero]
      exact h1
    · show ρ (.c 1) + word (l * 2 ^ 16) 0 = _
      rw [h1]
      show E.ofLimbs _ (0 + K.ofBits 0) = _
      rw [show K.ofBits 0 = 0 from rfl, add_zero]
      rfl
  rw [e]
  refine ⟨?_, rfl⟩
  show (List.range 8).map (byteOf ((littleEndianLane (spP pk) 2) ^^^ UInt64.ofNat (l * 2 ^ 16))) = _
  have hP := length_spP pk
  refine List.ext_getElem (by simp [Sphincs.bigEndian, hP]) fun k h1 h2 => ?_
  have hk : k < 8 := by simpa using h1
  rw [List.getElem_map, List.getElem_range, byteOf_xor, byteOf_lane _ _ hk]
  have hb := byteOf_ofNat_eq (n := l * 2 ^ 16) (m := if k = 2 then l else 0) hk (by
    interval_cases k <;> simp <;> omega)
  rw [hb, ← List.getD_eq_getElem _ 0 h2]
  interval_cases k <;> simp [Sphincs.bigEndian, List.getD_eq_getElem?_getD, hP]

/-- **A canonical claim's root**: its cells `3` and `4` hold the key's root at byte `4`. -/
theorem sp_root_canon {pk : Sphincs.PublicKey} {m : HashSig.Message}
    (hc : spCs ρ = Node.LeanSphincsClaim.cells (pk, m)) :
    placedBytes 2 (ρ (.c 3)) (ρ (.c 4)) = spPkRoot pk := by
  obtain ⟨-, -, -, h3, h4, -⟩ := spCell_canon hc
  have hP := length_spP pk
  have hR := length_spPkRoot pk
  have hX : (Sphincs.messageDigestInput (List.replicate 18 0) (spP pk) (spPkRoot pk) m.bytes.toList).length = 132 := by
    simp [Sphincs.messageDigestInput, length_messageFrame]
  have hB : ∀ j < 18, (spB0 pk m).getD (36 + j) 0 = (spPkRoot pk).getD j 0 := fun j hj => by
    rw [spB0, spBlock, padBlock_getD _ (by omega) (by omega), hX, ite_eq_left (by omega)]
    simp only [Sphincs.messageDigestInput, List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_append _ _ _ _ (by simp; omega)]
    simp only [List.length_replicate, hP]
    congr 1
    omega
  rw [h3, h4]
  have hc2 : (lanePair (spB0 pk m) 2).toBytes ++ (lanePair (spB0 pk m) 3).toBytes =
      cellsBytes [lanePair (spB0 pk m) 2, lanePair (spB0 pk m) 3] := by
    simp only [cellsBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  unfold placedBytes
  rw [hc2]
  refine List.ext_getElem (by simp [cellsBytes, cellBytes, K.toBytes, wordBytes_eq_map, hR]) fun j h1 h2 => ?_
  have hj : j < 18 := by rw [hR] at h2; exact h2
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, ← hB j hj, List.getD_eq_getElem?_getD,
    List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop, ← List.getD_eq_getElem?_getD,
    getD_cellsBytes]
  rw [show ((2 : Fin 8) : ℕ) = 2 from rfl]
  by_cases h16 : 2 * 2 + j < 16
  · rw [show (2 * 2 + j) / 16 = 0 by omega, List.getD_cons_zero, cellByte_lanePair _ _ (by omega)]
    congr 1
    omega
  · rw [show (2 * 2 + j) / 16 = 1 by omega, List.getD_cons_succ, List.getD_cons_zero,
      cellByte_lanePair _ _ (by omega)]
    congr 1
    omega

/-! ## `H_msg` -/

/-- The digest's two cells' bytes. -/
theorem digestBytes_halves (D : Digest256) :
    digestBytes D = (digestHalves D).1.toBytes ++ (digestHalves D).2.toBytes := by
  rcases D with ⟨⟨l⟩, hl⟩
  simp only [List.size_toArray] at hl
  match l, hl with
  | [a, b, c, d], _ => simp [digestBytes, digestHalves, E.toBytes, K.toBytes]

/-- The prologue's parts: `R`'s two bytes through the window table and `H_msg`'s row. -/
theorem sp_prologue_dig (hs : Cmd.SatList rd ρ sphincsRef) :
    (∀ j < 2, Cmd.SatList rd ρ (spByte j)) ∧ Cmd.Sat rd ρ spDigCmd := by
  obtain ⟨hpro, -⟩ := sp_ref_parts hs
  simp only [spPrologue, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil,
    and_true] at hpro
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hD⟩, hdig⟩, -⟩, -⟩ := hpro
  exact ⟨fun j hj => hD j (Nat.zero_le _) hj, hdig⟩

/-- **The message digest of the signature's `R` is the windows' index and the FORS leaf
indices**: with a canonical claim's cells, `R`'s last two bytes through the window table and the
check's commands. -/
theorem sp_messageDigest (hs : Cmd.SatList rd ρ sphincsRef) (hr : ImageReader rd) (hb : ByteBits rd (ρ .bb))
    {pk : Sphincs.PublicKey} {m : HashSig.Message} (hc : spCs ρ = Node.LeanSphincsClaim.cells (pk, m)) :
    Id.run (Sphincs.messageDigest (m := Id) keccakF1600 (spRandBytes ρ) (spP pk) (spPkRoot pk) m.bytes.toList) =
      (spIndexOf ρ, spIndicesOf ρ) := by
  obtain ⟨hbytes, hdig⟩ := sp_prologue_dig hs
  have hbyte : ∀ j < 2, logG (ρ (.rand (1 + j))) 256 < 256 ∧ ρ (.rbyte j) = word (logG (ρ (.rand (1 + j))) 256) 0 :=
    fun j hj => by
      have h := hbytes j hj
      simp only [spByte, Cmd.satList_cons, Cmd.satList_nil, and_true] at h
      exact byte_value_sound hr (bb := sv .bb) hb h.1 h.2
  obtain ⟨hb0, hr0⟩ : logG (ρ (.rand 1)) 256 < 256 ∧ ρ (.rbyte 0) = word (logG (ρ (.rand 1)) 256) 0 :=
    hbyte 0 (by omega)
  obtain ⟨hb1, hr1⟩ : logG (ρ (.rand 2)) 256 < 256 ∧ ρ (.rbyte 1) = word (logG (ρ (.rand 2)) 256) 0 :=
    hbyte 1 (by omega)
  set b0 := logG (ρ (.rand 1)) 256
  set b1 := logG (ρ (.rand 2)) 256
  obtain ⟨-, -, hc2, hc3, hc4, hc5, hc6, hc7⟩ := spCell_canon hc
  have hP := length_spP pk
  have hR := length_spPkRoot pk
  have hM : m.bytes.toList.length = 36 := by simp
  have h : KeccakHolds (.ofBits { outTwo := true })
      ([ρ (.rand 0), ρ (.c 2) + word (b0 + 256 * b1) 0, ρ (.c 3), ρ (.c 4), spFrame0, spFrame1, ρ (.c 5),
        ρ (.c 6), ρ (.c 7)] ++ [0, 0, 0, 0] ++ [0, 0, 0, 0]) [ρ (.d 0), ρ (.d 1)] := by
    rw [← rand_bytes_word hb0 hb1, ← hr0, ← hr1]
    exact hdig.2.2
  have hd := sphincsDigest_row hP hR hM hb0 hb1 hc2 hc3 hc4 (sphincs_frame0 hP hR hM) (sphincs_frame1 hP hR hM)
    hc5 hc6 hc7 h
  have hD : (ρ (.d 0)).toBytes ++ (ρ (.d 1)).toBytes = Id.run (Sphincs.keccak (m := Id) keccakF1600
      (Sphincs.messageDigestInput (spRandBytes ρ) (spP pk) (spPkRoot pk) m.bytes.toList)) := by
    rw [show Id.run (Sphincs.keccak (m := Id) keccakF1600
      (Sphincs.messageDigestInput (spRandBytes ρ) (spP pk) (spPkRoot pk) m.bytes.toList)) =
      digestBytes (keccak256 (Sphincs.messageDigestInput (spRandBytes ρ) (spP pk) (spPkRoot pk) m.bytes.toList))
      from rfl, digestBytes_halves, show spRandBytes ρ = cellBytes (ρ (.rand 0)) ++ [UInt8.ofNat b0, UInt8.ofNat b1]
      from rfl, ← hd]
  rw [messageDigest_eq, ← hD, sp_md_cells hs]

end
end LeanVM.Guest.B1.Sig
