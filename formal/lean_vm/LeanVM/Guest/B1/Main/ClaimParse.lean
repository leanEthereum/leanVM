/-
  LeanVM.Guest.B1.Main.ClaimParse

  A claim read back from its eight cells: the key and the message where `packedClaimCells` puts
  them, so that cells are a claim's exactly when they are the cells of the claim read from them.
-/

module

public import Statement.LeanVmGuest
import Common.Codec
import Common.Lanes

/-!
# Claims from their cells

A claim's eight cells (`packedClaimCells p x m`, either scheme) hold, in their bytes
(`E.toBytes`, sixteen a cell): the public parameter `p` at bytes `0` to `18`, the digest input's
bytes `16` to `64` at bytes `32` to `80` (so the root, input bytes `36` to `54`, at `52` to `70`),
and its bytes `8m` to `8m + 48` at bytes `80` to `128`. The message follows the framing's context:
leanXMSS's input bytes `82` to `118` (`m = 10`) at bytes `82` to `118`, leanSPHINCS's input bytes
`96` to `132` (`m = 12`) at bytes `80` to `116`.

* `LeanXmssClaim.ofCells`, `LeanSphincsClaim.ofCells`: the claim read from cells;
* `LeanXmssClaim.ofCells_cells`, `LeanSphincsClaim.ofCells_cells`: a claim's cells read back give
  the claim;
* `LeanXmssClaim.noneHas_of_ne`, `LeanSphincsClaim.noneHas_of_ne`: cells that are not the cells of
  the claim read from them are no claim's (`NoneHas`).
-/

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The bytes `[a, b)` of cells. -/
def cellsBytesRange (cells : List E) (a b : Nat) : List UInt8 :=
  ((cells.flatMap E.toBytes).drop a).take (b - a)

/-- `n` bytes as a vector, zero past the list's end. -/
def bytesVector (n : Nat) (bytes : List UInt8) : Vector UInt8 n :=
  Vector.ofFn fun i ↦ bytes.getD i 0

/-- **The leanXMSS claim of cells**: the key's root (bytes `52` to `70`) then its parameter (bytes
`0` to `18`), and the message (bytes `82` to `118`). -/
def LeanXmssClaim.ofCells (cells : List E) : LeanXmssClaim :=
  (⟨bytesVector 36 (cellsBytesRange cells 52 70 ++ cellsBytesRange cells 0 18)⟩,
    ⟨bytesVector 36 (cellsBytesRange cells 82 118)⟩)

/-- **The leanSPHINCS claim of cells**: the key's `PK.seed` (bytes `0` to `18`) then its root (bytes
`52` to `70`), and the message (bytes `80` to `116`). -/
def LeanSphincsClaim.ofCells (cells : List E) : LeanSphincsClaim :=
  (⟨bytesVector 36 (cellsBytesRange cells 0 18 ++ cellsBytesRange cells 52 70)⟩,
    ⟨bytesVector 36 (cellsBytesRange cells 80 116)⟩)


end

/-! ## Reading a claim back -/

public section

/-- The bytes of a list of length `n` read one by one. -/
private theorem range_map_getD {l : List UInt8} {n : Nat} (h : l.length = n) :
    (List.range n).map (fun k ↦ l.getD k 0) = l := by
  subst h
  apply List.ext_getElem (by simp)
  intro i _ h2
  simp [List.getElem?_eq_getElem h2]

/-- `n` bytes of a list read from `a` on: its bytes `[a, a + n)`. -/
private theorem range_map_getD_add (l : List UInt8) (a n : Nat) :
    (List.range n).map (fun k ↦ l.getD (a + k) 0) =
      (List.range n).map (fun k ↦ (l.drop a).getD k 0) := by
  refine List.map_congr_left fun k _ ↦ ?_
  simp [List.getD_eq_getElem?_getD]

/-- The last block `packedClaimCells` reads. -/
private def claimBlock (x : List UInt8) : List UInt8 := if x.length < rate then padBlock x else x

/-- The bytes of a claim's cells: `p`'s first `24` bytes, eight zeros, the block's bytes `16` to
`64` and `8m` to `8m + 48` (by lanes). -/
private theorem packedClaimCells_bytes (p x : List UInt8) (m : Nat) :
    (packedClaimCells p x m).flatMap E.toBytes =
      (wordBytes (littleEndianLane p 0) ++ wordBytes (littleEndianLane p 1)) ++
        (wordBytes (littleEndianLane p 2) ++ wordBytes 0) ++ wordBytes (littleEndianLane (claimBlock x) 2) ++
        ((List.range 5).flatMap fun l ↦ wordBytes (littleEndianLane (claimBlock x) (3 + l))) ++
        ((List.range 6).flatMap fun l ↦ wordBytes (littleEndianLane (claimBlock x) (m + l))) := by
  simp [packedClaimCells, claimBlock, E.toBytes, E.limb, K.toBytes, List.range_succ]
  rfl

private theorem bytes_0_18 (p x : List UInt8) (m : Nat) :
    cellsBytesRange (packedClaimCells p x m) 0 18 = (List.range 18).map fun k ↦ p.getD k 0 := by
  simp only [cellsBytesRange, packedClaimCells_bytes, LeanVM.RpmVcv.wordBytes_leLane]
  rfl

private theorem bytes_52_70 (p x : List UInt8) (m : Nat) :
    cellsBytesRange (packedClaimCells p x m) 52 70 =
      (List.range 18).map fun k ↦ (claimBlock x).getD (36 + k) 0 := by
  simp only [cellsBytesRange, packedClaimCells_bytes, LeanVM.RpmVcv.wordBytes_leLane]
  rfl

private theorem bytes_82_118 (p x : List UInt8) :
    cellsBytesRange (packedClaimCells p x 10) 82 118 =
      (List.range 36).map fun k ↦ (claimBlock x).getD (82 + k) 0 := by
  simp only [cellsBytesRange, packedClaimCells_bytes, LeanVM.RpmVcv.wordBytes_leLane]
  rfl

private theorem bytes_80_116 (p x : List UInt8) :
    cellsBytesRange (packedClaimCells p x 12) 80 116 =
      (List.range 36).map fun k ↦ (claimBlock x).getD (96 + k) 0 := by
  simp only [cellsBytesRange, packedClaimCells_bytes, LeanVM.RpmVcv.wordBytes_leLane]
  rfl

/-- A vector's bytes read back. -/
private theorem bytesVector_toList {n : Nat} (v : Vector UInt8 n) : bytesVector n v.toList = v := by
  ext i hi
  simp [bytesVector, List.getD_eq_getElem?_getD]

/-- 36 bytes split in halves and decoded, then encoded again. -/
private theorem halves {v : Vector UInt8 36} :
    HashSig.littleEndianBytes 18 (HashSig.ofLittleEndianBytes 18 (v.toList.take 18)) ++
      HashSig.littleEndianBytes 18 (HashSig.ofLittleEndianBytes 18 (v.toList.drop 18)) =
      v.toList := by
  rw [HashSig.littleEndianBytes_ofLittleEndianBytes (by simp),
    HashSig.littleEndianBytes_ofLittleEndianBytes (by simp), List.take_append_drop]

/-- `n` bytes of a list from `a` on, when they are the list `mid` there. -/
private theorem range_map_mid {l pre mid rest : List UInt8} {a n : Nat}
    (h : l = pre ++ mid ++ rest) (ha : pre.length = a) (hn : mid.length = n) :
    (List.range n).map (fun k ↦ l.getD (a + k) 0) = mid := by
  subst ha hn
  rw [range_map_getD_add, h, List.append_assoc, List.drop_left]
  refine (List.map_congr_left fun k hk ↦ ?_).trans (range_map_getD rfl)
  have hk : k < mid.length := by simpa using hk
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private theorem length_le18 (v : BitVec 144) : (HashSig.littleEndianBytes 18 v).length = 18 :=
  HashSig.length_littleEndianBytes 18 v

/-- The padded last block keeps the bytes it pads. -/
private theorem padBlock_getD {x : List UInt8} (hx : x.length < rate - 1) {i : Nat}
    (hi : i < x.length) : (padBlock x).getD i 0 = x.getD i 0 := by
  simp [padBlock, List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
    show x.length ≠ i by omega, show rate - 1 ≠ i by omega]

/-- **A leanXMSS claim read back from its cells** is the claim. -/
theorem LeanXmssClaim.ofCells_cells (c : LeanXmssClaim) : LeanXmssClaim.ofCells c.cells = c := by
  obtain ⟨⟨pk⟩, ⟨m⟩⟩ := c
  set f := LeanXmss.PublicKey.fields ⟨pk⟩
  set x := LeanXmss.claimDigestInput f ⟨m⟩
  have hl : x.length = 122 := by
    simp [x, LeanXmss.claimDigestInput, LeanXmss.digestInput, LeanXmss.framedMessage, LeanXmss.context,
      length_le18, HashSig.length_littleEndianBytes_digest, HashSig.bigEndianBytes]
  have hx : ∀ a n, a + n ≤ 122 → (List.range n).map (fun k ↦ (claimBlock x).getD (a + k) 0) =
      (List.range n).map (fun k ↦ x.getD (a + k) 0) := fun a n h ↦ by
    have hb : claimBlock x = padBlock x := by simp [claimBlock, hl, rate]
    refine List.map_congr_left fun k hk ↦ ?_
    rw [hb, padBlock_getD (by rw [hl]; decide) (by simp at hk; omega)]
  have hroot : (List.range 18).map (fun k ↦ x.getD (36 + k) 0) = HashSig.littleEndianBytes 18 f.root :=
    range_map_mid (pre := HashSig.littleEndianBytes 18 0 ++ HashSig.littleEndianBytes 18 f.parameter)
      (by simp only [x, LeanXmss.claimDigestInput, LeanXmss.digestInput, List.append_assoc]; exact rfl)
      (by simp [length_le18]) (HashSig.length_littleEndianBytes_digest _)
  have hmsg : (List.range 36).map (fun k ↦ x.getD (82 + k) 0) = m.toList :=
    range_map_mid (pre := HashSig.littleEndianBytes 18 0 ++ HashSig.littleEndianBytes 18 f.parameter ++
        HashSig.littleEndianBytes 18 f.root ++ ([0, UInt8.ofNat LeanXmss.context.length] ++ LeanXmss.context))
      (by simp only [x, LeanXmss.claimDigestInput, LeanXmss.digestInput, LeanXmss.framedMessage,
        List.append_assoc]; exact rfl)
      (by simp [length_le18, HashSig.length_littleEndianBytes_digest, LeanXmss.context])
      (by simp)
  simp only [LeanXmssClaim.ofCells, LeanXmssClaim.cells, bytes_0_18, bytes_52_70, bytes_82_118]
  rw [← show f = (LeanXmss.PublicKey.mk pk).fields from rfl, hx 36 18 (by decide), hx 82 36 (by decide),
    hroot, hmsg, range_map_getD (length_le18 _)]
  simp only [f, LeanXmss.PublicKey.fields, halves, bytesVector_toList]

/-- **A leanSPHINCS claim read back from its cells** is the claim. -/
theorem LeanSphincsClaim.ofCells_cells (c : LeanSphincsClaim) :
    LeanSphincsClaim.ofCells c.cells = c := by
  obtain ⟨⟨pk⟩, ⟨m⟩⟩ := c
  set x := Sphincs.messageDigestInput (List.replicate 18 0) (pk.toList.take 18) (pk.toList.drop 18) m.toList
  have hl : x.length = 132 := by
    simp [x, Sphincs.messageDigestInput, Sphincs.messageFrame, Sphincs.contextString]
  have hx : ∀ a n, a + n ≤ 132 → (List.range n).map (fun k ↦ (claimBlock x).getD (a + k) 0) =
      (List.range n).map (fun k ↦ x.getD (a + k) 0) := fun a n h ↦ by
    have hb : claimBlock x = padBlock x := by simp [claimBlock, hl, rate]
    refine List.map_congr_left fun k hk ↦ ?_
    rw [hb, padBlock_getD (by rw [hl]; decide) (by simp at hk; omega)]
  have hroot : (List.range 18).map (fun k ↦ x.getD (36 + k) 0) = pk.toList.drop 18 :=
    range_map_mid (pre := List.replicate 18 0 ++ pk.toList.take 18)
      (by simp only [x, Sphincs.messageDigestInput, List.append_assoc]; exact rfl) (by simp) (by simp)
  have hmsg : (List.range 36).map (fun k ↦ x.getD (96 + k) 0) = m.toList :=
    range_map_mid (rest := []) (pre := List.replicate 18 0 ++ pk.toList.take 18 ++ pk.toList.drop 18 ++
        Sphincs.messageFrame)
      (by simp only [x, Sphincs.messageDigestInput, List.append_assoc, List.append_nil])
      (by simp [Sphincs.messageFrame, Sphincs.contextString]) (by simp)
  simp only [LeanSphincsClaim.ofCells, LeanSphincsClaim.cells, bytes_0_18, bytes_52_70, bytes_80_116]
  rw [hx 36 18 (by decide), hx 96 36 (by decide), hroot, hmsg,
    range_map_getD (show (pk.toList.take 18).length = 18 by simp), List.take_append_drop, bytesVector_toList,
    bytesVector_toList]

/-- Cells that are not the cells of the leanXMSS claim read from them are no leanXMSS claim's. -/
theorem LeanXmssClaim.noneHas_of_ne {cells : List E} (h : (LeanXmssClaim.ofCells cells).cells ≠ cells) :
    LeanXmssClaim.NoneHas cells := fun c hc ↦ h (by rw [← hc, LeanXmssClaim.ofCells_cells])

/-- Cells that are not the cells of the leanSPHINCS claim read from them are no leanSPHINCS
claim's. -/
theorem LeanSphincsClaim.noneHas_of_ne {cells : List E}
    (h : (LeanSphincsClaim.ofCells cells).cells ≠ cells) : LeanSphincsClaim.NoneHas cells :=
  fun c hc ↦ h (by rw [← hc, LeanSphincsClaim.ofCells_cells])

end

end LeanVM.Node
