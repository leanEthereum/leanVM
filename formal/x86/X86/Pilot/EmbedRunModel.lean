module

public import X86.Pilot.VecBytesFast

/-!
# `kernels::embed_run`'s model: `EMBEDDING`'s nibble tables and `map_fields` of one word

`EMBEDDING = Linear16::new(RMFE_EMBED)` (`crates/stable_prover/keccak_gkr/src/kernels.rs`,
`crates/stable_prover/primitives/src/field/lanes.rs`): `nibbles[o][n][v]` is byte `o` of the sum of the images of the
set bits of `v` at nibble `n`. `map_fields` (`lanes/x86.rs`) sends field `f` of a word, bytes `L = 2 f` and
`H = 2 f + 1`, to byte `o` of its image as four lookups, `t[0][L & 15] ^ t[1][L >> 4] ^ t[2][H & 15] ^ t[3][H >> 4]`
(`imgByte`), the four bytes zero-extended to the word (`mapField`). `RMFE_EMBED`'s images fit 24 bits, so byte 3's
tables are zero (`nib3`) and the binary keeps twelve (`nibL`, the bytes at `.LCPI135_18` to `_29`). The binary's
other tables: `transpose_words`' `(rb, cb)` pairs (`.LCPI135_0`), `map_fields`' `NIBBLES` and `LOW_BYTES` broadcast
(`_17`, `_10`), and the byte shuffles gathering each word's field images (`_15`, `_16`).
-/

namespace X86.Pilot.EmbedRunModel

open X86.Sym X86.Pilot.VecBytes

@[expose] public section

/-- `verifier::keccak::RMFE_EMBED`. -/
def rmfeEmbed : List Nat := [0x40c50b, 0x7f79f2, 0x4b4e0a, 0x72740c, 0x5357da, 0x1d1c9e, 0x04be6e, 0x785246, 0x097cdc,
  0x109e7e, 0x1f1454, 0x213cfc, 0x4cfcc8, 0x775770, 0x187386, 0x818a16]

/-- `Linear16::new(images).nibbles[o][n][v]`. -/
def nibbles (images : List Nat) (o n v : Nat) : Nat :=
  (List.range 16).foldl (fun acc t =>
    if t / 4 = n ∧ v >>> (t % 4) % 2 = 1 then acc ^^^ (images.getD t 0 >>> (8 * o)) % 256 else acc) 0

/-- `EMBEDDING`'s nibble tables of bytes 0 to 2, `(o, n)` at `4 o + n`, as literals. -/
def nibL : List (List Nat) := [
  [0, 11, 242, 249, 10, 1, 248, 243, 12, 7, 254, 245, 6, 13, 244, 255],
  [0, 218, 158, 68, 110, 180, 240, 42, 70, 156, 216, 2, 40, 242, 182, 108],
  [0, 220, 126, 162, 84, 136, 42, 246, 252, 32, 130, 94, 168, 116, 214, 10],
  [0, 200, 112, 184, 134, 78, 246, 62, 22, 222, 102, 174, 144, 88, 224, 40],
  [0, 197, 121, 188, 78, 139, 55, 242, 116, 177, 13, 200, 58, 255, 67, 134],
  [0, 87, 28, 75, 190, 233, 162, 245, 82, 5, 78, 25, 236, 187, 240, 167],
  [0, 124, 158, 226, 20, 104, 138, 246, 60, 64, 162, 222, 40, 84, 182, 202],
  [0, 252, 87, 171, 115, 143, 36, 216, 138, 118, 221, 33, 249, 5, 174, 82],
  [0, 64, 127, 63, 75, 11, 52, 116, 114, 50, 13, 77, 57, 121, 70, 6],
  [0, 83, 29, 78, 4, 87, 25, 74, 120, 43, 101, 54, 124, 47, 97, 50],
  [0, 9, 16, 25, 31, 22, 15, 6, 33, 40, 49, 56, 62, 55, 46, 39],
  [0, 76, 119, 59, 24, 84, 111, 35, 129, 205, 246, 186, 153, 213, 238, 162]]

/-- Table `(o, n)`. -/
def nibT (o n : Nat) : List Nat := nibL.getD (4 * o + n) []

theorem nibL_eq : ∀ o < 3, ∀ n < 4, ∀ v < 16, (nibT o n).getD v 0 = nibbles rmfeEmbed o n v := by decide +kernel

theorem nib3 : ∀ n < 4, ∀ v < 16, nibbles rmfeEmbed 3 n v = 0 := by decide +kernel

theorem nib_lt : ∀ o < 4, ∀ n < 4, ∀ v < 16, nibbles rmfeEmbed o n v < 256 := by decide +kernel

/-- Byte `o` of `EMBEDDING`'s image of the field with low byte `L` and high byte `H`, by `map_fields`' lookups. -/
def imgByte (o L H : Nat) : Nat :=
  nibbles rmfeEmbed o 0 (L % 16) ^^^ nibbles rmfeEmbed o 1 (L / 16 % 16) ^^^ nibbles rmfeEmbed o 2 (H % 16) ^^^
    nibbles rmfeEmbed o 3 (H / 16 % 16)

/-- Field `f`'s low byte and high byte of `x`. -/
def lowB (x : BitVec 64) (f : Nat) : Nat := x.toNat / 2 ^ (16 * f) % 256
def highB (x : BitVec 64) (f : Nat) : Nat := x.toNat / 2 ^ (16 * f + 8) % 256

/-- `map_fields(&EMBEDDING, x)[f]` for one word `x`: field `f`'s 32-bit image, zero-extended. -/
def mapField (x : BitVec 64) (f : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (imgByte 0 (lowB x f) (highB x f) + 256 * imgByte 1 (lowB x f) (highB x f) +
    65536 * imgByte 2 (lowB x f) (highB x f) + 16777216 * imgByte 3 (lowB x f) (highB x f))

theorem xor_lt256 {a b : Nat} (ha : a < 256) (hb : b < 256) : a ^^^ b < 256 :=
  Nat.xor_lt_two_pow (n := 8) ha hb

theorem imgByte_lt {o : Nat} (ho : o < 4) (L H : Nat) : imgByte o L H < 256 :=
  xor_lt256 (xor_lt256 (xor_lt256 (nib_lt o ho 0 (by decide) _ (Nat.mod_lt _ (by decide)))
    (nib_lt o ho 1 (by decide) _ (Nat.mod_lt _ (by decide)))) (nib_lt o ho 2 (by decide) _ (Nat.mod_lt _ (by decide))))
    (nib_lt o ho 3 (by decide) _ (Nat.mod_lt _ (by decide)))

theorem imgByte3 (L H : Nat) : imgByte 3 L H = 0 := by
  unfold imgByte
  rw [nib3 0 (by decide) _ (Nat.mod_lt _ (by decide)), nib3 1 (by decide) _ (Nat.mod_lt _ (by decide)),
    nib3 2 (by decide) _ (Nat.mod_lt _ (by decide)), nib3 3 (by decide) _ (Nat.mod_lt _ (by decide))]
  rfl

/-- Byte `b` of `mapField`: the image's byte below 4, zero above. -/
theorem mapField_byte (x : BitVec 64) (f : Nat) {b : Nat} (hb : b < 8) :
    (mapField x f).toNat / 256 ^ b % 256 = if b < 4 then imgByte b (lowB x f) (highB x f) else 0 := by
  have h0 := imgByte_lt (o := 0) (by decide) (lowB x f) (highB x f)
  have h1 := imgByte_lt (o := 1) (by decide) (lowB x f) (highB x f)
  have h2 := imgByte_lt (o := 2) (by decide) (lowB x f) (highB x f)
  rw [mapField, imgByte3, BitVec.toNat_ofNat]
  rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reducePow, Nat.reduceLT, ↓reduceIte, Nat.mul_zero, Nat.add_zero, imgByte3] <;> omega

/-! ## The tables at their labels -/

/-- A table's bytes, from its entries. -/
def bytesOfNat (l : List Nat) : List UInt8 := l.map UInt8.ofNat

/-- `transpose_words`' `(rb, cb)` pairs from the second, `[(0, 1), (1, 0)]`, as words (`.LCPI135_0`). -/
def t0B : List UInt8 := bytesOfNat [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0]
/-- `NIBBLES`' dword (`.LCPI135_17`) and `LOW_BYTES`' word (`.LCPI135_10`). -/
def t17B : List UInt8 := bytesOfNat [15, 15, 15, 15]
def t10B : List UInt8 := bytesOfNat [255, 0]
/-- The byte shuffles gathering each word's field images (`.LCPI135_15`, `_16`). -/
def t15B : List UInt8 := bytesOfNat [0, 1, 8, 9, 2, 3, 10, 11, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 24, 25, 18, 19, 26,
  27, 24, 25, 26, 27, 28, 29, 30, 31]
def t16B : List UInt8 := bytesOfNat [4, 5, 12, 13, 6, 7, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 28, 29, 22, 23,
  30, 31, 24, 25, 26, 27, 28, 29, 30, 31]
/-- `EMBEDDING.nibbles[o][n]`'s bytes. -/
def nibB (o n : Nat) : List UInt8 := (List.range 16).map fun v => UInt8.ofNat (nibbles rmfeEmbed o n v)
/-- The nibble tables at `.LCPI135_18` to `_29`, `(o, n)`. -/
def nibAt : List (Nat × Nat) := [(1, 1), (1, 0), (1, 3), (1, 2), (0, 3), (0, 2), (0, 1), (2, 1), (0, 0), (2, 3),
  (2, 2), (2, 0)]

/-- The labels of the tables the loop reads, in region order from 3. -/
def tabL : List Label := [".LCPI.Kernels_embed_run_82bfd8a1.17", ".LCPI.Kernels_embed_run_82bfd8a1.18", ".LCPI.Kernels_embed_run_82bfd8a1.19", ".LCPI.Kernels_embed_run_82bfd8a1.20", ".LCPI.Kernels_embed_run_82bfd8a1.21", ".LCPI.Kernels_embed_run_82bfd8a1.22",
  ".LCPI.Kernels_embed_run_82bfd8a1.23", ".LCPI.Kernels_embed_run_82bfd8a1.24", ".LCPI.Kernels_embed_run_82bfd8a1.25", ".LCPI.Kernels_embed_run_82bfd8a1.26", ".LCPI.Kernels_embed_run_82bfd8a1.27", ".LCPI.Kernels_embed_run_82bfd8a1.28", ".LCPI.Kernels_embed_run_82bfd8a1.29",
  ".LCPI.Kernels_embed_run_82bfd8a1.10", ".LCPI.Kernels_embed_run_82bfd8a1.15", ".LCPI.Kernels_embed_run_82bfd8a1.16"]

/-- Their bytes. -/
def tabB : List (List UInt8) := [t17B] ++ nibAt.map (fun p => nibB p.1 p.2) ++ [t10B, t15B, t16B]

/-- A table's bytes, little-endian. -/
def leNat (bs : List UInt8) : Nat := bs.foldr (fun b acc => b.toNat + 256 * acc) 0

/-- A table of region `r` as literals: words, or one literal if shorter than a word. -/
def knownOf (r : Nat) (bs : List UInt8) : List Write :=
  if bs.length < 8 then [⟨r, 0, bs.length, .lit (leNat bs)⟩]
  else (List.range (bs.length / 8)).map fun i => ⟨r, 8 * i, 8, .lit (leNat ((bs.drop (8 * i)).take 8))⟩

theorem t0_known : knownOk 1 t0B (knownOf 1 t0B) = true := by decide +kernel

theorem tab_known : ∀ i < 16, knownOk (3 + i) (tabB.getD i []) (knownOf (3 + i) (tabB.getD i [])) = true := by
  decide +kernel

end

end X86.Pilot.EmbedRunModel
