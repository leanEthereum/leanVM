module

public import ProverAsm.Model.KeccakGkr.Power.Model

/-!
# A model of `table_maps.rs`

A model of `crates/prover/keccak_gkr/src/table_maps.rs` on the pinned tier (AVX2, no GFNI): the
table's row of a group by byte maps. A position's value in a group is GF(2)-linear in the group's
`256` instance bits, so `RowMaps::new` computes the image of each bit (`imageWide`, reduced by
`reduce_row`) and gathers them into one `8×8` bit matrix per input byte `t < 32` and output byte
`o < 24` (`matrixOf`), each as two `vpshufb` tables of its images of the nibbles (`nibbleTable`).
`RowMaps::rows` then sums, per position, the products of the matrices by the group's bytes
(`outByte`) and lays the `24` bytes out as the entry's three words (`mapRow`).

The model is per position and byte; the registers' transposes (`transpose_group_bytes`,
`byte_planes_to_words`) move bytes and are not modelled, nor is the vector `reduce_row`, whose
portable form is `PowerField.reduceRowPortable`.
-/

namespace ProverAsm.Model.KeccakGkr.Power

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-! ## Byte maps -/

/-- `count_ones() & 1` of a byte: the parity of its bits. -/
def parity8 (y : Nat) : Bool := (List.range 8).foldl (fun acc c ↦ acc ^^ y.testBit c) false

/-- The byte map of a matrix `m` (`matrix`'s `image`): output bit `k` is the parity of the input
against matrix byte `7 - k`. -/
def byteImage (m x : Nat) : Nat :=
  (List.range 8).foldl (fun r k ↦
    r ||| (if parity8 ((m >>> (8 * (7 - k))) % 256 &&& x) then 1 else 0) <<< k) 0

/-- `matrix(m)` without GFNI: the two `vpshufb` tables, entry `i < 16` the image of the low
nibble `i`, entry `16 + i` the image of the high nibble `i`. -/
def nibbleTable (m : Nat) : Nat → Nat := fun i ↦ byteImage m ((i % 16) <<< (4 * (i / 16)))

/-- `product(input(x), table)` on a byte: the table's entries at its low and high nibbles,
summed. -/
def nibbleProduct (table : Nat → Nat) (x : Nat) : Nat := table (x % 16) ^^^ table (16 + x / 16 % 16)

/-! ## `RowMaps::new` -/

/-- `RowMaps::new`'s `wide`: image `16q + i` (bit `i` of pack `q`) is unit embedding `i` times
pack `q`'s weight, four words laid out by word, `fold k q` word `k` of pack `q`'s weight. -/
def imageWide (fold : Nat → Nat → Nat) : Nat → Nat := fun n ↦
  addMul 1 3 (fun _ ↦ rmfeEmbed.getD (n % 256 % 16) 0) (fun k ↦ fold k (n % 256 / 16))
    (fun _ ↦ 0) (n / 256)

/-- `RowMaps::new`'s `images`: the images reduced (`reduce_row` over the `256` images). -/
def images (F : PowerField) (fold : Nat → Nat → Nat) : Nat → Nat :=
  F.reduceRowPortable (fun _ ↦ 0) (imageWide fold) 256

/-- `RowMaps::new`'s `bit(image, n)`: bit `n` of an image. -/
def imageBit (img : Nat → Nat) (image n : Nat) : Nat := img (n / 64 * 256 + image) >>> (n % 64) % 2

/-- `RowMaps::new`'s matrix of input byte `t` and output byte `o`: byte `7 - k` holds, at bit
`c`, bit `8o + k` of the image of bit `c` of byte `t` (bit `8 (t % 2) + c` of pack `t / 2`). -/
def matrixOf (img : Nat → Nat) (t o : Nat) : Nat :=
  (List.range 8).foldl (fun m k ↦
    m ||| (List.range 8).foldl (fun row c ↦
      row ||| imageBit img (16 * (t / 2) + 8 * (t % 2) + c) (8 * o + k) <<< c) 0 <<< (8 * (7 - k)))
    0

/-! ## `RowMaps::rows` -/

/-- Byte `t` of group `h` of position `j` of a block, eight words a position. -/
def groupByte (block : Nat → Nat) (j h t : Nat) : Nat :=
  block (8 * j + 4 * h + t / 8) >>> (8 * (t % 8)) % 256

/-- `accumulate`'s output byte `o` of position `j`: the sum over the input bytes of the products
by their matrices. -/
def outByte (F : PowerField) (fold : Nat → Nat → Nat) (block : Nat → Nat) (j h o : Nat) : Nat :=
  (List.range 32).foldl (fun acc t ↦
    acc ^^^ nibbleProduct (nibbleTable (matrixOf (images F fold) t o)) (groupByte block j h t)) 0

/-- `RowMaps::rows`' row of group `h` (`rows[h·3·BITS ..]`): word `k` of position `j` is output
bytes `8k, …, 8k + 7`. -/
def mapRow (F : PowerField) (fold : Nat → Nat → Nat) (block : Nat → Nat) (h : Nat) : Nat → Nat :=
  setRow (fun _ ↦ 0) keccakBits fun j k ↦
    (List.range 8).foldl (fun w r ↦ w ||| outByte F fold block j h (8 * k + r) <<< (8 * r)) 0

end

end ProverAsm.Model.KeccakGkr.Power
