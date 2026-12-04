import Guest.Value.Pigeonhole
import Guest.Value.Keccak
import Guest.Core
import Guest.Batch.Def
import Guest.Value.Tower

-- tests/GuestTests/Value/Bits.lean
section

/-!
# Tests: bits, logs and orders

Compiled checks (`#guard`) of `Guest.Value.Bits` and `Pigeonhole`: bit reconstructions
over the coordinate basis and in the exponent, `verify_log2_ceil`'s bounds on the honest log and
on its neighbours, a certified sorted order; then the axioms of the main lemmas.
-/

namespace LeanVMTests.Guest.Value

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop LeanVM.Guest.Value Common.Parameters

/-! ## Bits -/

#guard bitsVal (Nat.testBit 0b1011) 4 = 11
#guard (∑ i ∈ Finset.range 4, bitE (Nat.testBit 11 i) * coordBasis i) = eOfNat 11
#guard (∑ i ∈ Finset.range 4, bitE (Nat.testBit 11 i) * coordBasis (62 + i)) =
  eOfNat128 (2 ^ 62 * 11)
#guard (∏ j ∈ Finset.range 4, (1 + bitE (Nat.testBit 11 j) * (gen ^ 2 ^ j + 1))) = gen ^ 11
-- Without booleanity the bits are not unique: `x·e_0 = e_1`, and `x` fails `b·b = b`.
#guard eOfNat 2 * coordBasis 0 + 0 * coordBasis 1 = 0 * coordBasis 0 + 1 * coordBasis 1
#guard eOfNat 2 * eOfNat 2 ≠ eOfNat 2

/-! ## `verify_log2_ceil` -/

example : max 0 (log2Ceil 5) = 3 ∧ max 4 (log2Ceil 5) = 4 ∧ log2Ceil 8 = 3 ∧ log2Ceil 0 = 0 := by
  decide
-- For `W = 5` the guest's product `(E(W mod 2^L) + E(W))·(E(W) + E(2^L))` vanishes at `L = 3`
-- and not at `L = 2`: so `L = 3` passes the upper bound and the minimality (at
-- `L - 1 = 2`), `L = 2` fails the upper bound, and `L = 4` fails the minimality (at `L - 1 = 3`).
#guard (eOfNat (5 % 2 ^ 3) + eOfNat 5) * (eOfNat 5 + eOfNat (2 ^ 3)) = 0
#guard (eOfNat (5 % 2 ^ 2) + eOfNat 5) * (eOfNat 5 + eOfNat (2 ^ 2)) ≠ 0

/-! ## Sorted orders -/

/-- Four blocks' sizes. -/
def sizes : ℕ → ℕ := fun i ↦ [3, 5, 5, 2].getD i 0

#guard (List.range 4).mergeSort (stackLe sizes) = [1, 2, 0, 3]

example : [1, 2, 0, 3] = (List.range 4).mergeSort (stackLe sizes) :=
  eq_mergeSort_of_adjacent sizes (by decide) fun i h ↦ by
    have hi : i < 3 := by simp at h; omega
    interval_cases i <;> simp [sizes]

/-! ## Axioms -/

/-- info: 'LeanVM.Guest.Value.bits_of_reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bits_of_reconstruct

/-- info: 'LeanVM.Guest.Value.g_power_of_word_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms g_power_of_word_spec

/-- info: 'LeanVM.Guest.Value.verify_log2_ceil_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verify_log2_ceil_sound

/-- info: 'LeanVM.Guest.Value.cover_of_writeOnce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cover_of_writeOnce

end LeanVMTests.Guest.Value

end

-- tests/GuestTests/Value/Keccak.lean
section

/-!
# Tests: the Keccak library

* The natural-number evaluator (`KeccakEval`) against the Spec's compiled `keccakF1600` and
  `keccak256`, and Keccak-256 of the empty string against its published value.
* **The theorems' hypotheses are the compiler's chain.** `chain` runs the `KECCAK`s exactly as
  `keccak_chain` and `keccak_final` describe them (block `k` reading the previous output plus the
  padded cells from `17k / 2`, in the layouts `inLayout k` and `outLayout B k`) on messages of
  every shape the guest hashes: lengths `0`, `48`, `64`, `80`, `128` (one block), `136`, `272`,
  `292` (`SP_ENCODING_BYTES`, ending four bytes into a cell), `1088` (a claim group, whole
  blocks) and `2000`; its digest cells are `digestHalves (keccak256 message)`. A nonzero byte
  past `len` in the last cell breaks it (the hypothesis `hz` is needed).
* `padCells_bytes` on the same shapes; the `state=` continuation after a whole-block prefix.
* The duplex step against the Spec's `duplex`, and a scalar's cells.
* **Templates for the function level**: `keccak_one` on a lowered `keccak(a, b, out)` and `keccak_duplex` on a
  lowered `fs_pack` + `fs_perm`, the atoms' cells given as `cells13` lists, discharged by `simp`.
* The axioms of the main theorems.
-/

namespace LeanVMTests.Guest.Value.Keccak

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.KeccakHash Common Common.Parameters
open LeanVM.Guest.Value.KeccakEval LeanVM.Guest.Value.Keccak LeanVM.Guest.Value

/-! ## The evaluator -/

/-- A state with every lane different. -/
def s1 : KeccakState := Vector.ofFn fun i ↦ (i.val * 0x9E3779B97F4A7C15 + 7).toUInt64

#guard keccakFN (toNats s1) = toNats (keccakF1600 s1)
#guard keccakFN (toNats zeroState) = toNats keccakFZero

/-- `n` message bytes. -/
def bytes (n : ℕ) : List UInt8 := (List.range n).map fun i ↦ (i * 37 + 11).toUInt8

#guard [0, 1, 135, 136, 137, 271, 272, 500].all fun n ↦
  keccak256N ((bytes n).map UInt8.toNat) = (keccak256 (bytes n)).toList.map UInt64.toNat
-- Keccak-256 of the empty string,
-- `c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470`.
#guard (keccak256 []).toList =
  [4333579421379646149, 13836122230913597074, 4262519377828905189, 8116759062988257915]

/-! ## The compiler's chain -/

/-- One `KECCAK`: the cells `KeccakCellsRelation` makes it write (cells as lists, computed once). -/
def perm (I : List E) (inOdd outOdd : Bool) : List E :=
  List.ofFn (cellsOfState (keccakF1600 (stateOfCells (fun c ↦ I.getD c 0) inOdd)) outOdd)

/-- `emit_keccak_message` over the cells `P`, `B` blocks from the cells `st0`: block `k` reads the
previous output plus the cells from `17k / 2`, the capacity unchanged. -/
def chain (P : List E) (st0 : List E) (B : ℕ) : List E :=
  (List.range B).foldl (fun O k ↦
    perm (List.ofFn fun c : Fin 13 ↦
      if c.val < 9 then O.getD c 0 + P.getD (17 * k / 2 + c) 0 else O.getD c 0) (inLayout k)
      (outLayout B k)) st0

/-- The zero cells. -/
def zeroCells : List E := List.replicate 13 0

/-- Canonical message cells whose bytes reach `len` and are zero past it. -/
def msgCells (len : ℕ) : List E :=
  (List.range ((len + 15) / 16)).map fun i ↦
    let full := E.ofLimbs (K.ofBits (i * 0x0123456789abcdef + 1)) (K.ofBits (i * 77 + 5))
    if 16 * (i + 1) ≤ len then full
    else
      -- the last cell: its first `len % 16` bytes only
      let r := len % 16
      if r ≤ 8 then E.ofLimbs (K.ofBits ((i + 0xdeadbeef) % 2 ^ (8 * r))) 0
      else E.ofLimbs (K.ofBits (i + 0xdeadbeef)) (K.ofBits ((i + 3) % 2 ^ (8 * (r - 8))))

/-- The message's bytes. -/
def msg (len : ℕ) : List UInt8 := (cellsBytes (msgCells len)).take len

/-- The lengths the guest hashes. -/
def lens : List ℕ := [0, 48, 64, 80, 128, 136, 272, 292, 1088, 2000]

-- The bytes past `len` are zero, and `len` fits.
#guard lens.all fun len ↦ (cellsBytes (msgCells len)).drop len |>.all (· = 0)
-- `padCells_bytes`.
#guard lens.all fun len ↦
  (cellsBytes (padCells (msgCells len) len)).take (rate * (len / rate + 1)) = padBytes (msg len)
-- `keccak_final_digest` with no prefix: the chain's digest cells are the hash.
#guard lens.all fun len ↦
  let O := chain (padCells (msgCells len) len) zeroCells (len / rate + 1)
  (O.getD 0 0, O.getD 1 0) = digestHalves (keccak256 (msg len))
-- And the chain's whole output is `keccak_final`'s state.
#guard lens.all fun len ↦
  chain (padCells (msgCells len) len) zeroCells (len / rate + 1) =
    List.ofFn (cellsOfState (absorbChunks (len / rate + 1) zeroState (padBytes (msg len))) false)
-- A nonzero byte past `len` in the last cell changes the digest.
#guard
  let cells := msgCells 292 ++ []
  let bad := cells.set 18 (cells.getD 18 0 + E.ofLimbs (K.ofBits (2 ^ 40)) 0)
  let O := chain (padCells bad 292) zeroCells 3
  (O.getD 0 0, O.getD 1 0) ≠ digestHalves (keccak256 (msg 292))

/-! ## `state=` after a whole-block prefix (`claim_list_digest`) -/

-- A claim group of `68` cells (`1088` bytes, eight blocks) absorbed with `final=0`, then the
-- rest with the default `final`: the digest of the concatenation.
#guard
  let pre := msgCells 1088
  let st := chain pre zeroCells 8
  let O := chain (padCells (msgCells 80) 80) st 1
  (O.getD 0 0, O.getD 1 0) = digestHalves (keccak256 (cellsBytes pre ++ msg 80))
-- `keccak_cells([0], digest, state=, len=0)`: the padding alone.
#guard
  let pre := msgCells 1088
  let st := chain pre zeroCells 8
  let O := chain (padCells [0] 0) st 1
  (O.getD 0 0, O.getD 1 0) = digestHalves (keccak256 (cellsBytes pre))

/-! ## The seed and the duplex -/

/-- Two digests. -/
def d1 : Digest256 := keccak256 (bytes 5)
def d2 : Digest256 := keccak256 (bytes 9)

#guard toNats (absorbChunks 1 zeroState (cellsBytes [(digestHalves d1).1, (digestHalves d1).2,
  (digestHalves d2).1, (digestHalves d2).2])) = toNats (keccakF1600 (Common.Transcript.seedInput d1 d2))

/-- Two waiting scalars, an observed one and a nonce. -/
def pending : List (E × ℕ) :=
  [(E.ofLimbs (K.ofBits 5) (K.ofBits 6), 1),
    (E.ofLimbs (K.ofBits 8) 0, 4)]

-- `keccak_duplex`: the rate cells, then the capacity of `s1`'s cells.
#guard perm (List.ofFn fun c : Fin 13 ↦
    if c.val < 8 then rateCell pending c else cellsOfState s1 false c) false false =
  List.ofFn (cellsOfState (keccakF1600 (Common.Transcript.duplexInput ⟨s1, pending, none⟩)) false)
-- `rateCell_scalar`: a scalar's cells are the scalar and its tag in the `y` limb.
#guard (rateCell pending 2, rateCell pending 3) = scalarCells (pending.getD 1 (0, 0)).1 4
#guard scalarCells (pending.getD 0 (0, 0)).1 1 = (E.ofLimbs (K.ofBits 5) (K.ofBits 6), y)
-- `challengeOf`: the state's first cell.
#guard Common.Transcript.challengeOf s1 = cellsOfState s1 false 0

/-! ## The baked constants -/

#guard toNats LeanVM.Guest.Batch.batchSeed = toNats batchSeedValue
#guard (List.range 5).all fun c ↦
  LeanVM.Guest.litField (aggSeed.getD c 0) =
    cellsOfState LeanVM.Guest.Batch.batchSeed false (Fin.ofNat 13 (8 + c))

/-! ## Templates -/

-- `keccak([a0, a1], [b0, b1], out)`: 64 bytes, the tail the padding run (`0x01`, then zeros),
-- `b8` the constant `0x80 << 56`, the capacity the zero run.
example (a0 a1 b0 b1 : E) (I O : Fin 13 → E)
    (hI : I = LeanVM.Guest.Core.cells13 [a0, a1, b0, b1, LeanVM.Guest.word 1 0, 0, 0, 0,
      LeanVM.Guest.word 9223372036854775808 0, 0, 0, 0, 0])
    (hK : KeccakCellsRelation I false O false .all) :
    (O 0, O 1) = digestHalves (keccak256 (cellsBytes [a0, a1, b0, b1])) := by
  have := (keccak_one (cells := [a0, a1, b0, b1]) (len := 64) (by simp) (by decide)
    (getD_cellsBytes_of_le (by simp))
    (fun c hc ↦ by
      subst hI
      fin_cases c <;> simp_all [padCells, xorByte, padRead, rate, byteCell,
        LeanVM.Guest.Core.cells13])
    (fun c hc ↦ by subst hI; fin_cases c <;> simp_all [LeanVM.Guest.Core.cells13]) hK).2
  rwa [List.take_of_length_le (by simp)] at this

-- `fs_pack(rate, 0, x, DS_OBSERVE)` then `keccak(rate[0:2], [0, 0], nxt, cap=sp)`.
example (S : KeccakState) (x : E) (I O : Fin 13 → E)
    (hI : I = LeanVM.Guest.Core.cells13 [x, E.ofLimbs 0 (K.ofBits 1), 0, 0, 0, 0,
      0, 0, cellsOfState S false 8, cellsOfState S false 9, cellsOfState S false 10,
      cellsOfState S false 11, cellsOfState S false 12])
    (hK : KeccakCellsRelation I false O false .all) :
    O = cellsOfState (keccakF1600 (Common.Transcript.duplexInput ⟨S, [(x, 1)], none⟩)) false := by
  have h01 := rateCell_scalar [(x, 1)] 0 (by simp)
  simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero, scalarCells, Prod.mk.injEq] at h01
  refine keccak_duplex (fun c hc ↦ ?_) (fun c hc ↦ ?_) hK
  · subst hI
    fin_cases c <;> simp at hc
    · exact h01.1.symm
    · exact h01.2.symm
    all_goals exact (rateCell_past _ (by simp)).symm
  · subst hI
    fin_cases c <;> simp at hc <;> rfl

/-! ## Axioms -/

/-- info: 'LeanVM.Guest.Value.Keccak.keccak_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccak_chain

/-- info: 'LeanVM.Guest.Value.Keccak.keccak_final_digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccak_final_digest

/-- info: 'LeanVM.Guest.Value.Keccak.keccak_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccak_one

/-- info: 'LeanVM.Guest.Value.Keccak.keccak_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccak_whole

/-- info: 'LeanVM.Guest.Value.Keccak.keccak_duplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccak_duplex

/-- info: 'LeanVM.Guest.Value.Keccak.paddingBlobRoot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms paddingBlobRoot_eq

/-- info: 'LeanVM.Guest.Value.Keccak.aggSeed_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aggSeed_cells

/-- info: 'LeanVM.Guest.Value.Keccak.keccakF_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccakF_zero

end LeanVMTests.Guest.Value.Keccak

end

-- tests/GuestTests/Value/Tower.lean
section

/-!
# Tests: the tower and integers

Compiled checks (`#guard`) of `Guest.Value.Tower` on concrete words, each split or pin
with a mutation the guest's constraint rejects: a wrong hinted limb, an overlapping split.
-/

namespace LeanVMTests.Guest.Value

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.Parameters
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop LeanVM.Guest.Value

/-! ## The tower -/

#guard y * y⁻¹ = 1
#guard y⁻¹ = E.ofLimbs g 1

/-- A word with both limbs. -/
def w : E := E.ofLimbs (K.ofBits 0x1111) (K.ofBits 0x2222)

-- `pack64x2`.
#guard eOfNat 5 + y * eOfNat 7 = E.ofLimbs (K.ofBits 5) (K.ofBits 7)
-- The split: the honest low limb passes, and the derived high limb is the `y` limb.
#guard IsInK ((w + ofK (w.limb 0)) * y⁻¹)
#guard (w + ofK (w.limb 0)) * y⁻¹ = ofK (w.limb 1)
-- Mutation: a wrong low limb.
#guard ¬ IsInK ((w + ofK (K.ofBits 0x1112)) * y⁻¹)

/-! ## Integers -/

#guard eOfNat 0b1010 + eOfNat 0b0110 = eOfNat 0b1100
#guard eOfNat (2 ^ 11) * eOfNat 5 = eOfNat (2 ^ 11 * 5)
#guard gen ^ 63 = eOfNat (2 ^ 63)
#guard coordBasis 70 = E.ofLimbs 0 (K.ofBits 64)
#guard coordBasis 127 = E.ofLimbs 0 (K.ofBits (2 ^ 63))
#guard eToNat (eOfNat128 (2 ^ 100 + 7)) = 2 ^ 100 + 7
-- Products by the coordinate basis in each limb.
#guard coordBasis 70 * eOfNat 5 = eOfNat128 (2 ^ 70 * 5)
#guard coordBasis 63 * eOfNat 2 ≠ eOfNat128 (2 ^ 64)
-- A reduction: `x^63 · x` is not the word `2^64`.
#guard gen ^ 64 ≠ eOfNat128 (2 ^ 64)

-- The disjoint-bit split: a multiple of `2^s` plus a value below `2^s` is their sum, an
-- overlapping split an XOR.
#guard eOfNat (2 ^ 11 * 3) + eOfNat 192 = eOfNat (2 ^ 11 * 3 + 192)
#guard eOfNat 64 + eOfNat 64 ≠ eOfNat 128

end LeanVMTests.Guest.Value

end
