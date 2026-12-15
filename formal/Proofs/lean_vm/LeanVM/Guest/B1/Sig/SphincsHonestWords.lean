/-
  LeanVM.Guest.B1.Sig.SphincsHonestWords

  The honest words of `verify_lean_sphincs`'s names, from a key, a message and a signature.
-/

module

public import LeanVM.Guest.B1.Sig.SpValues
public import LeanVM.Guest.B1.Sig.SpDigestBits
import LeanVM.Protocol.KeccakHash
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# `verify_lean_sphincs`'s honest words

From a key `pk`, a message `m` and a signature `σ`, what the honest prover computes
(`Prover.sphincsHints`): the digest and what it spells (`shDigest`, `shKv`, `shIndex`, `shIndices`),
the FORS trees' openings and nodes (`shOpen`, `shFors`), their roots and the FORS key
(`shRoots`, `shForsKey`), each layer's part of the signature, the slot it signs, its key and its
path's nodes (`shPart`, `shSigned`, `shKey`, `shPathNode`). `sphHonest` gives every name of
`sphincsRef` its word: the hints as `Prover.sphincsHints` pushes them, the slots as their values'
canonical cells (`slotCell`), the accumulators as their constants' sums, the range checks'
witnesses from memory. A name no command reads is `0`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref LeanVM.Guest.Value
  LeanVM.Guest.Value.Keccak

@[expose] public section

variable (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature)

/-! ## The digest -/

/-- The key's `P` and root, the signature's bytes and its randomizer, the message. -/
def shP : List UInt8 := pk.bytes.toList.take HashSig.valueBytes
def shRoot : List UInt8 := pk.bytes.toList.drop HashSig.valueBytes
def shSig : List UInt8 := σ.bytes.toList
def shR : List UInt8 := (shSig σ).take HashSig.valueBytes
def shMsg : List UInt8 := m.bytes.toList

/-- `H_msg`'s input and its digest. -/
def shInput : List UInt8 := Sphincs.OverPermutation.messageDigestInput (shR σ) (shP pk) (shRoot pk) (shMsg m)
def shDigest : List UInt8 := digestBytes (keccak256 (shInput pk m σ))

/-- The first 27 bytes of the digest as one number, and its fields (`spE`, `spN`): the steps'
values. -/
def shT : ℕ := HashSig.ofBigEndian ((shDigest pk m σ).take 27)
def shKv (s : ℕ) : ℕ := shT pk m σ / 2 ^ spE s % 2 ^ spN s

/-- The index and the FORS leaf indices the digest spells. -/
def shIndex : ℕ := (spMdOf (shDigest pk m σ)).1
def shIndices : List ℕ := (spMdOf (shDigest pk m σ)).2

/-- The index's pieces: the bottom and the middle leaf, the top leaf. -/
def shL0 : ℕ := shIndex pk m σ % 2 ^ 5
def shL1 : ℕ := shIndex pk m σ / 2 ^ 5 % 2 ^ 5
def shTop : ℕ := shIndex pk m σ / 2 ^ 10

/-- FORS tree `ch`'s leaf index. -/
def shS (ch : ℕ) : ℕ := (shIndices pk m σ).getD ch 0

/-- The index windows' values (`sp_index_windows`) and the FORS halves (`sp_fors_windows`). -/
def shWin (j : ℕ) : ℕ :=
  [shL0 pk m σ, shL1 pk m σ, shTop pk m σ % 2 ^ 7, shTop pk m σ / 2 ^ 7 % 2 ^ 7,
    shTop pk m σ / 2 ^ 14 % 2 ^ 6].getD j 0
def shFw (i : ℕ) : ℕ := if i % 2 = 0 then shS pk m σ (i / 2) % 2 ^ 5 else shS pk m σ (i / 2) / 2 ^ 5

/-- The digest's byte `b`. -/
def shByte (b : ℕ) : ℕ := ((shDigest pk m σ).getD b 0).toNat

/-- **The unused bits' words** (`sp_junk`): bytes `27` to `30`, then bytes `31`, `21`'s low `6` bits,
`22`'s high `7` and `26`'s high `3`. -/
def shJunkN (j : ℕ) : ℕ :=
  [0, shByte pk m σ 31, shByte pk m σ 21 % 2 ^ 6, shByte pk m σ 22 / 2, shByte pk m σ 26 / 2 ^ 5].getD j 0
def shJunk (j : ℕ) : E :=
  if j = 0 then Prover.lowBytesWord (((shDigest pk m σ).drop 27).take 4) else Prover.count (shJunkN pk m σ j)

/-! ## FORS -/

/-- The bottom layer's key's tree and leaf. -/
def shTree : ℕ := (Sphincs.position (shIndex pk m σ) 0).1
def shLeaf : ℕ := (Sphincs.position (shIndex pk m σ) 0).2

/-- FORS tree `ch`'s opening: its secret, then its siblings. -/
def shOpen (ch : ℕ) : List UInt8 :=
  (Sphincs.OverPermutation.chunks (((shSig σ).drop HashSig.valueBytes).take
    (Sphincs.forsTreeCount * ((Sphincs.forsTreeHeight + 1) * HashSig.valueBytes)))
    ((Sphincs.forsTreeHeight + 1) * HashSig.valueBytes)).getD ch []
def shSec (ch : ℕ) : List UInt8 := (shOpen σ ch).take HashSig.valueBytes
def shFsib (ch z : ℕ) : List UInt8 :=
  (Sphincs.OverPermutation.chunks ((shOpen σ ch).drop HashSig.valueBytes) HashSig.valueBytes).getD z []

/-- FORS tree `ch`'s node `z`. -/
def shFors (ch z : ℕ) : List UInt8 :=
  climbAt (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 (shP pk) (shTree pk m σ) (shLeaf pk m σ) ch)
    (Id.run (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 (shP pk) (shTree pk m σ) (shLeaf pk m σ) ch 0
      (shS pk m σ ch) (shSec σ ch))) (shS pk m σ ch) (shFsib σ ch) z

/-- The FORS trees' roots and the FORS key. -/
def shRoots : List UInt8 := (List.range Sphincs.forsTreeCount).flatMap fun ch => shFors pk m σ ch 10
def shForsKey : List UInt8 :=
  kHash (shP pk ++ HashSig.address 0 (shTree pk m σ) Sphincs.OverPermutation.AddressType.forsRoots (shLeaf pk m σ) ++
    shRoots pk m σ)

/-! ## The hypertree -/

/-- Layer `l`'s part of the signature: its WOTS+C signature, then its path. -/
def shPart (l : ℕ) : List UInt8 :=
  let layers := (shSig σ).drop (HashSig.valueBytes +
    Sphincs.forsTreeCount * ((Sphincs.forsTreeHeight + 1) * HashSig.valueBytes))
  let lower := 4 + Sphincs.chainCount * HashSig.valueBytes + 5 * HashSig.valueBytes
  [layers.take lower, (layers.drop lower).take lower, layers.drop (2 * lower)].getD l []

/-- Layer `l`'s path's sibling `z`. -/
def shPathSib (l z : ℕ) : List UInt8 :=
  (Sphincs.OverPermutation.chunks ((shPart σ l).drop (4 + Sphincs.chainCount * HashSig.valueBytes))
    HashSig.valueBytes).getD z []

/-- Layer `l`'s key's tree and leaf, its path's height. -/
def shTreeL (l : ℕ) : ℕ := (Sphincs.position (shIndex pk m σ) l).1
def shLeafL (l : ℕ) : ℕ := (Sphincs.position (shIndex pk m σ) l).2
def shHeight (l : ℕ) : ℕ := if l = 2 then 20 else 5

/-- The leaf layer `l`'s WOTS+C signature reaches from the slot `M` it signs. -/
def shKeyOf (l : ℕ) (M : List UInt8) : List UInt8 :=
  (Id.run (Sphincs.OverPermutation.wotsPublicKeyFromSignature (m := Id) keccakF1600 (shP pk) l (shTreeL pk m σ l)
    (shLeafL pk m σ l) M ((shPart σ l).take (4 + Sphincs.chainCount * HashSig.valueBytes)))).getD []

/-- The slot layer `l` signs: the FORS key, then the root each layer below reaches. -/
def shSigned : ℕ → List UInt8
  | 0 => shForsKey pk m σ
  | l + 1 => climbAt (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 (shP pk) l (shTreeL pk m σ l))
      (shKeyOf pk m σ l (shSigned l)) (shLeafL pk m σ l) (shPathSib σ l) (shHeight l)

/-- Layer `l`'s key (its leaf) and its path's node `z`. -/
def shKey (l : ℕ) : List UInt8 := shKeyOf pk m σ l (shSigned pk m σ l)
def shPathNode (l z : ℕ) : List UInt8 :=
  climbAt (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 (shP pk) l (shTreeL pk m σ l)) (shKey pk m σ l)
    (shLeafL pk m σ l) (shPathSib σ l) z

/-! ## The hints -/

/-- The claim's hint (`sp_claim`) and the randomizer's (`sp_rand`). -/
def shHintE (k : ℕ) : E := (Prover.claimHint (shRoot pk) (shP pk) (shMsg m)).getD k 0
def shRndE (j : ℕ) : E := (Prover.randomizerHint (shR σ)).getD j 0

/-- Layer `l`'s digits (the codeword's) and its chains' ends, which its key's stream holds. -/
def shDigits (l : ℕ) : List ℕ :=
  Id.run (Sphincs.OverPermutation.digits (m := Id) keccakF1600 (shP pk) l (shTreeL pk m σ l) (shLeafL pk m σ l)
    (shSigned pk m σ l) ((shPart σ l).take 4))
def shEnds (l : ℕ) : List (List UInt8) :=
  (Sphincs.OverPermutation.chunks (((shPart σ l).take (4 + Sphincs.chainCount * HashSig.valueBytes)).drop 4)
    HashSig.valueBytes).zipIdx.map fun (v, i) =>
    Id.run (Sphincs.OverPermutation.chain (m := Id) keccakF1600 (shP pk) l (shTreeL pk m σ l) (shLeafL pk m σ l) i v
      ((shDigits pk m σ l).getD i 0) (Sphincs.chainLength - 1))

/-- The streams' edges (`sp_edges`): the FORS key's, then each layer's key's. -/
def shEdgeE (j : ℕ) : E :=
  ((Prover.keyStream (shRoots pk m σ)).2 ++ ((List.range 3).flatMap fun l =>
    (Prover.keyStream (shEnds pk m σ l).flatten).2)).getD j 0

/-- The index's pieces (`sp_index`). -/
def shHxE (j : ℕ) : E :=
  ([Prover.lowWord (shL0 pk m σ), Prover.lowWord (shL1 pk m σ)] ++ Prover.spTopWindows.flatMap fun w =>
    let v := Prover.spTopBits (shTop pk m σ) w
    let kp := HashSig.bigEndian 4 v
    [Prover.treeWord (v * 2 ^ 5), Prover.treeWord v,
      Prover.lowBytesWord (List.replicate 7 0 ++ [kp.getD 1 0]),
      Prover.lowBytesWord [kp.getD 2 0, kp.getD 3 0]]).getD j 0

/-! ## The range rows -/

/-- Range row `r`'s reads: its two slots' cells `(a0, a1)` and `(b0, b1)`, its message cell `2` and its
message cell `5`. -/
def shRowW (r : ℕ) : E × E × E × E × E × E :=
  match r with
  | 0 => (shHintE pk m 0, shHintE pk m 1, shHintE pk m 1, shHintE pk m 2, yW * shEdgeE pk m σ 3,
      word (2 ^ 16) 0 * shEdgeE pk m σ 1)
  | 1 => (shHintE pk m 2, shHintE pk m 3, shHintE pk m 3, shHintE pk m 4, yW * shEdgeE pk m σ 5, 0)
  | 2 => (shHintE pk m 4, shHintE pk m 5, 0, shHintE pk m 0, yW * shEdgeE pk m σ 7, 0)
  | _ => (shRndE σ 0, shRndE σ 1, 0, shJunk pk m σ 0, 0, 0)

/-- The value range row `r`'s row writes (its output is unused, so any is honest): the permutation
of its block. -/
def shSpareV (r : ℕ) : List UInt8 :=
  outputValue (keccakF1600 (xorRate zeroState (thBlock 0 0 (shRowW pk m σ r).2.2.2.2.1
    (shRowW pk m σ r).2.2.2.2.2 (shRowW pk m σ r).1 (shRowW pk m σ r).2.1 (shRowW pk m σ r).2.2.1
    (shRowW pk m σ r).2.2.2.1 [0, 0, 0])))

/-! ## The words -/

/-- Digest cell `q`'s accumulator after step `s`: the steps' constants up to `s`. -/
def shAcc (q s : ℕ) : E := wordN (xorL ((List.range (s + 1)).map fun s' => spCst s' (shKv pk m σ s') q))

/-- The FORS key's input: `P ‖ ADRS ‖ roots`. -/
def shKeyInput : List UInt8 :=
  shP pk ++ HashSig.address 0 (shTree pk m σ) Sphincs.OverPermutation.AddressType.forsRoots (shLeaf pk m σ) ++ shRoots pk m σ

/-- The state after FORS key block `j / 13`, in the layout of the block after, cell `j % 13`. -/
noncomputable def shRst (j : ℕ) : E :=
  cellsOfState (absorbChunks (j / 13 + 1) zeroState (padBytes (shKeyInput pk m σ)))
    (inLayout (j / 13 + 1)) ⟨j % 13, Nat.mod_lt _ (by norm_num)⟩

/-- The window ranges' bounds as exponents: `g^31`, `g^127`, `g^63`. -/
def spWinMax' (j : ℕ) : ℕ := if j < 2 then 31 else if j < 4 then 127 else 63

/-- The junk ranges' bounds as exponents: below `256`, `64`, `128`, `8`. -/
def spJunkMax (i : ℕ) : ℕ := [255, 63, 127, 7].getD i 0

/-- **The honest words of `verify_lean_sphincs`'s names** on the reader `rd`, the byte table at
`bb`, the claim at `p`. -/
noncomputable def sphHonest (rd : Reader) (bb p : E) : SphName → E
  | .signer => p
  | .bb => bb
  | .h k => shHintE pk m k
  | .rnd j => shRndE σ j
  | .junk j => shJunk pk m σ j
  | .edge j => shEdgeE pk m σ j
  | .spare r j => slotCell (shSpareV pk m σ r) j
  | .rcj i k => shRcWord rd (spJunkMax i) (shJunkN pk m σ (i + 1)) k
  | .dg _ => 0
  | .d j => [(digestHalves (keccak256 (shInput pk m σ))).1, (digestHalves (keccak256 (shInput pk m σ))).2].getD j 0
  | .hx j => shHxE pk m σ j
  | .win j => Prover.count (shWin pk m σ j)
  | .rcw j k => shRcWord rd (spWinMax' j) (shWin pk m σ j) k
  | .fw i => Prover.count (shFw pk m σ i)
  | .rcf i k => shRcWord rd 31 (shFw pk m σ i) k
  | .rv j => slotCell (shFors pk m σ (j / 2) 10) (j % 2)
  | .rg k => (Prover.keyStream (shRoots pk m σ)).1.getD (k - 1) 0
  | .fsec ch j => slotCell (shSec σ ch) j
  | .fsib ch k => slotCell (shFsib σ ch (k / 2)) (k % 2)
  | .fq ch k => Prover.indexWord (shS pk m σ ch / 2 ^ 5 * 2 ^ 5 / 2 ^ k)
  | .fcur ch k => slotCell (shFors pk m σ ch (k / 2)) (k % 2)
  | .acc q s => shAcc pk m σ q s
  | .rst j => shRst pk m σ j
  | .signed l j => slotCell (shSigned pk m σ l) j
  | .sib l k => slotCell (shPathSib σ l (k / 2)) (k % 2)
  | .cur l k => slotCell (shPathNode pk m σ l (k / 2)) (k % 2)
  | .leaf l j => slotCell (shKey pk m σ l) j
  | .q k => qH (shTop pk m σ) k
  | .tmp j => word (shJunkN pk m σ j) 0

/-! ## Facts: the claim's hint -/

section Facts

variable {pk m σ}

theorem length_pkBytes : pk.bytes.toList.length = 40 := by simp

theorem length_shP : (shP pk).length = 20 := by simp [shP, HashSig.valueBytes]
theorem length_shRoot : (shRoot pk).length = 20 := by simp [shRoot, HashSig.valueBytes]
theorem length_shMsg : (shMsg m).length = 40 := by simp [shMsg]
theorem length_shSig : (shSig σ).length = 6772 := by
  simp only [shSig, Vector.length_toList]
  decide
theorem length_shR : (shR σ).length = 20 := by
  simp only [shR, List.length_take, length_shSig, HashSig.valueBytes]; rfl

/-- **The claim's hint's numbers**: `P`'s five words, the root's last four bytes and two limbs, the
message's five limbs. -/
def shPn (pk : Sphincs.PublicKey) (i : ℕ) : ℕ := leNat (((shP pk).drop (4 * i)).take 4)

def shHint (pk : Sphincs.PublicKey) (m : HashSig.Message) : Hint where
  p i := shPn pk i
  rt := leNat ((shRoot pk).drop 16)
  l0 := leNat ((shRoot pk).take 8)
  l1 := leNat (((shRoot pk).drop 8).take 8)
  m i := leNat (((shMsg m).drop (8 * i)).take 8)

theorem shHint_ok : (shHint pk m).Ok where
  p i _ := by
    have := leNat_take_lt ((shP pk).drop (4 * i)) 4
    simpa [shHint, shPn] using this
  rt := by
    have := leNat_take_lt ((shRoot pk).drop 16) 4
    rwa [List.take_of_length_le (by simp [length_shRoot])] at this
  l0 := by simpa [shHint] using leNat_take_lt (shRoot pk) 8
  l1 := by simpa [shHint] using leNat_take_lt ((shRoot pk).drop 8) 8
  m i _ := by simpa [shHint] using leNat_take_lt ((shMsg m).drop (8 * i)) 8

/-- The hint as the words of its numbers. -/
def hintList (h : Hint) : List E :=
  [word (h.p 0) 0, word (h.p 1) 0, word (h.p 2) 0, word (h.p 3) 0, word (h.p 4) 0, word h.rt 0,
    word h.l0 0, word h.l1 0, word (h.m 0) 0, word (h.m 1) 0, word (h.m 2) 0, word (h.m 3) 0,
    word (h.m 4) 0]

theorem shClaimHint_eq : Prover.claimHint (shRoot pk) (shP pk) (shMsg m) = hintList (shHint pk m) := by
  have hP := length_shP (pk := pk)
  have hR := length_shRoot (pk := pk)
  have hM := length_shMsg (m := m)
  simp [Prover.claimHint, Sphincs.OverPermutation.chunks, hP, hM, hintList, shHint, shPn, sph_lowBytesWord_eq, List.range_succ,
    List.take_of_length_le, hR]

theorem shHintE_get (i : ℕ) : shHintE pk m i = (hintList (shHint pk m)).getD i 0 := by
  rw [shHintE, shClaimHint_eq]

theorem shRndE_one : shRndE σ 1 = word (leNat ((shR σ).drop 16)) 0 := by
  have hR := length_shR (σ := σ)
  simp [shRndE, Prover.randomizerHint, Prover.bytesCells, sph_lowBytesWord_eq, hR, List.take_of_length_le]

theorem shRndE_zero : shRndE σ 0 = Prover.cellOfBytes ((shR σ).take 16) := rfl

/-- **The hint's words are its numbers'.** -/
theorem shHint_words : (shHint pk m).Words (shHintE pk m) (shRndE σ 1) (leNat ((shR σ).drop 16)) where
  p i hi := by rw [shHintE_get]; interval_cases i <;> rfl
  rt := by rw [shHintE_get]; rfl
  l0 := by rw [shHintE_get]; rfl
  l1 := by rw [shHintE_get]; rfl
  m i hi := by rw [show 8 + i = 8 + i from rfl, shHintE_get]; interval_cases i <;> rfl
  r := shRndE_one

theorem shR_drop_lt : leNat ((shR σ).drop 16) < 2 ^ 32 := by
  have := leNat_lt ((shR σ).drop 16)
  rwa [List.length_drop, length_shR, show 20 - 16 = 4 from rfl, show (256 : ℕ) ^ 4 = 2 ^ 32 by norm_num] at this

theorem leNat_take_drop (L : List UInt8) (k : ℕ) (hk : k ≤ L.length) :
    leNat L = leNat (L.take k) + 256 ^ k * leNat (L.drop k) := by
  conv_lhs => rw [← List.take_append_drop k L]
  rw [leNat_append, List.length_take, min_eq_left hk]

/-- **`P` as the number of its five words.** -/
theorem leNat_five (L : List UInt8) (h : L.length = 20) :
    leNat L = leNat (L.take 4) + 2 ^ 32 * (leNat ((L.drop 4).take 4) + 2 ^ 32 * (leNat ((L.drop 8).take 4) +
      2 ^ 32 * (leNat ((L.drop 12).take 4) + 2 ^ 32 * leNat ((L.drop 16).take 4)))) := by
  have a1 := leNat_take_drop L 4 (by omega)
  have a2 := leNat_take_drop (L.drop 4) 4 (by simp; omega)
  have a3 := leNat_take_drop (L.drop 8) 4 (by simp; omega)
  have a4 := leNat_take_drop (L.drop 12) 4 (by simp; omega)
  simp only [List.drop_drop, Nat.reduceAdd] at a2 a3 a4
  have a5 : leNat (L.drop 16) = leNat ((L.drop 16).take 4) := by
    rw [List.take_of_length_le (by simp [h])]
  omega

theorem shP_num : leNat (shP pk) = shPn pk 0 + 2 ^ 32 * (shPn pk 1 +
    2 ^ 32 * (shPn pk 2 + 2 ^ 32 * (shPn pk 3 + 2 ^ 32 * shPn pk 4))) := by
  rw [leNat_five _ length_shP]
  simp [shPn]

theorem shPn_lt (i : ℕ) : shPn pk i < 2 ^ 32 := by
  have := leNat_take_lt ((shP pk).drop (4 * i)) 4
  simpa [shPn] using this

/-- A dummy signature, for the lemmas that do not read it. -/
def sig0 : Sphincs.Signature := Sphincs.Signature.ofBytes []

variable {rd : Reader} {bb p : E}

theorem p_sum_lt :
    shPn pk 0 + 2 ^ 32 * (shPn pk 1 + 2 ^ 32 * (shPn pk 2 + 2 ^ 32 * (shPn pk 3 + 2 ^ 32 * shPn pk 4))) <
      2 ^ 192 := by
  have h0 := shPn_lt (pk := pk) 0
  have h1 := shPn_lt (pk := pk) 1
  have h2 := shPn_lt (pk := pk) 2
  have h3 := shPn_lt (pk := pk) 3
  have h4 := shPn_lt (pk := pk) 4
  omega

/-- **`P`'s first sixteen bytes** are the cell `c0` the guest builds from the hint. -/
theorem spC0_eval {ρ : SphName → E} (hh : ∀ i < 13, ρ (.h i) = shHintE pk m i) :
    (spC0 : Tm SphName).eval ρ = eOfNat192 (leNat (shP pk) % 2 ^ 128) := by
  have e : (spC0 : Tm SphName).eval ρ = ρ (.h 0) + word (2 ^ 32) 0 * ρ (.h 1) +
      yW * (ρ (.h 2) + word (2 ^ 32) 0 * ρ (.h 3)) := rfl
  have hw := shHint_words (pk := pk) (m := m) (σ := sig0)
  have ho := shHint_ok (pk := pk) (m := m)
  have h0 := shPn_lt (pk := pk) 0
  have h1 := shPn_lt (pk := pk) 1
  have h2 := shPn_lt (pk := pk) 2
  have h3 := shPn_lt (pk := pk) 3
  have h4 := shPn_lt (pk := pk) 4
  rw [e, hh 0 (by norm_num), hh 1 (by norm_num), hh 2 (by norm_num), hh 3 (by norm_num),
    hw.pack_p ho (i := 0) (j := 1) (by norm_num) (by norm_num),
    hw.pack_p ho (i := 2) (j := 3) (by norm_num) (by norm_num), yW_eq, pack_y,
    show ∀ a b, cellOf a b = word a b from fun _ _ => rfl, word_eq]
  · congr 1
    rw [shP_num (pk := pk)]
    show shPn pk 0 + 2 ^ 32 * shPn pk 1 + 2 ^ 64 * (shPn pk 2 + 2 ^ 32 * shPn pk 3) = _
    omega
  · show shPn pk 0 + 2 ^ 32 * shPn pk 1 < 2 ^ 64
    omega
  · show shPn pk 2 + 2 ^ 32 * shPn pk 3 < 2 ^ 64
    omega

/-- **`P`'s last four bytes** are the hint's word `4`. -/
theorem h4_eval {ρ : SphName → E} (hh : ∀ i < 13, ρ (.h i) = shHintE pk m i) :
    ρ (.h 4) = eOfNat192 (leNat (shP pk) / 2 ^ 128) := by
  have hw := shHint_words (pk := pk) (m := m) (σ := sig0)
  have h0 := shPn_lt (pk := pk) 0
  have h1 := shPn_lt (pk := pk) 1
  have h2 := shPn_lt (pk := pk) 2
  have h3 := shPn_lt (pk := pk) 3
  have h4 := shPn_lt (pk := pk) 4
  rw [hh 4 (by norm_num), hw.p 4 (by norm_num), word_eq0 (by show shPn pk 4 < 2 ^ 64; omega)]
  congr 1
  rw [shP_num (pk := pk)]
  show shPn pk 4 = _
  omega

theorem p4_lt : leNat (shP pk) / 2 ^ 128 < 2 ^ 32 := by
  rw [shP_num (pk := pk)]
  have h0 := shPn_lt (pk := pk) 0
  have h1 := shPn_lt (pk := pk) 1
  have h2 := shPn_lt (pk := pk) 2
  have h3 := shPn_lt (pk := pk) 3
  have h4 := shPn_lt (pk := pk) 4
  omega

/-! ## Facts: the index's pieces -/

theorem lowWord_eq' {n : ℕ} (h : n < 2 ^ 64) : Prover.lowWord n = eOfNat192 n := by
  rw [eOfNat192_of_lt h]; rfl

theorem treeWord_eq (v : ℕ) : Prover.treeWord v = eOfNat192 (2 ^ 8 * be4 v) := by
  have hv := be4_lt v
  have h5 : (0 :: HashSig.bigEndian 4 v).length ≤ 8 := by simp
  rw [Prover.treeWord, sph_lowBytesWord_eq, List.take_of_length_le h5, leNat_cons,
    leNat_bigEndian_four, word_eq0 (by simp; omega)]
  simp

theorem lowBytes_hi (v : ℕ) :
    Prover.lowBytesWord [0, 0, 0, 0, 0, 0, 0, (HashSig.bigEndian 4 v)[1]] =
      eOfNat192 (v / 2 ^ 16 % 256 * 2 ^ 56) := by
  rw [sph_lowBytesWord_eq]
  simp [HashSig.bigEndian, List.range_succ, leNat]
  rw [word_eq0]
  · congr 1
    omega
  · omega

theorem lowBytes_lo (v : ℕ) :
    Prover.lowBytesWord [(HashSig.bigEndian 4 v)[2], (HashSig.bigEndian 4 v)[3]] =
      eOfNat192 (v / 2 ^ 8 % 256 + v % 256 * 2 ^ 8) := by
  rw [sph_lowBytesWord_eq]
  simp [HashSig.bigEndian, List.range_succ, leNat]
  rw [word_eq0]
  · congr 1
    omega
  · omega

/-- A mask of `k` bits from bit `lo` keeps the number's bits `lo` to `lo + k - 1`. -/
theorem and_mask (n k lo : ℕ) : n &&& (2 ^ k - 1) * 2 ^ lo = n / 2 ^ lo % 2 ^ k * 2 ^ lo := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : lo ≤ i
  · simp only [ge_iff_le, h, decide_true, Bool.true_and, Nat.sub_add_cancel h]
    cases n.testBit i <;> simp
  · simp [h]

theorem spTopBits_eq (top lo n : ℕ) : Prover.spTopBits top (lo, n) = top / 2 ^ lo % 2 ^ n * 2 ^ lo :=
  and_mask top n lo

theorem shIndex_lt : shIndex pk m σ < 2 ^ 30 := by
  have h22 := leNat_lt (((shDigest pk m σ).drop 22).take 4)
  have h26 := ((shDigest pk m σ).getD 26 0).toNat_lt
  simp only [shIndex, spMdOf]
  have := Nat.mod_lt (HashSig.ofBigEndian (((shDigest pk m σ).drop 22).take 4)) (show 2 ^ 25 > 0 by positivity)
  have h5 := Nat.mod_lt ((shDigest pk m σ).getD 26 0).toNat (show 2 ^ 5 > 0 by positivity)
  omega

theorem shL0_lt : shL0 pk m σ < 32 := by unfold shL0; omega
theorem shL1_lt : shL1 pk m σ < 32 := by unfold shL1; omega
theorem shTop_lt : shTop pk m σ < 2 ^ 20 := by
  have := shIndex_lt (pk := pk) (m := m) (σ := σ)
  unfold shTop; omega

theorem shIndex_eq : shIndex pk m σ = shTop pk m σ * 2 ^ 10 + shL1 pk m σ * 2 ^ 5 + shL0 pk m σ := by
  unfold shTop shL1 shL0; omega

theorem shTree_eq : shTree pk m σ = 32 * shTop pk m σ + shL1 pk m σ := by
  have := shIndex_eq (pk := pk) (m := m) (σ := σ)
  have := shL0_lt (pk := pk) (m := m) (σ := σ)
  simp only [shTree, Sphincs.position, Sphincs.layerHeights]
  norm_num
  omega

theorem shLeaf_eq : shLeaf pk m σ = shL0 pk m σ := by
  simp only [shLeaf, Sphincs.position, Sphincs.layerHeights, shL0]
  norm_num

theorem shTree_lt : shTree pk m σ < 2 ^ 32 := by
  have := shTop_lt (pk := pk) (m := m) (σ := σ)
  have := shL1_lt (pk := pk) (m := m) (σ := σ)
  rw [shTree_eq]; omega

/-- **The index's pieces' words** at the honest words. -/
theorem shHx_idx : IdxHx (sphHonest pk m σ rd bb p) (shL0 pk m σ) (shL1 pk m σ) (shTop pk m σ) where
  h0 := by
    show shHxE pk m σ 0 = _
    simp [shHxE, lowWord_eq' (n := shL0 pk m σ) (by have := shL0_lt (pk := pk) (m := m) (σ := σ); omega)]
  h1 := by
    show shHxE pk m σ 1 = _
    simp [shHxE, lowWord_eq' (n := shL1 pk m σ) (by have := shL1_lt (pk := pk) (m := m) (σ := σ); omega)]
  tree w hw := by
    show shHxE pk m σ (2 + 4 * w) = _
    interval_cases w <;>
      simp [shHxE, Prover.spTopWindows, spTopBits_eq, treeWord_eq, topPart, Nat.mul_comm _ 32]
  mid w hw := by
    show shHxE pk m σ (3 + 4 * w) = _
    interval_cases w <;>
      simp [shHxE, Prover.spTopWindows, spTopBits_eq, treeWord_eq, topPart]
  hi w hw := by
    show shHxE pk m σ (4 + 4 * w) = _
    interval_cases w <;>
      simp [shHxE, Prover.spTopWindows, spTopBits_eq, lowBytes_hi, topPart]
  lo w hw := by
    show shHxE pk m σ (5 + 4 * w) = _
    interval_cases w <;>
      simp [shHxE, Prover.spTopWindows, spTopBits_eq, lowBytes_lo, topPart]

end Facts

end
end LeanVM.Guest.B1.Sig
