/-
  LeanVM.Guest.B1.Sig.SphincsHonestWords

  The honest words of `verify_lean_sphincs`'s names, from a key, a message and a signature.
-/

module

public import LeanVM.Guest.B1.Sig.KeyStream
public import LeanVM.Guest.B1.Sig.RowHonest
public import LeanVM.Guest.B1.Sig.SpTop
public import LeanVM.Guest.HintWords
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
(`shRoots`, `shForsKey`), each layer's part of the signature, the value it signs, its key and its
path's nodes (`shPart`, `shSigned`, `shKey`, `shPathNode`). `sphHonest` gives every name of
`sphincsRef` its word: the hints as `Prover.sphincsHints` pushes them, a value its word
(`valueWord`), the FORS key's stream the roots' words (`Prover.keyStream`), the accumulators their
constants' sums, the range checks' witnesses from memory.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref LeanVM.Core.Value
  LeanVM.Core.Value.Keccak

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

/-! ## The layers' positions -/

/-- Layer `l`'s key's tree and leaf, its path's height. -/
def shTreeL (l : ℕ) : ℕ := (Sphincs.position (shIndex pk m σ) l).1
def shLeafL (l : ℕ) : ℕ := (Sphincs.position (shIndex pk m σ) l).2
def shHeight (l : ℕ) : ℕ := if l = 2 then 20 else 5

/-! ## FORS -/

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
  climbAt (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 (shP pk) (shTreeL pk m σ 0) (shLeafL pk m σ 0) ch)
    (Id.run (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 (shP pk) (shTreeL pk m σ 0) (shLeafL pk m σ 0) ch 0
      (shS pk m σ ch) (shSec σ ch))) (shS pk m σ ch) (shFsib σ ch) z

/-- The FORS trees' roots, the FORS key's input `P ‖ ADRS ‖ roots` and the FORS key. -/
def shRoots : List (List UInt8) := (List.range Sphincs.forsTreeCount).map fun ch => shFors pk m σ ch 10
def shKeyInput : List UInt8 :=
  shP pk ++ HashSig.address 0 (shTreeL pk m σ 0) Sphincs.OverPermutation.AddressType.forsRoots (shLeafL pk m σ 0) ++
    (shRoots pk m σ).flatten
def shForsKey : List UInt8 := kHash (shKeyInput pk m σ)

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

/-- The leaf layer `l`'s WOTS+C signature reaches from the value `M` it signs. -/
def shKeyOf (l : ℕ) (M : List UInt8) : List UInt8 :=
  (Id.run (Sphincs.OverPermutation.wotsPublicKeyFromSignature (m := Id) keccakF1600 (shP pk) l (shTreeL pk m σ l)
    (shLeafL pk m σ l) M ((shPart σ l).take (4 + Sphincs.chainCount * HashSig.valueBytes)))).getD []

/-- The value layer `l` signs: the FORS key, then the root each layer below reaches. -/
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
def shRndE (j : ℕ) : E := [Prover.cellOfBytes ((shR σ).take 16), Prover.lowBytesWord ((shR σ).drop 16)].getD j 0

/-- Layer `l`'s digits (the codeword's) and its chains' ends, which its key's stream holds. -/
def shDigits (l : ℕ) : List ℕ :=
  Id.run (Sphincs.OverPermutation.digits (m := Id) keccakF1600 (shP pk) l (shTreeL pk m σ l) (shLeafL pk m σ l)
    (shSigned pk m σ l) ((shPart σ l).take 4))
def shEnds (l : ℕ) : List (List UInt8) :=
  (Sphincs.OverPermutation.chunks (((shPart σ l).take (4 + Sphincs.chainCount * HashSig.valueBytes)).drop 4)
    HashSig.valueBytes).zipIdx.map fun (v, i) =>
    Id.run (Sphincs.OverPermutation.chain (m := Id) keccakF1600 (shP pk) l (shTreeL pk m σ l) (shLeafL pk m σ l) i v
      ((shDigits pk m σ l).getD i 0) (Sphincs.chainLength - 1))

/-- Layer `l`'s counter (`sp_ctr`), its four bytes in `K`. -/
def shCtrE (l : ℕ) : E := Prover.lowBytesWord ((shPart σ l).take 4)

/-- The index's pieces (`sp_index`). -/
def shHxE (j : ℕ) : E :=
  ([Prover.lowWord (shL0 pk m σ), Prover.lowWord (shL1 pk m σ)] ++ Prover.spTopWindows.flatMap fun w =>
    let v := Prover.spTopBits (shTop pk m σ) w
    let kp := HashSig.bigEndian 4 v
    [Prover.treeWord (v * 2 ^ 5), Prover.treeWord v,
      Prover.lowBytesWord (List.replicate 7 0 ++ [kp.getD 1 0]),
      Prover.lowBytesWord [kp.getD 2 0, kp.getD 3 0]]).getD j 0

/-! ## The words -/

/-- Digest cell `q`'s accumulator after step `s`: the steps' constants up to `s`. -/
def shAcc (q s : ℕ) : E := wordN (xorL ((List.range (s + 1)).map fun s' => spCst s' (shKv pk m σ s') q))

/-- **The honest words of `verify_lean_sphincs`'s names** on the reader `rd`, the byte table at
`bb`, the claim at `p`. -/
noncomputable def sphHonest (rd : Reader) (bb p : E) : SphName → E
  | .signer => p
  | .bb => bb
  | .h k => shHintE pk m k
  | .rnd j => shRndE σ j
  | .junk j => shJunk pk m σ j
  | .ctr l => shCtrE σ l
  | .spare 0 => rangeOut [shHintE pk m 0, shHintE pk m 1, shHintE pk m 2, shHintE pk m 3, shHintE pk m 4, shRndE σ 1]
  | .spare _ => rangeOut [shJunk pk m σ 0, shCtrE σ 0, shCtrE σ 1, shCtrE σ 2]
  | .rcj i k => rcWord rd (spJunkArms i - 1) (shJunkN pk m σ (i + 1)) k
  | .d j => [(digestHalves (keccak256 (shInput pk m σ))).1, (digestHalves (keccak256 (shInput pk m σ))).2].getD j 0
  | .hx j => shHxE pk m σ j
  | .win j => Prover.count (shWin pk m σ j)
  | .rcw j k => rcWord rd (spWinArms j - 1) (shWin pk m σ j) k
  | .fw i => Prover.count (shFw pk m σ i)
  | .rcf i k => rcWord rd (spArms - 1) (shFw pk m σ i) k
  | .roots k => (Prover.keyStream (shRoots pk m σ)).getD k 0
  | .fsec ch => valueWord (shSec σ ch)
  | .fsib ch k => valueWord (shFsib σ ch k)
  | .fq ch k => Prover.indexWord (shS pk m σ ch / 2 ^ 5 * 2 ^ 5 / 2 ^ k)
  | .fcur ch z => valueWord (shFors pk m σ ch z)
  | .acc q s => shAcc pk m σ q s
  | .rst j => streamState (shKeyInput pk m σ) (j / 13 + 1) (j % 13)
  | .signed l => valueWord (shSigned pk m σ l)
  | .sib l k => valueWord (shPathSib σ l k)
  | .cur l z => valueWord (shPathNode pk m σ l z)
  | .leaf l => valueWord (shKey pk m σ l)
  | .q k => qH (shTop pk m σ) k
  | .tmp j => word (shJunkN pk m σ j) 0

/-! ## Facts: the claim's hint -/

section Facts

variable {pk m σ}

theorem length_shP : (shP pk).length = 20 := by simp [shP, HashSig.valueBytes]
theorem length_shRoot : (shRoot pk).length = 20 := by simp [shRoot, HashSig.valueBytes]
theorem length_shMsg : (shMsg m).length = 40 := by simp [shMsg]
theorem length_shSig : (shSig σ).length = 6772 := by
  simp only [shSig, Vector.length_toList]
  decide
theorem length_shR : (shR σ).length = 20 := by
  simp only [shR, List.length_take, length_shSig, HashSig.valueBytes]; rfl

/-- The numbers of the claim's hint. -/
abbrev shHint (pk : Sphincs.PublicKey) (m : HashSig.Message) : Hint := .ofBytes (shRoot pk) (shP pk) (shMsg m)

/-- The number of `R`'s last four bytes. -/
def shRn (σ : Sphincs.Signature) : ℕ := leNat ((shR σ).drop 16)

theorem shRn_spec : shRn σ < 2 ^ 32 ∧ leBytes (shRn σ) 4 = (shR σ).drop 16 := by
  have h1 := leNat_lt ((shR σ).drop 16)
  have h2 := leBytes_leNat ((shR σ).drop 16)
  rw [show ((shR σ).drop 16).length = 4 by simp [length_shR]] at h1 h2
  exact ⟨h1, h2⟩

theorem shHint_ok : (shHint pk m).Ok := Hint.ofBytes_ok length_shRoot

/-- **The hint's words are its numbers'.** -/
theorem shHint_words : (shHint pk m).Words (shHintE pk m) (shRndE σ 1) (shRn σ) :=
  Hint.ofBytes_words length_shRoot.le (lowBytesWord_eq (by simp [length_shR]))

variable {rd : Reader} {bb p : E}

/-! ## Facts: the index's pieces -/

theorem lowWord_eq' {n : ℕ} (h : n < 2 ^ 64) : Prover.lowWord n = eOfNat192 n := by
  rw [eOfNat192_of_lt h]; rfl

theorem treeWord_eq (v : ℕ) : Prover.treeWord v = eOfNat192 (2 ^ 8 * be4 v) := by
  have hv := be4_lt v
  have h5 : (0 :: HashSig.bigEndian 4 v).length ≤ 8 := by simp
  rw [Prover.treeWord_low, lowBytesWord_eq_leNat, List.take_of_length_le h5, leNat_cons,
    leNat_bigEndian_four, word_eq0 (by simp; omega)]
  simp

theorem lowBytes_hi (v : ℕ) :
    Prover.lowBytesWord [0, 0, 0, 0, 0, 0, 0, (HashSig.bigEndian 4 v)[1]] =
      eOfNat192 (v / 2 ^ 16 % 256 * 2 ^ 56) := by
  rw [lowBytesWord_eq_leNat]
  simp [HashSig.bigEndian, List.range_succ, leNat]
  rw [word_eq0]
  · congr 1
    omega
  · omega

theorem lowBytes_lo (v : ℕ) :
    Prover.lowBytesWord [(HashSig.bigEndian 4 v)[2], (HashSig.bigEndian 4 v)[3]] =
      eOfNat192 (v / 2 ^ 8 % 256 + v % 256 * 2 ^ 8) := by
  rw [lowBytesWord_eq_leNat]
  simp [HashSig.bigEndian, List.range_succ, leNat]
  rw [word_eq0]
  · congr 1
    omega
  · omega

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

/-- **A lower layer's leaf** is its window of the index. -/
theorem shLeafL_low {l : ℕ} (hl : l < 2) : shLeafL pk m σ l = shWin pk m σ l := by
  interval_cases l
  · rw [shLeafL, sp_position0]; rfl
  · rw [shLeafL, sp_position1]; rfl

theorem shLeafL_two : shLeafL pk m σ 2 = shTop pk m σ := by rw [shLeafL, sp_position2 shIndex_lt]; rfl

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

/-- **A layer's key's words** `0` and `1` hold `P ‖ ADRS` of its position. -/
theorem sh_key_words {l : ℕ} (hl : l < 3) :
    HashWords ((spC0 : Tm SphName).eval (sphHonest pk m σ rd bb p)) ((spTk l).eval (sphHonest pk m σ rd bb p)) (shP pk) l
      (shTreeL pk m σ l) (shLeafL pk m σ l) := by
  have h := layer_key_words (ρ := sphHonest pk m σ rd bb p) (shHint_words (pk := pk) (m := m)) shHint_ok shIndex_lt
    shHx_idx hl
  rwa [Hint.ofBytes_pBytes length_shP] at h

/-- **A layer's path's words** `0` and `1`, its key pair zero. -/
theorem sh_tree_words {l : ℕ} (hl : l < 3) :
    HashWords ((spC0 : Tm SphName).eval (sphHonest pk m σ rd bb p)) ((spTb l).eval (sphHonest pk m σ rd bb p)) (shP pk) l
      (shTreeL pk m σ l) 0 := by
  have h := layer_tree_words (ρ := sphHonest pk m σ rd bb p) (shHint_words (pk := pk) (m := m)) shHint_ok shIndex_lt
    shHx_idx hl
  rwa [Hint.ofBytes_pBytes length_shP] at h

end Facts

end
end LeanVM.Guest.B1.Sig
