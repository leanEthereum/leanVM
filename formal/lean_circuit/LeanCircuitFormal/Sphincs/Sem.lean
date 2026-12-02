module

public import LeanCircuitFormal.Sphincs.Links
public import LeanCircuitFormal.Sphincs.Hash
public import LeanCircuitFormal.Spec.Theorems
import LeanCircuitFormal.Xmss.Sem.Chains
import LeanCircuitFormal.Xmss.Sem.Leaf
import LeanCircuitFormal.Xmss.Sem.Stmt
import LeanCircuitFormal.Hash.Constants
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-!
# Semantics of `buildSphincsCircuit 4`: from `SphincsLinks` to `SphincsLeafSound`

Turns `SphincsLinks C pi` into four verifying leanSPHINCS `(pk, msg, sig)` triples and proves that
`pi = sphincsStatementDigest` of those four claims:

1. `hmsg_sem`: `sphincs sig` computes `H_msg` (both 84-byte calls) and unpacks the digest bits and
   26-bit hypertree index matching `Sphincs.digestForsLeaves` and `Sphincs.digestIndex`.
2. `fors_tree_sem` & `fors_key_sem`: each `sphincs fors` row recovers its FORS tree root and the
   2-row `sphincs fors key` sponge hashes the 24 roots into `Sphincs.Verification.forsRecover`.
3. `chains_sem`: each 64-row group of `sphincs chains` proves `TargetSum.decodeDigest` on the layer's
   `WOTS_ENC` digest and walks each chain to its endpoint (`Sphincs.Verification.recoverChain`).
4. `leaf_sem`: the 4-row `sphincs leaf` sponge hashes the 64 endpoints (`Sphincs.Verification.otsLeaf`).
5. `layer_path_sem` & `sig_verifies`: each layer climbs its Merkle path (`treeFold`) through layers
   `0 → 1 → 2` into `pk.root`, proving `Sphincs.verifyWithKeccak (pk s) (msg s) (sig s) = true`.
6. `stmt_digest`: the 2-row `claim list` sponge and `statement` table pin `pi = sphincsStatementDigest`.
-/

@[expose] public section

namespace LeanCircuitFormal.Sphincs

open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Semantics.Keccak (lane)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash (keccak256 wordBytes)
open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Sphincs
open LeanCircuitFormal.Hash
open LeanCircuitFormal.Sphincs.Hash
open LeanCircuitFormal.Xmss (oneBlockLanes KCall unw word_unw unw_word gDigitK digitK ind
  kcall_absorb pairs_getD kcall_eq kcall_one wordsBytes_flatten digestOf_getElem)
open LeanCircuitFormal.Xmss.ChainsSem (baseNum baseNum_zero baseNum_succ baseNum_lt
  word_gpow_nat word_four_xor_one word_horner)

/-! ## General Keccak call helpers -/

private theorem kcall_oneBlock_lanes {ws : List UInt64} (hlen : ws.length ≤ 16) {O : Nat → K} {n : Nat}
    (h : KCall (oneBlockLanes (ws.map word)) O n) :
    ∀ l < n, O l = word (lane (spongeState ws 1) l) := by
  rw [spongeState_one ws hlen]
  refine kcall_eq h fun ⟨i, hi⟩ ↦ ?_
  simp only [oneBlockLanes, List.length_map, padWords, Nat.div_eq_of_lt (show ws.length < 17 by omega),
    Nat.zero_add, Nat.mul_one, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h1 : i < ws.length
  · simp [h1, show i < 17 by omega, show i ≠ ws.length by omega, show i ≠ 16 by omega]
  · have hn' : ws[i]? = none := List.getElem?_eq_none (by omega)
    simp only [h1, ↓reduceIte]
    congr 1
    by_cases h17 : i < 17
    · rw [List.getElem?_range h17]
      simp only [Option.map_some, Option.getD_some, hn', Option.getD_none, PAD_FIRST, PAD_LAST]
      split_ifs <;> first | omega | rfl
    · rw [List.getElem?_eq_none (by simp only [List.length_range]; omega)]
      simp only [Option.map_none, Option.getD_none]
      split_ifs <;> first | omega | rfl

private theorem kcall_oneBlock_h16 {ws : List UInt64} (hlen : ws.length ≤ 16) {O : Nat → K} {n : Nat}
    (hn : 2 ≤ n) (h : KCall (oneBlockLanes (ws.map word)) O n) :
    (unw (O 0), unw (O 1)) = h16 ws := by
  have hdiv : ws.length / 17 = 0 := Nat.div_eq_of_lt (by omega)
  have h0 := kcall_oneBlock_lanes hlen h 0 (by omega)
  have h1 := kcall_oneBlock_lanes hlen h 1 (by omega)
  rw [h16, hdiv, Nat.zero_add, h0, h1, unw_word, unw_word]

private theorem kcall_plus_u32 {ws : List UInt64} (hlen : ws.length ≤ 15) {u : UInt64}
    (hu : u.toNat < 2 ^ 32) {I O : Nat → K} {n : Nat}
    (hI : ∀ l < 25, I l = word (
      if l < ws.length then ws.getD l 0
      else if l = ws.length then u ^^^ ((1 : UInt64) <<< 32)
      else if l = 16 then PAD_LAST
      else 0))
    (h : KCall I O n) :
    ∀ l (_hl : l < n) (hl4 : l < 4),
      O l = word (keccak256 (wordsBytes ws ++ (wordBytes u).take 4))[l] := by
  intro l hl hl4
  rw [keccak256_words_plus_u32 hlen hu, digestOf_getElem _ hl4]
  exact kcall_eq h (fun ⟨i, hi⟩ ↦ hI i hi) l hl

private theorem foldPath_succ_id (node : Nat → Nat → HashSig.HashInput → Id HashSig.Digest)
    (leafIndex : Nat) (sib : Nat → HashSig.Digest) (l : Nat) (v : HashSig.Digest) :
    HashSig.OverPermutation.foldPath (m := Id) node leafIndex sib (l + 1) v =
      node l (leafIndex / 2 ^ (l + 1))
        (if leafIndex.testBit l then
          HashSig.OverPermutation.nodePayload (sib l)
            (HashSig.OverPermutation.foldPath (m := Id) node leafIndex sib l v)
        else
          HashSig.OverPermutation.nodePayload
            (HashSig.OverPermutation.foldPath (m := Id) node leafIndex sib l v) (sib l)) := rfl

private theorem walkChain_succ_id {stepCount : Nat}
    (step : Fin stepCount → HashSig.Digest → Id HashSig.Digest) (start n : Nat) (v : HashSig.Digest) :
    HashSig.OverPermutation.walkChain (m := Id) step start (n + 1) v =
      if h : start + n < stepCount then
        step ⟨start + n, h⟩ (HashSig.OverPermutation.walkChain (m := Id) step start n v)
      else 0 := rfl

private theorem verifyLayers_three {π : KeccakState → Id KeccakState}
    (pp : HashSig.PublicParameter) (idx : Sphincs.Index)
    (sig : Sphincs.Signature) (m0 v0 r0 v1 r1 v2 r2 : HashSig.Digest)
    (ho0 : Sphincs.Verification.otsLeaf (m := Id) π pp ⟨0, by decide⟩
      (Sphincs.treeOfIndex ⟨0, by decide⟩ idx) (Sphincs.leafOfIndex ⟨0, by decide⟩ idx) m0
      (sig.layers ⟨0, by decide⟩).counter (sig.layers ⟨0, by decide⟩).chainValues = some v0)
    (hp0 : Sphincs.Verification.treeFold (m := Id) π pp ⟨0, by decide⟩
      (Sphincs.treeOfIndex ⟨0, by decide⟩ idx) (Sphincs.leafOfIndex ⟨0, by decide⟩ idx)
      (Sphincs.Verification.layerPath sig ⟨0, by decide⟩) (Sphincs.layerHeight ⟨0, by decide⟩) v0 = r0)
    (ho1 : Sphincs.Verification.otsLeaf (m := Id) π pp ⟨1, by decide⟩
      (Sphincs.treeOfIndex ⟨1, by decide⟩ idx) (Sphincs.leafOfIndex ⟨1, by decide⟩ idx) r0
      (sig.layers ⟨1, by decide⟩).counter (sig.layers ⟨1, by decide⟩).chainValues = some v1)
    (hp1 : Sphincs.Verification.treeFold (m := Id) π pp ⟨1, by decide⟩
      (Sphincs.treeOfIndex ⟨1, by decide⟩ idx) (Sphincs.leafOfIndex ⟨1, by decide⟩ idx)
      (Sphincs.Verification.layerPath sig ⟨1, by decide⟩) (Sphincs.layerHeight ⟨1, by decide⟩) v1 = r1)
    (ho2 : Sphincs.Verification.otsLeaf (m := Id) π pp ⟨2, by decide⟩
      (Sphincs.treeOfIndex ⟨2, by decide⟩ idx) (Sphincs.leafOfIndex ⟨2, by decide⟩ idx) r1
      (sig.layers ⟨2, by decide⟩).counter (sig.layers ⟨2, by decide⟩).chainValues = some v2)
    (hp2 : Sphincs.Verification.treeFold (m := Id) π pp ⟨2, by decide⟩
      (Sphincs.treeOfIndex ⟨2, by decide⟩ idx) (Sphincs.leafOfIndex ⟨2, by decide⟩ idx)
      (Sphincs.Verification.layerPath sig ⟨2, by decide⟩) (Sphincs.layerHeight ⟨2, by decide⟩) v2 = r2) :
    Sphincs.Verification.verifyLayers (m := Id) π pp idx sig 3 m0 = some r2 := by
  have step : ∀ (n : Nat) (hn : n < Sphincs.layerCount) (l : Sphincs.Layer)
      (hl : l.val = Sphincs.layerCount - 1 - n) (m v r : HashSig.Digest),
      Sphincs.Verification.otsLeaf (m := Id) π pp l (Sphincs.treeOfIndex l idx) (Sphincs.leafOfIndex l idx) m
        (sig.layers l).counter (sig.layers l).chainValues = some v →
      Sphincs.Verification.treeFold (m := Id) π pp l (Sphincs.treeOfIndex l idx) (Sphincs.leafOfIndex l idx)
        (Sphincs.Verification.layerPath sig l) (Sphincs.layerHeight l) v = r →
      Sphincs.Verification.verifyLayers (m := Id) π pp idx sig (n + 1) m =
        if n = 0 then some r else Sphincs.Verification.verifyLayers (m := Id) π pp idx sig n r := by
    intro n hn l hl m v r ho hp
    have hlt : Sphincs.layerCount - 1 - n < Sphincs.layerCount := by clear l hl ho hp; omega
    have hl' : l = ⟨Sphincs.layerCount - 1 - n, hlt⟩ := Fin.ext hl
    subst hl'
    conv_lhs => unfold Sphincs.Verification.verifyLayers
    simp only [hn, ↓reduceDIte, id_bind, ho, hp]
    split_ifs <;> rfl
  rw [step 2 (by decide) ⟨0, by decide⟩ rfl m0 v0 r0 ho0 hp0, ite_eq_right (by decide),
      step 1 (by decide) ⟨1, by decide⟩ rfl r0 v1 r1 ho1 hp1, ite_eq_right (by decide),
      step 0 (by decide) ⟨2, by decide⟩ rfl r1 v2 r2 ho2 hp2, ite_eq_left rfl]

private theorem verify_of_parts_gen (π : KeccakState → Id KeccakState)
    (pk : Sphincs.PublicKey) (msg : HashSig.Message)
    (sig : Sphincs.Signature) (digest : Sphincs.MessageDigest) (fk : HashSig.Digest)
    (hmd : Sphincs.Verification.messageDigest (m := Id) π pk sig.randomizer msg = digest)
    (hfk : Sphincs.Verification.forsRecover (m := Id) π pk.publicSeed
      (Sphincs.digestIndex digest) (Sphincs.digestForsLeaves digest) sig.forsOpening = fk)
    (hvl : Sphincs.Verification.verifyLayers (m := Id) π pk.publicSeed
      (Sphincs.digestIndex digest) sig 3 fk = some pk.root) :
    Id.run (Sphincs.Verification.verify (m := Id) π pk msg sig) = true := by
  unfold Sphincs.Verification.verify
  simp only [Id.run, id_bind, id_pure, hmd, hfk, show Sphincs.layerCount = 3 from rfl, hvl, decide_true]

private theorem verify_of_parts (pk : Sphincs.PublicKey) (msg : HashSig.Message)
    (sig : Sphincs.Signature) (digest : Sphincs.MessageDigest) (fk : HashSig.Digest)
    (hmd : Sphincs.Verification.messageDigest (m := Id) keccakF1600 pk sig.randomizer msg = digest)
    (hfk : Sphincs.Verification.forsRecover (m := Id) keccakF1600 pk.publicSeed
      (Sphincs.digestIndex digest) (Sphincs.digestForsLeaves digest) sig.forsOpening = fk)
    (hvl : Sphincs.Verification.verifyLayers (m := Id) keccakF1600 pk.publicSeed
      (Sphincs.digestIndex digest) sig 3 fk = some pk.root) :
    Sphincs.verifyWithKeccak pk msg sig = true := by
  unfold Sphincs.verifyWithKeccak
  exact verify_of_parts_gen keccakF1600 pk msg sig digest fk hmd hfk hvl

/-! ## Extracted witnesses for `buildSphincsCircuit 4` -/

def sphincsPP (C : Nat → Nat → Nat → K) (s : Nat) : UInt64 × UInt64 :=
  (unw (C 3 s 0), unw (C 3 s 1))

def sphincsRoot (C : Nat → Nat → Nat → K) (s : Nat) : UInt64 × UInt64 :=
  (unw (C 3 s 2), unw (C 3 s 3))

def sphincsPK (C : Nat → Nat → Nat → K) (s : Nat) : Sphincs.PublicKey :=
  ⟨digW (sphincsPP C s), digW (sphincsRoot C s)⟩

def sphincsMsg (C : Nat → Nat → Nat → K) (s : Nat) : HashSig.Message :=
  msgW (unw (C 3 s 4)) (unw (C 3 s 5)) (unw (C 3 s 6)) (unw (C 3 s 7))

def sphincsRand (C : Nat → Nat → Nat → K) (s : Nat) : UInt64 × UInt64 :=
  (unw (C 3 s 8), unw (C 3 s 9))

def sphincsForsOpening (C : Nat → Nat → Nat → K) (s : Nat) (tree : Sphincs.ForsTreeIndex) :
    Sphincs.ForsTreeOpening where
  secret := digW (unw (C 4 (24 * s + tree.val) 19), unw (C 4 (24 * s + tree.val) 20))
  path j := digW (unw (C 4 (24 * s + tree.val) (23 + 2 * j.val)),
                  unw (C 4 (24 * s + tree.val) (24 + 2 * j.val)))

/-- The base-4 digit opened by row `r` of `sphincs chains` (`r 5, r 6, r 7`). -/
def sphincsCodeDigit (r : Row) : Fin 4 :=
  if r 5 = 1 then ⟨0, by decide⟩
  else if r 6 = 1 then ⟨1, by decide⟩
  else if r 7 = 1 then ⟨2, by decide⟩
  else ⟨3, by decide⟩

def sphincsChainVal (C : Nat → Nat → Nat → K) (g k step : Nat) : UInt64 × UInt64 :=
  (unw (C 0 (64 * g + k) (8 + 2 * step)), unw (C 0 (64 * g + k) (9 + 2 * step)))

/-- The 32-bit counter word unpacked from `sphincs layer l` row `s`. -/
def sphincsCounterWord (C : Nat → Nat → Nat → K) (l s : Nat) : UInt64 :=
  packBits (fun b ↦ kBool (C (5 + l) s (6 + layerH l + b))) (fun b ↦ b) 32

def sphincsLayerSig (C : Nat → Nat → Nat → K) (s : Nat) (l : Sphincs.Layer) :
    Sphincs.LayerSignature l where
  counter := bswap32 (sphincsCounterWord C l.val s)
  chainValues i :=
    let g := 3 * s + l.val
    let k := i.val ^^^ 60
    digW (sphincsChainVal C g k (sphincsCodeDigit (C 0 (64 * g + k))).val)
  authenticationPath j :=
    digW (unw (C (5 + l.val) s (42 + layerH l.val + 2 * j.val)),
          unw (C (5 + l.val) s (43 + layerH l.val + 2 * j.val)))

def sphincsSig (C : Nat → Nat → Nat → K) (s : Nat) : Sphincs.Signature where
  randomizer := digW (sphincsRand C s)
  forsOpening := sphincsForsOpening C s
  layers := sphincsLayerSig C s

private theorem sphincsCounterWord_lt (C : Nat → Nat → Nat → K) (l s : Nat) :
    (sphincsCounterWord C l s).toNat < 2 ^ 32 := by
  by_contra hge
  have hpos : ∃ j ≥ 32, (sphincsCounterWord C l s).toNat.testBit j = true := by
    by_contra hnone
    push Not at hnone
    have hlt : (sphincsCounterWord C l s).toNat < 2 ^ 32 := by
      have hmod : (sphincsCounterWord C l s).toNat % 2 ^ 32 = (sphincsCounterWord C l s).toNat := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_mod_two_pow]
        by_cases hj : j < 32
        · simp [hj]
        · simp only [hj, decide_false, Bool.false_and]
          symm
          exact Bool.eq_false_iff.mpr (hnone j (by omega))
      rw [← hmod]
      exact Nat.mod_lt _ (Nat.two_pow_pos 32)
    exact hge hlt
  obtain ⟨j, hj32, htb⟩ := hpos
  by_cases hj64 : j < 64
  · rw [sphincsCounterWord, packBits_id_testBit (by decide) hj64,
      ite_eq_right (show ¬ j < 32 by omega)] at htb
    cases htb
  · have hlt := lt_of_lt_of_le (sphincsCounterWord C l s).toNat_lt
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 64 ≤ j))
    rw [Nat.testBit_lt_two_pow hlt] at htb
    cases htb

section Semantics

variable {C : Nat → Nat → Nat → K} {pi : Digest256}

/-! ## 1. `H_msg` message digest and bit unpacking -/

private def hmsgWords (C : Nat → Nat → Nat → K) (s : Nat) : List UInt64 :=
  [unw (C 3 s 8), unw (C 3 s 9), unw (C 3 s 0), unw (C 3 s 1),
   unw (C 3 s 2), unw (C 3 s 3), unw (C 3 s 4), unw (C 3 s 5),
   unw (C 3 s 6), unw (C 3 s 7)]

private theorem hmsg_input_eq (s : Nat) {i : Nat} (hi : i < 256) :
    HashSig.littleEndianBytes 16 (digW (sphincsRand C s)) ++
      HashSig.littleEndianBytes 16 (sphincsPK C s).publicSeed ++
      HashSig.littleEndianBytes 16 (sphincsPK C s).root ++
      HashSig.littleEndianBytes 32 (sphincsMsg C s) ++
      Sphincs.bigEndianBytes 4 (BitVec.ofNat 32 i) =
    wordsBytes (hmsgWords C s) ++ (wordBytes (i.toUInt64 <<< 24)).take 4 := by
  simp only [sphincsPK, sphincsPP, sphincsRoot, sphincsRand, sphincsMsg, hmsgWords,
    littleEndianBytes_digW, littleEndianBytes_msgW, bigEndianBytes_small_eq_take4 hi,
    ← wordsBytes_append, List.cons_append, List.nil_append]

private theorem hmsg_lanes_eq (s : Nat) {i : Nat} (hi : i < 2) :
    ∀ l < 25, sigHmsgLanes (C 3 s) i l = word (
      if l < (hmsgWords C s).length then (hmsgWords C s).getD l 0
      else if l = (hmsgWords C s).length then (i.toUInt64 <<< 24) ^^^ ((1 : UInt64) <<< 32)
      else if l = 16 then PAD_LAST
      else 0) := by
  intro l hl
  have hlen : (hmsgWords C s).length = 10 := rfl
  rw [hlen]
  unfold sigHmsgLanes
  interval_cases l
  case «10» =>
    simp only [Nat.lt_irrefl, ↓reduceIte, show ¬ (10 : Nat) < 2 by decide]
    interval_cases i <;> rfl
  all_goals simp [hmsgWords, word_unw, word_zero]

private theorem hmsg_sem (L : SphincsLinks C pi) {s : Nat} (hs : s < 4) :
    let digest := Sphincs.Verification.messageDigest (m := Id) keccakF1600
      (sphincsPK C s) (digW (sphincsRand C s)) (sphincsMsg C s)
    (∀ p < 272, sigDigestBit (C 3 s) p = if decide (Sphincs.messageDigestBit digest p = 1) then 1 else 0) ∧
    (∀ t < 26, sigIndexBit (C 3 s) t = if (Sphincs.digestIndex digest).val.testBit t then 1 else 0) := by
  have hlen10 : (hmsgWords C s).length ≤ 15 := by show 10 ≤ 15; decide
  have hd0 : ∀ l (hl4 : l < 4), sigDigestLane (C 3 s) l =
      word (keccak256 (wordsBytes (hmsgWords C s) ++ (wordBytes ((0 : Nat).toUInt64 <<< 24)).take 4))[l] := by
    intro l hl4
    have hc := kcall_plus_u32 (ws := hmsgWords C s) hlen10 (u := (0 : Nat).toUInt64 <<< 24)
      (by decide) (hmsg_lanes_eq s (by decide)) (L.hmsg0 s hs) l (by omega) hl4
    simpa [hl4] using hc
  have hd1 : sigHighLane (C 3 s) =
      word (keccak256 (wordsBytes (hmsgWords C s) ++ (wordBytes ((1 : Nat).toUInt64 <<< 24)).take 4))[0] := by
    have hc := kcall_plus_u32 (ws := hmsgWords C s) hlen10 (u := (1 : Nat).toUInt64 <<< 24)
      (by decide) (hmsg_lanes_eq s (by decide)) (L.hmsg1 s hs) 0 (by decide) (by decide)
    simpa using hc
  have hmd : Sphincs.Verification.messageDigest (m := Id) keccakF1600
      (sphincsPK C s) (digW (sphincsRand C s)) (sphincsMsg C s) =
      Sphincs.truncateMessageDigest fun call ↦
        if call.val = 0 then
          digest256ToHashOutput (keccak256 (wordsBytes (hmsgWords C s) ++ (wordBytes ((0 : Nat).toUInt64 <<< 24)).take 4))
        else
          digest256ToHashOutput (keccak256 (wordsBytes (hmsgWords C s) ++ (wordBytes ((1 : Nat).toUInt64 <<< 24)).take 4)) := by
    simp only [Sphincs.Verification.messageDigest, id_bind, id_pure, sequenceFin_id]
    apply congrArg Sphincs.truncateMessageDigest
    funext call
    simp only [Sphincs.Verification.messageDigestCall, keccakHash_eq_digest256ToHashOutput]
    have hc : call.val < 2 := call.isLt
    interval_cases h : call.val
    · rw [ite_eq_left rfl, hmsg_input_eq s (by decide)]
    · rw [ite_eq_right (by decide), hmsg_input_eq s (by decide)]
  rw [hmd]
  exact sigDigestBit_spec (L.sigRow s hs) hd0 hd1

/-! ## 2. FORS tree recovery and FORS public key sponge -/

private theorem fors_tree_sem (L : SphincsLinks C pi) {s : Nat} (hs : s < 4)
    {digest : Sphincs.MessageDigest}
    (hdb : ∀ p < 272, sigDigestBit (C 3 s) p = if decide (Sphincs.messageDigestBit digest p = 1) then 1 else 0)
    (hidx : ∀ t < 26, sigIndexBit (C 3 s) t = if (Sphincs.digestIndex digest).val.testBit t then 1 else 0)
    (tree : Sphincs.ForsTreeIndex) :
    let idx := Sphincs.digestIndex digest
    let z := 24 * s + tree.val
    digW (unw (C 4 z 61), unw (C 4 z 62)) =
      Sphincs.Verification.forsTreeRecover (m := Id) keccakF1600
        (sphincsPK C s).publicSeed idx tree (Sphincs.digestForsLeaves digest tree)
        (sphincsForsOpening C s tree) := by
  set idx := Sphincs.digestIndex digest
  set leaf := Sphincs.digestForsLeaves digest tree
  set z := 24 * s + tree.val
  have hz : z < 96 := by have := tree.isLt; unfold Sphincs.forsTreeCount at this; omega
  have htreeLt : tree.val < 24 := tree.isLt
  obtain ⟨hpp0, hpp1, ha1, ha2, htr⟩ := L.forsKeyLink s hs tree.val htreeLt
  have htr_bits : ∀ b < 5, C 4 z b = if tree.val.testBit b then 1 else 0 := by
    have hsp := htr
    rw [forsTreeLane, spreadK_eq_packBits (b := fun b ↦ kBool (C 4 z b))
      (fun b hb ↦ kBool_spec ((L.forsRow z hz).treeBits_bool b hb))] at hsp
    have hpb := packBits_id_eq_word (by decide) hsp
    intro b hb
    rw [kBool_spec ((L.forsRow z hz).treeBits_bool b hb), hpb b hb,
      toNat_toUInt64_of_lt (by omega)]
  have hlf_bits : ∀ b < 10, C 4 z (5 + b) = if leaf.val.testBit b then 1 else 0 := by
    intro b hb
    rw [L.forsBitsLink s hs tree.val htreeLt b hb, hdb _ (by omega),
      digestForsLeaves_testBit digest tree hb]
  have ha1' : C 4 z 17 = word (be64UInt64 (Sphincs.treeOfIndex 0 idx).val) :=
    ha1.trans (sigTreeLane_eq hidx 0)
  have ha2' : C 4 z 18 = word (be32UInt64 3 0 ^^^ be32UInt64 (Sphincs.leafOfIndex 0 idx).val 1) := by
    have hkp0 := sigKeyPairLane_eq hidx 0
    change sigKeyPairLane (C 3 s) 0 = _ at hkp0
    rw [ha2, hkp0, ← word_xor, show typeLane FORS_TREE = be32UInt64 3 0 from
      (be32UInt64_small_0 (by decide)).symm, UInt64.xor_comm]
  have hleafHash : digW (unw (C 4 z 21), unw (C 4 z 22)) =
      Sphincs.Verification.forsLeafHash (m := Id) keccakF1600
        (sphincsPK C s).publicSeed idx tree leaf (sphincsForsOpening C s tree).secret := by
    have haddr := sphincs_address_toBytes 0 (Sphincs.treeOfIndex 0 idx).val .forsTree
      (Sphincs.leafOfIndex 0 idx).val 0 (Sphincs.forsTreeIndex tree 0 leaf.val)
    dsimp only [Sphincs.Verification.forsLeafHash, Sphincs.Verification.tweakableHash,
      Sphincs.hashDomainFields, sphincsPK, sphincsForsOpening]
    rw [addressedHash_lanes haddr (littleEndianBytes_digW _)]
    have hmsg : [C 4 z 15, C 4 z 16, 0, C 4 z 17, C 4 z 18, forsNodeWord (C 4 z) 0,
        C 4 z 19, C 4 z 20] =
        ([(sphincsPP C s).1, (sphincsPP C s).2,
          be32UInt64 0 0, be64UInt64 (Sphincs.treeOfIndex 0 idx).val,
          be32UInt64 3 0 ^^^ be32UInt64 (Sphincs.leafOfIndex 0 idx).val 1,
          be32UInt64 0 0 ^^^ be32UInt64 (Sphincs.forsTreeIndex tree 0 leaf.val) 1,
          unw (C 4 z 19), unw (C 4 z 20)]).map word := by
      have hnw := forsNodeWord_eq htr_bits hlf_bits (j := 0) (by decide)
      simp only [pow_zero, Nat.div_one] at hnw
      dsimp only [z] at ha1' ha2' hnw ⊢
      simp only [List.map_cons, List.map_nil, hpp0, hpp1, ha1', ha2', hnw, sphincsPP,
        be32UInt64_zero, word_zero, word_unw]
    have hc := L.forsLeafCall z hz
    rw [hmsg] at hc
    have hh := kcall_oneBlock_h16 (by simp) (by decide) hc
    simp only [↓reduceIte, Nat.one_ne_zero] at hh
    exact congrArg digW hh
  have hfold : ∀ j ≤ 10,
      digW (unw (forsCur0 (C 4 z) j), unw (forsCur1 (C 4 z) j)) =
        HashSig.OverPermutation.foldPath (m := Id)
          (fun level node ↦ Sphincs.Verification.tweakableHash (m := Id) keccakF1600
            (sphincsPK C s).publicSeed (.forsNode idx tree (level + 1) node))
          leaf.val (fun level ↦ if h : level < Sphincs.forsTreeHeight then
            (sphincsForsOpening C s tree).path ⟨level, h⟩ else 0)
          j (Sphincs.Verification.forsLeafHash (m := Id) keccakF1600
            (sphincsPK C s).publicSeed idx tree leaf (sphincsForsOpening C s tree).secret) := by
    intro j
    induction j with
    | zero => intro _; exact hleafHash
    | succ j ih =>
      intro hj
      have hj10 : j < 10 := by omega
      have hih := ih (by omega)
      rw [foldPath_succ_id, ← hih, dite_eq_left (show j < Sphincs.forsTreeHeight from hj10)]
      dsimp only [forsCur0, forsCur1]
      have haddr := sphincs_address_toBytes 0 (Sphincs.treeOfIndex 0 idx).val .forsTree
        (Sphincs.leafOfIndex 0 idx).val (j + 1) (Sphincs.forsTreeIndex tree (j + 1) (leaf.val / 2 ^ (j + 1)))
      have hnw := forsNodeWord_eq htr_bits hlf_bits (j := j + 1) (by omega)
      have hc := L.forsNodeCall z hz j hj10
      have hbit := hlf_bits j hj10
      have htwo : (2 : K) = 0 := CharTwo.two_eq_zero
      by_cases hb : leaf.val.testBit j
      · simp only [hb, ↓reduceIte] at hbit ⊢
        dsimp only [Sphincs.Verification.tweakableHash, Sphincs.hashDomainFields, sphincsPK,
          sphincsForsOpening]
        rw [addressedHash_lanes haddr (nodePayload_digW _ _)]
        have hmsg : forsNodeMsg (C 4 z) j =
            ([(sphincsPP C s).1, (sphincsPP C s).2,
              be32UInt64 0 0, be64UInt64 (Sphincs.treeOfIndex 0 idx).val,
              be32UInt64 3 0 ^^^ be32UInt64 (Sphincs.leafOfIndex 0 idx).val 1,
              be32UInt64 (j + 1) 0 ^^^ be32UInt64 (Sphincs.forsTreeIndex tree (j + 1) (leaf.val / 2 ^ (j + 1))) 1,
              unw (C 4 z (23 + 2 * j)), unw (C 4 z (24 + 2 * j)),
              unw (forsCur0 (C 4 z) j), unw (forsCur1 (C 4 z) j)]).map word := by
          dsimp only [z] at hbit ha1' ha2' hnw ⊢
          simp only [forsNodeMsg, hbit, one_mul, List.map_cons, List.map_nil, hpp0, hpp1,
            ha1', ha2', hnw, sphincsPP, be32UInt64_zero, word_zero, word_unw]
          repeat apply congrArg₂ List.cons rfl
          refine congrArg₂ List.cons (by linear_combination forsCur0 (C 4 (24 * s + tree.val)) j * htwo) ?_
          refine congrArg₂ List.cons (by linear_combination forsCur1 (C 4 (24 * s + tree.val)) j * htwo) ?_
          refine congrArg₂ List.cons (by linear_combination C 4 (24 * s + tree.val) (23 + 2 * j) * htwo) ?_
          exact congrArg₂ List.cons (by linear_combination C 4 (24 * s + tree.val) (24 + 2 * j) * htwo) rfl
        rw [hmsg] at hc
        have hh := kcall_oneBlock_h16 (by simp) (by decide) hc
        simp only [↓reduceIte, Nat.one_ne_zero] at hh
        exact congrArg digW hh
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbit ⊢
        dsimp only [Sphincs.Verification.tweakableHash, Sphincs.hashDomainFields, sphincsPK,
          sphincsForsOpening]
        rw [addressedHash_lanes haddr (nodePayload_digW _ _)]
        have hmsg : forsNodeMsg (C 4 z) j =
            ([(sphincsPP C s).1, (sphincsPP C s).2,
              be32UInt64 0 0, be64UInt64 (Sphincs.treeOfIndex 0 idx).val,
              be32UInt64 3 0 ^^^ be32UInt64 (Sphincs.leafOfIndex 0 idx).val 1,
              be32UInt64 (j + 1) 0 ^^^ be32UInt64 (Sphincs.forsTreeIndex tree (j + 1) (leaf.val / 2 ^ (j + 1))) 1,
              unw (forsCur0 (C 4 z) j), unw (forsCur1 (C 4 z) j),
              unw (C 4 z (23 + 2 * j)), unw (C 4 z (24 + 2 * j))]).map word := by
          dsimp only [z] at hbit ha1' ha2' hnw ⊢
          simp only [forsNodeMsg, hbit, zero_mul, add_zero, List.map_cons, List.map_nil, hpp0, hpp1,
            ha1', ha2', hnw, sphincsPP, be32UInt64_zero, word_zero, word_unw]
        rw [hmsg] at hc
        have hh := kcall_oneBlock_h16 (by simp) (by decide) hc
        simp only [↓reduceIte, Nat.one_ne_zero] at hh
        exact congrArg digW hh
  have h10 := hfold 10 le_rfl
  dsimp only [Sphincs.Verification.forsTreeRecover, id_bind]
  exact h10

private def forsKeyWords (C : Nat → Nat → Nat → K) (s : Nat) (idx : Sphincs.Index) : List UInt64 :=
  [(sphincsPP C s).1, (sphincsPP C s).2, 0, be64UInt64 (Sphincs.treeOfIndex 0 idx).val,
   be32UInt64 4 0 ^^^ be32UInt64 (Sphincs.leafOfIndex 0 idx).val 1, 0] ++
  (List.ofFn fun tree : Fin 24 ↦ [unw (C 4 (24 * s + tree.val) 61), unw (C 4 (24 * s + tree.val) 62)]).flatten

private theorem forsKeyWords_length (C : Nat → Nat → Nat → K) (s : Nat) (idx : Sphincs.Index) :
    (forsKeyWords C s idx).length = 54 := by
  simp [forsKeyWords]

private theorem fors_key_sem (L : SphincsLinks C pi) {s : Nat} (hs : s < 4)
    {digest : Sphincs.MessageDigest}
    (hdb : ∀ p < 272, sigDigestBit (C 3 s) p = if decide (Sphincs.messageDigestBit digest p = 1) then 1 else 0)
    (hidx : ∀ t < 26, sigIndexBit (C 3 s) t = if (Sphincs.digestIndex digest).val.testBit t then 1 else 0) :
    let idx := Sphincs.digestIndex digest
    digW (unw (C 5 s 12), unw (C 5 s 13)) =
      Sphincs.Verification.forsRecover (m := Id) keccakF1600
        (sphincsPK C s).publicSeed idx (Sphincs.digestForsLeaves digest)
        (sphincsForsOpening C s) := by
  set idx := Sphincs.digestIndex digest
  set ws := forsKeyWords C s idx
  have hlen : ws.length = 54 := forsKeyWords_length C s idx
  have hmsg : ∀ b < 2, ∀ l < 34, C 2 (2 * s + b) l = word ((padWords ws).getD (34 * b + l) 0) := by
    intro b hb l hl
    have hz : 2 * s + b < 8 := by omega
    rw [getD_padWords, hlen]
    simp only [show 17 * (54 / 17 + 1) = 68 by decide, show 34 * b + l < 68 by omega, ↓reduceIte]
    by_cases hn6 : 34 * b + l < 6
    · have hb0 : b = 0 := by omega
      subst hb0
      obtain ⟨h0, h1, h3, h4⟩ := L.forsKeyHeader s hs
      have hc2 := (L.forsKeyRow (2 * s) (by omega)).header_const2 (by omega)
      have hc5 := (L.forsKeyRow (2 * s) (by omega)).header_const5 (by omega)
      have hl6 : l < 6 := by omega
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, show l ≠ 54 by omega,
        show l ≠ 67 by omega, ↓reduceIte, UInt64.xor_zero] at hc2 hc5 ⊢
      interval_cases l
      · rw [h0]; rfl
      · rw [h1]; rfl
      · rw [hc2]; rfl
      · rw [h3, show sigTreeLane (C 3 s) 0 = word (be64UInt64 (Sphincs.treeOfIndex 0 idx).val) from
          sigTreeLane_eq hidx 0]; rfl
      · rw [h4, show sigKeyPairLane (C 3 s) 0 = word (be32UInt64 (Sphincs.leafOfIndex 0 idx).val 1) from
          sigKeyPairLane_eq hidx 0, ← word_xor,
          show typeLane FORS_ROOTS = be32UInt64 4 0 from (be32UInt64_small_0 (by decide)).symm,
          UInt64.xor_comm]; rfl
      · rw [hc5]; rfl
    · by_cases hn54 : 34 * b + l < 54
      · have hk : l / 2 < 17 := by omega
        have hzb : (2 * s + b) % 2 = b := by omega
        have hzg : (2 * s + b) / 2 = s := by omega
        have hit : forsKeyItemAt ((2 * s + b) % 2) (l / 2) = some ((34 * b + l - 6) / 2) := by
          rw [hzb, forsKeyItemAt, ite_eq_left (by omega)]
          congr 1; omega
        obtain ⟨hA, hB⟩ := L.forsKeyItem _ hz _ hk _ hit
        rw [hzg] at hA hB
        have hitem : ws.getD (34 * b + l) 0 =
            if (34 * b + l) % 2 = 0 then unw (C 4 (24 * s + (34 * b + l - 6) / 2) 61)
            else unw (C 4 (24 * s + (34 * b + l - 6) / 2) 62) := by
          dsimp only [ws, forsKeyWords]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
            ← List.getD_eq_getElem?_getD]
          have h48 := pairs_getD (m := 24)
            (fun tree : Fin 24 ↦ (unw (C 4 (24 * s + tree.val) 61), unw (C 4 (24 * s + tree.val) 62)))
            (k := 34 * b + l - 6) (by omega)
          simp only [List.length_cons, List.length_nil] at h48 ⊢
          rw [h48, show (34 * b + l - 6) % 2 = (34 * b + l) % 2 by omega]
        rw [hitem, ite_eq_right (show 34 * b + l ≠ 54 by omega),
          ite_eq_right (show 34 * b + l ≠ 67 by omega), UInt64.xor_zero, UInt64.xor_zero]
        rcases Nat.mod_two_eq_zero_or_one l with hl2 | hl2
        · rw [ite_eq_left (by omega), word_unw]
          conv_lhs => rw [show l = 2 * (l / 2) by omega]
          exact hA
        · rw [ite_eq_right (by omega), word_unw]
          conv_lhs => rw [show l = 2 * (l / 2) + 1 by omega]
          exact hB
      · have hb1 : b = 1 := by omega
        subst hb1
        have hnone : ws.getD (34 * 1 + l) 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen]; omega)]; rfl
        rw [hnone, UInt64.zero_xor]
        rcases (show l = 20 ∨ (21 ≤ l ∧ l ≤ 32) ∨ l = 33 by omega) with rfl | ⟨hlo, hhi⟩ | rfl
        · rw [(L.forsKeyRow (2 * s + 1) hz).pad20 (by omega)]; rfl
        · rw [(L.forsKeyRow (2 * s + 1) hz).pad_mid (by omega) l hlo hhi,
            ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
        · rw [(L.forsKeyRow (2 * s + 1) hz).pad33 (by omega)]; rfl
  have hs0 : ∀ l < 25, C 2 (2 * s) (34 + l) = word (lane (spongeState ws 0) l) := by
    intro l hl
    rw [(L.forsKeyRow (2 * s) (by omega)).state_zero (by omega) l hl,
      show lane (spongeState ws 0) l = 0 by simp [spongeState, LeanVM.Semantics.Keccak.lane, hl],
      word_zero]
  have hm0 : ∀ l < 25, C 2 (2 * s) (59 + l) = word (lane (spongeState ws 1) l) := by
    refine kcall_absorb (blk := fun l ↦ (padWords ws).getD (17 * 0 + l) 0) ?_ (L.forsKeyA (2 * s) (by omega))
    intro l hl
    unfold absorbAt
    split_ifs with h17
    · have hm := hmsg 0 (by decide) l (by omega)
      rw [Nat.add_zero, Nat.mul_zero, Nat.zero_add] at hm
      rw [Nat.zero_add, hs0 l hl, hm, ← word_xor]
    · exact hs0 l hl
  have hs1 : ∀ l < 25, C 2 (2 * s + 1) (34 + l) = word (lane (spongeState ws 2) l) := by
    refine kcall_absorb (blk := fun l ↦ (padWords ws).getD (17 * 1 + l) 0) ?_ (L.forsKeyB s hs)
    intro l hl
    unfold absorbAt
    split_ifs with h17
    · have hm := hmsg 0 (by decide) (17 + l) (by omega)
      rw [Nat.add_zero, Nat.mul_zero, Nat.zero_add] at hm
      rw [hm0 l hl, hm, ← word_xor, show 17 * 1 + l = 17 + l by omega]
    · exact hm0 l hl
  have hm1 : ∀ l < 25, C 2 (2 * s + 1) (59 + l) = word (lane (spongeState ws 3) l) := by
    refine kcall_absorb (blk := fun l ↦ (padWords ws).getD (17 * 2 + l) 0) ?_ (L.forsKeyA (2 * s + 1) (by omega))
    intro l hl
    unfold absorbAt
    split_ifs with h17
    · rw [Nat.zero_add, hs1 l hl, hmsg 1 (by decide) l (by omega), ← word_xor,
        show 34 * 1 + l = 17 * 2 + l by omega]
    · exact hs1 l hl
  have hout : ∀ l < 2, (if l = 0 then C 5 s 12 else C 5 s 13) = word (lane (spongeState ws 4) l) := by
    refine kcall_absorb (blk := fun l ↦ (padWords ws).getD (17 * 3 + l) 0) ?_ (L.forsKeyOut s hs)
    intro l hl
    unfold absorbAt
    split_ifs with h17
    · rw [hm1 l hl, hmsg 1 (by decide) (17 + l) (by omega), ← word_xor,
        show 34 * 1 + (17 + l) = 17 * 3 + l by omega]
    · exact hm1 l hl
  have h54 : (unw (C 5 s 12), unw (C 5 s 13)) = h16 ws := by
    rw [h16, hlen, show 54 / 17 + 1 = 4 by decide]
    have h0 := hout 0 (by decide); have h1 := hout 1 (by decide)
    simp only [↓reduceIte, Nat.one_ne_zero] at h0 h1
    rw [h0, h1, unw_word, unw_word]
  simp only [Sphincs.Verification.forsRecover, id_bind, sequenceFin_id,
    Sphincs.Verification.forsPublicKey, Sphincs.Verification.tweakableHash, Sphincs.hashDomainFields]
  have hroots : (fun tree : Sphincs.ForsTreeIndex ↦
      Sphincs.Verification.forsTreeRecover (m := Id) keccakF1600
        (sphincsPK C s).publicSeed idx tree (Sphincs.digestForsLeaves digest tree)
        (sphincsForsOpening C s tree)) =
      fun tree : Sphincs.ForsTreeIndex ↦
        digW (unw (C 4 (24 * s + tree.val) 61), unw (C 4 (24 * s + tree.val) 62)) :=
    funext fun tree ↦ (fors_tree_sem L hs hdb hidx tree).symm
  rw [hroots]
  dsimp only [sphincsPK]
  have haddr := sphincs_address_toBytes 0 (Sphincs.treeOfIndex 0 idx).val .forsRoots
    (Sphincs.leafOfIndex 0 idx).val 0 0
  rw [be32UInt64_zero, be32UInt64_zero, UInt64.xor_zero] at haddr
  have hpay := digestsPayload_digW (n := Sphincs.forsTreeCount)
    (fun tree ↦ (unw (C 4 (24 * s + tree.val) 61), unw (C 4 (24 * s + tree.val) 62)))
  rw [addressedHash_lanes haddr hpay]
  exact congrArg digW h54

/-! ## 3. WOTS+C chains, target sum, and `WOTS_ENC` -/

private theorem sphincs_code_cases {r : Row} (h : SphincsChainsRow r) :
    (r 5 = 0 ∧ r 6 = 0 ∧ r 7 = 0) ∨ (r 5 = 0 ∧ r 6 = 0 ∧ r 7 = 1) ∨
    (r 5 = 0 ∧ r 6 = 1 ∧ r 7 = 1) ∨ (r 5 = 1 ∧ r 6 = 1 ∧ r 7 = 1) := by
  have c01 := h.code01; have c12 := h.code12
  rcases h.code_bool 0 (by decide) with h5 | h5 <;>
    rcases h.code_bool 1 (by decide) with h6 | h6 <;>
    rcases h.code_bool 2 (by decide) with h7 | h7 <;>
    simp only [Nat.add_zero, Nat.reduceAdd] at h5 h6 h7 <;> simp_all

private theorem sphincs_row_digit {r : Row} (h : SphincsChainsRow r) :
    gDigitK (r 5) (r 6) (r 7) = word 2 ^ (sphincsCodeDigit r).val ∧
    digitK (r 5) (r 6) (r 7) = word (sphincsCodeDigit r).val.toUInt64 ∧
    ∀ step < 3, (sphincsCodeDigit r).val ≤ step → r (5 + step) = 1 := by
  have two : (2 : K) = 0 := CharTwo.two_eq_zero
  have hx : (0 : K) ≠ 1 := zero_ne_one
  have g0 : word (gpowWord 0) = 1 := (word_gpow_nat 0 (by norm_num)).trans (pow_zero _)
  have g1 : word (gpowWord 1) = word 2 := (word_gpow_nat 1 (by norm_num)).trans (pow_one _)
  have g2 : word (gpowWord 2) = word 2 ^ 2 := word_gpow_nat 2 (by norm_num)
  have g3 : word (gpowWord 3) = word 2 ^ 3 := word_gpow_nat 3 (by norm_num)
  have w3 : word ((3 : Nat).toUInt64) = word 2 + 1 := by
    rw [show (3 : Nat).toUInt64 = 2 ^^^ 1 from rfl, word_xor, word_one]
  simp only [gDigitK, digitK, word_xor, g0, g1, g2, g3]
  rcases sphincs_code_cases h with ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩
  · have hd : (sphincsCodeDigit r).val = 3 := by simp [sphincsCodeDigit, h5, h6, h7, hx]
    rw [hd, w3, h5, h6, h7]
    exact ⟨by ring, by ring, fun st hst hds ↦ by omega⟩
  · have hd : (sphincsCodeDigit r).val = 2 := by simp [sphincsCodeDigit, h5, h6, h7, hx]
    rw [hd, show word ((2 : Nat).toUInt64) = word 2 from rfl, h5, h6, h7]
    refine ⟨by linear_combination word 2 ^ 3 * two, by linear_combination two, fun st hst hds ↦ ?_⟩
    obtain rfl : st = 2 := (by omega)
    exact h7
  · have hd : (sphincsCodeDigit r).val = 1 := by simp [sphincsCodeDigit, h5, h6, hx]
    rw [hd, show word ((1 : Nat).toUInt64) = 1 from rfl, h5, h6, h7]
    refine ⟨by linear_combination (word 2 ^ 3 + word 2 ^ 2) * two,
      by linear_combination (1 + word 2) * two, fun st hst hds ↦ ?_⟩
    rcases (by omega : st = 1 ∨ st = 2) with rfl | rfl
    exacts [h6, h7]
  · have hd : (sphincsCodeDigit r).val = 0 := by simp [sphincsCodeDigit, h5]
    rw [hd, show word ((0 : Nat).toUInt64) = 0 from rfl, h5, h6, h7]
    refine ⟨by linear_combination (word 2 ^ 3 + word 2 ^ 2 + word 2) * two,
      by linear_combination (2 + word 2) * two, fun st hst _ ↦ ?_⟩
    rcases (by omega : st = 0 ∨ st = 1 ∨ st = 2) with rfl | rfl | rfl
    exacts [h5, h6, h7]

private theorem sphincs_accLowK_lo (z : Nat) (r : Row) (h : z % 64 < 32) :
    sphincsAccLowK z r = r 17 := by
  have two : (2 : K) = 0 := CharTwo.two_eq_zero
  rw [sphincsAccLowK, ind, ite_eq_left h, ind, ite_eq_right (by omega)]
  linear_combination (r 17 * word (4 ^^^ 1)) * two

private theorem sphincs_accLowK_hi (z : Nat) (r : Row) (h : 32 ≤ z % 64) :
    sphincsAccLowK z r = r 17 * word 2 ^ 2 + digitK (r 5) (r 6) (r 7) := by
  have two : (2 : K) = 0 := CharTwo.two_eq_zero
  rw [sphincsAccLowK, ind, ite_eq_right (by omega), ind, ite_eq_left (by omega), word_four_xor_one]
  linear_combination r 17 * two

private theorem sphincs_accHighK_lo (z : Nat) (r : Row) (h : z % 64 < 32) :
    sphincsAccHighK z r = r 18 * word 2 ^ 2 + digitK (r 5) (r 6) (r 7) := by
  have two : (2 : K) = 0 := CharTwo.two_eq_zero
  rw [sphincsAccHighK, ind, ite_eq_left h, word_four_xor_one]
  linear_combination r 18 * two

private theorem sphincs_accHighK_hi (z : Nat) (r : Row) (h : 32 ≤ z % 64) :
    sphincsAccHighK z r = r 18 := by
  rw [sphincsAccHighK, ind, ite_eq_right (by omega)]
  ring

private def sdig (C : Nat → Nat → Nat → K) (g k : Nat) : Nat :=
  (sphincsCodeDigit (C 0 (64 * g + k))).val

private structure SphincsChainInv (C : Nat → Nat → Nat → K) (l s k : Nat) : Prop where
  prod : C 0 (64 * (3 * s + l) + k) 16 = word 2 ^ ∑ m ∈ Finset.range k, sdig C (3 * s + l) m
  low : C 0 (64 * (3 * s + l) + k) 17 = word (baseNum (sdig C (3 * s + l)) 32 (k - 32)).toUInt64
  high : C 0 (64 * (3 * s + l) + k) 18 = word (baseNum (sdig C (3 * s + l)) 0 (min k 32)).toUInt64
  hdr0 : C 0 (64 * (3 * s + l) + k) 0 = C (5 + l) s 0
  hdr1 : C 0 (64 * (3 * s + l) + k) 1 = C (5 + l) s 1
  hdr2 : C 0 (64 * (3 * s + l) + k) 2 = word (l.toUInt64 <<< 24)
  hdr3 : C 0 (64 * (3 * s + l) + k) 3 = C (5 + l) s 2
  hdr4 : C 0 (64 * (3 * s + l) + k) 4 = C (5 + l) s 3 + word (typeLane WOTS_HASH)

private theorem sphincs_chain_inv (L : SphincsLinks C pi) {l s : Nat} (hl : l < 3) (hs : s < 4) :
    ∀ k ≤ 63, SphincsChainInv C l s k
  | 0, _ => by
    obtain ⟨h16, h17, h18, h0, h1, h2, h3, h4⟩ := L.chainStart l hl s hs
    exact ⟨by rw [Nat.add_zero, h16, Finset.sum_range_zero, pow_zero],
      by rw [Nat.add_zero, h17]; rfl,
      by rw [Nat.add_zero, h18]; rfl, h0, h1, h2, h3, h4⟩
  | k + 1, hk => by
    have I := sphincs_chain_inv L hl hs k (by omega)
    set g := 3 * s + l
    have hz : 64 * g + k < 768 := by omega
    obtain ⟨n16, n17, n18, n0, n1, n2, n3, n4⟩ := L.chainStep g (by omega) k (by omega)
    obtain ⟨hg, hD, -⟩ := sphincs_row_digit (L.chainsRow (64 * g + k) hz)
    have hdk : (sphincsCodeDigit (C 0 (64 * g + k))).val = sdig C g k := rfl
    rw [hdk] at hg hD
    have hlt_dig : ∀ m, sdig C g m < 4 := fun m ↦ (sphincsCodeDigit _).isLt
    have hb : ∀ lo n, n ≤ 31 → baseNum (sdig C g) lo n < 4 ^ 31 := fun lo n hn ↦
      lt_of_lt_of_le (baseNum_lt hlt_dig lo n) (Nat.pow_le_pow_right (by norm_num) hn)
    refine ⟨?_, ?_, ?_, n0.trans I.hdr0, n1.trans I.hdr1, n2.trans I.hdr2, n3.trans I.hdr3,
      n4.trans I.hdr4⟩
    · rw [← Nat.add_assoc, n16, I.prod, hg, Finset.sum_range_succ, pow_add]
    · rw [← Nat.add_assoc, n17]
      by_cases hk32 : k < 32
      · rw [sphincs_accLowK_lo _ _ (by omega), I.low, show k + 1 - 32 = k - 32 by omega]
      · rw [sphincs_accLowK_hi _ _ (by omega), I.low, hD, show k + 1 - 32 = k - 32 + 1 by omega,
          baseNum_succ, show 32 + (k - 32) = k by omega]
        exact word_horner (hb _ _ (by omega)) (hlt_dig k)
    · rw [← Nat.add_assoc, n18]
      by_cases hk32 : k < 32
      · rw [sphincs_accHighK_lo _ _ (by omega), I.high, hD,
          show min (k + 1) 32 = k + 1 by omega, show min k 32 = k by omega,
          baseNum_succ, Nat.zero_add]
        exact word_horner (hb _ _ (by omega)) (hlt_dig k)
      · rw [sphincs_accHighK_hi _ _ (by omega), I.high, show min (k + 1) 32 = min k 32 by omega]

private theorem chains_sem (L : SphincsLinks C pi) {s : Nat} (hs : s < 4)
    {idx : Sphincs.Index} (hidx : ∀ t < 26, sigIndexBit (C 3 s) t = if idx.val.testBit t then 1 else 0)
    (l : Sphincs.Layer) :
    let tree := Sphincs.treeOfIndex l idx
    let leaf := Sphincs.leafOfIndex l idx
    let msg := digW (unw (C (5 + l.val) s (4 + layerH l.val)), unw (C (5 + l.val) s (5 + layerH l.val)))
    let g := 3 * s + l.val
    ∃ enc : Sphincs.Encoding,
      Sphincs.Verification.encode (m := Id) keccakF1600 (sphincsPK C s).publicSeed l tree leaf
        msg (sphincsLayerSig C s l).counter = some enc ∧
      ∀ i : Sphincs.ChainIndex,
        Sphincs.Verification.recoverChain (m := Id) keccakF1600 (sphincsPK C s).publicSeed l tree leaf
          i (enc i) ((sphincsLayerSig C s l).chainValues i) =
          digW (unw (C 0 (64 * g + (i.val ^^^ 60)) 14), unw (C 0 (64 * g + (i.val ^^^ 60)) 15)) := by
  have hl : l.val < 3 := l.isLt
  set tree := Sphincs.treeOfIndex l idx
  set leaf := Sphincs.leafOfIndex l idx
  set g := 3 * s + l.val
  set h := layerH l.val
  obtain ⟨hpp0, hpp1, htr, hkp, -⟩ := L.layerKeyLink l.val hl s hs
  have htr' : C (5 + l.val) s 2 = word (be64UInt64 tree.val) := htr.trans (sigTreeLane_eq hidx l)
  have hkp' : C (5 + l.val) s 3 = word (be32UInt64 leaf.val 1) := hkp.trans (sigKeyPairLane_eq hidx l)
  -- Step A: `WOTS_ENC` digest
  let encWs : List UInt64 :=
    [(sphincsPP C s).1, (sphincsPP C s).2, be32UInt64 l.val 0, be64UInt64 tree.val,
     be32UInt64 7 0 ^^^ be32UInt64 leaf.val 1, 0,
     unw (C (5 + l.val) s (4 + h)), unw (C (5 + l.val) s (5 + h))]
  have hcw : layerCounterWord h (C (5 + l.val) s) = word (sphincsCounterWord C l.val s) :=
    spreadK_eq_packBits fun b hb ↦ kBool_spec ((L.layerRow l.val hl s hs).counter_bool b hb)
  have hencI : ∀ j < 25, layerEncLanes l.val h (C (5 + l.val) s) j = word (
      if j < encWs.length then encWs.getD j 0
      else if j = encWs.length then sphincsCounterWord C l.val s ^^^ ((1 : UInt64) <<< 32)
      else if j = 16 then PAD_LAST
      else 0) := by
    intro j hj
    have hlen : encWs.length = 8 := rfl
    rw [hlen]; unfold layerEncLanes
    interval_cases j
    · simp [encWs, hpp0, sphincsPP, word_unw]
    · simp [encWs, hpp1, sphincsPP, word_unw]
    · simp [encWs, be32UInt64_small_0 (show l.val < 256 by omega)]
    · simp [encWs, htr']
    · simp only [encWs, hkp', ← word_xor, show typeLane WOTS_ENC = be32UInt64 7 0 from
        (be32UInt64_small_0 (by decide)).symm, UInt64.xor_comm]; rfl
    · simp [encWs, word_zero]
    · simp [encWs, word_unw]
    · simp [encWs, word_unw]
    · simp [hcw, ← word_xor]
    all_goals simp [word_zero]
  have hencLen : encWs.length ≤ 15 := by show 8 ≤ 15; decide
  have henc0 := kcall_plus_u32 (ws := encWs) hencLen (sphincsCounterWord_lt C l.val s)
    hencI (L.encCall l.val hl s hs) 0 (by decide) (by decide)
  have henc1 := kcall_plus_u32 (ws := encWs) hencLen (sphincsCounterWord_lt C l.val s)
    hencI (L.encCall l.val hl s hs) 1 (by decide) (by decide)
  simp only [↓reduceIte, Nat.one_ne_zero] at henc0 henc1
  have hencDig : Sphincs.Verification.tweakableHash (m := Id) keccakF1600
      (sphincsPK C s).publicSeed (.encoding l tree leaf)
      (HashSig.littleEndianBytes 16 (digW (unw (C (5 + l.val) s (4 + h)), unw (C (5 + l.val) s (5 + h)))) ++
        Sphincs.bigEndianBytes 4 (sphincsLayerSig C s l).counter) =
      digW (unw (C (5 + l.val) s (38 + h)), unw (C (5 + l.val) s (39 + h))) := by
    have haddr := sphincs_address_toBytes l.val tree.val .wotsEncoding leaf.val 0 0
    rw [be32UInt64_zero, be32UInt64_zero, UInt64.xor_zero] at haddr
    have hin : Sphincs.addressedHashInput (sphincsPK C s).publicSeed
        (Sphincs.hashDomainFields (.encoding l tree leaf))
        (HashSig.littleEndianBytes 16 (digW (unw (C (5 + l.val) s (4 + h)), unw (C (5 + l.val) s (5 + h)))) ++
          Sphincs.bigEndianBytes 4 (sphincsLayerSig C s l).counter) =
        wordsBytes encWs ++ (wordBytes (sphincsCounterWord C l.val s)).take 4 := by
      simp only [Sphincs.addressedHashInput, HashSig.hasherInput, Sphincs.hashDomainFields,
        sphincsPK, sphincsLayerSig, littleEndianBytes_digW, haddr, bigEndianBytes_bswap32,
        encWs, Sphincs.AddressType.word, ← List.append_assoc, ← wordsBytes_append,
        List.cons_append, List.nil_append]
    show HashSig.truncateHash (HashSig.OverPermutation.keccakHash (m := Id) keccakF1600 _) = _
    rw [truncateHash_keccakHash, hin]
    change digW _ = digW (unw (C (5 + l.val) s (38 + layerH l.val)), unw (C (5 + l.val) s (39 + layerH l.val)))
    rw [henc0, henc1, unw_word, unw_word]
  -- Step B: End of 64-row chain group gives target sum = 128 and accumulators = encLo, encHi
  have I63 := sphincs_chain_inv L hl hs 63 le_rfl
  obtain ⟨hendP, hendLo, hendHi, -, -, -, -, -⟩ := L.chainEnd l.val hl s hs
  obtain ⟨hg63, hD63, -⟩ := sphincs_row_digit (L.chainsRow (64 * g + 63) (by omega))
  have hdk63 : (sphincsCodeDigit (C 0 (64 * g + 63))).val = sdig C g 63 := rfl
  rw [hdk63] at hg63 hD63
  have hlt_dig : ∀ m, sdig C g m < 4 := fun m ↦ (sphincsCodeDigit _).isLt
  have hsum64 : ∑ m ∈ Finset.range 64, sdig C g m = 128 := by
    have hp64 : word 2 ^ ∑ m ∈ Finset.range 64, sdig C g m = word 2 ^ 128 := by
      rw [Finset.sum_range_succ, pow_add, ← I63.prod, ← hg63, hendP]
      exact word_gpow_nat 128 (by norm_num)
    have hlt : ∑ m ∈ Finset.range 64, sdig C g m < 2 ^ 64 - 1 := by
      have : ∑ m ∈ Finset.range 64, sdig C g m ≤ ∑ _m ∈ Finset.range 64, 3 :=
        Finset.sum_le_sum fun m _ ↦ by have := hlt_dig m; omega
      simp at this; omega
    exact gpow_inj hlt (by norm_num) hp64
  have hlo64 : unw (C (5 + l.val) s (38 + h)) = (baseNum (sdig C g) 32 32).toUInt64 := by
    apply word_injective
    rw [word_unw, ← hendLo, sphincs_accLowK_hi _ _ (by omega), I63.low, hD63,
      show 63 - 32 = 31 by decide]
    conv_rhs => rw [show (32 : Nat) = 31 + 1 from rfl, baseNum_succ, show 32 + 31 = 63 by decide]
    exact word_horner (baseNum_lt hlt_dig 32 31) (hlt_dig 63)
  have hhi64 : unw (C (5 + l.val) s (39 + h)) = (baseNum (sdig C g) 0 32).toUInt64 := by
    apply word_injective
    rw [word_unw, ← hendHi, sphincs_accHighK_hi _ _ (by omega), I63.high]
    rfl
  have hlo_nat : (unw (C (5 + l.val) s (38 + h))).toNat =
      ∑ t ∈ Finset.range 32, sdig C g (63 - t) * 4 ^ t := by
    rw [hlo64, toNat_toUInt64_of_lt (lt_of_lt_of_le (baseNum_lt hlt_dig 32 32) (by norm_num))]
    exact Finset.sum_congr rfl fun t _ ↦ by congr 2
  have hhi_nat : (unw (C (5 + l.val) s (39 + h))).toNat =
      ∑ t ∈ Finset.range 32, sdig C g (31 - t) * 4 ^ t := by
    rw [hhi64, toNat_toUInt64_of_lt (lt_of_lt_of_le (baseNum_lt hlt_dig 0 32) (by norm_num))]
    exact Finset.sum_congr rfl fun t _ ↦ by congr 2
  set enc := Sphincs.TargetSum.base2bDigits (digW (unw (C (5 + l.val) s (38 + h)), unw (C (5 + l.val) s (39 + h))))
  have henc_val : ∀ i : Sphincs.ChainIndex, (enc i).val = sdig C g (i.val ^^^ 60) :=
    base2bDigits_of_acc (fun k _ ↦ hlt_dig k) hlo_nat hhi_nat
  have hvalid : Sphincs.TargetSum.Valid enc := by
    rw [Sphincs.TargetSum.Valid, HashSig.digitSum, show Sphincs.targetSum = 128 from rfl]
    have hbij : ∑ i : Sphincs.ChainIndex, (enc i).val = ∑ m ∈ Finset.range 64, sdig C g m := by
      have h1 : ∑ i : Sphincs.ChainIndex, (enc i).val = ∑ i : Fin 64, sdig C g (i.val ^^^ 60) :=
        Finset.sum_congr rfl fun i _ ↦ henc_val i
      rw [h1, ← Fin.sum_univ_eq_sum_range]
      refine Fintype.sum_equiv
        { toFun := fun i : Fin 64 ↦ ⟨i.val ^^^ 60, by have := i.isLt; exact Nat.xor_lt_two_pow (n := 6) this (by decide)⟩
          invFun := fun i : Fin 64 ↦ ⟨i.val ^^^ 60, by have := i.isLt; exact Nat.xor_lt_two_pow (n := 6) this (by decide)⟩
          left_inv := fun i ↦ Fin.ext (by simp)
          right_inv := fun i ↦ Fin.ext (by simp) } _ _ (fun _ ↦ rfl)
    rw [hbij, hsum64]
  refine ⟨enc, ?_, ?_⟩
  · simp only [Sphincs.Verification.encode, id_bind, id_pure, hencDig, Sphincs.TargetSum.decodeDigest]
    exact ite_eq_left hvalid
  -- Step C: Walk each chain `i` from `enc i` to 3
  · intro i
    set k := i.val ^^^ 60
    have hk64 : k < 64 := Nat.xor_lt_two_pow (n := 6) i.isLt (by decide)
    have hkx : k ^^^ 60 = i.val := by simp [k]
    have Ik := sphincs_chain_inv L hl hs k (by omega)
    obtain ⟨-, -, hsteps⟩ := sphincs_row_digit (L.chainsRow (64 * g + k) (by omega))
    have hwalk : ∀ n st, (sphincsCodeDigit (C 0 (64 * g + k))).val ≤ st → st + n ≤ 3 →
        Sphincs.Verification.chainWalk (m := Id) keccakF1600 (sphincsPK C s).publicSeed l tree leaf
          i st n (digW (sphincsChainVal C g k st)) = digW (sphincsChainVal C g k (st + n)) := by
      intro n
      induction n with
      | zero => intro _ _ _; rfl
      | succ n ih =>
        intro st hst hn
        have hlt3 : st + n < HashSig.chainLength - 1 := by change st + n < 3; omega
        rw [Sphincs.Verification.chainWalk, walkChain_succ_id, dite_eq_left hlt3]
        change Sphincs.Verification.tweakableHash (m := Id) keccakF1600 (sphincsPK C s).publicSeed
            (.chain l tree leaf i ⟨st + n, hlt3⟩)
            (HashSig.littleEndianBytes 16 (Sphincs.Verification.chainWalk (m := Id) keccakF1600
              (sphincsPK C s).publicSeed l tree leaf i st n (digW (sphincsChainVal C g k st)))) = _
        rw [ih st hst (by omega)]
        have haddr := sphincs_address_toBytes l.val tree.val .wotsHash leaf.val i.val (st + n)
        dsimp only [Sphincs.Verification.tweakableHash, Sphincs.hashDomainFields, sphincsPK]
        rw [addressedHash_lanes haddr (littleEndianBytes_digW _)]
        have hcc := L.chainCall (64 * g + k) (by omega) (st + n) (by omega) (hsteps (st + n) (by omega) (by omega))
        have hmsg : sphincsChainMsg (C 0 (64 * g + k)) (64 * g + k) (st + n) =
            ([(sphincsPP C s).1, (sphincsPP C s).2, be32UInt64 l.val 0, be64UInt64 tree.val,
              be32UInt64 0 0 ^^^ be32UInt64 leaf.val 1,
              be32UInt64 i.val 0 ^^^ be32UInt64 (st + n) 1,
              (sphincsChainVal C g k (st + n)).1, (sphincsChainVal C g k (st + n)).2]).map word := by
          have hi64 : i.val < 64 := i.isLt
          simp only [g, sphincsChainMsg, show (64 * (3 * s + l.val) + k) % 64 = k by omega, hkx,
            List.map_cons, List.map_nil, Ik.hdr0, Ik.hdr1, Ik.hdr2, Ik.hdr3, Ik.hdr4,
            hpp0, hpp1, htr', hkp', sphincsPP, sphincsChainVal,
            be32UInt64_small_0 (show l.val < 256 by omega),
            be32UInt64_small_0 (show i.val < 256 by omega),
            be32UInt64_small_1 (show st + n < 256 by omega),
            show typeLane WOTS_HASH = be32UInt64 0 0 from (be32UInt64_small_0 (by decide)).symm,
            ← word_xor, word_unw, UInt64.xor_comm]
        rw [hmsg] at hcc
        have hh := kcall_oneBlock_h16 (by simp) (by decide) hcc
        simp only [↓reduceIte, Nat.one_ne_zero] at hh
        rw [show st + (n + 1) = (st + n) + 1 by omega]
        exact congrArg digW hh.symm
    have henc_lt : (enc i).val < 4 := (enc i).isLt
    have hrec := hwalk (3 - (enc i).val) (enc i).val (by rw [henc_val i]; rfl) (by omega)
    rw [show (enc i).val + (3 - (enc i).val) = 3 by omega] at hrec
    have hstart : (sphincsLayerSig C s l).chainValues i = digW (sphincsChainVal C g k (enc i).val) := by
      simp only [sphincsLayerSig, henc_val i]; rfl
    rw [Sphincs.Verification.recoverChain, hstart, show HashSig.chainLength - 1 = 3 from rfl, hrec]
    rfl

/-! ## 4. Leaf sponge (`sphincs leaf`) → `otsLeaf` -/

private def sphincsLeafWords (C : Nat → Nat → Nat → K) (s : Nat) (idx : Sphincs.Index)
    (l : Sphincs.Layer) : List UInt64 :=
  [(sphincsPP C s).1, (sphincsPP C s).2, be32UInt64 l.val 0,
   be64UInt64 (Sphincs.treeOfIndex l idx).val,
   be32UInt64 1 0 ^^^ be32UInt64 (Sphincs.leafOfIndex l idx).val 1, 0] ++
  (List.ofFn fun i : Fin 64 ↦
    [unw (C 0 (64 * (3 * s + l.val) + (i.val ^^^ 60)) 14),
     unw (C 0 (64 * (3 * s + l.val) + (i.val ^^^ 60)) 15)]).flatten

private theorem sphincsLeafWords_length (C : Nat → Nat → Nat → K) (s : Nat) (idx : Sphincs.Index)
    (l : Sphincs.Layer) : (sphincsLeafWords C s idx l).length = 134 := by
  simp [sphincsLeafWords]

private theorem leaf_sem (L : SphincsLinks C pi) {s : Nat} (hs : s < 4)
    {idx : Sphincs.Index} (hidx : ∀ t < 26, sigIndexBit (C 3 s) t = if idx.val.testBit t then 1 else 0)
    (l : Sphincs.Layer) :
    let tree := Sphincs.treeOfIndex l idx
    let leaf := Sphincs.leafOfIndex l idx
    let msg := digW (unw (C (5 + l.val) s (4 + layerH l.val)), unw (C (5 + l.val) s (5 + layerH l.val)))
    Sphincs.Verification.otsLeaf (m := Id) keccakF1600 (sphincsPK C s).publicSeed l tree leaf
      msg (sphincsLayerSig C s l).counter (sphincsLayerSig C s l).chainValues =
      some (digW (unw (C (5 + l.val) s (40 + layerH l.val)), unw (C (5 + l.val) s (41 + layerH l.val)))) := by
  have hl : l.val < 3 := l.isLt
  set tree := Sphincs.treeOfIndex l idx
  set leaf := Sphincs.leafOfIndex l idx
  set g := 3 * s + l.val
  set h := layerH l.val
  set ws := sphincsLeafWords C s idx l
  have hlen : ws.length = 134 := sphincsLeafWords_length C s idx l
  obtain ⟨hpp0, hpp1, htr, hkp, -⟩ := L.layerKeyLink l.val hl s hs
  have htr' : C (5 + l.val) s 2 = word (be64UInt64 tree.val) := htr.trans (sigTreeLane_eq hidx l)
  have hkp' : C (5 + l.val) s 3 = word (be32UInt64 leaf.val 1) := hkp.trans (sigKeyPairLane_eq hidx l)
  have hmsg : ∀ b < 4, ∀ col < 34, C 1 (4 * g + b) col = word ((padWords ws).getD (34 * b + col) 0) := by
    intro b hb col hcol
    have hz : 4 * g + b < 48 := by omega
    rw [getD_padWords, hlen]
    simp only [show 17 * (134 / 17 + 1) = 136 by decide, show 34 * b + col < 136 by omega, ↓reduceIte]
    by_cases hn6 : 34 * b + col < 6
    · have hb0 : b = 0 := by omega
      subst hb0
      obtain ⟨h0, h1, h2, h3, h4⟩ := L.leafHeader l.val hl s hs
      have hc5 := (L.leafRow (4 * g) (by omega)).header_const (by omega)
      have hcol6 : col < 6 := by omega
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, show col ≠ 134 by omega,
        show col ≠ 135 by omega, ↓reduceIte, UInt64.xor_zero] at hc5 ⊢
      interval_cases col
      · rw [h0, hpp0]; rfl
      · rw [h1, hpp1]; rfl
      · rw [h2, ← be32UInt64_small_0 (show l.val < 256 by omega)]; rfl
      · rw [h3, htr']; rfl
      · rw [h4, hkp', ← word_xor,
          show typeLane WOTS_PK = be32UInt64 1 0 from (be32UInt64_small_0 (by decide)).symm,
          UInt64.xor_comm]; rfl
      · rw [hc5]; rfl
    · by_cases hn134 : 34 * b + col < 134
      · have hk : col / 2 < 17 := by omega
        have hzb : (4 * g + b) % 4 = b := by omega
        have hzg : (4 * g + b) / 4 = g := by omega
        have hit : leafItemAt ((4 * g + b) % 4) (col / 2) = some ((34 * b + col - 6) / 2) := by
          rw [hzb, leafItemAt, ite_eq_left (by omega)]
          congr 1; omega
        obtain ⟨hA, hB⟩ := L.leafItem _ hz _ hk _ hit
        rw [hzg] at hA hB
        have hitem : ws.getD (34 * b + col) 0 =
            if (34 * b + col) % 2 = 0 then
              unw (C 0 (64 * g + ((34 * b + col - 6) / 2 ^^^ 60)) 14)
            else unw (C 0 (64 * g + ((34 * b + col - 6) / 2 ^^^ 60)) 15) := by
          dsimp only [ws, sphincsLeafWords]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
            ← List.getD_eq_getElem?_getD]
          have h128 := pairs_getD (m := 64)
            (fun i : Fin 64 ↦ (unw (C 0 (64 * g + (i.val ^^^ 60)) 14),
                               unw (C 0 (64 * g + (i.val ^^^ 60)) 15)))
            (k := 34 * b + col - 6) (by omega)
          simp only [List.length_cons, List.length_nil] at h128 ⊢
          rw [h128, show (34 * b + col - 6) % 2 = (34 * b + col) % 2 by omega]
        rw [hitem, ite_eq_right (show 34 * b + col ≠ 134 by omega),
          ite_eq_right (show 34 * b + col ≠ 135 by omega), UInt64.xor_zero, UInt64.xor_zero]
        rcases Nat.mod_two_eq_zero_or_one col with hc2 | hc2
        · rw [ite_eq_left (by omega), word_unw]
          conv_lhs => rw [show col = 2 * (col / 2) by omega]
          exact hA
        · rw [ite_eq_right (by omega), word_unw]
          conv_lhs => rw [show col = 2 * (col / 2) + 1 by omega]
          exact hB
      · have hb3 : b = 3 := by omega
        subst hb3
        have hnone : ws.getD (34 * 3 + col) 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen]; omega)]; rfl
        rw [hnone, UInt64.zero_xor]
        rcases (show col = 32 ∨ col = 33 by omega) with rfl | rfl
        · rw [(L.leafRow (4 * g + 3) hz).pad32 (by omega)]; rfl
        · rw [(L.leafRow (4 * g + 3) hz).pad33 (by omega)]; rfl
  have hsponge : ∀ b < 4,
      (∀ j < 25, C 1 (4 * g + b) (34 + j) = word (lane (spongeState ws (2 * b)) j)) ∧
      (∀ j < 25, C 1 (4 * g + b) (59 + j) = word (lane (spongeState ws (2 * b + 1)) j)) := by
    have hmid : ∀ b < 4,
        (∀ j < 25, C 1 (4 * g + b) (34 + j) = word (lane (spongeState ws (2 * b)) j)) →
        ∀ j < 25, C 1 (4 * g + b) (59 + j) = word (lane (spongeState ws (2 * b + 1)) j) := by
      intro b hb hst
      refine kcall_absorb (blk := fun j ↦ (padWords ws).getD (17 * (2 * b) + j) 0) ?_
        (L.leafA (4 * g + b) (by omega))
      intro j hj
      unfold absorbAt
      split_ifs with h17
      · rw [Nat.zero_add, hst j hj, hmsg b hb j (by omega), ← word_xor, show 17 * (2 * b) + j = 34 * b + j by ring]
      · exact hst j hj
    intro b hb
    induction b with
    | zero =>
      have hst : ∀ j < 25, C 1 (4 * g + 0) (34 + j) = word (lane (spongeState ws 0) j) := by
        intro j hj
        rw [(L.leafRow (4 * g + 0) (by omega)).state_zero (by omega) j hj,
          show lane (spongeState ws 0) j = 0 by simp [spongeState, LeanVM.Semantics.Keccak.lane, hj],
          word_zero]
      exact ⟨hst, hmid 0 hb hst⟩
    | succ b ih =>
      have hst : ∀ j < 25, C 1 (4 * g + (b + 1)) (34 + j) = word (lane (spongeState ws (2 * (b + 1))) j) := by
        rw [show 2 * (b + 1) = (2 * b + 1) + 1 by ring]
        refine kcall_absorb (blk := fun j ↦ (padWords ws).getD (17 * (2 * b + 1) + j) 0) ?_
          (L.leafB g (by omega) b (by omega))
        intro j hj
        unfold absorbAt
        split_ifs with h17
        · rw [(ih (by omega)).2 j hj, hmsg b (by omega) (17 + j) (by omega), ← word_xor,
            show 17 * (2 * b + 1) + j = 34 * b + (17 + j) by ring]
        · exact (ih (by omega)).2 j hj
      exact ⟨hst, hmid (b + 1) hb hst⟩
  have hout : ∀ k < 2,
      (if k = 0 then C (5 + l.val) s (40 + h) else C (5 + l.val) s (41 + h)) =
        word (lane (spongeState ws 8) k) := by
    refine kcall_absorb (blk := fun j ↦ (padWords ws).getD (17 * 7 + j) 0) ?_ (L.leafOut l.val hl s hs)
    intro j hj
    unfold absorbAt
    split_ifs with h17
    · rw [(hsponge 3 (by decide)).2 j hj, hmsg 3 (by decide) (17 + j) (by omega), ← word_xor,
        show 34 * 3 + (17 + j) = 17 * 7 + j by omega]
    · exact (hsponge 3 (by decide)).2 j hj
  have hleafH : (unw (C (5 + l.val) s (40 + h)), unw (C (5 + l.val) s (41 + h))) = h16 ws := by
    rw [h16, hlen, show 134 / 17 + 1 = 8 by decide]
    have h0 := hout 0 (by decide); have h1 := hout 1 (by decide)
    simp only [↓reduceIte, Nat.one_ne_zero] at h0 h1
    rw [h0, h1, unw_word, unw_word]
  obtain ⟨enc, henc, hrec⟩ := chains_sem L hs hidx l
  unfold Sphincs.Verification.otsLeaf
  simp only [id_bind]
  rw [henc]
  simp only [id_pure, sequenceFin_id,
    Sphincs.Verification.leafHash, Sphincs.Verification.tweakableHash, Sphincs.hashDomainFields]
  have hends : (fun i : Sphincs.ChainIndex ↦
      Sphincs.Verification.recoverChain (m := Id) keccakF1600 (sphincsPK C s).publicSeed l tree leaf
        i (enc i) ((sphincsLayerSig C s l).chainValues i)) =
      fun i : Sphincs.ChainIndex ↦
        digW (unw (C 0 (64 * g + (i.val ^^^ 60)) 14), unw (C 0 (64 * g + (i.val ^^^ 60)) 15)) :=
    funext hrec
  rw [hends]
  dsimp only [sphincsPK]
  have haddr := sphincs_address_toBytes l.val tree.val .wotsPublicKey leaf.val 0 0
  rw [be32UInt64_zero, be32UInt64_zero, UInt64.xor_zero] at haddr
  have hpay := digestsPayload_digW (n := Sphincs.chainCount)
    (fun i ↦ (unw (C 0 (64 * g + (i.val ^^^ 60)) 14), unw (C 0 (64 * g + (i.val ^^^ 60)) 15)))
  rw [addressedHash_lanes haddr hpay]
  exact congrArg (some ∘ digW) hleafH.symm

/-! ## 5. Layer Merkle path climb & full `Sphincs.verifyWithKeccak` -/

private theorem layer_path_sem (L : SphincsLinks C pi) {s : Nat} (hs : s < 4)
    {idx : Sphincs.Index} (hidx : ∀ t < 26, sigIndexBit (C 3 s) t = if idx.val.testBit t then 1 else 0)
    (l : Sphincs.Layer) :
    let tree := Sphincs.treeOfIndex l idx
    let leaf := Sphincs.leafOfIndex l idx
    let h := layerH l.val
    Sphincs.Verification.treeFold (m := Id) keccakF1600 (sphincsPK C s).publicSeed l tree leaf
      (Sphincs.Verification.layerPath (sphincsSig C s) l) (Sphincs.layerHeight l)
      (digW (unw (C (5 + l.val) s (40 + h)), unw (C (5 + l.val) s (41 + h)))) =
      digW (unw (layerCur0 h (C (5 + l.val) s) h), unw (layerCur1 h (C (5 + l.val) s) h)) := by
  have hl : l.val < 3 := l.isLt
  have hH : Sphincs.layerHeight l = layerH l.val := by fin_cases l <;> rfl
  have hlow : layerLow l.val = Sphincs.bitsBelowLayer l := by fin_cases l <;> rfl
  have hHle : layerH l.val ≤ 10 := by fin_cases l <;> decide
  set tree := Sphincs.treeOfIndex l idx
  set leaf := Sphincs.leafOfIndex l idx
  set h := layerH l.val
  obtain ⟨hpp0, hpp1, htr, -, hlbits⟩ := L.layerKeyLink l.val hl s hs
  have htr' : C (5 + l.val) s 2 = word (be64UInt64 tree.val) := htr.trans (sigTreeLane_eq hidx l)
  have hleafLt : leaf.val < 2 ^ h := by
    rw [← hH]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hbits : ∀ b < h, C (5 + l.val) s (4 + b) = if leaf.val.testBit b then 1 else 0 := by
    intro b hb
    rw [hlbits b hb, hidx (layerLow l.val + b) (by fin_cases l <;> simp [layerLow, layerH, h] at hb ⊢ <;> omega)]
    have htb : leaf.val.testBit b = idx.val.testBit (layerLow l.val + b) := by
      dsimp only [leaf, Sphincs.leafOfIndex]
      rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and,
        Nat.testBit_div_two_pow, ← hlow, Nat.add_comm]
    simp only [htb]
  rw [hH]
  have hfold : ∀ j ≤ h,
      Sphincs.Verification.treeFold (m := Id) keccakF1600 (sphincsPK C s).publicSeed l tree leaf
        (Sphincs.Verification.layerPath (sphincsSig C s) l) j
        (digW (unw (C (5 + l.val) s (40 + h)), unw (C (5 + l.val) s (41 + h)))) =
        digW (unw (layerCur0 h (C (5 + l.val) s) j), unw (layerCur1 h (C (5 + l.val) s) j)) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hjh : j < h := by omega
      have hih := ih (by omega)
      rw [Sphincs.Verification.treeFold, foldPath_succ_id]
      change Sphincs.Verification.tweakableHash (m := Id) keccakF1600 (sphincsPK C s).publicSeed
          (.node l tree (j + 1) (leaf.val / 2 ^ (j + 1)))
          (if leaf.val.testBit j then
            HashSig.OverPermutation.nodePayload (Sphincs.Verification.layerPath (sphincsSig C s) l j)
              (Sphincs.Verification.treeFold (m := Id) keccakF1600 (sphincsPK C s).publicSeed l tree leaf
                (Sphincs.Verification.layerPath (sphincsSig C s) l) j
                (digW (unw (C (5 + l.val) s (40 + h)), unw (C (5 + l.val) s (41 + h)))))
          else
            HashSig.OverPermutation.nodePayload
              (Sphincs.Verification.treeFold (m := Id) keccakF1600 (sphincsPK C s).publicSeed l tree leaf
                (Sphincs.Verification.layerPath (sphincsSig C s) l) j
                (digW (unw (C (5 + l.val) s (40 + h)), unw (C (5 + l.val) s (41 + h)))))
              (Sphincs.Verification.layerPath (sphincsSig C s) l j)) = _
      rw [hih]
      have hlp : Sphincs.Verification.layerPath (sphincsSig C s) l j =
          digW (unw (C (5 + l.val) s (42 + h + 2 * j)), unw (C (5 + l.val) s (43 + h + 2 * j))) := by
        simp only [Sphincs.Verification.layerPath, dite_eq_left (show j < Sphincs.layerHeight l by omega),
          sphincsSig, sphincsLayerSig]
        rfl
      rw [hlp]
      have haddr := sphincs_address_toBytes l.val tree.val .tree 0 (j + 1) (leaf.val / 2 ^ (j + 1))
      rw [be32UInt64_zero, UInt64.xor_zero] at haddr
      have hnw := layerNodeWord_eq hHle hleafLt hbits hjh
      have hc := L.layerPathCall l.val hl s hs j hjh
      have hbit := hbits j hjh
      have htwo : (2 : K) = 0 := CharTwo.two_eq_zero
      by_cases hb : leaf.val.testBit j
      · simp only [hb, ↓reduceIte] at hbit ⊢
        dsimp only [Sphincs.Verification.tweakableHash, Sphincs.hashDomainFields, sphincsPK]
        rw [addressedHash_lanes haddr (nodePayload_digW _ _)]
        have hmsg : layerNodeMsg l.val h (C (5 + l.val) s) j =
            ([(sphincsPP C s).1, (sphincsPP C s).2, be32UInt64 l.val 0, be64UInt64 tree.val,
              be32UInt64 2 0, be32UInt64 (j + 1) 0 ^^^ be32UInt64 (leaf.val / 2 ^ (j + 1)) 1,
              unw (C (5 + l.val) s (42 + h + 2 * j)), unw (C (5 + l.val) s (43 + h + 2 * j)),
              unw (layerCur0 h (C (5 + l.val) s) j), unw (layerCur1 h (C (5 + l.val) s) j)]).map word := by
          simp only [layerNodeMsg, hbit, one_mul, List.map_cons, List.map_nil, hpp0, hpp1,
            htr', hnw, sphincsPP, be32UInt64_small_0 (show l.val < 256 by omega),
            show typeLane TREE = be32UInt64 2 0 from (be32UInt64_small_0 (by decide)).symm, word_unw]
          repeat apply congrArg₂ List.cons rfl
          refine congrArg₂ List.cons (by linear_combination layerCur0 h (C (5 + l.val) s) j * htwo) ?_
          refine congrArg₂ List.cons (by linear_combination layerCur1 h (C (5 + l.val) s) j * htwo) ?_
          refine congrArg₂ List.cons (by linear_combination C (5 + l.val) s (42 + h + 2 * j) * htwo) ?_
          exact congrArg₂ List.cons (by linear_combination C (5 + l.val) s (43 + h + 2 * j) * htwo) rfl
        rw [hmsg] at hc
        have hh := kcall_oneBlock_h16 (by simp) (by decide) hc
        simp only [↓reduceIte, Nat.one_ne_zero] at hh
        exact congrArg digW hh.symm
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbit ⊢
        dsimp only [Sphincs.Verification.tweakableHash, Sphincs.hashDomainFields, sphincsPK]
        rw [addressedHash_lanes haddr (nodePayload_digW _ _)]
        have hmsg : layerNodeMsg l.val h (C (5 + l.val) s) j =
            ([(sphincsPP C s).1, (sphincsPP C s).2, be32UInt64 l.val 0, be64UInt64 tree.val,
              be32UInt64 2 0, be32UInt64 (j + 1) 0 ^^^ be32UInt64 (leaf.val / 2 ^ (j + 1)) 1,
              unw (layerCur0 h (C (5 + l.val) s) j), unw (layerCur1 h (C (5 + l.val) s) j),
              unw (C (5 + l.val) s (42 + h + 2 * j)), unw (C (5 + l.val) s (43 + h + 2 * j))]).map word := by
          simp only [layerNodeMsg, hbit, zero_mul, add_zero, List.map_cons, List.map_nil, hpp0, hpp1,
            htr', hnw, sphincsPP, be32UInt64_small_0 (show l.val < 256 by omega),
            show typeLane TREE = be32UInt64 2 0 from (be32UInt64_small_0 (by decide)).symm, word_unw]
        rw [hmsg] at hc
        have hh := kcall_oneBlock_h16 (by simp) (by decide) hc
        simp only [↓reduceIte, Nat.one_ne_zero] at hh
        exact congrArg digW hh.symm
  exact hfold h le_rfl

private theorem sig_verifies (L : SphincsLinks C pi) {s : Nat} (hs : s < 4) :
    Sphincs.verifyWithKeccak (sphincsPK C s) (sphincsMsg C s) (sphincsSig C s) = true := by
  obtain ⟨hdb, hidx⟩ := hmsg_sem L hs
  set digest := Sphincs.Verification.messageDigest (m := Id) keccakF1600
    (sphincsPK C s) (digW (sphincsRand C s)) (sphincsMsg C s)
  set idx := Sphincs.digestIndex digest
  have hfk := fors_key_sem L hs hdb hidx
  have ho0 := leaf_sem L hs hidx ⟨0, by decide⟩
  have ho1 := leaf_sem L hs hidx ⟨1, by decide⟩
  have ho2 := leaf_sem L hs hidx ⟨2, by decide⟩
  have hp0 := layer_path_sem L hs hidx ⟨0, by decide⟩
  have hp1 := layer_path_sem L hs hidx ⟨1, by decide⟩
  have hp2 := layer_path_sem L hs hidx ⟨2, by decide⟩
  obtain ⟨hm10, hm11⟩ := L.layerMsgLink 1 (by decide) (by decide) s hs
  obtain ⟨hm20, hm21⟩ := L.layerMsgLink 2 (by decide) (by decide) s hs
  obtain ⟨hf0, hf1⟩ := L.finalLink s hs
  simp only [layerH, Nat.reduceAdd, Nat.reduceSub] at ho0 ho1 ho2 hp0 hp1 hp2 hm10 hm11 hm20 hm21
  rw [hm10, hm11] at ho1
  rw [hm20, hm21] at ho2
  have hp2' : Sphincs.Verification.treeFold (m := Id) keccakF1600 (sphincsPK C s).publicSeed ⟨2, by decide⟩
      (Sphincs.treeOfIndex ⟨2, by decide⟩ idx) (Sphincs.leafOfIndex ⟨2, by decide⟩ idx)
      (Sphincs.Verification.layerPath (sphincsSig C s) ⟨2, by decide⟩) (Sphincs.layerHeight ⟨2, by decide⟩)
      (digW (unw (C 7 s 50), unw (C 7 s 51))) = (sphincsPK C s).root := by
    rw [hp2, ← hf0, ← hf1]; rfl
  have hvl := verifyLayers_three (sphincsPK C s).publicSeed idx (sphincsSig C s)
    (digW (unw (C 5 s 12), unw (C 5 s 13))) _ _ _ _ _ _ ho0 hp0 ho1 hp1 ho2 hp2'
  exact verify_of_parts (sphincsPK C s) (sphincsMsg C s) (sphincsSig C s) digest
    (digW (unw (C 5 s 12), unw (C 5 s 13))) rfl hfk.symm hvl

/-! ## 6. Claim list sponge and statement digest -/

private def sphincsClaimStream (C : Nat → Nat → Nat → K) : List UInt64 :=
  List.ofFn fun n : Fin 32 ↦
    if n.val < 17 then unw (C 8 0 n.val)
    else unw (C 8 1 (n.val - 17))

private theorem sphincsClaimStream_length (C : Nat → Nat → Nat → K) :
    (sphincsClaimStream C).length = 32 := List.length_ofFn

private theorem sphincsClaimBytes_lanes (s : Nat) :
    sphincsClaimBytes (sphincsPK C s, sphincsMsg C s) =
      wordsBytes [unw (C 3 s 0), unw (C 3 s 1), unw (C 3 s 2), unw (C 3 s 3),
                  unw (C 3 s 4), unw (C 3 s 5), unw (C 3 s 6), unw (C 3 s 7)] := by
  simp only [sphincsClaimBytes, Sphincs.PublicKey.toBytes, sphincsPK, sphincsPP, sphincsRoot,
    sphincsMsg, littleEndianBytes_digW, littleEndianBytes_msgW, ← wordsBytes_append,
    List.cons_append, List.nil_append]

private theorem sphincsClaimStream_bytes (L : SphincsLinks C pi) :
    wordsBytes (sphincsClaimStream C) =
      sphincsClaimListPreimage (List.ofFn fun s : Fin 4 ↦ (sphincsPK C s, sphincsMsg C s)) := by
  have hs : sphincsClaimStream C =
      (List.ofFn fun s : Fin 4 ↦ List.ofFn fun i : Fin 8 ↦ unw (C 3 s i)).flatten := by
    rw [sphincsClaimStream, List.ofFn_mul (m := 4) (n := 8)]
    congr 1
    refine List.ofFn_inj.mpr (funext fun s ↦ List.ofFn_inj.mpr (funext fun i ↦ ?_))
    have hsc := L.sigClaim s.val s.isLt i.val i.isLt
    dsimp only
    have hmul : s.val * 8 + i.val = 8 * s.val + i.val := by omega
    by_cases hs3 : s.val < 3
    · simp only [hs3, ↓reduceIte] at hsc
      rw [hsc]
      by_cases h17 : 8 * s.val + i.val < 17
      · rw [ite_eq_left (by omega), hmul]
      · rw [ite_eq_right (by omega), hmul]
        have hcw := L.claimWire (8 * s.val + i.val - 17) (by omega)
        rw [hcw, show 17 + (8 * s.val + i.val - 17) = 8 * s.val + i.val by omega]
    · have hs3' : s.val = 3 := by have := s.isLt; omega
      simp only [hs3, ↓reduceIte] at hsc
      rw [hsc, ite_eq_right (by omega), hmul, show 8 * s.val + i.val - 17 = 7 + i.val by omega]
  rw [hs, wordsBytes_flatten, sphincsClaimListPreimage, List.flatMap_def, List.flatMap_def,
    List.map_ofFn, List.map_ofFn]
  congr 2
  funext s
  simp only [Function.comp_apply, sphincsClaimBytes_lanes, List.ofFn_succ, List.ofFn_zero]
  rfl

private def sphincsStmtWords (S : Digest256) : List UInt64 :=
  LeanCircuitFormal.statementSeed.toList ++ (keccak256 []).toList ++ S.toList ++ [0, 0, 0, 0]

private theorem sphincsStatementDigest_eq (claims : List (Sphincs.PublicKey × HashSig.Message)) :
    sphincsStatementDigest claims =
      keccak256 (wordsBytes (sphincsStmtWords (keccak256 (sphincsClaimListPreimage claims)))) := by
  simp only [sphincsStatementDigest, sphincsStatementPreimage, statementPreimage, sphincsStmtWords,
    wordsBytes_append, digestBytes_eq]
  rfl

private theorem stmt_digest (L : SphincsLinks C pi) :
    pi = sphincsStatementDigest (List.ofFn fun s : Fin 4 ↦ (sphincsPK C s, sphincsMsg C s)) := by
  set cs := sphincsClaimStream C
  have hlen : cs.length = 32 := sphincsClaimStream_length C
  have hblk : ∀ b < 2, ∀ l < 17, word ((padWords cs).getD (17 * b + l) 0) = C 8 b l := by
    intro b hb l hl
    rw [getD_padWords, hlen]
    simp only [show 17 * (32 / 17 + 1) = 34 by decide, show 17 * b + l < 34 by omega, ↓reduceIte]
    by_cases h32 : 17 * b + l < 32
    · have hget : cs.getD (17 * b + l) 0 = unw (C 8 b l) := by
        dsimp only [cs, sphincsClaimStream]
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left h32, Option.getD_some]
        by_cases hb0 : b = 0
        · subst hb0; simp [hl]
        · have hb1 : b = 1 := by omega
          subst hb1; simp [show ¬ 17 * 1 + l < 17 by omega]
      rw [hget, ite_eq_right (by omega), ite_eq_right (by omega), UInt64.xor_zero, UInt64.xor_zero, word_unw]
    · have hb1 : b = 1 := by omega
      subst hb1
      have hnone : cs.getD (17 * 1 + l) 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen]; omega)]; rfl
      rw [hnone, UInt64.zero_xor]
      rcases (show l = 15 ∨ l = 16 by omega) with rfl | rfl
      · rw [(L.claimsRow 1 (by decide)).pad15 rfl]; rfl
      · rw [(L.claimsRow 1 (by decide)).pad16 rfl]; rfl
  have hs0 : ∀ l < 25, C 8 0 (24 + l) = word (lane (spongeState cs 0) l) := by
    intro l hl
    rw [(L.claimsRow 0 (by decide)).state_zero rfl l hl,
      show lane (spongeState cs 0) l = 0 by simp [spongeState, LeanVM.Semantics.Keccak.lane, hl],
      word_zero]
  have hs1 : ∀ l < 25, C 8 1 (24 + l) = word (lane (spongeState cs 1) l) := by
    refine kcall_absorb (blk := fun l ↦ (padWords cs).getD (17 * 0 + l) 0) ?_ L.claims0Call
    intro l hl
    unfold absorbAt
    split_ifs with h17
    · rw [Nat.zero_add, hs0 l hl, ← hblk 0 (by decide) l h17, ← word_xor, Nat.mul_zero, Nat.zero_add]
    · exact hs0 l hl
  have hD : ∀ l < 16, C 9 0 (16 + l) = word (lane (spongeState cs 2) l) := by
    refine kcall_absorb (blk := fun l ↦ (padWords cs).getD (17 * 1 + l) 0) ?_ L.claims1Call
    intro l hl
    unfold absorbAt
    split_ifs with h17
    · rw [Nat.zero_add, hs1 l hl, ← hblk 1 (by decide) l h17, ← word_xor]
    · exact hs1 l hl
  have hS : keccak256 (sphincsClaimListPreimage (List.ofFn fun s : Fin 4 ↦ (sphincsPK C s, sphincsMsg C s))) =
      digestOf (spongeState cs 2) := by
    rw [← sphincsClaimStream_bytes L, keccak256_wordsBytes, hlen]
  have hmsg : sphincsStmtMsg (C 9 0) = (sphincsStmtWords (digestOf (spongeState cs 2))).map word := by
    have h0 := hD 0 (by decide); have h1 := hD 1 (by decide)
    have h2 := hD 2 (by decide); have h3 := hD 3 (by decide)
    simp only [sphincsStmtMsg, sphincsStmtWords, statementSeed_eq, emptyListDigest_eq, digestOf,
      List.map_append, List.map_cons, List.map_nil, word_zero, Vector.toList, h0, h1, h2, h3]
    rfl
  have hpi := kcall_one (by simp [sphincsStmtWords]) (hmsg ▸ L.stmtCall)
  have hslen : (sphincsStmtWords (digestOf (spongeState cs 2))).length / 17 + 1 = 1 := by
    simp [sphincsStmtWords]
  rw [sphincsStatementDigest_eq, hS, keccak256_wordsBytes, hslen]
  ext i hi
  apply word_injective
  rw [← L.stmtPublic i hi, hpi i (by omega), digestOf_getElem _ hi]

end Semantics

/-- **The leanSPHINCS leaf (`buildSphincsCircuit 4`) is sound.** -/
theorem sphincsLeafSound : SphincsLeafSound := by
  intro c hc pi w hw
  have L := sphincsLinks_of_satisfied hc hw
  refine ⟨fun s ↦ (sphincsPK w.cell s.val, sphincsMsg w.cell s.val, sphincsSig w.cell s.val),
    fun s ↦ sig_verifies L s.isLt, ?_⟩
  exact stmt_digest L

end LeanCircuitFormal.Sphincs

end
