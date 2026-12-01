/-
  LeanVM.Guest.B1.Sig.SphincsSigPops

  The witness-stream entries `verify_sig_lean_sphincs` (`lean_ethereum.py`) pops, its three
  `sp_wots` calls' spliced in, are the honest hint generator's pushes for the signature
  (`Hints.sphincsHints`), stream by stream.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsComplete
public import LeanVM.Guest.B1.Sig.SphincsCompleteConv
public import LeanVM.Guest.B1.Sig.SpWotsPops
public import LeanVM.Guest.Hints
import LeanVM.Protocol.Verifier.Load
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sig_lean_sphincs»
import LeanVM.Guest.StmtsAppend

open EthLib.Cryptography.Hash.Keccak (keccak256ToLanes)

/-!
# A leanSPHINCS signature's pops are its hints

The hint generator runs EthLib's verification over Keccak-f[1600] (`sH`); its values are the bytes
of the cells the guest's completeness computes (`sd`), and a digest's cell is `dc`
(`spCellOfDigest_eq`).

* `unusedEntry_eq`: the unused bytes of `H_msg`'s calls are `spUnusedN`'s;
* `forsClimb_eq`, `forsPops_sameStreams`: FORS's entries are the secrets' then the climbs' pushes,
  stream by stream;
* `layerPops_sameStreams`: a layer's entries, its `sp_wots` call's spliced in, are `sphincsLayer`'s
  pushes, stream by stream;
* `spSegPops`, `spSegPops_sameStreams`: the body's entries are `sphincsHints`';
* `verify_sig_lean_sphincs_complete_vals`: the body completes, its walk loading the claim and the
  byte table and popping `spSegPops` with `spKids` spliced in, its calls of `sp_wots` the honest
  ones (`SpCallsAt`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (eOfNat kToNat)
open EthLib.Cryptography.Sphincs (PublicKey Signature LayerSignature Layer OtsKey TreeOpening
  hMsgCalls hMsgInput digestIndex digestLeaves forsLeafHash forsNodeHash nodeHash encode otsLeaf
  digits codeword?)
open EthLib.Cryptography.Sphincs.Constants (FORS_TREES FORS_HEIGHT)

@[expose] public section

/-! ## Cells and words -/

theorem spCellOfBytes_cellBytes (x : E) : Hints.cellOfBytes (cellBytes x) = x := by
  have hl : ∀ a : K, (K.toBytes a).length = 8 := fun a => by
    simp [K.toBytes]
  conv_rhs => rw [eq_ofLimbs x]
  rw [Hints.cellOfBytes, cellBytes, LeanVM.Protocol.Verifier.kOfBytes_kBytes_append, List.drop_left' (hl _),
    ← List.append_nil (K.toBytes (x.limb 1)), LeanVM.Protocol.Verifier.kOfBytes_kBytes_append]

/-- The hint generator's cell of a cell's bytes is the cell. -/
theorem spCellOfDigest_sd (x : E) : Hints.cellOfDigest (sd x) = x := by
  show Hints.cellOfBytes (sd x).toList = x
  rw [toList_sd, spCellOfBytes_cellBytes]

/-- **The hint generator's cell of a digest is the guest's.** -/
theorem spCellOfDigest_eq (v : EthLib.Cryptography.Sphincs.Digest) : Hints.cellOfDigest v = dc v := by
  conv_lhs => rw [← sd_dc v]
  exact spCellOfDigest_sd _

theorem spCount_eq {n : Nat} (_h : n < 2 ^ 64) : Hints.count n = ofK (addressOfIndex n) := by
  rw [Hints.count, LeanVM.Protocol.Verifier.gpow, gen_pow_eq_ofK]

/-- A pair's entry is the hint generator's ordered children of their bytes. -/
theorem pairPop_ordered (name : String) {b b' : Bool} (v w : E)
    {x y : EthLib.Cryptography.Sphincs.Digest} (hb : b = b') (hx : sd v = x) (hy : sd w = y) :
    pairPop name b v w = (name, Hints.ordered b' x y) := by
  subst hb hx hy
  cases b <;> simp [pairPop, mPair, Hints.ordered, spCellOfDigest_sd]

/-- A prefix of the list of a function's values is the list of the prefix. -/
theorem take_ofFn_val {α : Type} {n j : Nat} (hj : j ≤ n) (g : Nat → α) :
    (List.ofFn fun k : Fin n => g k.val).take j = List.ofFn fun k : Fin j => g k.val :=
  List.ext_getElem (by simp; omega) fun i h1 h2 => by simp

theorem getD_ofFn_val {α : Type} {n l : Nat} (hl : l < n) (g : Nat → α) (d : α) :
    (List.ofFn fun k : Fin n => g k.val).getD l d = g l := by
  simp [hl]

/-! ## The digest -/

/-- `H_msg`'s input on a key, a randomizer and a message is `hmsgBytes` of their cells. -/
theorem hMsgInput_dc (pk : PublicKey) (m : HashSig.Message)
    (R : EthLib.Cryptography.Sphincs.Randomizer) {i : Nat} (hi : i < 256) :
    (hMsgInput R pk.pkSeed pk.root (LeanSphincs.bytesOfBits 32 m) i).data.toList =
      hmsgBytes (dc R) (dc pk.pkSeed) (dc pk.root) m.toNat i := by
  have h := hmsgBytes_eq (dc R) (dc pk.pkSeed) (dc pk.root) m hi
  have hR : sd (dc R) = R := sd_dc _
  rw [sd_dc, sd_dc] at h
  exact (congrArg (fun R' => (hMsgInput R' pk.pkSeed pk.root (LeanSphincs.bytesOfBits 32 m)
    i).data.toList) hR).symm.trans h

/-- The bytes of `H_msg`'s two calls, in order. -/
theorem hMsgCalls_bytes (pk : PublicKey) (m : HashSig.Message)
    (R : EthLib.Cryptography.Sphincs.Randomizer) :
    (Id.run (hMsgCalls sH R pk.pkSeed pk.root (LeanSphincs.bytesOfBits 32 m))).toList.flatMap
        Vector.toList =
      (keccak256ToLanes
          ⟨(hmsgBytes (dc R) (dc pk.pkSeed) (dc pk.root) m.toNat 0).toArray⟩).bytes.toList ++
        (keccak256ToLanes
            ⟨(hmsgBytes (dc R) (dc pk.pkSeed) (dc pk.root) m.toNat 1).toArray⟩).bytes.toList := by
  have hc : ∀ i, i < 2 → sF (hMsgInput R pk.pkSeed pk.root (LeanSphincs.bytesOfBits 32 m) i) =
      (keccak256ToLanes ⟨(hmsgBytes (dc R) (dc pk.pkSeed) (dc pk.root) m.toNat i).toArray⟩).bytes :=
    fun i hi => by rw [byteArray_eq_mk (hMsgInput_dc pk m R (by omega)), sF_bytes]
  show (hMsgCalls sH R pk.pkSeed pk.root (LeanSphincs.bytesOfBits 32 m)).run.toList.flatMap
    Vector.toList = _
  refine (congrArg (fun v => v.toList.flatMap Vector.toList)
    (EthLib.Cryptography.Sphincs.hMsgCalls_run sF R pk.pkSeed pk.root
      (LeanSphincs.bytesOfBits 32 m))).trans ?_
  rw [Vector.toList_ofFn, ofFn_two (n := EthLib.Cryptography.Sphincs.Constants.DIGEST_CALLS) rfl]
  dsimp only
  rw [hc 0 (by norm_num), hc 1 (by norm_num)]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- **The unused bytes' entry** is `spUnusedN`'s bytes, each in the exponent. -/
theorem unusedEntry_eq (pk : PublicKey) (m : HashSig.Message) (sig : Signature) :
    Hints.sphincsUnusedEntry
        (Id.run (hMsgCalls sH sig.randomizer pk.pkSeed pk.root (LeanSphincs.bytesOfBits 32 m))) =
      (List.range 6).map fun j =>
        ofK (addressOfIndex (spUnusedN pk m sig.randomizer / 256 ^ j % 256)) := by
  unfold Hints.sphincsUnusedEntry
  rw [hMsgCalls_bytes, spUnusedN, unusedOf]
  generalize keccak256ToLanes
    ⟨(hmsgBytes (dc sig.randomizer) (dc pk.pkSeed) (dc pk.root) m.toNat 0).toArray⟩ = k0
  generalize keccak256ToLanes
    ⟨(hmsgBytes (dc sig.randomizer) (dc pk.pkSeed) (dc pk.root) m.toNat 1).toArray⟩ = k1
  refine List.map_congr_left fun j hj => ?_
  have hj6 := List.mem_range.mp hj
  have hl0 : (k0.bytes.toList).length = 32 := by
    rw [digestBytes_eq, List.length_append, cellBytes_eq_leBytes, cellBytes_eq_leBytes]; simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl0,
    show 34 + j - 32 = 2 + j by omega, digestBytes_eq, List.getElem?_append_left (by
      rw [cellBytes_eq_leBytes]; simp; omega), cellBytes_eq_leBytes]
  rw [List.getElem?_eq_getElem (by simp; omega), Option.getD_some, getElem_leBytes,
    toNat_uint8_ofNat, spCount_eq (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))]
  generalize (digestHalves k1).1 = y
  have e1 : cellNat y = kToNat (y.limb 0) + 2 ^ 64 * kToNat (y.limb 1) := rfl
  have l0 := kToNat_lt (y.limb 0)
  rw [e1]
  generalize kToNat (y.limb 0) = L0 at *
  generalize kToNat (y.limb 1) = L1 at *
  congr 2
  interval_cases j <;> omega

/-! ## FORS -/

/-- A FORS leaf's guest cell is the bridge's, at the key pair's `A1 + FORS_TREE`. -/
theorem fLeafE_eqC (pp a0 secret : E) {kp c s : Nat} (hc : c < 24) (hs : s < 2 ^ 10) :
    fLeafE pp a0 (adrsCell1 3 kp 0 0) c s secret = forsLeafCell pp a0 kp c s secret := by
  rw [fLeafE, forsLeafCell, fAdrE_eq hc (by norm_num) hs]

/-- A FORS node's guest cell is the bridge's, below height `10`. -/
theorem fNodeE_eqC (pp a0 : E) {kp c s : Nat} (hc : c < 24) (hs : s < 2 ^ 10) (sib : Nat → E)
    {z : Nat} (hz : z < 10) :
    fNodeE pp a0 (adrsCell1 3 kp 0 0) c s sib z = forsNodeCell pp a0 kp c s sib z := by
  funext v
  rw [fNodeE, forsNodeCell, fAdrE_eq hc (by omega) hs]

/-- **A FORS tree's climb over cells**, `j ≤ 10` levels from its leaf. -/
theorem forsClimb_cellsS (pp secret : E) (idx : Nat) (c : Fin FORS_TREES)
    (s : Fin (2 ^ FORS_HEIGHT)) (sib : Nat → E) {j : Nat} (hj : j ≤ FORS_HEIGHT) :
    (EthLib.Cryptography.Merkle.climb (forsNodeHash sH (sd pp) idx c) ⟨0, s.val⟩
        (forsLeafHash sH (sd pp) idx c s.val (sd secret)).run
        ((Vector.ofFn fun k : Fin FORS_HEIGHT => sd (sib k.val)).toList.take j)).run =
      sd (pFold (forsNodeCell pp (adrsCell0 0 (OtsKey.ofIndex .bottom idx).tree)
          (OtsKey.ofIndex .bottom idx).leaf c.val s.val sib) j
        (forsLeafCell pp (adrsCell0 0 (OtsKey.ofIndex .bottom idx).tree)
          (OtsKey.ofIndex .bottom idx).leaf c.val s.val secret)) := by
  rw [forsLeafHash_cellsS, Vector.toList_ofFn, take_ofFn_val hj (fun i => sd (sib i))]
  exact climb_cellsS _ sib j (fun l _ v => forsNodeHash_cellsS pp _ _ idx c l s.val) _

/-- **A FORS tree's climb** is the hint generator's. -/
theorem forsClimb_eq (pk : PublicKey) (m : HashSig.Message) (sig : Signature) (c : Fin FORS_TREES) :
    climbPops "sp_fors_nodes" (fNodeE (dc pk.pkSeed) (adrsCell0 0 (layerTreeN (digestT pk m sig) 0))
        (adrsCell1 3 (layerLeafN (digestT pk m sig) 0) 0 0) c.val (forsLeafN (digestT pk m sig) c.val)
        (forsSibCell sig c.val)) (forsLeafN (digestT pk m sig) c.val).testBit (forsSibCell sig c.val) 10 0
      (fLeafE (dc pk.pkSeed) (adrsCell0 0 (layerTreeN (digestT pk m sig) 0))
        (adrsCell1 3 (layerLeafN (digestT pk m sig) 0) 0 0) c.val (forsLeafN (digestT pk m sig) c.val)
        (forsSecretCell sig c.val)) =
    Hints.sphincsForsNodes pk.pkSeed (digestIdx pk m sig) c
      (digestLeaves (sDigestOf pk m sig))[c] sig.fors[c] := by
  have hsv : ((digestLeaves (sDigestOf pk m sig))[c]).val = forsLeafN (digestT pk m sig) c.val := by
    rw [sDigestOf_eq, digestLeaves_digestOf]
  have hs := forsLeafN_lt (digestT pk m sig) c.val
  have e0 : (OtsKey.ofIndex .bottom (digestIdx pk m sig)).tree = layerTreeN (digestT pk m sig) 0 :=
    treeOf_idx pk m sig .bottom
  have e1 : (OtsKey.ofIndex .bottom (digestIdx pk m sig)).leaf = layerLeafN (digestT pk m sig) 0 :=
    leafOf_idx pk m sig .bottom
  rw [climbPops_eq]
  unfold Hints.sphincsForsNodes
  rw [forsOpening_cells sig c]
  refine List.map_congr_left fun j hj => ?_
  have hj10 : j < 10 := List.mem_range.mp hj
  dsimp only
  rw [Nat.zero_add, nIter_zero]
  refine pairPop_ordered _ _ _ (by rw [hsv]) ?_ ?_
  · have h := forsClimb_cellsS (dc pk.pkSeed) (forsSecretCell sig c.val) (digestIdx pk m sig) c
      (digestLeaves (sDigestOf pk m sig))[c] (forsSibCell sig c.val) (j := j)
      (by simp only [FORS_HEIGHT]; omega)
    rw [sd_dc, hsv, e0, e1] at h
    rw [sphincsHash_eq_pureHash, hsv]
    refine Eq.trans ?_ h.symm
    rw [fLeafE_eqC _ _ _ c.isLt hs]
    exact congrArg sd (pFold_congr_lt _ _ j _ fun z hz => fNodeE_eqC _ _ c.isLt hs _ (by omega))
  · rw [Vector.toList_ofFn, getD_ofFn_val (by simp only [FORS_HEIGHT]; omega)
      (fun i => sd (forsSibCell sig c.val i))]

/-! ## Lists -/

theorem mem_climbPops {name : String} {node : Nat → E → E} {bt : Nat → Bool} {sib : Nat → E} {m z : Nat} {v : E}
    {q : Pop} (h : q ∈ climbPops name node bt sib m z v) : q.1 = name := by
  rw [climbPops_eq] at h
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp h
  rfl

theorem flatMap_range_finRange {α : Type} (n : Nat) (f : Nat → List α) :
    (List.range n).flatMap f = (List.finRange n).flatMap fun c => f c.val := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

theorem append_eq_append_left {α : Type} {a b c : List α} (h : b = c) : a ++ b = a ++ c := h ▸ rfl

theorem flatMap_singleton' {α β : Type} (l : List α) (f : α → β) : l.flatMap (fun x => [f x]) = l.map f := by
  induction l <;> simp_all

/-- FORS tree `c`'s secret cell is its opening's. -/
theorem forsSecretCell_val (sig : Signature) (c : Fin FORS_TREES) :
    forsSecretCell sig c.val = dc sig.fors[c].secret := by
  simp only [forsSecretCell, c.isLt, ↓reduceDIte, Fin.getElem_fin]

/-- **FORS's entries are the secrets' then the climbs' pushes**, stream by stream. -/
theorem forsPops_sameStreams (pk : PublicKey) (m : HashSig.Message) (sig : Signature) :
    SameStreams (forsPops (dc pk.pkSeed) (adrsCell0 0 (layerTreeN (digestT pk m sig) 0))
        (layerLeafN (digestT pk m sig) 0) (forsLeafN (digestT pk m sig)) (forsSecretCell sig)
        (forsSibCell sig))
      ((List.finRange FORS_TREES).map (fun c =>
          ("sp_fors_secrets", [Hints.cellOfDigest sig.fors[c].secret])) ++
        (List.finRange FORS_TREES).flatMap fun c => Hints.sphincsForsNodes pk.pkSeed
          (digestIdx pk m sig) c (digestLeaves (sDigestOf pk m sig))[c] sig.fors[c]) := by
  have hs := sameStreams_flatMap_split
    (fun c => [(("sp_fors_secrets" : String), [forsSecretCell sig c])])
    (fun c => climbPops "sp_fors_nodes" (fNodeE (dc pk.pkSeed)
        (adrsCell0 0 (layerTreeN (digestT pk m sig) 0)) (adrsCell1 3 (layerLeafN (digestT pk m sig) 0) 0 0) c
        (forsLeafN (digestT pk m sig) c) (forsSibCell sig c)) (forsLeafN (digestT pk m sig) c).testBit
      (forsSibCell sig c) 10 0 (fLeafE (dc pk.pkSeed) (adrsCell0 0 (layerTreeN (digestT pk m sig) 0))
        (adrsCell1 3 (layerLeafN (digestT pk m sig) 0) 0 0) c (forsLeafN (digestT pk m sig) c) (forsSecretCell sig c)))
    (fun x y p hp q hq => by
      rw [List.mem_singleton] at hp
      rw [hp, mem_climbPops hq]
      exact (by decide : ("sp_fors_secrets" : String) ≠ "sp_fors_nodes")) (List.range FORS_TREES)
  have e1 : ((List.range FORS_TREES).flatMap fun c =>
      [(("sp_fors_secrets" : String), [forsSecretCell sig c])]) =
      (List.finRange FORS_TREES).map
        (fun c => ("sp_fors_secrets", [Hints.cellOfDigest sig.fors[c].secret])) := by
    rw [flatMap_range_finRange, flatMap_singleton']
    exact List.map_congr_left fun c _ => congrArg (fun x => (("sp_fors_secrets" : String), [x]))
      ((forsSecretCell_val sig c).trans (spCellOfDigest_eq _).symm)
  have e2 := flatMap_range_finRange FORS_TREES (fun c => climbPops "sp_fors_nodes" (fNodeE (dc pk.pkSeed)
        (adrsCell0 0 (layerTreeN (digestT pk m sig) 0)) (adrsCell1 3 (layerLeafN (digestT pk m sig) 0) 0 0) c
        (forsLeafN (digestT pk m sig) c) (forsSibCell sig c)) (forsLeafN (digestT pk m sig) c).testBit
      (forsSibCell sig c) 10 0 (fLeafE (dc pk.pkSeed) (adrsCell0 0 (layerTreeN (digestT pk m sig) 0))
        (adrsCell1 3 (layerLeafN (digestT pk m sig) 0) 0 0) c (forsLeafN (digestT pk m sig) c) (forsSecretCell sig c)))
  rw [e1, e2] at hs
  refine hs.trans (SameStreams.of_eq (append_eq_append_left ?_))
  exact List.flatMap_congr fun c _ => forsClimb_eq pk m sig c

/-! ## A layer -/

theorem counterPop_eq (ctr : UInt32) :
    counterPop ctr.toNat = ("sp_counter", Hints.sphincsCounterEntry ctr) := by
  unfold counterPop Hints.sphincsCounterEntry Hints.exponentBytes
  rw [show EthLib.Cryptography.Sphincs.toByte 4 ctr.toNat =
    EthLib.Base.ByteOrder.toBE 4 ctr.toNat from rfl, toBE_four]
  refine congrArg (fun x => (("sp_counter" : String), x)) (List.ext_getElem (by simp) fun k h1 h2 => ?_)
  have hk : k < 4 := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, getElem_leBytes, toNat_uint8_ofNat]
  rw [spCount_eq (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))]

theorem sp_take_drop_map_range {α : Type} (d : Nat → α) (a j n : Nat) :
    (((List.range n).map d).drop a).take j = (List.range' a (min j (n - a))).map d := by
  have ht : ∀ m, List.take j (List.range' a m) = List.range' a (min j m) := fun m =>
    List.ext_getElem (by simp) (fun _ _ _ => by simp [List.getElem_range'])
  rw [← List.map_drop, List.range_eq_range', List.drop_range', Nat.zero_add, Nat.mul_one, ← List.map_take, ht]

theorem sp_foldr_digits (N : Nat) : ∀ j a, ((List.range' a j).map fun i => N / 4 ^ i % 4).foldr (· + 4 * ·) 0 =
    N / 4 ^ a % 4 ^ j
  | 0, a => by simp [Nat.mod_one]
  | j + 1, a => by
      rw [List.range'_succ, List.map_cons, List.foldr_cons, sp_foldr_digits N j (a + 1),
        show N / 4 ^ (a + 1) = N / 4 ^ a / 4 by rw [pow_succ, Nat.div_div_eq_div_mul],
        show (4 : Nat) ^ (j + 1) = 4 * 4 ^ j from pow_succ' 4 j, Nat.mod_mul]

/-- **The digit words' pushes** are the groups' words of the digits. -/
theorem digitGroups_eq {d : Nat → Nat} (hd : ∀ i, d i < 4) :
    Hints.digitGroups ((List.range 64).map d) =
      (List.range 22).map fun q => ("digits", [ofK (addressOfIndex (spK d q))]) := by
  unfold Hints.digitGroups Hints.digitHints
  simp only [List.length_map, List.length_range, List.map_map]
  refine List.map_congr_left fun q hq => ?_
  have hq' : q < 22 := List.mem_range.mp hq
  simp only [Function.comp_apply, Hints.digitGroup]
  rw [sp_take_drop_map_range]
  have hm : ∀ i ∈ List.range' (3 * q) (min 3 (64 - 3 * q)), d i = spDn d / 4 ^ i % 4 := fun i hi => by
    rw [List.mem_range'] at hi
    exact (spDn_digit hd (by omega)).symm
  rw [List.map_congr_left hm, sp_foldr_digits, show min 3 (64 - 3 * q) = spN q by unfold spN; split <;> omega]
  have hk := spK_lt d q
  rw [show spDn d / 4 ^ (3 * q) % 4 ^ spN q = spK d q from rfl,
    spCount_eq (lt_of_lt_of_le hk (by unfold spN; split <;> norm_num))]

theorem chainIdx_flatMap {α : Type} (F : Nat → α) :
    (List.range 22).flatMap (fun q => (List.range (spN q)).map fun t => F (3 * q + t)) = (List.range 64).map F := by
  have h : (List.range 22).flatMap (fun q => (List.range (spN q)).map fun t => 3 * q + t) = List.range 64 := by
    decide
  rw [← h, List.map_flatMap]
  simp only [List.map_map, Function.comp_def]

/-- **`sp_wots`'s entries are its digit words' pushes, then its starts'**, stream by stream. -/
theorem spWotsPops_sameStreams (digest : EthLib.Cryptography.Sphincs.Digest)
    (values : Vector EthLib.Cryptography.Sphincs.Digest EthLib.Cryptography.Sphincs.Constants.V) :
    SameStreams (spWotsPops digest values)
      (Hints.digitGroups ((List.range 64).map (spDigitsOf digest)) ++
        (List.range 64).map fun i => startPop (spValsOf values i)) := by
  have hs := sameStreams_flatMap_split
    (fun q => [(("digits" : String), [ofK (addressOfIndex (spK (spDigitsOf digest) q))])])
    (fun q => (List.range (spN q)).map fun t => startPop (spValsOf values (3 * q + t)))
    (fun x y p hp q hq => by
      rw [List.mem_singleton] at hp
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hq
      rw [hp]
      exact (by decide : ("digits" : String) ≠ "chain_starts")) (List.range 22)
  rw [flatMap_singleton', chainIdx_flatMap (fun i => startPop (spValsOf values i)),
    ← digitGroups_eq (spDigitsOf_lt digest)] at hs
  exact hs

/-- A layer's path is the bytes of its cells. -/
theorem layerPath_cells {l : Layer} (ls : LayerSignature l) :
    ls.path = Vector.ofFn fun k : Fin l.height => sd (layerSibCell ls k.val) := by
  ext k hk
  simp only [layerSibCell, hk, ↓reduceDIte, Vector.getElem_ofFn, sd_dc]

/-- **A layer's climb over cells**, `j` levels of its tree from the leaf `e`. -/
theorem layerClimb_cellsS (pp x : E) (layer : Layer) (tree : Nat) {e : Nat} (he : e < 2 ^ 10)
    (sib : Nat → E) {j : Nat} (hj : j ≤ layer.height) :
    (EthLib.Cryptography.Merkle.climb (nodeHash sH (sd pp) layer tree) ⟨0, e⟩ (sd x)
        ((Vector.ofFn fun k : Fin layer.height => sd (sib k.val)).toList.take j)).run =
      sd (pFold (pNodeE pp (adrsCell0 layer.toNat tree) e sib) j x) := by
  rw [Vector.toList_ofFn, take_ofFn_val hj (fun i => sd (sib i))]
  have h10 := EthLib.Cryptography.Sphincs.Layer.height_le layer
  simp only [EthLib.Cryptography.Sphincs.Constants.TOP_HEIGHT] at h10
  refine climb_cellsS _ sib j (fun l hl v => ?_) x
  have hi : e >>> (l + 1) < 2 ^ 16 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le he (by norm_num))
  rw [nodeHash_cellsS, pNodeE, pathAdr_eqC (by omega) hi, Nat.shiftRight_eq_div_pow]

/-- The chain values' pushes are the starts' entries. -/
theorem startsPops_eq (vals : Vector (Vector UInt8 16) 64) :
    (vals.toList.map fun v : Vector UInt8 16 => (("chain_starts" : String), [Hints.cellOfDigest v])) =
      (List.range 64).map fun i => startPop (spValsOf vals i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < 64 := by simpa using h2
  simp only [List.getElem_map, List.getElem_range, Vector.getElem_toList, spValsOf,
    show i < EthLib.Cryptography.Sphincs.Constants.V from hi, ↓reduceDIte, startPop]
  exact congrArg (fun x => (("chain_starts" : String), [x])) (spCellOfDigest_eq _)

/-- **A layer's entries, its `sp_wots` call's spliced in, are `sphincsLayer`'s pushes**, stream by
stream, and the root it passes up is the bytes of its root cell. -/
theorem layerPops_sameStreams (pk : PublicKey) (m : HashSig.Message) (sig : Signature) (L : Layer)
    (S : E) (hV : CodewordDigest (sd (layerEnc pk (digestIdx pk m sig) (sigLayer sig L) S))) :
    SameStreams (layerPops pk m sig L S (spWotsPops (sd (layerEnc pk (digestIdx pk m sig)
        (sigLayer sig L) S)) (sigLayer sig L).chainValues))
      (Hints.sphincsLayer pk.pkSeed (digestIdx pk m sig) L (sigLayer sig L) (sd S)).1 ∧
    (Hints.sphincsLayer pk.pkSeed (digestIdx pk m sig) L (sigLayer sig L) (sd S)).2 =
      sd (layerRootCell pk (digestIdx pk m sig) (sigLayer sig L) S) := by
  set ls := sigLayer sig L with hls
  set idx := digestIdx pk m sig with hidx
  have et : (OtsKey.ofIndex L idx).tree = layerTreeN (digestT pk m sig) L.toNat := treeOf_idx pk m sig L
  have el : (OtsKey.ofIndex L idx).leaf = layerLeafN (digestT pk m sig) L.toNat := leafOf_idx pk m sig L
  -- the encoding, the leaf and the climbs
  have hcw : (encode sH pk.pkSeed (OtsKey.ofIndex L idx) (sd S) ls.counter).run =
      some (digits (sd (layerEnc pk idx ls S))) := by
    have h := encode_cellsS (dc pk.pkSeed) S (OtsKey.ofIndex L idx) ls.counter
    rw [sd_dc, ofIndex_layer] at h
    rw [h]
    unfold codeword?
    unfold CodewordDigest at hV
    simp only [layerEnc] at hV ⊢
    simp [hV]
  have hleaf : (otsLeaf sH pk.pkSeed (OtsKey.ofIndex L idx) (sd S) ls.counter ls.chainValues).run =
      some (layerLeaf pk idx ls S) := by
    have h := otsLeaf_cellsS (dc pk.pkSeed) S (OtsKey.ofIndex L idx) ls.counter ls.chainValues
    rw [ofIndex_layer] at h
    rw [← sd_dc pk.pkSeed, h]
    split_ifs with hc
    · rw [sd_dc]; rfl
    · exact absurd hV hc
  have he : (OtsKey.ofIndex L idx).leaf < 2 ^ 10 :=
    lt_of_lt_of_le (EthLib.Cryptography.Sphincs.OtsKey.ofIndex_leaf_lt L idx)
      (Nat.pow_le_pow_right (by norm_num) (EthLib.Cryptography.Sphincs.Layer.height_le L))
  have hfold : ∀ j ≤ L.height, (EthLib.Cryptography.Merkle.climb
      (nodeHash sH pk.pkSeed L (OtsKey.ofIndex L idx).tree) ⟨0, (OtsKey.ofIndex L idx).leaf⟩
      (layerLeaf pk idx ls S) (ls.path.toList.take j)).run =
      sd (pFold (pNodeE (dc pk.pkSeed) (adrsCell0 L.toNat (OtsKey.ofIndex L idx).tree)
        (OtsKey.ofIndex L idx).leaf (layerSibCell ls)) j (dc (layerLeaf pk idx ls S))) := by
    intro j hj
    have h := layerClimb_cellsS (dc pk.pkSeed) (dc (layerLeaf pk idx ls S)) L
      (OtsKey.ofIndex L idx).tree he (layerSibCell ls) hj
    rw [sd_dc, sd_dc, ← layerPath_cells] at h
    exact h
  unfold Hints.sphincsLayer
  dsimp only
  rw [sphincsHash_eq_pureHash]
  rw [hcw, hleaf]
  refine ⟨?_, ?_⟩
  · -- the entries
    have hd : ((List.range EthLib.Cryptography.Sphincs.Constants.V).map fun i =>
        ((some (digits (sd (layerEnc pk idx ls S)))).bind fun x => x.toList[i]?.map Fin.val).getD 0) =
        (List.range 64).map (spDigitsOf (sd (layerEnc pk idx ls S))) := by
      refine List.map_congr_left fun i hi => ?_
      have hi' : i < EthLib.Cryptography.Sphincs.Constants.V := List.mem_range.mp hi
      simp [spDigitsOf, hi']
    have hst : (ls.chainValues.toList.map fun v => (("chain_starts" : String), [Hints.cellOfDigest v])) =
        (List.range 64).map fun i => startPop (spValsOf ls.chainValues i) := by
      exact startsPops_eq ls.chainValues
    have hsib : climbPops "siblings" (pNodeE (dc pk.pkSeed)
        (adrsCell0 L.toNat (layerTreeN (digestT pk m sig) L.toNat)) (layerLeafN (digestT pk m sig) L.toNat)
        (layerSibCell ls)) (layerLeafN (digestT pk m sig) L.toNat).testBit (layerSibCell ls)
        (sHeightOf L.toNat) 0 (dc (layerLeaf pk idx ls S)) =
        (List.range L.height).map fun l => ("siblings", Hints.ordered
          ((OtsKey.ofIndex L idx).leaf.testBit l)
          (Id.run (EthLib.Cryptography.Merkle.climb (nodeHash sH pk.pkSeed L (OtsKey.ofIndex L idx).tree)
            ⟨0, (OtsKey.ofIndex L idx).leaf⟩ (layerLeaf pk idx ls S) (ls.path.toList.take l)))
          (ls.path.toList.getD l default)) := by
      rw [climbPops_eq, ← height_eq_sHeightOf]
      refine List.map_congr_left fun j hj => ?_
      have hj' : j < L.height := List.mem_range.mp hj
      rw [Nat.zero_add, nIter_zero]
      refine pairPop_ordered _ _ _ (by rw [el]) ?_ ?_
      · refine Eq.trans ?_ (hfold j hj'.le).symm
        rw [et, el]
      · rw [layerPath_cells, Vector.toList_ofFn, getD_ofFn_val hj' (fun i => sd (layerSibCell ls i))]
    unfold layerPops
    rw [counterPop_eq, hd, hst, hsib]
    rw [show ∀ (a : Pop) (D St Sib : List Pop), [a] ++ D ++ St ++ Sib = [a] ++ ((D ++ St) ++ Sib) from
      fun _ _ _ _ => by simp only [List.append_assoc]]
    exact (SameStreams.refl [_]).append ((spWotsPops_sameStreams _ _).append (SameStreams.refl _))
  · exact hfold _ le_rfl

/-! ## The signature -/

/-- **`sp_wots`'s entries in layer `L`**, signing the bytes of `S`: its encoding's digit words and
the layer's chain values. -/
def spKid (pk : PublicKey) (m : HashSig.Message) (sig : Signature) (L : Layer) (S : E) : List Pop :=
  spWotsPops (sd (layerEnc pk (digestIdx pk m sig) (sigLayer sig L) S)) (sigLayer sig L).chainValues

/-- **The three `sp_wots` calls' entries**, bottom layer first, each signing the root below. -/
def spKids (pk : PublicKey) (m : HashSig.Message) (sig : Signature) : List (List Pop) :=
  [spKid pk m sig .bottom (forsKeyCell pk m sig), spKid pk m sig .middle (sRoot0 pk m sig),
    spKid pk m sig .top (sRoot1 pk m sig)]

/-- **The check's entries** for the signature `sig` of `m` under `pk`, its `sp_wots` calls'
spliced in: the randomizer, the unused bytes, FORS's, then each layer's. -/
def spSegPops (pk : PublicKey) (m : HashSig.Message) (sig : Signature) : List Pop :=
  prePops pk m sig (spKid pk m sig .bottom (forsKeyCell pk m sig))
    (spKid pk m sig .middle (sRoot0 pk m sig)) (spKid pk m sig .top (sRoot1 pk m sig))

theorem sphincsHints_eq (pk : PublicKey) (m : HashSig.Message) (sig : Signature) :
    Hints.sphincsHints pk m sig =
      [("sp_rand", [Hints.cellOfDigest sig.randomizer]), ("sp_unused", Hints.sphincsUnusedEntry
          (Id.run (hMsgCalls sH sig.randomizer pk.pkSeed pk.root (LeanSphincs.bytesOfBits 32 m))))] ++
        (List.finRange FORS_TREES).map (fun c =>
          ("sp_fors_secrets", [Hints.cellOfDigest sig.fors[c].secret])) ++
        (List.finRange FORS_TREES).flatMap (fun c => Hints.sphincsForsNodes pk.pkSeed
          (digestIdx pk m sig) c (digestLeaves (sDigestOf pk m sig))[c] sig.fors[c]) ++
        (Hints.sphincsLayer pk.pkSeed (digestIdx pk m sig) .bottom (sigLayer sig .bottom)
          (sForsKeyOf pk m sig)).1 ++
        (Hints.sphincsLayer pk.pkSeed (digestIdx pk m sig) .middle (sigLayer sig .middle)
          (Hints.sphincsLayer pk.pkSeed (digestIdx pk m sig) .bottom (sigLayer sig .bottom)
            (sForsKeyOf pk m sig)).2).1 ++
        (Hints.sphincsLayer pk.pkSeed (digestIdx pk m sig) .top (sigLayer sig .top)
          (Hints.sphincsLayer pk.pkSeed (digestIdx pk m sig) .middle (sigLayer sig .middle)
            (Hints.sphincsLayer pk.pkSeed (digestIdx pk m sig) .bottom (sigLayer sig .bottom)
              (sForsKeyOf pk m sig)).2).2).1 :=
  rfl

/-- **The check's entries are `sphincsHints`'**, stream by stream. -/
theorem spSegPops_sameStreams (pk : PublicKey) (m : HashSig.Message) (sig : Signature)
    (hv : LeanSphincs.verifyWithKeccak pk m sig = true) :
    SameStreams (spSegPops pk m sig) (Hints.sphincsHints pk m sig) := by
  obtain ⟨r0, r1, h0, h1, h2⟩ := (verifyWithKeccak_iff_stages pk m sig).mp hv
  have hk := sForsKeyOf_eq pk m sig
  rw [hk] at h0
  obtain ⟨hV0, hr0⟩ := layer_cells (ls := sigLayer sig .bottom) h0
  rw [hr0] at h1
  obtain ⟨hV1, hr1⟩ := layer_cells (ls := sigLayer sig .middle) h1
  rw [hr1] at h2
  obtain ⟨hV2, -⟩ := layer_cells (ls := sigLayer sig .top) h2
  have L0 := layerPops_sameStreams pk m sig .bottom (forsKeyCell pk m sig) hV0
  have L1 := layerPops_sameStreams pk m sig .middle (sRoot0 pk m sig) hV1
  have L2 := layerPops_sameStreams pk m sig .top (sRoot1 pk m sig) hV2
  have hRU : [(("sp_rand" : String), [dc sig.randomizer]), ("sp_unused", (List.range 6).map fun j =>
      ofK (addressOfIndex (spUnusedN pk m sig.randomizer / 256 ^ j % 256)))] =
      [("sp_rand", [Hints.cellOfDigest sig.randomizer]), ("sp_unused", Hints.sphincsUnusedEntry
        (Id.run (hMsgCalls sH sig.randomizer pk.pkSeed pk.root (LeanSphincs.bytesOfBits 32 m))))] := by
    rw [unusedEntry_eq, spCellOfDigest_eq sig.randomizer]
  have h := ((SameStreams.of_eq hRU).append (forsPops_sameStreams pk m sig)).append
    (L0.1.append (L1.1.append L2.1))
  refine h.trans (SameStreams.of_eq ?_)
  rw [sphincsHints_eq, hk, L0.2, L1.2]
  simp only [List.append_assoc]

/-! ## The check, complete -/

/-- **`verify_sig_lean_sphincs` is complete, popping its hints, with its loads and calls**: a valuation from which the body
holds, every walk of it loading the claim and the byte table only and popping `spSegPops` with `spKids` spliced in,
which are `sphincsHints pk m sig`, stream by stream, its three calls of `sp_wots` the honest ones, its bit run the
bits of `H_msg`'s cells (`SBits`). -/
theorem verify_sig_lean_sphincs_complete_vals (C : CallRel) (rd : Reader) (p bb : E) (pk : PublicKey)
    (m : HashSig.Message) (sig : Signature) (hC : SpWotsCalls C) (hm : MemOK rd 256)
    (hbb : ByteBits rd bb)
    (hat : ClaimAt rd p (dc pk.pkSeed) (dc pk.root) (cellOf128 (m.extractLsb' 0 128))
      (cellOf128 (m.extractLsb' 128 128)))
    (hv : LeanSphincs.verifyWithKeccak pk m sig = true) :
    ∃ σ : Val, σ (.n (val% «verify_sig_lean_sphincs» "signer")) = p ∧ σ (.n (val% «verify_sig_lean_sphincs» "byte_bits")) = bb ∧
      Stmt.HoldsList C rd σ (Fn.«verify_sig_lean_sphincs».core).body False (fun rs => rs = []) ∧
      (∀ es vs, walk σ (Fn.«verify_sig_lean_sphincs».core).body = .ret es vs →
        (∀ A ∈ loadAddrs σ es, (∃ k < 4, A = p.limb 0 * addressOfIndex k) ∨
          ∃ v < 256, A = bb.limb 0 * addressOfIndex v) ∧
        splice rd σ es (spKids pk m sig) = spSegPops pk m sig) ∧
      SameStreams (spSegPops pk m sig) (Hints.sphincsHints pk m sig) ∧ SpCallsAt pk m sig σ ∧ SBits σ := by
  let σ0 : Val := Function.update (Function.update (fun _ => (0 : E)) (.n (val% «verify_sig_lean_sphincs» "signer")) p) (.n (val% «verify_sig_lean_sphincs» "byte_bits")) bb
  have e0 : σ0 (.n (val% «verify_sig_lean_sphincs» "signer")) = p := by
    simp only [σ0]
    rw [Function.update_of_ne (by simp), Function.update_self]
  have e1 : σ0 (.n (val% «verify_sig_lean_sphincs» "byte_bits")) = bb := Function.update_self ..
  obtain ⟨σf, hef, ⟨hroot, hrt, hptrs, hsp, hcs, hS⟩, hhf⟩ :=
    sPre_complete_vals sphincsBlocksComplete hC hm hbb pk m sig hv σ0 e1 (by rw [e0]; exact hat)
  have f0 : σf (.n (val% «verify_sig_lean_sphincs» "signer")) = p := by rw [hef.apply (Or.inl (by norm_num))]; exact e0
  have f1 : σf (.n (val% «verify_sig_lean_sphincs» "byte_bits")) = bb := by rw [hef.apply (Or.inl (by norm_num))]; exact e1
  refine ⟨σf, f0, f1, ?_, fun es vs hw => ⟨fun A hA => ?_, ?_⟩, spSegPops_sameStreams pk m sig hv, hcs, hS⟩
  · rw [sBody_eq, sBody_splitC, holdsList_append]
    refine hhf _ _ ⟨?_, rfl⟩
    show σf sLayerT.2.2 + σf sRoot = 0
    rw [hroot, hrt]; exact e_add_self _
  · rcases loadAddrs_of_loadOk (loads_of_walk sBody_loads hw) A hA with ⟨k, hk, e⟩ | ⟨q, hq, e⟩
    · exact Or.inl ⟨k, hk, by rw [e, f0]⟩
    · obtain ⟨v, hv256, ev⟩ := hptrs q hq
      exact Or.inr ⟨v, hv256, by rw [e, ev, limb_mul_ofK (hbb 0 (by norm_num)).1]⟩
  · have hb : (Fn.«verify_sig_lean_sphincs».core).body = sPre ⧺ [.atom (.assertEq sLayerT.2.2 sRoot), .ret []] := by
      rw [sBody_eq, sBody_splitC]
    have hx : SplicePops rd σf sPre (spKids pk m sig) (spSegPops pk m sig) :=
      hsp (spKid pk m sig .bottom (forsKeyCell pk m sig))
        (spKid pk m sig .middle (sRoot0 pk m sig)) (spKid pk m sig .top (sRoot1 pk m sig))
    obtain ⟨es0, hw0, hc0, hs0⟩ := hx
    have hy : walk σf [.atom (.assertEq sLayerT.2.2 sRoot), .ret []] =
        .ret [.atom (.assertEq sLayerT.2.2 sRoot)] [] := by simp [walk, walk1, Out.seq, Out.pre]
    rw [hb, walk_append_fall' _ hw0, hy, Out.pre] at hw
    cases hw
    have e := splice_append (rd := rd) (σ := σf) es0 [.atom (.assertEq sLayerT.2.2 sRoot)] (spKids pk m sig) [] hc0
    rw [List.append_nil] at e
    rw [e, splice_nil_of_calls _ rfl, hs0]
    exact List.append_nil _

end
end LeanVM.Guest.B1.Sig
