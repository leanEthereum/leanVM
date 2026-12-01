/-
  LeanVM.Guest.B1.Sig.SphincsSoundDigest

  The message digest of `verify_sig_lean_sphincs` (`lean_ethereum.py`)
  is sound: `H_msg`'s two calls hash `R | PK.seed | PK.root | M | BE_32(i)`, `M` the claim's two
  message cells, and whatever bits are hinted, they are the digest's, each field's values theirs.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsFields
public import LeanVM.Guest.B1.Sig.SphincsBytes
public import LeanVM.Guest.WithHash
public import LeanVM.Guest.AcceptableChild
public import LeanDa.WithHash
public import LeanVM.Facts.MerkleLeaf
public import LeanVM.Guest.B1.Sig.SphincsHash
public import EthLib.Cryptography.Proofs.Sphincs.Digest
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sig_lean_sphincs»
import LeanVM.Guest.StmtsAppend

open EthLib.Cryptography.Hash.Keccak (Lanes4 RATE_256 keccak256ToLanes)

/-!
# The message digest, sound

* `kec84_sound`: a one-block `KECCAK` of five cells and a counter cell, 84 bytes, writes the digest's
  halves of their hash (`hcellLen`) into the cells it writes (two for `H_msg`'s first call, one for
  its second);
* `sMsg_sound`: the claim's keys and message cells loaded;
* `sDigests_sound`: the padding run, and `H_msg`'s two calls;
* `sCheck_sound`: the bits' number is the digest's: the first call's cells and the second call's low
  two bytes;
* `sDigestBlock_sound`: the whole block;
* `hmsgDigest_cells`, `sDigestBlock_sound_stmt`: EthLib's `hMsg` of the cells is `digestOf` the
  block's number, its 34 bytes little endian; `msbBit_digestOf`, `digestLeaves_digestOf`,
  `digestIndex_digestOf`, `ofIndex_leaf_digest`, `ofIndex_tree_digest`: EthLib's fields of it and
  the keys `OtsKey.ofIndex` of its index.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat kToNat)

@[expose] public section

variable {rd : Reader} {σ : Val}

/-! ## An 84-byte `keccak` -/

/-- The digest cells of the Keccak-256 hash of the first `len` bytes of cells. -/
def hcellLen (cs : List E) (len : Nat) : E × E :=
  digestHalves (keccak256ToLanes ⟨((cellsBytes cs).take len).toArray⟩)

theorem padCells_six (a b c d e f : E) :
    padCells [a, b, c, d, e, f] 84 = [a, b, c, d, e, f + word (2 ^ 32) 0, 0, 0, word (2 ^ 63) 0] := by
  simp [padCells, xorByte, padRead, RATE_256, byteCell]

/-- A counter cell's bytes past its fourth: `i · 2^24` with `i < 256` spells `[0, 0, 0, i]` then
zeros. -/
theorem cellBytes_ctr_getD {i j : Nat} (hi : i < 256) (hj : 4 ≤ j) :
    (cellBytes (word (i * 2 ^ 24) 0)).getD j 0 = 0 := by
  rw [cellBytes_eq_leBytes, word_eq_eOfNat, cellNat_eOfNat (by omega)]
  by_cases hj16 : j < 16
  · rw [List.getD_eq_getElem _ _ (by simp [leBytes]; omega), getElem_leBytes]
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le (show i * 2 ^ 24 < 256 ^ 4 by omega) (Nat.pow_le_pow_right
      (by norm_num) hj))]
    rfl
  · rw [List.getD_eq_default _ _ (by simp [leBytes]; omega)]

/-- The counter cell with the `0x01` padding byte after it. -/
theorem word_ctr_pad {i : Nat} (hi : i < 256) :
    word (i * 2 ^ 24) 0 + word (2 ^ 32) 0 = word (i * 2 ^ 24 + 2 ^ 32) 0 := by
  rw [word_eq_eOfNat, word_eq_eOfNat, word_eq_eOfNat, ← Value.eOfNat_xor, Nat.xor_comm,
    show (2 : Nat) ^ 32 = 2 ^ 32 * 1 by norm_num, two_pow_mul_xor (by omega), add_comm]

/-- **An 84-byte `keccak`**: five cells and a counter cell `i · 2^24` (`BE_32(i)`, `i < 256`), one
block from the zero state. -/
theorem kec84_sound {ins : List V} {o n : Nat} {a b c d e : E} {i : Nat} (hi : i < 256)
    (hK : AtomsHold rd σ [kecS ins (runV o n) false false])
    (hrate : ∀ k < 9, σ (ins.getD k (.n (val% «verify_sig_lean_sphincs» "signer"))) =
      [a, b, c, d, e, word (i * 2 ^ 24 + 2 ^ 32) 0, 0, 0, word (2 ^ 63) 0].getD k 0)
    (hcap : ∀ k, 9 ≤ k → k < 13 → σ (ins.getD k (.n (val% «verify_sig_lean_sphincs» "signer"))) = 0) :
    (1 ≤ n → σ (.n o) = (hcellLen [a, b, c, d, e, word (i * 2 ^ 24) 0] 84).1) ∧
      (2 ≤ n → σ (.n (o + 1)) = (hcellLen [a, b, c, d, e, word (i * 2 ^ 24) 0] 84).2) := by
  have hk := hK.atom (List.mem_singleton_self _)
  obtain ⟨hl, -, O, hk, hw⟩ := keccak_holds_full hk
  have hget : ∀ k : Fin 13, cells13 (ins.map σ) k = σ (ins.getD k.val (.n (val% «verify_sig_lean_sphincs» "signer"))) := fun k => by
    simp only [cells13, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  have hpad : padCells [a, b, c, d, e, word (i * 2 ^ 24) 0] 84 =
      [a, b, c, d, e, word (i * 2 ^ 24 + 2 ^ 32) 0, 0, 0, word (2 ^ 63) 0] := by
    rw [padCells_six, word_ctr_pad hi]
  have := keccak_one (cells := [a, b, c, d, e, word (i * 2 ^ 24) 0]) (len := 84) (by simp)
    (by simp [RATE_256])
    (fun j hj => by
      simp only [cellsBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [show cellBytes a ++ (cellBytes b ++ (cellBytes c ++ (cellBytes d ++ (cellBytes e ++
          cellBytes (word (i * 2 ^ 24) 0))))) = (cellBytes a ++ cellBytes b ++ cellBytes c ++
          cellBytes d ++ cellBytes e) ++ cellBytes (word (i * 2 ^ 24) 0) by simp,
        getD_append_right' (by simp [cellBytes_eq_leBytes, leBytes]; omega)]
      exact cellBytes_ctr_getD hi (by simp [cellBytes_eq_leBytes, leBytes]; omega))
    (fun k hk => by rw [hget, hpad]; exact hrate k hk)
    (fun k hk => by rw [hget]; exact hcap k hk k.isLt) hk
  rw [hcellLen, ← this.2]
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · simpa [runV] using hw 0 (by simp [runV]; omega)
  · simpa [runV] using hw 1 (by simp [runV]; omega)

/-! ## `H_msg` -/

/-- The cells `H_msg`'s call `i` hashes, 84 bytes of them: `R`, `PK.seed`, `PK.root`, `M`'s two cells
and the counter's cell, `BE_32(i)` (`i · 2^24` for `i < 256`). -/
def hmsgCells (σ : Val) (i : Nat) : List E :=
  [σ sRand, σ sPP, σ sRoot, σ sM0, σ sM1, word (i * 2 ^ 24) 0]

/-- **`H_msg`'s two calls, sound**: the padding run, and each call's outputs the digest halves of
its 84 bytes. -/
theorem sDigests_sound (h : AtomsHold rd σ sDigests) :
    PadOK σ sPad ∧ (σ sHm0, σ sHm0b) = hcellLen (hmsgCells σ 0) 84 ∧
      σ sHm1 = (hcellLen (hmsgCells σ 1) 84).1 := by
  have c : ∀ (k : Nat) (w : E), Stmt.atom (.const (.n k) w) ∈ sDigests → σ (.n k) = w :=
    fun k w hm => h.atom hm
  have cp : ∀ (k : Nat) (v : V), Stmt.atom (.copy (.n k) v) ∈ sDigests → σ (.n k) = σ v :=
    fun k v hm => h.atom hm
  have p0 := c 12 (word 1 0) (by simp [sDigests, padRun, sPad, cst, List.range_succ])
  have p1 := c 13 (word 0 0) (by simp [sDigests, padRun, sPad, cst, List.range_succ])
  have p2 := c 14 (word 0 0) (by simp [sDigests, padRun, sPad, cst, List.range_succ])
  have p3 := c 15 (word 0 0) (by simp [sDigests, padRun, sPad, cst, List.range_succ])
  have p4 := c 16 (word 0 0) (by simp [sDigests, padRun, sPad, cst, List.range_succ])
  rw [word_zero] at p1 p2 p3 p4
  have hp : PadOK σ sPad := ⟨p0, p1, p2, p3, p4⟩
  have k0 := c 8 (word (2 ^ 32) 0) (by simp [sDigests, cst])
  have k1 := c 9 (word 0 0) (by simp [sDigests, cst])
  have k2 := c 10 (word 0 0) (by simp [sDigests, cst])
  have k3 := c 11 (word (2 ^ 63) 0) (by simp [sDigests, cst])
  have k4 := c 19 (word (2 ^ 24) 0) (by simp [sDigests, cst])
  have k5 := c 20 (word (2 ^ 32) 0) (by simp [sDigests, cst])
  have k6 := c 24 (word 0 0) (by simp [sDigests, cst])
  have k7 := c 25 (word 0 0) (by simp [sDigests, cst])
  have k8 := c 26 (word (2 ^ 63) 0) (by simp [sDigests, cst])
  have a32 : σ (.n (val% «verify_sig_lean_sphincs» "s8#2")) = σ (.n (val% «verify_sig_lean_sphincs» "s8#0")) + σ (.n (val% «verify_sig_lean_sphincs» "s8#1")) := h.atom (a := .add (.n (val% «verify_sig_lean_sphincs» "s8#2")) _ _) (by simp [sDigests, addS])
  have c7 := cp 7 sM1 (by simp [sDigests, copyS])
  have c33 := cp 22 sM1 (by simp [sDigests, copyS])
  have c34 := cp 23 (.n (val% «verify_sig_lean_sphincs» "s8#2")) (by simp [sDigests, copyS])
  have w1 : σ (.n (val% «verify_sig_lean_sphincs» "s8#2")) = word (1 * 2 ^ 24 + 2 ^ 32) 0 := by
    have e := word_ctr_pad (i := 1) (by norm_num)
    rw [one_mul] at e
    rw [a32, k4, k5, e, one_mul]
  rw [word_zero] at k1 k2 k6 k7
  refine ⟨hp, ?_, ?_⟩
  · obtain ⟨e1, e2⟩ := kec84_sound (ins := sHIns 7) (o := 17) (n := 2) (i := 0) (a := σ sRand)
      (b := σ sPP) (c := σ sRoot) (d := σ sM0) (e := σ sM1) (by norm_num)
      (h.sub fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; simp [sDigests])
      (fun k hk => by interval_cases k <;> simp [sHIns, c7, k0, k1, k2, k3])
      (fun k h1 h2 => by interval_cases k <;> simp [sHIns, sPad, p1, p2, p3, p4])
    exact Prod.ext (e1 (by norm_num)) (e2 (by norm_num))
  · exact (kec84_sound (ins := sHIns 22) (o := 27) (n := 1) (i := 1) (a := σ sRand)
      (b := σ sPP) (c := σ sRoot) (d := σ sM0) (e := σ sM1) (by norm_num)
      (h.sub fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; simp [sDigests])
      (fun k hk => by interval_cases k <;> simp [sHIns, c33, c34, w1, k6, k7, k8])
      (fun k h1 h2 => by interval_cases k <;> simp [sHIns, sPad, p1, p2, p3, p4])).1 le_rfl

/-! ## The message -/

theorem word_eq128 {a b : Nat} (ha : a < 2 ^ 64) :
    word a b = eOfNat128 (a + 2 ^ 64 * b) := by
  unfold word eOfNat128
  rw [← K.ofBits_mod (a + 2 ^ 64 * b), show (a + 2 ^ 64 * b) % 2 ^ 64 = a by omega,
    show (a + 2 ^ 64 * b) / 2 ^ 64 = b by omega]

/-- **The message, sound**: the claim's keys and its message's two cells loaded. -/
theorem sMsg_sound (h : AtomsHold rd σ sMsg) :
    LoadHolds rd (σ (.n (val% «verify_sig_lean_sphincs» "signer"))) 0 (σ sPP) ∧ LoadHolds rd (σ (.n (val% «verify_sig_lean_sphincs» "signer"))) 1 (σ sRoot) ∧
      LoadHolds rd (σ (.n (val% «verify_sig_lean_sphincs» "signer"))) 2 (σ sM0) ∧ LoadHolds rd (σ (.n (val% «verify_sig_lean_sphincs» "signer"))) 3 (σ sM1) :=
  ⟨h.atom (a := .load _ _ _) (by simp [sMsg, loadS]), h.atom (a := .load _ _ _) (by simp [sMsg, loadS]),
    h.atom (a := .load _ _ _) (by simp [sMsg, loadS]), h.atom (a := .load _ _ _) (by simp [sMsg, loadS])⟩

/-! ## The check -/

theorem bitE_testBit (T k : Nat) : bitE (T.testBit k) = eOfNat (T / 2 ^ k % 2) := by
  rw [bitE_eq, Nat.toNat_testBit]

/-- The top leaf's low byte is the digest's byte 31. -/
theorem layerLeaf2_low (T : Nat) : layerLeafN T 2 % 2 ^ 8 = byteN T 31 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, testBit_layerLeafN, testBit_byteN]
  by_cases hj : j < 8
  · simp [hj, sLeafLen, sLeafOff, leafPos, show j < 10 by omega, show ¬ 16 + j < 8 by omega,
      show ¬ 16 + j < 16 by omega, show 16 + j < 24 by omega]
    congr 1; omega
  · simp [hj]

/-- The top leaf's two high bits are the digest's byte 30's low two. -/
theorem layerLeaf2_high (T : Nat) : layerLeafN T 2 >>> 8 = T / 2 ^ 240 % 2 ^ 2 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_shiftRight, testBit_layerLeafN, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < 2
  · simp [hj, sLeafLen, sLeafOff, leafPos, show 8 + j < 10 by omega, show ¬ 16 + (8 + j) < 8 by omega,
      show ¬ 16 + (8 + j) < 16 by omega, show ¬ 16 + (8 + j) < 24 by omega]
    congr 1; omega
  · simp [hj, sLeafLen, show ¬ 8 + j < 10 by omega]

/-- The middle and bottom leaves are the second call's two low bytes. -/
theorem layerLeaf01 (T : Nat) : 2 ^ 8 * layerLeafN T 0 + layerLeafN T 1 = T / 2 ^ 256 % 2 ^ 16 := by
  have h1 : layerLeafN T 1 < 2 ^ 8 := by simpa [sLeafLen] using layerLeafN_lt T 1
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < 8
  · simp only [hj, ↓reduceIte, testBit_layerLeafN]
    simp [sLeafLen, sLeafOff, leafPos, hj, show j < 16 by omega, show ¬ 8 + j < 8 by omega,
      show 8 + j < 16 by omega]
    congr 1; omega
  · simp only [hj, ↓reduceIte, testBit_layerLeafN]
    by_cases hj16 : j < 16
    · simp [sLeafLen, sLeafOff, leafPos, hj16, show j - 8 < 8 by omega]
      congr 1; omega
    · simp [sLeafLen, hj16, show ¬ j - 8 < 8 by omega]

theorem word_y_inv' : word 2 1 = y⁻¹ := by rw [y_inv]; rfl

/-- **The second call's low bytes**: its cell, the bytes `l` and the unused bytes `N` times `g^16`
checked into `K` after `y⁻¹`. -/
theorem high_low_bytes {x : E} {l N : Nat} (hl : l < 2 ^ 16)
    (hK : IsInK ((x + eOfNat l + eOfNat (2 ^ 16 * N)) * word 2 1)) : cellNat x % 2 ^ 16 = l := by
  rw [word_y_inv', eq_ofLimbs x, eOfNat_eq_ofLimbs, eOfNat_eq_ofLimbs, add_limbs, add_limbs,
    ofLimbs_mul_y_inv, isInK_ofLimbs_iff] at hK
  have h0 : x.limb 0 = K.ofBits l + K.ofBits (2 ^ 16 * N) := by
    rw [add_assoc] at hK
    exact (add_eq_zero_iff_eq_neg.mp hK).trans (CharTwo.neg_eq _)
  rw [cellNat, h0, ← K.ofBits_xor, Nat.xor_comm, two_pow_mul_xor hl, kToNat_ofBits]
  omega

/-- The tree index's high byte's six unused bits, folded most significant first. -/
def padV (b : Nat) : V := if b = 0 then .n (val% «verify_sig_lean_sphincs» "bits1[119]") else .n (1280 + 3 * (b - 1) + 2)

theorem sPadBits_sound {T : Nat} (hb : BitsAt σ T) (h : AtomsHold rd σ sPadBits) :
    ∀ b ≤ 5, σ (padV b) = eOfNat (T / 2 ^ (247 - b) % 2 ^ (b + 1))
  | 0, _ => by
      rw [show padV 0 = .n (val% «verify_sig_lean_sphincs» "bits1[119]") from rfl, hb 247 (by norm_num), bitE_testBit]
      norm_num
  | b + 1, hb5 => by
      have ih := sPadBits_sound hb h b (by omega)
      have mem : ∀ x ∈ [cst (1280 + 3 * b) (word 2 0),
          mulS (.n (1280 + 3 * b + 1)) (.n (if b = 0 then 275 else 1280 + 3 * b - 1)) (.n (1280 + 3 * b)),
          addS (.n (1280 + 3 * b + 2)) (.n (274 - b)) (.n (1280 + 3 * b + 1))], x ∈ sPadBits := fun x hx =>
        List.mem_flatMap.mpr ⟨b, List.mem_range.mpr (by omega), hx⟩
      have k : σ (.n (1280 + 3 * b)) = word 2 0 := h.atom (a := .const _ _) (mem _ (by simp [cst]))
      have m : σ (.n (1280 + 3 * b + 1)) = σ (padV b) * σ (.n (1280 + 3 * b)) := by
        have := h.atom (a := .mul _ _ _) (mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        rw [this]
        congr 2
        unfold padV
        split_ifs <;> first | rfl | (congr 1; omega)
      have a : σ (.n (1280 + 3 * b + 2)) = σ (.n (274 - b)) + σ (.n (1280 + 3 * b + 1)) :=
        h.atom (a := .add _ _ _) (mem _ (by simp [addS]))
      have hP : T / 2 ^ (247 - b) % 2 ^ (b + 1) < 2 ^ 6 :=
        lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [show padV (b + 1) = .n (1280 + 3 * b + 2) by simp [padV], a, m, k, ih, word_two, mul_comm,
        Value.gen_mul_eOfNat (by omega), show 274 - b = 28 + (246 - b) by omega, hb _ (by omega),
        bitE_testBit, add_comm, show 2 * (T / 2 ^ (247 - b) % 2 ^ (b + 1)) =
          2 ^ 1 * (T / 2 ^ (247 - b) % 2 ^ (b + 1)) by ring,
        Value.eOfNat_add_of_lt (s := 1) (r := T / 2 ^ (246 - b) % 2) (by omega)]
      congr 1
      rw [show 247 - (b + 1) = 246 - b by omega, show b + 1 + 1 = 1 + (b + 1) by ring,
        mod_split (T / 2 ^ (246 - b)) 1 (b + 1), Nat.div_div_eq_div_mul, ← pow_add,
        show 246 - b + 1 = 247 - b by omega, pow_one]

theorem lval_at {T : Nat} (hl : LValsAt σ T) {l z i : Nat} (hl3 : l < 3) (hz : z < sLeafLen l)
    (hi : i = 8 * l + z) : σ (sLVal i) = eOfNat (layerLeafN T l >>> z) := by
  subst hi; exact hl l hl3 z hz

/-- The check's statements before `d0[0] = md0`: the tree's middle byte, the unused bits. -/
def sCheckA : List Stmt :=
  [cst 1277 (word 256 0), mulS (.n (val% «verify_sig_lean_sphincs» "tree_mid~1")) (sLVal 24) (.n (val% «verify_sig_lean_sphincs» "tree_mid~0")), addS sTreeMid (sLVal 16) (.n (val% «verify_sig_lean_sphincs» "tree_mid~1"))] ⧺
    sPadBits

/-- `d0[0] = md0 + corr0` and `md1 + corr1`: the places `vals` carries taken out. -/
def sCheckCorr : List Stmt :=
  [cst 1295 corr0W, addS sHm0 sMd0.2.2 (.n (val% «verify_sig_lean_sphincs» "s33#0")), cst 1296 corr1W, addS (.n (val% «verify_sig_lean_sphincs» "s34#1")) sMd1.2.2 (.n (val% «verify_sig_lean_sphincs» "s34#0"))]

/-- Between `d0[0] = md0 + corr0` and `d0[1] = …`: the tree index's two high bytes placed. -/
def sCheckB : List Stmt :=
  [cst 1298 (word 4 0), mulS (.n (val% «verify_sig_lean_sphincs» "s34#3")) (.n (val% «verify_sig_lean_sphincs» "pad@5")) (.n (val% «verify_sig_lean_sphincs» "s34#2")), addS (.n (val% «verify_sig_lean_sphincs» "s34#4")) (sLVal 24) (.n (val% «verify_sig_lean_sphincs» "s34#3")),
    cst 1301 (pw 112), mulS (.n (val% «verify_sig_lean_sphincs» "s34#6")) (.n (val% «verify_sig_lean_sphincs» "s34#4")) (.n (val% «verify_sig_lean_sphincs» "s34#5")), addS (.n (val% «verify_sig_lean_sphincs» "s34#7")) (.n (val% «verify_sig_lean_sphincs» "s34#1")) (.n (val% «verify_sig_lean_sphincs» "s34#6")),
    cst 1304 (pw 120), mulS (.n (val% «verify_sig_lean_sphincs» "s34#9")) sTreeMid (.n (val% «verify_sig_lean_sphincs» "s34#8"))]

/-- After the unused bytes: the second call's high lane. -/
def sCheckC : List Stmt :=
  [addS (.n (val% «verify_sig_lean_sphincs» "high~0")) sHm1 (sLVal 8), cst 1364 (word 256 0), mulS (.n (val% «verify_sig_lean_sphincs» "high~2")) (sLVal 0) (.n (val% «verify_sig_lean_sphincs» "high~1")),
    addS (.n (val% «verify_sig_lean_sphincs» "high~3")) (.n (val% «verify_sig_lean_sphincs» "high~0")) (.n (val% «verify_sig_lean_sphincs» "high~2")), cst 1367 (word 65536 0),
    mulS (.n (val% «verify_sig_lean_sphincs» "high~5")) sUnused.2.2 (.n (val% «verify_sig_lean_sphincs» "high~4")), addS (.n (val% «verify_sig_lean_sphincs» "high~6")) (.n (val% «verify_sig_lean_sphincs» "high~3")) (.n (val% «verify_sig_lean_sphincs» "high~5")),
    cst 1370 (word 2 1), mulS (.n (val% «verify_sig_lean_sphincs» "high")) (.n (val% «verify_sig_lean_sphincs» "high~6")) (.n (val% «verify_sig_lean_sphincs» "high~7"))]

theorem sCheck_split : sCheck = sCheckA ++ sCheckCorr ++ sCheckB ++
    [addS sHm0b (.n (val% «verify_sig_lean_sphincs» "s34#7")) (.n (val% «verify_sig_lean_sphincs» "s34#9")), hintW "sp_unused" (runV 1306 6)] ++ sUnused.1 ++ sCheckC ⧺
    [.atom (.assertInK (.n (val% «verify_sig_lean_sphincs» "high")) sUnused.2.2)] := by
  simp [sCheck, sCheckA, sCheckCorr, sCheckB, sCheckC]

theorem lval_16 {T : Nat} (hl : LValsAt σ T) : σ (sLVal 16) = eOfNat (layerLeafN T 2) := by
  simpa using lval_at hl (l := 2) (z := 0) (by norm_num) (by simp [sLeafLen]) rfl

theorem lval_24 {T : Nat} (hl : LValsAt σ T) : σ (sLVal 24) = eOfNat (layerLeafN T 2 >>> 8) :=
  lval_at hl (l := 2) (z := 8) (by norm_num) (by simp [sLeafLen]) rfl

theorem lval_8 {T : Nat} (hl : LValsAt σ T) : σ (sLVal 8) = eOfNat (layerLeafN T 1) := by
  simpa using lval_at hl (l := 1) (z := 0) (by norm_num) (by simp [sLeafLen]) rfl

theorem lval_0 {T : Nat} (hl : LValsAt σ T) : σ (sLVal 0) = eOfNat (layerLeafN T 0) := by
  simpa using lval_at hl (l := 0) (z := 0) (by norm_num) (by simp [sLeafLen]) rfl

/-- **The tree's middle byte and the unused bits.** -/
theorem sCheckA_sound {T : Nat} (hb : BitsAt σ T) (hl : LValsAt σ T) (h : AtomsHold rd σ sCheckA) :
    σ sTreeMid = eOfNat (byteN T 31) ∧ σ (.n (val% «verify_sig_lean_sphincs» "pad@5")) = eOfNat (T / 2 ^ 242 % 2 ^ 6) := by
  have hA := h.left
  have hL2 : layerLeafN T 2 < 2 ^ 10 := by simpa [sLeafLen] using layerLeafN_lt T 2
  refine ⟨?_, ?_⟩
  · have k : σ (.n (val% «verify_sig_lean_sphincs» "tree_mid~0")) = word 256 0 := hA.atom (a := .const _ _) (by simp [cst])
    have m : σ (.n (val% «verify_sig_lean_sphincs» "tree_mid~1")) = σ (sLVal 24) * σ (.n (val% «verify_sig_lean_sphincs» "tree_mid~0")) := hA.atom (a := .mul _ _ _) (by simp [mulS])
    have a : σ sTreeMid = σ (sLVal 16) + σ (.n (val% «verify_sig_lean_sphincs» "tree_mid~1")) := hA.atom (a := .add sTreeMid _ _) (by simp [addS])
    rw [a, m, k, lval_16 hl, lval_24 hl, word_eq_eOfNat, show (256 : Nat) = 2 ^ 8 by norm_num, mul_comm,
      Value.eOfNat_two_pow_mul (by rw [Nat.shiftRight_eq_div_pow]; omega), eOfNat_low, layerLeaf2_low]
  · have pad := sPadBits_sound hb h.right 5 le_rfl
    rw [show padV 5 = .n (val% «verify_sig_lean_sphincs» "pad@5") from rfl] at pad
    simpa using pad

/-- **The tree index's two high bytes placed**: with `md1`, the first call's second cell. -/
theorem sCheckB_sound {T : Nat} (hl : LValsAt σ T) (tm : σ sTreeMid = eOfNat (byteN T 31))
    (pad : σ (.n (val% «verify_sig_lean_sphincs» "pad@5")) = eOfNat (T / 2 ^ 242 % 2 ^ 6))
    (h1 : σ (.n (val% «verify_sig_lean_sphincs» "s34#1")) = eOfNat128 (T / 2 ^ 128 % 2 ^ 112)) (hB : AtomsHold rd σ sCheckB) :
    σ (.n (val% «verify_sig_lean_sphincs» "s34#7")) + σ (.n (val% «verify_sig_lean_sphincs» "s34#9")) = eOfNat128 (T / 2 ^ 128 % 2 ^ 128) := by
  have k6 : σ (.n (val% «verify_sig_lean_sphincs» "s34#2")) = word 4 0 := hB.atom (a := .const _ _) (by simp [sCheckB, cst])
  have m7 : σ (.n (val% «verify_sig_lean_sphincs» "s34#3")) = σ (.n (val% «verify_sig_lean_sphincs» "pad@5")) * σ (.n (val% «verify_sig_lean_sphincs» "s34#2")) := hB.atom (a := .mul _ _ _) (by simp [sCheckB, mulS])
  have a8 : σ (.n (val% «verify_sig_lean_sphincs» "s34#4")) = σ (sLVal 24) + σ (.n (val% «verify_sig_lean_sphincs» "s34#3")) := hB.atom (a := .add _ _ _) (by simp [sCheckB, addS])
  have k9 : σ (.n (val% «verify_sig_lean_sphincs» "s34#5")) = pw 112 := hB.atom (a := .const _ _) (by simp [sCheckB, cst])
  have m0 : σ (.n (val% «verify_sig_lean_sphincs» "s34#6")) = σ (.n (val% «verify_sig_lean_sphincs» "s34#4")) * σ (.n (val% «verify_sig_lean_sphincs» "s34#5")) := hB.atom (a := .mul _ _ _) (by simp [sCheckB, mulS])
  have a1 : σ (.n (val% «verify_sig_lean_sphincs» "s34#7")) = σ (.n (val% «verify_sig_lean_sphincs» "s34#1")) + σ (.n (val% «verify_sig_lean_sphincs» "s34#6")) := hB.atom (a := .add _ _ _) (by simp [sCheckB, addS])
  have k2 : σ (.n (val% «verify_sig_lean_sphincs» "s34#8")) = pw 120 := hB.atom (a := .const _ _) (by simp [sCheckB, cst])
  have m3 : σ (.n (val% «verify_sig_lean_sphincs» "s34#9")) = σ sTreeMid * σ (.n (val% «verify_sig_lean_sphincs» "s34#8")) := hB.atom (a := .mul _ _ _) (by simp [sCheckB, mulS])
  have b30 : σ (.n (val% «verify_sig_lean_sphincs» "s34#4")) = eOfNat (byteN T 30) := by
    rw [a8, m7, k6, pad, lval_24 hl, layerLeaf2_high, word_eq_eOfNat, show (4 : Nat) = 2 ^ 2 by norm_num,
      mul_comm, Value.eOfNat_two_pow_mul (by omega), add_comm,
      Value.eOfNat_add_of_lt (Nat.mod_lt _ (by norm_num))]
    congr 1
    unfold byteN
    have e : T / 2 ^ 242 = T / 2 ^ 240 / 4 := by rw [Nat.div_div_eq_div_mul]; norm_num
    rw [e, show 8 * 30 = 240 by norm_num]
    generalize T / 2 ^ 240 = X
    omega
  have e41 : σ (.n (val% «verify_sig_lean_sphincs» "s34#7")) = eOfNat128 (T / 2 ^ 128 % 2 ^ 120) := by
    rw [a1, m0, b30, k9, h1, pw_mul (by norm_num) (by have := byteN_lt T 30; norm_num; omega),
      eOfNat128_add_shift (Nat.mod_lt _ (by positivity)), show (120 : Nat) = 112 + 8 by norm_num,
      mod_split (T / 2 ^ 128) 112 8, Nat.div_div_eq_div_mul, ← pow_add, byteN, Nat.add_comm]
  rw [e41, m3, k2, tm, pw_mul (by norm_num) (by have := byteN_lt T 31; norm_num; omega),
    eOfNat128_add_shift (Nat.mod_lt _ (by positivity)), show (128 : Nat) = 120 + 8 by norm_num,
    mod_split (T / 2 ^ (120 + 8)) 120 8, Nat.div_div_eq_div_mul, ← pow_add, byteN, Nat.add_comm]

/-- **The second call's high lane**: its cell, the leaves' bytes and the unused bytes `N`, times
`y⁻¹`. -/
theorem sCheckC_sound {T N : Nat} (hl : LValsAt σ T) (hN : σ sUnused.2.2 = eOfNat N) (hN48 : N < 2 ^ 48)
    (hC : AtomsHold rd σ sCheckC) :
    σ (.n (val% «verify_sig_lean_sphincs» "high")) = (σ sHm1 + eOfNat (T / 2 ^ 256 % 2 ^ 16) + eOfNat (2 ^ 16 * N)) * word 2 1 := by
  have hL1 : layerLeafN T 1 < 2 ^ 8 := by simpa [sLeafLen] using layerLeafN_lt T 1
  have hL0 : layerLeafN T 0 < 2 ^ 8 := by simpa [sLeafLen] using layerLeafN_lt T 0
  have a01 : σ (.n (val% «verify_sig_lean_sphincs» "high~0")) = σ sHm1 + σ (sLVal 8) := hC.atom (a := .add _ _ _) (by simp [sCheckC, addS])
  have k02 : σ (.n (val% «verify_sig_lean_sphincs» "high~1")) = word 256 0 := hC.atom (a := .const _ _) (by simp [sCheckC, cst])
  have m03 : σ (.n (val% «verify_sig_lean_sphincs» "high~2")) = σ (sLVal 0) * σ (.n (val% «verify_sig_lean_sphincs» "high~1")) := hC.atom (a := .mul _ _ _) (by simp [sCheckC, mulS])
  have a04 : σ (.n (val% «verify_sig_lean_sphincs» "high~3")) = σ (.n (val% «verify_sig_lean_sphincs» "high~0")) + σ (.n (val% «verify_sig_lean_sphincs» "high~2")) := hC.atom (a := .add _ _ _) (by simp [sCheckC, addS])
  have k05 : σ (.n (val% «verify_sig_lean_sphincs» "high~4")) = word 65536 0 := hC.atom (a := .const _ _) (by simp [sCheckC, cst])
  have m06 : σ (.n (val% «verify_sig_lean_sphincs» "high~5")) = σ sUnused.2.2 * σ (.n (val% «verify_sig_lean_sphincs» "high~4")) := hC.atom (a := .mul _ _ _) (by simp [sCheckC, mulS])
  have a07 : σ (.n (val% «verify_sig_lean_sphincs» "high~6")) = σ (.n (val% «verify_sig_lean_sphincs» "high~3")) + σ (.n (val% «verify_sig_lean_sphincs» "high~5")) := hC.atom (a := .add _ _ _) (by simp [sCheckC, addS])
  have k08 : σ (.n (val% «verify_sig_lean_sphincs» "high~7")) = word 2 1 := hC.atom (a := .const _ _) (by simp [sCheckC, cst])
  have m09 : σ (.n (val% «verify_sig_lean_sphincs» "high")) = σ (.n (val% «verify_sig_lean_sphincs» "high~6")) * σ (.n (val% «verify_sig_lean_sphincs» "high~7")) := hC.atom (a := .mul _ _ _) (by simp [sCheckC, mulS])
  rw [m09, k08, a07, m06, k05, a04, m03, k02, a01, lval_8 hl, lval_0 hl, hN, word_eq_eOfNat, word_eq_eOfNat,
    show (256 : Nat) = 2 ^ 8 by norm_num, show (65536 : Nat) = 2 ^ 16 by norm_num,
    mul_comm (eOfNat (layerLeafN T 0)), Value.eOfNat_two_pow_mul (by omega), mul_comm (eOfNat N),
    Value.eOfNat_two_pow_mul (by omega), add_assoc (σ sHm1), add_comm (eOfNat (layerLeafN T 1)),
    Value.eOfNat_add_of_lt hL1, layerLeaf01]
  rfl

/-- **The check, sound**: the first call's cells are the digest's bytes `0 … 31` the bits spell,
the second call's low two bytes its bytes `32`, `33`. -/
theorem sCheck_sound {κ : Nat} (hκ : κ ≤ 32) {L : MemoryImage κ} (hbb : ByteBits L.read (σ (.n (val% «verify_sig_lean_sphincs» "byte_bits"))))
    {T : Nat} (hb : BitsAt σ T) (hl : LValsAt σ T) (h0 : σ sMd0.2.2 + corr0W = eOfNat128 (T % 2 ^ 128))
    (h1 : σ sMd1.2.2 + corr1W = eOfNat128 (T / 2 ^ 128 % 2 ^ 112)) (h : AtomsHold L.read σ sCheck) :
    σ sTreeMid = eOfNat (byteN T 31) ∧ σ sHm0 = eOfNat128 (T % 2 ^ 128) ∧
      σ sHm0b = eOfNat128 (T / 2 ^ 128 % 2 ^ 128) ∧ cellNat (σ sHm1) % 2 ^ 16 = T / 2 ^ 256 % 2 ^ 16 := by
  rw [sCheck_split] at h
  have hK := h.right
  have hC := h.left.right
  have hU := h.left.left.right
  have hD := h.left.left.left.right
  have hB := h.left.left.left.left.right
  have hc := h.left.left.left.left.left.right
  have hA := h.left.left.left.left.left.left
  obtain ⟨tm, pad⟩ := sCheckA_sound hb hl hA
  refine ⟨tm, ?_, ?_, ?_⟩
  · have k : σ (.n (val% «verify_sig_lean_sphincs» "s33#0")) = corr0W := hc.atom (a := .const _ _) (by simp [sCheckCorr, cst])
    have a : σ sHm0 = σ sMd0.2.2 + σ (.n (val% «verify_sig_lean_sphincs» "s33#0")) := hc.atom (a := .add sHm0 _ _) (by simp [sCheckCorr, addS])
    rw [a, k, h0]
  · have k : σ (.n (val% «verify_sig_lean_sphincs» "s34#0")) = corr1W := hc.atom (a := .const _ _) (by simp [sCheckCorr, cst])
    have a : σ (.n (val% «verify_sig_lean_sphincs» "s34#1")) = σ sMd1.2.2 + σ (.n (val% «verify_sig_lean_sphincs» "s34#0")) :=
      hc.atom (a := .add (.n (val% «verify_sig_lean_sphincs» "s34#1")) _ _) (by simp [sCheckCorr, addS])
    have a4 : σ sHm0b = σ (.n (val% «verify_sig_lean_sphincs» "s34#7")) + σ (.n (val% «verify_sig_lean_sphincs» "s34#9")) := hD.atom (a := .add sHm0b _ _) (by simp [addS])
    rw [a4, sCheckB_sound hl tm pad (by rw [a, k, h1]) hB]
  · obtain ⟨N, hN, hNlt⟩ := sFromMarks_sound hκ hbb (b := 1306) (n := 6) (x := 1312) (by norm_num)
      (by norm_num) hU
    have hk : IsInK (σ (.n (val% «verify_sig_lean_sphincs» "high"))) := (hK.atom (a := .assertInK (.n (val% «verify_sig_lean_sphincs» "high")) sUnused.2.2) (by simp)).1
    rw [sCheckC_sound hl hN (by simpa using hNlt) hC] at hk
    exact high_low_bytes (Nat.mod_lt _ (by norm_num)) hk

/-! ## The block -/

/-- **What the digest block gives**: the digest's number `T` (`< 2^272`) whose bits the bit run
holds, every FORS leaf and layer leaf with their shifts, and the tree index's middle byte. -/
def DigestAt (σ : Val) (T : Nat) : Prop :=
  T < 2 ^ 272 ∧ BitsAt σ T ∧ FValsAt σ T ∧ LValsAt σ T ∧ σ sTreeMid = eOfNat (byteN T 31)

theorem DigestAt.mdBit {T : Nat} (h : DigestAt σ T) {p : Nat} (hp : p < 240) :
    σ (sMdBit p) = bitE (T.testBit (mdPos p)) := by
  rw [sMdBit_eq]; exact h.2.1 _ (by have := mdPos_lt hp; omega)

theorem DigestAt.leafBit {T : Nat} (h : DigestAt σ T) {b : Nat} (hb : b < 26) :
    σ (sLeafBit b) = bitE (T.testBit (leafPos b)) := by
  rw [sLeafBit_eq hb]; exact h.2.1 _ (leafPos_lt hb)

/-- The bytes `H_msg`'s call `i` hashes: `R | PK.seed | PK.root | M | BE_32(i)`, `M` the message
(its number), little endian, 84 bytes. -/
def hmsgBytes (R seed root : E) (M i : Nat) : List UInt8 :=
  cellBytes R ++ cellBytes seed ++ cellBytes root ++ leBytes M 32 ++ [0, 0, 0, UInt8.ofNat i]

/-- The digest's number from `H_msg`'s two calls: the first call's two cells and the second call's
low two bytes. -/
def hmsgNat (d0 d1 : E × E) : Nat := cellNat d0.1 + 2 ^ 128 * cellNat d0.2 + 2 ^ 256 * (cellNat d1.1 % 2 ^ 16)

/-- The message's number of its two cells. -/
def msgNat (c d : E) : Nat := cellNat c + 2 ^ 128 * cellNat d

theorem cells2_bytes (c d : E) : cellBytes c ++ cellBytes d = leBytes (msgNat c d) 32 := by
  rw [cellBytes_eq_leBytes, cellBytes_eq_leBytes, msgNat, show (32 : Nat) = 16 + 16 from rfl,
    show (2 : Nat) ^ 128 = 256 ^ 16 by norm_num,
    leBytes_add_mul _ _ _ _ (by have := cellNat_lt c; norm_num at this ⊢; omega)]

theorem ctr_bytes {i : Nat} (hi : i < 256) :
    (cellBytes (word (i * 2 ^ 24) 0)).take 4 = [0, 0, 0, UInt8.ofNat i] := by
  rw [cellBytes_eq_leBytes, word_eq_eOfNat, cellNat_eOfNat (by omega), ← leBytes_append _ 4 12,
    List.take_left' (by simp)]
  apply List.ext_getElem (by simp)
  intro n h1 h2
  rw [getElem_leBytes]
  have hn : n < 4 := by simpa using h1
  apply UInt8.toNat_inj.mp
  interval_cases n <;> simp <;> omega

theorem hmsg_take {R s r c d : E} {i : Nat} (hi : i < 256) :
    (cellsBytes [R, s, r, c, d, word (i * 2 ^ 24) 0]).take 84 = hmsgBytes R s r (msgNat c d) i := by
  have e : cellsBytes [R, s, r, c, d, word (i * 2 ^ 24) 0] =
      (cellBytes R ++ cellBytes s ++ cellBytes r ++ leBytes (msgNat c d) 32) ++
        cellBytes (word (i * 2 ^ 24) 0) := by
    rw [← cells2_bytes]; simp [cellsBytes]
  have hl : (cellBytes R ++ cellBytes s ++ cellBytes r ++ leBytes (msgNat c d) 32).length = 80 := by
    simp [cellBytes_eq_leBytes, leBytes]
  rw [e, show 84 = 80 + 4 from rfl, ← hl, List.take_length_add_append, hmsgBytes, ctr_bytes hi]

/-- **The message digest's block, sound**: the padding run; the claim's keys and message cells
loaded; and a number `T` whose bits and fields the block holds, `T` the digest `H_msg`'s two calls
give on `R | PK.seed | PK.root | M | BE_32(i)`. -/
theorem sDigestBlock_sound {κ : Nat} (hκ : κ ≤ 32) {L : MemoryImage κ}
    (hbb : ByteBits L.read (σ (.n (val% «verify_sig_lean_sphincs» "byte_bits")))) (h : AtomsHold L.read σ sDigestBlock) :
    PadOK σ sPad ∧ LoadHolds L.read (σ (.n (val% «verify_sig_lean_sphincs» "signer"))) 0 (σ sPP) ∧ LoadHolds L.read (σ (.n (val% «verify_sig_lean_sphincs» "signer"))) 1 (σ sRoot) ∧
      LoadHolds L.read (σ (.n (val% «verify_sig_lean_sphincs» "signer"))) 2 (σ sM0) ∧ LoadHolds L.read (σ (.n (val% «verify_sig_lean_sphincs» "signer"))) 3 (σ sM1) ∧
        ∃ T, DigestAt σ T ∧
          T = hmsgNat (digestHalves (keccak256ToLanes ⟨(hmsgBytes (σ sRand) (σ sPP) (σ sRoot)
              (msgNat (σ sM0) (σ sM1)) 0).toArray⟩))
            (digestHalves (keccak256ToLanes ⟨(hmsgBytes (σ sRand) (σ sPP) (σ sRoot)
              (msgNat (σ sM0) (σ sM1)) 1).toArray⟩)) := by
  have hCk : AtomsHold L.read σ sCheck := h.right
  have hMd : AtomsHold L.read σ sMdBytes := h.left.right
  have hLs : AtomsHold L.read σ sLeafShifts := h.left.left.right
  have hFs : AtomsHold L.read σ sForsFields := h.left.left.left.right
  have hBo : AtomsHold L.read σ sBooleans := h.left.left.left.left.right
  have hDg : AtomsHold L.read σ sDigests := h.left.left.left.left.left.left.right
  have hMs : AtomsHold L.read σ sMsg := h.left.left.left.left.left.left.left
  obtain ⟨hp, d0, d1⟩ := sDigests_sound hDg
  obtain ⟨lP, lR, l2, l3⟩ := sMsg_sound hMs
  set T := bitsOf σ 28 272 with hTdef
  have hT : T < 2 ^ 272 := bitsOf_lt' σ
  have hb := sBooleans_bitsAt hBo
  have hv := sForsFields_sound hb hFs
  have hl := sLeafShifts_sound hb hLs
  have m0 := sMd0_sound hv (hMd.left.left) hMd.left.right
  have m1 := sMd1_sound hv hMd.right
  obtain ⟨tm, c0, c1, c2⟩ := sCheck_sound hκ hbb hb hl m0 m1 hCk
  refine ⟨hp, lP, lR, l2, l3, T, ⟨hT, hb, hv, hl, tm⟩, ?_⟩
  rw [hcellLen, hmsgCells, hmsg_take (by norm_num)] at d0
  rw [hcellLen, hmsgCells, hmsg_take (by norm_num)] at d1
  rw [← d0, hmsgNat]
  dsimp only
  rw [← d1]
  rw [c0, c1, cellNat_eOfNat128 (Nat.mod_lt _ (by norm_num)), cellNat_eOfNat128 (Nat.mod_lt _ (by norm_num)),
    c2]
  omega

/-! ## EthLib's message digest -/

open EthLib.Cryptography.Sphincs (MessageDigest hMsg hMsgInput digestIndex digestLeaves msbBit
  msbField OtsKey)
open EthLib.Cryptography.Sphincs.Constants (DIGEST_BYTES FORS_HEIGHT FORS_TREES)

/-- A 256-bit message's 32 bytes are its number's, little endian. -/
theorem toList_bytesOfBits32 (m : BitVec 256) :
    (LeanSphincs.bytesOfBits 32 m).toList = leBytes m.toNat 32 := by
  rw [← bytesLE_eq 32 m]
  simp only [LeanSphincs.bytesOfBits, HashSig.littleEndianBytes, Vector.toList_ofFn]

theorem toBE_four_small {i : Nat} (hi : i < 256) :
    (EthLib.Base.ByteOrder.toBE 4 i).toList = [0, 0, 0, UInt8.ofNat i] := by
  rw [toBE_four, beWordAt_zero_of_lt hi]
  apply List.ext_getElem (by simp)
  intro n h1 h2
  rw [getElem_leBytes]
  have hn : n < 4 := by simpa using h1
  apply UInt8.toNat_inj.mp
  interval_cases n <;> simp <;> omega

/-- **`H_msg`'s input is `hmsgBytes`**: `R | PK.seed | PK.root | M | BE_32(i)` of cells and a
message. -/
theorem hmsgBytes_eq (R seed root : E) (msg : BitVec 256) {i : Nat} (hi : i < 256) :
    (hMsgInput (sd R) (sd seed) (sd root) (LeanSphincs.bytesOfBits 32 msg) i).data.toList =
      hmsgBytes R seed root msg.toNat i := by
  refine (EthLib.Cryptography.Sphincs.toList_data_hMsgInput (sd R) (sd seed) (sd root)
    (LeanSphincs.bytesOfBits 32 msg) i).trans ?_
  have hR : Vector.toList (n := EthLib.Cryptography.Sphincs.Constants.RANDOMIZER_LEN) (sd R) =
    cellBytes R := toList_sd R
  have hM : Vector.toList (n := EthLib.Cryptography.Sphincs.Constants.MESSAGE_LEN)
    (LeanSphincs.bytesOfBits 32 msg) = leBytes msg.toNat 32 := toList_bytesOfBits32 msg
  rw [hR, toList_sd, toList_sd, hM, toBE_four_small hi, hmsgBytes]

/-- The message digest of the number `T`: its 34 bytes, little endian. -/
def digestOf (T : Nat) : MessageDigest := Vector.ofFn fun i => UInt8.ofNat (T / 256 ^ i.val)

theorem toList_digestOf (T : Nat) : (digestOf T).toList = leBytes T 34 := by
  rw [digestOf, Vector.toList_ofFn]
  rfl

/-- The first 34 bytes of two hashes are the number `hmsgNat` of their halves. -/
theorem take_hmsg (k0 k1 : Lanes4) :
    ((k0.bytes ++ k1.bytes).toList).take 34 =
      leBytes (hmsgNat (digestHalves k0) (digestHalves k1)) 34 := by
  rw [Vector.toList_append, digestBytes_eq, digestBytes_eq, hmsgNat]
  have a := cellNat_lt (digestHalves k0).1
  have b := cellNat_lt (digestHalves k0).2
  generalize (digestHalves k0).1 = A at *
  generalize (digestHalves k0).2 = B at *
  generalize (digestHalves k1).1 = C
  generalize (digestHalves k1).2 = D
  rw [cellBytes_eq_leBytes, cellBytes_eq_leBytes, cellBytes_eq_leBytes, cellBytes_eq_leBytes,
    show cellNat A + 2 ^ 128 * cellNat B + 2 ^ 256 * (cellNat C % 2 ^ 16) =
      cellNat A + 256 ^ 16 * (cellNat B + 256 ^ 16 * (cellNat C % 256 ^ 2)) by ring_nf,
    show 34 = 16 + (16 + 2) from rfl, leBytes_add_mul _ _ _ _ (by norm_num at a ⊢; omega),
    leBytes_add_mul _ _ _ _ (by norm_num at b ⊢; omega), leBytes_mod,
    ← leBytes_append (cellNat C) 2 14,
    show 16 + (16 + 2) = (leBytes (cellNat A) 16).length + ((leBytes (cellNat B) 16).length +
      (leBytes (cellNat C) 2).length) by simp]
  simp only [List.append_assoc, List.take_length_add_append]
  rw [List.take_left' rfl]

theorem ofFn_two {α : Type} {n : Nat} (hn : n = 2) (f : Fin n → α) :
    List.ofFn f = [f ⟨0, by omega⟩, f ⟨1, by omega⟩] := by
  subst hn
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  rfl

/-- `H_msg` over Keccak-256 is the first 34 bytes of the hashes of its two inputs. -/
theorem toList_hMsg (rho : EthLib.Cryptography.Sphincs.Randomizer)
    (pkSeed pkRoot : EthLib.Cryptography.Sphincs.Digest) (mv : EthLib.Cryptography.Sphincs.Message)
    (b : Nat → List UInt8) (h : ∀ i, i < 2 → (hMsgInput rho pkSeed pkRoot mv i).data.toList = b i) :
    (hMsg sH rho pkSeed pkRoot mv).run.toList =
      (((keccak256ToLanes ⟨(b 0).toArray⟩).bytes
            ++ (keccak256ToLanes ⟨(b 1).toArray⟩).bytes).toList).take 34 := by
  rw [EthLib.Cryptography.Sphincs.hMsg_run, EthLib.Cryptography.Sphincs.toList_trunc,
    Vector.toList_append]
  have hc : ∀ i, i < 2 → sF (hMsgInput rho pkSeed pkRoot mv i)
    = (keccak256ToLanes ⟨(b i).toArray⟩).bytes :=
    fun i hi => by rw [byteArray_eq_mk (h i hi), sF_bytes]
  simp only [Vector.toList, Vector.flatten, Array.toList_flatten, Array.toList_map,
    Vector.toArray_ofFn, Array.toList_ofFn]
  rw [ofFn_two (n := EthLib.Cryptography.Sphincs.Constants.DIGEST_CALLS) rfl]
  dsimp only
  rw [hc 0 (by norm_num), hc 1 (by norm_num)]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

/-- **EthLib's message digest, from cells**: `H_msg` of the randomizer, the key and the message
is the number `hmsgNat` of `H_msg`'s two calls on `hmsgBytes`. -/
theorem hmsgDigest_cells (R seed root : E) (msg : BitVec 256) :
    (hMsg sH (sd R) (sd seed) (sd root) (LeanSphincs.bytesOfBits 32 msg)).run =
      digestOf (hmsgNat (digestHalves
            (keccak256ToLanes ⟨(hmsgBytes R seed root msg.toNat 0).toArray⟩))
        (digestHalves (keccak256ToLanes ⟨(hmsgBytes R seed root msg.toNat 1).toArray⟩))) :=
  Vector.toList_inj.mp ((toList_hMsg _ _ _ _ _ fun _ hi => hmsgBytes_eq R seed root msg
    (by omega)).trans (by rw [toList_digestOf, take_hmsg]))

/-! ## Algorithm 19: the digest's fields -/

/-- **EthLib's byte `p` is `T`'s.** -/
theorem toNat_getElem_digestOf (T : Nat) {p : Nat} (hp : p < DIGEST_BYTES) :
    ((digestOf T)[p]'hp).toNat = byteN T p := by
  rw [digestOf, Vector.getElem_ofFn, toNat_uint8_ofNat, byteN, pow_mul]
  norm_num

/-- **EthLib's bit `p`, most significant first, is `T`'s bit `mdPos p`.** -/
theorem msbBit_digestOf (T : Nat) {p : Nat} (hp : p < 272) :
    msbBit (digestOf T) p = (T.testBit (mdPos p)).toNat := by
  have h8 : p / 8 < DIGEST_BYTES := by show p / 8 < 34; omega
  rw [msbBit, Vector.getElem?_eq_getElem h8, Option.getD_some, toNat_getElem_digestOf T h8,
    Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit, mdPos, testBit_byteN]
  simp [show 7 - p % 8 < 8 by omega]

/-- **EthLib's FORS leaves are `forsLeafN`** (`base_2b`, Algorithm 19). -/
theorem digestLeaves_digestOf (T : Nat) (c : Fin FORS_TREES) :
    ((digestLeaves (digestOf T))[c]).val = forsLeafN T c.val := by
  have hc : c.val < 24 := c.isLt
  have hb : ∀ j < 10, msbBit (digestOf T) (10 * c.val + j) =
      (T.testBit (mdPos (10 * c.val + j))).toNat := fun j _ => msbBit_digestOf T (by omega)
  have hl := forsLeafN_lt T c.val
  simp only [digestLeaves, Fin.getElem_fin, Vector.getElem_ofFn]
  show msbField (digestOf T) (10 * c.val) 10 = _
  simp only [msbField, List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  rw [hb 0 (by norm_num), hb 1 (by norm_num), hb 2 (by norm_num), hb 3 (by norm_num), hb 4 (by norm_num),
    hb 5 (by norm_num), hb 6 (by norm_num), hb 7 (by norm_num), hb 8 (by norm_num), hb 9 (by norm_num)]
  simp only [forsLeafN, bitsVal, Nat.add_zero] at hl ⊢
  simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, Nat.add_zero] at hl ⊢
  norm_num at hl ⊢
  omega

/-- The index `idx` the digest picks: its layers' leaves, bottom first, eight bits each below the
top's ten. -/
def indexN (T : Nat) : Nat := layerLeafN T 0 + 2 ^ 8 * layerLeafN T 1 + 2 ^ 16 * layerLeafN T 2

theorem layerLeafN_bytes {T : Nat} :
    layerLeafN T 0 = byteN T 33 ∧ layerLeafN T 1 = byteN T 32 ∧
      layerLeafN T 2 = byteN T 31 + 2 ^ 8 * (byteN T 30 % 4) := by
  have h01 := layerLeaf01 T
  have hlo := layerLeaf2_low T
  have hhi := layerLeaf2_high T
  have l0 : layerLeafN T 0 < 2 ^ 8 := by simpa [sLeafLen] using layerLeafN_lt T 0
  have l1 : layerLeafN T 1 < 2 ^ 8 := by simpa [sLeafLen] using layerLeafN_lt T 1
  have l2 : layerLeafN T 2 < 2 ^ 10 := by simpa [sLeafLen] using layerLeafN_lt T 2
  have e33 : byteN T 33 = T / 2 ^ 256 / 2 ^ 8 % 2 ^ 8 := by
    rw [byteN, Nat.div_div_eq_div_mul, ← pow_add]
  have e31 : byteN T 30 % 4 = T / 2 ^ 240 % 2 ^ 2 := by
    rw [byteN, Nat.mod_mod_of_dvd _ (by norm_num)]; norm_num
  rw [Nat.shiftRight_eq_div_pow] at hhi
  refine ⟨?_, ?_, ?_⟩
  · rw [e33]; omega
  · rw [byteN, show 8 * 32 = 256 by norm_num]; omega
  · omega

/-- The tree and leaf fields of a 34-byte list. -/
theorem drop_take_fields (l : List UInt8) (h : l.length = 34) :
    (l.drop 30).take 3 = [l[30], l[31], l[32]] ∧ (l.drop (30 + 3)).take 1 = [l[33]] := by
  constructor
  · apply List.ext_getElem (by simp [h])
    intro i h1 h2
    simp only [List.length_take, List.length_drop, h] at h1
    have : i < 3 := by omega
    interval_cases i <;> simp
  · apply List.ext_getElem (by simp [h])
    intro i h1 h2
    simp only [List.length_take, List.length_drop, h] at h1
    have : i = 0 := by omega
    subst this
    simp

/-- **EthLib's index is `indexN`** (Algorithm 19: the tree index cut to 18 bits, then the
bottom leaf). -/
theorem digestIndex_digestOf (T : Nat) : digestIndex (digestOf T) = indexN T := by
  obtain ⟨e0, e1, e2⟩ := layerLeafN_bytes (T := T)
  have b30 := byteN_lt T 30
  have b31 := byteN_lt T 31
  have b32 := byteN_lt T 32
  have b33 := byteN_lt T 33
  have hl : (digestOf T).toList.length = 34 := by rw [Vector.length_toList]; rfl
  obtain ⟨ht, hf⟩ := drop_take_fields _ hl
  have g : ∀ p (hp : p < 34), ((digestOf T).toList[p]'(by rw [hl]; exact hp)).toNat = byteN T p :=
    fun p hp => by rw [Vector.getElem_toList]; exact toNat_getElem_digestOf T (by exact hp)
  show EthLib.Base.ByteOrder.ofBE (((digestOf T).toList.drop 30).take 3) % 2 ^ 18 * 2 ^ 8 +
    EthLib.Base.ByteOrder.ofBE (((digestOf T).toList.drop (30 + 3)).take 1) % 2 ^ 8 = indexN T
  rw [ht, hf]
  simp only [EthLib.Base.ByteOrder.ofBE_cons, EthLib.Base.ByteOrder.ofBE_nil, List.length_cons,
    List.length_nil, g 30 (by norm_num), g 31 (by norm_num), g 32 (by norm_num),
    g 33 (by norm_num), indexN, e0, e1, e2]
  norm_num at b30 b31 b32 b33 ⊢
  omega

/-- Layer `l`'s tree of the index: the leaves of the layers above it. -/
def layerTreeN (T l : Nat) : Nat :=
  if l = 0 then layerLeafN T 1 + 2 ^ 8 * layerLeafN T 2 else if l = 1 then layerLeafN T 2 else 0

theorem layerLeafN_lt' (T : Nat) : layerLeafN T 0 < 2 ^ 8 ∧ layerLeafN T 1 < 2 ^ 8 ∧ layerLeafN T 2 < 2 ^ 10 :=
  ⟨by simpa [sLeafLen] using layerLeafN_lt T 0, by simpa [sLeafLen] using layerLeafN_lt T 1,
    by simpa [sLeafLen] using layerLeafN_lt T 2⟩

/-- **Each layer's key of the digest's index**: its leaf is the layer's leaf the digest holds. -/
theorem ofIndex_leaf_digest (T : Nat) (l : EthLib.Cryptography.Sphincs.Layer) :
    (OtsKey.ofIndex l (digestIndex (digestOf T))).leaf = layerLeafN T l.toNat := by
  obtain ⟨h0, h1, h2⟩ := layerLeafN_lt' T
  rw [digestIndex_digestOf]
  cases l <;> simp [OtsKey.ofIndex, EthLib.Cryptography.Sphincs.Layer.below,
    EthLib.Cryptography.Sphincs.Layer.height, EthLib.Cryptography.Sphincs.Layer.toNat,
    EthLib.Cryptography.Sphincs.Constants.LOWER_HEIGHT,
    EthLib.Cryptography.Sphincs.Constants.TOP_HEIGHT, indexN] <;> omega

/-- **Each layer's key of the digest's index**: its tree. -/
theorem ofIndex_tree_digest (T : Nat) (l : EthLib.Cryptography.Sphincs.Layer) :
    (OtsKey.ofIndex l (digestIndex (digestOf T))).tree = layerTreeN T l.toNat := by
  obtain ⟨h0, h1, h2⟩ := layerLeafN_lt' T
  rw [digestIndex_digestOf]
  cases l <;> simp [OtsKey.ofIndex, EthLib.Cryptography.Sphincs.Layer.below,
    EthLib.Cryptography.Sphincs.Layer.height, EthLib.Cryptography.Sphincs.Layer.toNat,
    EthLib.Cryptography.Sphincs.Constants.LOWER_HEIGHT,
    EthLib.Cryptography.Sphincs.Constants.TOP_HEIGHT, indexN, layerTreeN] <;> omega

/-! ## The block, against the statement -/

theorem cellPairVal_toNat (lo hi : E) : (cellPairVal lo hi).toNat = cellNat lo + 2 ^ 128 * cellNat hi := by
  rw [cellPairVal, BitVec.toNat_append, toNat_cellVal, toNat_cellVal, Nat.shiftLeft_eq, mul_comm,
    two_pow_mul_or (cellNat_lt lo), add_comm]

/-- **The message digest's block, sound, against the statement**: the padding run; the four words at
the claim pointer are the claim of `PK.seed`, `PK.root` and the message's two cells; and EthLib's
`H_msg` of the claim and the randomizer is `digestOf T` for a `T` whose bits and fields the block
holds. -/
theorem sDigestBlock_sound_stmt {κ : Nat} (hκ : κ ≤ 32) {L : MemoryImage κ}
    (hbb : ByteBits L.read (σ (.n (val% «verify_sig_lean_sphincs» "byte_bits")))) (h : AtomsHold L.read σ sDigestBlock) :
    PadOK σ sPad ∧ ∃ c d, ClaimAt L.read (σ (.n (val% «verify_sig_lean_sphincs» "signer"))) (σ sPP) (σ sRoot) c d ∧ ∃ T, DigestAt σ T ∧
        (hMsg sH (sd (σ sRand)) (sphincsClaimOf (σ sPP) (σ sRoot) c d).1.pkSeed
          (sphincsClaimOf (σ sPP) (σ sRoot) c d).1.root
          (LeanSphincs.bytesOfBits 32 (sphincsClaimOf (σ sPP) (σ sRoot) c d).2)).run =
          digestOf T := by
  obtain ⟨hp, lP, lR, l2, l3, T, hD, hT⟩ := sDigestBlock_sound hκ hbb h
  refine ⟨hp, _, _, ⟨lP, lR, l2, l3⟩, T, hD, ?_⟩
  have hm : (cellPairVal (σ sM0) (σ sM1)).toNat = msgNat (σ sM0) (σ sM1) := cellPairVal_toNat _ _
  simp only [sphincsClaimOf]
  rw [hmsgDigest_cells, hm, ← hT]

end
end LeanVM.Guest.B1.Sig
