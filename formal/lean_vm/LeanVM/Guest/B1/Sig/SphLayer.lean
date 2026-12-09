/-
  LeanVM.Guest.B1.Sig.SphLayer

  A layer of `verify_sig_lean_sphincs`'s hypertree is sound: its counter, its encoding, its
  `sp_wots` call and its path give the statement's one-time leaf and tree root.
-/

module

public import LeanVM.Guest.B1.Sig.SphPath
public import LeanVM.Guest.B1.Sig.SphHashes
public import LeanVM.Guest.B1.Sig.SphByte
public import LeanVM.Guest.B1.Sig.SphincsTerms
public import LeanVM.Guest.B1.Sig.SpOts

/-!
# A layer, on the names

On the names' words `ρ` of a digest number `N` (`SpBits`) and the key's `PK.seed`, layer `l`
signing the value `M` (the window at byte `2` of `layerSigned l`):

* `sph_counter`: its four hinted bytes read off the byte table: the counter `sphCounter` reads,
  `counterT` the word of its bytes little-endian, the statement's `BE_32` of the counter;
* `sph_enc`: the encoding's cells hold the window at byte `4` of the statement's encoding hash;
* `sph_layer`: with its `sp_wots` frame's meaning (`SpWotsOk`), the statement's `otsLeaf` is some
  leaf `V`, and the root's cells hold the window `rootW` of `treeFold` of `V` up the path the
  signature reads.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (eOfNat)

@[expose] public section

theorem sphTree_lt (N : ℕ) (l : Sphincs.Layer) : spTree N l < 2 ^ 18 := by
  obtain ⟨l, hl⟩ := l
  change l < 3 at hl
  have := spB_lt N 35
  have := spB_lt N 36
  have := spB_lt N 37
  interval_cases l
  · rw [show (⟨0, hl⟩ : Sphincs.Layer) = 0 from rfl, spTree_val0]; omega
  · rw [show (⟨1, hl⟩ : Sphincs.Layer) = 1 from rfl, spTree_val1]; omega
  · rw [show (⟨2, hl⟩ : Sphincs.Layer) = 2 from rfl, spTree_val2]; omega

/-! ## Cells' bytes -/

theorem cellBytes_zero' : cellBytes (0 : E) = List.replicate 16 0 := by
  decide

theorem cellsBytes_append' (a b : List E) : cellsBytes (a ++ b) = cellsBytes a ++ cellsBytes b := by
  simp [cellsBytes]

theorem cellsBytes_replicate_zero : ∀ k, cellsBytes (List.replicate k (0 : E)) = List.replicate (16 * k) 0
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, cellsBytes_cons, cellsBytes_replicate_zero k, cellBytes_zero',
      ← List.replicate_add]
    congr 1
    ring

/-- The bytes of cells `cs`, a last cell `x` of `m` bytes, then zero cells, are zero past `x`'s. -/
theorem getD_cellsBytes_zeros (cs : List E) {x : E} {m k : ℕ} (hx : cellNat x < 256 ^ m) (j : ℕ)
    (hj : 16 * cs.length + m ≤ j) : (cellsBytes (cs ++ [x] ++ List.replicate k 0)).getD j 0 = 0 := by
  rw [cellsBytes_append', cellsBytes_replicate_zero]
  by_cases hlt : j < (cellsBytes (cs ++ [x])).length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
    exact getD_cellsBytes_last cs hx j hj
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_replicate]
    split <;> rfl

theorem hashV_append_of_le (cs zs : List E) {len : ℕ} (h : len ≤ 16 * cs.length) :
    hashV (cs ++ zs) len = hashV cs len := by
  unfold hashV
  rw [cellsBytes_append', List.take_append_of_le_length (by simp; omega)]

/-! ## The counter -/

/-- The statement's `BE_32` of the counter `sphCounter` reads: its bytes, the first the high. -/
theorem bigEndian_sphCounter {ρ : SphName → E} {l : ℕ} {e : ℕ → ℕ} (he : ∀ t < 4, e t < 256)
    (hl : ∀ t < 4, logG (ρ (.ctr l t)) 256 = e t) :
    Sphincs.bigEndianBytes 4 (sphCounter ρ l) =
      leBytes (e 0 + 256 * e 1 + 65536 * e 2 + 16777216 * e 3) 4 := by
  have h0 := he 0 (by norm_num)
  have h1 := he 1 (by norm_num)
  have h2 := he 2 (by norm_num)
  have h3 := he 3 (by norm_num)
  unfold sphCounter
  rw [hl 0 (by norm_num), hl 1 (by norm_num), hl 2 (by norm_num), hl 3 (by norm_num)]
  apply List.ext_getElem (by simp [Sphincs.bigEndianBytes])
  intro i hi1 hi2
  simp only [Sphincs.bigEndianBytes, List.getElem_ofFn, getElem_leBytes] at hi1 ⊢
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, toNat_uint8_ofNat,
    Nat.shiftRight_eq_div_pow]
  simp only [List.length_ofFn] at hi1
  have hX : (e 0 * 2 ^ 24 + e 1 * 2 ^ 16 + e 2 * 2 ^ 8 + e 3) % 2 ^ 32 =
      e 0 * 2 ^ 24 + e 1 * 2 ^ 16 + e 2 * 2 ^ 8 + e 3 := Nat.mod_eq_of_lt (by omega)
  rw [hX]
  have q1 : (e 0 * 2 ^ 24 + e 1 * 2 ^ 16 + e 2 * 2 ^ 8 + e 3) / 2 ^ 24 = e 0 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  have q2 : (e 0 * 2 ^ 24 + e 1 * 2 ^ 16 + e 2 * 2 ^ 8 + e 3) / 2 ^ 16 = e 0 * 256 + e 1 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  have q3 : (e 0 * 2 ^ 24 + e 1 * 2 ^ 16 + e 2 * 2 ^ 8 + e 3) / 2 ^ 8 = e 0 * 65536 + e 1 * 256 + e 2 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  have p1 : (e 0 + 256 * e 1 + 65536 * e 2 + 16777216 * e 3) / 256 ^ 1 = e 1 + 256 * e 2 + 65536 * e 3 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  have p2 : (e 0 + 256 * e 1 + 65536 * e 2 + 16777216 * e 3) / 256 ^ 2 = e 2 + 256 * e 3 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  have p3 : (e 0 + 256 * e 1 + 65536 * e 2 + 16777216 * e 3) / 256 ^ 3 = e 3 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  interval_cases i
  · simp only [show 8 * (4 - 1 - 0) = 24 from rfl, q1, pow_zero, Nat.div_one]; omega
  · simp only [show 8 * (4 - 1 - 1) = 16 from rfl, q2, p1]
    rw [show (2 : ℕ) ^ 8 = 256 from rfl, show e 0 * 256 + e 1 = e 1 + 256 * e 0 by ring,
      Nat.add_mul_mod_self_left, show e 1 + 256 * e 2 + 65536 * e 3 = e 1 + 256 * (e 2 + 256 * e 3) by ring,
      Nat.add_mul_mod_self_left]
  · simp only [show 8 * (4 - 1 - 2) = 8 from rfl, q3, p2]
    rw [show (2 : ℕ) ^ 8 = 256 from rfl, show e 0 * 65536 + e 1 * 256 + e 2 = e 2 + 256 * (e 1 + 256 * e 0) by ring,
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
  · simp only [show 8 * (4 - 1 - 3) = 0 from rfl, pow_zero, Nat.div_one, p3]; omega

theorem eOfNat_mul_lit256 {v : ℕ} (hv : v < 2 ^ 56) : eOfNat v * lit 256 = eOfNat (2 ^ 8 * v) := by
  rw [show lit 256 = eOfNat (2 ^ 8) by simp [lit, word_eq_eOfNat'], mul_comm,
    eOfNat_two_pow_mul (by omega)]

/-- **The counter**: its four bytes read off the byte table, `counterT` is the word of their number
`ctr`, little-endian, and `ctr`'s bytes are the statement's `BE_32` of the counter `sphCounter`
reads. -/
theorem sph_counter {κ : ℕ} (hκ : κ ≤ 32) {L : MemoryImage κ} {ρ : SphName → E}
    (hbb : ByteBits L.read (ρ .byteBits)) {l : ℕ}
    (h : Cmd.SatList L.read ρ (unroll 0 4 fun t =>
      byteRead (.ctr l (3 - t)) (.ctrRc l (3 - t)) (.ctrByte l (3 - t)))) :
    ∃ ctr < 2 ^ 32, (counterT l).eval ρ = eOfNat ctr ∧
      Sphincs.bigEndianBytes 4 (sphCounter ρ l) = leBytes ctr 4 := by
  rw [Cmd.satList_unroll] at h
  have hbt : ∀ t, t < 4 → ∃ e < 256, ρ (.ctr l t) = ofK (addressOfIndex e) ∧ ρ (.ctrByte l t) = word e 0 :=
    fun t ht => by
      have := h (3 - t) (Nat.zero_le _) (by omega)
      rw [show 3 - (3 - t) = t by omega] at this
      exact sat_byteRead hκ hbb this
  choose! e he hm hbyte using hbt
  have hl : ∀ t < 4, logG (ρ (.ctr l t)) 256 = e t := fun t ht =>
    logG_eq (he t ht) (by norm_num) (hm t ht)
  have h0 := he 0 (by norm_num)
  have h1 := he 1 (by norm_num)
  have h2 := he 2 (by norm_num)
  have h3 := he 3 (by norm_num)
  refine ⟨e 0 + 256 * e 1 + 65536 * e 2 + 16777216 * e 3, by omega, ?_, bigEndian_sphCounter he hl⟩
  simp only [counterT, Tm.eval, vT, cT]
  rw [hbyte 0 (by norm_num), hbyte 1 (by norm_num), hbyte 2 (by norm_num), hbyte 3 (by norm_num),
    word_eq_eOfNat', word_eq_eOfNat', word_eq_eOfNat', word_eq_eOfNat',
    eOfNat_mul_lit256 (by omega), add_comm (eOfNat (e 2)), eOfNat_add_of_lt h2,
    eOfNat_mul_lit256 (by omega), add_comm (eOfNat (e 1)), eOfNat_add_of_lt h1,
    eOfNat_mul_lit256 (by omega), add_comm (eOfNat (e 0)), eOfNat_add_of_lt h0]
  congr 1
  ring

/-! ## The encoding -/

/-- **The encoding**: the cells of `PK.seed`, the key's address with the encoding's type, the signed
value `M` and the counter's bytes `ctr` hash into the window at byte `4` of the statement's
encoding hash. -/
theorem sph_enc {rd : Reader} {ρ : SphName → E} {N : ℕ} (hb : SpBits ρ N) (seed : BitVec 144)
    (hseed : ρ .seedLo = spSeedLo seed) (htail : ρ .seedTail = eOfNat128 (seed.toNat / 2 ^ 128))
    (l : Sphincs.Layer) {M ctr : ℕ} (hM : M < 2 ^ 144) (hctr : ctr < 2 ^ 32)
    (hs0 : (layerSigned l.val 0).eval ρ = wcell 1 M 0) (hs1 : (layerSigned l.val 1).eval ρ = wcell 1 M 1)
    (hc : (counterT l.val).eval ρ = eOfNat ctr) {counter : Sphincs.EncodingCounter}
    (hbe : Sphincs.bigEndianBytes 4 counter = leBytes ctr 4)
    (h : Cmd.SatList rd ρ (spongeW (fun _ _ => .const 0) (encMsg l.val) 72 (spWin 2)
      [vT (.enc l.val 0), vT (.enc l.val 1)])) :
    ρ (.enc l.val 0) = wcell 2 (Sphincs.Verification.tweakableHash (m := Id) keccakF1600 seed
        (.encoding l (Sphincs.treeOfIndex l (spIdx N)) (Sphincs.leafOfIndex l (spIdx N)))
        (HashSig.littleEndianBytes 18 (dgN M) ++ Sphincs.bigEndianBytes 4 counter)).toNat 0 ∧
      ρ (.enc l.val 1) = wcell 2 (Sphincs.Verification.tweakableHash (m := Id) keccakF1600 seed
        (.encoding l (Sphincs.treeOfIndex l (spIdx N)) (Sphincs.leafOfIndex l (spIdx N)))
        (HashSig.littleEndianBytes 18 (dgN M) ++ Sphincs.bigEndianBytes 4 counter)).toNat 1 := by
  have e4 : (Tm.add (layerSigned l.val 1) (.mul (counterT l.val) (cT (2 ^ 32)))).eval ρ =
      wcell 1 M 1 + eOfNat128 (ctr * 2 ^ 32) := by
    show (layerSigned l.val 1).eval ρ + (counterT l.val).eval ρ * lit (2 ^ 32) = _
    rw [hs1, hc, show lit (2 ^ 32) = eOfNat (2 ^ 32) by simp [lit, word_eq_eOfNat'], mul_comm,
      eOfNat_two_pow_mul (by omega), ← eOfNat128_of_lt (by omega), mul_comm]
  have hm : (encMsg l.val).map (Tm.eval ρ) =
      [spSeedLo seed, spC1 seed l (spTree N l), spC2 (spTree N l) 7 (spLeafL N l) 0, wcell 1 M 0] ++
        [wcell 1 M 1 + eOfNat128 (ctr * 2 ^ 32)] ++ List.replicate 3 0 := by
    simp only [encMsg, List.map_cons, List.map_nil]
    rw [show (vT SphName.seedLo).eval ρ = spSeedLo seed from hseed, sp_layerC1 hb htail l,
      sp_encAdr hb l, hs0, e4]
    rfl
  have hx : cellNat (wcell 1 M 1 + eOfNat128 (ctr * 2 ^ 32)) < 256 ^ 8 := by
    rw [wcell, cellNat_add_eOfNat128]
    have ha : M * 2 ^ (16 * 1) / 2 ^ (128 * 1) < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; norm_num; omega
    have hb' : ctr * 2 ^ 32 < 2 ^ 64 := by omega
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by
      have := Nat.xor_lt_two_pow ha hb'; norm_num at this ⊢; exact this)
  have hz : ∀ j, 72 ≤ j → (cellsBytes ((encMsg l.val).map (Tm.eval ρ))).getD j 0 = 0 := by
    intro j hj
    rw [hm]
    exact getD_cellsBytes_zeros _ hx j (by simp; omega)
  have hs := (satList_spongeW_hash (fun _ _ => (.const 0 : T)) (encMsg l.val) 72 (spWin 2)
    [vT (.enc l.val 0), vT (.enc l.val 1)] rfl (by simp [encMsg]) hz).mp h
  have hleaf : spLeafL N l < 2 ^ 16 :=
    lt_of_lt_of_le (spLeafL_lt (N := N) l) (Nat.pow_le_pow_right (by norm_num) (by
      unfold Sphincs.layerHeight; split <;> norm_num))
  have he := hashV_enc seed (layer := l.val) (tree := spTree N l) (keyPair := spLeafL N l)
    (by have := l.isLt; simp [Sphincs.layerCount] at this; omega) (by have := sphTree_lt N l; omega)
    hleaf (ctr := ctr) hM
  have hw7 : Sphincs.AddressType.wotsEncoding.word = 7 := rfl
  rw [hw7] at he
  have hv : hashV ((encMsg l.val).map (Tm.eval ρ)) 72 =
      (Sphincs.Verification.tweakableHash (m := Id) keccakF1600 seed
        (.encoding l (Sphincs.treeOfIndex l (spIdx N)) (Sphincs.leafOfIndex l (spIdx N)))
        (HashSig.littleEndianBytes 18 (dgN M) ++ Sphincs.bigEndianBytes 4 counter)).toNat := by
    rw [hm, hashV_append_of_le _ (List.replicate 3 0) (by simp)]
    simp only [List.cons_append, List.nil_append]
    rw [he]
    have hadr : Sphincs.hashDomainFields
        (.encoding l (Sphincs.treeOfIndex l (spIdx N)) (Sphincs.leafOfIndex l (spIdx N))) =
        Sphincs.makeAddress l.val (spTree N l) .wotsEncoding (spLeafL N l) 0 0 := rfl
    show _ = (Sphincs.Verification.addressedHash (m := Id) keccakF1600 seed
      (Sphincs.hashDomainFields
        (.encoding l (Sphincs.treeOfIndex l (spIdx N)) (Sphincs.leafOfIndex l (spIdx N))))
      (HashSig.littleEndianBytes 18 (dgN M) ++ Sphincs.bigEndianBytes 4 counter)).toNat
    rw [hadr]
    exact congrArg (fun p => (Sphincs.Verification.addressedHash (m := Id) keccakF1600 seed
      (Sphincs.makeAddress l.val (spTree N l) .wotsEncoding (spLeafL N l) 0 0) p).toNat)
      (by rw [bytesLE_dgN hM, hbe])
  rw [hv] at hs
  simpa [vT, Tm.eval, spWin] using hs.2

end
end LeanVM.Guest.B1.Sig
