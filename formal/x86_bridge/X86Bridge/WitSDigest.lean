module

public import X86Bridge.WitSMem

/-!
# `lean_sphincs_hints`' message digest: the x86 model's `H_msg` and `digest_fields` are `formal/`'s

Under `SRel`, the x86 model's `hmsgB` (two whole Keccak-256 outputs) is the bytes of `formal/`'s two digest calls
(`hmsgB_eq`); its first 34 bytes are the truncated digest's (`mdByte`), so the index (`idxS_eq`) and the FORS leaves
(`leafS_eq`) are `digestIndex` and `digestForsLeaves`, and `sp_unused`'s six bytes are `sphincsUnusedEntry`'s
(`unused_eq`).
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM.FvEntry LeanVM.Guest.Prover
open X86.Pilot.NewCall0XModel (cnt)
open X86.Pilot.NewCall0SModel (zB hmsgB k32 be32 dbit leafS idxS seedB rootS msgS randA expB)
open X86Bridge.BatchAD (vE)

/-- `H_msg`'s two calls on a signer. -/
abbrev sOuts (pk : Sphincs.PublicKey) (msg : HashSig.Message) (σ : Sphincs.Signature) :
    Sphincs.DigestCall → HashSig.HashOutput := fun call =>
  Id.run (Sphincs.Verification.messageDigestCall (m := Id) LeanVM.Semantics.keccakF1600 σ.randomizer pk.publicSeed
    pk.root msg call)

/-- The truncated digest of a signer. -/
abbrev sDig (pk : Sphincs.PublicKey) (msg : HashSig.Message) (σ : Sphincs.Signature) : Sphincs.MessageDigest :=
  Sphincs.truncateMessageDigest (sOuts pk msg σ)

/-! ## Bytes -/

theorem lEB_length (k : ℕ) (v : BitVec (8 * k)) : (HashSig.littleEndianBytes k v).length = k := by
  simp [HashSig.littleEndianBytes]

theorem lEB_byte {k : ℕ} (v : BitVec (8 * k)) {i : ℕ} (hi : i < k) :
    ((HashSig.littleEndianBytes k v).getD i 0).toNat = v.toNat / 2 ^ (8 * i) % 2 ^ 8 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [lEB_length]; exact hi), Option.getD_some]
  simp only [HashSig.littleEndianBytes, List.getElem_ofFn, UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]

theorem bytes64 (a b : BitVec 256) {p : ℕ} (hp : p < 64) :
    ((HashSig.littleEndianBytes 32 a ++ HashSig.littleEndianBytes 32 b).getD p 0).toNat =
      (a.toNat + b.toNat * 2 ^ 256) / 2 ^ (8 * p) % 2 ^ 8 := by
  have ha := a.isLt
  rw [List.getD_eq_getElem?_getD]
  by_cases h : p < 32
  · rw [List.getElem?_append_left (by rw [lEB_length]; exact h), ← List.getD_eq_getElem?_getD,
      lEB_byte a h, ← mod_div_mod (a.toNat + b.toNat * 2 ^ 256) 256 (8 * p) 8 (by omega),
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  · rw [List.getElem?_append_right (by rw [lEB_length]; omega), ← List.getD_eq_getElem?_getD, lEB_length,
      lEB_byte b (show p - 32 < 32 by omega), show 8 * p = 256 + 8 * (p - 32) by omega, Nat.pow_add,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt ha, Nat.zero_add]

theorem digestValue_eq (o : Sphincs.DigestCall → HashSig.HashOutput) :
    Sphincs.digestValue o = (o 0).toNat + (o 1).toNat * 2 ^ 256 := by
  show (∑ call : Fin 2, (o call).toNat * 2 ^ (256 * call.val)) = _
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
  rfl

theorem foldl_bits_lt (f : ℕ → ℕ) (hf : ∀ j, f j < 2) :
    ∀ n, (List.range n).foldl (fun v j => 2 * v + f j) 0 < 2 ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := foldl_bits_lt f hf n
    have := hf n
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.pow_succ]
    omega

theorem digestIndex_val (D : Sphincs.MessageDigest) (B : ℕ → ℕ)
    (hB : ∀ p, p < 34 → Sphincs.messageDigestByte D p = B p) :
    (Sphincs.digestIndex D).val = (B 30 * 65536 + B 31 * 256 + B 32) % 2 ^ 18 * 256 + B 33 % 256 := by
  have m3 : Sphincs.messageDigestBigEndian D 30 3 = 256 * (256 * (256 * 0 + Sphincs.messageDigestByte D 30) +
      Sphincs.messageDigestByte D 31) + Sphincs.messageDigestByte D 32 := rfl
  have m1 : Sphincs.messageDigestBigEndian D 33 1 = 256 * 0 + Sphincs.messageDigestByte D 33 := rfl
  show Sphincs.messageDigestBigEndian D 30 3 % 2 ^ 18 * 2 ^ 8 + Sphincs.messageDigestBigEndian D 33 1 % 2 ^ 8 = _
  rw [m3, m1, hB _ (by omega), hB _ (by omega), hB _ (by omega), hB _ (by omega)]
  omega

/-! ## The digest -/

section
variable {d : DataMem} {T : BitVec 64} {pk : Sphincs.PublicKey} {msg : HashSig.Message} {σ : Sphincs.Signature}
  (h : SRel d T pk msg σ)
include h

/-- **`H_msg`**: the x86 model's 64 bytes are `formal/`'s two calls'. -/
theorem hmsgB_eq : hmsgB d T = HashSig.littleEndianBytes 32 (sOuts pk msg σ 0) ++
    HashSig.littleEndianBytes 32 (sOuts pk msg σ 1) := by
  have hz : zB d T = HashSig.littleEndianBytes 16 σ.randomizer ++ HashSig.littleEndianBytes 16 pk.publicSeed ++
      HashSig.littleEndianBytes 16 pk.root ++ HashSig.littleEndianBytes 32 msg := by
    unfold zB
    rw [h.rand, h.seed, h.root, h.msg]
  unfold hmsgB
  rw [← keccakHash_bytes, ← keccakHash_bytes, hz, ← be32_eq, ← be32_eq]
  rfl

theorem hmsgB_length : (hmsgB d T).length = 64 := by
  rw [hmsgB_eq h, List.length_append, lEB_length, lEB_length]

theorem hmsg_byte {p : ℕ} (hp : p < 64) :
    ((hmsgB d T).getD p 0).toNat = Sphincs.digestValue (sOuts pk msg σ) / 2 ^ (8 * p) % 2 ^ 8 := by
  rw [hmsgB_eq h, bytes64 _ _ hp, digestValue_eq]

/-- **The truncated digest's byte `p`** is the x86 model's. -/
theorem mdByte {p : ℕ} (hp : p < 34) :
    Sphincs.messageDigestByte (sDig pk msg σ) p = ((hmsgB d T).getD p 0).toNat := by
  rw [hmsg_byte h (by omega)]
  unfold Sphincs.messageDigestByte sDig Sphincs.truncateMessageDigest
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  exact mod_div_mod _ _ _ _ (by unfold Sphincs.digestByteCount; omega)

omit h in
theorem byte_lt (p : ℕ) : ((hmsgB d T).getD p 0).toNat < 256 := UInt8.toNat_lt _

/-- **The index** is `digestIndex`'s. -/
theorem idxS_eq : idxS d T = (Sphincs.digestIndex (sDig pk msg σ)).val := by
  rw [digestIndex_val _ (fun p => ((hmsgB d T).getD p 0).toNat) fun p hp => mdByte h hp]
  simp only [idxS]
  have := byte_lt (d := d) (T := T) 33
  omega

/-- **FORS tree `c`'s leaf** is `digestForsLeaves`'. -/
theorem leafS_eq {c : ℕ} (hc : c < 24) : leafS d T c = (Sphincs.digestForsLeaves (sDig pk msg σ) ⟨c, hc⟩).val := by
  have e : leafS d T c = (List.range 10).foldl
      (fun v j => 2 * v + Sphincs.messageDigestBit (sDig pk msg σ) (10 * c + j)) 0 := by
    unfold leafS
    refine foldl_congr' _ fun j hj v => ?_
    have hj' := List.mem_range.mp hj
    unfold dbit Sphincs.messageDigestBit
    rw [← mdByte h (p := (10 * c + j) / 8) (by omega)]
  show _ = (List.range 10).foldl
      (fun v j => 2 * v + Sphincs.messageDigestBit (sDig pk msg σ) (10 * c + j)) 0 % 2 ^ 10
  rw [e, Nat.mod_eq_of_lt (foldl_bits_lt (fun j => Sphincs.messageDigestBit (sDig pk msg σ) (10 * c + j))
    (fun j => Nat.mod_lt _ (by decide)) 10)]

variable {hHost : XHost} (hc : ∀ n, n < 2 ^ 32 → vE (cnt d n) = count n)
include hc

/-- **`sp_unused`**: `H_msg`'s bytes 34 to 39 in the exponent. -/
theorem unused_eq :
    (expB d (((hmsgB d T).drop 34).take 6)).map vE = sphincsUnusedEntry (sOuts pk msg σ) := by
  have hl := hmsgB_length h
  unfold expB sphincsUnusedEntry
  rw [List.map_map]
  apply List.ext_getElem (by simp [hl])
  intro k h1 h2
  simp only [List.length_map, List.length_range] at h2
  have e := hmsg_byte h (p := 34 + k) (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at e
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range, Function.comp_apply]
  rw [hc _ (by have := UInt8.toNat_lt (hmsgB d T)[34 + k]; omega), e]
  rfl

end

end X86Bridge.Wit

end
