module

public import LeanSphincs.Proof.Generic.Definitions
public import LeanSphincs.Proof.Scheme.Basic

@[expose] public section

/-! Byte encodings, the address bytes, and the bytes that a SHAKE256 call reads. -/
namespace leanSphincs

variable [Params]
theorem bytesLE_injective {n : Nat} {x y : BitVec (8 * n)} (h : bytesLE n x = bytesLE n y) :
    x = y := by
  have hfun := List.ofFn_inj.mp h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i / 8 < n := by omega
  have hbyte := congrFun hfun ⟨i / 8, hj⟩
  have hbits : (x.extractLsb' (8 * (i / 8)) 8) = (y.extractLsb' (8 * (i / 8)) 8) := by
    simpa using congrArg UInt8.toBitVec hbyte
  have hlsb := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) hbits
  simp only [BitVec.getLsbD_extractLsb'] at hlsb
  have hmod : i % 8 < 8 := by omega
  have hsum : 8 * (i / 8) + i % 8 = i := by omega
  simpa [hmod, hsum] using hlsb

theorem bytesLE_length (n : Nat) (x : BitVec (8 * n)) : (bytesLE n x).length = n := by
  simp [bytesLE]

theorem ofNat_inj_of_lt {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : BitVec.ofNat w a = BitVec.ofNat w b) : a = b := by
  have htoNat := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at htoNat

theorem bytesBE_injective {n : Nat} {x y : BitVec (8 * n)} (h : bytesBE n x = bytesBE n y) :
    x = y :=
  bytesLE_injective (List.reverse_injective h)

theorem bytesBE_length (n : Nat) (x : BitVec (8 * n)) : (bytesBE n x).length = n := by
  simp [bytesBE, bytesLE_length]

theorem fieldBytes_injective {t1 t2 : TweakFields} (h : fieldBytes t1 = fieldBytes t2) : t1 = t2 := by
  obtain ⟨layer1, tree1, type1, keypair1, word21, word31⟩ := t1
  obtain ⟨layer2, tree2, type2, keypair2, word22, word32⟩ := t2
  simp only [fieldBytes] at h
  obtain ⟨h, hword3⟩ := List.append_inj' h (by simp [bytesBE_length])
  obtain ⟨h, hword2⟩ := List.append_inj' h (by simp [bytesBE_length])
  obtain ⟨h, hkeypair⟩ := List.append_inj' h (by simp [bytesBE_length])
  obtain ⟨h, htype⟩ := List.append_inj' h (by simp [bytesBE_length])
  obtain ⟨hlayer, htree⟩ := List.append_inj' h (by simp [bytesBE_length])
  simp only [bytesBE_injective hlayer, bytesBE_injective htree, bytesBE_injective htype,
    bytesBE_injective hkeypair, bytesBE_injective hword2, bytesBE_injective hword3]

theorem fieldBytes_length (fields : TweakFields) : (fieldBytes fields).length = 22 := by
  simp [fieldBytes, bytesBE_length]

/-! ### The bytes that a SHAKE256 call reads -/

theorem shakePrefix_toNat (read : ShakeRead) (output : ShakeOutput) :
    (shakePrefix read output).toNat = output.toNat % 2 ^ (8 * read.bytes) := by
  rw [shakePrefix, BitVec.toNat_ofNat]
  refine Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) ?_)
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 8 read.bytes_le)

theorem extractLsb'_shakePrefix (read : ShakeRead) (output : ShakeOutput) (start len : Nat)
    (h : start + len ≤ 8 * read.bytes) :
    (shakePrefix read output).extractLsb' start len = output.extractLsb' start len := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, shakePrefix_toNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  rw [hd, show start + len + d = start + (len + d) by omega, pow_add,
    Nat.mod_mul_right_div_self, pow_add, Nat.mod_mul_right_mod]

theorem secretOf_shakePrefix (read : ShakeRead) (output : ShakeOutput) {i : Nat}
    (h : hashBytes * (i + 1) ≤ read.bytes) :
    secretOf i (shakePrefix read output) = secretOf i output := by
  unfold secretOf
  refine extractLsb'_shakePrefix read output _ _ ?_
  show 8 * hashBytes * i + 8 * hashBytes ≤ 8 * read.bytes
  have := Nat.mul_le_mul_left 8 h
  rw [Nat.mul_add, Nat.mul_one] at this
  rw [Nat.mul_assoc]
  omega

theorem secretOf_shakePrefix_chains (output : ShakeOutput) (chain : ChainIndex) :
    secretOf chain.val (shakePrefix .chains output) = secretOf chain.val output :=
  secretOf_shakePrefix .chains output (Nat.mul_le_mul_left _ chain.isLt)

theorem secretOf_shakePrefix_leaves (output : ShakeOutput) (leaf : FLeaf) :
    secretOf leaf.val (shakePrefix .leaves output) = secretOf leaf.val output :=
  secretOf_shakePrefix .leaves output (Nat.mul_le_mul_left _ leaf.isLt)

/-- Surrogate `j` of the `h - r` is among the bytes that the surrogates' call reads. -/
theorem secretOf_shakePrefix_surrogates (output : ShakeOutput) {j : Nat}
    (h : j < totalHeight - subtreeHeight) :
    secretOf j (shakePrefix .surrogates output) = secretOf j output :=
  secretOf_shakePrefix .surrogates output (Nat.mul_le_mul_left _ h)

theorem keyParameter_shakePrefix (output : ShakeOutput) :
    keyParameter (shakePrefix .keys output) = keyParameter output := by
  unfold keyParameter
  refine extractLsb'_shakePrefix .keys output _ _ ?_
  show 0 + 8 * hashBytes ≤ 8 * (hashBytes + 32)
  omega

theorem keyPrf_shakePrefix (output : ShakeOutput) :
    keyPrf (shakePrefix .keys output) = keyPrf output := by
  unfold keyPrf
  refine extractLsb'_shakePrefix .keys output _ _ ?_
  show 8 * hashBytes + 256 ≤ 8 * (hashBytes + 32)
  omega

end leanSphincs
