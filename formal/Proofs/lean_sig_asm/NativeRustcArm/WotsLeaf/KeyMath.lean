module

public import NativeRustcArm.WotsLeaf.Bytes
public import NativeRustcArm.Spec.Sphincs
public import NativeRustc.Digest

/-!
# Loads as little-endian numbers

`env.load r off n` is the little-endian number of the `n` bytes (`env_load_eq`); the words and the
fields of the key and the loads the code makes of them agree.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustc.Keccak Native.Keccak LeanVM.Protocol.KeccakHash

public section

theorem natOfBytes_eq_leNat : ∀ bs : List UInt8, Nat.ofBytes bs = leNat bs
  | [] => rfl
  | b :: bs => by
    show Nat.ofBytes bs * 256 + b.toNat = b.toNat + 256 * leNat bs
    rw [natOfBytes_eq_leNat bs]
    omega

/-- **A load**: the little-endian number of the bytes. -/
theorem env_load_eq [Kraken.Labels] (env : Env) (r off n : Nat) :
    env.load r off n =
      BitVec.ofNat 64 (leNat (bytesOf env.mem0 (env.base r + BitVec.ofNat 64 off) n)) := by
  unfold Env.load
  rw [ofBytes_natCast, BitVec.ofInt_natCast, natOfBytes_eq_leNat]
  congr 2
  unfold bytesOf
  apply List.map_congr_left
  intro i _
  rw [add_ofNat_add]

theorem uint64_ofBitVec_load [Kraken.Labels] (env : Env) (r off : Nat) :
    UInt64.ofBitVec (env.load r off 8) =
      UInt64.ofNat (leNat (bytesOf env.mem0 (env.base r + BitVec.ofNat 64 off) 8)) := by
  rw [env_load_eq]
  rfl

theorem uint32_ofNat_load [Kraken.Labels] (env : Env) (r off : Nat) :
    UInt32.ofNat (env.load r off 4).toNat =
      UInt32.ofNat (leNat (bytesOf env.mem0 (env.base r + BitVec.ofNat 64 off) 4)) := by
  rw [env_load_eq, BitVec.toNat_ofNat]
  have h := leNat_lt (bytesOf env.mem0 (env.base r + BitVec.ofNat 64 off) 4)
  rw [Hasher.length_bytesOf] at h
  rw [Nat.mod_eq_of_lt (by have : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
                           omega)]

/-- A one-byte number as a byte. -/
theorem leNat_one (b : UInt8) : leNat [b] = b.toNat := by
  simp [leNat]

theorem length_hashBytes (d : List UInt8) : (hashBytes d).length = 32 := by
  rw [hashBytes, show digestBytes (keccak256 d) = wordsBytes (keccak256 d).toList from rfl,
    Proof.length_wordsBytes]
  simp

theorem leNat_one_toUInt8 (x : UInt8) : (leNat [x]).toUInt8 = x := by
  simp [leNat]

end

end NativeRustcArm.WotsLeaf
