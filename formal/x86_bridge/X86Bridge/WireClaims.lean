module

public import X86Bridge.WireBytes

/-!
# `AggregateClaims::to_bytes`: the x86 encoding is `formal/`'s

`ToBytes2`'s contract (`formal/x86`, `X86.Pilot.ToBytes2Defs`; at its address in the program
`X86.Pilot.toBytes2`) returns the bytes `ToBytes2.enc m` read off `self`: per scheme the count's `u64` and the
count's 64-byte claims, then the DA commitment's tag and root. Here they are `formal/`'s `AggregateClaims.toBytes` of
the claims those bytes hold, decoded as `formal/`'s input decoder decodes claims (`xmssPublicKeyOf`,
`sphincsPublicKeyOf`, `messageOf`, `digestOfBytes`): `claimsOf m` (`claims_enc_eq`). No hypothesis: every byte string
decodes, and encodes back to itself.

`claims_enc_eq_of` is the same for claims given as values whose bytes `self` holds (`ClaimsAt`), the form a caller
states, and `claims_post_bytes` reads the returned vector's bytes off `ToBytes2.Post`.
-/

@[expose] public section

namespace X86Bridge.Wire

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open X86 X86.Pilot.ToBytes2

/-! ## The claims `self` holds -/

/-- The `n` claims of 64 bytes at `p`, each key decoded by `keyOf` and its message by `messageOf`. -/
def claimsAt {PublicKey : Type} (keyOf : List UInt8 → PublicKey) (d : DataMem) (p : BitVec 64) (n : Nat) :
    List (PublicKey × HashSig.Message) :=
  (List.range n).map fun i =>
    (keyOf ((bytesOf d (p + BitVec.ofNat 64 (64 * i)) 64).take 32),
      messageOf ((bytesOf d (p + BitVec.ofNat 64 (64 * i)) 64).drop 32))

/-- The DA commitment: the root after a tag `1`, else none. -/
def daOf (m : MachineData) : Option LeanVM.Protocol.Digest :=
  if tag m = 1 then some (LeanVM.Protocol.Verifier.digestOfBytes (bytesOf m.dmem (selfOf m + BitVec.ofNat 64 49) 32))
  else none

/-- **The claims `self` holds**, as `formal/` decodes them. -/
def claimsOf (m : MachineData) : AggregateClaims :=
  ⟨claimsAt xmssPublicKeyOf m.dmem (ptr1 m) (cnt1 m).toNat,
    claimsAt sphincsPublicKeyOf m.dmem (ptr2 m) (cnt2 m).toNat,
    daOf m⟩

/-! ## The encoding -/

theorem claimsAt_xmss (d : DataMem) (p : BitVec 64) (n : Nat) :
    (claimsAt xmssPublicKeyOf d p n).flatMap xmssKey = bytesOf d p (64 * n) := by
  rw [bytesOf_chunks, claimsAt, List.flatMap_map]
  exact flatMap_congr fun i _ => xmssKey_of _ (X86.Pilot.ByteVecKit.bytesOf_length _ _ _)

theorem claimsAt_sphincs (d : DataMem) (p : BitVec 64) (n : Nat) :
    (claimsAt sphincsPublicKeyOf d p n).flatMap sphincsKey = bytesOf d p (64 * n) := by
  rw [bytesOf_chunks, claimsAt, List.flatMap_map]
  exact flatMap_congr fun i _ => sphincsKey_of _ (X86.Pilot.ByteVecKit.bytesOf_length _ _ _)

theorem claimsAt_length {PublicKey : Type} (keyOf : List UInt8 → PublicKey) (d : DataMem) (p : BitVec 64) (n : Nat) :
    (claimsAt keyOf d p n).length = n := by
  simp [claimsAt]

theorem encT_eq (m : MachineData) :
    encT m = match daOf m with
      | none => [0]
      | some root => 1 :: digestBytes root := by
  unfold encT daOf
  by_cases h : tag m = 1
  · rw [ite_eq_left h, ite_eq_left h]
    exact congrArg (List.cons 1) (digestBytes_digestOfBytes _ (X86.Pilot.ByteVecKit.bytesOf_length _ _ _)).symm
  · rw [ite_eq_right h, ite_eq_right h]

/-- `self` holds the claims `c`: per scheme the count and the claims' bytes, and the DA commitment. -/
structure ClaimsAt (m : MachineData) (c : AggregateClaims) : Prop where
  xLen : (cnt1 m).toNat = c.leanXmss.length
  xBytes : bytesOf m.dmem (ptr1 m) (64 * c.leanXmss.length) = c.leanXmss.flatMap xmssKey
  sLen : (cnt2 m).toNat = c.leanSphincs.length
  sBytes : bytesOf m.dmem (ptr2 m) (64 * c.leanSphincs.length) = c.leanSphincs.flatMap sphincsKey
  da : encT m = match c.daCommitment with
    | none => [0]
    | some root => 1 :: digestBytes root

/-- **`to_bytes` of claims `self` holds is `formal/`'s `AggregateClaims.toBytes`.** -/
theorem claims_enc_eq_of {m : MachineData} {c : AggregateClaims} (h : ClaimsAt m c) : enc m = c.toBytes := by
  unfold enc encC AggregateClaims.toBytes
  rw [le8_two, le8_two, le8_u64, le8_u64, h.xLen, h.sLen, h.xBytes, h.sBytes, h.da]
  simp only [List.append_assoc]
  rfl

/-- `self` holds the claims it decodes to. -/
theorem claimsAt_self (m : MachineData) : ClaimsAt m (claimsOf m) where
  xLen := (claimsAt_length _ _ _ _).symm
  xBytes := by
    rw [show (claimsOf m).leanXmss = claimsAt xmssPublicKeyOf m.dmem (ptr1 m) (cnt1 m).toNat from rfl,
      claimsAt_length, claimsAt_xmss]
  sLen := (claimsAt_length _ _ _ _).symm
  sBytes := by
    rw [show (claimsOf m).leanSphincs = claimsAt sphincsPublicKeyOf m.dmem (ptr2 m) (cnt2 m).toNat from rfl,
      claimsAt_length, claimsAt_sphincs]
  da := encT_eq m

/-- **`to_bytes`' bytes are `formal/`'s `AggregateClaims.toBytes`** of the claims `self` holds. -/
theorem claims_enc_eq (m : MachineData) : enc m = (claimsOf m).toBytes := claims_enc_eq_of (claimsAt_self m)

/-- **The returned vector holds `formal/`'s encoding**: its length word and its bytes. -/
theorem claims_post_bytes {hA : X86.AllocModel} {m m' : MachineData} (hq : Post m m') :
    word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (claimsOf m).toBytes.length ∧
      bytesOf m'.dmem (outP m m') (claimsOf m).toBytes.length = (claimsOf m).toBytes := by
  rw [← claims_enc_eq]
  exact ⟨hq.1, hq.2.1⟩

end X86Bridge.Wire

end
