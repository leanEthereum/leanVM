module

public import X86Bridge.DigestSd
public import X86Bridge.WitXMem

/-!
# `statement_digest` at the node's call: `SdH`'s relation from `Sd`'s contract

The node states `statement_digest`'s callee contract over its model `Fns.digest` (`NodeAggCallees.SdH`: the value
`F.digest` of what the call reads is the two elements written at `out`). `sdR_of`: for a model with
`F.digest = sdV F.daDigest` whose DA digest model agrees with `da::digest`'s words (`DaOk`), `Sd`'s postcondition (the
program theorem `SweepSDProgram.statementDigest`) gives `SdH.R`: `out`'s two elements are `h2s` of the lanes of
Keccak-256 of `sdBytes` (`elV_lanes`, `h2s_lanesB`).

The claims the node hashes are `formal/`'s claim bytes: a signer's key and message bytes are `claimBytes` of the
decoded claim (`claimBytes_xmss`, `claimBytes_sphincs`, `signerClaim_xmss`).
-/

@[expose] public section

namespace X86Bridge.Digest

open X86 X86.Pilot.Sd LeanVM.FvEntry
open X86.Model (V)
open X86.Pilot.NodeAggModel (Fns pack16 h2s)
open X86.Pilot.ByteVecKit (le8)
open X86.Pilot.HasherModel (keccak256L)

/-! ## The digest's elements -/

theorem le8_length (x : BitVec 64) : (le8 x).length = 8 := by simp [le8]

theorem ofBytes_le8 (x : BitVec 64) : Nat.ofBytes (le8 x) = x.toNat := X86Bridge.Wit.ofBytes_lo8 x

theorem pack16_le8 (w0 w1 : BitVec 64) (rest : List UInt8) : pack16 (le8 w0 ++ le8 w1 ++ rest) = w1 ++ w0 := by
  have h16 : (le8 w0 ++ le8 w1 ++ rest).take 16 = le8 w0 ++ le8 w1 := by
    rw [List.append_assoc, List.take_append, le8_length,
      List.take_of_length_le (by rw [le8_length]; decide), show 16 - 8 = 8 from rfl, List.take_append,
      le8_length, List.take_of_length_le (by rw [le8_length]),
      show 8 - 8 = 0 from rfl, List.take_zero, List.append_nil]
  rw [pack16_eq, h16]
  apply BitVec.eq_of_toNat_eq
  have h0 := w0.isLt
  have h1 := w1.isLt
  rw [BitVec.toNat_ofNat, Decode.ofBytes_append, le8_length, ofBytes_le8, ofBytes_le8, BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt h0, Nat.shiftLeft_eq]
  rw [show (256 : ℕ) ^ 8 = 2 ^ 64 from rfl]
  omega

/-- **A digest's two elements** (`hash_to_scalars`) are its lanes in pairs, the low lane first. -/
theorem h2s_lanesB (S : X86.Model.Keccak.KeccakState) :
    h2s (lanesB S) = [(X86.Model.Keccak.lane S 1).toBitVec ++ (X86.Model.Keccak.lane S 0).toBitVec,
      (X86.Model.Keccak.lane S 3).toBitVec ++ (X86.Model.Keccak.lane S 2).toBitVec] := by
  unfold lanesB
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [h2s, ← List.append_assoc, pack16_le8,
    List.drop_left' (by rw [List.length_append, le8_length, le8_length]), ← List.append_nil (le8 _ ++ le8 _),
    pack16_le8]

/-- **Two elements written as four lanes** are `h2s` of the lanes' bytes. -/
theorem elV_lanes {d : DataMem} {p : BitVec 64} {S : X86.Model.Keccak.KeccakState}
    (hw : ∀ j < 4, word d (p + BitVec.ofNat 64 (8 * j)) = (X86.Model.Keccak.lane S j).toBitVec) :
    X86.Pilot.ADCallees.elV d p 2 = h2s (lanesB S) := by
  rw [h2s_lanesB]
  show [word d (p + BitVec.ofNat 64 (16 * 0) + BitVec.ofNat 64 8) ++ word d (p + BitVec.ofNat 64 (16 * 0)),
    word d (p + BitVec.ofNat 64 (16 * 1) + BitVec.ofNat 64 8) ++ word d (p + BitVec.ofNat 64 (16 * 1))] = _
  have a1 : p + BitVec.ofNat 64 (16 * 0) + BitVec.ofNat 64 8 = p + BitVec.ofNat 64 (8 * 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have a3 : p + BitVec.ofNat 64 (16 * 1) + BitVec.ofNat 64 8 = p + BitVec.ofNat 64 (8 * 3) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have a0 : p + BitVec.ofNat 64 (16 * 0) = p + BitVec.ofNat 64 (8 * 0) := rfl
  have a2 : p + BitVec.ofNat 64 (16 * 1) = p + BitVec.ofNat 64 (8 * 2) := rfl
  rw [a1, a3, a0, a2, hw 0 (by omega), hw 1 (by omega), hw 2 (by omega), hw 3 (by omega)]

/-- **`SdH`'s relation from `Sd`'s contract**: a model whose `digest` is `sdV` of its `daDigest`, that DA digest model
agreeing with `da::digest`'s words. -/
theorem sdR_of {hX : XHost} {hA : AllocModel} {F : Fns} {m m' : MachineData} (hpre : Pre m) (hq : Post m m')
    (hF : F.digest = sdV F.daDigest)
    (hDa : ∀ dw, DaOk m.dmem (daOf m) dw → F.daDigest (X86.Pilot.NodeAggCallees.daAt m.dmem (daOf m)) =
      some ((List.range 4).flatMap fun j => le8 (dw j))) :
    X86.Pilot.NodeAggCallees.SdH.R F m m' := by
  obtain ⟨dw, hda, hw⟩ := post_digest hpre hq
  have hd : F.daDigest (X86.Pilot.NodeAggCallees.daAt m.dmem (X86.Pilot.NodeAggCallees.a4 m)) =
      some ((List.range 4).flatMap fun j => le8 (dw j)) := hDa dw hda
  unfold X86.Pilot.NodeAggCallees.SdH.R X86.Pilot.NodeAggCallees.SdH.val
  rw [hF, sdV, hd, Option.map_some]
  exact congrArg some (elV_lanes hw).symm

/-! ## The claims' bytes -/

theorem claimBytes_xmss {k msg : List UInt8} (hk : k.length = 32) (hm : msg.length = 32) :
    LeanVM.Node.claimBytes LeanVM.Node.xmssPublicKeyBytes (xmssPublicKeyOf k, messageOf msg) = k ++ msg := by
  simp only [LeanVM.Node.claimBytes, LeanVM.Node.xmssPublicKeyBytes, xmssPublicKeyOf, messageOf]
  rw [X86Bridge.Wire.littleEndianBytes_leBits 16 _ (by simp [hk]),
    X86Bridge.Wire.littleEndianBytes_leBits 16 _ (by simp [hk]), X86Bridge.Wire.littleEndianBytes_leBits 32 _ hm,
    List.take_append_drop]

theorem claimBytes_sphincs {k msg : List UInt8} (hk : k.length = 32) (hm : msg.length = 32) :
    LeanVM.Node.claimBytes Sphincs.PublicKey.toBytes (sphincsPublicKeyOf k, messageOf msg) = k ++ msg := by
  simp only [LeanVM.Node.claimBytes, Sphincs.PublicKey.toBytes, sphincsPublicKeyOf, messageOf]
  rw [X86Bridge.Wire.littleEndianBytes_leBits 16 _ (by simp [hk]),
    X86Bridge.Wire.littleEndianBytes_leBits 16 _ (by simp [hk]), X86Bridge.Wire.littleEndianBytes_leBits 32 _ hm,
    List.take_append_drop]

/-- **A raw leanXMSS signer's claim** (`FvPModel.signerClaim`, its key's and message's bytes) is `formal/`'s claim
bytes of the claim `decode` reads. -/
theorem signerClaim_xmss {s : List UInt8 × List UInt8 × List UInt8} (h1 : s.1.length = 32) (h2 : s.2.1.length = 32) :
    X86.Pilot.FvPModel.signerClaim s =
      LeanVM.Node.claimBytes LeanVM.Node.xmssPublicKeyBytes
        ((X86Bridge.Wit.xSigner s).1, (X86Bridge.Wit.xSigner s).2.1) :=
  (claimBytes_xmss h1 h2).symm

/-- **A raw leanSPHINCS signer's claim** likewise. -/
theorem signerClaim_sphincs {s : List UInt8 × List UInt8 × List UInt8} (h1 : s.1.length = 32)
    (h2 : s.2.1.length = 32) :
    X86.Pilot.FvPModel.signerClaim s =
      LeanVM.Node.claimBytes Sphincs.PublicKey.toBytes (sphincsPublicKeyOf s.1, messageOf s.2.1) :=
  (claimBytes_sphincs h1 h2).symm

/-- **A child's claim** (`FvPModel.claimOf`, its key's and message's bytes) likewise, for either scheme. -/
theorem claimOf_xmss {c : List UInt8 × List UInt8} (h1 : c.1.length = 32) (h2 : c.2.length = 32) :
    X86.Pilot.FvPModel.claimOf c =
      LeanVM.Node.claimBytes LeanVM.Node.xmssPublicKeyBytes (xmssPublicKeyOf c.1, messageOf c.2) :=
  (claimBytes_xmss h1 h2).symm

theorem claimOf_sphincs {c : List UInt8 × List UInt8} (h1 : c.1.length = 32) (h2 : c.2.length = 32) :
    X86.Pilot.FvPModel.claimOf c =
      LeanVM.Node.claimBytes Sphincs.PublicKey.toBytes (sphincsPublicKeyOf c.1, messageOf c.2) :=
  (claimBytes_sphincs h1 h2).symm

end X86Bridge.Digest

end
