module

public import Native.Xmss.Layout
public import Native.Sphincs.DecodeInj

/-!
# Byte-Decoder Injectivity (leanXMSS)

`decodePk` (32 bytes), `decodeMsg` (32 bytes) and `decodeSig` (2404 bytes) of
`Native.Xmss.Layout` are injective on byte lists of those lengths: every byte of every input
buffer takes part in the decoded `LeanXmss` structure.
-/

@[expose] public section

namespace Native.XmssVerifier

open LeanXmss HashSig
open Native.SphincsVerifier (leNatBytes sliceBytes leNatBytes_lt leNatBytes_inj
  bitVec_ofNat_leNatBytes_inj)

private theorem sliceBytes_length {bs : List UInt8} {off len : Nat} (h : off + len ≤ bs.length) :
    (sliceBytes bs off len).length = len := by
  simp only [sliceBytes, List.length_take, List.length_drop]
  omega

private theorem sliceBytes_eq_of_bitVec {a b : List UInt8} {off len : Nat}
    (ha : off + len ≤ a.length) (hb : off + len ≤ b.length)
    (h : BitVec.ofNat (8 * len) (leNatBytes (sliceBytes a off len)) =
         BitVec.ofNat (8 * len) (leNatBytes (sliceBytes b off len))) :
    sliceBytes a off len = sliceBytes b off len :=
  bitVec_ofNat_leNatBytes_inj (sliceBytes_length ha) (sliceBytes_length hb) h

private theorem getElem_eq_of_sliceBytes {a b : List UInt8} {off len i : Nat}
    (hslice : sliceBytes a off len = sliceBytes b off len)
    (hlo : off ≤ i) (hhi : i < off + len) (ha : i < a.length) (hb : i < b.length) :
    a[i] = b[i] := by
  have h1 : (sliceBytes a off len)[i - off]? = (sliceBytes b off len)[i - off]? :=
    congrArg (·[i - off]?) hslice
  simp only [sliceBytes, List.getElem?_take, List.getElem?_drop,
    show i - off < len by omega, ↓reduceIte,
    show off + (i - off) = i by omega,
    List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.some.injEq] at h1
  exact h1

/-- `decodePk` is injective on 32-byte public keys. -/
theorem decodePk_inj {pk₁ pk₂ : List UInt8}
    (h₁ : pk₁.length = 32) (h₂ : pk₂.length = 32)
    (h : decodePk pk₁ = decodePk pk₂) : pk₁ = pk₂ := by
  have hRoot : sliceBytes pk₁ 0 16 = sliceBytes pk₂ 0 16 :=
    sliceBytes_eq_of_bitVec (len := 16) (by omega) (by omega) (congrArg PublicKey.root h)
  have hParam : sliceBytes pk₁ 16 16 = sliceBytes pk₂ 16 16 :=
    sliceBytes_eq_of_bitVec (len := 16) (by omega) (by omega) (congrArg PublicKey.parameter h)
  apply List.ext_getElem (h₁.trans h₂.symm)
  intro i hi₁ hi₂
  by_cases hlt : i < 16
  · exact getElem_eq_of_sliceBytes hRoot (by omega) (by omega) hi₁ hi₂
  · exact getElem_eq_of_sliceBytes hParam (by omega) (by omega) hi₁ hi₂

/-- `decodeMsg` is injective on 32-byte messages. -/
theorem decodeMsg_inj {msg₁ msg₂ : List UInt8}
    (h₁ : msg₁.length = 32) (h₂ : msg₂.length = 32)
    (h : decodeMsg msg₁ = decodeMsg msg₂) : msg₁ = msg₂ := by
  have hAll : sliceBytes msg₁ 0 32 = sliceBytes msg₂ 0 32 :=
    sliceBytes_eq_of_bitVec (len := 32) (by omega) (by omega) h
  apply List.ext_getElem (h₁.trans h₂.symm)
  intro i hi₁ hi₂
  exact getElem_eq_of_sliceBytes hAll (by omega) (by omega) hi₁ hi₂

private theorem layer_bytes_eq {s₁ s₂ : List UInt8} {l : Layer} {i : Nat}
    (h₁ : s₁.length = 2404) (h₂ : s₂.length = 2404)
    (hL : (decodeSig s₁).layers l = (decodeSig s₂).layers l)
    (hlo : sigByteLayerOff l.val ≤ i) (hhi : i < sigByteLayerOff l.val + 1200)
    (hi₁ : i < s₁.length) (hi₂ : i < s₂.length) : s₁[i] = s₂[i] := by
  have hOffBound : sigByteLayerOff l.val + 1200 ≤ 2404 := by
    have := l.isLt
    unfold layerCount at this
    unfold sigByteLayerOff
    omega
  by_cases hc : i < sigByteLayerOff l.val + 16
  · have hSl : sliceBytes s₁ (sigByteLayerOff l.val) 16 = sliceBytes s₂ (sigByteLayerOff l.val) 16 :=
      sliceBytes_eq_of_bitVec (len := 16) (by omega) (by omega)
        (congrArg LayerSignature.randomizer hL)
    exact getElem_eq_of_sliceBytes hSl (by omega) (by omega) hi₁ hi₂
  · by_cases hch : i < sigByteLayerOff l.val + 944
    · let idx : ChainIndex := ⟨(i - (sigByteLayerOff l.val + 16)) / 16, by unfold chainCount; omega⟩
      have hCh := congrFun (congrArg LayerSignature.chainValues hL) idx
      have hSl : sliceBytes s₁ (sigByteLayerOff l.val + 16 + 16 * idx.val) 16 =
                 sliceBytes s₂ (sigByteLayerOff l.val + 16 + 16 * idx.val) 16 :=
        sliceBytes_eq_of_bitVec (len := 16) (by simp only [idx]; omega) (by simp only [idx]; omega) hCh
      exact getElem_eq_of_sliceBytes hSl (by simp only [idx]; omega) (by simp only [idx]; omega) hi₁ hi₂
    · let j : Fin layerHeight :=
        ⟨(i - (sigByteLayerOff l.val + 944)) / 16, by unfold layerHeight; omega⟩
      have hPath := congrFun (congrArg LayerSignature.authenticationPath hL) j
      have hSl : sliceBytes s₁ (sigByteLayerOff l.val + 944 + 16 * j.val) 16 =
                 sliceBytes s₂ (sigByteLayerOff l.val + 944 + 16 * j.val) 16 :=
        sliceBytes_eq_of_bitVec (len := 16) (by simp only [j]; omega) (by simp only [j]; omega) hPath
      exact getElem_eq_of_sliceBytes hSl (by simp only [j]; omega) (by simp only [j]; omega) hi₁ hi₂

/-- `decodeSig` is injective on 2404-byte leanXMSS signatures. -/
theorem decodeSig_inj {sig₁ sig₂ : List UInt8}
    (h₁ : sig₁.length = 2404) (h₂ : sig₂.length = 2404)
    (h : decodeSig sig₁ = decodeSig sig₂) : sig₁ = sig₂ := by
  apply List.ext_getElem (h₁.trans h₂.symm)
  intro i hi₁ hi₂
  by_cases hr : i < 4
  · have hIdx := congrArg (fun s : Signature => s.leafIndex.val) h
    simp only [decodeSig] at hIdx
    have hl₁ := leNatBytes_lt (sliceBytes sig₁ 0 4)
    have hl₂ := leNatBytes_lt (sliceBytes sig₂ 0 4)
    rw [sliceBytes_length (by omega)] at hl₁ hl₂
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hIdx
    have hSl : sliceBytes sig₁ 0 4 = sliceBytes sig₂ 0 4 :=
      leNatBytes_inj ((sliceBytes_length (by omega)).trans (sliceBytes_length (by omega)).symm)
        hIdx
    exact getElem_eq_of_sliceBytes hSl (by omega) (by omega) hi₁ hi₂
  · by_cases hl0 : i < 1204
    · exact layer_bytes_eq (l := ⟨0, by decide⟩) h₁ h₂
        (congrFun (congrArg Signature.layers h) ⟨0, by decide⟩)
        (by simp only [sigByteLayerOff]; omega) (by simp only [sigByteLayerOff]; omega) hi₁ hi₂
    · exact layer_bytes_eq (l := ⟨1, by decide⟩) h₁ h₂
        (congrFun (congrArg Signature.layers h) ⟨1, by decide⟩)
        (by simp only [sigByteLayerOff]; omega) (by simp only [sigByteLayerOff]; omega) hi₁ hi₂

end Native.XmssVerifier
