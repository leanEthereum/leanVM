module

public import Native.Sphincs.Layout

/-!
# Canonical Byte-Decoder Injectivity

Formally proves that `decodePk` (32 bytes), `decodeMsg` (32 bytes), and `decodeSig` (7740 bytes)
in `Native.Sphincs.Layout` are injective on fixed-length byte lists: every byte of every input
buffer participates in the decoded `Sphincs` structure with zero unvalidated padding bytes.
-/

@[expose] public section

namespace Native.SphincsVerifier

open _root_.Sphincs HashSig

private theorem leNatBytes_cons (b : UInt8) (bs : List UInt8) :
    leNatBytes (b :: bs) = b.toNat + 256 * leNatBytes bs := rfl

theorem leNatBytes_lt : ∀ bs : List UInt8, leNatBytes bs < 256 ^ bs.length
  | [] => by simp [leNatBytes]
  | b :: bs => by
    have ih := leNatBytes_lt bs
    have hb : b.toNat < 256 := b.toBitVec.isLt
    rw [leNatBytes_cons, List.length_cons, Nat.pow_succ]
    omega

theorem leNatBytes_inj : ∀ {a b : List UInt8},
    a.length = b.length → leNatBytes a = leNatBytes b → a = b
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hval => by
    rw [leNatBytes_cons, leNatBytes_cons] at hval
    have hx : x.toNat < 256 := x.toBitVec.isLt
    have hy : y.toNat < 256 := y.toBitVec.isLt
    have hxy : x.toNat = y.toNat := by omega
    have hrest : leNatBytes xs = leNatBytes ys := by omega
    have hxeqy : x = y := by
      cases x
      cases y
      congr
      exact BitVec.eq_of_toNat_eq (by simpa using hxy)
    rw [hxeqy, leNatBytes_inj (by simpa using hlen) hrest]

theorem bitVec_ofNat_leNatBytes_inj {n : Nat} {a b : List UInt8}
    (ha : a.length = n) (hb : b.length = n)
    (h : BitVec.ofNat (8 * n) (leNatBytes a) = BitVec.ofNat (8 * n) (leNatBytes b)) : a = b := by
  have hltA : leNatBytes a < 2 ^ (8 * n) := by
    have h1 := leNatBytes_lt a
    rw [ha, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul] at h1
    exact h1
  have hltB : leNatBytes b < 2 ^ (8 * n) := by
    have h1 := leNatBytes_lt b
    rw [hb, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul] at h1
    exact h1
  have hnat := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB] at hnat
  exact leNatBytes_inj (ha.trans hb.symm) hnat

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

private theorem sliceBytes_eq_of_bitVec_rev {a b : List UInt8} {off len : Nat}
    (ha : off + len ≤ a.length) (hb : off + len ≤ b.length)
    (h : BitVec.ofNat (8 * len) (leNatBytes (sliceBytes a off len).reverse) =
         BitVec.ofNat (8 * len) (leNatBytes (sliceBytes b off len).reverse)) :
    sliceBytes a off len = sliceBytes b off len := by
  have hrev := bitVec_ofNat_leNatBytes_inj
    (by rw [List.length_reverse]; exact sliceBytes_length ha)
    (by rw [List.length_reverse]; exact sliceBytes_length hb) h
  exact List.reverse_inj.mp hrev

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
  have hSeed : sliceBytes pk₁ 0 16 = sliceBytes pk₂ 0 16 :=
    sliceBytes_eq_of_bitVec (len := 16) (by omega) (by omega) (congrArg _root_.Sphincs.PublicKey.publicSeed h)
  have hRoot : sliceBytes pk₁ 16 16 = sliceBytes pk₂ 16 16 :=
    sliceBytes_eq_of_bitVec (len := 16) (by omega) (by omega) (congrArg _root_.Sphincs.PublicKey.root h)
  apply List.ext_getElem (h₁.trans h₂.symm)
  intro i hi₁ hi₂
  by_cases hlt : i < 16
  · exact getElem_eq_of_sliceBytes hSeed (by omega) (by omega) hi₁ hi₂
  · exact getElem_eq_of_sliceBytes hRoot (by omega) (by omega) hi₁ hi₂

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
    (h₁ : s₁.length = 7740) (h₂ : s₂.length = 7740)
    (hL : (decodeSig s₁).layers l = (decodeSig s₂).layers l)
    (hlo : sigByteLayerOff l.val ≤ i)
    (hhi : i < sigByteLayerOff l.val + 1028 + 16 * layerHeight l)
    (hi₁ : i < s₁.length) (hi₂ : i < s₂.length) : s₁[i] = s₂[i] := by
  have hOffBound : sigByteLayerOff l.val + 1028 + 16 * layerHeight l ≤ 7740 := by
    fin_cases l <;> decide
  by_cases hc : i < sigByteLayerOff l.val + 4
  · have hCnt := congrArg LayerSignature.counter hL
    have hSl : sliceBytes s₁ (sigByteLayerOff l.val) 4 = sliceBytes s₂ (sigByteLayerOff l.val) 4 :=
      sliceBytes_eq_of_bitVec_rev (len := 4) (by omega) (by omega) hCnt
    exact getElem_eq_of_sliceBytes hSl (by omega) (by omega) hi₁ hi₂
  · by_cases hch : i < sigByteLayerOff l.val + 1028
    · let idx : ChainIndex := ⟨(i - (sigByteLayerOff l.val + 4)) / 16, by unfold chainCount; omega⟩
      have hCh := congrFun (congrArg LayerSignature.chainValues hL) idx
      have hSl : sliceBytes s₁ (sigByteLayerOff l.val + 4 + 16 * idx.val) 16 =
                 sliceBytes s₂ (sigByteLayerOff l.val + 4 + 16 * idx.val) 16 :=
        sliceBytes_eq_of_bitVec (len := 16) (by simp only [idx]; omega) (by simp only [idx]; omega) hCh
      exact getElem_eq_of_sliceBytes hSl (by simp only [idx]; omega) (by simp only [idx]; omega) hi₁ hi₂
    · let j : Fin (layerHeight l) := ⟨(i - (sigByteLayerOff l.val + 1028)) / 16, by omega⟩
      have hPath := congrFun (congrArg LayerSignature.authenticationPath hL) j
      have hSl : sliceBytes s₁ (sigByteLayerOff l.val + 1028 + 16 * j.val) 16 =
                 sliceBytes s₂ (sigByteLayerOff l.val + 1028 + 16 * j.val) 16 :=
        sliceBytes_eq_of_bitVec (len := 16) (by simp only [j]; omega) (by simp only [j]; omega) hPath
      exact getElem_eq_of_sliceBytes hSl (by simp only [j]; omega) (by simp only [j]; omega) hi₁ hi₂

/-- `decodeSig` is injective on 7740-byte canonical leanSPHINCS signatures. -/
theorem decodeSig_inj {sig₁ sig₂ : List UInt8}
    (h₁ : sig₁.length = 7740) (h₂ : sig₂.length = 7740)
    (h : decodeSig sig₁ = decodeSig sig₂) : sig₁ = sig₂ := by
  apply List.ext_getElem (h₁.trans h₂.symm)
  intro i hi₁ hi₂
  by_cases hr : i < 16
  · have hRand : sliceBytes sig₁ 0 16 = sliceBytes sig₂ 0 16 :=
      sliceBytes_eq_of_bitVec (len := 16) (by omega) (by omega) (congrArg Signature.randomizer h)
    exact getElem_eq_of_sliceBytes hRand (by omega) (by omega) hi₁ hi₂
  · by_cases hf : i < 4240
    · let c : ForsTreeIndex := ⟨(i - 16) / 176, by unfold forsTreeCount; omega⟩
      have hc : c.val = (i - 16) / 176 := rfl
      have hFors := congrFun (congrArg Signature.forsOpening h) c
      by_cases hsec : i < 16 + 176 * c.val + 16
      · have hSl : sliceBytes sig₁ (16 + 176 * c.val) 16 = sliceBytes sig₂ (16 + 176 * c.val) 16 :=
          sliceBytes_eq_of_bitVec (len := 16) (by omega) (by omega)
            (congrArg ForsTreeOpening.secret hFors)
        exact getElem_eq_of_sliceBytes hSl (by omega) (by omega) hi₁ hi₂
      · let z : Fin forsTreeHeight :=
          ⟨(i - (32 + 176 * c.val)) / 16, by unfold forsTreeHeight; omega⟩
        have hz : z.val = (i - (32 + 176 * c.val)) / 16 := rfl
        have hPath := congrFun (congrArg ForsTreeOpening.path hFors) z
        have hSl : sliceBytes sig₁ (32 + 176 * c.val + 16 * z.val) 16 =
                   sliceBytes sig₂ (32 + 176 * c.val + 16 * z.val) 16 :=
          sliceBytes_eq_of_bitVec (len := 16) (by omega) (by omega) hPath
        exact getElem_eq_of_sliceBytes hSl (by omega) (by omega) hi₁ hi₂
    · by_cases hl0 : i < 5396
      · exact layer_bytes_eq (l := ⟨0, by decide⟩) h₁ h₂
          (congrFun (congrArg Signature.layers h) ⟨0, by decide⟩)
          (by unfold sigByteLayerOff; simp; omega)
          (by unfold sigByteLayerOff layerHeight; simp; omega) hi₁ hi₂
      · by_cases hl1 : i < 6552
        · exact layer_bytes_eq (l := ⟨1, by decide⟩) h₁ h₂
            (congrFun (congrArg Signature.layers h) ⟨1, by decide⟩)
            (by unfold sigByteLayerOff; simp; omega)
            (by unfold sigByteLayerOff layerHeight; simp; omega) hi₁ hi₂
        · exact layer_bytes_eq (l := ⟨2, by decide⟩) h₁ h₂
            (congrFun (congrArg Signature.layers h) ⟨2, by decide⟩)
            (by unfold sigByteLayerOff; simp; omega)
            (by unfold sigByteLayerOff layerHeight; simp; omega) hi₁ hi₂

end Native.SphincsVerifier
