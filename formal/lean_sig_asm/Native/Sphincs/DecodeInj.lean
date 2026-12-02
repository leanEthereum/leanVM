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

/-! ## Canonical byte-encoder round-trips (`decode (encode x) = x`) -/

theorem leNatBytes_natToLeBytes (n x : Nat) : leNatBytes (natToLeBytes n x) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [natToLeBytes, leNatBytes, Nat.mod_one]
  | succ k ih =>
    rw [natToLeBytes, leNatBytes_cons, ih]
    have hmod : (UInt8.ofNat (x % 256)).toNat = x % 256 := by simp
    rw [hmod, Nat.pow_succ']
    have h1 := Nat.div_add_mod x 256
    have h2 := Nat.div_add_mod (x / 256) (256 ^ k)
    have hlt : x % 256 + 256 * ((x / 256) % 256 ^ k) < 256 * 256 ^ k := by
      have hm1 : x % 256 < 256 := Nat.mod_lt x (by decide)
      have hm2 : (x / 256) % 256 ^ k < 256 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
      nlinarith
    have hdiv : x = (x % 256 + 256 * ((x / 256) % 256 ^ k)) + (256 * 256 ^ k) * ((x / 256) / 256 ^ k) := by
      nlinarith
    conv_rhs => rw [hdiv]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem bitVec_ofNat_leNatBytes_natToLeBytes {n : Nat} (v : BitVec (8 * n)) :
    BitVec.ofNat (8 * n) (leNatBytes (natToLeBytes n v.toNat)) = v := by
  rw [leNatBytes_natToLeBytes]
  have hpow : (256 : Nat) ^ n = 2 ^ (8 * n) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
  rw [hpow, Nat.mod_eq_of_lt v.isLt]
  simp

private theorem sliceBytes_append_left {a b : List UInt8} {off len : Nat} (h : off + len ≤ a.length) :
    sliceBytes (a ++ b) off len = sliceBytes a off len := by
  simp only [sliceBytes, List.drop_append, List.take_append]
  have h1 : off ≤ a.length := by omega
  have h2 : len ≤ (a.drop off).length := by simp [List.length_drop]; omega
  rw [Nat.sub_eq_zero_of_le h1, List.drop_zero]
  rw [show len - (a.drop off).length = 0 by omega, List.take_zero, List.append_nil]

private theorem sliceBytes_append_right {a b : List UInt8} {off len : Nat} (h : a.length ≤ off) :
    sliceBytes (a ++ b) off len = sliceBytes b (off - a.length) len := by
  simp only [sliceBytes, List.drop_append]
  rw [List.drop_of_length_le h, List.nil_append]

private theorem sliceBytes_self {a : List UInt8} {len : Nat} (h : a.length = len) :
    sliceBytes a 0 len = a := by
  simp [sliceBytes, h]

private theorem sliceBytes_flatMap_const {α : Type _} (l : List α) (f : α → List UInt8) (k : Nat)
    (hf : ∀ x, (f x).length = k) (i : Nat) (hi : i < l.length) :
    sliceBytes (l.flatMap f) (i * k) k = f l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, List.getElem_cons_zero]
      rw [sliceBytes_append_left (by rw [hf]; omega), sliceBytes_self (hf x)]
    | succ i' =>
      have hlen : (f x).length ≤ (i' + 1) * k := by rw [hf]; nlinarith
      rw [sliceBytes_append_right hlen, hf x,
        show (i' + 1) * k - k = i' * k by rw [Nat.succ_mul]; omega]
      exact ih i' (by simpa using hi)

private theorem sliceBytes_flatMap_finRange {n k : Nat} (f : Fin n → List UInt8)
    (hf : ∀ x, (f x).length = k) (i : Fin n) :
    sliceBytes ((List.finRange n).flatMap f) (i.val * k) k = f i := by
  have h := sliceBytes_flatMap_const (List.finRange n) f k hf i.val (by simp)
  simpa using h

/-- `decodePk (encodePkList pk) = pk`. -/
theorem decodePk_encodePkList (pk : _root_.Sphincs.PublicKey) :
    decodePk (encodePkList pk) = pk := by
  have hseed : (decodePk (encodePkList pk)).publicSeed = pk.publicSeed := by
    change BitVec.ofNat 128 (leNatBytes (sliceBytes (encodePkList pk) 0 16)) = pk.publicSeed
    unfold encodePkList
    rw [sliceBytes_append_left (by rw [natToLeBytes_length]), sliceBytes_self (natToLeBytes_length 16 _)]
    exact bitVec_ofNat_leNatBytes_natToLeBytes (n := 16) pk.publicSeed
  have hroot : (decodePk (encodePkList pk)).root = pk.root := by
    change BitVec.ofNat 128 (leNatBytes (sliceBytes (encodePkList pk) 16 16)) = pk.root
    unfold encodePkList
    rw [sliceBytes_append_right (by rw [natToLeBytes_length]), natToLeBytes_length, Nat.sub_self,
      sliceBytes_self (natToLeBytes_length 16 _)]
    exact bitVec_ofNat_leNatBytes_natToLeBytes (n := 16) pk.root
  cases hd : decodePk (encodePkList pk)
  cases pk
  rw [hd] at hseed hroot
  simp only at hseed hroot
  rw [hseed, hroot]

/-- `decodePk (encodePk pk).toList = pk`. -/
theorem decodePk_encodePk (pk : _root_.Sphincs.PublicKey) :
    decodePk (encodePk pk).toList = pk := by
  simpa [encodePk] using decodePk_encodePkList pk

/-- `encodePk (decodePk pk.toList) = pk` on 32-byte vectors. -/
theorem encodePk_decodePk (pk : Vector UInt8 32) :
    encodePk (decodePk pk.toList) = pk := by
  apply Vector.toList_inj.mp
  exact decodePk_inj (by simp [encodePk, encodePkList_length]) (by simp) (decodePk_encodePk _)

/-- `decodeMsg (encodeMsgList msg) = msg`. -/
theorem decodeMsg_encodeMsgList (msg : Message) :
    decodeMsg (encodeMsgList msg) = msg := by
  simp only [decodeMsg, encodeMsgList]
  rw [sliceBytes_self (natToLeBytes_length 32 _)]
  exact bitVec_ofNat_leNatBytes_natToLeBytes (n := 32) msg

/-- `decodeMsg (encodeMsg msg).toList = msg`. -/
theorem decodeMsg_encodeMsg (msg : Message) :
    decodeMsg (encodeMsg msg).toList = msg := by
  simpa [encodeMsg] using decodeMsg_encodeMsgList msg

/-- `encodeMsg (decodeMsg msg.toList) = msg` on 32-byte vectors. -/
theorem encodeMsg_decodeMsg (msg : Vector UInt8 32) :
    encodeMsg (decodeMsg msg.toList) = msg := by
  apply Vector.toList_inj.mp
  exact decodeMsg_inj (by simp [encodeMsg, encodeMsgList_length]) (by simp) (decodeMsg_encodeMsg _)

private theorem sliceBytes_layer_counter {l : Layer} (ls : LayerSignature l) :
    sliceBytes (encodeLayerSigList ls) 0 4 = (natToLeBytes 4 ls.counter.toNat).reverse := by
  unfold encodeLayerSigList
  have hpre : ((natToLeBytes 4 ls.counter.toNat).reverse ++
      (List.finRange chainCount).flatMap (fun k => encodeDigest128 (ls.chainValues k))).length ≥ 4 := by
    rw [List.length_append, List.length_reverse, natToLeBytes_length]; omega
  rw [sliceBytes_append_left (by omega),
    sliceBytes_append_left (by rw [List.length_reverse, natToLeBytes_length]),
    sliceBytes_self (by rw [List.length_reverse, natToLeBytes_length])]

private theorem sliceBytes_layer_chain {l : Layer} (ls : LayerSignature l) (i : ChainIndex) :
    sliceBytes (encodeLayerSigList ls) (4 + 16 * i.val) 16 = natToLeBytes 16 (ls.chainValues i).toNat := by
  unfold encodeLayerSigList
  have hchLen := length_flatMap_const (List.finRange chainCount) (fun k => encodeDigest128 (ls.chainValues k)) 16
    (fun _ => natToLeBytes_length 16 _)
  have hi : i.val < 64 := i.isLt
  have hpreLen : ((natToLeBytes 4 ls.counter.toNat).reverse ++
      (List.finRange chainCount).flatMap (fun k => encodeDigest128 (ls.chainValues k))).length = 1028 := by
    rw [List.length_append, List.length_reverse, natToLeBytes_length, hchLen, List.length_finRange]; decide
  rw [sliceBytes_append_left (by rw [hpreLen]; omega),
    sliceBytes_append_right (by rw [List.length_reverse, natToLeBytes_length]; omega),
    List.length_reverse, natToLeBytes_length, show 4 + 16 * i.val - 4 = i.val * 16 by omega]
  exact sliceBytes_flatMap_finRange (fun k => encodeDigest128 (ls.chainValues k))
    (fun _ => natToLeBytes_length 16 _) i

private theorem sliceBytes_layer_path {l : Layer} (ls : LayerSignature l) (j : Fin (layerHeight l)) :
    sliceBytes (encodeLayerSigList ls) (1028 + 16 * j.val) 16 = natToLeBytes 16 (ls.authenticationPath j).toNat := by
  unfold encodeLayerSigList
  have hchLen := length_flatMap_const (List.finRange chainCount) (fun k => encodeDigest128 (ls.chainValues k)) 16
    (fun _ => natToLeBytes_length 16 _)
  have hpre : ((natToLeBytes 4 ls.counter.toNat).reverse ++
      (List.finRange chainCount).flatMap (fun k => encodeDigest128 (ls.chainValues k))).length = 1028 := by
    rw [List.length_append, List.length_reverse, natToLeBytes_length, hchLen, List.length_finRange]
    decide
  rw [sliceBytes_append_right (by omega), hpre, show 1028 + 16 * j.val - 1028 = j.val * 16 by omega]
  exact sliceBytes_flatMap_finRange (fun k => encodeDigest128 (ls.authenticationPath k))
    (fun _ => natToLeBytes_length 16 _) j

private theorem sliceBytes_sig_layer (sig : Signature) (l : Layer) {off len : Nat}
    (hlen : off + len ≤ 1028 + 16 * layerHeight l) :
    sliceBytes (encodeSigList sig) (sigByteLayerOff l.val + off) len =
      sliceBytes (encodeLayerSigList (sig.layers l)) off len := by
  have hforsLen := length_flatMap_const (List.finRange forsTreeCount)
    (fun c => encodeForsOpeningList (sig.forsOpening c)) 176 (fun _ => encodeForsOpeningList_length _)
  have hpre0 : (encodeDigest128 sig.randomizer ++
      (List.finRange forsTreeCount).flatMap (fun c => encodeForsOpeningList (sig.forsOpening c))).length = 4240 := by
    rw [List.length_append, natToLeBytes_length, hforsLen, List.length_finRange]; decide
  have hl0 : (encodeLayerSigList (sig.layers ⟨0, by decide⟩)).length = 1156 := by
    rw [encodeLayerSigList_length]; decide
  have hl1 : (encodeLayerSigList (sig.layers ⟨1, by decide⟩)).length = 1156 := by
    rw [encodeLayerSigList_length]; decide
  fin_cases l
  · have hlen0 : off + len ≤ 1156 := by simpa [layerHeight] using hlen
    change sliceBytes (encodeSigList sig) (4240 + off) len =
      sliceBytes (encodeLayerSigList (sig.layers ⟨0, by decide⟩)) off len
    unfold encodeSigList
    rw [sliceBytes_append_left (by rw [List.length_append, List.length_append, hpre0, hl0, hl1]; omega),
      sliceBytes_append_left (by rw [List.length_append, hpre0, hl0]; omega),
      sliceBytes_append_right (by rw [hpre0]; omega), hpre0, Nat.add_sub_cancel_left]
  · have hlen1 : off + len ≤ 1156 := by simpa [layerHeight] using hlen
    change sliceBytes (encodeSigList sig) (5396 + off) len =
      sliceBytes (encodeLayerSigList (sig.layers ⟨1, by decide⟩)) off len
    unfold encodeSigList
    rw [sliceBytes_append_left (by rw [List.length_append, List.length_append, hpre0, hl0, hl1]; omega),
      sliceBytes_append_right (by rw [List.length_append, hpre0, hl0]; omega),
      List.length_append, hpre0, hl0, show 5396 + off - (4240 + 1156) = off by omega]
  · change sliceBytes (encodeSigList sig) (6552 + off) len =
      sliceBytes (encodeLayerSigList (sig.layers ⟨2, by decide⟩)) off len
    unfold encodeSigList
    rw [sliceBytes_append_right (by rw [List.length_append, List.length_append, hpre0, hl0, hl1]; omega),
      List.length_append, List.length_append, hpre0, hl0, hl1,
      show 6552 + off - (4240 + 1156 + 1156) = off by omega]

private theorem sliceBytes_sig_randomizer (sig : Signature) :
    sliceBytes (encodeSigList sig) 0 16 = natToLeBytes 16 sig.randomizer.toNat := by
  have hforsLen := length_flatMap_const (List.finRange forsTreeCount)
    (fun c => encodeForsOpeningList (sig.forsOpening c)) 176 (fun _ => encodeForsOpeningList_length _)
  have hpre0 : (encodeDigest128 sig.randomizer ++
      (List.finRange forsTreeCount).flatMap (fun c => encodeForsOpeningList (sig.forsOpening c))).length = 4240 := by
    rw [List.length_append, natToLeBytes_length, hforsLen, List.length_finRange]; decide
  unfold encodeSigList
  rw [sliceBytes_append_left (by rw [List.length_append, List.length_append, hpre0]; omega),
    sliceBytes_append_left (by rw [List.length_append, hpre0]; omega),
    sliceBytes_append_left (by rw [hpre0]; omega),
    sliceBytes_append_left (by rw [natToLeBytes_length]),
    sliceBytes_self (natToLeBytes_length 16 _)]
  rfl

private theorem sliceBytes_sig_fors (sig : Signature) (c : ForsTreeIndex) :
    sliceBytes (encodeSigList sig) (16 + 176 * c.val) 176 = encodeForsOpeningList (sig.forsOpening c) := by
  have hc : c.val < 24 := c.isLt
  have hforsLen := length_flatMap_const (List.finRange forsTreeCount)
    (fun k => encodeForsOpeningList (sig.forsOpening k)) 176 (fun _ => encodeForsOpeningList_length _)
  have hpre0 : (encodeDigest128 sig.randomizer ++
      (List.finRange forsTreeCount).flatMap (fun k => encodeForsOpeningList (sig.forsOpening k))).length = 4240 := by
    rw [List.length_append, natToLeBytes_length, hforsLen, List.length_finRange]; decide
  unfold encodeSigList
  rw [sliceBytes_append_left (by rw [List.length_append, List.length_append, hpre0]; omega),
    sliceBytes_append_left (by rw [List.length_append, hpre0]; omega),
    sliceBytes_append_left (by rw [hpre0]; omega),
    sliceBytes_append_right (by rw [natToLeBytes_length]; omega),
    natToLeBytes_length, show 16 + 176 * c.val - 16 = c.val * 176 by omega]
  exact sliceBytes_flatMap_finRange (fun k => encodeForsOpeningList (sig.forsOpening k))
    (fun _ => encodeForsOpeningList_length _) c

private theorem sliceBytes_sub {bs : List UInt8} {base total off len : Nat} (h : off + len ≤ total) :
    sliceBytes (sliceBytes bs base total) off len = sliceBytes bs (base + off) len := by
  simp only [sliceBytes, List.drop_take, List.drop_drop, List.take_take]
  rw [Nat.min_eq_left (by omega)]

/-- `decodeSig (encodeSigList sig) = sig`. -/
theorem decodeSig_encodeSigList (sig : Signature) :
    decodeSig (encodeSigList sig) = sig := by
  have hrand : (decodeSig (encodeSigList sig)).randomizer = sig.randomizer := by
    change BitVec.ofNat 128 (leNatBytes (sliceBytes (encodeSigList sig) 0 16)) = sig.randomizer
    rw [sliceBytes_sig_randomizer]
    exact bitVec_ofNat_leNatBytes_natToLeBytes (n := 16) sig.randomizer
  have hfors : (decodeSig (encodeSigList sig)).forsOpening = sig.forsOpening := by
    funext c
    have hsec : ((decodeSig (encodeSigList sig)).forsOpening c).secret = (sig.forsOpening c).secret := by
      change BitVec.ofNat 128 (leNatBytes (sliceBytes (encodeSigList sig) (16 + 176 * c.val) 16)) = _
      have h1 := sliceBytes_sub (bs := encodeSigList sig) (base := 16 + 176 * c.val) (total := 176)
        (off := 0) (len := 16) (by decide)
      rw [Nat.add_zero, sliceBytes_sig_fors] at h1
      rw [← h1]
      unfold encodeForsOpeningList
      rw [sliceBytes_append_left (by rw [natToLeBytes_length]), sliceBytes_self (natToLeBytes_length 16 _)]
      exact bitVec_ofNat_leNatBytes_natToLeBytes (n := 16) (sig.forsOpening c).secret
    have hpath : ((decodeSig (encodeSigList sig)).forsOpening c).path = (sig.forsOpening c).path := by
      funext z
      have hz : z.val < 10 := z.isLt
      change BitVec.ofNat 128 (leNatBytes (sliceBytes (encodeSigList sig) (32 + 176 * c.val + 16 * z.val) 16)) = _
      have h1 := sliceBytes_sub (bs := encodeSigList sig) (base := 16 + 176 * c.val) (total := 176)
        (off := 16 + 16 * z.val) (len := 16) (by omega)
      rw [show 16 + 176 * c.val + (16 + 16 * z.val) = 32 + 176 * c.val + 16 * z.val by omega,
        sliceBytes_sig_fors] at h1
      rw [← h1]
      unfold encodeForsOpeningList
      rw [sliceBytes_append_right (by rw [natToLeBytes_length]; omega), natToLeBytes_length,
        show 16 + 16 * z.val - 16 = z.val * 16 by omega,
        sliceBytes_flatMap_finRange (fun k => encodeDigest128 ((sig.forsOpening c).path k))
          (fun _ => natToLeBytes_length 16 _) z]
      exact bitVec_ofNat_leNatBytes_natToLeBytes (n := 16) ((sig.forsOpening c).path z)
    cases hd1 : (decodeSig (encodeSigList sig)).forsOpening c
    cases hd2 : sig.forsOpening c
    rw [hd1, hd2] at hsec hpath
    simp only at hsec hpath
    rw [hsec, hpath]
  have hlayers : (decodeSig (encodeSigList sig)).layers = sig.layers := by
    funext l
    have hcnt : ((decodeSig (encodeSigList sig)).layers l).counter = (sig.layers l).counter := by
      change BitVec.ofNat 32 (leNatBytes (sliceBytes (encodeSigList sig) (sigByteLayerOff l.val) 4).reverse) = _
      have h1 := sliceBytes_sig_layer sig l (off := 0) (len := 4) (by omega)
      rw [Nat.add_zero] at h1
      rw [h1, sliceBytes_layer_counter, List.reverse_reverse]
      exact bitVec_ofNat_leNatBytes_natToLeBytes (n := 4) (sig.layers l).counter
    have hchs : ((decodeSig (encodeSigList sig)).layers l).chainValues = (sig.layers l).chainValues := by
      funext i
      have hi : i.val < 64 := i.isLt
      change BitVec.ofNat 128 (leNatBytes (sliceBytes (encodeSigList sig) (sigByteLayerOff l.val + 4 + 16 * i.val) 16)) = _
      have h1 := sliceBytes_sig_layer sig l (off := 4 + 16 * i.val) (len := 16) (by omega)
      rw [show sigByteLayerOff l.val + (4 + 16 * i.val) = sigByteLayerOff l.val + 4 + 16 * i.val by omega] at h1
      rw [h1, sliceBytes_layer_chain]
      exact bitVec_ofNat_leNatBytes_natToLeBytes (n := 16) ((sig.layers l).chainValues i)
    have hauth : ((decodeSig (encodeSigList sig)).layers l).authenticationPath = (sig.layers l).authenticationPath := by
      funext j
      have hj : j.val < layerHeight l := j.isLt
      change BitVec.ofNat 128 (leNatBytes (sliceBytes (encodeSigList sig) (sigByteLayerOff l.val + 1028 + 16 * j.val) 16)) = _
      have h1 := sliceBytes_sig_layer sig l (off := 1028 + 16 * j.val) (len := 16) (by omega)
      rw [show sigByteLayerOff l.val + (1028 + 16 * j.val) = sigByteLayerOff l.val + 1028 + 16 * j.val by omega] at h1
      rw [h1, sliceBytes_layer_path]
      exact bitVec_ofNat_leNatBytes_natToLeBytes (n := 16) ((sig.layers l).authenticationPath j)
    cases hd1 : (decodeSig (encodeSigList sig)).layers l
    cases hd2 : sig.layers l
    rw [hd1, hd2] at hcnt hchs hauth
    simp only at hcnt hchs hauth
    rw [hcnt, hchs, hauth]
  cases hd : decodeSig (encodeSigList sig)
  cases sig
  rw [hd] at hrand hfors hlayers
  simp only at hrand hfors hlayers
  rw [hrand, hfors, hlayers]

/-- `decodeSig (encodeSig sig).toList = sig`. -/
theorem decodeSig_encodeSig (sig : Signature) :
    decodeSig (encodeSig sig).toList = sig := by
  simpa [encodeSig] using decodeSig_encodeSigList sig

/-- `encodeSig (decodeSig sig.toList) = sig` on 7740-byte vectors. -/
theorem encodeSig_decodeSig (sig : Vector UInt8 7740) :
    encodeSig (decodeSig sig.toList) = sig := by
  apply Vector.toList_inj.mp
  exact decodeSig_inj (by simp [encodeSig, encodeSigList_length]) (by simp) (decodeSig_encodeSig _)

end Native.SphincsVerifier
