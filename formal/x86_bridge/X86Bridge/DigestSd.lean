module

public import X86Bridge.BatchADField
public import X86Bridge.WireBytes
public import X86Bridge.HashDa
public import X86Bridge.DecodeRead
public import LeanVM.Protocol.KeccakHash
public import X86.Pilot.SdDefs
public import X86.Pilot.FvPModel
public import X86.Pilot.NodeAggCallees
public import Statement.LeanVmGuestProver

/-!
# `statement_digest`: the x86 model is `formal/`'s `statementDigest`

`Sd`'s contract (`X86.Pilot.SweepSDProgram.statementDigest`) writes Keccak-256 (`keccak256L`) of the header's sixteen
words and the deferred claim's cells, as bytes (`Sd.msgL`): the guest's IV, each claim list's digest, the DA digest
`da::digest` gives, the cells. `sdBytes` is that message over values (the IV's bytes, the claims' bytes, the DA
digest's bytes, the claim), `sdV` the node's `Fns.digest` over a DA digest model: the digest's two elements
(`hash_to_scalars`).

`sdBytes_eq`: on a node statement's values (`formal/`'s claim bytes `claimBytes`, the DA digest's bytes, the cells
`vE` of the claim's), the message is `formal/`'s `statementPreimage`, so its Keccak-256 is `statementDigest`
(`keccak_sdBytes`); `sdV_eq`: `sdV` is then the digest's `h2s`, whose elements are `formal/`'s `digestHalves`
(`h2s_digestBytes`).
-/

@[expose] public section

namespace X86Bridge.Digest

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Guest
open X86.Model (V)
open X86.Pilot.ADModel (lo hi)
open X86.Pilot.NodeAggModel (Claim Root Defer h2s pack16)
open X86.Pilot.ByteVecKit (le8)
open X86.Pilot.HasherModel (keccak256L)
open X86Bridge.BatchAD (vE)

/-! ## The model -/

/-- A state's four lanes' bytes, little-endian. -/
def lanesB (S : X86.Model.Keccak.KeccakState) : List UInt8 :=
  (List.range 4).flatMap fun j => le8 (X86.Model.Keccak.lane S j).toBitVec

/-- **`statement_digest`'s message** over values: the IV's bytes, each claim list's digest, the DA digest's bytes `dw`,
the claim's cells (the point, then the value), sixteen little-endian bytes each. -/
def sdBytes (iv : List UInt8) (xs ss : List Claim) (dw : List UInt8) (defer : Defer) : List UInt8 :=
  iv ++ lanesB (keccak256L xs.flatten) ++ lanesB (keccak256L ss.flatten) ++ dw ++
    (defer.1 ++ [defer.2]).flatMap X86.Pilot.FvPModel.le16

/-- **`statement_digest`** over a DA digest model `daD` (`da::digest`): the digest's two elements. -/
def sdV (daD : Option Root → Option (List UInt8)) (iv : List UInt8) (xs ss : List Claim) (da : Option Root)
    (defer : Defer) : Option (List V) :=
  (daD da).map fun dw => h2s (lanesB (keccak256L (sdBytes iv xs ss dw defer)))

/-! ## Digests -/

theorem le8_word (w : UInt64) : le8 w.toBitVec = wordBytes w := Hash.le8_eq w

theorem lanesB_eq (inp : List UInt8) : lanesB (keccak256L inp) = digestBytes (keccak256 inp) := by
  rw [Hash.keccak256_eq]
  generalize keccak256L inp = S
  have e : digestBytes #v[X86.Model.Keccak.lane S 0, X86.Model.Keccak.lane S 1, X86.Model.Keccak.lane S 2,
      X86.Model.Keccak.lane S 3] = [X86.Model.Keccak.lane S 0, X86.Model.Keccak.lane S 1,
      X86.Model.Keccak.lane S 2, X86.Model.Keccak.lane S 3].flatMap wordBytes := rfl
  rw [e]
  simp only [lanesB, le8_word, List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

theorem flatten_map {α : Type} (f : α → List UInt8) (l : List α) : (l.map f).flatten = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem cells_bytes {defer : Defer} {cs : List E} (hd : cs = (defer.1 ++ [defer.2]).map vE) :
    (defer.1 ++ [defer.2]).flatMap X86.Pilot.FvPModel.le16 = cs.flatMap E.toBytes := by
  rw [hd, List.flatMap_map]
  refine Wire.flatMap_congr fun v _ => ?_
  rw [vE, Wire.toBytes_eOf]
  rfl

/-- **The message is `formal/`'s `statementPreimage`** on a statement's values. -/
theorem sdBytes_eq (seed : Digest) (st : NodeStatement) {defer : Defer}
    (hd : st.deferredClaim.cells = (defer.1 ++ [defer.2]).map vE) :
    sdBytes (digestBytes seed) (st.claims.xmss.map (claimBytes xmssPublicKeyBytes))
        (st.claims.sphincs.map (claimBytes Sphincs.PublicKey.toBytes)) (digestBytes st.claims.daDigest) defer =
      statementPreimage seed st := by
  rw [sdBytes, statementPreimage, lanesB_eq, lanesB_eq, flatten_map, flatten_map, cells_bytes hd]
  rfl

/-- **Keccak-256 of the message is `statementDigest`.** -/
theorem keccak_sdBytes (seed : Digest) (st : NodeStatement) {defer : Defer}
    (hd : st.deferredClaim.cells = (defer.1 ++ [defer.2]).map vE) :
    lanesB (keccak256L (sdBytes (digestBytes seed) (st.claims.xmss.map (claimBytes xmssPublicKeyBytes))
        (st.claims.sphincs.map (claimBytes Sphincs.PublicKey.toBytes)) (digestBytes st.claims.daDigest) defer)) =
      digestBytes (statementDigest seed st) := by
  rw [lanesB_eq, sdBytes_eq seed st hd]
  rfl

/-- **`statement_digest`'s model on a statement's values**: where `da::digest` gives the statement's DA digest, the
two elements of `statementDigest`'s bytes. -/
theorem sdV_eq {daD : Option Root → Option (List UInt8)} (seed : Digest) (st : NodeStatement) {da : Option Root}
    {defer : Defer} (hda : daD da = some (digestBytes st.claims.daDigest))
    (hd : st.deferredClaim.cells = (defer.1 ++ [defer.2]).map vE) :
    sdV daD (digestBytes seed) (st.claims.xmss.map (claimBytes xmssPublicKeyBytes))
        (st.claims.sphincs.map (claimBytes Sphincs.PublicKey.toBytes)) da defer =
      some (h2s (digestBytes (statementDigest seed st))) := by
  rw [sdV, hda, Option.map_some, keccak_sdBytes seed st hd]

/-! ## The digest's elements -/

theorem ofBytes_wordBytes (w : UInt64) : Nat.ofBytes (wordBytes w) = w.toNat := by
  have hw := w.toNat_lt
  simp only [wordBytes, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, Nat.ofBytes]
  norm_num
  omega

theorem pack16_eq (b : List UInt8) : pack16 b = BitVec.ofNat 128 (Nat.ofBytes (b.take 16)) := by
  unfold pack16
  have e : (fun i acc => acc * 256 + (b.getD i 0).toNat) = (fun i acc => (b.getD i 0).toNat + 256 * acc) := by
    funext i acc
    omega
  rw [e, Decode.foldr_range_getD]

theorem pack16_words (w0 w1 : UInt64) (rest : List UInt8) :
    vE (pack16 (wordBytes w0 ++ wordBytes w1 ++ rest)) = E.ofLimbs (K.ofLane w0) (K.ofLane w1) := by
  have h16 : (wordBytes w0 ++ wordBytes w1 ++ rest).take 16 = wordBytes w0 ++ wordBytes w1 := by
    rw [List.append_assoc, List.take_append, wordBytes_length,
      List.take_of_length_le (by rw [wordBytes_length]; decide), show 16 - 8 = 8 from rfl, List.take_append,
      wordBytes_length, List.take_of_length_le (by rw [wordBytes_length]),
      show 8 - 8 = 0 from rfl, List.take_zero, List.append_nil]
  have hn : Nat.ofBytes (wordBytes w0 ++ wordBytes w1) = w0.toNat + 2 ^ 64 * w1.toNat := by
    rw [Decode.ofBytes_append, wordBytes_length, ofBytes_wordBytes, ofBytes_wordBytes]
    rfl
  have h0 := w0.toNat_lt
  have h1 := w1.toNat_lt
  have hlo : lo (BitVec.ofNat 128 (w0.toNat + 2 ^ 64 * w1.toNat)) = w0.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp only [lo, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, Nat.shiftRight_zero]
    omega
  have hhi : hi (BitVec.ofNat 128 (w0.toNat + 2 ^ 64 * w1.toNat)) = w1.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp only [hi, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, Nat.shiftRight_eq_div_pow]
    omega
  rw [pack16_eq, h16, hn, vE, hlo, hhi]
  rfl

/-- **`hash_to_scalars` of a digest's bytes** is `formal/`'s `digestHalves`. -/
theorem h2s_digestBytes (d : Digest) : (h2s (digestBytes d)).map vE = [(digestHalves d).1, (digestHalves d).2] := by
  obtain ⟨⟨l⟩, hl⟩ := d
  match l, hl with
  | [w0, w1, w2, w3], _ =>
    have e : digestBytes ⟨⟨[w0, w1, w2, w3]⟩, rfl⟩ =
        wordBytes w0 ++ wordBytes w1 ++ (wordBytes w2 ++ wordBytes w3) := by
      simp [digestBytes]
    have e2 : (wordBytes w0 ++ wordBytes w1 ++ (wordBytes w2 ++ wordBytes w3)).drop 16 =
        wordBytes w2 ++ wordBytes w3 ++ [] := by
      rw [List.drop_append_of_le_length (by simp [wordBytes_length]), List.drop_of_length_le
        (by simp [wordBytes_length]), List.nil_append, List.append_nil]
    rw [h2s, e, List.map_cons, List.map_cons, List.map_nil, pack16_words, e2, pack16_words]
    rfl

/-! ## `Sd`'s message from memory -/

section
open X86 X86.Pilot.Sd

theorem bytesOf_chunks (d : DataMem) (a : BitVec 64) (k : ℕ) : ∀ n : ℕ,
    bytesOf d a (k * n) = (List.range n).flatMap fun j => bytesOf d (a + BitVec.ofNat 64 (k * j)) k
  | 0 => by simp [bytesOf]
  | n + 1 => by
    rw [Nat.mul_succ, X86.Pilot.ByteVecKit.bytesOf_append, bytesOf_chunks d a k n, List.range_succ,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem flatten_claimsB (d : DataMem) (p : BitVec 64) (n : ℕ) :
    (X86.Pilot.NodeAggCallees.claimsB d p n).flatten = bytesOf d p (64 * n) := by
  rw [bytesOf_chunks, X86.Pilot.NodeAggCallees.claimsB, flatten_map]
  rfl

theorem lB_eq (d : DataMem) (ls : BitVec 64) :
    lB d ls 0 = (X86.Pilot.NodeAggCallees.claimsV d ls).flatten ∧
      lB d ls 1 = (X86.Pilot.NodeAggCallees.claimsV d (ls + 24#64)).flatten := by
  have e : ∀ o : ℕ, ls + 24#64 + BitVec.ofNat 64 o = ls + BitVec.ofNat 64 (24 + o) := fun o => by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  refine ⟨?_, ?_⟩
  · rw [X86.Pilot.NodeAggCallees.claimsV, flatten_claimsB]
    rfl
  · rw [X86.Pilot.NodeAggCallees.claimsV, flatten_claimsB, lB, lp, ln, X86.Pilot.PushKit.ptrAt,
      X86.Pilot.PushKit.lenAt, e, e]

theorem wB_word128 (d : DataMem) (a : BitVec 64) :
    X86.Pilot.FvPModel.le16 (word128 d a) = wB (word d a) ++ wB (word d (a + 8#64)) := by
  rw [X86.Pilot.FvPModel.le16, word128, BatchAD.pair_lo, BatchAD.pair_hi]
  rfl

theorem flatMap_flatten {α β : Type} (f : α → List β) : ∀ l : List (List α),
    l.flatten.flatMap f = l.flatMap fun x => x.flatMap f
  | [] => rfl
  | x :: l => by rw [List.flatten_cons, List.flatMap_append, flatMap_flatten f l, List.flatMap_cons]

theorem elem_wB (d : DataMem) (p : BitVec 64) (j : ℕ) :
    (X86.Pilot.PushKit.elem d p 2 j).flatMap wB =
      X86.Pilot.FvPModel.le16 (word128 d (p + BitVec.ofNat 64 (16 * j))) := by
  have e0 : p + BitVec.ofNat 64 (8 * (2 * j + 0)) = p + BitVec.ofNat 64 (16 * j) := by
    congr 2
    omega
  have e1 : p + BitVec.ofNat 64 (8 * (2 * j + 1)) = p + BitVec.ofNat 64 (16 * j) + 8#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  rw [wB_word128, X86.Pilot.PushKit.elem, show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_cons,
    List.map_nil, e0, e1, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- **The cells' bytes**: `defer.cells()` as `Sd` lays them out, the claim's point and value, sixteen bytes each. -/
theorem cellW_eq (d : DataMem) (s : BitVec 64) :
    (cellW d s).flatMap wB =
      (X86.Pilot.ADCallees.vecV d s ++ [word128 d (s + 24#64)]).flatMap X86.Pilot.FvPModel.le16 := by
  have e : s + 24#64 + 8#64 = s + 32#64 := by
    rw [BitVec.add_assoc]
    rfl
  rw [cellW, List.flatMap_append, List.flatMap_append, X86.Pilot.ADCallees.vecV, X86.Pilot.ADCallees.elV,
    List.flatMap_map, X86.Pilot.PushKit.elems, flatMap_flatten, List.flatMap_map]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [wB_word128, e]
  congr 1
  exact Wire.flatMap_congr fun j _ => elem_wB d _ j

theorem iv_eq {d : DataMem} {g : BitVec 64} (hg : Mapped d (g + 128#64) 32) :
    ((List.range 4).map fun j => word d (g + BitVec.ofNat 64 (128 + 8 * j))).flatMap wB =
      bytesOf d (g + 128#64) 32 := by
  rw [show (32 : ℕ) = 8 * 4 from rfl, bytesOf_chunks d _ 8 4, List.flatMap_map]
  refine Wire.flatMap_congr fun j hj => ?_
  have hj4 := List.mem_range.mp hj
  rw [X86.Pilot.ByteVecKit.bytes8 (hg.shift (o := 8 * j) (n' := 8) (by omega)), BitVec.add_assoc, ← BitVec.ofNat_add]
  rfl

theorem dgW_eq (inp : List UInt8) : (dgW inp).flatMap wB = lanesB (keccak256L inp) := by
  rw [dgW, List.flatMap_map]
  rfl

/-- **`Sd`'s message is `sdBytes`** of what `statement_digest` reads: the IV's 32 bytes, both claim lists, the DA
digest's words `dw` as bytes, the claim's point and value. -/
theorem msgL_eq {d : DataMem} {g ls s : BitVec 64} (dw : ℕ → BitVec 64) (hg : Mapped d (g + 128#64) 32) :
    msgL d g ls s dw =
      sdBytes (bytesOf d (g + 128#64) 32) (X86.Pilot.NodeAggCallees.claimsV d ls)
        (X86.Pilot.NodeAggCallees.claimsV d (ls + 24#64)) ((List.range 4).flatMap fun j => le8 (dw j))
        (X86.Pilot.ADCallees.vecV d s, word128 d (s + 24#64)) := by
  rw [msgL, hdrW, List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_append,
    iv_eq hg, dgW_eq, dgW_eq, cellW_eq, (lB_eq d ls).1, (lB_eq d ls).2, sdBytes,
    List.flatMap_map]
  rfl

/-- **`Sd.Post`'s digest**: `out`'s four words are the lanes of Keccak-256 of `sdBytes` of the arguments, the DA
digest's words `dw` those `da::digest` gives (`DaOk`). -/
theorem post_digest {hX : XHost} {hA : AllocModel} {m m' : MachineData} (hpre : Pre m) (hq : Post m m') :
    ∃ dw, DaOk m.dmem (daOf m) dw ∧ ∀ j < 4, word m'.dmem (outOf m + BitVec.ofNat 64 (8 * j)) =
      (X86.Model.Keccak.lane (keccak256L (sdBytes (bytesOf m.dmem (gOf m + 128#64) 32)
        (X86.Pilot.NodeAggCallees.claimsV m.dmem (lsOf m)) (X86.Pilot.NodeAggCallees.claimsV m.dmem (lsOf m + 24#64))
        ((List.range 4).flatMap fun j => le8 (dw j))
        (X86.Pilot.ADCallees.vecV m.dmem (dfOf m), word128 m.dmem (dfOf m + 24#64)))) j).toBitVec := by
  obtain ⟨dw, hda, hw⟩ := hq.1
  refine ⟨dw, hda, fun j hj => ?_⟩
  rw [hw j hj, msgL_eq dw hpre.gMap]

end

end X86Bridge.Digest

end
