module

public import X86Bridge.WitXStrm
public import X86Bridge.WitSHash

/-!
# `lean_sphincs_hints`' element: the x86 model's reads are the decoded signer's fields

The binary holds a raw leanSPHINCS signer as 7804 bytes (`FvPModel.sElem`). Over a memory holding them, every read of
`NewCall0SModel` is a field of `formal/`'s decoded signer (`sphincsPublicKeyOf`, `messageOf`, `sphincsSignatureOf`):
`PK.seed`, `PK.root`, the message, the randomizer, each FORS tree's secret and path, each layer's path, chain values
and counter (bytes, and `word128` cells). A pushed `v16` of 16 bytes is `formal/`'s cell of them (`vE_v16`). `SRel`
collects these facts; `srel_of` proves it.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM.FvEntry LeanVM.Parameters
open X86.Pilot.NewCall0SModel (seedB rootS msgS randA secA fpA pnA lyA wA ctrN sL hL v16)
open X86.Pilot.FvPModel (sElem sOff sHt)
open X86Bridge.BatchAD (vE)

/-! ## Uniform blocks -/

theorem length_flatMap_range {α : Type} (f : ℕ → List α) (B : ℕ) :
    ∀ n, (∀ k, k < n → (f k).length = B) → ((List.range n).flatMap f).length = B * n
  | 0, _ => by simp
  | n + 1, hf => by
    rw [List.range_succ, List.flatMap_append, List.length_append,
      length_flatMap_range f B n (fun k hk => hf k (by omega))]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hf n (by omega), Nat.mul_succ]

theorem slice_flatMap_range {α : Type} (f : ℕ → List α) (B : ℕ) :
    ∀ n, (∀ k, k < n → (f k).length = B) → ∀ k o len, k < n → o + len ≤ B →
      slice ((List.range n).flatMap f) (B * k + o) len = slice (f k) o len
  | 0, _, _, _, _, hk, _ => absurd hk (by omega)
  | n + 1, hf, k, o, len, hk, ho => by
    have hl := length_flatMap_range f B n (fun j hj => hf j (by omega))
    rw [List.range_succ, List.flatMap_append]
    by_cases hkn : k < n
    · have hm := Nat.mul_le_mul_left B (show k + 1 ≤ n by omega)
      rw [Nat.mul_succ] at hm
      rw [slice_append_left (by rw [hl]; omega)]
      exact slice_flatMap_range f B n (fun j hj => hf j (by omega)) k o len hkn ho
    · have hk' : k = n := by omega
      subst hk'
      rw [slice_append_right (by rw [hl]; omega), hl, show B * k + o - B * k = o by omega]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-! ## The element -/

theorem sHt_0 : sHt 0 = 8 := rfl
theorem sHt_1 : sHt 1 = 8 := rfl
theorem sHt_2 : sHt 2 = 10 := rfl
theorem sOff_0 : sOff 0 = 4240 := rfl
theorem sOff_1 : sOff 1 = 5396 := rfl
theorem sOff_2 : sOff 2 = 6552 := rfl
theorem sL_0 : sL 0 = 0 := rfl
theorem sL_1 : sL 1 = 8 := rfl
theorem sL_2 : sL 2 = 16 := rfl

/-- FORS tree `c`'s 176 wire bytes: its secret, then its path. -/
def sTree (g : List UInt8) (c : ℕ) : List UInt8 := slice g (16 + 176 * c) 176
/-- Layer `l`'s wire bytes: its counter, chain values, path. -/
def sLay (g : List UInt8) (l : ℕ) : List UInt8 := slice g (sOff l) (1028 + 16 * sHt l)
/-- The element's FORS part: each tree's path, then its secret. -/
def sFors (g : List UInt8) : List UInt8 := (List.range 24).flatMap fun c => (sTree g c).drop 16 ++ (sTree g c).take 16
/-- The element's layers' paths. -/
def sPaths (g : List UInt8) : List UInt8 := (List.range 3).flatMap fun l => (sLay g l).drop 1028
/-- The element's layers: chain values, then the counter's bytes reversed. -/
def sWots (g : List UInt8) : List UInt8 :=
  (List.range 3).flatMap fun l => ((sLay g l).drop 4).take 1024 ++ ((sLay g l).take 4).reverse

theorem sElem_eq (s : List UInt8 × List UInt8 × List UInt8) :
    sElem s = s.1 ++ s.2.1 ++ sFors s.2.2 ++ sPaths s.2.2 ++ s.2.2.take 16 ++ sWots s.2.2 := rfl

section
variable {g : List UInt8} (hg : g.length = 7740)
include hg

theorem sTree_length {c : ℕ} (hc : c < 24) : (sTree g c).length = 176 := slice_length (by omega)

theorem sLay_length {l : ℕ} (hl : l < 3) : (sLay g l).length = 1028 + 16 * sHt l := by
  refine slice_length ?_
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;>
    simp only [sOff_0, sOff_1, sOff_2, sHt_0, sHt_1, sHt_2] <;> omega

theorem sForsB_length {c : ℕ} (hc : c < 24) : ((sTree g c).drop 16 ++ (sTree g c).take 16).length = 176 := by
  simp only [List.length_append, List.length_drop, List.length_take, sTree_length hg hc]
  omega

theorem sWotsB_length {l : ℕ} (hl : l < 3) : (((sLay g l).drop 4).take 1024 ++ ((sLay g l).take 4).reverse).length =
    1028 := by
  have := sLay_length hg hl
  simp only [List.length_append, List.length_take, List.length_drop, List.length_reverse, this]
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> simp only [sHt_0, sHt_1, sHt_2] <;> omega

theorem sFors_length : (sFors g).length = 4224 := length_flatMap_range _ 176 24 fun _ hc => sForsB_length hg hc

theorem sPaths_d (l : ℕ) (hl : l < 3) : ((sLay g l).drop 1028).length = 16 * sHt l := by
  rw [List.length_drop, sLay_length hg hl]
  omega

theorem sPaths_length : (sPaths g).length = 416 := by
  rw [sPaths, show List.range 3 = [0, 1, 2] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, sPaths_d hg 0 (by omega),
    sPaths_d hg 1 (by omega), sPaths_d hg 2 (by omega), sHt_0, sHt_1, sHt_2]

theorem sWots_length : (sWots g).length = 3084 := length_flatMap_range _ 1028 3 fun _ hl => sWotsB_length hg hl

/-- Tree `c`'s secret. -/
theorem sFors_sec {c : ℕ} (hc : c < 24) : slice (sFors g) (176 * c + 160) 16 = slice g (16 + 176 * c) 16 := by
  rw [sFors, slice_flatMap_range _ 176 24 (fun _ hc => sForsB_length hg hc) c 160 16 hc (by omega),
    slice_append_right (by rw [List.length_drop, sTree_length hg hc]), List.length_drop,
    sTree_length hg hc, take_slice, slice_slice _ (by omega), sTree, slice_slice _ (by omega)]
  exact slice_off (by omega)

/-- Tree `c`'s path node `z`. -/
theorem sFors_path {c z : ℕ} (hc : c < 24) (hz : z < 10) :
    slice (sFors g) (176 * c + 16 * z) 16 = slice g (16 + 176 * c + 16 + 16 * z) 16 := by
  rw [sFors, slice_flatMap_range _ 176 24 (fun _ hc => sForsB_length hg hc) c (16 * z) 16 hc (by omega),
    slice_append_left (by rw [List.length_drop, sTree_length hg hc]; omega), slice_drop, sTree,
    slice_slice _ (by omega)]
  exact slice_off (by omega)

omit hg in
theorem sLay_node {l z : ℕ} (hz : z < sHt l) :
    slice ((sLay g l).drop 1028) (16 * z) 16 = slice g (sOff l + 1028 + 16 * z) 16 := by
  rw [slice_drop, sLay, slice_slice _ (show 1028 + 16 * z + 16 ≤ 1028 + 16 * sHt l by omega)]
  exact slice_off (by omega)

/-- Layer `l`'s path node `z`. -/
theorem sPaths_node {l z : ℕ} (hl : l < 3) (hz : z < sHt l) :
    slice (sPaths g) (16 * (sL l + z)) 16 = slice g (sOff l + 1028 + 16 * z) 16 := by
  have d0 : ((sLay g 0).drop 1028).length = 128 := by rw [sPaths_d hg 0 (by omega), sHt_0]
  have d1 : ((sLay g 1).drop 1028).length = 128 := by rw [sPaths_d hg 1 (by omega), sHt_1]
  have hs : sPaths g = (sLay g 0).drop 1028 ++ ((sLay g 1).drop 1028 ++ (sLay g 2).drop 1028) := by
    simp only [sPaths, show List.range 3 = [0, 1, 2] from rfl, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [hs]
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
  · have hz' : z < 8 := hz
    have a : 16 * (sL 0 + z) + 16 ≤ ((sLay g 0).drop 1028).length := by rw [d0, sL_0]; omega
    rw [slice_append_left a, show 16 * (sL 0 + z) = 16 * z by rw [sL_0, Nat.zero_add]]
    exact sLay_node hz
  · have hz' : z < 8 := hz
    have a : ((sLay g 0).drop 1028).length ≤ 16 * (sL 1 + z) := by rw [d0, sL_1]; omega
    rw [slice_append_right a, d0]
    have b : 16 * (sL 1 + z) - 128 + 16 ≤ ((sLay g 1).drop 1028).length := by rw [d1, sL_1]; omega
    rw [slice_append_left b, show 16 * (sL 1 + z) - 128 = 16 * z by rw [sL_1]; omega]
    exact sLay_node hz
  · have a : ((sLay g 0).drop 1028).length ≤ 16 * (sL 2 + z) := by rw [d0, sL_2]; omega
    rw [slice_append_right a, d0]
    have b : ((sLay g 1).drop 1028).length ≤ 16 * (sL 2 + z) - 128 := by rw [d1, sL_2]; omega
    rw [slice_append_right b, d1, show 16 * (sL 2 + z) - 128 - 128 = 16 * z by rw [sL_2]; omega]
    exact sLay_node hz

/-- Layer `l`'s chain value `c`. -/
theorem sWots_chain {l c : ℕ} (hl : l < 3) (hc : c < 64) :
    slice (sWots g) (1028 * l + 16 * c) 16 = slice g (sOff l + 4 + 16 * c) 16 := by
  have hL := sLay_length hg hl
  have hh : 4 + 1024 ≤ 1028 + 16 * sHt l := by omega
  rw [sWots, slice_flatMap_range _ 1028 3 (fun _ hl => sWotsB_length hg hl) l (16 * c) 16 hl (by omega),
    slice_append_left (by rw [List.length_take, List.length_drop, hL]; omega), take_slice,
    slice_slice _ (by omega), slice_drop, sLay, slice_slice _ (by omega)]
  exact slice_off (by omega)

/-- Layer `l`'s counter, its wire bytes reversed. -/
theorem sWots_ctr {l : ℕ} (hl : l < 3) : slice (sWots g) (1028 * l + 1024) 4 = (slice g (sOff l) 4).reverse := by
  have hL := sLay_length hg hl
  have h4 : (((sLay g l).drop 4).take 1024).length = 1024 := by
    rw [List.length_take, List.length_drop, hL]; omega
  have hr : (((sLay g l).take 4).reverse).length = 4 := by
    rw [List.length_reverse, List.length_take, hL]; omega
  rw [sWots, slice_flatMap_range _ 1028 3 (fun _ hl => sWotsB_length hg hl) l 1024 4 hl (by omega),
    slice_append_right (by rw [h4]), h4]
  refine (slice_all hr).trans ?_
  rw [sLay, take_slice, slice_slice _ (by omega)]
  rfl

end

section
variable {s : List UInt8 × List UInt8 × List UInt8} (h1 : s.1.length = 32) (h2 : s.2.1.length = 32)
  (h3 : s.2.2.length = 7740)
include h1 h2 h3

theorem sElem_fors {o n : ℕ} (h : o + n ≤ 4224) : slice (sElem s) (64 + o) n = slice (sFors s.2.2) o n := by
  have hF := sFors_length h3
  have hP := sPaths_length h3
  rw [sElem_eq, slice_append_left, slice_append_left, slice_append_left, slice_append_right]
  · exact slice_off (by simp only [List.length_append, h1, h2]; omega)
  all_goals simp only [List.length_append, List.length_take, h1, h2, hF, hP]
  all_goals omega

theorem sElem_paths {o n : ℕ} (h : o + n ≤ 416) : slice (sElem s) (4288 + o) n = slice (sPaths s.2.2) o n := by
  have hF := sFors_length h3
  have hP := sPaths_length h3
  rw [sElem_eq, slice_append_left, slice_append_left, slice_append_right]
  · exact slice_off (by simp only [List.length_append, h1, h2, hF]; omega)
  all_goals simp only [List.length_append, List.length_take, h1, h2, hF, hP]
  all_goals omega

theorem sElem_rand : slice (sElem s) 4704 16 = slice s.2.2 0 16 := by
  have hF := sFors_length h3
  have hP := sPaths_length h3
  rw [sElem_eq, slice_append_left, slice_append_right, take_slice, slice_slice]
  · exact slice_off (by simp only [List.length_append, h1, h2, hF, hP])
  all_goals simp only [List.length_append, List.length_take, h1, h2, hF, hP]
  all_goals omega

theorem sElem_wots (o n : ℕ) : slice (sElem s) (4720 + o) n = slice (sWots s.2.2) o n := by
  have hF := sFors_length h3
  have hP := sPaths_length h3
  rw [sElem_eq, slice_append_right]
  · exact slice_off (by simp only [List.length_append, List.length_take, h1, h2, hF, hP, h3]; omega)
  simp only [List.length_append, List.length_take, h1, h2, hF, hP, h3]
  omega

theorem sElem_seed : slice (sElem s) 0 16 = s.1.take 16 := by
  have hF := sFors_length h3
  have hP := sPaths_length h3
  rw [sElem_eq, slice_append_left, slice_append_left, slice_append_left, slice_append_left, slice_append_left,
    ← take_slice]
  all_goals simp only [List.length_append, List.length_take, h1, h2, hF, hP]
  all_goals omega

theorem sElem_root : slice (sElem s) 16 16 = s.1.drop 16 := by
  have hF := sFors_length h3
  have hP := sPaths_length h3
  rw [sElem_eq, slice_append_left, slice_append_left, slice_append_left, slice_append_left, slice_append_left,
    slice, List.take_of_length_le]
  all_goals simp only [List.length_append, List.length_take, List.length_drop, h1, h2, hF, hP]
  all_goals omega

theorem sElem_msg : slice (sElem s) 32 32 = s.2.1 := by
  have hF := sFors_length h3
  have hP := sPaths_length h3
  rw [sElem_eq, slice_append_left, slice_append_left, slice_append_left, slice_append_left, slice_append_right]
  · rw [h1]
    exact slice_all h2
  all_goals simp only [List.length_append, List.length_take, h1, h2, hF, hP]
  all_goals omega

end

/-! ## Memory reads -/

theorem wordN4_toNat {d : DataMem} {a : BitVec 64} (hM : Mapped d a 4) :
    (wordN d a 4).toNat = Nat.ofBytes (bytesOf d a 4) := by
  have hget : ∀ i < 4, d.get? (a + BitVec.ofNat 64 i) = some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := by
    intro i hi
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hM i hi)
    rw [hy]
    rfl
  unfold wordN
  rw [X86.Sym.loadInt_of_get? _ _ 4 _ hget, Option.getD_some, X86.Sym.ofBytes_natCast, BitVec.ofInt_natCast,
    BitVec.toNat_ofNat]
  have hlt := X86Bridge.Decode.ofBytes_lt (bytesOf d a 4)
  have hl : (bytesOf d a 4).length = 4 := by simp [bytesOf]
  rw [hl] at hlt
  show Nat.ofBytes (bytesOf d a 4) % 2 ^ 64 = _
  omega

/-- **16 pushed bytes as a register are `formal/`'s cell of them.** -/
theorem vE_v16 {b : List UInt8} (hb : b.length = 16) : vE (v16 b) = LeanVM.Guest.Prover.cellOfBytes b := by
  have hA : b = b.take 8 ++ b.drop 8 := (List.take_append_drop 8 b).symm
  have ha := X86Bridge.Decode.ofBytes_lt (b.take 8)
  have hc := X86Bridge.Decode.ofBytes_lt (b.drop 8)
  have l8 : (b.take 8).length = 8 := by simp [hb]
  have d8 : (b.drop 8).length = 8 := by simp [hb]
  rw [l8] at ha
  rw [d8] at hc
  have hN : b.foldr (fun x a => x.toNat + 256 * a) 0 = Nat.ofBytes (b.take 8) + 2 ^ 64 * Nat.ofBytes (b.drop 8) := by
    show LeanVM.FvEntry.leNat b = _
    rw [X86Bridge.Decode.leNat_eq, hA, X86Bridge.Decode.ofBytes_append, List.take_append_drop, l8]
    rfl
  have e0 : X86.Pilot.ADModel.lo (v16 b) = (LeanVM.Protocol.KeccakHash.littleEndianLane b 0).toBitVec := by
    rw [X86Bridge.Hash.littleEndianLane_eq]
    apply BitVec.eq_of_toNat_eq
    have hm : (List.range 8).map (fun k => b.getD (8 * 0 + k) 0) = b.take 8 :=
      List.ext_getElem (by simp [hb]) fun i h1 h2 => by
        simp only [List.length_map, List.length_range] at h1
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < b.length by omega)]
    rw [hm]
    simp only [X86.Pilot.ADModel.lo, v16, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
      hN, Nat.shiftRight_zero]
    omega
  have e1 : X86.Pilot.ADModel.hi (v16 b) = (LeanVM.Protocol.KeccakHash.littleEndianLane b 1).toBitVec := by
    rw [X86Bridge.Hash.littleEndianLane_eq]
    apply BitVec.eq_of_toNat_eq
    have hm : (List.range 8).map (fun k => b.getD (8 * 1 + k) 0) = b.drop 8 :=
      List.ext_getElem (by simp [hb]) fun i h1 h2 => by
        simp only [List.length_map, List.length_range] at h1
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 8 + i < b.length by omega)]
    rw [hm]
    simp only [X86.Pilot.ADModel.hi, v16, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
      hN, Nat.shiftRight_eq_div_pow]
    have : (Nat.ofBytes (b.take 8) + 2 ^ 64 * Nat.ofBytes (b.drop 8)) % 2 ^ 128 =
        Nat.ofBytes (b.take 8) + 2 ^ 64 * Nat.ofBytes (b.drop 8) := Nat.mod_eq_of_lt (by omega)
    have ha' : Nat.ofBytes (b.take 8) < 2 ^ 64 := ha
    rw [this, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha', Nat.zero_add]
  unfold vE X86Bridge.Hash.eOf
  exact congrArg₂ E.ofLimbs (congrArg BF64.ofBitVec e0) (congrArg BF64.ofBitVec e1)

theorem vE_v16_le (x : BitVec 128) : vE (v16 (HashSig.littleEndianBytes 16 x)) = LeanVM.Guest.Prover.cell128 x :=
  vE_v16 (by simp [HashSig.littleEndianBytes])

/-! ## The decoded signer's fields -/

/-- A FORS opening's path as a function of the level (`0` past the height). -/
def fpath (o : Sphincs.ForsTreeOpening) (z : ℕ) : HashSig.Digest :=
  if h : z < Sphincs.forsTreeHeight then o.path ⟨z, h⟩ else 0

/-- **What the x86 model reads of a leanSPHINCS signer**, as the decoded signer's fields. -/
structure SRel (d : DataMem) (T : BitVec 64) (pk : Sphincs.PublicKey) (msg : HashSig.Message)
    (σ : Sphincs.Signature) : Prop where
  seed : seedB d T = HashSig.littleEndianBytes 16 pk.publicSeed
  root : rootS d T = HashSig.littleEndianBytes 16 pk.root
  msg : msgS d T = HashSig.littleEndianBytes 32 msg
  rand : bytesOf d (randA T) 16 = HashSig.littleEndianBytes 16 σ.randomizer
  sec : ∀ c (hc : c < 24), bytesOf d (secA T c) 16 = HashSig.littleEndianBytes 16 (σ.forsOpening ⟨c, hc⟩).secret
  fp : ∀ c z (hc : c < 24), z < 10 →
    bytesOf d (fpA T c z) 16 = HashSig.littleEndianBytes 16 (fpath (σ.forsOpening ⟨c, hc⟩) z)
  pn : ∀ l z (hl : l < 3), z < hL l →
    bytesOf d (pnA T (sL l + z)) 16 = HashSig.littleEndianBytes 16 (Sphincs.Verification.layerPath σ ⟨l, hl⟩ z)
  w : ∀ l c (hl : l < 3) (hc : c < 64),
    bytesOf d (wA T l c) 16 = HashSig.littleEndianBytes 16 ((σ.layers ⟨l, hl⟩).chainValues ⟨c, hc⟩)
  ctr : ∀ l (hl : l < 3), ctrN d T l = (σ.layers ⟨l, hl⟩).counter.toNat
  randW : vE (word128 d (randA T)) = LeanVM.Guest.Prover.cell128 σ.randomizer
  secW : ∀ c (hc : c < 24),
    vE (word128 d (secA T c)) = LeanVM.Guest.Prover.cell128 (σ.forsOpening ⟨c, hc⟩).secret
  wW : ∀ l c (hl : l < 3) (hc : c < 64),
    vE (word128 d (wA T l c)) = LeanVM.Guest.Prover.cell128 ((σ.layers ⟨l, hl⟩).chainValues ⟨c, hc⟩)

/-- The decoded signer of a raw signer's bytes (`decode`'s). -/
def sSigner (s : List UInt8 × List UInt8 × List UInt8) : SphincsSigner :=
  (sphincsPublicKeyOf s.1, messageOf s.2.1, sphincsSignatureOf s.2.2)

theorem addOf (T : BitVec 64) (a b : ℕ) : T + BitVec.ofNat 64 a + BitVec.ofNat 64 b = T + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **`SRel` over a memory holding a signer's element.** -/
theorem srel_of {d : DataMem} {T : BitVec 64} {s : List UInt8 × List UInt8 × List UInt8}
    (hM : Mapped d T 7804) (hb : X86.Pilot.ADCallees.bytesAt d T 7804 = sElem s)
    (h1 : s.1.length = 32) (h2 : s.2.1.length = 32) (h3 : s.2.2.length = 7740) :
    SRel d T (sSigner s).1 (sSigner s).2.1 (sSigner s).2.2 := by
  have hsl : ∀ o n, o + n ≤ 7804 → bytesOf d (T + BitVec.ofNat 64 o) n = slice (sElem s) o n :=
    fun o n h => (bytesOf_slice d T h).trans (by rw [hb])
  have hT : bytesOf d T 16 = slice (sElem s) 0 16 := by
    have e := hsl 0 16 (by omega)
    rwa [show T + BitVec.ofNat 64 0 = T from BitVec.add_zero T] at e
  have hW : ∀ o, o + 16 ≤ 7804 →
      vE (word128 d (T + BitVec.ofNat 64 o)) = LeanVM.Guest.Prover.cellOfBytes (bytesOf d (T + BitVec.ofNat 64 o) 16) :=
    fun o ho => vE_word128 (mapped_off hM ho)
  have hoff : ∀ l, l < 3 → sOff l + 1028 + 16 * sHt l ≤ 7740 := fun l hl => by
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;>
    simp only [sOff_0, sOff_1, sOff_2, sHt_0, sHt_1, sHt_2] <;> omega
  have hrand : bytesOf d (randA T) 16 = HashSig.littleEndianBytes 16 (sSigner s).2.2.randomizer := by
    rw [randA, hsl 4704 16 (by omega), sElem_rand h1 h2 h3]
    exact (le16_digestAt (by omega)).symm
  have hsec : ∀ c (hc : c < 24),
      bytesOf d (secA T c) 16 = HashSig.littleEndianBytes 16 ((sSigner s).2.2.forsOpening ⟨c, hc⟩).secret :=
    fun c hc => by
      rw [secA, hsl (64 + 176 * c + 160) 16 (by omega), show 64 + 176 * c + 160 = 64 + (176 * c + 160) by omega,
        sElem_fors h1 h2 h3 (by omega), sFors_sec h3 hc]
      exact (le16_digestAt (by omega)).symm
  have hw : ∀ l c (hl : l < 3) (hc : c < 64),
      bytesOf d (wA T l c) 16 = HashSig.littleEndianBytes 16 (((sSigner s).2.2.layers ⟨l, hl⟩).chainValues ⟨c, hc⟩) :=
    fun l c hl hc => by
      have := hoff l hl
      rw [wA, hsl (4720 + 1028 * l + 16 * c) 16 (by omega),
        show 4720 + 1028 * l + 16 * c = 4720 + (1028 * l + 16 * c) by omega,
        sElem_wots h1 h2 h3, sWots_chain h3 hl hc]
      exact (le16_digestAt (by omega)).symm
  refine ⟨?_, ?_, ?_, hrand, hsec, fun c z hc hz => ?_, fun l z hl hz => ?_, hw, fun l hl => ?_,
    ?_, fun c hc => ?_, fun l c hl hc => ?_⟩
  · rw [seedB, hT, sElem_seed h1 h2 h3]
    exact (X86Bridge.Wire.littleEndianBytes_leBits 16 _ (by simp only [List.length_take, h1]; omega)).symm
  · rw [rootS, hsl 16 16 (by omega), sElem_root h1 h2 h3]
    exact (X86Bridge.Wire.littleEndianBytes_leBits 16 _ (by simp only [List.length_drop, h1])).symm
  · rw [msgS, hsl 32 32 (by omega), sElem_msg h1 h2 h3]
    exact (X86Bridge.Wire.littleEndianBytes_leBits 32 _ h2).symm
  · rw [fpA, hsl (64 + 176 * c + 16 * z) 16 (by omega), show 64 + 176 * c + 16 * z = 64 + (176 * c + 16 * z) by omega,
      sElem_fors h1 h2 h3 (by omega), sFors_path h3 hc hz]
    refine (le16_digestAt (by omega)).symm.trans ?_
    simp only [fpath, show z < Sphincs.forsTreeHeight from hz, ↓reduceDIte]
    rfl
  · have hz' : z < sHt l := hz
    have ho := hoff l hl
    have hlt : sL l + z < 26 := by
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;>
        simp only [sL_0, sL_1, sL_2, sHt_0, sHt_1, sHt_2] at hz' ⊢ <;> omega
    rw [pnA, hsl (4288 + 16 * (sL l + z)) 16 (by omega), sElem_paths h1 h2 h3 (by omega), sPaths_node h3 hl hz']
    refine (le16_digestAt (by omega)).symm.trans ?_
    simp only [Sphincs.Verification.layerPath, show z < Sphincs.layerHeight ⟨l, hl⟩ from hz, ↓reduceDIte]
    rfl
  · have ho := hoff l hl
    rw [ctrN, lyA, addOf, wordN4_toNat (mapped_off (o := 4720 + 1028 * l + 1024) (n := 4) hM (by omega)),
      hsl (4720 + 1028 * l + 1024) 4 (by omega), show 4720 + 1028 * l + 1024 = 4720 + (1028 * l + 1024) by omega,
      sElem_wots h1 h2 h3, sWots_ctr h3 hl]
    have hl4 : ((slice s.2.2 (sOff l) 4).reverse).length = 4 := by
      rw [List.length_reverse, slice_length (by omega)]
    have hlt := X86Bridge.Decode.ofBytes_lt (slice s.2.2 (sOff l) 4).reverse
    rw [hl4] at hlt
    show _ = (leBits 32 (slice s.2.2 (sOff l) 4).reverse).toNat
    rw [leBits, BitVec.toNat_ofNat, X86Bridge.Decode.leNat_eq]
    omega
  · rw [randA, hW 4704 (by omega), ← randA, hrand]
    rfl
  · rw [secA, hW (64 + 176 * c + 160) (by omega), ← secA, hsec c hc]
    rfl
  · have := hoff l hl
    rw [wA, hW (4720 + 1028 * l + 16 * c) (by omega), ← wA, hw l c hl hc]
    rfl

end X86Bridge.Wit

end
