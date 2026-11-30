module

public import X86Bridge.WitXTree
public import X86Bridge.BatchADField
public import X86.Pilot.FvPModel
public import Statement.LeanVmGuestProver

/-!
# `lean_xmss_hints`' element: the x86 model's reads are the decoded signer's fields

The binary holds a raw leanXMSS signer as 2468 bytes (`FvPModel.xElem`). Over a memory holding them, every read of
`NewCall0XModel` is a field of `formal/`'s decoded signer (`xmssPublicKeyOf`, `messageOf`, `xmssSignatureOf`): the
parameter's bytes (`ppB`), the message's (`msgB`), each layer's path nodes, chain values and randomizer (bytes and
`word128` cells), the leaf index (`idxN`). `count`'s model `cnt` over the loaded image is `formal/`'s `count`
(`vE_cnt`). `XRel` collects these facts; `xrel_of` proves it.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM.FvEntry LeanVM.Parameters
open X86.Pilot.NewCall0XModel (ppB msgB sibA cvA rdA idxN lsO cnt)
open X86Bridge.BatchAD (vE)

/-! ## Slices -/

/-- The `n` items of `l` from `o`. -/
def slice {α : Type} (l : List α) (o n : ℕ) : List α := (l.drop o).take n

theorem slice_length {α : Type} {l : List α} {o n : ℕ} (h : o + n ≤ l.length) : (slice l o n).length = n := by
  simp only [slice, List.length_take, List.length_drop]
  omega

theorem slice_getElem? {α : Type} (l : List α) (o n i : ℕ) :
    (slice l o n)[i]? = if i < n then l[o + i]? else none := by
  unfold slice
  rw [List.getElem?_take]
  by_cases hi : i < n
  · simp only [hi, ↓reduceIte, List.getElem?_drop]
  · simp only [hi, ↓reduceIte]

theorem slice_append_left {α : Type} {A B : List α} {o n : ℕ} (h : o + n ≤ A.length) :
    slice (A ++ B) o n = slice A o n := by
  apply List.ext_getElem?
  intro i
  rw [slice_getElem?, slice_getElem?]
  by_cases hi : i < n
  · simp only [hi, ↓reduceIte]
    exact List.getElem?_append_left (by omega)
  · simp only [hi, ↓reduceIte]

theorem slice_append_right {α : Type} {A B : List α} {o n : ℕ} (h : A.length ≤ o) :
    slice (A ++ B) o n = slice B (o - A.length) n := by
  apply List.ext_getElem?
  intro i
  rw [slice_getElem?, slice_getElem?]
  by_cases hi : i < n
  · simp only [hi, ↓reduceIte]
    rw [List.getElem?_append_right (by omega), show o + i - A.length = o - A.length + i by omega]
  · simp only [hi, ↓reduceIte]

theorem slice_slice {α : Type} (l : List α) {a m o n : ℕ} (h : o + n ≤ m) :
    slice (slice l a m) o n = slice l (a + o) n := by
  apply List.ext_getElem?
  intro i
  rw [slice_getElem?, slice_getElem?, slice_getElem?]
  by_cases hi : i < n
  · simp only [hi, show o + i < m by omega, ↓reduceIte, Nat.add_assoc]
  · simp only [hi, ↓reduceIte]

theorem slice_off {α : Type} {l : List α} {o o' n : ℕ} (h : o = o') : slice l o n = slice l o' n := by rw [h]

theorem slice_drop {α : Type} (l : List α) (a o n : ℕ) : slice (l.drop a) o n = slice l (a + o) n := by
  simp only [slice, List.drop_drop]

theorem take_slice {α : Type} (l : List α) (n : ℕ) : l.take n = slice l 0 n := by simp only [slice, List.drop_zero]

theorem slice_all {α : Type} {l : List α} {n : ℕ} (h : l.length = n) : slice l 0 n = l := by
  simp only [slice, List.drop_zero, List.take_of_length_le (Nat.le_of_eq h)]

/-! ## Memory -/

theorem bytesOf_slice (d : DataMem) (T : BitVec 64) {N o n : ℕ} (h : o + n ≤ N) :
    bytesOf d (T + BitVec.ofNat 64 o) n = slice (X86.Pilot.ADCallees.bytesAt d T N) o n := by
  apply List.ext_getElem
  · rw [slice_length (by simp only [X86.Pilot.ADCallees.bytesAt, List.length_map, List.length_range]; omega)]
    simp [bytesOf]
  intro i h1 h2
  simp only [bytesOf, List.length_map, List.length_range] at h1
  simp only [bytesOf, slice, X86.Pilot.ADCallees.bytesAt, List.getElem_map, List.getElem_range, List.getElem_take,
    List.getElem_drop]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem mapped_off {d : DataMem} {T : BitVec 64} {N o n : ℕ} (h : Mapped d T N) (hle : o + n ≤ N) :
    Mapped d (T + BitVec.ofNat 64 o) n := fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

theorem getD_bytesOf (d : DataMem) (a : BitVec 64) {n k : ℕ} (hk : k < n) :
    (bytesOf d a n).getD k 0 = (d.get? (a + BitVec.ofNat 64 k)).getD 0 := by
  simp [bytesOf, List.getD_eq_getElem?_getD, List.getElem?_range hk]

theorem lane0 (d : DataMem) (a : BitVec 64) :
    (LeanVM.Protocol.KeccakHash.littleEndianLane (bytesOf d a 16) 0).toBitVec =
      BitVec.ofNat 64 (Nat.ofBytes (bytesOf d a 8)) := by
  rw [X86Bridge.Hash.littleEndianLane_eq]
  show BitVec.ofNat 64 _ = _
  congr 2

theorem lane1 (d : DataMem) (a : BitVec 64) :
    (LeanVM.Protocol.KeccakHash.littleEndianLane (bytesOf d a 16) 1).toBitVec =
      BitVec.ofNat 64 (Nat.ofBytes (bytesOf d (a + BitVec.ofNat 64 8) 8)) := by
  rw [X86Bridge.Hash.littleEndianLane_eq]
  show BitVec.ofNat 64 _ = _
  congr 2
  unfold bytesOf
  refine List.map_congr_left fun k hk => ?_
  have hk' := List.mem_range.mp hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega), Option.map_some,
    Option.getD_some, Nat.mul_one, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **A 16-byte cell read as a register is `formal/`'s cell of its bytes.** -/
theorem vE_word128 {d : DataMem} {a : BitVec 64} (hM : Mapped d a 16) :
    vE (word128 d a) = LeanVM.Guest.Prover.cellOfBytes (bytesOf d a 16) := by
  have e0 : word d a = (LeanVM.Protocol.KeccakHash.littleEndianLane (bytesOf d a 16) 0).toBitVec :=
    (X86.word_eq (hM.mono (by omega : 8 ≤ 16))).trans (lane0 d a).symm
  have e1 : word d (a + BitVec.ofNat 64 8) =
      (LeanVM.Protocol.KeccakHash.littleEndianLane (bytesOf d a 16) 1).toBitVec :=
    (X86.word_eq (mapped_off hM (o := 8) (n := 8) (by omega))).trans (lane1 d a).symm
  show vE (X86.Model.pair (word d (a + BitVec.ofNat 64 8)) (word d a)) = _
  rw [BatchAD.vE_pair]
  exact congrArg₂ E.ofLimbs (congrArg BF64.ofBitVec e0) (congrArg BF64.ofBitVec e1)

/-- `wordN` of four mapped bytes is their number. -/
theorem wordN4 {d : DataMem} {a : BitVec 64} (hM : Mapped d a 4) :
    (wordN d a 4).toNat % 2 ^ 32 = Nat.ofBytes (bytesOf d a 4) := by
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
  show Nat.ofBytes (bytesOf d a 4) % 2 ^ 64 % 2 ^ 32 = _
  omega

section
variable {hHost : XHost}

/-- **`count`'s model over the loaded image is `formal/`'s `count`.** -/
theorem vE_cnt {m : MachineData} (hi : X86.Code.ImageLoaded m) {n : ℕ} (hn : n < 2 ^ 32) :
    vE (cnt m.dmem n) = LeanVM.Guest.Prover.count n := by
  let m1 : MachineData := { m with regs := m.regs.set64 .rdi (BitVec.ofNat 64 n) }
  have hg := X86Bridge.Field.gpowM_eq_of_image (m := m1) hi
  have he : X86.Pilot.GPow.eOf m1 = n := by
    unfold X86.Pilot.GPow.eOf
    rw [X86.Sym.get64_set64_self, BitVec.toNat_ofNat, show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
    omega
  rw [he] at hg
  have hm : X86.Pilot.GPow.gpowM m1 = X86.Pilot.DigH.gpE m.dmem (BitVec.ofNat 64 n) := by
    rw [X86.Pilot.DigH.gpowM_eq]
    show X86.Pilot.DigH.gpE m.dmem (m1.regs.get64 .rdi) = _
    rw [X86.Sym.get64_set64_self]
  rw [hm] at hg
  show vE (X86.Model.pair 0 (X86.Pilot.DigH.gpE m.dmem (BitVec.ofNat 64 n))) = _
  rw [BatchAD.vE_pair]
  unfold X86Bridge.Hash.eOf
  rw [hg, LeanVM.Parameters.ofLimbs_eq, X86Bridge.Field.ofK_addressOfIndex,
    show BF64.ofBitVec (0 : BitVec 64) = (0 : K) from rfl, ofK_zero, zero_mul, add_zero]
  rfl

end

/-! ## The element -/

/-- Layer `l`'s 1200 bytes of the wire signature. -/
def lay (g : List UInt8) (l : ℕ) : List UInt8 := slice g (4 + 1200 * l) 1200

/-- Layer `l`'s 1200 bytes in the element: its path, chain values, randomizer (`xElem`'s reordering). -/
def xLay (g : List UInt8) (l : ℕ) : List UInt8 :=
  (lay g l).drop 944 ++ ((lay g l).drop 16).take 928 ++ (lay g l).take 16

theorem xElem_eq (s : List UInt8 × List UInt8 × List UInt8) :
    X86.Pilot.FvPModel.xElem s = s.1 ++ s.2.1 ++ (xLay s.2.2 0 ++ xLay s.2.2 1) ++ s.2.2.take 4 := by
  simp only [X86.Pilot.FvPModel.xElem, show List.range 2 = [0, 1] from rfl, xLay, lay, slice, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

section
variable {g : List UInt8} (hg : g.length = 2404)
include hg

theorem lay_parts {l : ℕ} (hl : l < 2) :
    ((lay g l).drop 944).length = 256 ∧ (((lay g l).drop 16).take 928).length = 928 ∧ (lay g l).length = 1200 := by
  simp only [lay, slice, List.length_take, List.length_drop]
  omega

theorem xLay_length {l : ℕ} (hl : l < 2) : (xLay g l).length = 1200 := by
  obtain ⟨hP, hQ, -⟩ := lay_parts hg hl
  simp only [xLay, List.length_append, List.length_take, lay, slice, List.length_drop]
  omega

theorem xLay_sib {l k : ℕ} (hl : l < 2) (hk : k < 16) :
    slice (xLay g l) (16 * k) 16 = slice g (4 + 1200 * l + 16 + 928 + 16 * k) 16 := by
  obtain ⟨hP, hQ, -⟩ := lay_parts hg hl
  rw [xLay, slice_append_left, slice_append_left, slice_drop, lay, slice_slice]
  all_goals first
    | exact slice_off (by omega)
    | (simp only [List.length_append, hP, hQ]; omega)
    | omega

theorem xLay_cv {l c : ℕ} (hl : l < 2) (hc : c < 58) :
    slice (xLay g l) (256 + 16 * c) 16 = slice g (4 + 1200 * l + 16 + 16 * c) 16 := by
  obtain ⟨hP, hQ, -⟩ := lay_parts hg hl
  rw [xLay, slice_append_left, slice_append_right, hP, take_slice, slice_slice, slice_drop, lay, slice_slice]
  all_goals first
    | exact slice_off (by omega)
    | (simp only [List.length_append, hP, hQ]; omega)
    | omega

theorem xLay_rd {l : ℕ} (hl : l < 2) : slice (xLay g l) 1184 16 = slice g (4 + 1200 * l) 16 := by
  obtain ⟨hP, hQ, -⟩ := lay_parts hg hl
  rw [xLay, slice_append_right, List.length_append, hP, hQ, take_slice, slice_slice, lay, slice_slice]
  all_goals first
    | exact slice_off (by omega)
    | (simp only [List.length_append, hP, hQ]; omega)
    | omega

end

section
variable {s : List UInt8 × List UInt8 × List UInt8} (h1 : s.1.length = 32) (h2 : s.2.1.length = 32)
  (h3 : s.2.2.length = 2404)
include h1 h2 h3

theorem xElem_lay {l : ℕ} (hl : l < 2) :
    slice (X86.Pilot.FvPModel.xElem s) (64 + 1200 * l) 1200 = xLay s.2.2 l := by
  have e0 := xLay_length h3 (l := 0) (by omega)
  have e1 := xLay_length h3 (l := 1) (by omega)
  rw [xElem_eq, slice_append_left, slice_append_right]
  rotate_left
  · simp only [List.length_append, h1, h2]; omega
  · simp only [List.length_append, h1, h2, e0, e1]; omega
  simp only [List.length_append, h1, h2]
  rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
  · rw [slice_append_left (by omega), slice_all e0]
  · rw [slice_append_right (by omega), e0, slice_all e1]

omit h3 in
theorem xElem_pp : slice (X86.Pilot.FvPModel.xElem s) 16 16 = s.1.drop 16 := by
  rw [xElem_eq, slice_append_left, slice_append_left, slice_append_left, slice, List.take_of_length_le]
  all_goals simp only [List.length_append, List.length_drop, h1, h2]
  all_goals omega

omit h3 in
theorem xElem_msg : slice (X86.Pilot.FvPModel.xElem s) 32 32 = s.2.1 := by
  rw [xElem_eq, slice_append_left, slice_append_left, slice_append_right, h1, slice_all h2]
  all_goals simp only [List.length_append, h1, h2]
  all_goals omega

theorem xElem_idx : slice (X86.Pilot.FvPModel.xElem s) 2464 4 = s.2.2.take 4 := by
  have e0 := xLay_length h3 (l := 0) (by omega)
  have e1 := xLay_length h3 (l := 1) (by omega)
  rw [xElem_eq, slice_append_right]
  · simp only [List.length_append, h1, h2, e0, e1]
    rw [take_slice, slice_slice _ (by omega : 0 + 4 ≤ 4)]
  · simp only [List.length_append, h1, h2, e0, e1]; omega

end

/-! ## The decoded signer's fields -/

theorem le16_digestAt {g : List UInt8} {o : ℕ} (h : o + 16 ≤ g.length) :
    HashSig.littleEndianBytes 16 (digestAt g o) = slice g o 16 :=
  X86Bridge.Wire.littleEndianBytes_leBits 16 _ (slice_length h)

/-- **What the x86 model reads of a leanXMSS signer**, as the decoded signer's fields. -/
structure XRel (d : DataMem) (T : BitVec 64) (pk : HashSig.PublicKey) (msg : HashSig.Message)
    (σ : LeanXmss.Signature) : Prop where
  pp : ppB d T = HashSig.littleEndianBytes 16 pk.parameter
  msg : msgB d T = HashSig.littleEndianBytes 32 msg
  idx : idxN d T = σ.leafIndex.val
  sib : ∀ l k (hl : l < 2) (hk : k < 16),
    bytesOf d (sibA T l k) 16 = HashSig.littleEndianBytes 16 ((σ.layers ⟨l, hl⟩).authenticationPath ⟨k, hk⟩)
  cv : ∀ l c (hl : l < 2) (hc : c < 58),
    bytesOf d (cvA T l c) 16 = HashSig.littleEndianBytes 16 ((σ.layers ⟨l, hl⟩).chainValues ⟨c, hc⟩)
  rd : ∀ l (hl : l < 2), bytesOf d (rdA T l) 16 = HashSig.littleEndianBytes 16 (σ.layers ⟨l, hl⟩).randomizer
  sibW : ∀ l k (hl : l < 2) (hk : k < 16),
    vE (word128 d (sibA T l k)) = LeanVM.Guest.Prover.cell128 ((σ.layers ⟨l, hl⟩).authenticationPath ⟨k, hk⟩)
  cvW : ∀ l c (hl : l < 2) (hc : c < 58),
    vE (word128 d (cvA T l c)) = LeanVM.Guest.Prover.cell128 ((σ.layers ⟨l, hl⟩).chainValues ⟨c, hc⟩)
  rdW : ∀ l (hl : l < 2), vE (word128 d (rdA T l)) = LeanVM.Guest.Prover.cell128 (σ.layers ⟨l, hl⟩).randomizer

/-- The decoded signer of a raw signer's bytes (`decode`'s). -/
def xSigner (s : List UInt8 × List UInt8 × List UInt8) : XmssSigner :=
  (xmssPublicKeyOf s.1, messageOf s.2.1, xmssSignatureOf s.2.2)

/-- **`XRel` over a memory holding a signer's element.** -/
theorem xrel_of {d : DataMem} {T : BitVec 64} {s : List UInt8 × List UInt8 × List UInt8}
    (hM : Mapped d T 2468) (hb : X86.Pilot.ADCallees.bytesAt d T 2468 = X86.Pilot.FvPModel.xElem s)
    (h1 : s.1.length = 32) (h2 : s.2.1.length = 32) (h3 : s.2.2.length = 2404) :
    XRel d T (xSigner s).1 (xSigner s).2.1 (xSigner s).2.2 := by
  have hsl : ∀ o n, o + n ≤ 2468 → bytesOf d (T + BitVec.ofNat 64 o) n = slice (X86.Pilot.FvPModel.xElem s) o n :=
    fun o n h => (bytesOf_slice d T h).trans (by rw [hb])
  have hsib : ∀ l k (hl : l < 2) (hk : k < 16),
      bytesOf d (sibA T l k) 16 = HashSig.littleEndianBytes 16
        (((xSigner s).2.2.layers ⟨l, hl⟩).authenticationPath ⟨k, hk⟩) := fun l k hl hk => by
    have e : 64 + 1200 * l + 16 * k = lsO l + 16 * k := by unfold lsO; omega
    rw [sibA, ← e, hsl (64 + 1200 * l + 16 * k) 16 (by omega),
      ← slice_slice (X86.Pilot.FvPModel.xElem s) (a := 64 + 1200 * l) (by omega : 16 * k + 16 ≤ 1200),
      xElem_lay h1 h2 h3 hl, xLay_sib h3 hl hk]
    exact (le16_digestAt (by omega)).symm
  have hcv : ∀ l c (hl : l < 2) (hc : c < 58),
      bytesOf d (cvA T l c) 16 =
        HashSig.littleEndianBytes 16 (((xSigner s).2.2.layers ⟨l, hl⟩).chainValues ⟨c, hc⟩) :=
    fun l c hl hc => by
      have e : 64 + 1200 * l + (256 + 16 * c) = lsO l + 256 + 16 * c := by unfold lsO; omega
      rw [cvA, ← e, hsl (64 + 1200 * l + (256 + 16 * c)) 16 (by omega),
        ← slice_slice (X86.Pilot.FvPModel.xElem s) (a := 64 + 1200 * l) (by omega : 256 + 16 * c + 16 ≤ 1200),
        xElem_lay h1 h2 h3 hl, xLay_cv h3 hl hc]
      exact (le16_digestAt (by omega)).symm
  have hrd : ∀ l (hl : l < 2),
      bytesOf d (rdA T l) 16 = HashSig.littleEndianBytes 16 ((xSigner s).2.2.layers ⟨l, hl⟩).randomizer :=
    fun l hl => by
      have e : 64 + 1200 * l + 1184 = lsO l + 1184 := by unfold lsO; omega
      rw [rdA, ← e, hsl (64 + 1200 * l + 1184) 16 (by omega),
        ← slice_slice (X86.Pilot.FvPModel.xElem s) (a := 64 + 1200 * l) (by omega : 1184 + 16 ≤ 1200),
        xElem_lay h1 h2 h3 hl, xLay_rd h3 hl]
      exact (le16_digestAt (by omega)).symm
  have hW : ∀ o, o + 16 ≤ 2468 →
      vE (word128 d (T + BitVec.ofNat 64 o)) = LeanVM.Guest.Prover.cellOfBytes (bytesOf d (T + BitVec.ofNat 64 o) 16) :=
    fun o ho => vE_word128 (mapped_off hM ho)
  refine ⟨?_, ?_, ?_, hsib, hcv, hrd, fun l k hl hk => ?_, fun l c hl hc => ?_, fun l hl => ?_⟩
  · rw [ppB, hsl 16 16 (by omega), xElem_pp h1 h2]
    exact (X86Bridge.Wire.littleEndianBytes_leBits 16 _ (by simp only [List.length_drop, h1])).symm
  · rw [msgB, hsl 32 32 (by omega), xElem_msg h1 h2]
    exact (X86Bridge.Wire.littleEndianBytes_leBits 32 _ h2).symm
  · rw [idxN, wordN4 (mapped_off hM (by omega : 2464 + 4 ≤ 2468)), hsl 2464 4 (by omega), xElem_idx h1 h2 h3]
    show _ = (leBits 32 (s.2.2.take 4)).toNat
    have hl4 : (s.2.2.take 4).length = 4 := by simp only [List.length_take, h3]; omega
    have hlt := X86Bridge.Decode.ofBytes_lt (s.2.2.take 4)
    rw [hl4] at hlt
    rw [leBits, BitVec.toNat_ofNat, X86Bridge.Decode.leNat_eq]
    omega
  · have e := hW (lsO l + 16 * k) (by unfold lsO; omega)
    have e2 := hsib l k hl hk
    unfold sibA at e2 ⊢
    rw [e, e2]
    rfl
  · have e := hW (lsO l + 256 + 16 * c) (by unfold lsO; omega)
    have e2 := hcv l c hl hc
    unfold cvA at e2 ⊢
    rw [e, e2]
    rfl
  · have e := hW (lsO l + 1184) (by unfold lsO; omega)
    have e2 := hrd l hl
    unfold rdA at e2 ⊢
    rw [e, e2]
    rfl

end X86Bridge.Wit

end
