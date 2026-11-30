module

public import X86Bridge.HashHasher
public import X86.Pilot.FsAbsorb
public import X86.Pilot.ProverTr

/-!
# The prover's absorb and seed: the x86 models keep `FsRel`

`FiatShamirState::absorb` (`crates/fiat_shamir_prover/src/lib.rs`) as a step of the model `SampleVecModel.Fs`:
`fsAbsorb`, a full rate permuted first, then the scalar's four lanes `[c0, c1, 0, tag]` at four times the count.
`absorb_spec` turns `FsAbsorb`'s register-level contract into it, and `fs_absorb_rel` shows it is the statement's
`absorb` (`formal/Statement/Verifier/Transcript.lean`) on the related sponge, so `FsRel` is kept by absorbs
(`fs_absorbs_rel` for a list). `add_scalar`'s model `ProverTr.absorb` is `fsAbsorb` (`fsOfT_absorb`).

`FiatShamirState::new(iv, public_input)` is `fsNew` (the words in lanes `0..8`, permuted, the rate zeroed), related
to the statement's `⟨π (seedInput iv publicInput), [], none⟩` (`fsNew_rel`); `from_label(label)` seeds with the label's
Keccak-256 (`HasherModel.keccak256L`'s lanes) and a zero public input, related to the body of
`formal/`'s `FvEntry.Batch.fromLabel` (`fromLabelS`, `fsFromLabel_rel`).
-/

@[expose] public section

namespace X86Bridge.Hash

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open X86.Pilot.SampleVecModel
open LeanVM.Protocol (Digest)

/-! ## The model's absorb -/

/-- A scalar's four lanes, `[c0, c1, 0, tag]`. -/
def entryL (c0 c1 tag : BitVec 64) (t : Nat) : BitVec 64 := [c0, c1, 0, tag].getD t 0

/-- `FiatShamirState::absorb((c0, c1), tag)` (its precondition: no challenge held). -/
def fsAbsorb (f : Fs) (c0 c1 tag : BitVec 64) : Fs :=
  if f.pend.toNat = 4 then
    ⟨Vector.ofFn fun j => UInt64.ofBitVec (if j.val < 4 then entryL c0 c1 tag j.val else if j.val < 16 then 0
      else (X86.Model.Keccak.lane (X86.Model.Keccak.keccakF1600 f.state) j.val).toBitVec), f.ground, 1⟩
  else
    ⟨Vector.ofFn fun j => UInt64.ofBitVec (if 4 * f.pend.toNat ≤ j.val ∧ j.val < 4 * f.pend.toNat + 4 then
      entryL c0 c1 tag (j.val - 4 * f.pend.toNat) else (X86.Model.Keccak.lane f.state j.val).toBitVec), f.ground,
      BitVec.ofNat 64 (f.pend.toNat + 1)⟩

/-- Scalars `(c0, c1, tag)` absorbed in order. -/
def fsAbsorbs : Fs → List (BitVec 64 × BitVec 64 × BitVec 64) → Fs
  | f, [] => f
  | f, x :: xs => fsAbsorbs (fsAbsorb f x.1 x.2.1 x.2.2) xs

/-! ## The contract as the model's step -/

theorem lane_lanesAt (d : DataMem) (p : BitVec 64) {j : Nat} (hj : j < 25) :
    (X86.Model.Keccak.lane (X86.Pilot.KeccakF.lanesAt d p) j).toBitVec = X86.word d (p + BitVec.ofNat 64 (8 * j)) := by
  unfold X86.Pilot.KeccakF.lanesAt
  rw [X86.Model.Keccak.lane_ofFn hj, UInt64.toBitVec_ofBitVec]

open X86 X86.Pilot.FsAbsorb in
/-- **`absorb`'s contract is the model's step.** -/
theorem absorb_spec {hHost : XHost} {m m' : MachineData} (hpre : Pre m) (hq : Post m m') :
    fsOf m'.dmem (selfOf m) = fsAbsorb (fsOf m.dmem (selfOf m)) (c0Of m) (c1Of m) (tagOf m) := by
  obtain ⟨hl, hc, hf, -⟩ := hq
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have sF := hpre.sF
  unfold NoWrap at s0 f0
  unfold Apart at sF
  have hn : (fsOf m.dmem (selfOf m)).pend.toNat = nOf m := rfl
  have hk8 : Mapped m.dmem (selfOf m) 8 := hpre.sMap.mono (n' := 8) (by decide)
  have hz := X86.Pilot.SpongeModel.byte_even_of_word hk8 hpre.ground
  have hb : m'.dmem.get? (selfOf m) = m.dmem.get? (selfOf m) := by
    have := hf (selfOf m + BitVec.ofNat 64 0) (by rintro (h | h) <;> revert h <;> range_omega)
    rwa [BitVec.add_zero] at this
  have hg : (fsOf m.dmem (selfOf m)).ground = none := by
    dsimp only [fsOf]
    rw [hz]
    rfl
  have hg' : (fsOf m'.dmem (selfOf m)).ground = none := by
    dsimp only [fsOf]
    rw [hb, hz]
    rfl
  have hw : ∀ j < 25, word m.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) =
      (X86.Model.Keccak.lane (fsOf m.dmem (selfOf m)).state j).toBitVec := fun j hj => by
    rw [show (fsOf m.dmem (selfOf m)).state = X86.Pilot.KeccakF.lanesAt m.dmem (selfOf m + BitVec.ofNat 64 24) from rfl,
      lane_lanesAt _ _ hj, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst : ∀ j < 25, word m'.dmem (selfOf m + BitVec.ofNat 64 24 + BitVec.ofNat 64 (8 * j)) = laneAfter m j :=
    fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hl j hj
  have hS : (fsOf m'.dmem (selfOf m)).state =
      Vector.ofFn fun j : Fin 25 => UInt64.ofBitVec (laneAfter m j.val) :=
    congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec (hst j.val j.isLt))
  have hK : X86.Pilot.FsAbsorb.stOf m = (fsOf m.dmem (selfOf m)).state := rfl
  unfold fsAbsorb
  rw [hn]
  by_cases h4 : nOf m = 4
  · rw [ite_eq_left h4]
    refine Fs.ext ?_ (hg'.trans hg.symm) ?_
    · rw [hS]
      refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
      unfold laneAfter
      rw [ite_eq_left h4, hK]
      rfl
    · show word m'.dmem (selfOf m + BitVec.ofNat 64 224) = 1
      rw [hc]
      unfold nAfter
      rw [ite_eq_left h4]
      rfl
  · rw [ite_eq_right h4]
    refine Fs.ext ?_ (hg'.trans hg.symm) ?_
    · rw [hS]
      refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
      unfold laneAfter
      rw [ite_eq_right h4]
      by_cases hj : 4 * nOf m ≤ j.val ∧ j.val < 4 * nOf m + 4
      · rw [ite_eq_left hj, ite_eq_left hj]
        rfl
      · rw [ite_eq_right hj, ite_eq_right hj]
        exact hw j.val j.isLt
    · show word m'.dmem (selfOf m + BitVec.ofNat 64 224) = _
      rw [hc]
      unfold nAfter
      rw [ite_eq_right h4]

/-! ## The model's absorb is the statement's -/

theorem pendingLanes_length (p : List (E × ℕ)) : (pendingLanes p).length = 4 * p.length := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [pendingLanes, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    rw [ih]
    omega

/-- Lane `j` of a sponge's permutation input. -/
theorem lane_duplexInput (sp : LeanVM.Protocol.Compile.Sponge) {j : Nat} (hj : j < 25) :
    X86.Model.Keccak.lane (duplexInput sp) j =
      if j < 16 then (pendingLanes sp.pending).getD j 0 else X86.Model.Keccak.lane sp.state j := by
  unfold duplexInput
  rw [X86.Model.Keccak.lane_ofFn hj]
  rfl

/-- The lanes of one waiting scalar. -/
theorem pendingLanes_one (c0 c1 tag : BitVec 64) {t : Nat} (ht : t < 4) :
    (pendingLanes [(eOf c0 c1, tag.toNat)]).getD t 0 = UInt64.ofBitVec (entryL c0 c1 tag t) := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · show tag.toNat.toUInt64 = UInt64.ofBitVec tag
    exact toUInt64_toNat tag

/-- A full queue, over any permutation: permute, then wait the new scalar. -/
theorem absorb_full_gen (F : KeccakState → KeccakState) (sp : LeanVM.Protocol.Compile.Sponge)
    (h : sp.pending.length = 4) (x : E) (tag : ℕ) :
    Id.run (absorb (fun s => (pure (F s) : Id KeccakState)) sp x tag) =
      ⟨F (duplexInput sp), [(x, tag)], sp.ground⟩ := by
  unfold absorb
  rw [ite_eq_left (show sp.pending.length = rateScalars from h)]
  rfl

theorem absorb_lt (sp : LeanVM.Protocol.Compile.Sponge) (h : sp.pending.length ≠ 4) (x : E) (tag : ℕ) :
    Id.run (absorb kf sp x tag) = { sp with pending := sp.pending ++ [(x, tag)] } := by
  unfold absorb
  rw [ite_eq_right (show ¬sp.pending.length = rateScalars from h)]
  rfl

/-- **`FiatShamirState::absorb` is the statement's `absorb`**: the states after are related, and at most four
scalars wait. -/
theorem fs_absorb_rel {f : Fs} {sp : LeanVM.Protocol.Compile.Sponge} (h : FsRel f sp) (hl : sp.pending.length ≤ 4)
    (c0 c1 tag : BitVec 64) :
    FsRel (fsAbsorb f c0 c1 tag) (Id.run (absorb kf sp (eOf c0 c1) tag.toNat)) ∧
      (Id.run (absorb kf sp (eOf c0 c1) tag.toNat)).pending.length ≤ 4 := by
  obtain ⟨hs, hp, hg⟩ := h
  have hn : f.pend.toNat = sp.pending.length := by
    rw [hp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen := pendingLanes_length sp.pending
  have h1l : (pendingLanes [(eOf c0 c1, tag.toNat)]).length = 4 := rfl
  unfold fsAbsorb
  rw [hn]
  by_cases h4 : sp.pending.length = 4
  · rw [ite_eq_left h4, show Id.run (absorb kf sp (eOf c0 c1) tag.toNat) = _ from
      absorb_full_gen keccakF1600 sp h4 (eOf c0 c1) tag.toNat]
    refine ⟨⟨?_, rfl, hg⟩, by simp⟩
    refine Vector.ext fun j hj => ?_
    rw [Vector.getElem_ofFn, ← X86.Model.Keccak.lane_eq hj, lane_duplexInput _ hj]
    dsimp only
    rw [hs, keccakF1600_eq]
    by_cases h1 : j < 4
    · rw [ite_eq_left h1, ite_eq_left (by omega), pendingLanes_one c0 c1 tag h1]
    · rw [ite_eq_right h1]
      by_cases h2 : j < 16
      · rw [ite_eq_left h2, ite_eq_left h2, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      · rw [ite_eq_right h2, ite_eq_right h2, UInt64.ofBitVec_toBitVec]
  · rw [ite_eq_right h4, absorb_lt sp h4]
    refine ⟨⟨?_, ?_, hg⟩, ?_⟩
    rotate_right
    · show (sp.pending ++ [(eOf c0 c1, tag.toNat)]).length ≤ 4
      rw [List.length_append, List.length_singleton]
      omega
    · refine Vector.ext fun j hj => ?_
      rw [Vector.getElem_ofFn, ← X86.Model.Keccak.lane_eq hj, lane_duplexInput _ hj, hs, lane_duplexInput _ hj]
      dsimp only
      have hpl : pendingLanes (sp.pending ++ [(eOf c0 c1, tag.toNat)]) =
          pendingLanes sp.pending ++ pendingLanes [(eOf c0 c1, tag.toNat)] := List.flatMap_append
      by_cases hj4 : 4 * sp.pending.length ≤ j ∧ j < 4 * sp.pending.length + 4
      · rw [ite_eq_left hj4, ite_eq_left (by omega), hpl, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD, hlen,
          pendingLanes_one c0 c1 tag (by omega)]
      · rw [ite_eq_right hj4, UInt64.ofBitVec_toBitVec]
        by_cases h16 : j < 16
        · rw [ite_eq_left h16, ite_eq_left h16, hpl, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
          by_cases hlt : j < 4 * sp.pending.length
          · rw [List.getElem?_append_left (by omega)]
          · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (by omega),
              List.getElem?_eq_none (by omega)]
        · rw [ite_eq_right h16, ite_eq_right h16]
    · show BitVec.ofNat 64 (sp.pending.length + 1) =
        BitVec.ofNat 64 (sp.pending ++ [(eOf c0 c1, tag.toNat)]).length
      rw [List.length_append, List.length_singleton]

/-- The statement's absorbs of scalars `(c0, c1, tag)` in order. -/
def absorbs (sp : LeanVM.Protocol.Compile.Sponge) : List (BitVec 64 × BitVec 64 × BitVec 64) →
    LeanVM.Protocol.Compile.Sponge
  | [] => sp
  | x :: xs => absorbs (Id.run (absorb kf sp (eOf x.1 x.2.1) x.2.2.toNat)) xs

/-- **Absorbs in order keep `FsRel`.** -/
theorem fs_absorbs_rel : ∀ (xs : List (BitVec 64 × BitVec 64 × BitVec 64)) {f : Fs}
    {sp : LeanVM.Protocol.Compile.Sponge}, FsRel f sp → sp.pending.length ≤ 4 →
    FsRel (fsAbsorbs f xs) (absorbs sp xs) ∧ (absorbs sp xs).pending.length ≤ 4
  | [], _, _, h, hl => ⟨h, hl⟩
  | x :: xs, _, _, h, hl =>
    let h' := fs_absorb_rel h hl x.1 x.2.1 x.2.2
    fs_absorbs_rel xs h'.1 h'.2

/-! ## The seed -/

/-- The words `iv` and `pu` in lanes `0..8`, the rest zero (`FiatShamirState::new`'s state before its permutation). -/
def seedW (iv pu : Nat → BitVec 64) : KeccakState :=
  Vector.ofFn fun j => UInt64.ofBitVec (if j.val < 4 then iv j.val else if j.val < 8 then pu (j.val - 4) else 0)

/-- `FiatShamirState::new(iv, public_input)`: the seed permuted, the rate zeroed, nothing waiting. -/
def fsNew (iv pu : Nat → BitVec 64) : Fs := ⟨zeroRate (X86.Model.Keccak.keccakF1600 (seedW iv pu)), none, 0⟩

/-- `FiatShamirState::from_label(label)`: the label's Keccak-256 words and a zero public input. -/
def fsFromLabel (label : List UInt8) : Fs :=
  fsNew (fun j => (X86.Model.Keccak.lane (X86.Pilot.HasherModel.keccak256L label) j).toBitVec) fun _ => 0

/-- The seed is the statement's `seedInput` of the digests whose words are `iv` and `pu`. -/
theorem seedW_eq (iv pu : Nat → BitVec 64) (div dpu : Digest) (hiv : ∀ j < 4, div[j]! = UInt64.ofBitVec (iv j))
    (hpu : ∀ j < 4, dpu[j]! = UInt64.ofBitVec (pu j)) : seedW iv pu = seedInput div dpu := by
  unfold seedW seedInput
  refine congrArg Vector.ofFn (funext fun j => ?_)
  by_cases h1 : j.val < 4
  · simp only [h1, ↓reduceDIte, ↓reduceIte]
    rw [← getElem!_pos div j.val h1, hiv j.val h1]
  · simp only [h1, ↓reduceDIte, ↓reduceIte]
    by_cases h2 : j.val < 8
    · simp only [h2, ↓reduceDIte, ↓reduceIte]
      rw [← getElem!_pos dpu (j.val - 4) (by omega), hpu _ (by omega)]
    · simp only [h2, ↓reduceDIte, ↓reduceIte]
      rfl

/-- **`FiatShamirState::new` holds the statement's seeded sponge.** -/
theorem fsNew_rel (iv pu : Nat → BitVec 64) (div dpu : Digest) (hiv : ∀ j < 4, div[j]! = UInt64.ofBitVec (iv j))
    (hpu : ∀ j < 4, dpu[j]! = UInt64.ofBitVec (pu j)) :
    FsRel (fsNew iv pu) ⟨keccakF1600 (seedInput div dpu), [], none⟩ := by
  refine ⟨?_, rfl, rfl⟩
  show zeroRate (X86.Model.Keccak.keccakF1600 (seedW iv pu)) = _
  rw [keccakF1600_eq, seedW_eq iv pu div dpu hiv hpu, zeroRate_eq]

/-- The sponge `FiatShamirState::from_label(label)` is in `formal/` (`FvEntry.Batch.fromLabel`'s body). -/
def fromLabelS (label : List UInt8) : LeanVM.Protocol.Compile.Sponge :=
  ⟨keccakF1600 (seedInput (Id.run (keccak256With (m := Id) keccakF1600 label)) (Vector.replicate 4 0)), [], none⟩

/-- **`FiatShamirState::from_label` holds `formal/`'s sponge.** -/
theorem fsFromLabel_rel (label : List UInt8) : FsRel (fsFromLabel label) (fromLabelS label) := by
  have hk : Id.run (keccak256With (m := Id) keccakF1600 label) = keccak256 label := rfl
  unfold fromLabelS
  rw [hk]
  refine fsNew_rel _ _ _ _ (fun j hj => ?_) (fun j hj => ?_)
  · rw [keccak256_eq]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
      exact (UInt64.ofBitVec_toBitVec _).symm
  · rw [getElem!_pos _ j hj, Vector.getElem_replicate]
    rfl

/-! ## `add_scalar`'s model -/

/-- `ProverTr.T`, lanes and count, with a held challenge `g`, as `Fs`. -/
def fsOfT (t : X86.Pilot.ProverTr.T) (g : Option (BitVec 64 × BitVec 64)) : Fs :=
  ⟨X86.Pilot.ProverTr.stT t, g, BitVec.ofNat 64 t.n⟩

/-- **`ProverTr.absorb` is `fsAbsorb`**, the count at most four. -/
theorem fsOfT_absorb (t : X86.Pilot.ProverTr.T) (g : Option (BitVec 64 × BitVec 64)) (h : t.n ≤ 4)
    (c0 c1 tag : BitVec 64) :
    fsAbsorb (fsOfT t g) c0 c1 tag = fsOfT (X86.Pilot.ProverTr.absorb t c0 c1 tag) g := by
  have hn : (fsOfT t g).pend.toNat = t.n := by
    show (BitVec.ofNat 64 t.n).toNat = t.n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hl : ∀ j < 25, (X86.Model.Keccak.lane (fsOfT t g).state j).toBitVec = t.ln j := fun j hj => by
    show (X86.Model.Keccak.lane (X86.Pilot.ProverTr.stT t) j).toBitVec = _
    rw [X86.Pilot.ProverTr.stT, X86.Model.Keccak.lane_ofFn hj]
  unfold fsAbsorb
  rw [hn]
  by_cases h4 : t.n = 4
  · rw [ite_eq_left h4]
    refine Fs.ext ?_ rfl ?_
    · show _ = Vector.ofFn fun j => UInt64.ofBitVec ((X86.Pilot.ProverTr.absorb t c0 c1 tag).ln j.val)
      refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
      simp only [X86.Pilot.ProverTr.absorb, h4, ↓reduceIte]
      rfl
    · show 1 = BitVec.ofNat 64 (X86.Pilot.ProverTr.absorb t c0 c1 tag).n
      simp only [X86.Pilot.ProverTr.absorb, h4, ↓reduceIte]
      rfl
  · rw [ite_eq_right h4]
    refine Fs.ext ?_ rfl ?_
    · show _ = Vector.ofFn fun j => UInt64.ofBitVec ((X86.Pilot.ProverTr.absorb t c0 c1 tag).ln j.val)
      refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
      simp only [X86.Pilot.ProverTr.absorb, h4, ↓reduceIte]
      by_cases hj : 4 * t.n ≤ j.val ∧ j.val < 4 * t.n + 4
      · rw [ite_eq_left hj, ite_eq_left hj]
        rfl
      · rw [ite_eq_right hj, ite_eq_right hj]
        exact hl j.val j.isLt
    · show BitVec.ofNat 64 (t.n + 1) = BitVec.ofNat 64 (X86.Pilot.ProverTr.absorb t c0 c1 tag).n
      simp only [X86.Pilot.ProverTr.absorb, h4, ↓reduceIte]

end X86Bridge.Hash

end
