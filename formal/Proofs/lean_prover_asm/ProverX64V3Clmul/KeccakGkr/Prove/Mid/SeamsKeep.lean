module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Seams
public import ProverX64V3Clmul.KeccakGkr.Prove.Copy
public import ProverX64V3Clmul.KeccakGkr.Prove.Point

/-!
# `Witness::prove`'s seams: their facts across a change of memory (x86-64)

The seams' facts (`Seams`) read memory only in the run's blocks (`keptBl`, `blk702`, ...) and in the
frame's first claim's `mu` (code `1560`, region `0`'s `1576`, `384` bytes). Each survives a change of
memory that agrees with the old one there (`AgreeOn`):

- the layouts: `bytesAt_keep`, `usizeAt_keep`, `usizesAt_keep`, `sliceE_keep`, `groupsAt_keep`,
  `foldAt_keep`;
- the seams: `MidK.keep`, `P702.keep`, `P883.keep`;
- where the agreement comes from: `RunAt.agree_frame` (a runtime call's `Frame` off the run's
  blocks), `RunAt.agree_stack` (writes on the call's stack), `agree_mu` (writes off the frame's
  `mu`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement (SliceAt F192At ElemsAt)
open ProverAsm.Statement.Commit (UsizeAt off)

@[expose] public section

/-- `d'` agrees with `d` on the `n` bytes from `a`. -/
def AgreeOn (d d' : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

/-- `d'` agrees with `d` on the bytes of the blocks `bl`. -/
def AgreeBl (bl : List Region) (d d' : DataMem) : Prop := ∀ b ∈ bl, AgreeOn d d' b.1 b.2

end

public section

variable {d d' : DataMem}

theorem AgreeOn.mono {a : BitVec 64} {n m : Nat} (h : AgreeOn d d' a n) (hm : m ≤ n) :
    AgreeOn d d' a m := fun i hi ↦ h i (by omega)

/-- Agreement on `n` bytes from `a` gives it on the `m` bytes from `a + o`, inside them. -/
theorem AgreeOn.sub {a : BitVec 64} {n o m : Nat} (h : AgreeOn d d' a n) (hm : o + m ≤ n) :
    AgreeOn d d' (a + BitVec.ofNat 64 o) m := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

theorem bytesAt_keep {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hag : AgreeOn d d' a bs.length) : BytesAt d' a bs :=
  fun i hi ↦ (hag i hi).trans (h i hi)

theorem usizeAt_keep {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) (hag : AgreeOn d d' a 8) :
    UsizeAt d' a n :=
  ⟨h.1, bytesAt_keep h.2 (hag.mono (by simp [LeanVM.Protocol.KeccakHash.wordBytes]))⟩

theorem usizesAt_keep {a : BitVec 64} {xs : List Nat} (h : UsizesAt d a xs)
    (hag : AgreeOn d d' a (8 * xs.length)) : UsizesAt d' a xs :=
  ⟨h.1, fun i hi ↦ usizeAt_keep (h.2 i hi) (hag.sub (by omega))⟩

/-- A slice of `F192`s whose bytes agree. -/
theorem sliceE_keep {R : BitVec 64 → Prop} {ptr : Nat} {xs : List LeanVM.Parameters.E}
    (h : SliceAt 24 8 (F192At R) d ptr xs) (hag : AgreeOn d d' (BitVec.ofNat 64 ptr) (24 * xs.length)) :
    SliceAt 24 8 (F192At fun _ ↦ True) d' ptr xs :=
  ⟨h.1, h.2.1, elemsE_copy h.2.2 h.2.2.1 fun i hi ↦ hag i hi⟩

/-- A slice at a block's address whose bytes the block's cover. -/
theorem sliceE_keepB {R : BitVec 64 → Prop} {b : BitVec 64} {n : Nat} {xs : List LeanVM.Parameters.E}
    (h : SliceAt 24 8 (F192At R) d b.toNat xs) (hn : xs.length ≤ n) (hag : AgreeOn d d' b (24 * n)) :
    SliceAt 24 8 (F192At fun _ ↦ True) d' b.toNat xs :=
  sliceE_keep h (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hag.mono (by omega))

/-- Agreement byte by byte. -/
theorem AgreeOn.of_get {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    AgreeOn d d' a n := h

/-- Agreement through an intermediate memory. -/
theorem AgreeOn.trans {d'' : DataMem} {a : BitVec 64} {n : Nat} (h1 : AgreeOn d d' a n)
    (h2 : AgreeOn d' d'' a n) : AgreeOn d d'' a n := fun i hi ↦ (h2 i hi).trans (h1 i hi)

/-- Agreement on each block. -/
theorem AgreeBl.of_forall {bl : List Region} (h : ∀ b ∈ bl, AgreeOn d d' b.1 b.2) :
    AgreeBl bl d d' := h

theorem AgreeBl.of_sub {bl bl' : List Region} (h : AgreeBl bl' d d') (hs : ∀ b ∈ bl, b ∈ bl') :
    AgreeBl bl d d' := fun b hb ↦ h b (hs b hb)

theorem AgreeBl.append {bl bl' : List Region} (h : AgreeBl (bl ++ bl') d d') :
    AgreeBl bl d d' ∧ AgreeBl bl' d d' :=
  ⟨h.of_sub fun _ hb ↦ List.mem_append_left _ hb, h.of_sub fun _ hb ↦ List.mem_append_right _ hb⟩

theorem toNat_ofNat_eq (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

/-- A slice of `F192`s at a block of capacity `cap` at least its length. -/
theorem sliceE_keepCap {R : BitVec 64 → Prop} {b cap : BitVec 64} {xs : List LeanVM.Parameters.E}
    (h : SliceAt 24 8 (F192At R) d b.toNat xs) (hn : xs.length ≤ cap.toNat)
    (hag : AgreeOn d d' b (24 * cap.toNat)) : SliceAt 24 8 (F192At fun _ ↦ True) d' b.toNat xs :=
  sliceE_keep h (by rw [toNat_ofNat_eq]; exact hag.mono (by omega))

/-- Agreement on a `capBl` block gives it on its first `n` entries, `n` at most the capacity. -/
theorem agreeOn_capBl {b cap : BitVec 64} {size n : Nat} (hag : AgreeBl (capBl b cap size) d d')
    (hn : n ≤ cap.toNat) : AgreeOn d d' b (size * n) := by
  unfold capBl at hag
  by_cases h0 : cap = 0
  · have : n = 0 := by rw [h0] at hn; simpa using hn
    subst this
    exact fun i hi ↦ absurd hi (by omega)
  · simp only [h0, ↓reduceIte] at hag
    exact (hag _ List.mem_cons_self).mono (Nat.mul_le_mul_left _ hn)

/-- **The groups across a change of memory** that keeps their buffer (a `capBl` block of `24`-byte
entries, their count at most its capacity) and each group's table's slots. -/
theorem groupsAt_keep {a cap : BitVec 64} {gs : List (Nat × List Nat)} {sb : Nat → BitVec 64}
    {len : Nat → Nat} (h : GroupsAt d a gs sb len) (hn : gs.length ≤ cap.toNat)
    (hag : AgreeBl (capBl a cap 24) d d')
    (hs : ∀ i (hi : i < gs.length), AgreeOn d d' (sb gs[i].1) (8 * len gs[i].1)) :
    GroupsAt d' a gs sb len := by
  have hA := agreeOn_capBl hag hn
  refine ⟨h.1, fun i hi ↦ ?_⟩
  obtain ⟨sp, o, hsp, ho, h0, h1, h2, h3⟩ := h.2 i hi
  refine ⟨sp, o, hsp, ho, usizeAt_keep h0 (hA.sub (by omega)), usizeAt_keep h1 (hA.sub (by omega)),
    usizeAt_keep h2 (hA.sub (by omega)), usizesAt_keep h3 ?_⟩
  rw [hsp]
  exact (hs i hi).sub (by omega)

theorem length_eToBytes (x : LeanVM.Parameters.E) : (LeanVM.Parameters.E.toBytes x).length = 24 := by
  simp [LeanVM.Parameters.E.toBytes, LeanVM.Parameters.K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]

/-- **A `BitFold` across a change of memory** that keeps its `56` bytes and its two blocks. -/
theorem foldAt_keep {a T N : BitVec 64} {ws : Array LeanVM.Parameters.E} (h : FoldAt d a ws T N)
    (ha : AgreeOn d d' a 56) (hT : AgreeOn d d' T (6216 * (ws.size / 8)))
    (hN : AgreeOn d d' N (64 * (24 * (ws.size / 8)))) : FoldAt d' a ws T N := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hw : ∀ o, o + 8 ≤ 56 → AgreeOn d d' (a + BitVec.ofNat 64 o) 8 := fun o ho ↦ ha.sub ho
  refine ⟨usizeAt_keep h0 (ha.mono (by omega)), usizeAt_keep h1 (hw 8 (by omega)),
    usizeAt_keep h2 (hw 16 (by omega)), usizeAt_keep h3 (hw 24 (by omega)),
    usizeAt_keep h4 (hw 32 (by omega)), usizeAt_keep h5 (hw 40 (by omega)),
    usizeAt_keep h6 (hw 48 (by omega)), fun j hj v hv ↦ bytesAt_keep (h7 j hj v hv) ?_,
    fun e he hh hh' i hi ↦ (hN _ (by omega)).trans (h8 e he hh hh' i hi)⟩
  rw [length_eToBytes]
  exact hT.sub (by omega)

/-- Usizes in a `capBl` block of `8`-byte entries, `xs.length` at most the capacity. -/
theorem usizesAt_keepCap {b cap : BitVec 64} {xs : List Nat} (h : UsizesAt d b xs)
    (hn : xs.length ≤ cap.toNat) (hag : AgreeBl (capBl b cap 8) d d') : UsizesAt d' b xs := by
  unfold capBl at hag
  by_cases h0 : cap = 0
  · have : xs = [] := List.eq_nil_of_length_eq_zero (by rw [h0] at hn; simpa using hn)
    subst this
    exact ⟨by simpa using h.1, fun i hi ↦ absurd hi (by simp)⟩
  · simp only [h0, ↓reduceIte] at hag
    exact usizesAt_keep h ((hag _ List.mem_cons_self).mono (by omega))

end

/-! ## The seams' facts -/

public section

variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {d d' : MachineData}

omit [Kraken.Labels] in
/-- **`MidK` across a change of memory** that keeps the run's kept blocks and the first claim's
`mu` in the frame. -/
theorem MidK.keep (h : MidK c g d) (hag : AgreeBl (keptBl c g) d.dmem d'.dmem)
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length))
    (hdf : d'.df = false) : MidK c g d' := by
  have hb : ∀ {b : Region}, b ∈ keptBl c g → AgreeOn d.dmem d'.dmem b.1 b.2 := fun hb' ↦ hag _ hb'
  have hseg : SliceAt 24 8 (F192At fun _ ↦ True) d'.dmem (g 36).toNat (segment c) := by
    by_cases h0 : segN c = 0
    · have hl : (segment c).length = 0 := by rw [length_sampledN]; exact h0
      exact sliceE_keep h.seg fun i hi ↦ absurd hi (by omega)
    · refine sliceE_keepCap h.seg h.segCap.1 (hb (b := (g 36, 24 * (g 35).toNat)) ?_)
      simp [keptBl, segBl, h0]
  exact { h with
    df := hdf
    seg := hseg
    point := sliceE_keep h.point (by
      rw [toNat_ofNat_eq]
      exact (hb (b := (g 38, 24 * ptLen c)) (by simp [keptBl])).mono (by rw [h.pointLen.1]))
    clone := sliceE_keep h.clone (by
      rw [toNat_ofNat_eq]
      exact (hb (b := (g 43, 38400)) (by simp [keptBl])).mono (by rw [h.weightsLen]))
    mu := sliceE_keep h.mu hmu
    eq := sliceE_keepCap h.eq (by simpa using h.eqLen.2.1)
      (hb (b := (g 52, 24 * (g 51).toNat)) (by simp [keptBl])) }

omit [Kraken.Labels] in
/-- Table `k ≥ 2`: no slots. -/
theorem slotsM_ge2 {k : Nat} (hk : 2 ≤ k) : slotsM c k = [] := by
  have : (wtsM c).getD k #[] = #[] := by
    simp only [wtsM, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl
  rw [slotsM, this]
  rfl

omit [Kraken.Labels] in
/-- The slots' buffers, kept: each table's slots. -/
theorem slotsAgree {dd dd' : DataMem} (h0 : AgreeBl (capBl (g 103) (g 104) 8) dd dd')
    (h1 : AgreeBl (capBl (g 105) (g 106) 8) dd dd') (hl0 : (slotsM c 0).length ≤ (g 104).toNat)
    (hl1 : (slotsM c 1).length ≤ (g 106).toNat) (k : Nat) :
    AgreeOn dd dd' (slotsBuf g k) (8 * (slotsM c k).length) := by
  unfold slotsBuf
  rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk
  · exact agreeOn_capBl h0 hl0
  · exact agreeOn_capBl h1 hl1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (show k ≠ 0 by omega)), slotsM_ge2 hk]
    exact fun i hi ↦ absurd hi (by simp)

/-- The blocks `P702` reads: `blk702`. **`P702` across a change of memory** that keeps them and the
first claim's `mu`, with the run at the new memory. -/
theorem P702.keep (h : P702 c g d) (hag : AgreeBl (blk702 c g) d.dmem d'.dmem)
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length))
    (hdf : d'.df = false) (hrun : MidRun c (blk702 c g) d') : P702 c g d' := by
  unfold blk702 at hag
  have hk := hag.of_sub (bl := keptBl c g) fun _ hb ↦ by simp [hb]
  have hcw := hag (g 61, 24 * (g 60).toNat) (by simp)
  have h0 := hag.of_sub (bl := capBl (g 103) (g 104) 8) fun b hb ↦ by simp [hb]
  have h1 := hag.of_sub (bl := capBl (g 105) (g 106) 8) fun b hb ↦ by simp [hb]
  have hg := hag.of_sub (bl := capBl (g 101) (g 100) 24) fun b hb ↦ by simp [hb]
  refine { h with
    k := h.k.keep hk hmu hdf
    run := hrun
    cw := sliceE_keepCap h.cw (by simpa using h.cwLen.2.1) hcw
    slots0 := ⟨usizesAt_keepCap h.slots0.1 h.slots0.2 h0, h.slots0.2⟩
    slots1 := ⟨usizesAt_keepCap h.slots1.1 h.slots1.2 h1, h.slots1.2⟩
    groups := groupsAt_keep h.groups h.groupsLen.2 hg fun i hi ↦ slotsAgree h0 h1 h.slots0.2 h.slots1.2 _ }

/-- **`P883` across a change of memory** that keeps the blocks of every run at `d` and the first
claim's `mu`, the run carried to the new memory. -/
theorem P883.keep (h : P883 c g d) (hag : ∀ bl, MidRun c bl d → AgreeBl bl d.dmem d'.dmem)
    (hrun : ∀ bl, MidRun c bl d → MidRun c bl d')
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length))
    (hdf : d'.df = false) : P883 c g d' := by
  obtain ⟨tns, hlen, h107, hbuf, hfold, hr⟩ := h.folds
  have hA := hag _ hr
  obtain ⟨hA1, hAf⟩ := hA.append
  obtain ⟨h702, hAb⟩ := hA1.append
  have hk := h702.of_sub (bl := keptBl c g) fun _ hb ↦ by simp [blk702, hb]
  have hcw := h702 (g 61, 24 * (g 60).toNat) (by simp [blk702])
  have h0 := h702.of_sub (bl := capBl (g 103) (g 104) 8) fun b hb ↦ by simp [blk702, hb]
  have h1 := h702.of_sub (bl := capBl (g 105) (g 106) 8) fun b hb ↦ by simp [blk702, hb]
  have hg := h702.of_sub (bl := capBl (g 101) (g 100) 24) fun b hb ↦ by simp [blk702, hb]
  have hn64 : (groupsM c).length < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos (groupsM c).length with h0 | h0 <;> omega
  have hbufA : AgreeOn d.dmem d'.dmem (g 108) (56 * (groupsM c).length) :=
    agreeOn_capBl hAb (by rw [h107, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64])
  refine { h with
    k := h.k.keep hk hmu hdf
    cw := sliceE_keepCap h.cw (by simpa using h.cwLen.2.1) hcw
    slots0 := ⟨usizesAt_keepCap h.slots0.1 h.slots0.2 h0, h.slots0.2⟩
    slots1 := ⟨usizesAt_keepCap h.slots1.1 h.slots1.2 h1, h.slots1.2⟩
    groups := groupsAt_keep h.groups h.groupsLen.2 hg fun i hi ↦
      slotsAgree h0 h1 h.slots0.2 h.slots1.2 _
    folds := ⟨tns, hlen, h107, hbuf, fun i hi hi' ↦ ?_, hrun _ hr⟩ }
  have hmem : ((groupsM c)[i], tns[i]) ∈ (groupsM c).zip tns := by
    have hz : i < ((groupsM c).zip tns).length := by simp [hi, hi']
    have := List.getElem_mem hz
    rwa [List.getElem_zip] at this
  have hbl : ∀ b ∈ foldBl (rowM c (groupsM c)[i]) tns[i], AgreeOn d.dmem d'.dmem b.1 b.2 :=
    fun b hb ↦ hAf b (List.mem_flatMap.mpr ⟨_, hmem, hb⟩)
  exact foldAt_keep (hfold i hi hi') (hbufA.sub (by omega))
    (hbl (tns[i].1, _) (by simp [foldBl])) (hbl (tns[i].2, _) (by simp [foldBl]))

omit [Kraken.Labels] in
/-- A frame byte by its code offset, as an address. -/
theorem ofNat_fr (c : Call) (o : Nat) :
    BitVec.ofNat 64 (fr c o) = c.base + BitVec.ofNat 64 (o + 16) := toNat_ofNat_eq _

/-! ## The run's blocks across a step -/

/-- **The run's blocks across a runtime call** whose `Frame` writes `W` and gives `G`, neither of
them in a block of the run. -/
theorem RunAt.agree_frame {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : LeanVM.Protocol.Compile.Sponge}
    {σc σ2 : RtState} (h : RunAt c lines bl sp σc d) {W G : BitVec 64 → Prop}
    (hf : Frame c.rt σc σ2 W G d d') (hWG : ∀ b ∈ bl, ∀ p, InRange b.1 b.2 p → ¬W p ∧ ¬G p) :
    AgreeBl bl d.dmem d'.dmem := fun b hb i hi ↦ by
  have hin := inRange_of_lt b.1 hi
  obtain ⟨hno, hmap⟩ := h.block_off hb hin
  refine hf.2.2.2.1 _ fun hx ↦ ?_
  rcases hx with hx | hx | hx | hx
  · exact hno hx
  · exact (hWG b hb _ hin).1 hx
  · exact (hWG b hb _ hin).2 hx
  · exact not_isNone_of_isSome hmap hx

/-- **The run's blocks across writes on the call's stack** (the function's own, a walk's). -/
theorem RunAt.agree_stack (he : Entry c) {lines : Nat → BitVec 64 × Nat} {bl : List Region}
    {sp : LeanVM.Protocol.Compile.Sponge} {σc : RtState} (h : RunAt c lines bl sp σc d) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W) (hW : ∀ p, W p → scratchRet c.m0 c.n p) :
    AgreeBl bl d.dmem d'.dmem := fun b hb i hi ↦
  hs (b.1 + BitVec.ofNat 64 i) fun hx ↦ he.block_not_stack h hb (inRange_of_lt b.1 hi) (hW _ hx)

omit [Kraken.Labels] in
/-- **The first claim's `mu` across a change of memory** that misses region `0`'s bytes `1576` to
`1576 + n`. -/
theorem agree_mu {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) {n : Nat}
    (hW : ∀ i < n, ¬W (c.base + BitVec.ofNat 64 (1576 + i))) :
    AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) n := fun i hi ↦ by
  rw [ofNat_fr, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hs _ (hW i hi)

end

end ProverX64V3Clmul.KeccakGkr.Prove
