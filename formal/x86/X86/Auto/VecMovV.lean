module

public import X86.Auto.HintsV

/-!
# A caller-owned vector whose block may move

A `Vec` whose 24-byte header lies in an owned cell, its block one more owned cell whose place moves with the memory
(`blkCells d v e`: none at capacity zero). `VecMov d d' v e F` is what a callee pushing onto it does (`grow_one`'s
`realloc` may move or free the block): every byte outside the old block, the cells `F`, the registry and bytes not
data memory unchanged; the new block's bytes the old block's or not data memory; data memory and registry entries
outside the old block kept. It composes (`VecMov.trans`, `VecMov.ofSame` for a write that misses the header).

`Sep.vecMov` is the call rule over the caller's views: across a `VecMov` whose `F` is matched into the owned cells,
the views come back over the new block, every other owned cell and every read-only cell unchanged. No entry is
erased: `VecMov.outer` gives `At2H.callOJ`'s effect where the cuts run over an erased one.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit

@[expose] public section

/-- The block of the vector at `v` (items of `e` bytes) as cells: none at capacity zero. -/
def blkCells (d : DataMem) (v : BitVec 64) (e : Nat) : List Rng :=
  if capAt d v = 0 then [] else [(ptrAt d v, capAt d v * e)]

/-- A byte of the block. -/
def InBlk (d : DataMem) (v : BitVec 64) (e : Nat) (a : BitVec 64) : Prop := ∃ c ∈ blkCells d v e, In c a

section
variable {d d' d'' : DataMem} {v : BitVec 64} {e : Nat} {F G : List Rng}

theorem inBlk_iff {a : BitVec 64} : InBlk d v e a ↔ InRange (ptrAt d v) (blkAt d v e) a := by
  unfold InBlk blkCells blkAt
  split
  · simp only [List.not_mem_nil, false_and, exists_false, false_iff]
    unfold InRange
    omega
  · simp

/-- The header's three words through a change that keeps its bytes. -/
theorem hdr_same (h : SameOn d d' (v, 24)) :
    capAt d' v = capAt d v ∧ ptrAt d' v = ptrAt d v ∧ lenAt d' v = lenAt d v := by
  have hw : ∀ o, o + 8 ≤ 24 → word d' (v + BitVec.ofNat 64 o) = word d (v + BitVec.ofNat 64 o) := fun o ho =>
    word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h _ (in_off v (by omega))
  have h0 := hw 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  exact ⟨by unfold capAt; rw [h0], hw 8 (by decide), by unfold lenAt; rw [hw 16 (by decide)]⟩

theorem blkCells_same (h : SameOn d d' (v, 24)) : blkCells d' v e = blkCells d v e := by
  obtain ⟨hc, hp, -⟩ := hdr_same h
  unfold blkCells
  rw [hc, hp]

section
variable [AllocModel]

/-- **How a vector's block moved** from `d` to `d'`: see the file header. -/
structure VecMov (d d' : DataMem) (v : BitVec 64) (e : Nat) (F : List Rng) : Prop where
  same : SameOutside d d' fun a => InBlk d v e a ∨ (∃ c ∈ F, In c a) ∨ InRange base size a ∨ d.get? a = none
  new : ∀ a, InBlk d' v e a → InBlk d v e a ∨ d.get? a = none
  kept : ∀ a, ¬ InBlk d v e a → (d.get? a).isSome → (d'.get? a).isSome
  live : ∀ a, (d.get? a).isSome → ¬ InBlk d v e a → live d' a = live d a

theorem VecMov.refl (d : DataMem) (v : BitVec 64) (e : Nat) (F : List Rng) : VecMov d d v e F :=
  ⟨fun _ _ => rfl, fun _ h => .inl h, fun _ _ h => h, fun _ _ _ => rfl⟩

/-- A data byte outside the old block is outside the new one. -/
theorem VecMov.out (h : VecMov d d' v e F) {a : BitVec 64} (hs : (d.get? a).isSome) (hb : ¬ InBlk d v e a) :
    ¬ InBlk d' v e a := fun h' => by
  rcases h.new a h' with h' | h'
  · exact hb h'
  · rw [h'] at hs
    cases hs

theorem VecMov.trans (h1 : VecMov d d' v e F) (h2 : VecMov d' d'' v e G) : VecMov d d'' v e (F ++ G) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a hb hs => h2.kept a (h1.out hs hb) (h1.kept a hb hs),
    fun a hs hb => by rw [h2.live a (h1.kept a hb hs) (h1.out hs hb), h1.live a hs hb]⟩
  · have e1 := h1.same a fun h => ha (by
      rcases h with h | ⟨c, hc, h⟩ | h | h
      · exact .inl h
      · exact .inr (.inl ⟨c, List.mem_append_left _ hc, h⟩)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h)))
    refine (h2.same a fun h => ha ?_).trans e1
    rcases h with h | ⟨c, hc, h⟩ | h | h
    · rcases h1.new a h with h | h
      · exact .inl h
      · exact .inr (.inr (.inr h))
    · exact .inr (.inl ⟨c, List.mem_append_right _ hc, h⟩)
    · exact .inr (.inr (.inl h))
    · rw [e1] at h
      exact .inr (.inr (.inr h))
  · rcases h2.new a ha with h | h
    · exact h1.new a h
    · by_cases hb : InBlk d v e a
      · exact .inl hb
      · right
        cases hd : d.get? a with
        | none => rfl
        | some _ =>
          have := h1.kept a hb (by rw [hd]; rfl)
          rw [h] at this
          cases this

/-- Wider written cells. -/
theorem VecMov.mono (h : VecMov d d' v e F) (hF : ∀ a, (∃ c ∈ F, In c a) → ∃ c ∈ G, In c a) : VecMov d d' v e G :=
  ⟨h.same.mono fun a h' => h'.imp_right (Or.imp_left (hF a)), h.new, h.kept, h.live⟩

/-- Written cells each within one of `G`. -/
theorem VecMov.wi (h : VecMov d d' v e F) {I : List Nat} (hw : All2 (WIn G) I F) (hnw : ∀ c ∈ G, NoWrap c.1 c.2) :
    VecMov d d' v e G :=
  h.mono fun _ ⟨c, hc, h'⟩ => by
    obtain ⟨_, _, X, hX, hw'⟩ := forall₂_mem hw hc
    have hm := List.mem_of_getElem? hX
    exact ⟨X, hm, in_wi hw' (hnw X hm) h'⟩

/-- **A write inside cells `F`** that keeps the header, data memory and the registry. -/
theorem VecMov.ofSame (hs : SameOutside d d' fun a => ∃ c ∈ F, In c a) (hk : Kept d d') (hv : SameOn d d' (v, 24))
    (hl : ∀ q, AllocModel.live d' q = AllocModel.live d q) : VecMov d d' v e F := by
  have hb : blkCells d' v e = blkCells d v e := blkCells_same hv
  refine ⟨hs.mono fun a h => .inr (.inl h), fun a h => .inl ?_, fun a _ h => hk a h, fun a _ _ => hl a⟩
  unfold InBlk at h ⊢
  rwa [hb] at h

/-- A byte outside the old block, `F` and the registry, data memory: unchanged. -/
theorem VecMov.keep (h : VecMov d d' v e F) {a : BitVec 64} (hb : ¬ InBlk d v e a) (hF : ¬ ∃ c ∈ F, In c a)
    (hg : ¬ InRange base size a) (hs : (d.get? a).isSome) : d'.get? a = d.get? a :=
  h.same a fun h' => by
    rcases h' with h' | h' | h' | h'
    · exact hb h'
    · exact hF h'
    · exact hg h'
    · rw [h'] at hs
      cases hs

/-- **A move as a call that may free outer bytes** (`At2H.callOJ`'s effect): the old block and the cells `F` among
the outer ranges `J` or not data memory at the call, the other writes the window `W`. -/
theorem VecMov.outer {J : List (BitVec 64 × Nat)} {W : Rng} (h : VecMov d d' v e (F ++ [W]))
    (hJ : ∀ a, InBlk d v e a ∨ (∃ c ∈ F, In c a) → d.get? a = none ∨ InOuter J a) :
    SameOutside d d' (fun a => In W a ∨ InRange base size a ∨ d.get? a = none ∨ InOuter J a) ∧
      ∀ a, ¬ InOuter J a → (d.get? a).isSome → (d'.get? a).isSome := by
  refine ⟨h.same.mono fun a ha => ?_, fun a hJ' hs => h.kept a (fun hb => ?_) hs⟩
  · rcases ha with ha | ⟨c, hc, ha⟩ | ha | ha
    · exact (hJ a (.inl ha)).elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr h))
    · rcases List.mem_append.mp hc with hc | hc
      · exact (hJ a (.inr ⟨c, hc, ha⟩)).elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr h))
      · rw [List.mem_singleton.mp hc] at ha
        exact .inl ha
    · exact .inr (.inl ha)
    · exact .inr (.inr (.inl ha))
  · rcases hJ a (.inl hb) with h' | h'
    · rw [h'] at hs
      cases hs
    · exact hJ' h'

end

/-! ## The caller's views -/

section
variable [AllocModel] {own ro : List Rng}

/-- A cell of `own ++ ro` holds no byte of the block. -/
theorem Sep.notBlk (hS : Sep d (own ++ blkCells d v e) ro) {c : Rng} (hc : c ∈ own ++ ro) {a : BitVec 64}
    (ha : In c a) : ¬ InBlk d v e a := fun ⟨b, hb, h'⟩ => by
  have hcm : c ∈ own ++ blkCells d v e ++ ro := by
    rcases List.mem_append.mp hc with hc | hc <;> simp [hc]
  have hbm : b ∈ own ++ blkCells d v e ++ ro := by simp [hb]
  have hap : Ap c b := by
    rcases List.mem_append.mp hc with hc | hc
    · exact (List.pairwise_append.mp hS.pw).2.2 c hc b hb
    · exact ap_symm (hS.ro b (List.mem_append_right _ hb) c hc)
  exact not_in_ap hap (hS.nw c hcm) (hS.nw b hbm) ha h'

/-- A new block's cell is apart from every cell of `own ++ ro`. -/
theorem Sep.apNew (hS : Sep d (own ++ blkCells d v e) ro) (hm : VecMov d d' v e F) {c : Rng} (hc : c ∈ own ++ ro)
    {b : Rng} (hb : b ∈ blkCells d' v e) : Ap c b := by
  have hcm : c ∈ own ++ blkCells d v e ++ ro := by
    rcases List.mem_append.mp hc with hc | hc <;> simp [hc]
  by_cases h0 : c.2 = 0
  · exact .inl h0
  by_cases h1 : b.2 = 0
  · exact .inr (.inl h1)
  refine .inr (.inr (apart_of_out (hS.nw c hcm) (by omega) (by omega) fun i hi h => ?_))
  have hs := mapped_at (hS.map c hcm) (hS.nw c hcm) h
  rcases hm.new _ ⟨b, hb, in_off b.1 hi⟩ with h' | h'
  · exact hS.notBlk hc h h'
  · rw [h'] at hs
    cases hs

/-- **Across a vector's move** (`VecMov`, its written cells `F` matched into the owned cells `I`, the vector at the
new memory): the views over the new block, every other owned cell and every read-only cell unchanged. -/
theorem Sep.vecMov (hS : Sep d (own ++ blkCells d v e) ro) (hm : VecMov d d' v e F) (hV : VecAt d' v e)
    {I : List Nat} (hF : All2 (WIn own) I F) :
    Sep d' (own ++ blkCells d' v e) ro ∧ (∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c) ∧
      ∀ c ∈ ro, SameOn d d' c := by
  have hcm : ∀ c ∈ own ++ ro, c ∈ own ++ blkCells d v e ++ ro := fun c hc => by
    rcases List.mem_append.mp hc with hc | hc <;> simp [hc]
  have hblk : ∀ b ∈ blkCells d' v e, Mapped d' b.1 b.2 ∧ NoWrap b.1 b.2 ∧ Apart b.1 b.2 base size := fun b hb => by
    unfold blkCells at hb
    split at hb
    · cases hb
    · rename_i h0
      rw [List.mem_singleton.mp hb]
      obtain ⟨-, -, o3, o4, o5, -⟩ := hV.own h0
      exact ⟨o3, o4, o5⟩
  have hsame : ∀ c ∈ own ++ ro, (∀ a, In c a → ¬ ∃ f ∈ F, In f a) → SameOn d d' c := fun c hc hF' a ha =>
    hm.keep (hS.notBlk hc ha) (hF' a ha) (fun h => not_in_apart (hS.nw c (hcm c hc)) base_nw (hS.reg c (hcm c hc)) ha h)
      (mapped_at (hS.map c (hcm c hc)) (hS.nw c (hcm c hc)) ha)
  have hmap : ∀ c ∈ own ++ ro, Mapped d' c.1 c.2 := fun c hc i hi => by
    have ha := in_off c.1 hi
    exact hm.kept _ (hS.notBlk hc ha) (hS.map c (hcm c hc) i hi)
  have hpw := List.pairwise_append.mp hS.pw
  refine ⟨⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, List.pairwise_append.mpr ⟨hpw.1, ?_,
    fun c hc b hb => hS.apNew hm (List.mem_append_left _ hc) hb⟩, fun x hx y hy => ?_⟩, fun i c hc hi => ?_,
    fun c hc => ?_⟩
  · rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact hmap c (List.mem_append_left _ hc)
      · exact (hblk c hc).1
    · exact hmap c (List.mem_append_right _ hc)
  · rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact hS.nw c (hcm c (List.mem_append_left _ hc))
      · exact (hblk c hc).2.1
    · exact hS.nw c (hcm c (List.mem_append_right _ hc))
  · rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact hS.reg c (hcm c (List.mem_append_left _ hc))
      · exact (hblk c hc).2.2
    · exact hS.reg c (hcm c (List.mem_append_right _ hc))
  · unfold blkCells
    split
    · exact .nil
    · exact List.pairwise_singleton _ _
  · rcases List.mem_append.mp hx with hx | hx
    · exact hS.ro x (List.mem_append_left _ hx) y hy
    · exact ap_symm (hS.apNew hm (List.mem_append_right _ hy) hx)
  · have hc' : (own ++ blkCells d v e ++ ro)[i]? = some c := by
      rw [List.append_assoc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]
      exact hc
    exact hsame c (List.mem_append_left _ (List.mem_of_getElem? hc)) fun a ha =>
      hS.notMatched (All2.wInApp hF) hc' hi ha
  · refine hsame c (List.mem_append_right _ hc) fun a ha ⟨f, hf, h'⟩ => ?_
    obtain ⟨_, _, ⟨X, hX, hw⟩⟩ := forall₂_mem hF hf
    have hXo := List.mem_of_getElem? hX
    have hXn := hS.nw X (by simp [hXo])
    exact not_in_ap (hS.ro X (by simp [hXo]) c hc) hXn (hS.nw c (hcm c (List.mem_append_right _ hc)))
      (in_wi hw hXn h') ha

/-- **A write inside owned cells `I`** missing the header's cell `iH`, data memory kept: the vector's move, the views
at the new memory, every other owned cell and every read-only cell unchanged. -/
theorem Sep.vecLeaf (hS : Sep d (own ++ blkCells d v e) ro) (hs : SameOutside d d' fun a => ∃ c ∈ F, In c a)
    (hk : Kept d d') {I : List Nat} (hF : All2 (WIn own) I F) {iH : Nat} (hH : WIn own iH (v, 24)) (hiH : iH ∉ I) :
    VecMov d d' v e F ∧ Sep d' (own ++ blkCells d' v e) ro ∧ (∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c) ∧
      (∀ c ∈ ro, SameOn d d' c) ∧ ∀ c ∈ blkCells d v e, SameOn d d' c := by
  have hF' := All2.wInApp (X := blkCells d v e) hF
  obtain ⟨hS', hk', hr⟩ := hS.frame ⟨hs.mono fun _ h => .inl h, hk⟩ hF'
  have hown : ∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c := fun i c hc hi =>
    hk' i c (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]; exact hc) hi
  obtain ⟨X, hX, hw⟩ := hH
  have hXn := hS.nw X (by simp [List.mem_of_getElem? hX])
  have hv : SameOn d d' (v, 24) := fun a ha => hown iH X hX hiH a (in_wi hw hXn ha)
  have hfoot := hS.foot hF'
  have hl := MallocKit.live_eq hs fun i hi ⟨c, hc, h⟩ =>
    not_in_apart (hfoot c hc).1 base_nw (hfoot c hc).2 h (DispatchKit.inRange_self base_nw hi)
  have hlt := All2.idx_lt hF
  refine ⟨VecMov.ofSame hs hk hv hl, by rw [blkCells_same hv]; exact hS', hown, hr, fun c hc => ?_⟩
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem hc
  refine hk' (own.length + j) c ?_ fun hI => ?_
  · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, e]
  · have := hlt _ hI
    omega

end

end

end

end X86.Auto.V
