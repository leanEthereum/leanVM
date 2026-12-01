module

public import X86.Pilot.NC37Alloc

/-!
# `induce_basis`' tables task: what a step of a query keeps

One lemma for every kind of step (`Bs.gen`): the writes of a walk in the frame (away from the closure's fields), in
the query's own blocks, of a callee (bytes that were no data memory, the registry, its window), of `free` (a block
the query allocated). `FB`: the query's blocks, allocated since the entry, live, apart from each other and from the
slots done, through the same steps (`FB.gen`).
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- A byte the frame's closure fields miss. -/
def NotFw (m : MachineData) (a : BitVec 64) : Prop :=
  ∀ p ∈ NC37Model.fw m, ∀ j < 8, a ≠ B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j

/-- A byte of no slot block of `s..b` (in `d`). -/
def NotSlot (m : MachineData) (d : DataMem) (b : Nat) (a : BitVec 64) : Prop :=
  ∀ i, sOf m ≤ i → i < b → ∀ x ∈ bk m d i, ¬InRange x.1 x.2 a

/-- What a step may write: bytes that were no data memory, the registry, the window (away from the closure's
fields), bytes allocated since the entry outside the slots' blocks. -/
def Wr (m : MachineData) (d : DataMem) (b : Nat) (a : BitVec 64) : Prop :=
  d.get? a = none ∨ InRange base size a ∨ (InRange (Wn m) (stack + 664) a ∧ NotFw m a) ∨
    (m.dmem.get? a = none ∧ NotSlot m d b a)

theorem frame_byte {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {o j : Nat}
    (h : o + j < 384) : (m.dmem.get? (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)).isSome ∧
      (d.get? (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)).isSome ∧
      ¬InRange base size (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  obtain ⟨fm, fn⟩ := frame_ok hpre (Kept.refl _)
  have hin := fb_in hpre (p := o) (j := j) h
  refine ⟨mapped_at fm hin, hk _ (mapped_at fm hin), fun hx => not_both (apartRG hpre) fn base_nw hin hx⟩

/-- The slots' blocks through writes that miss the outputs. -/
theorem bk_gen {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    {b : Nat} (hb : b ≤ eOf m) (ho : ∀ a, InRange (outE m (sOf m)) (48 * (b - sOf m)) a → ¬X a) {i : Nat}
    (h1 : sOf m ≤ i) (h2 : i < b) : bk m d' i = bk m d i := by
  unfold bk capL ptrL ptrH
  rw [slot_keep0 hpre hf ho h1 h2 hb, slot_keep hpre hf ho h1 h2 hb (by decide),
    slot_keep hpre hf ho h1 h2 hb (by decide)]

/-- The outputs `s..b` are written by no step. -/
theorem out_not {m : MachineData} (hpre : Pre m) {b : Nat} (hb : b ≤ eOf m) {d : DataMem} (hk : Kept m.dmem d)
    {a : BitVec 64} (ha : InRange (outE m (sOf m)) (48 * (b - sOf m)) a) : ¬Wr m d b a := by
  have hw := hpre.stk.wNw
  rw [show W 664 m = Wn m from rfl] at hw
  have ha' := out_sub hb ha
  have hmm := mapped_at hpre.oMap ha'
  rintro (h | h | ⟨h, -⟩ | ⟨h, -⟩)
  · have := hk _ hmm
    rw [h] at this
    exact absurd this (by decide)
  · exact not_both hpre.oG hpre.oNw base_nw ha' h
  · exact not_both hpre.oW hpre.oNw hw ha' (win_wide (by omega) h)
  · rw [h] at hmm
    exact absurd hmm (by decide)

/-- A slot block's bytes are written by no step. -/
theorem slot_not {m : MachineData} (hpre : Pre m) {b : Nat} {d : DataMem} (hd : Done m d b) {i : Nat}
    (h1 : sOf m ≤ i) (h2 : i < b) {x : BitVec 64 × Nat} (hx : x ∈ bk m d i) {a : BitVec 64}
    (ha : InRange x.1 x.2 a) : ¬Wr m d b a := by
  have hs := hd.slot i h1 h2
  have hB : Blk m d x.1 x.2 := by
    simp only [bk, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hs.lblk
    · exact hs.hblk
  rintro (h | h | ⟨h, -⟩ | ⟨-, h⟩)
  · have := mapped_at hB.map ha
    rw [h] at this
    exact absurd this (by decide)
  · exact not_both hB.rg hB.nw base_nw ha h
  · have := win_some hpre (by omega) h
    rw [blk_none hB ha] at this
    exact absurd this (by decide)
  · exact h i h1 h2 x hx ha

omit [XHostV] in
theorem Blk.keep' {m : MachineData} {d d' : DataMem} {p : BitVec 64} {n : Nat} (h : Blk m d p n)
    (hm : Mapped d' p n) (hl : live d' p = live d p) : Blk m d' p n :=
  ⟨h.ne, h.nw, hm, h.rg, h.fresh, hl.trans h.lv⟩

/-- The slots done through writes that miss them, their blocks still data memory, their entries kept. -/
theorem Done.keep2 {m : MachineData} (hpre : Pre m) {d d' : DataMem} {b : Nat} (hd : Done m d b) (hb : b ≤ eOf m)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (ho : ∀ a, InRange (outE m (sOf m)) (48 * (b - sOf m)) a → ¬X a)
    (hX : ∀ i, sOf m ≤ i → i < b → ∀ x ∈ bk m d i, ∀ a, InRange x.1 x.2 a → ¬X a)
    (hmp : ∀ i, sOf m ≤ i → i < b → ∀ x ∈ bk m d i, Mapped d' x.1 x.2)
    (hl : ∀ i, sOf m ≤ i → i < b → ∀ x ∈ bk m d i, live d' x.1 = live d x.1) : Done m d' b := by
  have hc : ∀ i, sOf m ≤ i → i < b → capL m d' i = capL m d i := fun i h1 h2 => by
    unfold capL; rw [slot_keep0 hpre hf ho h1 h2 hb]
  have hpl : ∀ i, sOf m ≤ i → i < b → ptrL m d' i = ptrL m d i := fun i h1 h2 =>
    slot_keep hpre hf ho h1 h2 hb (by decide)
  have hph : ∀ i, sOf m ≤ i → i < b → ptrH m d' i = ptrH m d i := fun i h1 h2 =>
    slot_keep hpre hf ho h1 h2 hb (by decide)
  have hbk : ∀ i, sOf m ≤ i → i < b → bk m d' i = bk m d i := fun i h1 h2 => by
    unfold bk; rw [hc i h1 h2, hpl i h1 h2, hph i h1 h2]
  refine ⟨fun i h1 h2 => ?_, fun i1 i2 h1 h12 h2 x hx y hy => ?_⟩
  · have hs := hd.slot i h1 h2
    have xL : (ptrL m d i, capL m d i * 8) ∈ bk m d i := by simp [bk]
    have xH : (ptrH m d i, nH m * 16) ∈ bk m d i := by simp [bk]
    have ec := hc i h1 h2
    have el := hpl i h1 h2
    have eh := hph i h1 h2
    refine ⟨by rw [ec]; exact hs.c63, by rw [ec]; exact hs.lcap,
      by rw [ec, el]; exact hs.lblk.keep' (hmp i h1 h2 _ xL) (hl i h1 h2 _ xL), ?_, ?_, ?_,
      by rw [eh]; exact hs.hblk.keep' (hmp i h1 h2 _ xH) (hl i h1 h2 _ xH), ?_, fun j hj h hh => ?_,
      by rw [ec, el, eh]; exact hs.lh⟩
    · rw [slot_keep hpre hf ho h1 h2 hb (by decide)]; exact hs.llen
    · rw [el, vals_keep fun j hj => blk_word hf hs.lblk.nw (hX i h1 h2 _ xL) (by
        have := hs.lcap
        have : 8 * (j + 1) ≤ 8 * L8 m := Nat.mul_le_mul_left _ hj
        have : L8 m * 8 ≤ capL m d i * 8 := Nat.mul_le_mul_right _ hs.lcap
        omega)]
      exact hs.lval
    · rw [slot_keep hpre hf ho h1 h2 hb (by decide)]; exact hs.hcap
    · rw [slot_keep hpre hf ho h1 h2 hb (by decide)]; exact hs.hlen
    · rw [eh, blk_word hf hs.hblk.nw (hX i h1 h2 _ xH) (by
        have : 16 * (j + 1) ≤ 16 * nH m := Nat.mul_le_mul_left _ hj
        omega)]
      exact hs.hval j hj h hh
  · rw [hbk i1 h1 (by omega)] at hx
    rw [hbk i2 (by omega) h2] at hy
    exact hd.ap i1 i2 h1 h12 h2 x hx y hy

/-- What a step keeps data memory: every byte but bytes allocated since the entry outside the slots' blocks. -/
def KeptX (m : MachineData) (b : Nat) (d d' : DataMem) : Prop :=
  ∀ q, (d.get? q).isSome → (d'.get? q).isSome ∨ (m.dmem.get? q = none ∧ NotSlot m d b q)

omit [XHostV] [AllocModel] in
theorem keptX_of {m : MachineData} {b : Nat} {d d' : DataMem} (h : Kept d d') : KeptX m b d d' :=
  fun q hq => .inl (h q hq)

/-- **`Bs` through any step** writing `Wr`, keeping the entry's data memory and the frame's saves, the registry's
entries at the entry's data and at the slots' blocks. -/
theorem Bs.gen {m : MachineData} (hpre : Pre m) {b : Nat} {d d' : MachineData} (hbs : Bs m b d) (hb : b ≤ eOf m)
    (hcf : CallFrame m (B m) (ws m) d') (hkx : KeptX m b d.dmem d'.dmem) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X) (hX : ∀ a, X a → Wr m d.dmem b a)
    (hlv : ∀ a, (m.dmem.get? a).isSome → live d'.dmem a = live d.dmem a)
    (hld : ∀ i, sOf m ≤ i → i < b → ∀ x ∈ bk m d.dmem i, live d'.dmem x.1 = live d.dmem x.1) :
    Bs m b d' := by
  have hkm := hbs.cf.kept
  refine ⟨hcf, hbs.fw.keep hf fun p hp j hj hx => ?_,
    hbs.done.keep2 hpre hb hf (fun a ha hx => out_not hpre hb hkm ha (hX a hx))
      (fun i h1 h2 x hx a ha hx' => slot_not hpre hbs.done h1 h2 hx ha (hX a hx')) (fun i h1 h2 x hx j hj => ?_) hld,
    (hbs.fr.trans hf).mono fun a h => h.elim id fun h => ?_, fun a ha => (hlv a ha).trans (hbs.lv a ha)⟩
  · have hpl := fw_le p hp
    obtain ⟨h1, h2, h3⟩ := frame_byte hpre hkm (o := p.1) (j := j) (by omega)
    rcases hX _ hx with h | h | ⟨-, h⟩ | ⟨h, -⟩
    · rw [h] at h2
      exact absurd h2 (by decide)
    · exact h3 h
    · exact h p hp j hj rfl
    · rw [h] at h1
      exact absurd h1 (by decide)
  · have hs := hbs.done.slot i h1 h2
    have hB : Blk m d.dmem x.1 x.2 := by
      simp only [bk, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hs.lblk
      · exact hs.hblk
    rcases hkx _ (hB.map j hj) with h | ⟨-, h⟩
    · exact h
    · exact absurd (inRange_add hB.nw hj) (h i h1 h2 x hx)
  · rcases hX a h with h | h | ⟨h, -⟩ | ⟨h, -⟩
    · exact .inr (.inr (.inr (none_back hkm h)))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

end

/-! ## The query's blocks -/

section
variable [XHostV] [AllocModel]

/-- Query `i`'s blocks: allocated since the entry, live, nonempty, apart from each other and from the slots done. -/
structure FB (m : MachineData) (i : Nat) (bl : List (BitVec 64 × Nat)) (d : DataMem) : Prop where
  blk : ∀ x ∈ bl, Blk m d x.1 x.2
  pos : ∀ x ∈ bl, 0 < x.2
  pw : bl.Pairwise fun x y => Apart x.1 x.2 y.1 y.2
  sap : ∀ i', sOf m ≤ i' → i' < i → ∀ x ∈ bk m d i', ∀ y ∈ bl, Apart x.1 x.2 y.1 y.2

/-- A byte of a query's block is a byte allocated since the entry outside the slots' blocks. -/
theorem FB.wr {m : MachineData} {i : Nat} {bl : List (BitVec 64 × Nat)} {d : DataMem} (h : FB m i bl d)
    (hd : Done m d i) {y : BitVec 64 × Nat} (hy : y ∈ bl) {a : BitVec 64} (ha : InRange y.1 y.2 a) :
    Wr m d i a := by
  refine .inr (.inr (.inr ⟨blk_none (h.blk y hy) ha, fun i' h1 h2 x hx hx' => ?_⟩))
  have hs := hd.slot i' h1 h2
  have hB : Blk m d x.1 x.2 := by
    simp only [bk, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hs.lblk
    · exact hs.hblk
  exact not_both (h.sap i' h1 h2 x hx y hy) hB.nw (h.blk y hy).nw hx' ha

/-- **The query's blocks through any step** writing `Wr` that keeps them data memory and their entries. -/
theorem FB.gen {m : MachineData} (hpre : Pre m) {i : Nat} {bl : List (BitVec 64 × Nat)} {d d' : DataMem}
    (h : FB m i bl d) (hi : i ≤ eOf m) (hkm : Kept m.dmem d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ a, X a → Wr m d i a) (hmap : ∀ x ∈ bl, Mapped d' x.1 x.2)
    (hl : ∀ x ∈ bl, live d' x.1 = live d x.1) : FB m i bl d' :=
  ⟨fun x hx => ⟨(h.blk x hx).ne, (h.blk x hx).nw, hmap x hx, (h.blk x hx).rg, (h.blk x hx).fresh,
      (hl x hx).trans (h.blk x hx).lv⟩, h.pos, h.pw, fun i' h1 h2 x hx y hy => by
    rw [bk_gen hpre hf hi (fun a ha hx => out_not hpre hi hkm ha (hX a hx)) h1 h2] at hx
    exact h.sap i' h1 h2 x hx y hy⟩

omit [XHostV] in
/-- A word of a query's block through a step whose writes miss the block. -/
theorem FB.word {m : MachineData} {i : Nat} {bl : List (BitVec 64 × Nat)} {d d' : DataMem} (h : FB m i bl d)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {y : BitVec 64 × Nat} (hy : y ∈ bl)
    (hX : ∀ a, InRange y.1 y.2 a → ¬X a) {o : Nat} (ho : o + 8 ≤ y.2) :
    word d' (y.1 + BitVec.ofNat 64 o) = word d (y.1 + BitVec.ofNat 64 o) :=
  blk_word hf (h.blk y hy).nw hX ho

/-- A callee's writes (bytes that were no data memory, the registry, its window below the call's return slot) miss
the query's blocks. -/
theorem FB.call_not {m : MachineData} (hpre : Pre m) {i : Nat} {bl : List (BitVec 64 × Nat)} {d : DataMem}
    (h : FB m i bl d) {y : BitVec 64 × Nat} (hy : y ∈ bl) {a : BitVec 64} (ha : InRange y.1 y.2 a) :
    ¬(d.get? a = none ∨ InRange base size a ∨ InRange (Wn m) (stack + 296) a) := by
  have hB := h.blk y hy
  rintro (h | h | h)
  · have := mapped_at hB.map ha
    rw [h] at this
    exact absurd this (by decide)
  · exact not_both hB.rg hB.nw base_nw ha h
  · have := win_some hpre (by omega) h
    rw [blk_none hB ha] at this
    exact absurd this (by decide)

omit [XHostV] in
/-- A callee's writes as `Wr`. -/
theorem wr_call {m : MachineData} {d : DataMem} {b : Nat} {a : BitVec 64}
    (h : d.get? a = none ∨ InRange base size a ∨ InRange (Wn m) (stack + 296) a) (hfw : NotFw m a) :
    Wr m d b a := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨win_wide (by omega) h, hfw⟩))

/-- A byte of the window below the call's return slot misses the closure's fields. -/
theorem notFw_call {m : MachineData} (hpre : Pre m) {a : BitVec 64} (h : InRange (Wn m) (stack + 296) a) :
    NotFw m a := by
  intro p hp j hj he
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hpl := fw_le p hp
  have hw := hpre.stk.wNw
  rw [show W 664 m = Wn m from rfl] at hw
  unfold NoWrap at hw
  have e2 : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (B m).toNat + (p.1 + j) := by
    rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega_only [g0, g2, g3, hpl.2, hj])]
  rw [he, inRange_iff (show (Wn m).toNat + (stack + 296) ≤ 2 ^ 64 by omega_only [hw]), e2, g1, g2] at h
  omega_only [h, g0, hpl.1]

/-- **A callee's writes** as `Wr`, the closure's fields missed. -/
theorem wr_callee {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {b : Nat}
    {a : BitVec 64} (h : d.get? a = none ∨ InRange base size a ∨ InRange (Wn m) (stack + 296) a) : Wr m d b a := by
  refine wr_call h ?_
  rcases h with h | h | h
  · intro p hp j hj he
    exact absurd h (by
      rw [he]
      have := (frame_byte hpre hk (o := p.1) (j := j) (by have := fw_le p hp; omega)).2.1
      intro h0
      rw [h0] at this
      exact absurd this (by decide))
  · intro p hp j hj he
    rw [he] at h
    exact (frame_byte hpre (Kept.refl _) (o := p.1) (j := j) (by have := fw_le p hp; omega)).2.2 h
  · exact notFw_call hpre h

end

end

end X86.Pilot.NC37Model
