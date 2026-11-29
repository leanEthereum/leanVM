module

public import X86.Pilot.PushKit

/-!
# The executor's memory pages (`cpu::execute::Mem`)

`Mem` (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`) at `M`: `pages: Vec<Vec<Cell>>`, its header at `M`,
`used` at `M + 128`. A page is 65536 cells of 24 bytes (`Cell`: the word, the access count at 16, the state at 20),
its block 1572864 bytes. `PagesAt` is what `Mem::grow` keeps: every page full (capacity and length 65536), owned,
apart from the others, the array and the struct. `UsedOk`: `used` within the pages. `Grown d d' M`: the pages of `d`
again in `d'` with their bytes, the new pages zero and fresh, the array maybe moved.

`formal/`'s executor (`Statement/Prover/Execute.lean`) models the memory as one array of cells, without pages: these
are the binary's layout, below that model.
-/

namespace X86.Pilot.ExecPages

open X86 X86.Alloc X86.AllocModel X86.Pilot.PushKit

@[expose] public section

/-- Page `j`'s block. -/
def pptr (d : DataMem) (M : BitVec 64) (j : Nat) : BitVec 64 := word d (ptrAt d M + BitVec.ofNat 64 (24 * j + 8))
/-- `used`. -/
def usedAt (d : DataMem) (M : BitVec 64) : Nat := (word d (M + BitVec.ofNat 64 128)).toNat
/-- Cell `c`'s address. -/
def cellAddr (d : DataMem) (M : BitVec 64) (c : Nat) : BitVec 64 :=
  pptr d M (c / 65536) + BitVec.ofNat 64 (24 * (c % 65536))

theorem inRange_eq {a q : BitVec 64} {n : Nat} (h : InRange a n q) :
    (q - a).toNat < n ∧ a + BitVec.ofNat 64 (q - a).toNat = q := by
  refine ⟨h, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [BitVec.add_comm]
  exact BitVec.sub_add_cancel ..

variable [AllocModel]

/-- **The pages at `M`**. -/
structure PagesAt (d : DataMem) (M : BitVec 64) : Prop where
  vec : VecAt d M 24
  cap : capAt d M ≤ 2 ^ 20
  len : lenAt d M ≤ 65536
  desc : ∀ j < lenAt d M, word d (ptrAt d M + BitVec.ofNat 64 (24 * j)) = BitVec.ofNat 64 65536 ∧
    word d (ptrAt d M + BitVec.ofNat 64 (24 * j + 16)) = BitVec.ofNat 64 65536
  own : ∀ j < lenAt d M, pptr d M j ≠ 0 ∧ live d (pptr d M j) = some 1572864 ∧ Mapped d (pptr d M j) 1572864 ∧
    NoWrap (pptr d M j) 1572864 ∧ Apart (pptr d M j) 1572864 base size ∧ Apart (pptr d M j) 1572864 M 144 ∧
    Apart (pptr d M j) 1572864 (ptrAt d M) (capAt d M * 24)
  pp : ∀ i j, i < lenAt d M → j < lenAt d M → i ≠ j → Apart (pptr d M i) 1572864 (pptr d M j) 1572864
  am : capAt d M ≠ 0 → Apart (ptrAt d M) (capAt d M * 24) M 144

/-- `used` within the pages. -/
def UsedOk (d : DataMem) (M : BitVec 64) : Prop := usedAt d M ≤ 65536 * lenAt d M

/-- Inside the array's block of `d`. -/
def InArr (d : DataMem) (M : BitVec 64) : BitVec 64 → Prop := InRange (ptrAt d M) (blkAt d M 24)

/-- **Grown**: `d'`'s pages are `d`'s, their bytes kept, then new pages, zero, whose bytes outside the old array were
not data memory; the array's bytes outside the old one were not data memory; data memory outside the old array kept;
every live block outside it still live. -/
structure Grown (d d' : DataMem) (M : BitVec 64) : Prop where
  pages : PagesAt d' M
  le : lenAt d M ≤ lenAt d' M
  ptr : ∀ j < lenAt d M, pptr d' M j = pptr d M j
  bytes : ∀ j < lenAt d M, ∀ i < 1572864,
    d'.get? (pptr d M j + BitVec.ofNat 64 i) = d.get? (pptr d M j + BitVec.ofNat 64 i)
  zero : ∀ j, lenAt d M ≤ j → j < lenAt d' M → ∀ i < 1572864, d'.get? (pptr d' M j + BitVec.ofNat 64 i) = some 0
  fresh : ∀ j, lenAt d M ≤ j → j < lenAt d' M → ∀ i < 1572864, ¬InArr d M (pptr d' M j + BitVec.ofNat 64 i) →
    d.get? (pptr d' M j + BitVec.ofNat 64 i) = none
  arr : ∀ i < blkAt d' M 24, ¬InArr d M (ptrAt d' M + BitVec.ofNat 64 i) →
    d.get? (ptrAt d' M + BitVec.ofNat 64 i) = none
  kept : KeptOut d d' (InArr d M)
  live : ∀ q n, 0 < n → live d q = some n → Mapped d q n → (∀ i < n, ¬InArr d M (q + BitVec.ofNat 64 i)) →
    live d' q = some n

/-- Data memory outside the first array is outside the second. -/
theorem Grown.out {d d' : DataMem} {M : BitVec 64} (h : Grown d d' M) {q : BitVec 64} (hs : (d.get? q).isSome)
    (h0 : ¬InArr d M q) : ¬InArr d' M q := by
  intro h1
  obtain ⟨hi, hq⟩ := inRange_eq h1
  have := h.arr _ hi (by rw [hq]; exact h0)
  rw [hq] at this
  rw [this] at hs
  exact absurd hs (by decide)

theorem Grown.trans {d0 d1 d2 : DataMem} {M : BitVec 64} (h1 : Grown d0 d1 M) (h2 : Grown d1 d2 M) :
    Grown d0 d2 M where
  pages := h2.pages
  le := Nat.le_trans h1.le h2.le
  ptr j hj := (h2.ptr j (Nat.lt_of_lt_of_le hj h1.le)).trans (h1.ptr j hj)
  bytes j hj i hi := by
    rw [← h1.ptr j hj, h2.bytes j (Nat.lt_of_lt_of_le hj h1.le) i hi, h1.ptr j hj]
    exact h1.bytes j hj i hi
  zero j hl hj i hi := by
    rcases Nat.lt_or_ge j (lenAt d1 M) with h | h
    · rw [h2.ptr j h, h2.bytes j h i hi]
      exact h1.zero j hl h i hi
    · exact h2.zero j h hj i hi
  fresh j hl hj i hi hn := by
    rcases Nat.lt_or_ge j (lenAt d1 M) with h | h
    · rw [h2.ptr j h] at hn ⊢
      exact h1.fresh j hl h i hi hn
    · rcases hq : d0.get? (pptr d2 M j + BitVec.ofNat 64 i) with _ | x
      · rfl
      · have hs : (d0.get? (pptr d2 M j + BitVec.ofNat 64 i)).isSome := by rw [hq]; rfl
        have e := h2.fresh j h hj i hi (h1.out hs hn)
        have := h1.kept _ hn hs
        rw [e] at this
        exact absurd this (by decide)
  arr i hi hn := by
    by_cases h : InArr d1 M (ptrAt d2 M + BitVec.ofNat 64 i)
    · obtain ⟨hi', hq⟩ := inRange_eq h
      rw [← hq] at hn ⊢
      exact h1.arr _ hi' hn
    · rcases hq : d0.get? (ptrAt d2 M + BitVec.ofNat 64 i) with _ | x
      · rfl
      · have hs : (d0.get? (ptrAt d2 M + BitVec.ofNat 64 i)).isSome := by rw [hq]; rfl
        have e := h2.arr i hi h
        have := h1.kept _ hn hs
        rw [e] at this
        exact absurd this (by decide)
  kept q hq hs := h2.kept q (h1.out hs hq) (h1.kept q hq hs)
  live q n hn hl hm hout :=
    h2.live q n hn (h1.live q n hn hl hm hout) (fun i hi => h1.kept _ (hout i hi) (hm i hi))
      fun i hi => h1.out (hm i hi) (hout i hi)

/-- What a change outside the pages, the array and the struct keeps. -/
structure Outside (d : DataMem) (M : BitVec 64) (X : BitVec 64 → Prop) : Prop where
  m : ∀ i < 24, ¬X (M + BitVec.ofNat 64 i)
  a : ∀ i < blkAt d M 24, ¬X (ptrAt d M + BitVec.ofNat 64 i)
  p : ∀ j < lenAt d M, ∀ i < 1572864, ¬X (pptr d M j + BitVec.ofNat 64 i)

omit [AllocModel] in
theorem blk_eq {d : DataMem} {M : BitVec 64} (hc : capAt d M ≠ 0) : blkAt d M 24 = capAt d M * 24 := by
  unfold blkAt; simp [hc]

/-- **The pages through a change** outside them, the registry kept. -/
theorem PagesAt.keep {d d' : DataMem} {M : BitVec 64} {X : BitVec 64 → Prop} (h : PagesAt d M)
    (hs : SameOutside d d' X) (hX : Outside d M X) (hl : ∀ q, live d' q = live d q) (hk : Kept d d') :
    PagesAt d' M ∧ word d' M = word d M ∧ ptrAt d' M = ptrAt d M ∧ lenAt d' M = lenAt d M ∧
      ∀ j < lenAt d M, pptr d' M j = pptr d M j := by
  have hw : ∀ o, o + 8 ≤ 24 → word d' (M + BitVec.ofNat 64 o) = word d (M + BitVec.ofNat 64 o) := fun o ho =>
    hs.word fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hX.m _ (by omega)
  have h0 : word d' M = word d M := by
    have := hw 0 (by decide)
    simpa only [BitVec.add_zero] using this
  have hp : ptrAt d' M = ptrAt d M := hw 8 (by decide)
  have hlen : lenAt d' M = lenAt d M := by unfold lenAt; rw [hw 16 (by decide)]
  have hcap : capAt d' M = capAt d M := by unfold capAt; rw [h0]
  have harr : ∀ o, o + 8 ≤ 24 * lenAt d M → word d' (ptrAt d M + BitVec.ofNat 64 o) =
      word d (ptrAt d M + BitVec.ofNat 64 o) := fun o ho => hs.word fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hle := h.vec.le
    have hc : capAt d M ≠ 0 := by intro hc; rw [hc] at hle; omega
    exact hX.a _ (by rw [blk_eq hc]; omega)
  have hpp : ∀ j < lenAt d M, pptr d' M j = pptr d M j := fun j hj => by
    unfold pptr; rw [hp]; exact harr _ (by omega)
  refine ⟨⟨h.vec.keep h0 hp hlen hl hk, by rw [hcap]; exact h.cap, by rw [hlen]; exact h.len, fun j hj => ?_,
    fun j hj => ?_, fun i j hi hj hne => ?_, fun hc => ?_⟩, h0, hp, hlen, hpp⟩
  · rw [hlen] at hj
    rw [hp, harr _ (by omega), harr _ (by omega)]
    exact h.desc j hj
  · rw [hlen] at hj
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := h.own j hj
    rw [hpp j hj, hl, hp, hcap]
    exact ⟨o1, o2, o3.of_kept hk, o4, o5, o6, o7⟩
  · rw [hlen] at hi hj
    rw [hpp i hi, hpp j hj]
    exact h.pp i j hi hj hne
  · rw [hcap] at hc ⊢
    rw [hp]
    exact h.am hc

theorem lt_blk {d : DataMem} {M : BitVec 64} (h : PagesAt d M) {i : Nat} (hi : i < blkAt d M 24) :
    InArr d M (ptrAt d M + BitVec.ofNat 64 i) := by
  have hc : capAt d M ≠ 0 := by intro hc; unfold blkAt at hi; simp [hc] at hi
  have := h.vec.capOk
  rw [blk_eq hc] at hi
  unfold InArr InRange
  rw [blk_eq hc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

/-- **Grown, nothing added**: a change outside the pages, the array and the header, data memory and the registry
kept. -/
theorem Grown.of_keep {d d' : DataMem} {M : BitVec 64} {X : BitVec 64 → Prop} (h : PagesAt d M)
    (hs : SameOutside d d' X) (hX : Outside d M X) (hl : ∀ q, AllocModel.live d' q = AllocModel.live d q)
    (hk : Kept d d') :
    Grown d d' M := by
  obtain ⟨h', h0, hp, hlen, hpp⟩ := h.keep hs hX hl hk
  have hblk : blkAt d' M 24 = blkAt d M 24 := by unfold blkAt capAt; rw [h0]
  refine ⟨h', Nat.le_of_eq hlen.symm, fun j hj => hpp j hj, fun j hj i hi => hs _ (hX.p j hj i hi),
    fun j h1 h2 => by omega, fun j h1 h2 => by omega, fun i hi hn => ?_, fun q _ hs' => hk q hs',
    fun q n _ hq _ _ => by rw [hl]; exact hq⟩
  rw [hp] at hn ⊢
  rw [hblk] at hi
  exact absurd (lt_blk h hi) hn

/-- `d'` agrees with `d` on `d`'s data memory outside `X`. -/
def Ext (d d' : DataMem) (X : BitVec 64 → Prop) : Prop := ∀ q, ¬X q → (d.get? q).isSome → d'.get? q = d.get? q

omit [AllocModel] in
theorem Ext.trans {d0 d1 d2 : DataMem} {X Y : BitVec 64 → Prop} (h1 : Ext d0 d1 X) (h2 : Ext d1 d2 Y) :
    Ext d0 d2 fun q => X q ∨ Y q := fun q hq hs => by
  have e := h1 q (fun h => hq (.inl h)) hs
  rw [h2 q (fun h => hq (.inr h)) (by rw [e]; exact hs), e]

omit [AllocModel] in
theorem Ext.mono {d d' : DataMem} {X Y : BitVec 64 → Prop} (h : Ext d d' X)
    (hXY : ∀ q, X q → (d.get? q).isSome → Y q) : Ext d d' Y := fun q hq hs => h q (fun hx => hq (hXY q hx hs)) hs

omit [AllocModel] in
theorem Ext.of_same {d d' : DataMem} {X : BitVec 64 → Prop} (h : SameOutside d d' X) : Ext d d' X :=
  fun q hq _ => h q hq

omit [AllocModel] in
theorem Ext.same {d d' : DataMem} {X : BitVec 64 → Prop} (h : Ext d d' X) :
    SameOutside d d' fun q => X q ∨ d.get? q = none := fun q hq => by
  rcases hs : d.get? q with _ | x
  · exact absurd (.inr hs) hq
  · exact (h q (fun hx => hq (.inl hx)) (by rw [hs]; rfl)).trans hs

end

end X86.Pilot.ExecPages
