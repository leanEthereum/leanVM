module

public import X86.Spec.Word
import all Kraken.Mem

/-!
# Frames: what a piece of code leaves as it was

A function's contract says which bytes it may change (`SameOutside d d' R`: `d'` is `d` outside `R`); a caller
carries the rest across the call. Here: loads read only their bytes (`loadInt_congr`, `word_congr`,
`word128_congr`), so a load outside `R` is unchanged (`SameOutside.loadInt`, `.word`, `.word128`); frames compose
(`SameOutside.trans`) and widen (`.mono`); the bytes of a range apart from another lie outside it
(`not_inRange_of_apart`); mapped bytes stay mapped (`Mapped.of_kept`); and a block's writes lie in its environment's
regions (`Match.sameOutside_regions`), so a block's frame is its regions.
-/

namespace X86

open X86.Sym

@[expose] public section

/-- A load reads only the bytes it loads. -/
theorem loadInt_congr {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    Mem.loadInt d' a n = Mem.loadInt d a n := by
  unfold Mem.loadInt Mem.loadBytes
  rw [List.map_congr_left fun i hi => h i (List.mem_range.mp hi)]

theorem word_congr {d d' : DataMem} {a : BitVec 64}
    (h : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : word d' a = word d a := by
  unfold word
  rw [loadInt_congr h]

theorem wordN_congr {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : wordN d' a n = wordN d a n := by
  unfold wordN
  rw [loadInt_congr h]

theorem word128_congr {d d' : DataMem} {a : BitVec 64}
    (h : ∀ i < 16, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    word128 d' a = word128 d a := by
  unfold word128
  rw [word_congr (fun i hi => h i (by omega)), word_congr (a := a + _) fun i hi => ?_]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h (8 + i) (by omega)

theorem SameOutside.refl (d : DataMem) (R : BitVec 64 → Prop) : SameOutside d d R := fun _ _ => rfl

theorem SameOutside.of_eq {d d' : DataMem} (h : d' = d) (R : BitVec 64 → Prop) : SameOutside d d' R :=
  fun _ _ => by rw [h]

theorem SameOutside.trans {d₁ d₂ d₃ : DataMem} {R₁ R₂ : BitVec 64 → Prop} (h₁ : SameOutside d₁ d₂ R₁)
    (h₂ : SameOutside d₂ d₃ R₂) : SameOutside d₁ d₃ fun p => R₁ p ∨ R₂ p :=
  fun p hp => (h₂ p fun h => hp (.inr h)).trans (h₁ p fun h => hp (.inl h))

theorem SameOutside.mono {d d' : DataMem} {R R' : BitVec 64 → Prop} (h : SameOutside d d' R)
    (hR : ∀ p, R p → R' p) : SameOutside d d' R' :=
  fun p hp => h p fun h => hp (hR p h)

/-- **A load outside the frame** is as it was. -/
theorem SameOutside.loadInt {d d' : DataMem} {R : BitVec 64 → Prop} (h : SameOutside d d' R) {a : BitVec 64}
    {n : Nat} (ha : ∀ i < n, ¬R (a + BitVec.ofNat 64 i)) : Mem.loadInt d' a n = Mem.loadInt d a n :=
  loadInt_congr fun i hi => h _ (ha i hi)

theorem SameOutside.word {d d' : DataMem} {R : BitVec 64 → Prop} (h : SameOutside d d' R) {a : BitVec 64}
    (ha : ∀ i < 8, ¬R (a + BitVec.ofNat 64 i)) : word d' a = word d a :=
  word_congr fun i hi => h _ (ha i hi)

theorem SameOutside.wordN {d d' : DataMem} {R : BitVec 64 → Prop} (h : SameOutside d d' R) {a : BitVec 64} {n : Nat}
    (ha : ∀ i < n, ¬R (a + BitVec.ofNat 64 i)) : wordN d' a n = wordN d a n :=
  wordN_congr fun i hi => h _ (ha i hi)

theorem SameOutside.word128 {d d' : DataMem} {R : BitVec 64 → Prop} (h : SameOutside d d' R) {a : BitVec 64}
    (ha : ∀ i < 16, ¬R (a + BitVec.ofNat 64 i)) : X86.word128 d' a = X86.word128 d a :=
  word128_congr fun i hi => h _ (ha i hi)

/-- **The bytes of a range apart from another** lie outside it. -/
theorem not_inRange_of_apart {a b : BitVec 64} {n n' i : Nat} (hA : Apart a n b n') (ha : NoWrap a n)
    (hb : NoWrap b n') (hi : i < n) : ¬InRange b n' (a + BitVec.ofNat 64 i) := by
  rw [inRange_iff hb, toNat_add_ofNat _ _ (by unfold NoWrap at ha; omega)]
  unfold Apart at hA
  omega

/-- The bytes of a range, which does not wrap, lie in it. -/
theorem inRange_add {a : BitVec 64} {n i : Nat} (ha : NoWrap a n) (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  rw [inRange_iff ha, toNat_add_ofNat _ _ (by unfold NoWrap at ha; omega)]
  omega

theorem Mapped.of_kept {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n) (hk : Kept d d') :
    Mapped d' a n :=
  fun i hi => hk _ (h i hi)

/-- Part of a mapped range is mapped. -/
theorem Mapped.shift {d : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n) {o n' : Nat} (hle : o + n' ≤ n) :
    Mapped d (a + BitVec.ofNat 64 o) n' := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

/-- Part of a range that does not wrap does not wrap. -/
theorem NoWrap.shift {a : BitVec 64} {n : Nat} (h : NoWrap a n) {o n' : Nat} (hle : o + n' ≤ n) (hpos : 0 < n') :
    NoWrap (a + BitVec.ofNat 64 o) n' := by
  unfold NoWrap at h ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- Ranges apart from each other are apart from each other's parts. -/
theorem Apart.shift {a b : BitVec 64} {n n' : Nat} (h : Apart a n b n') (ha : NoWrap a n) (hb : NoWrap b n')
    {o m o' m' : Nat} (hm : o + m ≤ n) (hm' : o' + m' ≤ n') (hpos : 0 < m) (hpos' : 0 < m') :
    Apart (a + BitVec.ofNat 64 o) m (b + BitVec.ofNat 64 o') m' := by
  unfold Apart NoWrap at *
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- A byte of part of a range is a byte of the range. -/
theorem InRange.widen {a p : BitVec 64} {n o n' : Nat} (h : InRange (a + BitVec.ofNat 64 o) n' p) (hle : o + n' ≤ n)
    (ha : NoWrap a n) (hpos : 0 < n') : InRange a n p := by
  rw [inRange_iff (NoWrap.shift ha hle hpos)] at h
  rw [inRange_iff ha]
  unfold NoWrap at ha
  rw [toNat_add_ofNat _ _ (by omega)] at h
  omega

theorem InRange.mono {a p : BitVec 64} {n n' : Nat} (h : InRange a n p) (hle : n ≤ n') : InRange a n' p :=
  Nat.lt_of_lt_of_le h hle

theorem Mapped.mono {d : DataMem} {a : BitVec 64} {n n' : Nat} (h : Mapped d a n) (hle : n' ≤ n) : Mapped d a n' :=
  fun i hi => h i (by omega)

theorem NoWrap.mono {a : BitVec 64} {n n' : Nat} (h : NoWrap a n) (hle : n' ≤ n) : NoWrap a n' :=
  Nat.le_trans (by omega) h

/-- Equal bytes read as words: `memcpy`'s postcondition at word `o` of the copy. -/
theorem word_of_bytesOf {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (h : bytesOf d' a' n = bytesOf d a n)
    (hm : Mapped d a n) (hm' : Mapped d' a' n) {o : Nat} (ho : o + 8 ≤ n) :
    word d' (a' + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      some ((d.get? (a + BitVec.ofNat 64 (o + i))).getD 0) := fun i hi => by
    rw [← add_ofNat_add]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm (o + i) (by omega))
    rw [hy]
    rfl
  have hget' : ∀ i < 8, d'.get? (a' + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      some ((d.get? (a + BitVec.ofNat 64 (o + i))).getD 0) := fun i hi => by
    rw [← add_ofNat_add]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm' (o + i) (by omega))
    have hb := congrArg (fun l => l[o + i]?) h
    simp only [bytesOf, List.getElem?_map, List.getElem?_range (show o + i < n by omega), Option.map_some, hy,
      Option.getD_some, Option.some.injEq] at hb
    rw [hy, hb]
  unfold word
  rw [loadInt_of_get? _ _ 8 _ hget, loadInt_of_get? _ _ 8 _ hget']

theorem Apart.mono {a b : BitVec 64} {n n' m m' : Nat} (h : Apart a n b n') (hm : m ≤ n) (hm' : m' ≤ n') :
    Apart a m b m' := by
  unfold Apart at *
  omega

/-- `InRange` of an offset base, as an interval of addresses. -/
theorem inRange_add_iff {b p : BitVec 64} {o n : Nat} (h : b.toNat + o + n ≤ 2 ^ 64) :
    InRange (b + BitVec.ofNat 64 o) n p ↔ b.toNat + o ≤ p.toNat ∧ p.toNat < b.toNat + o + n := by
  by_cases hn : n = 0
  · subst hn
    simp [InRange]
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]

theorem Apart.symm {a b : BitVec 64} {n n' : Nat} (h : Apart a n b n') : Apart b n' a n := Or.symm h

theorem Kept.refl (d : DataMem) : Kept d d := fun _ h => h

theorem Kept.trans {d₁ d₂ d₃ : DataMem} (h₁ : Kept d₁ d₂) (h₂ : Kept d₂ d₃) : Kept d₁ d₃ :=
  fun p hp => h₂ p (h₁ p hp)

/-- **Range goals** (`InRange`, `Apart`, and `¬`, `∧`, `∨` of them) over addresses `b + c` of bases `b` whose
ranges do not wrap: as intervals of `toNat`, by `omega`, which reads the bases' bounds and apartness from
hypotheses stated on `toNat` (unfold `NoWrap` and `Apart` first). -/
macro "range_omega" : tactic => `(tactic| (
  simp (disch := omega) only [← add_ofNat_add, inRange_add_iff, inRange_iff, toNat_add_ofNat, Apart, NoWrap] <;>
    omega))

/-- A byte of part of a range apart from another is not in that other range, nor in a part of it. -/
theorem Apart.notIn {a b : BitVec 64} {N n n' : Nat} (h : Apart a N b n') (ha : NoWrap a N) (hb : NoWrap b n')
    {o w j : Nat} (hn : n ≤ N) (hw : o + w ≤ n') (hj : j < w) :
    ¬InRange a n (b + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  unfold Apart NoWrap at *
  range_omega

/-- A range apart from another is apart from its parts. -/
theorem Apart.part {a b : BitVec 64} {n n' : Nat} (h : Apart a n b n') (ha : NoWrap a n) (hb : NoWrap b n')
    {o m : Nat} (hm : o + m ≤ n') (hn : 0 < n) (hp : 0 < m) : Apart a n (b + BitVec.ofNat 64 o) m := by
  have h' := h.shift ha hb (o := 0) (m := n) (o' := o) (m' := m) (by omega) hm hn hp
  rwa [BitVec.add_zero] at h'

/-- The writes of `S` lie in its regions (checked by `decide` on a literal state). -/
def writesIn (S : SState) : Bool :=
  S.mem.all fun w => decide (w.off + w.n ≤ (S.regions[w.r]?.getD 0))

/-- The writes of `S` lie in its regions `rs` (checked by `decide` on a literal state). -/
def writesOnly (S : SState) (rs : List Nat) : Bool :=
  S.mem.all fun w => rs.contains w.r && decide (w.off + w.n ≤ (S.regions[w.r]?.getD 0))

/-- **A block's frame is the regions it writes**. -/
theorem Sym.Match.sameOutside_only [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hwf : env.WF) {rs : List Nat} (h : writesOnly S rs = true) :
    SameOutside env.mem0 m.dmem fun a => ∃ r ∈ rs, ∃ b sz, env.regions[r]? = some (b, sz) ∧ InRange b sz a := by
  refine (hm.sameOutside hwf).mono fun a ⟨w, hw, b, sz, hb, h1, h2⟩ => ?_
  have hw' := (List.all_eq_true.mp h) w hw
  simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hw'
  obtain ⟨hr, hle⟩ := hw'
  cases hs : S.regions[w.r]? with
  | none => rw [hs] at hle; simp at hle; omega
  | some sz' =>
    rw [hs, Option.getD_some] at hle
    obtain ⟨b', hb'⟩ := hm.regions w.r sz' hs
    rw [hb] at hb'
    cases hb'
    exact ⟨w.r, hr, b, sz, hb, (inRange_iff (hwf.noWrap _ _ _ hb)).mpr ⟨by omega, by omega⟩⟩

/-- **The frame of a block that writes one region**: that region. -/
theorem Sym.Match.sameOutside_one [Labels] {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hm : Match (Env.ofMachine m R vars ret) S d)
    (hwf : (Env.ofMachine m R vars ret).WF) {r : Nat} (h : writesOnly S [r] = true) {b : BitVec 64} {sz : Nat}
    (hr : R[r]? = some (b, sz)) : SameOutside m.dmem d.dmem (InRange b sz) :=
  (hm.sameOutside_only hwf h).mono fun a ⟨r', hr', b', sz', hb, hin⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    subst hr'
    rw [Env.ofMachine_regions, hr, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hin

/-- **A block's frame is its environment's regions**, where its writes lie in its regions. -/
theorem Sym.Match.sameOutside_regions [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hwf : env.WF) (h : writesIn S = true) :
    SameOutside env.mem0 m.dmem fun a => ∃ e ∈ env.regions, InRange e.1 e.2 a := by
  refine (hm.sameOutside hwf).mono fun a ⟨w, hw, b, sz, hb, h1, h2⟩ => ?_
  have hle := of_decide_eq_true ((List.all_eq_true.mp h) w hw)
  cases hs : S.regions[w.r]? with
  | none => rw [hs] at hle; simp at hle; omega
  | some sz' =>
    rw [hs, Option.getD_some] at hle
    obtain ⟨b', hb'⟩ := hm.regions w.r sz' hs
    rw [hb] at hb'
    cases hb'
    exact ⟨(b, sz), List.mem_of_getElem? hb, (inRange_iff (hwf.noWrap _ _ _ hb)).mpr ⟨by omega, by omega⟩⟩

end

end X86
