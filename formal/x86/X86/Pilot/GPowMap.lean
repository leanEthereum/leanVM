module

public import X86.Pilot.GetOrInsertNz

/-!
# `cpu::hints::GPow`'s maps: a `WordMap` as a state, `get_or_insert` on it

A map's header at `h` (`Vec { cap, ptr, n }`, then `len`), its state `St` (table, size, length) and `MapIs` (the map
in memory is a state, slots past the size aside), `MapOk` (what `get_or_insert` asks of a map, the stack aside),
`stepM` (`get_or_insert` on a state). `MapOk.pre` gives `get_or_insert`'s precondition, `MapOk.post` the map after
it, `MapIs.step` the state after it from any state the map was.
-/

namespace X86.Pilot.GPowX

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GetOrInsert X86.Pilot.RustAllocKit

@[expose] public section

/-- A map's state: its table, its size, its length. -/
abbrev St := Tbl × Nat × Nat

def mP (d : DataMem) (h : BitVec 64) : BitVec 64 := word d (h + BitVec.ofNat 64 8)
def mN (d : DataMem) (h : BitVec 64) : Nat := (word d (h + BitVec.ofNat 64 16)).toNat
def mL (d : DataMem) (h : BitVec 64) : Nat := (word d (h + BitVec.ofNat 64 24)).toNat

/-- The map at `h`. -/
def stOf (d : DataMem) (h : BitVec 64) : St := (view d (mP d h), mN d h, mL d h)

/-- The map at `h` is `s`: its size, its length, its first `n` slots. -/
def MapIs (d : DataMem) (h : BitVec 64) (s : St) : Prop :=
  mN d h = s.2.1 ∧ mL d h = s.2.2 ∧ ∀ j < s.2.1, view d (mP d h) j = s.1 j

/-- `get_or_insert(key, v)` on a state. -/
def stepM (s : St) (key v : BitVec 64) : St :=
  (tblOut s.1 s.2.1 s.2.2 key v, n1 s.2.1 s.2.2, lenOut s.1 s.2.1 s.2.2 key)

/-! ## The model -/

theorem rehashT_congr {t u : Tbl} {sz i : Nat} (h : ∀ j < i, u j = t j) : rehashT u sz i = rehashT t sz i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [rehashT, rehashT, h i (by omega), ih fun j hj => h j (by omega)]

/-- The step reads a table only below its size. -/
theorem step_congr {t u : Tbl} {n len : Nat} (hp : n ≠ 0 → n = 2 ^ n.log2) (hl : n < 2 ^ 64)
    (h : ∀ j < n, u j = t j) (key v : BitVec 64) :
    lenOut u n len key = lenOut t n len key ∧ ∀ j < n1 n len, tblOut u n len key v j = tblOut t n len key v j := by
  by_cases hg : grows n len
  · have e : tbl1 u n len = tbl1 t n len := by
      unfold tbl1
      simp only [hg, ↓reduceIte]
      exact rehashT_congr h
    have ej : j1 u n len key = j1 t n len key := by unfold j1; rw [e]
    unfold lenOut tblOut
    rw [e, ej]
    exact ⟨rfl, fun _ _ => rfl⟩
  · have hn : n ≠ 0 := by unfold grows at hg; omega
    have e1 : ∀ j < n, tbl1 u n len j = tbl1 t n len j := by
      unfold tbl1
      simp only [hg, ↓reduceIte]
      exact h
    have hn1 : n1 n len = n := by unfold n1; simp only [hg, ↓reduceIte]
    have ej : j1 u n len key = j1 t n len key := by
      unfold j1
      rw [hn1]
      exact slotT_congr (hp hn) (by omega) hl e1
    have hjl : j1 t n len key < n := by
      unfold j1
      rw [hn1]
      exact slotT_lt (hp hn) (by omega) hl
    have e2 : tbl1 u n len (j1 t n len key) = tbl1 t n len (j1 t n len key) := e1 _ hjl
    rw [hn1]
    unfold lenOut tblOut
    rw [ej, e2]
    refine ⟨rfl, fun j hj => ?_⟩
    cases tbl1 t n len (j1 t n len key) with
    | some _ => exact e1 j hj
    | none =>
      dsimp only
      unfold setT
      split
      · rfl
      · exact e1 j hj

theorem lenOut_le (t : Tbl) (n len : Nat) (key : BitVec 64) : lenOut t n len key ≤ len + 1 := by
  unfold lenOut
  cases tbl1 t n len (j1 t n len key) with
  | some _ => exact Nat.le_succ _
  | none => exact Nat.le_refl _

/-- The full slots after the step, at most its length. -/
theorem cnt_out {t : Tbl} {n len : Nat} (key v : BitVec 64) (hc : cntT t n ≤ len) :
    cntT (tblOut t n len key v) (n1 n len) ≤ lenOut t n len key := by
  have h1 : cntT (tbl1 t n len) (n1 n len) ≤ len := by
    unfold tbl1 n1
    by_cases hg : grows n len
    · simp only [hg, ↓reduceIte]
      exact Nat.le_trans (cntT_rehash t _ n) hc
    · simp only [hg, ↓reduceIte]
      exact hc
  unfold tblOut lenOut
  cases tbl1 t n len (j1 t n len key) with
  | some _ => exact h1
  | none => exact Nat.le_trans (cntT_set_le (tbl1 t n len) _ _ (n1 n len)) (Nat.succ_le_succ h1)

theorem n1_le {n len : Nat} (hn : n ≤ 2 ^ 40) (hl : len < 2 ^ 37) : n1 n len ≤ 2 ^ 40 := by
  unfold n1
  by_cases hg : grows n len
  · simp only [hg, ↓reduceIte]
    unfold grows at hg
    unfold newSize
    omega
  · simp only [hg, ↓reduceIte]
    exact hn

/-! ## Memory -/

/-- A block that is not data memory is apart from one that is. -/
theorem apart_none {d : DataMem} {a b : BitVec 64} {n k : Nat} (hm : Mapped d a n) (ha : NoWrap a n)
    (hn : 0 < n) (hk : 0 < k) (hf : ∀ i < k, d.get? (b + BitVec.ofNat 64 i) = none) : Apart b k a n := by
  unfold Apart
  unfold NoWrap at ha
  have := a.isLt
  have := b.isLt
  rcases Nat.lt_or_ge (b.toNat + k) (a.toNat + 1) with h | h
  · exact .inl (by omega)
  rcases Nat.lt_or_ge (a.toNat + n) (b.toNat + 1) with h' | h'
  · exact .inr (by omega)
  exfalso
  rcases Nat.lt_or_ge a.toNat b.toNat with h2 | h2
  · have e : a + BitVec.ofNat 64 (b.toNat - a.toNat) = b + BitVec.ofNat 64 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    have h1 := hm (b.toNat - a.toNat) (by omega)
    rw [e, hf 0 hk] at h1
    exact absurd h1 (by simp)
  · have e : b + BitVec.ofNat 64 (a.toNat - b.toNat) = a + BitVec.ofNat 64 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    have h1 := hm 0 (by omega)
    rw [← e, hf _ (by omega)] at h1
    exact absurd h1 (by simp)

/-- **The state after `get_or_insert`** from any state the map was before. -/
theorem MapIs.step {d d' : DataMem} {h : BitVec 64} {s : St} (hs : MapIs d h s)
    (hp : s.2.1 ≠ 0 → s.2.1 = 2 ^ s.2.1.log2) (hl : s.2.1 < 2 ^ 64) {key v : BitVec 64}
    (h' : MapIs d' h (stepM (stOf d h) key v)) : MapIs d' h (stepM s key v) := by
  obtain ⟨h1, h2, h3⟩ := hs
  obtain ⟨e1, e2, e3⟩ := h'
  obtain ⟨c1, c2⟩ := step_congr (len := s.2.2) hp hl h3 key v
  unfold stepM stOf at e1 e2 e3
  dsimp only at e1 e2 e3
  rw [h1, h2] at e1 e2 e3
  exact ⟨e1, e2.trans c1, fun j hj => (e3 j hj).trans (c2 j hj)⟩

/-- A map that is as another was, and that one a state, is that state. -/
theorem MapIs.of_st {d d' : DataMem} {h : BitVec 64} {s : St} (h1 : MapIs d' h (stOf d h)) (h2 : MapIs d h s) :
    MapIs d' h s := by
  obtain ⟨e1, e2, e3⟩ := h1
  obtain ⟨f1, f2, f3⟩ := h2
  refine ⟨e1.trans f1, e2.trans f2, fun j hj => ?_⟩
  have hj' : j < mN d h := by rw [f1]; exact hj
  exact (e3 j hj').trans (f3 j hj)

section
variable [AllocModel]

/-- A map as `get_or_insert` needs it, the stack aside: the header data memory, not wrapping, apart from the
registry; `cap = n`, a power of two or 0, at most `2^40`; `len < 2^38` and at least the full slots; a nonempty
table data memory, not wrapping, apart from the registry and the header, live, its tags 0 or 1, nonnull. -/
structure MapOk (d : DataMem) (h : BitVec 64) : Prop where
  hMap : Mapped d h 32
  hNw : NoWrap h 32
  hG : Apart h 32 base size
  cap : word d h = word d (h + BitVec.ofNat 64 16)
  pow : mN d h ≠ 0 → mN d h = 2 ^ (mN d h).log2
  big : mN d h ≤ 2 ^ 40
  lenB : mL d h < 2 ^ 38
  cnt : cntT (view d (mP d h)) (mN d h) ≤ mL d h
  tbl : mN d h ≠ 0 → Mapped d (mP d h) (24 * mN d h) ∧ NoWrap (mP d h) (24 * mN d h) ∧
    Apart (mP d h) (24 * mN d h) base size ∧ Apart (mP d h) (24 * mN d h) h 32 ∧
    live d (mP d h) = some (24 * mN d h) ∧ TagsOk d (mP d h) (mN d h) ∧ mP d h ≠ 0

omit [AllocModel] in
/-- A word of a range lies in it. -/
theorem in_word {a : BitVec 64} {n o i : Nat} (ha : NoWrap a n) (ho : o + 8 ≤ n) (hi : i < 8) :
    InRange a n (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_add ha (by omega)

/-- **A map kept** by a change that misses its header and its table, its table's registry entry kept. -/
theorem MapOk.keep {d d' : DataMem} {h : BitVec 64} (hk : MapOk d h) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X)
    (hX : ∀ q, X q → ¬InRange h 32 q ∧ (mN d h ≠ 0 → ¬InRange (mP d h) (24 * mN d h) q))
    (hlv : mN d h ≠ 0 → live d' (mP d h) = live d (mP d h)) :
    MapOk d' h ∧ MapIs d' h (stOf d h) ∧ mP d' h = mP d h := by
  have hw : ∀ o, o + 8 ≤ 32 → word d' (h + BitVec.ofNat 64 o) = word d (h + BitVec.ofNat 64 o) := fun o ho =>
    hf.word fun i hi hx => (hX _ hx).1 (in_word hk.hNw ho hi)
  have h0 : word d' h = word d h := by
    have e := hw 0 (by decide)
    rwa [BitVec.add_zero] at e
  have hP : mP d' h = mP d h := hw 8 (by decide)
  have hN : mN d' h = mN d h := by unfold mN; rw [hw 16 (by decide)]
  have hL : mL d' h = mL d h := by unfold mL; rw [hw 24 (by decide)]
  have hv : ∀ j < mN d h, view d' (mP d h) j = view d (mP d h) j := fun j hj => by
    have hn : mN d h ≠ 0 := by omega
    obtain ⟨-, hnw, -⟩ := hk.tbl hn
    exact view_congr hf fun b hb hx => (hX _ hx).2 hn (inRange_add hnw (by omega))
  have ht : ∀ j < mN d h, tagAt d' (mP d h) j = tagAt d (mP d h) j := fun j hj => by
    have hn : mN d h ≠ 0 := by omega
    obtain ⟨-, hnw, -⟩ := hk.tbl hn
    exact tag_congr hf fun b hb hx => (hX _ hx).2 hn (inRange_add hnw (by omega))
  refine ⟨⟨fun i hi => by
      rw [hf _ fun hx => (hX _ hx).1 (inRange_add hk.hNw hi)]; exact hk.hMap i hi, hk.hNw, hk.hG,
    by rw [h0, hw 16 (by decide)]; exact hk.cap,
    fun hn => by rw [hN] at hn ⊢; exact hk.pow hn, by rw [hN]; exact hk.big, by rw [hL]; exact hk.lenB,
    by rw [hN, hL, hP, cntT_congr hv]; exact hk.cnt, fun hn => ?_⟩, ⟨hN, hL, fun j hj => by rw [hP]; exact hv j hj⟩,
    hP⟩
  rw [hN] at hn
  rw [hN, hP]
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hk.tbl hn
  refine ⟨fun i hi => ?_, t2, t3, t4, (hlv hn).trans t5, fun j hj => by rw [ht j hj]; exact t6 j hj, t7⟩
  rw [hf _ fun hx => (hX _ hx).2 hn (inRange_add t2 hi)]
  exact t1 i hi

/-- **`get_or_insert`'s precondition** from the map's, the stack's and the window's apartness. -/
theorem MapOk.pre {m : MachineData} (hk : MapOk m.dmem (selfOf m))
    (hW : Apart (selfOf m) 32 (WR 160 m) (stack + 200))
    (htW : mN m.dmem (selfOf m) ≠ 0 →
      Apart (mP m.dmem (selfOf m)) (24 * mN m.dmem (selfOf m)) (WR 160 m) (stack + 200))
    (stk : RStk 160 m) (al : (rspOf m).toNat % 16 = 8) : Pre m where
  stk := stk
  al := al
  hMap := hk.hMap
  hNw := hk.hNw
  hW := hW
  hG := hk.hG
  cap := hk.cap
  pow := hk.pow
  big := by
    have h := hk.big
    have e : nOf m = mN m.dmem (selfOf m) := rfl
    unfold magic
    omega
  lenB := by
    have h := hk.lenB
    have e : lenOf m = mL m.dmem (selfOf m) := rfl
    omega
  cnt := hk.cnt
  tbl := fun hn => by
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hk.tbl hn
    exact ⟨t1, t2, htW hn, t3, t4, t5, t6, t7⟩

/-- The header misses the old table. -/
theorem hdr_out {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < 32) :
    ¬InRange (ptrW m) (24 * nOf m) (selfOf m + BitVec.ofNat 64 i) := by
  by_cases hn : nOf m = 0
  · rw [hn]
    unfold InRange
    omega
  · have T := hpre.tbl hn
    exact not_inRange_of_apart T.th.symm hpre.hNw T.nw hi

/-- **The map after `get_or_insert`**: `MapOk`, the state the step of its state. -/
theorem MapOk.post {m m' : MachineData} (hpre : Pre m) (hq : PostNz m m') (hk : MapOk m.dmem (selfOf m))
    (hl : mL m.dmem (selfOf m) < 2 ^ 37) :
    MapOk m'.dmem (selfOf m) ∧ MapIs m'.dmem (selfOf m) (stepM (stOf m.dmem (selfOf m)) (keyOf m) (valOf m)) := by
  obtain ⟨⟨h0, h16, h24, -, htags, htbl, hmap, hnw, hblk, -, hsv⟩, hnz⟩ := hq
  obtain ⟨n2, npow, n63, -⟩ := nnOf_ok hpre
  have hLo := lenOut_le (tOf m) (nOf m) (lenOf m) (keyOf m)
  have hN : mN m'.dmem (selfOf m) = nnOf m := by
    unfold mN
    rw [h16, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hL : mL m'.dmem (selfOf m) = lenOut (tOf m) (nOf m) (lenOf m) (keyOf m) := by
    unfold mL
    rw [h24, BitVec.toNat_ofNat]
    have e : lenOf m = mL m.dmem (selfOf m) := rfl
    exact Nat.mod_eq_of_lt (by omega)
  have hlB : lenOut (tOf m) (nOf m) (lenOf m) (keyOf m) < 2 ^ 38 := by
    have e : lenOf m = mL m.dmem (selfOf m) := rfl
    omega
  have hP : mP m'.dmem (selfOf m) = qOut m m' := rfl
  have hn1 : nnOf m = n1 (nOf m) (lenOf m) := rfl
  refine ⟨⟨fun i hi => hsv.2.1 _ (hdr_out hpre hi) (hk.hMap i hi), hk.hNw, hk.hG, h0.trans h16.symm,
    fun _ => by rw [hN]; exact npow, by rw [hN, hn1]; exact n1_le hk.big hl, by rw [hL]; exact hlB, ?_,
    fun _ => ?_⟩, hN, hL, fun j hj => by rw [hP]; exact htbl j hj⟩
  · rw [hN, hL, hP, cntT_congr htbl]
    exact cnt_out (keyOf m) (valOf m) hk.cnt
  · rw [hN, hP]
    by_cases hg : grOf m
    · obtain ⟨hF, hlv, -, -⟩ := hblk.1 hg
      exact ⟨hmap, hnw, hF.2.2.2, apart_none hk.hMap hk.hNw (by omega) (by omega) hF.2.1, hlv, htags, hnz⟩
    · obtain ⟨hQ, hlv⟩ := hblk.2 hg
      have hn : nOf m ≠ 0 := by unfold grOf grows at hg; omega
      have e : nnOf m = nOf m := by
        have hg' : ¬grows (nOf m) (lenOf m) := hg
        rw [hn1]; unfold n1; simp only [hg', ↓reduceIte]
      obtain ⟨-, -, t3, t4, t5, -, -⟩ := hk.tbl hn
      refine ⟨hmap, hnw, ?_, ?_, ?_, htags, hnz⟩
      · rw [hQ, e]
        exact t3
      · rw [hQ, e]
        exact t4
      · rw [hQ, e, hlv]
        exact t5

/-- A block data memory before `get_or_insert`, apart from the old table, is apart from the new one. -/
theorem post_apart {m m' : MachineData} (hpre : Pre m) (hq : Post m m') {a : BitVec 64} {k : Nat}
    (hm : Mapped m.dmem a k) (ha : NoWrap a k) (hk : 0 < k) (hA : nOf m ≠ 0 → Apart (ptrW m) (24 * nOf m) a k) :
    Apart (qOut m m') (24 * nnOf m) a k := by
  obtain ⟨-, -, -, -, -, -, -, hnw, hblk, -, -⟩ := hq
  obtain ⟨n2, -, -, -⟩ := nnOf_ok hpre
  by_cases hg : grOf m
  · exact apart_none hm ha hk (by omega) (hblk.1 hg).1.2.1
  · obtain ⟨hQ, -⟩ := hblk.2 hg
    have hn : nOf m ≠ 0 := by unfold grOf grows at hg; omega
    have e : nnOf m = nOf m := by
      have hg' : ¬grows (nOf m) (lenOf m) := hg
      unfold nnOf n1; simp only [hg', ↓reduceIte]
    rw [hQ, e]
    exact hA hn

end

end

end X86.Pilot.GPowX
