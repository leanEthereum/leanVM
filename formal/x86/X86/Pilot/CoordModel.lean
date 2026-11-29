module

public import X86.Pilot.XmulXAt

/-!
# `tables::C`, `leaf::Coord`: the models and their decoders

`C` (`crates/stable_prover/lean_vm_core/src/tables.rs`) is a table's coordinate in a static declaration, `Coord`
(`leaf.rs`) a bus tuple's coordinate; `C::coord` and `leaf::coord_at` are their functions. A `usize`, an `F64` and a
`u32` are `BitVec 64` (the `u32` zero-extended). The decoders read the enums as the binary lays them out: the tag a
`u32` at 0; `C` 24 bytes (`K`, `Col` a word at 8, `G` and `P` the `u32` at 4 and words at 8 and 16, `S` a slice's
pointer at 8 and length at 16); `Coord` 32 bytes (the same, `Sum` a `Vec`'s capacity, pointer and length at 8, 16, 24).
-/

namespace X86.Pilot.CoordModel

open X86.Pilot.XmulXAt (mulF64)

@[expose] public section

/-- `leaf::Coord`. -/
inductive Coord where
  | const (v : BitVec 64)
  | col (i : BitVec 64)
  | gcol (i k : BitVec 64)
  | prod (i j k : BitVec 64)
  | index
  | pub (s : BitVec 64)
  | sum (cs : List Coord)

/-- `tables::C`. -/
inductive C where
  | K (v : BitVec 64)
  | Col (i : BitVec 64)
  | G (i k : BitVec 64)
  | P (i j k : BitVec 64)
  | S (cs : List C)

mutual
/-- `C::coord(self, base)`. -/
def C.coord (base : BitVec 64) : C → Coord
  | .K v => .const v
  | .Col i => .col (base + i)
  | .G i e => .gcol (base + i) e
  | .P i j e => .prod (base + i) (base + j) e
  | .S cs => .sum (C.coordL base cs)
/-- `cs.iter().map(|c| c.coord(base)).collect()`. -/
def C.coordL (base : BitVec 64) : List C → List Coord
  | [] => []
  | c :: cs => c.coord base :: C.coordL base cs
end

theorem C.coordL_length (base : BitVec 64) : ∀ cs : List C, (C.coordL base cs).length = cs.length
  | [] => rfl
  | _ :: cs => by simp only [C.coordL, List.length_cons, C.coordL_length base cs]

theorem C.coordL_get (base : BitVec 64) : ∀ (cs : List C) (i : Nat) (h : i < cs.length),
    (C.coordL base cs)[i]'(by rw [C.coordL_length]; exact h) = cs[i].coord base
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: cs, i + 1, h => C.coordL_get base cs i (by simp at h; omega)

mutual
/-- `coord_at(c, row, base)`, `g` the powers `g_pow`, `row` the row's words; `Index` and `Public` are excluded. -/
def coordAt (g row : Nat → BitVec 64) (base : BitVec 64) : Coord → BitVec 64
  | .const v => v
  | .col i => row (i - base).toNat
  | .gcol i k => mulF64 (g k.toNat) (row (i - base).toNat)
  | .prod i j k => mulF64 (mulF64 (g k.toNat) (row (i - base).toNat)) (row (j - base).toNat)
  | .index => 0
  | .pub _ => 0
  | .sum cs => sumAt g row base 0 cs
/-- `cs.iter().map(..).sum()` from `acc`: the sum in `K` is XOR. -/
def sumAt (g row : Nat → BitVec 64) (base : BitVec 64) (acc : BitVec 64) : List Coord → BitVec 64
  | [] => acc
  | c :: cs => sumAt g row base (acc ^^^ coordAt g row base c) cs
end

theorem sumAt_take (g row : Nat → BitVec 64) (base : BitVec 64) :
    ∀ (cs : List Coord) (j : Nat) (h : j < cs.length),
      sumAt g row base 0 (cs.take (j + 1)) = sumAt g row base 0 (cs.take j) ^^^ coordAt g row base cs[j] := by
  have key : ∀ (cs : List Coord) (acc : BitVec 64) (j : Nat) (h : j < cs.length),
      sumAt g row base acc (cs.take (j + 1)) = sumAt g row base acc (cs.take j) ^^^ coordAt g row base cs[j] := by
    intro cs
    induction cs with
    | nil => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
    | cons c cs ih =>
      intro acc j h
      cases j with
      | zero => simp [sumAt]
      | succ j =>
        simp only [List.take_succ_cons, sumAt, List.getElem_cons_succ]
        exact ih _ j (by simp at h; omega)
  exact fun cs j h => key cs 0 j h

mutual
/-- The tree's depth. -/
def Coord.depth : Coord → Nat
  | .sum cs => Coord.depthL cs + 1
  | _ => 0
def Coord.depthL : List Coord → Nat
  | [] => 0
  | c :: cs => max c.depth (Coord.depthL cs)
end

mutual
def C.depth : C → Nat
  | .S cs => C.depthL cs + 1
  | _ => 0
def C.depthL : List C → Nat
  | [] => 0
  | c :: cs => max c.depth (C.depthL cs)
end

theorem Coord.depth_lt : ∀ (cs : List Coord) (i : Nat) (h : i < cs.length), cs[i].depth < (Coord.sum cs).depth
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | c :: cs, 0, _ => by simp only [Coord.depth, Coord.depthL, List.getElem_cons_zero]; omega
  | c :: cs, i + 1, h => by
    have := Coord.depth_lt cs i (by simp at h; omega)
    simp only [Coord.depth, Coord.depthL, List.getElem_cons_succ] at this ⊢
    omega

theorem C.depth_lt : ∀ (cs : List C) (i : Nat) (h : i < cs.length), cs[i].depth < (C.S cs).depth
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | c :: cs, 0, _ => by simp only [C.depth, C.depthL, List.getElem_cons_zero]; omega
  | c :: cs, i + 1, h => by
    have := C.depth_lt cs i (by simp at h; omega)
    simp only [C.depth, C.depthL, List.getElem_cons_succ] at this ⊢
    omega

/-! ## Decoders -/

/-- The `u32` tag `t` at `p`, byte by byte. -/
def TagAt (d : DataMem) (p : BitVec 64) (t : Nat) : Prop :=
  ∀ i < 4, d.get? (p + BitVec.ofNat 64 i) = some (Sym.byteOf (BitVec.ofNat 64 t) i)

theorem TagAt.ne {d : DataMem} {p : BitVec 64} {t t' : Nat} (h : TagAt d p t) (h' : TagAt d p t') (ht : t < 256)
    (ht' : t' < 256) : t = t' := by
  have e := Option.some.inj ((h 0 (by decide)).symm.trans (h' 0 (by decide)))
  have := congrArg UInt8.toNat e
  have hu : ∀ n, (UInt8.ofNat n).toNat = n % 256 := fun _ => rfl
  simp only [Sym.byteOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one, hu, BitVec.toNat_ofNat] at this
  omega

theorem TagAt.congr {d d' : DataMem} {p : BitVec 64} {t : Nat} {X : BitVec 64 → Prop} (h : TagAt d p t)
    (hf : SameOutside d d' X) (hx : ∀ i < 4, ¬X (p + BitVec.ofNat 64 i)) : TagAt d' p t :=
  fun i hi => by rw [hf _ (hx i hi)]; exact h i hi

/-- A `Coord` at `p`: its 32 bytes data memory, the tag and fields; a `Sum`'s elements at its pointer, whose bytes
satisfy `Y`. -/
inductive CoordAt (d : DataMem) (Y : BitVec 64 → Prop) : BitVec 64 → Coord → Prop
  | const {p v : BitVec 64} : TagAt d p 0 → Mapped d p 32 → word d (p + 8#64) = v → CoordAt d Y p (.const v)
  | col {p i : BitVec 64} : TagAt d p 1 → Mapped d p 32 → word d (p + 8#64) = i → CoordAt d Y p (.col i)
  | gcol {p i k : BitVec 64} : TagAt d p 2 → Mapped d p 32 → word d (p + 8#64) = i → wordN d (p + 4#64) 4 = k →
      CoordAt d Y p (.gcol i k)
  | prod {p i j k : BitVec 64} : TagAt d p 3 → Mapped d p 32 → word d (p + 8#64) = i → word d (p + 16#64) = j →
      wordN d (p + 4#64) 4 = k → CoordAt d Y p (.prod i j k)
  | index {p : BitVec 64} : TagAt d p 4 → Mapped d p 32 → CoordAt d Y p .index
  | pub {p s : BitVec 64} : TagAt d p 5 → Mapped d p 32 → word d (p + 8#64) = s → CoordAt d Y p (.pub s)
  | sum {p q : BitVec 64} {cs : List Coord} : TagAt d p 6 → Mapped d p 32 → word d (p + 16#64) = q →
      word d (p + 24#64) = BitVec.ofNat 64 cs.length → cs.length < 2 ^ 59 → NoWrap q (32 * cs.length) →
      (∀ i < 32 * cs.length, Y (q + BitVec.ofNat 64 i)) →
      (∀ i (h : i < cs.length), CoordAt d Y (q + BitVec.ofNat 64 (32 * i)) cs[i]) → CoordAt d Y p (.sum cs)

/-- A `C` at `p`: its 24 bytes data memory and in `Z`, the tag and fields; an `S`'s elements at its pointer. -/
inductive CAt (d : DataMem) (Z : BitVec 64 → Prop) : BitVec 64 → C → Prop
  | K {p v : BitVec 64} : TagAt d p 0 → Mapped d p 24 → (∀ i < 24, Z (p + BitVec.ofNat 64 i)) →
      word d (p + 8#64) = v → CAt d Z p (.K v)
  | Col {p i : BitVec 64} : TagAt d p 1 → Mapped d p 24 → (∀ i < 24, Z (p + BitVec.ofNat 64 i)) →
      word d (p + 8#64) = i → CAt d Z p (.Col i)
  | G {p i k : BitVec 64} : TagAt d p 2 → Mapped d p 24 → (∀ i < 24, Z (p + BitVec.ofNat 64 i)) →
      word d (p + 8#64) = i → wordN d (p + 4#64) 4 = k → CAt d Z p (.G i k)
  | P {p i j k : BitVec 64} : TagAt d p 3 → Mapped d p 24 → (∀ i < 24, Z (p + BitVec.ofNat 64 i)) →
      word d (p + 8#64) = i → word d (p + 16#64) = j → wordN d (p + 4#64) 4 = k → CAt d Z p (.P i j k)
  | S {p q : BitVec 64} {cs : List C} : TagAt d p 4 → Mapped d p 24 → (∀ i < 24, Z (p + BitVec.ofNat 64 i)) →
      word d (p + 8#64) = q → word d (p + 16#64) = BitVec.ofNat 64 cs.length → cs.length < 2 ^ 58 →
      NoWrap q (24 * cs.length) → (∀ i (h : i < cs.length), CAt d Z (q + BitVec.ofNat 64 (24 * i)) cs[i]) →
      CAt d Z p (.S cs)

theorem CoordAt.mapped {d : DataMem} {Y : BitVec 64 → Prop} {p : BitVec 64} {c : Coord} (h : CoordAt d Y p c) :
    Mapped d p 32 := by
  cases h <;> assumption

theorem CAt.mapped {d : DataMem} {Z : BitVec 64 → Prop} {p : BitVec 64} {c : C} (h : CAt d Z p c) :
    Mapped d p 24 := by
  cases h <;> assumption

theorem CAt.inZ {d : DataMem} {Z : BitVec 64 → Prop} {p : BitVec 64} {c : C} (h : CAt d Z p c) :
    ∀ i < 24, Z (p + BitVec.ofNat 64 i) := by
  cases h <;> assumption

theorem word_congr32 {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {p : BitVec 64} {n : Nat}
    (hx : ∀ i < n, ¬X (p + BitVec.ofNat 64 i)) {o : Nat} (ho : o + 8 ≤ n) :
    word d' (p + BitVec.ofNat 64 o) = word d (p + BitVec.ofNat 64 o) :=
  hf.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hx _ (by omega)

theorem wordN_congr32 {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {p : BitVec 64} {n : Nat}
    (hx : ∀ i < n, ¬X (p + BitVec.ofNat 64 i)) {o : Nat} (ho : o + 4 ≤ n) :
    wordN d' (p + BitVec.ofNat 64 o) 4 = wordN d (p + BitVec.ofNat 64 o) 4 :=
  hf.wordN fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hx _ (by omega)

theorem mapped_congr {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {p : BitVec 64} {n : Nat}
    (h : Mapped d p n) (hx : ∀ i < n, ¬X (p + BitVec.ofNat 64 i)) : Mapped d' p n :=
  fun i hi => by rw [hf _ (hx i hi)]; exact h i hi

/-- **Congruence**: the tree's bytes outside a frame, it is kept. -/
theorem CoordAt.congr {d d' : DataMem} {Y : BitVec 64 → Prop} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hY : ∀ a, Y a → (d.get? a).isSome → ¬X a) {p : BitVec 64} {c : Coord} (h : CoordAt d Y p c)
    (hx : ∀ i < 32, ¬X (p + BitVec.ofNat 64 i)) : CoordAt d' Y p c := by
  induction h with
  | const ht hm hv =>
    exact .const (ht.congr hf fun i hi => hx i (by omega)) (mapped_congr hf hm hx)
      ((word_congr32 hf hx (o := 8) (by omega)).trans hv)
  | col ht hm hv =>
    exact .col (ht.congr hf fun i hi => hx i (by omega)) (mapped_congr hf hm hx)
      ((word_congr32 hf hx (o := 8) (by omega)).trans hv)
  | gcol ht hm hv hk =>
    exact .gcol (ht.congr hf fun i hi => hx i (by omega)) (mapped_congr hf hm hx)
      ((word_congr32 hf hx (o := 8) (by omega)).trans hv)
      ((wordN_congr32 hf hx (o := 4) (by omega)).trans hk)
  | prod ht hm hv hj hk =>
    exact .prod (ht.congr hf fun i hi => hx i (by omega)) (mapped_congr hf hm hx)
      ((word_congr32 hf hx (o := 8) (by omega)).trans hv)
      ((word_congr32 hf hx (o := 16) (by omega)).trans hj) ((wordN_congr32 hf hx (o := 4) (by omega)).trans hk)
  | index ht hm => exact .index (ht.congr hf fun i hi => hx i (by omega)) (mapped_congr hf hm hx)
  | pub ht hm hv =>
    exact .pub (ht.congr hf fun i hi => hx i (by omega)) (mapped_congr hf hm hx)
      ((word_congr32 hf hx (o := 8) (by omega)).trans hv)
  | @sum p q cs ht hm hq hl hlt hnw hy hc ih =>
    refine .sum (ht.congr hf fun i hi => hx i (by omega)) (mapped_congr hf hm hx)
      ((word_congr32 hf hx (o := 16) (by omega)).trans hq)
      ((word_congr32 hf hx (o := 24) (by omega)).trans hl) hlt hnw hy fun i hi => ih i hi fun j hj => ?_
    have hm' := (hc i hi).mapped j hj
    refine hY _ ?_ ?_
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hy _ (by omega)
    · exact hm'

theorem CAt.congr {d d' : DataMem} {Z : BitVec 64 → Prop} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hZ : ∀ a, Z a → ¬X a) {p : BitVec 64} {c : C} (h : CAt d Z p c) : CAt d' Z p c := by
  induction h with
  | K ht hm hz hv =>
    have hx := fun i hi => hZ _ (hz i hi)
    exact .K (ht.congr hf fun i hi => hx i (by omega)) (mapped_congr hf hm hx) hz
      ((word_congr32 hf hx (o := 8) (by omega)).trans hv)
  | Col ht hm hz hv =>
    have hx := fun i hi => hZ _ (hz i hi)
    exact .Col (ht.congr hf fun i hi => hx i (by omega)) (mapped_congr hf hm hx) hz
      ((word_congr32 hf hx (o := 8) (by omega)).trans hv)
  | G ht hm hz hv hk =>
    have hx := fun i hi => hZ _ (hz i hi)
    exact .G (ht.congr hf fun i hi => hx i (by omega)) (mapped_congr hf hm hx) hz
      ((word_congr32 hf hx (o := 8) (by omega)).trans hv) ((wordN_congr32 hf hx (o := 4) (by omega)).trans hk)
  | P ht hm hz hv hj hk =>
    have hx := fun i hi => hZ _ (hz i hi)
    exact .P (ht.congr hf fun i hi => hx i (by omega)) (mapped_congr hf hm hx) hz
      ((word_congr32 hf hx (o := 8) (by omega)).trans hv) ((word_congr32 hf hx (o := 16) (by omega)).trans hj)
      ((wordN_congr32 hf hx (o := 4) (by omega)).trans hk)
  | S ht hm hz hq hl hlt hnw _ ih =>
    have hx := fun i hi => hZ _ (hz i hi)
    exact .S (ht.congr hf fun i hi => hx i (by omega)) (mapped_congr hf hm hx) hz
      ((word_congr32 hf hx (o := 8) (by omega)).trans hq) ((word_congr32 hf hx (o := 16) (by omega)).trans hl) hlt
      hnw ih

theorem CoordAt.mono {d : DataMem} {Y Y' : BitVec 64 → Prop} (hYY : ∀ a, Y a → Y' a) {p : BitVec 64} {c : Coord}
    (h : CoordAt d Y p c) : CoordAt d Y' p c := by
  induction h with
  | const ht hm hv =>
    exact .const ht hm hv
  | col ht hm hv =>
    exact .col ht hm hv
  | gcol ht hm hv hk => exact .gcol ht hm hv hk
  | prod ht hm hv hj hk => exact .prod ht hm hv hj hk
  | index ht hm => exact .index ht hm
  | pub ht hm hv =>
    exact .pub ht hm hv
  | sum ht hm hq hl hlt hnw hy _ ih => exact .sum ht hm hq hl hlt hnw (fun i hi => hYY _ (hy i hi)) ih

theorem CAt.mono {d : DataMem} {Z Z' : BitVec 64 → Prop} (hZZ : ∀ a, Z a → Z' a) {p : BitVec 64} {c : C}
    (h : CAt d Z p c) : CAt d Z' p c := by
  induction h with
  | K ht hm hz hv => exact .K ht hm (fun i hi => hZZ _ (hz i hi)) hv
  | Col ht hm hz hv => exact .Col ht hm (fun i hi => hZZ _ (hz i hi)) hv
  | G ht hm hz hv hk => exact .G ht hm (fun i hi => hZZ _ (hz i hi)) hv hk
  | P ht hm hz hv hj hk => exact .P ht hm (fun i hi => hZZ _ (hz i hi)) hv hj hk
  | S ht hm hz hq hl hlt hnw _ ih => exact .S ht hm (fun i hi => hZZ _ (hz i hi)) hq hl hlt hnw ih

/-- The tag a `Coord` has. -/
def Coord.tag : Coord → Nat
  | .const _ => 0 | .col _ => 1 | .gcol _ _ => 2 | .prod _ _ _ => 3 | .index => 4 | .pub _ => 5 | .sum _ => 6

def C.tag : C → Nat
  | .K _ => 0 | .Col _ => 1 | .G _ _ => 2 | .P _ _ _ => 3 | .S _ => 4

theorem Coord.tag_lt (c : Coord) : c.tag < 256 := by cases c <;> simp [Coord.tag]

theorem C.tag_lt (c : C) : c.tag < 256 := by cases c <;> simp [C.tag]

theorem CoordAt.tag {d : DataMem} {Y : BitVec 64 → Prop} {p : BitVec 64} {c : Coord} (h : CoordAt d Y p c) :
    TagAt d p c.tag := by
  cases h <;> assumption

theorem CAt.tag {d : DataMem} {Z : BitVec 64 → Prop} {p : BitVec 64} {c : C} (h : CAt d Z p c) : TagAt d p c.tag := by
  cases h <;> assumption

theorem len_eq {a b : Nat} (ha : a < 2 ^ 59) (hb : b < 2 ^ 59)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

/-- **Uniqueness**: memory determines the tree. -/
theorem CoordAt.unique {d : DataMem} {Y Y' : BitVec 64 → Prop} {p : BitVec 64} {c : Coord} (h : CoordAt d Y p c) :
    ∀ {c'}, CoordAt d Y' p c' → c = c' := by
  induction h with
  | @sum p q cs ht _ hq hl hlt _ _ _ ih =>
    intro c' h'
    have e := ht.ne h'.tag (by decide) (Coord.tag_lt _)
    cases h' with
    | @sum _ q' cs' _ _ hq' hl' hlt' _ _ hc' =>
      have hlen : cs.length = cs'.length := len_eq hlt hlt' (hl.symm.trans hl')
      have hqq : q = q' := hq.symm.trans hq'
      subst hqq
      congr 1
      exact List.ext_getElem hlen fun i h1 h2 => ih i h1 (hc' i h2)
    | _ => simp only [Coord.tag] at e; omega
  | const ht _ _ =>
    intro c' h'
    have e := ht.ne h'.tag (by decide) (Coord.tag_lt _)
    cases h' <;> simp only [Coord.tag] at e <;> first | omega | (subst_vars; rfl)
  | col ht _ _ =>
    intro c' h'
    have e := ht.ne h'.tag (by decide) (Coord.tag_lt _)
    cases h' <;> simp only [Coord.tag] at e <;> first | omega | (subst_vars; rfl)
  | gcol ht _ _ _ =>
    intro c' h'
    have e := ht.ne h'.tag (by decide) (Coord.tag_lt _)
    cases h' <;> simp only [Coord.tag] at e <;> first | omega | (subst_vars; rfl)
  | prod ht _ _ _ _ =>
    intro c' h'
    have e := ht.ne h'.tag (by decide) (Coord.tag_lt _)
    cases h' <;> simp only [Coord.tag] at e <;> first | omega | (subst_vars; rfl)
  | index ht _ =>
    intro c' h'
    have e := ht.ne h'.tag (by decide) (Coord.tag_lt _)
    cases h' <;> simp only [Coord.tag] at e <;> first | omega | (subst_vars; rfl)
  | pub ht _ _ =>
    intro c' h'
    have e := ht.ne h'.tag (by decide) (Coord.tag_lt _)
    cases h' <;> simp only [Coord.tag] at e <;> first | omega | (subst_vars; rfl)

theorem CAt.unique {d : DataMem} {Z Z' : BitVec 64 → Prop} {p : BitVec 64} {c : C} (h : CAt d Z p c) :
    ∀ {c'}, CAt d Z' p c' → c = c' := by
  induction h with
  | @S p q cs ht _ _ hq hl hlt _ _ ih =>
    intro c' h'
    have e := ht.ne h'.tag (by decide) (C.tag_lt _)
    cases h' with
    | @S _ q' cs' _ _ _ hq' hl' hlt' _ hc' =>
      have hlen : cs.length = cs'.length := len_eq (by omega) (by omega) (hl.symm.trans hl')
      have hqq : q = q' := hq.symm.trans hq'
      subst hqq
      congr 1
      exact List.ext_getElem hlen fun i h1 h2 => ih i h1 (hc' i h2)
    | _ => simp only [C.tag] at e; omega
  | K ht _ _ _ =>
    intro c' h'
    have e := ht.ne h'.tag (by decide) (C.tag_lt _)
    cases h' <;> simp only [C.tag] at e <;> first | omega | (subst_vars; rfl)
  | Col ht _ _ _ =>
    intro c' h'
    have e := ht.ne h'.tag (by decide) (C.tag_lt _)
    cases h' <;> simp only [C.tag] at e <;> first | omega | (subst_vars; rfl)
  | G ht _ _ _ _ =>
    intro c' h'
    have e := ht.ne h'.tag (by decide) (C.tag_lt _)
    cases h' <;> simp only [C.tag] at e <;> first | omega | (subst_vars; rfl)
  | P ht _ _ _ _ _ =>
    intro c' h'
    have e := ht.ne h'.tag (by decide) (C.tag_lt _)
    cases h' <;> simp only [C.tag] at e <;> first | omega | (subst_vars; rfl)

/-- A table's coordinate (`coord_at`'s): no `Index` or `Public`, every column within the row. -/
inductive TableOk (len : Nat) (base : BitVec 64) : Coord → Prop
  | const (v : BitVec 64) : TableOk len base (.const v)
  | col {i : BitVec 64} : (i - base).toNat < len → TableOk len base (.col i)
  | gcol {i k : BitVec 64} : (i - base).toNat < len → TableOk len base (.gcol i k)
  | prod {i j k : BitVec 64} : (i - base).toNat < len → (j - base).toNat < len → TableOk len base (.prod i j k)
  | sum {cs : List Coord} : (∀ i (h : i < cs.length), TableOk len base cs[i]) → TableOk len base (.sum cs)

end

end X86.Pilot.CoordModel
