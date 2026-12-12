/-
  LeanVM.Guest.B1.Fs.Steps

  A function's permutations as `vc` computes them: the first from the five words loaded through
  its pointer, the next from the output run before it, and its returned run.
-/

module

public import LeanVM.Guest.B1.Fs.Templates
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.Value.Tower

/-!
# Permutations in `vc`'s form

`vc` substitutes each permutation's output cells by their words, so a function's condition writes
the permutation `keccakF1600 (stateOfCells (cells13 (rate ++ cap)) false)`, `cap` the five words
it loaded through its pointer `fs0` (its first permutation) or the cells `8..12` of the state the
permutation before it wrote (`capOf`). A loop of permutations is a definition by recursion that
the kernel compares with the computed condition (`kernel_rfl`), in these pieces:

* `PermFrom rd fs0 rate st k`: the permutation of the rate words `rate` from the source `st`
  (`none`: the five words loaded through `fs0`; `some S`: the state `S`), its thirteen words
  `KECCAK` cells (`topsZero`, top limbs zero), `k` of its state;
* `scalarRate xs ls t`: the rate words of the scalars `xs` packed by `fs_pack` on the hinted top
  limbs `ls`, zeros past them; `PackedFrom rd xs t k`: the hints `∃ l, IsInK l ∧ IsInK l ∧ …` of
  `fs_pack` around `k` of the rate (`packedFrom_iff`: once the rate's cells are `KECCAK` cells, the
  hints are the scalars' top limbs and the rate is `tagRate`);
* `StartOf rd fs0 st k`: the same source as a sponge, `k` of the state it continues
  (`ofCap` of the loaded words, `CapAt`); `permFrom_iff`: a permutation of up to four scalars is
  `Fs.perm` of that sponge with them waiting;
* `RetRun rd S k`: a returned `addr` of a run of the state `S` (`retRun_iff`: `StateAt`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The words `ws` have zero top limbs, then `k`: the chain of conditions `vc` writes for the cells
a `KECCAK` reads. -/
def topsZero (ws : List E) (k : Prop) : Prop := ws.foldr (fun w acc ↦ w.limb 2 = 0 ∧ acc) k

theorem topsZero_iff (ws : List E) (k : Prop) : topsZero ws k ↔ (∀ w ∈ ws, w.limb 2 = 0) ∧ k := by
  induction ws with
  | nil => simp [topsZero]
  | cons w ws ih =>
    simp only [topsZero, List.foldr_cons, List.mem_cons, forall_eq_or_imp] at ih ⊢
    rw [ih, and_assoc]

/-- **A permutation of the rate words `rate`** from the source `st`, as `vc` computes it: from
`none`, the five words loaded through `fs0`; from `some S`, the cells `8..12` of `S`; `k` of the
state it writes. -/
def PermFrom (rd : Reader) (fs0 : E) (rate : List E) (st : Option KeccakState)
    (k : KeccakState → Prop) : Prop :=
  match st with
  | none => ∃ w0, LoadHolds rd fs0 8 w0 ∧ ∃ w1, LoadHolds rd fs0 9 w1 ∧ ∃ w2, LoadHolds rd fs0 10 w2 ∧
      ∃ w3, LoadHolds rd fs0 11 w3 ∧ ∃ w4, LoadHolds rd fs0 12 w4 ∧
        topsZero (rate ++ [w0, w1, w2, w3, w4])
          (k (keccakF1600 (stateOfCells (cells13 (rate ++ [w0, w1, w2, w3, w4])) false)))
  | some S => topsZero (rate ++ capOf S) (k (keccakF1600 (stateOfCells (cells13 (rate ++ capOf S)) false)))

/-- The state a source continues: `ofCap` of the five words loaded through `fs0`, or `S`. -/
def StartOf (rd : Reader) (fs0 : E) (st : Option KeccakState) (k : KeccakState → Prop) : Prop :=
  match st with
  | none => ∃ ws, CapAt rd fs0 ws ∧ k (ofCap ws)
  | some S => k S

/-- **A permutation of up to four scalars** from a source is `Fs.perm` of the sponge it continues
with them waiting. -/
theorem permFrom_iff {rd : Reader} {fs0 : E} {pend : List (E × ℕ)} (hl : pend.length ≤ 4)
    (st : Option KeccakState) (k : KeccakState → Prop) :
    PermFrom rd fs0 (tagRate pend) st k ↔ StartOf rd fs0 st fun S0 ↦ k (⟨S0, pend⟩ : Fs).perm := by
  have hr : ∀ w ∈ tagRate pend, w.limb 2 = 0 := by
    intro w hw
    simp only [tagRate, pendCells, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_replicate] at hw
    rcases hw with ⟨p, -, rfl | rfl⟩ | ⟨-, rfl⟩
    · rfl
    · rfl
    · exact limb_zero 2
  rw [tagRate_eq pend hl] at hr ⊢
  cases st with
  | none =>
    simp only [PermFrom, StartOf, capAt_iff, topsZero_iff, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨w0, h0, w1, h1, w2, h2, w3, h3, w4, h4, ht, hk⟩
      refine ⟨[w0, w1, w2, w3, w4], ⟨w0, w1, w2, w3, w4, rfl, h0, h1, h2, h3, h4,
        ht _ (.inr (.inl rfl)), ht _ (.inr (.inr (.inl rfl))), ht _ (.inr (.inr (.inr (.inl rfl)))),
        ht _ (.inr (.inr (.inr (.inr (.inl rfl))))), ht _ (.inr (.inr (.inr (.inr (.inr rfl)))))⟩, ?_⟩
      rwa [← permOf_ofCap]
    · rintro ⟨_, ⟨w0, w1, w2, w3, w4, rfl, h0, h1, h2, h3, h4, t0, t1, t2, t3, t4⟩, hk⟩
      rw [← permOf_ofCap] at hk
      refine ⟨w0, h0, w1, h1, w2, h2, w3, h3, w4, h4, fun w hw ↦ ?_, hk⟩
      rcases hw with hw | rfl | rfl | rfl | rfl | rfl
      exacts [hr w hw, t0, t1, t2, t3, t4]
  | some S =>
    simp only [PermFrom, StartOf, topsZero_iff]
    rw [← permOf_carried]
    refine and_iff_right fun w hw ↦ ?_
    rcases List.mem_append.mp hw with hw | hw
    · exact hr w hw
    · simp only [capOf, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The rate words of the scalars `xs` as `fs_pack` writes them on the hinted top limbs `ls`
(`vc`'s form), zeros past them to eight. -/
def scalarRate : List E → List E → ℕ → List E
  | x :: xs, l :: ls, t => (x + y * y * l) :: (l + word 0 t) :: scalarRate xs ls t
  | _, _, _ => []

/-- `fs_pack`'s hints around `k`, as `vc` writes them: for each scalar of `xs`, `∃ l, IsInK l ∧
IsInK l ∧ …`, then `k` of the hinted top limbs. -/
def PackedFrom : List E → (List E → Prop) → Prop
  | [], k => k []
  | _ :: xs, k => ∃ l, IsInK l ∧ IsInK l ∧ PackedFrom xs fun ls ↦ k (l :: ls)

/-- The honest top limbs. -/
def topsOf (xs : List E) : List E := xs.map fun x ↦ ofK (x.limb 2)

theorem scalarRate_topsOf (xs : List E) (t : ℕ) :
    scalarRate xs (topsOf xs) t = pendCells (xs.map (·, t)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [topsOf, List.map_cons, scalarRate, pendCells, List.flatMap_cons] at ih ⊢
    rw [ih, ← word_y_sq, scalarCells_eq]
    rfl

theorem length_scalarRate {xs ls : List E} (h : xs.length = ls.length) (t : ℕ) :
    (scalarRate xs ls t).length = 2 * xs.length := by
  induction xs generalizing ls with
  | nil => rfl
  | cons x xs ih =>
    match ls, h with
    | l :: ls, h => simp [scalarRate, ih (by simpa using h)]; omega

/-- Hinted top limbs in `K` whose packed cells are `KECCAK` cells are the honest ones. -/
theorem scalarRate_pin {xs ls : List E} (hl : xs.length = ls.length) (hk : ∀ l ∈ ls, IsInK l)
    (t : ℕ) (hz : ∀ w ∈ scalarRate xs ls t, w.limb 2 = 0) : ls = topsOf xs := by
  induction xs generalizing ls with
  | nil => match ls, hl with | [], _ => rfl
  | cons x xs ih =>
    match ls, hl with
    | l :: ls, hl =>
      simp only [scalarRate, List.mem_cons, forall_eq_or_imp] at hz
      simp only [List.mem_cons, forall_eq_or_imp] at hk
      rw [topsOf, List.map_cons, (top_pin_iff x l).mp ⟨hk.1, hz.1⟩,
        ih (by simpa using hl) hk.2 hz.2.2]
      rfl

/-- **`fs_pack`'s hints collapse**: when `k` of the hinted limbs forces the packed cells to be
`KECCAK` cells, the hints are the scalars' top limbs. -/
theorem packedFrom_iff {xs : List E} {t : ℕ} {k : List E → Prop}
    (hk : ∀ ls, ls.length = xs.length → (∀ l ∈ ls, IsInK l) → k ls →
      ∀ w ∈ scalarRate xs ls t, w.limb 2 = 0) :
    PackedFrom xs k ↔ k (topsOf xs) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [PackedFrom]
    have hk' : ∀ l, IsInK l → ∀ ls, ls.length = xs.length → (∀ l ∈ ls, IsInK l) → k (l :: ls) →
        ∀ w ∈ scalarRate xs ls t, w.limb 2 = 0 := fun l hl ls hls hks h w hw ↦
      hk (l :: ls) (by simpa using hls) (by simpa [hl] using hks) h w (by simp [scalarRate, hw])
    constructor
    · rintro ⟨l, hl, -, h⟩
      rw [ih (hk' l hl)] at h
      have hks : ∀ l' ∈ l :: topsOf xs, IsInK l' := by simp [topsOf, hl, ofK_isInK]
      have hz := hk (l :: topsOf xs) (by simp [topsOf]) hks h
      rwa [scalarRate_pin (xs := x :: xs) (by simp [topsOf]) hks t hz] at h
    · intro h
      exact ⟨ofK (x.limb 2), ofK_isInK _, ofK_isInK _, (ih (hk' _ (ofK_isInK _))).mpr h⟩

/-- A permutation's rate words are `KECCAK` cells. -/
theorem PermFrom.tops {rd : Reader} {fs0 : E} {rate : List E} {st : Option KeccakState}
    {k : KeccakState → Prop} (h : PermFrom rd fs0 rate st k) : ∀ w ∈ rate, w.limb 2 = 0 := by
  intro w hw
  cases st with
  | none =>
    obtain ⟨_, -, _, -, _, -, _, -, _, -, h⟩ := h
    exact ((topsZero_iff _ _).mp h).1 w (List.mem_append_left _ hw)
  | some S => exact ((topsZero_iff _ _).mp h).1 w (List.mem_append_left _ hw)

/-- **A permutation of scalars packed on hinted top limbs**: its rate's cells are `KECCAK` cells
exactly when the hints are the top limbs, and it is then the permutation of `tagRate`. -/
theorem permFrom_scalarRate {rd : Reader} {fs0 : E} {xs ls : List E} {t : ℕ}
    (hl : xs.length = ls.length) (hk : ∀ l ∈ ls, IsInK l)
    (st : Option KeccakState) (k : KeccakState → Prop) :
    PermFrom rd fs0 (scalarRate xs ls t ++ List.replicate (8 - 2 * xs.length) 0) st k ↔
      ls = topsOf xs ∧ PermFrom rd fs0 (tagRate (xs.map (·, t))) st k := by
  have he : scalarRate xs (topsOf xs) t ++ List.replicate (8 - 2 * xs.length) 0 =
      tagRate (xs.map (·, t)) := by
    rw [scalarRate_topsOf, tagRate, List.length_map]
  constructor
  · intro h
    obtain rfl := scalarRate_pin hl hk t fun w hw ↦ h.tops w (List.mem_append_left _ hw)
    exact ⟨rfl, he ▸ h⟩
  · rintro ⟨rfl, h⟩
    rwa [he]

/-- **Two words read and packed, then their permutation**, as `vc` writes it (`fs_next` twice, each
word's top limb hinted): the hints are the words' top limbs and the permutation is `tagRate`'s. -/
theorem packedPair_iff {rd : Reader} {fs0 : E} {st : Option KeccakState} {t : ℕ} {A B : E → Prop}
    {k : E → E → KeccakState → Prop} :
    (∃ a, A a ∧ ∃ la, IsInK la ∧ IsInK la ∧ ∃ b, B b ∧ ∃ lb, IsInK lb ∧ IsInK lb ∧
      PermFrom rd fs0 (scalarRate [a, b] [la, lb] t ++ List.replicate 4 0) st (k a b)) ↔
      ∃ a, A a ∧ ∃ b, B b ∧ PermFrom rd fs0 (tagRate [(a, t), (b, t)]) st (k a b) := by
  constructor
  · rintro ⟨a, ha, la, hla, -, b, hb, lb, hlb, -, h⟩
    exact ⟨a, ha, b, hb, ((permFrom_scalarRate (xs := [a, b]) (ls := [la, lb]) rfl
      (by simp [hla, hlb]) st (k a b)).mp h).2⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨a, ha, _, ofK_isInK _, ofK_isInK _, b, hb, _, ofK_isInK _, ofK_isInK _,
      (permFrom_scalarRate (xs := [a, b]) (ls := topsOf [a, b]) rfl (by simp [topsOf, ofK_isInK]) st
        (k a b)).mpr ⟨rfl, h⟩⟩

/-- The rate cells `fs_pack` writes for the scalars `(x, l, t)`, `l` the hinted top limb and `t`
the tag, as `vc` writes them. -/
def packCells (qs : List (E × E × ℕ)) : List E :=
  qs.flatMap fun q ↦ [q.1 + y * y * q.2.1, q.2.1 + word 0 q.2.2]

/-- The scalars and tags of `fs_pack`'s triples. -/
def packPend (qs : List (E × E × ℕ)) : List (E × ℕ) := qs.map fun q ↦ (q.1, q.2.2)

theorem length_packCells (qs : List (E × E × ℕ)) : (packCells qs).length = 2 * qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [packCells, List.flatMap_cons, List.length_append] at ih ⊢; simp [ih]; omega

/-- **`fs_pack`'s hints pinned**: hinted top limbs in `K` whose packed cells are `KECCAK` cells are
the scalars' top limbs, and the cells are then `pendCells`. -/
theorem packCells_iff {qs : List (E × E × ℕ)} (hk : ∀ q ∈ qs, IsInK q.2.1) :
    (∀ w ∈ packCells qs, w.limb 2 = 0) ↔ ∀ q ∈ qs, q.2.1 = ofK (q.1.limb 2) := by
  induction qs with
  | nil => simp [packCells]
  | cons q qs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hk ⊢
    simp only [packCells, List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at ih ⊢
    rw [← ih hk.2]
    constructor
    · intro h
      exact ⟨(top_pin_iff _ _).mp ⟨hk.1, h _ (.inl (.inl rfl))⟩, fun w hw ↦ h w (.inr hw)⟩
    · rintro ⟨hq, h⟩ w (hw | hw)
      · obtain ⟨-, h0, h1⟩ := fsPack_honest q.1 q.2.2
        rcases hw with rfl | rfl <;> rw [hq] <;> assumption
      · exact h w hw

theorem packCells_honest {qs : List (E × E × ℕ)} (h : ∀ q ∈ qs, q.2.1 = ofK (q.1.limb 2)) :
    packCells qs = pendCells (packPend qs) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [packCells, packPend, pendCells, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [ih h.2, h.1, ← word_y_sq, scalarCells_eq]

theorem StartOf.mono {rd : Reader} {fs0 : E} {st : Option KeccakState} {k k' : KeccakState → Prop}
    (h : StartOf rd fs0 st k) (hk : ∀ S, k S → k' S) : StartOf rd fs0 st k' := by
  cases st with
  | none => obtain ⟨ws, hw, h⟩ := h; exact ⟨ws, hw, hk _ h⟩
  | some S => exact hk S h

theorem startOf_congr {rd : Reader} {fs0 : E} (st : Option KeccakState) {k k' : KeccakState → Prop}
    (hk : ∀ S, k S ↔ k' S) : StartOf rd fs0 st k ↔ StartOf rd fs0 st k' :=
  ⟨fun h ↦ h.mono fun S ↦ (hk S).mp, fun h ↦ h.mono fun S ↦ (hk S).mpr⟩

theorem startOf_exists {rd : Reader} {fs0 : E} {α : Type} (st : Option KeccakState)
    (f : α → KeccakState → Prop) : (StartOf rd fs0 st fun S ↦ ∃ a, f a S) ↔ ∃ a, StartOf rd fs0 st (f a) := by
  cases st with
  | none =>
    simp only [StartOf]
    exact ⟨fun ⟨ws, hw, a, h⟩ ↦ ⟨a, ws, hw, h⟩, fun ⟨a, ws, hw, h⟩ ↦ ⟨ws, hw, a, h⟩⟩
  | some S => rfl

theorem startOf_and {rd : Reader} {fs0 : E} (st : Option KeccakState) (P : Prop)
    (f : KeccakState → Prop) : (StartOf rd fs0 st fun S ↦ P ∧ f S) ↔ P ∧ StartOf rd fs0 st f := by
  cases st with
  | none =>
    simp only [StartOf]
    exact ⟨fun ⟨ws, hw, h, h'⟩ ↦ ⟨h, ws, hw, h'⟩, fun ⟨h, ws, hw, h'⟩ ↦ ⟨ws, hw, h, h'⟩⟩
  | some S => rfl

/-- A full queue permutes before the next scalar. -/
theorem absorbAll_full_cons (s : Fs) (h : s.pend.length = 4) (x : E) (xs : List E) (t : ℕ) :
    s.absorbAll (x :: xs) t = (⟨s.perm, []⟩ : Fs).absorbAll (x :: xs) t := by
  have h1 : s.absorb x t = ⟨s.perm, [(x, t)]⟩ := by
    simp only [Fs.absorb, h, rateScalars, ↓reduceIte]
  have h2 : (⟨s.perm, []⟩ : Fs).absorb x t = ⟨s.perm, [(x, t)]⟩ := by
    simp only [Fs.absorb, List.length_nil, rateScalars, OfNat.zero_ne_ofNat, ↓reduceIte,
      List.nil_append]
  rw [Fs.absorbAll_cons, Fs.absorbAll_cons, h1, h2]

/-- Below a full queue, a scalar joins it. -/
theorem absorb_short (S : KeccakState) (pend : List (E × ℕ)) (h : pend.length < 4) (x : E) (t : ℕ) :
    (⟨S, pend⟩ : Fs).absorb x t = ⟨S, pend ++ [(x, t)]⟩ := by
  simp only [Fs.absorb, rateScalars, show pend.length ≠ 4 by omega, ↓reduceIte]

/-- **Through a pointer naming `S`**, the loaded source's state continues `S`'s capacity. -/
theorem StartOf.of_ptrOf {rd : Reader} {fs0 : E} {k : KeccakState → Prop} (h : StartOf rd fs0 none k)
    {S : KeccakState} (hp : PtrOf rd fs0 S) : ∃ S0, capOf S0 = capOf S ∧ k S0 := by
  obtain ⟨ws, hw, h⟩ := h
  rw [hw.eq_capOf hp] at h
  exact ⟨_, capOf_ofCap_capOf S, h⟩

/-- A run from `p·g^j`, read one word at a time. -/
theorem readsAt_cons_pow {rd : Reader} {p x : E} {j : ℕ} {xs : List E} :
    ReadsAt rd (p * gen ^ j) (x :: xs) ↔
      LoadHolds rd p j x ∧ ReadsAt rd (p * gen ^ (j + 1)) xs := by
  simp only [ReadsAt, List.length_cons, Nat.forall_lt_succ_left', List.getElem_cons_zero,
    List.getElem_cons_succ, loadHolds_mul_gen_pow, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

theorem readsAt_cons_zero {rd : Reader} {p x : E} {xs : List E} :
    ReadsAt rd p (x :: xs) ↔ LoadHolds rd p 0 x ∧ ReadsAt rd (p * gen ^ (0 + 1)) xs := by
  have h := readsAt_cons_pow (rd := rd) (p := p) (x := x) (xs := xs) (j := 0)
  rwa [pow_zero, mul_one] at h

theorem startOf_some {rd : Reader} {fs0 : E} (S : KeccakState) (k : KeccakState → Prop) :
    StartOf rd fs0 (some S) k ↔ k S := Iff.rfl

theorem readsAt_two_pow {rd : Reader} {p a b : E} {j : ℕ} {xs : List E} :
    ReadsAt rd (p * gen ^ j) (a :: b :: xs) ↔
      LoadHolds rd p j a ∧ LoadHolds rd p (j + 1) b ∧ ReadsAt rd (p * gen ^ (j + 1 + 1)) xs := by
  rw [readsAt_cons_pow, readsAt_cons_pow]

/-- **A returned `addr` of a run of the state `S`**, as `vc` computes it: `k` of the address. -/
def RetRun (rd : Reader) (S : KeccakState) (k : E → Prop) : Prop :=
  ∃ x, IsInK x ∧ (∀ j < 13, ∀ w : E, rd (x.limb 0 * addressOfIndex j) = some w →
    w = (cellsList S).getD j 0) ∧ k x

theorem retRun_iff {rd : Reader} {S : KeccakState} {k : E → Prop} :
    RetRun rd S k ↔ ∃ x, StateAt rd x S ∧ k x := by
  simp only [RetRun, stateAt_iff, and_assoc]

end
end LeanVM.Guest.B1
