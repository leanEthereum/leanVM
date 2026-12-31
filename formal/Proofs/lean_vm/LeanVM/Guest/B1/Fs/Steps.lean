/-
  LeanVM.Guest.B1.Fs.Steps

  A function's permutations as `vc` computes them: the first from the five words loaded through
  its pointer, the next from the output run before it, and its returned run.
-/

module

public import LeanVM.Guest.B1.Fs.Templates
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Core.Value.Tower

/-!
# Permutations in `vc`'s form

`vc` substitutes each permutation's output cells by their words, so a function's condition writes
the permutation `keccakF1600 (stateOfCells (cellsOf (rate ++ cap)) false)`, `cap` the five words
it loaded through its pointer `fs0` (its first permutation) or the cells `8..12` of the state the
permutation before it wrote (`capOf`). A loop of permutations is a definition by recursion that
the kernel compares with the computed condition (`kernel_rfl`), in these pieces:

* `PermFrom rd fs0 rate st k`: the permutation of the rate words `rate` from the source `st`
  (`none`: the five words loaded through `fs0`; `some S`: the state `S`), its thirteen words
  as the even layout says (`readsEven`), `k` of its state;
* `scalarRate xs ls t`: the rate words of the scalars `xs` packed by `fs_pack` on the hinted top
  limbs `ls`, zeros past them;
* `StartOf rd fs0 st k`: the same source as a sponge, `k` of the state it continues
  (`ofCap` of the loaded words, `CapAt`); `permFrom_iff`: a permutation of up to four scalars is
  `Fs.perm` of that sponge with them waiting;
* `RetRun rd S k`: a returned `addr` of a run of the state `S` (`retRun_iff`: `StateAt`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Core.Value.Keccak (stateOfCells)

@[expose] public section

/-- The rate words `rate` and the five words `cap` a permutation reads are as the even layout says, then `k`: the
chain of conditions `vc` writes for them, each top limb zero, then `cap`'s first limb `1` (`rate` without the words
`vc` knows to be zero). -/
def readsEven (rate cap : List E) (k : Prop) : Prop :=
  (rate ++ cap).foldr (fun w acc ↦ w.limb 2 = 0 ∧ acc) ((cap.getD 0 0).limb 1 = 0 ∧ k)

theorem readsEven_iff (rate cap : List E) (k : Prop) : readsEven rate cap k ↔
    (∀ w ∈ rate, w.limb 2 = 0) ∧ ((∀ w ∈ cap, w.limb 2 = 0) ∧ (cap.getD 0 0).limb 1 = 0) ∧ k := by
  have h : ∀ (us : List E) (k : Prop),
      us.foldr (fun w acc ↦ w.limb 2 = 0 ∧ acc) k ↔ (∀ w ∈ us, w.limb 2 = 0) ∧ k := fun us k ↦ by
    induction us with
    | nil => simp
    | cons w us ih => rw [List.foldr_cons, ih, List.forall_mem_cons, and_assoc]
  rw [readsEven, h, List.forall_mem_append, and_assoc, and_assoc]

/-- The five words of a state are as the layout says. -/
theorem readsEven_capOf (S : KeccakState) :
    (∀ w ∈ capOf S, w.limb 2 = 0) ∧ ((capOf S).getD 0 0).limb 1 = 0 := ⟨capOf_limb2 S, rfl⟩

/-- **A permutation of the rate words `rate`** from the source `st`, as `vc` computes it: from
`none`, the five words loaded through `fs0`; from `some S`, the cells `8..12` of `S`; `k` of the
state it writes. -/
def PermFrom (rd : Reader) (fs0 : E) (rate : List E) (st : Option KeccakState)
    (k : KeccakState → Prop) : Prop :=
  match st with
  | none => ∃ w0, LoadHolds rd fs0 8 w0 ∧ ∃ w1, LoadHolds rd fs0 9 w1 ∧ ∃ w2, LoadHolds rd fs0 10 w2 ∧
      ∃ w3, LoadHolds rd fs0 11 w3 ∧ ∃ w4, LoadHolds rd fs0 12 w4 ∧
        readsEven rate [w0, w1, w2, w3, w4]
          (k (keccakF1600 (stateOfCells (cellsOf (rate ++ [w0, w1, w2, w3, w4])) false)))
  | some S => readsEven rate (capOf S) (k (keccakF1600 (stateOfCells (cellsOf (rate ++ capOf S)) false)))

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
  have hr : ∀ w ∈ rateOf pend, w.limb 2 = 0 := rateOf_limb2 pend
  rw [tagRate_eq pend hl]
  cases st with
  | none =>
    simp only [PermFrom, StartOf, capAt_iff, readsEven_iff]
    constructor
    · rintro ⟨w0, h0, w1, h1, w2, h2, w3, h3, w4, h4, -, ⟨ht, hh⟩, hk⟩
      refine ⟨[w0, w1, w2, w3, w4], ⟨w0, w1, w2, w3, w4, rfl, h0, h1, h2, h3, h4, ht _ (by simp), ht _ (by simp),
        ht _ (by simp), ht _ (by simp), ht _ (by simp), hh⟩, ?_⟩
      rwa [← permOf_ofCap]
    · rintro ⟨_, ⟨w0, w1, w2, w3, w4, rfl, h0, h1, h2, h3, h4, t0, t1, t2, t3, t4, t5⟩, hk⟩
      rw [← permOf_ofCap] at hk
      exact ⟨w0, h0, w1, h1, w2, h2, w3, h3, w4, h4, hr, ⟨by simp [t0, t1, t2, t3, t4], t5⟩, hk⟩
  | some S =>
    simp only [PermFrom, StartOf, readsEven_iff]
    rw [← permOf_carried, and_iff_right hr, and_iff_right (readsEven_capOf S)]
    rfl

/-- The rate words of the scalars `xs` as `fs_pack` writes them on the hinted top limbs `ls`
(`vc`'s form), zeros past them to eight. -/
def scalarRate : List E → List E → ℕ → List E
  | x :: xs, l :: ls, t => (x + y * y * l) :: (l + word 0 t) :: scalarRate xs ls t
  | _, _, _ => []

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

/-- A permutation's rate words are `KECCAK` cells. -/
theorem PermFrom.tops {rd : Reader} {fs0 : E} {rate : List E} {st : Option KeccakState}
    {k : KeccakState → Prop} (h : PermFrom rd fs0 rate st k) : ∀ w ∈ rate, w.limb 2 = 0 := by
  cases st with
  | none =>
    obtain ⟨_, -, _, -, _, -, _, -, _, -, h⟩ := h
    exact ((readsEven_iff _ _ _).mp h).1
  | some S => exact ((readsEven_iff _ _ _).mp h).1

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
