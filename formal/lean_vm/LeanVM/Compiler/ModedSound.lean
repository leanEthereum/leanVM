/-
  LeanVM.Compiler.ModedSound

  What the modedness check (`Compiler.modedB`) gives a track of the executor (`Prover.Exec.Track`):
  its state is a property of the track (`MInv`), which each instruction and hint the check accepts
  keeps, finding in the track what the executor needs of it (`OpAt`, `HintAt`).
-/

module

public import LeanVM.Compiler.Moded
public import LeanVM.Prover.ExecuteTrack
public import LeanVM.Prover.ExecuteCompleteLog

/-!
# The modedness check is sound for a track

A tracked reference run (`TRun`, `Prover/ExecuteTrack.lean`) carries the cells the executor has
surely written (`Track.W`). At an instance of a function at frame `fp` on the reference memory
`M`, the check's state `st` holds of a track `a` (`MInv M fp st a`) when every frame cell it
says written is (`fp + c`), every heap slot it says written is (the cells a `DEREF` through that
pointer cell at that offset names), and every cell it says holds `1` does.

* `opIn_sound`: an instruction the check accepts finds what `OpAt` needs, and the track after it
  holds the check's state after it. What the frame cannot say comes as hypotheses the caller
  (the `TRun` construction along `cplL`) discharges: the reference run's facts (a `DEREF`'s cell
  exists, a taken `JUMP`'s target is a power of `g`, a `SET` writes its constant), a jump
  table's slot written, and, for an instruction the check ties to a core atom, (a)'s facts: a load
  of a value not known reads a written cell (`hload`: the slot or the destination is written; the
  latter when the value is known, by the check's names invariant), a solved product's other factor
  is nonzero or the solved factor's cell already written (`hsolve`).
* `rhintIn_sound`: likewise for a hint, given the executor's `HintAt` for it.
* `joinAll_sound`: a join's state holds of a track every way's state holds of.
* `finish_names`: once the check is done with a core atom, the cells of the values it names are
  written (the names invariant that turns `Step.Named` into written cells).
-/

namespace LeanVM.Compiler

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Prover.Exec

@[expose] public section

/-! ## Reads of the state after its writes -/

namespace MSt

theorem has_add {st : MSt} {c d : Cell} : (st.add c).has d = true ↔ d = c ∨ st.has d = true := by
  simp only [has, add, NMap.contains, NMap.get?_insert]
  split <;> simp_all

theorem hasH_addH {st : MSt} {o k o' k' : ℕ} :
    (st.addH o k).hasH o' k' = true ↔ (o' = o ∧ k' = k) ∨ st.hasH o' k' = true := by
  simp only [hasH, addH, PMap.contains, PMap.get?_insert, Prod.mk.injEq]
  split <;> simp_all

theorem ones_addOne {st : MSt} {c d : Cell} :
    (st.addOne c).ones.contains d = true ↔ d = c ∨ st.ones.contains d = true := by
  simp only [addOne, NMap.contains, NMap.get?_insert]
  split <;> simp_all

@[simp] theorem add_H (st : MSt) (c : Cell) : (st.add c).H = st.H := rfl
@[simp] theorem add_ones (st : MSt) (c : Cell) : (st.add c).ones = st.ones := rfl
@[simp] theorem addH_S (st : MSt) (o k : ℕ) : (st.addH o k).S = st.S := rfl
@[simp] theorem addH_ones (st : MSt) (o k : ℕ) : (st.addH o k).ones = st.ones := rfl
@[simp] theorem addOne_S (st : MSt) (c : Cell) : (st.addOne c).S = st.S := rfl
@[simp] theorem addOne_H (st : MSt) (c : Cell) : (st.addOne c).H = st.H := rfl
@[simp] theorem add_sets (st : MSt) (c : Cell) : (st.add c).sets = st.sets := rfl
@[simp] theorem addH_sets (st : MSt) (o k : ℕ) : (st.addH o k).sets = st.sets := rfl
@[simp] theorem addOne_sets (st : MSt) (c : Cell) : (st.addOne c).sets = st.sets := rfl
@[simp] theorem addSet_S (st : MSt) (c : Cell) (l : ℕ × ℕ) : (st.addSet c l).S = st.S := rfl
@[simp] theorem addSet_H (st : MSt) (c : Cell) (l : ℕ × ℕ) : (st.addSet c l).H = st.H := rfl
@[simp] theorem addSet_ones (st : MSt) (c : Cell) (l : ℕ × ℕ) : (st.addSet c l).ones = st.ones := rfl

theorem foldAdd_sets (b : ℕ) : ∀ (l : List ℕ) (st : MSt),
    (l.foldl (fun st k => st.add (b + k)) st).sets = st.sets
  | [], _ => rfl
  | k :: l, st => by rw [List.foldl_cons, foldAdd_sets b l]; rfl

theorem foldAddH_sets (o lo : ℕ) : ∀ (l : List ℕ) (st : MSt),
    (l.foldl (fun st k => st.addH o (lo + k)) st).sets = st.sets
  | [], _ => rfl
  | k :: l, st => by rw [List.foldl_cons, foldAddH_sets o lo l]; rfl

@[simp] theorem addRun_sets (st : MSt) (b len : ℕ) : (st.addRun b len).sets = st.sets :=
  foldAdd_sets b _ st

@[simp] theorem addHRun_sets (st : MSt) (o lo len : ℕ) : (st.addHRun o lo len).sets = st.sets :=
  foldAddH_sets o lo _ st

theorem has_foldAdd (b d : ℕ) : ∀ (l : List ℕ) (st : MSt),
    (l.foldl (fun st k => st.add (b + k)) st).has d = true ↔ (∃ k ∈ l, d = b + k) ∨ st.has d = true
  | [], st => by simp
  | k :: l, st => by
      rw [List.foldl_cons, has_foldAdd b d l, has_add]
      simp only [List.mem_cons, exists_eq_or_imp, or_assoc, or_left_comm, or_comm]

theorem foldAdd_H (b : ℕ) : ∀ (l : List ℕ) (st : MSt), (l.foldl (fun st k => st.add (b + k)) st).H = st.H
  | [], _ => rfl
  | k :: l, st => by rw [List.foldl_cons, foldAdd_H b l]; rfl

theorem foldAdd_ones (b : ℕ) : ∀ (l : List ℕ) (st : MSt),
    (l.foldl (fun st k => st.add (b + k)) st).ones = st.ones
  | [], _ => rfl
  | k :: l, st => by rw [List.foldl_cons, foldAdd_ones b l]; rfl

theorem has_addRun {st : MSt} {b len d : ℕ} :
    (st.addRun b len).has d = true ↔ (b ≤ d ∧ d < b + len) ∨ st.has d = true := by
  rw [addRun, has_foldAdd]
  constructor
  · rintro (⟨k, hk, rfl⟩ | h)
    · left; rw [List.mem_range] at hk; omega
    · exact Or.inr h
  · rintro (⟨h1, h2⟩ | h)
    · exact Or.inl ⟨d - b, List.mem_range.mpr (by omega), by omega⟩
    · exact Or.inr h

@[simp] theorem addRun_H (st : MSt) (b len : ℕ) : (st.addRun b len).H = st.H := foldAdd_H b _ st
@[simp] theorem addRun_ones (st : MSt) (b len : ℕ) : (st.addRun b len).ones = st.ones :=
  foldAdd_ones b _ st

theorem hasH_foldAddH (o lo o' k' : ℕ) : ∀ (l : List ℕ) (st : MSt),
    (l.foldl (fun st k => st.addH o (lo + k)) st).hasH o' k' = true ↔
      (o' = o ∧ ∃ k ∈ l, k' = lo + k) ∨ st.hasH o' k' = true
  | [], st => by simp
  | k :: l, st => by
      rw [List.foldl_cons, hasH_foldAddH o lo o' k' l, hasH_addH]
      simp only [List.mem_cons, exists_eq_or_imp, and_or_left, or_assoc, or_left_comm, or_comm]

theorem foldAddH_S (o lo : ℕ) : ∀ (l : List ℕ) (st : MSt),
    (l.foldl (fun st k => st.addH o (lo + k)) st).S = st.S
  | [], _ => rfl
  | k :: l, st => by rw [List.foldl_cons, foldAddH_S o lo l]; rfl

theorem foldAddH_ones (o lo : ℕ) : ∀ (l : List ℕ) (st : MSt),
    (l.foldl (fun st k => st.addH o (lo + k)) st).ones = st.ones
  | [], _ => rfl
  | k :: l, st => by rw [List.foldl_cons, foldAddH_ones o lo l]; rfl

theorem hasH_addHRun {st : MSt} {o lo len o' k' : ℕ} :
    (st.addHRun o lo len).hasH o' k' = true ↔
      (o' = o ∧ lo ≤ k' ∧ k' < lo + len) ∨ st.hasH o' k' = true := by
  rw [addHRun, hasH_foldAddH]
  constructor
  · rintro (⟨rfl, k, hk, rfl⟩ | h)
    · left; rw [List.mem_range] at hk; exact ⟨rfl, by omega, by omega⟩
    · exact Or.inr h
  · rintro (⟨rfl, h1, h2⟩ | h)
    · exact Or.inl ⟨rfl, k' - lo, List.mem_range.mpr (by omega), by omega⟩
    · exact Or.inr h

@[simp] theorem addHRun_S (st : MSt) (o lo len : ℕ) : (st.addHRun o lo len).S = st.S :=
  foldAddH_S o lo _ st
@[simp] theorem addHRun_ones (st : MSt) (o lo len : ℕ) : (st.addHRun o lo len).ones = st.ones :=
  foldAddH_ones o lo _ st

theorem hasRun_iff {st : MSt} {b len : ℕ} : st.hasRun b len = true ↔ ∀ k < len, st.has (b + k) = true := by
  simp [hasRun, List.all_eq_true, List.mem_range]

end MSt

theorem need_some {b : Bool} {st st' : MSt} (h : need b st = some st') : b = true ∧ st' = st := by
  unfold need at h
  split at h
  · exact ⟨by assumption, (Option.some.inj h).symm⟩
  · cases h

/-! ## The state holds of a track -/

/-- **The check's state holds of the track** at frame `fp` on the reference memory `M`. -/
structure MInv (M : ℕ → E) (fp : ℕ) (st : MSt) (a : Track) : Prop where
  S : ∀ c, st.has c = true → a.W (fp + c)
  H : ∀ o k, st.hasH o k = true → ∀ b, (M (fp + o)).limb 0 * g ^ k = g ^ b → b < maxCells → a.W b
  ones : ∀ c, st.ones.contains c = true → M (fp + c) = 1
  sets : ∀ c l, st.sets.get? c = some l → st.has c = true ∧ M (fp + c) = word l.1 l.2

variable {M : ℕ → E} {fp : ℕ} {st st' : MSt} {a a' : Track}

/-- The track only grows. -/
def Grows (a a' : Track) : Prop := ∀ c, a.W c → a'.W c

theorem grows_add (a : Track) (P : ℕ → Prop) : Grows a (a.add P) := fun _ h => Or.inl h

theorem MInv.res (h : MInv M fp st a) (b : Bool) : MInv M fp { st with res := b } a :=
  ⟨h.S, h.H, h.ones, h.sets⟩

theorem MInv.mono (h : MInv M fp st a) (hw : Grows a a') : MInv M fp st a' :=
  ⟨fun c hc => hw _ (h.S c hc), fun o k hk b hb hm => hw _ (h.H o k hk b hb hm), h.ones, h.sets⟩

theorem MInv.add (h : MInv M fp st a) (hw : Grows a a') {c : Cell} (hc : a'.W (fp + c)) :
    MInv M fp (st.add c) a' where
  S d hd := by
    rcases MSt.has_add.mp hd with rfl | hd
    · exact hc
    · exact hw _ (h.S d hd)
  H o k hk b hb hm := hw _ (h.H o k hk b hb hm)
  ones := h.ones
  sets d l hd := ⟨MSt.has_add.mpr (Or.inr (h.sets d l hd).1), (h.sets d l hd).2⟩

theorem MInv.addH (h : MInv M fp st a) (hw : Grows a a') {o k : ℕ}
    (hk : ∀ b, (M (fp + o)).limb 0 * g ^ k = g ^ b → b < maxCells → a'.W b) :
    MInv M fp (st.addH o k) a' where
  S d hd := hw _ (h.S d hd)
  H o' k' hk' b hb hm := by
    rcases MSt.hasH_addH.mp hk' with ⟨rfl, rfl⟩ | hk'
    · exact hk b hb hm
    · exact hw _ (h.H o' k' hk' b hb hm)
  ones := h.ones
  sets d l hd := by simpa [MSt.has] using h.sets d l (by simpa using hd)

theorem MInv.addOne (h : MInv M fp st a) {c : Cell} (hc : M (fp + c) = 1) :
    MInv M fp (st.addOne c) a where
  S := h.S
  H := h.H
  ones d hd := by
    rcases MSt.ones_addOne.mp hd with rfl | hd
    · exact hc
    · exact h.ones d hd
  sets d l hd := by simpa [MSt.has] using h.sets d l (by simpa using hd)

theorem MInv.addSet (h : MInv M fp st a) {c : Cell} {l : ℕ × ℕ} (hs : st.has c = true)
    (hc : M (fp + c) = word l.1 l.2) : MInv M fp (st.addSet c l) a where
  S := h.S
  H := h.H
  ones := h.ones
  sets d l' hd := by
    simp only [MSt.addSet, NMap.get?_insert] at hd
    split at hd
    · next he => subst he; cases hd; exact ⟨hs, hc⟩
    · exact h.sets d l' hd

theorem MInv.addRun (h : MInv M fp st a) (hw : Grows a a') {b len : ℕ}
    (hc : ∀ k < len, a'.W (fp + (b + k))) : MInv M fp (st.addRun b len) a' where
  S d hd := by
    rcases MSt.has_addRun.mp hd with ⟨h1, h2⟩ | hd
    · have := hc (d - b) (by omega)
      rwa [show b + (d - b) = d by omega] at this
    · exact hw _ (h.S d hd)
  H o k hk b hb hm := hw _ (h.H o k (by simpa [MSt.hasH] using hk) b hb hm)
  ones d hd := h.ones d (by simpa using hd)
  sets d l hd := ⟨MSt.has_addRun.mpr (Or.inr (h.sets d l (by simpa using hd)).1),
    (h.sets d l (by simpa using hd)).2⟩

theorem MInv.addHRun (h : MInv M fp st a) (hw : Grows a a') {o lo len : ℕ}
    (hk : ∀ j < len, ∀ b, (M (fp + o)).limb 0 * g ^ (lo + j) = g ^ b → b < maxCells → a'.W b) :
    MInv M fp (st.addHRun o lo len) a' where
  S d hd := hw _ (h.S d (by simpa [MSt.has] using hd))
  H o' k' hk' b hb hm := by
    rcases MSt.hasH_addHRun.mp hk' with ⟨rfl, h1, h2⟩ | hk'
    · have := hk (k' - lo) (by omega) b
      rw [show lo + (k' - lo) = k' by omega] at this
      exact this hb hm
    · exact hw _ (h.H o' k' hk' b hb hm)
  ones d hd := h.ones d (by simpa using hd)
  sets d l hd := by simpa [MSt.has] using h.sets d l (by simpa using hd)

/-- Two powers of `g` below `maxCells` that agree have one exponent. -/
theorem cell_eq {x : K} {k b b' : ℕ} (h : x * g ^ k = g ^ b) (h' : x * g ^ k = g ^ b')
    (hb : b < maxCells) (hb' : b' < maxCells) : b' = b :=
  gpow_inj (lt_of_lt_of_le hb' (by unfold maxCells; norm_num))
    (lt_of_lt_of_le hb (by unfold maxCells; norm_num)) (h'.symm.trans h)

/-! ## Instructions -/

/-- The executor's instruction a labelled instruction is, as far as cells go: the same cells, a
loop's next frame at some offset, a jump table slot at some offset, a `SET` of `1` writing `1`. -/
inductive OpOf : LOp → Op → Prop
  | mulNextFrame {a b c z : ℕ} : OpOf (.mulNextFrame a b c) (.mul a b z)
  | setNextFrame {c c0 c1 z : ℕ} {k : E} : OpOf (.setNextFrame c c0 c1) (.set z k)
  | set {o : ℕ} {kv : KVal} {k : E} : OpOf (.set o kv) (.set o k)
  | xor {x y z : ℕ} : OpOf (.xor x y z) (.xor x y z)
  | mul {x y z : ℕ} : OpOf (.mul x y z) (.mul x y z)
  | deref {o1 o2 o3 : ℕ} {m : DerefMode} : OpOf (.deref o1 o2 o3 m) (.deref o1 o2 o3 m)
  | jump {c d f : ℕ} : OpOf (.jump c d f) (.jump c d f)
  | slot {x first dst o2 : ℕ} : OpOf (.slot x first dst) (.deref x o2 dst .cell)
  | keccak {m0 m1 m2 m3 tail b8 cap out : ℕ} {inOdd outOdd inOdd' outOdd' : Bool}
      {oc : KeccakOutputCells} {ins : Array ℕ} :
      (∀ i ∈ ins.toList, i = m0 ∨ i = m1 ∨ i = m2 ∨ i = m3 ∨ (tail ≤ i ∧ i < tail + 4) ∨ i = b8 ∨
        (cap ≤ i ∧ i < cap + 4)) →
      OpOf (.keccak m0 m1 m2 m3 tail b8 cap out inOdd outOdd oc)
        (.keccak ins out inOdd' outOdd' oc.cellCount)

/-- **An instruction the check accepts runs on the track**, and the track after it holds the
check's state after it. -/
theorem opIn_sound {cx : MCx} {cur : Option Atom} {o : LOp} {op : Op}
    (h : opIn cx cur st o = some st') (hop : OpOf o op) (hI : MInv M fp st a)
    (hset : ∀ c k c0 c1, op = .set c k → o = .set c (.const c0 c1) → M (fp + c) = word c0 c1)
    (hderef : ∀ o1 o2 o3 m, op = .deref o1 o2 o3 m →
      ∃ b < maxCells, (M (fp + o1)).limb 0 * g ^ o2 = g ^ b)
    (hload : ∀ o1 o2 o3, o = .deref o1 o2 o3 .cell → loadOk cx cur o1 o2 o3 = true →
      ∀ b, (M (fp + o1)).limb 0 * g ^ o2 = g ^ b → b < maxCells → a.W b ∨ a.W (fp + o3))
    (hslot : ∀ x first dst o2, o = .slot x first dst → op = .deref x o2 dst .cell →
      ∀ b, (M (fp + x)).limb 0 * g ^ o2 = g ^ b → b < maxCells → a.W b)
    (hsolve : ∀ x y z c, o = .mul x y z → cur = some c →
      (solveAtom cx true x y z c = true → M (fp + y) ≠ 0 ∨ a.W (fp + x)) ∧
        (solveAtom cx false x y z c = true → M (fp + x) ≠ 0 ∨ a.W (fp + y)))
    (hjump : ∀ c d f, op = .jump c d f → M (fp + c) ≠ 0 → ∃ k < maxCells, (M (fp + f)).limb 0 = g ^ k) :
    ∃ a', OpAt M fp a op a' ∧ MInv M fp st' a' := by
  cases hop with
  | mulNextFrame =>
      obtain ⟨hb, rfl⟩ := need_some h
      simp only [Bool.and_eq_true] at hb
      exact ⟨_, ⟨Or.inl ⟨hI.S _ hb.1, hI.S _ hb.2⟩, rfl⟩, hI.mono (grows_add _ _)⟩
  | setNextFrame =>
      cases h
      exact ⟨_, rfl, hI.mono (grows_add _ _)⟩
  | @set c kv k =>
      have hadd : MInv M fp (st.add c) (a.add (· = fp + c)) := hI.add (grows_add _ _) (Or.inr rfl)
      have hc : (st.add c).has c = true := MSt.has_add.mpr (Or.inl rfl)
      refine ⟨_, rfl, ?_⟩
      simp only [opIn] at h
      split at h
      · cases h
        have h1 := hset c k 1 0 rfl rfl
        exact (hadd.addOne (h1.trans (by rw [word, K.ofBits_one, K.ofBits_zero, ← ofK_eq_ofLimbs,
          ofK_one]))).addSet (by simpa [MSt.has] using hc) h1
      · cases h
        exact hadd.addSet hc (hset c k _ _ rfl rfl)
      · cases h
        exact hadd
  | xor =>
      obtain ⟨hb, rfl⟩ := need_some h
      simp only [Bool.and_eq_true] at hb
      exact ⟨_, ⟨hI.S _ hb.1, hI.S _ hb.2, rfl⟩, hI.add (grows_add _ _) (Or.inr rfl)⟩
  | @mul x y z =>
      obtain ⟨hb, rfl⟩ := need_some h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hb
      have hnz : ∀ left, solveOk cx st cur left x y z = true →
          M (fp + (if left then y else x)) ≠ 0 ∨ a.W (fp + (if left then x else y)) := by
        intro left hs
        simp only [solveOk, Bool.or_eq_true, Option.any_eq_true] at hs
        rcases hs with hs | ⟨c, hc, hs⟩
        · rw [hI.ones _ hs]; exact Or.inl one_ne_zero
        · cases left
          · exact (hsolve x y z c rfl hc).2 hs
          · exact (hsolve x y z c rfl hc).1 hs
      refine ⟨_, ⟨?_, rfl⟩, ?_⟩
      · rcases hb with (⟨hx, hy⟩ | ⟨⟨hz, hy⟩, hs⟩) | ⟨⟨hz, hx⟩, hs⟩
        · exact Or.inl ⟨hI.S _ hx, hI.S _ hy⟩
        · rcases hnz true hs with h0 | hw
          · exact Or.inr (Or.inr ⟨hI.S _ hz, hI.S _ hy, h0⟩)
          · exact Or.inl ⟨hw, hI.S _ hy⟩
        · rcases hnz false hs with h0 | hw
          · exact Or.inr (Or.inl ⟨hI.S _ hz, hI.S _ hx, h0⟩)
          · exact Or.inl ⟨hI.S _ hx, hw⟩
      · have g1 : Grows a (a.add fun c ↦ c = fp + x ∨ c = fp + y ∨ c = fp + z) := grows_add _ _
        exact ((hI.add g1 (Or.inr (Or.inl rfl))).add (fun _ h => h) (Or.inr (Or.inr (Or.inl rfl)))).add
          (fun _ h => h) (Or.inr (Or.inr (Or.inr rfl)))
  | @deref o1 o2 o3 m =>
      simp only [opIn] at h
      split at h
      · cases h
      next h1 =>
      simp only [Bool.not_eq_true', Bool.not_eq_false] at h1
      obtain ⟨b, hb, hbm⟩ := hderef o1 o2 o3 m rfl
      have hslot1 : ∀ {a' : Track}, a'.W b → ∀ b', (M (fp + o1)).limb 0 * g ^ o2 = g ^ b' →
          b' < maxCells → a'.W b' := fun hw b' hm hb' => cell_eq hbm hm hb hb' ▸ hw
      cases m with
      | cell =>
          refine ⟨_, ⟨hI.S _ h1, b, hb, hbm, rfl⟩, ?_⟩
          have g1 := grows_add a fun c ↦ (a.W b ∨ a.W (fp + o3)) ∧ (c = b ∨ c = fp + o3)
          cases h3 : st.has o3
          · cases hH : st.hasH o1 o2
            · cases hL : loadOk cx cur o1 o2 o3
              · simp only [h3, hH, hL, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
                subst h
                exact hI.mono g1
              · simp only [h3, hH, hL, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
                subst h
                have hw := hload o1 o2 o3 rfl hL b hbm hb
                exact (hI.add g1 (Or.inr ⟨hw, Or.inr rfl⟩)).addH (fun _ h => h)
                  (hslot1 (Or.inr ⟨hw, Or.inl rfl⟩))
            · simp only [h3, hH, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
              subst h
              exact hI.add g1 (Or.inr ⟨Or.inl (hI.H _ _ hH b hbm hb), Or.inr rfl⟩)
          · simp only [h3, ↓reduceIte, Option.some.injEq] at h
            subst h
            exact hI.addH g1 (hslot1 (Or.inr ⟨Or.inr (hI.S _ h3), Or.inl rfl⟩))
      | pc =>
          cases h
          exact ⟨_, ⟨hI.S _ h1, b, hb, hbm, rfl⟩, hI.addH (grows_add _ _) (hslot1 (Or.inr rfl))⟩
      | fp =>
          cases h
          exact ⟨_, ⟨hI.S _ h1, b, hb, hbm, rfl⟩, hI.addH (grows_add _ _) (hslot1 (Or.inr rfl))⟩
  | jump =>
      obtain ⟨hb, rfl⟩ := need_some h
      simp only [Bool.and_eq_true] at hb
      exact ⟨a, ⟨hI.S _ hb.1.1, hI.S _ hb.1.2, hI.S _ hb.2, hjump _ _ _ rfl, rfl⟩, hI⟩
  | @slot x first dst o2 =>
      obtain ⟨hb, rfl⟩ := need_some h
      obtain ⟨b, hb', hbm⟩ := hderef x o2 dst .cell rfl
      have hw := hslot x first dst o2 rfl rfl b hbm hb'
      exact ⟨_, ⟨hI.S _ hb, b, hb', hbm, rfl⟩,
        hI.add (grows_add _ _) (Or.inr ⟨Or.inl hw, Or.inr rfl⟩)⟩
  | @keccak m0 m1 m2 m3 tail b8 cap out inOdd outOdd inOdd' outOdd' oc ins hins =>
      obtain ⟨hb, rfl⟩ := need_some h
      simp only [Bool.and_eq_true, MSt.hasRun_iff] at hb
      obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, ht⟩, h8⟩, hc⟩ := hb
      refine ⟨_, ⟨fun i hi => ?_, rfl⟩, hI.addRun (grows_add _ _) fun k hk => Or.inr ⟨k, hk, rfl⟩⟩
      rcases hins i hi with rfl | rfl | rfl | rfl | ⟨i1, i2⟩ | rfl | ⟨i1, i2⟩
      · exact hI.S _ h0
      · exact hI.S _ h1
      · exact hI.S _ h2
      · exact hI.S _ h3
      · have := ht (i - tail) (by omega)
        rw [show tail + (i - tail) = i by omega] at this
        exact hI.S _ this
      · exact hI.S _ h8
      · have := hc (i - cap) (by omega)
        rw [show cap + (i - cap) = i by omega] at this
        exact hI.S _ this

/-! ## Hints -/

/-- A destination before layout, the executor's. -/
def destOf : BitsDest → LeanVM.Prover.Exec.BitsDest
  | .stack b => .stack b
  | .heap p => .heap p

/-- The executor's hint a hint before layout is, as far as cells go (`resolveHint`). -/
inductive HintOf : LHint → LeanVM.Prover.Exec.Hint → Prop
  | nextFrameAddress {o : ℕ} : HintOf .nextFrameAddress (.frameAddress o)
  | loopConst {ptr : Cell} {f : String} {n tail size : ℕ} :
      HintOf (.allocLoopFrames ptr f (.constant n) tail) (.alloc ptr size)
  | loopBound {ptr cell : Cell} {f : String} {start tail size si tail' : ℕ} {k : K} :
      HintOf (.allocLoopFrames ptr f (.bound cell start) tail) (.allocFrames ptr size cell k tail')
  | allocFrame {ptr : Cell} {f : String} {size : ℕ} : HintOf (.allocFrame ptr f) (.alloc ptr size)
  | allocFrameSel {ptr sel : Cell} {fs : List String} {sizes : List ℕ} :
      HintOf (.allocFrameSel ptr sel fs) (.allocArm ptr sel sizes)
  | frameAddress {o o' : ℕ} : HintOf (.resolved (.frameAddress o)) (.frameAddress o')
  | allocFrames {ptr size bound si tail size' tail' : ℕ} {k : K} :
      HintOf (.resolved (.allocFrames ptr size bound si tail)) (.allocFrames ptr size' bound k tail')
  | alloc {ptr size size' : ℕ} : HintOf (.resolved (.alloc ptr size)) (.alloc ptr size')
  | allocDyn {ptr size : ℕ} : HintOf (.resolved (.allocDyn ptr size)) (.allocDyn ptr size)
  | allocSel {ptr sel : ℕ} {sizes sizes' : List ℕ} :
      HintOf (.resolved (.allocSel ptr sel sizes)) (.allocArm ptr sel sizes')
  | witnessStack {s : String} {base len : ℕ} :
      HintOf (.resolved (.witnessStack s base len)) (.witnessStack s base len)
  | witnessHeap {s : String} {ptr lo len : ℕ} :
      HintOf (.resolved (.witnessHeap s ptr lo len)) (.witnessHeap s ptr lo len)
  | log2Ceil {bits : BitsDest} {dst nbits floor : ℕ} :
      HintOf (.resolved (.log2Ceil bits dst nbits floor)) (.log2Ceil (destOf bits) dst nbits floor)
  | bitDecompose {v : ℕ} {bits : BitsDest} {n : ℕ} :
      HintOf (.resolved (.bitDecompose v bits n)) (.bitDecompose v (destOf bits) n)
  | bitDecomposeExp {v : ℕ} {bits : BitsDest} {n : ℕ} :
      HintOf (.resolved (.bitDecomposeExp v bits n)) (.bitDecomposeExp v (destOf bits) n)
  | digitDecomposeExp {v : ℕ} {d : BitsDest} {nbits nd db st : ℕ} {sc : Option ℕ} :
      HintOf (.resolved (.digitDecomposeExp v d nbits nd db st sc))
        (.digitDecomposeExp v (destOf d) nbits nd db st sc)
  | windowsExp {v : ℕ} {d : BitsDest} {skip start width count : ℕ} :
      HintOf (.resolved (.windowsExp v d skip start width count))
        (.windowsExp v (destOf d) skip start width count)
  | fieldLimbs {v base len : ℕ} : HintOf (.resolved (.fieldLimbs v base len)) (.fieldLimbs v base len)
  | inverse {v dst : ℕ} : HintOf (.resolved (.inverse v dst)) (.inverse v dst)
  | cellAddress {ptr cell : ℕ} : HintOf (.resolved (.cellAddress ptr cell)) (.cellAddress ptr cell)

theorem grows_alloc (a : Track) (p n : ℕ) : Grows a (a.alloc p n) := fun _ h => Or.inl h

theorem grows_pop_addRun (a : Track) (name : String) (b len : ℕ) :
    Grows a ((a.pop name).addRun b len) := fun _ h => Or.inl h

/-- The cells of a run written through a pointer cell holding `g^b`. -/
theorem slot_run {a' : Track} {c b pos len : ℕ} (hM : M c = ofK (g ^ b))
    (hlt : ∀ j < len, b + pos + j < maxCells)
    (hw : ∀ j < len, a'.W (b + pos + j)) :
    ∀ j < len, ∀ b', (M c).limb 0 * g ^ (pos + j) = g ^ b' → b' < maxCells → a'.W b' := by
  intro j hj b' hm hb'
  rw [hM, show (ofK (g ^ b)).limb 0 = g ^ b by simp, ← pow_add, ← add_assoc] at hm
  have e := gpow_inj (lt_of_lt_of_le (hlt j hj) (by unfold maxCells; norm_num))
    (lt_of_lt_of_le hb' (by unfold maxCells; norm_num)) hm
  rw [← e]
  exact hw j hj

/-- A hint's run through `destIn`: the state after it holds of the track the executor's hint
leaves, its run written. -/
theorem destIn_sound {d : BitsDest} {pos len b : ℕ} (hd : destIn st d pos len = some st')
    (hI : MInv M fp st a) (hg : Grows a a') (hD : DestA M a fp b (destOf d))
    (hlt : ∀ j < len, b + pos + j < maxCells) (hw : ∀ j < len, a'.W (b + pos + j)) :
    MInv M fp st' a' := by
  cases d with
  | stack base =>
      cases hd
      simp only [destOf, DestA] at hD
      subst hD
      exact hI.addRun hg fun k hk => by simpa [Nat.add_assoc] using hw k hk
  | heap ptr =>
      simp only [destIn] at hd
      split at hd
      · cases hd
        simp only [destOf, DestA, PtrA] at hD
        exact hI.addHRun hg (slot_run hD.2.1 hlt hw)
      · cases hd

/-- Every cell `b + j`, `j < len`, of a run below `U ≤ maxCells`. -/
theorem runA_lt {vs : List E} {U b : ℕ} (h : RunA M U b vs) : ∀ j < vs.length, b + j < maxCells :=
  fun j hj => lt_of_lt_of_le (h j hj).1 (h j hj).2.1

/-- **A hint the check accepts**: the track the executor's hint leaves holds the check's state
after it. -/
theorem lhintIn_sound {C : LeanVM.Prover.Exec.Ctx} {U : ℕ} {cx : MCx} {fired : List Core.Hint} {h : LHint}
    {h' : LeanVM.Prover.Exec.Hint} (hr : lhintIn cx fired st h = some st') (hh : HintOf h h')
    (hI : MInv M fp st a) (hat : HintAt C M U fp a h' a') : MInv M fp st' a' := by
  cases hh with
  | nextFrameAddress => cases hr; obtain ⟨-, rfl⟩ := hat; exact hI
  | loopConst =>
      cases hr; obtain ⟨-, rfl⟩ := hat; exact (hI.res true).add (grows_alloc _ _ _) (Or.inr rfl)
  | loopBound =>
      obtain ⟨-, rfl⟩ := need_some hr
      obtain ⟨_, _, -, -, -, -, -, rfl⟩ := hat
      exact (hI.res true).add (grows_alloc _ _ _) (Or.inr rfl)
  | allocFrame =>
      cases hr; obtain ⟨-, rfl⟩ := hat; exact (hI.res true).add (grows_alloc _ _ _) (Or.inr rfl)
  | allocFrameSel =>
      obtain ⟨-, rfl⟩ := need_some hr
      obtain ⟨_, _, -, -, -, rfl⟩ := hat
      exact (hI.res true).add (grows_alloc _ _ _) (Or.inr rfl)
  | frameAddress => cases hr; obtain ⟨-, rfl⟩ := hat; exact hI
  | allocFrames =>
      obtain ⟨-, rfl⟩ := need_some hr
      obtain ⟨_, _, -, -, -, -, -, rfl⟩ := hat
      exact hI.add (grows_alloc _ _ _) (Or.inr rfl)
  | alloc => cases hr; obtain ⟨-, rfl⟩ := hat; exact hI.add (grows_alloc _ _ _) (Or.inr rfl)
  | allocDyn =>
      obtain ⟨-, rfl⟩ := need_some hr
      obtain ⟨_, -, -, rfl⟩ := hat
      exact hI.add (grows_alloc _ _ _) (Or.inr rfl)
  | allocSel =>
      obtain ⟨-, rfl⟩ := need_some hr
      obtain ⟨_, _, -, -, -, rfl⟩ := hat
      exact hI.add (grows_alloc _ _ _) (Or.inr rfl)
  | @witnessStack s base len =>
      cases hr
      obtain ⟨e, -, he, -, -, rfl⟩ := hat
      exact hI.addRun (grows_pop_addRun _ _ _ _) fun k hk => Or.inr ⟨by omega, by omega⟩
  | @witnessHeap s ptr lo len =>
      obtain ⟨-, rfl⟩ := need_some hr
      obtain ⟨b, e, hP, -, he, -, hR, rfl⟩ := hat
      refine hI.addHRun (grows_pop_addRun _ _ _ _) (slot_run hP.2.1 (fun j hj => ?_) fun j hj => ?_)
      · exact runA_lt hR j (he ▸ hj)
      · exact Or.inr ⟨by omega, by omega⟩
  | log2Ceil =>
      obtain ⟨-, rfl⟩ := need_some hr
      obtain ⟨_, -, -, -, -, -, -, rfl⟩ := hat
      exact hI.add (grows_add _ _) (Or.inr rfl)
  | bitDecompose =>
      simp only [lhintIn, rhintIn] at hr
      split at hr
      · obtain ⟨-, -, b, hD, hR, rfl⟩ := hat
        exact destIn_sound (pos := 0) hr hI (grows_add _ _) hD
          (fun j hj => by simpa using runA_lt hR j (by simpa using hj))
          fun j hj => Or.inr ⟨by omega, by omega⟩
      · cases hr
  | bitDecomposeExp =>
      simp only [lhintIn, rhintIn] at hr
      split at hr
      · obtain ⟨-, -, _, b, -, -, -, hD, hR, rfl⟩ := hat
        exact destIn_sound (pos := 0) hr hI (grows_add _ _) hD
          (fun j hj => by simpa using runA_lt hR j (by simpa using hj))
          fun j hj => Or.inr ⟨by omega, by omega⟩
      · cases hr
  | digitDecomposeExp =>
      simp only [lhintIn, rhintIn] at hr
      split at hr
      · obtain ⟨-, -, _, _, b, -, -, -, -, hD, hR, rfl⟩ := hat
        exact destIn_sound (pos := 0) hr hI (grows_add _ _) hD
          (fun j hj => by simpa using runA_lt hR j (by simpa using hj))
          fun j hj => Or.inr ⟨by omega, by omega⟩
      · cases hr
  | windowsExp =>
      simp only [lhintIn, rhintIn] at hr
      split at hr
      · obtain ⟨-, -, b, hD, -, hR, rfl⟩ := hat
        exact destIn_sound hr hI (grows_add _ _) hD
          (fun j hj => by simpa using runA_lt hR j (by simpa using hj))
          fun j hj => Or.inr ⟨by omega, by omega⟩
      · cases hr
  | fieldLimbs =>
      obtain ⟨-, rfl⟩ := need_some hr
      obtain ⟨-, -, -, rfl⟩ := hat
      exact hI.addRun (grows_add _ _) fun k hk => Or.inr ⟨by omega, by omega⟩
  | inverse =>
      obtain ⟨-, rfl⟩ := need_some hr
      obtain ⟨-, -, -, -, rfl⟩ := hat
      exact hI.add (grows_add _ _) (Or.inr rfl)
  | cellAddress =>
      cases hr
      obtain ⟨-, -, -, -, rfl⟩ := hat
      exact hI.add (grows_add _ _) (Or.inr rfl)

/-- **A load done has its heap slot written**: a store wrote it, or the read found it written. -/
theorem finish_slot {cx : MCx} {d p : V} {off : ℕ} (h : finish cx st = some st')
    (hc : st.cur = some (.load d p off)) : ∃ x, slotOf cx p off = some x ∧ st.hasH x.1 x.2 = true := by
  unfold finish at h
  rw [hc] at h
  have hb := ((Bool.and_eq_true _ _).mp (need_some h).1).2
  rw [Option.any_eq_true] at hb
  exact hb

/-- **The inputs a hint the check accepts reads are on the track**: what `HintAt` needs written,
given the check's state holds. For a `log2Ceil` over heap bits: written slots, or a core
`log2Ceil` firing with it on the same pointer cell (then (a) gives the bits). -/
def HintReads (cx : MCx) (fired : List Core.Hint) (M : ℕ → E) (fp : ℕ) (a : Track) :
    LeanVM.Prover.Exec.Hint → Prop
  | .allocFrames _ _ stop _ _ => a.W (fp + stop)
  | .allocDyn _ size => a.W (fp + size)
  | .allocArm _ sel _ => a.W (fp + sel)
  | .witnessHeap _ ptr _ _ => a.W (fp + ptr)
  | .log2Ceil (.stack base) _ nbits _ => ∀ j < nbits, a.W (fp + base + j)
  | .log2Ceil (.heap ptr) _ nbits _ => a.W (fp + ptr) ∧
      ((∀ j < nbits, ∀ b, (M (fp + ptr)).limb 0 * g ^ j = g ^ b → b < maxCells → a.W b) ∨
        bitsFired cx fired ptr nbits = true)
  | .bitDecompose v d _ => a.W (fp + v) ∧ ∀ ptr, d = .heap ptr → a.W (fp + ptr)
  | .bitDecomposeExp v d _ => a.W (fp + v) ∧ ∀ ptr, d = .heap ptr → a.W (fp + ptr)
  | .digitDecomposeExp v d _ _ _ _ sc => a.W (fp + v) ∧ (∀ c ∈ sc, a.W (fp + c)) ∧
      ∀ ptr, d = .heap ptr → a.W (fp + ptr)
  | .windowsExp v d .. => a.W (fp + v) ∧ ∀ ptr, d = .heap ptr → a.W (fp + ptr)
  | .fieldLimbs v _ _ => a.W (fp + v)
  | .inverse v _ => a.W (fp + v)
  | _ => True

theorem destIn_ptr {d : BitsDest} {pos len : ℕ} (hd : destIn st d pos len = some st')
    (hI : MInv M fp st a) : ∀ ptr, destOf d = .heap ptr → a.W (fp + ptr) := by
  intro ptr hp
  cases d with
  | stack => cases hp
  | heap p =>
      cases hp
      simp only [destIn] at hd
      split at hd
      · exact hI.S _ ‹_›
      · cases hd

theorem bitsOk_fired {cx : MCx} {fired : List Core.Hint} {ptr nbits : ℕ}
    (h : bitsOk cx st fired ptr nbits = true) :
    (∀ j < nbits, st.hasH ptr j = true) ∨
      (st.cq.length ≤ st.bq.length ∧ bitsFired cx fired ptr nbits = true) := by
  simp only [bitsOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  exact h

/-- **What a hint the check accepts reads is written** on a track the check's state holds of. -/
theorem lhintIn_reads {cx : MCx} {fired : List Core.Hint} {h : LHint}
    {h' : LeanVM.Prover.Exec.Hint} (hr : lhintIn cx fired st h = some st') (hh : HintOf h h')
    (hI : MInv M fp st a) : HintReads cx fired M fp a h' := by
  cases hh with
  | loopBound => exact hI.S _ (need_some hr).1
  | allocFrameSel => exact hI.S _ (need_some hr).1
  | allocFrames => exact hI.S _ (need_some hr).1
  | allocDyn => exact hI.S _ (need_some hr).1
  | allocSel => exact hI.S _ (need_some hr).1
  | witnessHeap => exact hI.S _ (need_some hr).1
  | @log2Ceil bits dst nbits floor =>
      have hb := (need_some hr).1
      cases bits with
      | stack base =>
          intro j hj
          have := MSt.hasRun_iff.mp hb j hj
          simpa [Nat.add_assoc] using hI.S _ this
      | heap ptr =>
          simp only [Bool.and_eq_true] at hb
          refine ⟨hI.S _ hb.1, ?_⟩
          rcases bitsOk_fired hb.2 with hk | hk
          · exact Or.inl fun j hj b hm hb' => hI.H _ _ (hk j hj) b hm hb'
          · exact Or.inr hk.2
  | bitDecompose =>
      simp only [lhintIn, rhintIn] at hr
      split at hr
      · exact ⟨hI.S _ ‹_›, destIn_ptr hr hI⟩
      · cases hr
  | bitDecomposeExp =>
      simp only [lhintIn, rhintIn] at hr
      split at hr
      · exact ⟨hI.S _ ‹_›, destIn_ptr hr hI⟩
      · cases hr
  | digitDecomposeExp =>
      simp only [lhintIn, rhintIn] at hr
      split at hr
      · next hb =>
        simp only [Bool.and_eq_true, Option.all_eq_true] at hb
        exact ⟨hI.S _ hb.1, fun c hc => hI.S _ (hb.2 c hc), destIn_ptr hr hI⟩
      · cases hr
  | windowsExp =>
      simp only [lhintIn, rhintIn] at hr
      split at hr
      · exact ⟨hI.S _ ‹_›, destIn_ptr hr hI⟩
      · cases hr
  | fieldLimbs => exact hI.S _ (need_some hr).1
  | inverse => exact hI.S _ (need_some hr).1
  | _ => trivial

/-- **Hints in order**: the track the executor's hints leave holds the check's state after them. -/
theorem hintsIn_sound {C : LeanVM.Prover.Exec.Ctx} {U : ℕ} {cx : MCx} {fired : List Core.Hint}
    {hs : List LHint} {hs' : List LeanVM.Prover.Exec.Hint} (h2 : List.Forall₂ HintOf hs hs') :
    ∀ {st st' : MSt} {a a' : Track}, hs.foldlM (lhintIn cx fired) st = some st' →
      MInv M fp st a → HintsAt C M U fp a hs' a' → MInv M fp st' a' := by
  induction h2 with
  | nil =>
      intro st st' a a' hf hI hat
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hf
      subst hf
      simp only [HintsAt] at hat
      subst hat
      exact hI
  | cons hh _ ih =>
      intro st st' a a' hf hI hat
      obtain ⟨a1, hat1, hats⟩ := hat
      rw [List.foldlM_cons] at hf
      cases e : lhintIn cx fired st _ with
      | none => rw [e] at hf; cases hf
      | some st1 =>
          rw [e] at hf
          exact ih hf (lhintIn_sound e hh hI hat1) hats

/-! ## Joins and atoms done -/

theorem nmap_foldInsert {d : ℕ} : ∀ (l : List ℕ) (S : NMap Unit),
    (l.foldl (fun m c => m.insert c ()) S).contains d = true ↔ d ∈ l ∨ S.contains d = true
  | [], S => by simp
  | c :: l, S => by
      rw [List.foldl_cons, nmap_foldInsert l]
      simp only [NMap.contains, NMap.get?_insert, List.mem_cons]
      by_cases h : d = c <;> simp [h]

theorem pmap_foldInsert {d : ℕ × ℕ} : ∀ (l : List (ℕ × ℕ)) (H : PMap Unit),
    (l.foldl (fun m c => m.insert c ()) H).contains d = true ↔ d ∈ l ∨ H.contains d = true
  | [], H => by simp
  | c :: l, H => by
      rw [List.foldl_cons, pmap_foldInsert l]
      simp only [PMap.contains, PMap.get?_insert, List.mem_cons]
      by_cases h : d = c <;> simp [h]

/-- **A join's state holds of a track** that the state before the branch and the state at the end
of the way taken hold of. -/
theorem joinAll_sound {base w : MSt} {ws : List MSt} (hb : MInv M fp base a) (hw : w ∈ ws)
    (hwI : MInv M fp w a) : MInv M fp (joinAll base ws) a := by
  cases ws with
  | nil => exact hb
  | cons w0 rest =>
      simp only [joinAll]
      refine ⟨fun c hc => ?_, fun o k hk => ?_, fun c hc => ?_, fun c l hl =>
        ⟨(nmap_foldInsert _ _).mpr (Or.inr (hb.sets c l hl).1), (hb.sets c l hl).2⟩⟩
      · rcases (nmap_foldInsert _ _).mp hc with hc | hc
        · simp only [List.mem_filter, List.all_eq_true] at hc
          exact hwI.S c (hc.2 w hw)
        · exact hb.S c hc
      · rcases (pmap_foldInsert _ _).mp hk with hk | hk
        · simp only [List.mem_filter, List.all_eq_true] at hk
          exact hwI.H o k (hk.2 w hw)
        · exact hb.H o k hk
      · rcases (nmap_foldInsert _ _).mp hc with hc | hc
        · simp only [List.mem_filter, List.all_eq_true] at hc
          exact hwI.ones c (hc.2 w hw)
        · exact hb.ones c hc

/-- **The names invariant**: once the check is done with a core atom but a hint, every value the
atom names held in a cell has that cell written. -/
theorem finish_names {cx : MCx} {at' : Atom} (h : finish cx st = some st') (hc : st.cur = some at')
    (hh : ∀ x, at' ≠ .hint x) : ∀ v ∈ Memory.atomNames at', ∀ c, vcell cx.locs v = some c → st.has c = true := by
  intro v hv c hvc
  unfold finish at h
  rw [hc] at h
  have hn : namesIn cx st (Memory.atomNames at') = true := by
    cases at' with
    | hint x => exact absurd rfl (hh x)
    | load d p off => exact ((Bool.and_eq_true _ _).mp (need_some h).1).1
    | _ => exact (need_some h).1
  simp only [namesIn, List.all_eq_true] at hn
  have := hn v hv
  rw [hvc] at this
  exact this

/-- **The names invariant at a hint**: the core hints firing with an instruction have their
values' cells written once they fired, each placed as the hint pairing with it (`firedOk`), and
the `HeapBuf` hints fired join their queue, paired. -/
theorem fire_names {cx : MCx} {hs : List LHint} (h : fire cx st hs = some st') :
    ∃ st1, hs.foldlM (lhintIn cx (st.hq.take (hs.countP isCoreHint))) st = some st1 ∧
      pairBufs cx (firedSt st st1 hs) = some st' ∧
      firedOk cx hs (st.hq.take (hs.countP isCoreHint)) = true ∧
      ∀ x ∈ st.hq.take (hs.countP isCoreHint), ∀ v ∈ Memory.hintUses x, ∀ c,
        vcell cx.locs v = some c → st1.has c = true := by
  dsimp only [fire] at h
  split at h
  · cases h
  split at h
  · next st1 hf =>
    split at h
    · next hok =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
      refine ⟨st1, hf, h, hok.2, fun x hx v hv c hvc => ?_⟩
      have := hok.1.2 x hx
      simp only [namesIn, List.all_eq_true] at this
      have := this v hv
      rw [hvc] at this
      exact this
    · cases h
  · cases h

/-! ## The cells of the atom an instruction is of -/

/-- A `DEREF` the check ties to a core load: the load's destination is in its destination cell,
its pointer in its pointer cell (or shifted from it) and its offset the instruction's. -/
theorem loadOk_cells {cx : MCx} {c : Atom} {o1 o2 o3 : Cell} (h : loadOk cx (some c) o1 o2 o3 = true) :
    ∃ d p off, c = .load d p off ∧ vcell cx.locs d = some o3 ∧
      ((cx.locs[p]? = some (.cell o1) ∧ o2 = off) ∨
        ∃ ex, cx.locs[p]? = some (.shifted o1 ex) ∧ o2 = ex + off) := by
  cases c with
  | load d p off =>
      simp only [loadOk, isCell, Bool.and_eq_true, beq_iff_eq] at h
      refine ⟨d, p, off, rfl, h.1, ?_⟩
      have h2 := h.2
      split at h2
      · next n e => simp only [Bool.and_eq_true, beq_iff_eq] at h2; exact Or.inl ⟨by rw [e, h2.1], h2.2⟩
      · next n ex e => simp only [Bool.and_eq_true, beq_iff_eq] at h2; exact Or.inr ⟨ex, by rw [e, h2.1], h2.2⟩
      · cases h2
  | _ => simp [loadOk] at h

/-- A `MUL x · y = z` the check solves through a core atom: a `mul d a b` on `z = d`, `x = a`,
`y = b`, or (solving `y`) a range check's `k = x · y`. -/
theorem solveAtom_cells {cx : MCx} {left : Bool} {x y z : Cell} {c : Atom}
    (h : solveAtom cx left x y z c = true) :
    (∃ d a b, c = .mul d a b ∧ vcell cx.locs d = some z ∧ vcell cx.locs a = some x ∧
      vcell cx.locs b = some y) ∨
    (left = false ∧ ∃ xv yv t1 t2 k, c = .rangeCheck xv yv t1 t2 k ∧ vcell cx.locs xv = some x ∧
      vcell cx.locs yv = some y ∧ vcell cx.locs k = some z) := by
  cases c with
  | mul d a b =>
      simp only [solveAtom, isCell, Bool.and_eq_true, beq_iff_eq] at h
      exact Or.inl ⟨d, a, b, rfl, h.1.1, h.1.2, h.2⟩
  | rangeCheck xv yv t1 t2 k =>
      simp only [solveAtom, isCell, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
        Bool.not_true] at h
      exact Or.inr ⟨h.1.1.1, xv, yv, t1, t2, k, rfl, h.1.1.2, h.1.2, h.2⟩
  | _ => simp [solveAtom] at h

/-! ## `HeapBuf` pairs -/

/-- Cell `n` of the frame at `fp` holds `g^k`. -/
def powAt (M : ℕ → E) (fp n k : ℕ) : Bool := decide (M (fp + n) = ofK (g ^ k))

/-- A cell the check knows a `SET` wrote `g^k` into holds `g^k`. -/
theorem MInv.setPow_pow (h : MInv M fp st a) {n k : ℕ} (hk : k < u32Bound)
    (hs : setPow st.sets n k = true) : powAt M fp n k = true := by
  simp only [setPow, beq_iff_eq] at hs
  have hw := (h.sets n _ hs).2
  simp only [word, K.ofBits_toNat, K.ofBits_zero, ← ofK_eq_ofLimbs] at hw
  rw [gpowK_eq (lt_of_lt_of_le hk (by unfold u32Bound u128Bound; norm_num))] at hw
  unfold powAt
  rw [hw]
  exact decide_eq_true rfl

/-- **A `HeapBuf` pair the check accepts holds of the memory**: its folded constant size's cell
holds `g^k`. -/
theorem MInv.bufFor (h : MInv M fp st a) {locs : VMap Loc} {ch : Core.Hint} {rh : RHint}
    (hb : bufForB locs (setPow st.sets) ch rh = true) : bufForB locs (powAt M fp) ch rh = true :=
  bufForB_mono hb fun _ _ hk hs => h.setPow_pow hk hs

/-- The pairs `pairQ` accepted: each `HeapBuf` hint fired with the core `HeapBuf` atom it is
paired with, by position, both queues' leftovers after them. -/
theorem pairQ_pairs {locs : VMap Loc} {sets : NMap (ℕ × ℕ)} :
    ∀ {bq : List RHint} {cq : List Core.Hint} {q}, pairQ locs sets bq cq = some q →
      ∀ i, i < bq.length → i < cq.length → ∀ rh ch, bq[i]? = some rh → cq[i]? = some ch →
        bufForB locs (setPow sets) ch rh = true
  | [], _, _, _, i, h1, _, _, _, _, _ => absurd h1 (by simp)
  | _ :: _, [], _, _, i, _, h2, _, _, _, _ => absurd h2 (by simp)
  | rh' :: bq, ch' :: cq, q, h, i, h1, h2, rh, ch, hr, hc => by
      simp only [pairQ] at h
      split at h
      · next hf =>
        cases i with
        | zero => simp at hr hc; subst hr; subst hc; exact hf
        | succ i =>
            exact pairQ_pairs h i (by simp at h1; omega) (by simp at h2; omega) rh ch
              (by simpa using hr) (by simpa using hc)
      · cases h

/-- info: 'LeanVM.Compiler.opIn_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms opIn_sound

/-- info: 'LeanVM.Compiler.lhintIn_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lhintIn_sound

/-- info: 'LeanVM.Compiler.hintsIn_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hintsIn_sound

/-- info: 'LeanVM.Compiler.joinAll_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joinAll_sound

end
end LeanVM.Compiler
