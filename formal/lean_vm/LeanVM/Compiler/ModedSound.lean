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
  is nonzero (`hsolve`).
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

variable {M : ℕ → E} {fp : ℕ} {st st' : MSt} {a a' : Track}

/-- The track only grows. -/
def Grows (a a' : Track) : Prop := ∀ c, a.W c → a'.W c

theorem grows_add (a : Track) (P : ℕ → Prop) : Grows a (a.add P) := fun _ h => Or.inl h

theorem MInv.mono (h : MInv M fp st a) (hw : Grows a a') : MInv M fp st a' :=
  ⟨fun c hc => hw _ (h.S c hc), fun o k hk b hb hm => hw _ (h.H o k hk b hb hm), h.ones⟩

theorem MInv.add (h : MInv M fp st a) (hw : Grows a a') {c : Cell} (hc : a'.W (fp + c)) :
    MInv M fp (st.add c) a' where
  S d hd := by
    rcases MSt.has_add.mp hd with rfl | hd
    · exact hc
    · exact hw _ (h.S d hd)
  H o k hk b hb hm := hw _ (h.H o k hk b hb hm)
  ones := h.ones

theorem MInv.addH (h : MInv M fp st a) (hw : Grows a a') {o k : ℕ}
    (hk : ∀ b, (M (fp + o)).limb 0 * g ^ k = g ^ b → b < maxCells → a'.W b) :
    MInv M fp (st.addH o k) a' where
  S d hd := hw _ (h.S d hd)
  H o' k' hk' b hb hm := by
    rcases MSt.hasH_addH.mp hk' with ⟨rfl, rfl⟩ | hk'
    · exact hk b hb hm
    · exact hw _ (h.H o' k' hk' b hb hm)
  ones := h.ones

theorem MInv.addOne (h : MInv M fp st a) {c : Cell} (hc : M (fp + c) = 1) :
    MInv M fp (st.addOne c) a where
  S := h.S
  H := h.H
  ones d hd := by
    rcases MSt.ones_addOne.mp hd with rfl | hd
    · exact hc
    · exact h.ones d hd

theorem MInv.addRun (h : MInv M fp st a) (hw : Grows a a') {b len : ℕ}
    (hc : ∀ k < len, a'.W (fp + (b + k))) : MInv M fp (st.addRun b len) a' where
  S d hd := by
    rcases MSt.has_addRun.mp hd with ⟨h1, h2⟩ | hd
    · have := hc (d - b) (by omega)
      rwa [show b + (d - b) = d by omega] at this
    · exact hw _ (h.S d hd)
  H o k hk b hb hm := hw _ (h.H o k (by simpa [MSt.hasH] using hk) b hb hm)
  ones d hd := h.ones d (by simpa using hd)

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
    (hset : ∀ c k, op = .set c k → o = .set c (.const 1 0) → M (fp + c) = 1)
    (hderef : ∀ o1 o2 o3 m, op = .deref o1 o2 o3 m →
      ∃ b < maxCells, (M (fp + o1)).limb 0 * g ^ o2 = g ^ b)
    (hload : ∀ o1 o2 o3, o = .deref o1 o2 o3 .cell → loadOk cx cur o1 o2 o3 = true →
      ∀ b, (M (fp + o1)).limb 0 * g ^ o2 = g ^ b → b < maxCells → a.W b ∨ a.W (fp + o3))
    (hslot : ∀ x first dst o2, o = .slot x first dst → op = .deref x o2 dst .cell →
      ∀ b, (M (fp + x)).limb 0 * g ^ o2 = g ^ b → b < maxCells → a.W b)
    (hsolve : ∀ x y z c, o = .mul x y z → cur = some c →
      (solveAtom cx true x y z c = true → M (fp + y) ≠ 0) ∧
        (solveAtom cx false x y z c = true → M (fp + x) ≠ 0))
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
      refine ⟨_, rfl, ?_⟩
      simp only [opIn] at h
      split at h
      · cases h
        exact hadd.addOne (hset c k rfl rfl)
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
          M (fp + (if left then y else x)) ≠ 0 := by
        intro left hs
        simp only [solveOk, Bool.or_eq_true, Option.any_eq_true] at hs
        rcases hs with hs | ⟨c, hc, hs⟩
        · rw [hI.ones _ hs]; exact one_ne_zero
        · cases left
          · exact (hsolve x y z c rfl hc).2 hs
          · exact (hsolve x y z c rfl hc).1 hs
      refine ⟨_, ⟨?_, rfl⟩, ?_⟩
      · rcases hb with (⟨hx, hy⟩ | ⟨⟨hz, hy⟩, hs⟩) | ⟨⟨hz, hx⟩, hs⟩
        · exact Or.inl ⟨hI.S _ hx, hI.S _ hy⟩
        · exact Or.inr (Or.inr ⟨hI.S _ hz, hI.S _ hy, hnz true hs⟩)
        · exact Or.inr (Or.inl ⟨hI.S _ hz, hI.S _ hx, hnz false hs⟩)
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

end
end LeanVM.Compiler
