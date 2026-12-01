/-
  LeanVM.Guest.Emit.LocT

  The value cells' trie as a literal, checked against the certificate's cells in one pass.
-/

module

public import LeanVM.Guest.Emit.EmitK

/-!
# The value cells' trie, checked level by level

The walk reads each value's cell through a trie (`cellOf`). Building it in the check from the
certificate's list (`mkT`) costs a pass over the list per level of the trie, and so does reading
the list's length or bounds again. The generator writes the trie instead, and `locOk T l` checks
it against the list `l` in one pass: the trie's levels in key order (`nextK`: the left children of
a level, then the right ones, `Trie.get`'s key order) against the list's entries in order, each
node holding its entry and below `2 ^ indexDepth`, `nil` past the list's end, within `indexDepth`
levels. `locOk_spec` gives that `T` reads as `mkT`'s trie does, the list's length and its cells'
bounds.
-/

namespace LeanVM.Guest.Emit.LocT

open LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-! ## The check, for the kernel -/

/-- `a && b` through a constant: the kernel unfolds it in its outer loop, so a walk whose step ends in
it does not nest a call per element, and it costs one unfolding and one `Bool.rec`. -/
def andK (a b : Bool) : Bool := Bool.rec false b a

theorem andK_eq (a b : Bool) : andK a b = (a && b) := by cases a <;> rfl

/-- Whether a trie is empty. -/
def isNilK (t : Trie ℕ) : Bool := Trie.casesOn (motive := fun _ ↦ Bool) t true fun _ _ _ ↦ false

/-- Whether a trie's root holds `c`, a cell below `2 ^ indexDepth`. -/
def rootIsK (t : Trie ℕ) (c : ℕ) : Bool :=
  Trie.casesOn (motive := fun _ ↦ Bool) t false fun v _ _ ↦
    Option.casesOn (motive := fun _ ↦ Bool) v false fun c' ↦ andK (Nat.beq c c') (Nat.blt c 1048575)

/-- A trie's left child (`nil`'s is `nil`). -/
def lftK (t : Trie ℕ) : Trie ℕ := Trie.casesOn (motive := fun _ ↦ Trie ℕ) t .nil fun _ l _ ↦ l

/-- A trie's right child (`nil`'s is `nil`). -/
def rgtK (t : Trie ℕ) : Trie ℕ := Trie.casesOn (motive := fun _ ↦ Trie ℕ) t .nil fun _ _ r ↦ r

/-- `List.map` on the recursor. -/
def mapK (f : Trie ℕ → Trie ℕ) (ts : List (Trie ℕ)) : List (Trie ℕ) :=
  List.rec (motive := fun _ ↦ List (Trie ℕ)) [] (fun t _ r ↦ f t :: r) ts

/-- `++` on the recursor. -/
def appK (a b : List (Trie ℕ)) : List (Trie ℕ) := List.rec (motive := fun _ ↦ List (Trie ℕ)) b (fun t _ r ↦ t :: r) a

/-- The next level, in key order: the left children, then the right ones. -/
def nextK (ts : List (Trie ℕ)) : List (Trie ℕ) := appK (mapK lftK ts) (mapK rgtK ts)

/-- Check a level `ts` against the next entries of `l`: each trie's root holds its entry, and the tries past the end of
`l` are empty; then run `k` on the rest of `l`. The recursive call is the right operand of `andK`, so the kernel walks a
level element by element. -/
def zipK (k : List ℕ → Bool) (ts : List (Trie ℕ)) : List ℕ → Bool :=
  List.rec (motive := fun _ ↦ List ℕ → Bool) k
    (fun t _ r l ↦ List.casesOn (motive := fun _ ↦ Bool) l (andK (isNilK t) (r [])) fun c cs ↦ andK (rootIsK t c) (r cs)) ts

/-- Every trie of a level has no children: the last level. -/
def leafK (ts : List (Trie ℕ)) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true
    (fun t _ r ↦ Trie.casesOn (motive := fun _ ↦ Bool) t r fun _ a b ↦ andK (isNilK a) (andK (isNilK b) r)) ts

/-- Check the levels from `ts` against `l`, within `f` more levels after `ts`'s. A level holds the next entries and
the next level (`nextK`) is checked against the rest; or, if the entries end in this level, it has no children. -/
def lvlOk (f : ℕ) : List (Trie ℕ) → List ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ List (Trie ℕ) → List ℕ → Bool)
    (fun ts l ↦ List.casesOn (motive := fun _ ↦ Bool) l (zipK (fun _ ↦ true) ts []) fun _ _ ↦ false)
    (fun _ ih ts l ↦ List.casesOn (motive := fun _ ↦ Bool) l (zipK (fun _ ↦ true) ts [])
      fun c cs ↦ zipK (fun l' ↦ List.casesOn (motive := fun _ ↦ Bool) l' (leafK ts) fun _ _ ↦ ih (nextK ts) l')
        ts (c :: cs)) f

/-- **The trie `T` holds the cells `l`**: key `i` holds `l[i]`, no other key holds anything, within
`indexDepth` levels, every cell below `2 ^ indexDepth`. -/
def locOk (T : Trie ℕ) (l : List ℕ) : Bool := lvlOk 20 [T] l

/-! ## Soundness -/

/-- A trie's root entry. -/
def rootOf : Trie ℕ → Option ℕ
  | .nil => none
  | .node v _ _ => v

/-- What a level's trie holds of the entry `o` at its position: its root `o`'s cell, below
`2 ^ indexDepth`; nothing past the list's end. -/
def Holds (t : Trie ℕ) : Option ℕ → Prop
  | none => t = .nil
  | some c => rootOf t = some c ∧ c + 1 < 2 ^ indexDepth

theorem isNilK_true {t : Trie ℕ} (h : isNilK t = true) : t = .nil := by
  cases t
  · rfl
  · cases h

theorem rootIsK_true {t : Trie ℕ} {c : ℕ} (h : rootIsK t c = true) : Holds t (some c) := by
  cases t with
  | nil => cases h
  | node v l r =>
    cases v with
    | none => cases h
    | some c' =>
      simp only [rootIsK, andK_eq, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
      obtain ⟨rfl, h⟩ := h
      exact ⟨rfl, by unfold indexDepth; omega⟩

theorem leafK_spec : ∀ (ts : List (Trie ℕ)), leafK ts = true → ∀ t ∈ ts, lftK t = .nil ∧ rgtK t = .nil
  | [], _ => fun _ h ↦ absurd h List.not_mem_nil
  | t :: ts, h => by
    cases t with
    | nil => exact List.forall_mem_cons.mpr ⟨⟨rfl, rfl⟩, leafK_spec ts h⟩
    | node v a b =>
      have h' : (isNilK a && (isNilK b && leafK ts)) = true := by rw [← andK_eq, ← andK_eq]; exact h
      simp only [Bool.and_eq_true] at h'
      exact List.forall_mem_cons.mpr ⟨⟨isNilK_true h'.1, isNilK_true h'.2.1⟩, leafK_spec ts h'.2.2⟩

theorem mapK_eq (f : Trie ℕ → Trie ℕ) : ∀ ts, mapK f ts = ts.map f
  | [] => rfl
  | t :: ts => by rw [List.map_cons, ← mapK_eq f ts]; rfl

theorem appK_eq (b : List (Trie ℕ)) : ∀ a, appK a b = a ++ b
  | [] => rfl
  | t :: a => by rw [List.cons_append, ← appK_eq b a]; rfl

theorem nextK_eq (ts : List (Trie ℕ)) : nextK ts = ts.map lftK ++ ts.map rgtK := by
  rw [nextK, appK_eq, mapK_eq, mapK_eq]

/-- **A level's check**: each trie holds its entry, and the rest of the list passes `k`. -/
theorem zipK_spec (k : List ℕ → Bool) : ∀ (ts : List (Trie ℕ)) (l : List ℕ), zipK k ts l = true →
    (∀ i (hi : i < ts.length), Holds ts[i] l[i]?) ∧ k (l.drop ts.length) = true
  | [], l, h => ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), h⟩
  | t :: ts, [], h => by
    have h' : (isNilK t && zipK k ts []) = true := by rw [← andK_eq]; exact h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨h1, h2⟩ := zipK_spec k ts [] h'.2
    refine ⟨fun i hi ↦ ?_, by simpa using h2⟩
    cases i with
    | zero => exact isNilK_true h'.1
    | succ i => simpa using h1 i (by simpa using hi)
  | t :: ts, c :: cs, h => by
    have h' : (rootIsK t c && zipK k ts cs) = true := by rw [← andK_eq]; exact h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨h1, h2⟩ := zipK_spec k ts cs h'.2
    refine ⟨fun i hi ↦ ?_, by simpa using h2⟩
    cases i with
    | zero => exact rootIsK_true h'.1
    | succ i => simpa using h1 i (by simpa using hi)

/-- A level read as one trie: key `k` at key `k / m` of the trie at position `k % m`, `m` the
level's width (`Trie.get`'s keys, `m = 1` the trie itself). -/
noncomputable def fget (ts : List (Trie ℕ)) (k : ℕ) : Option ℕ := getF (ts.getD (k % ts.length) .nil) (k / ts.length)

theorem getF_nil (n : ℕ) : getF (.nil : Trie ℕ) n = none := rfl

theorem getF_zero (t : Trie ℕ) : getF t 0 = rootOf t := by cases t <;> rfl

/-- A key below the root: the left child at even `r`, the right one at odd `r`, at `r / 2`. -/
theorem getF_succ (t : Trie ℕ) (r : ℕ) :
    getF t (r + 1) = getF (if r % 2 = 0 then lftK t else rgtK t) (r / 2) := by
  cases t with
  | nil => split <;> rfl
  | node v l r' =>
    show @Bool.rec (fun _ ↦ Option ℕ) (getF r' (Nat.div r 2)) (getF l (Nat.div r 2)) (Nat.beq (Nat.mod r 2) 0) = _
    cases hb : Nat.beq (Nat.mod r 2) 0
    · have h : r % 2 ≠ 0 := Nat.ne_of_beq_eq_false hb
      simp only [h, ↓reduceIte]
      rfl
    · have h : r % 2 = 0 := Nat.eq_of_beq_eq_true hb
      simp only [h, ↓reduceIte]
      rfl

/-- `j + m * r` by `m`: quotient `r`, remainder `j`, for `j < m`. -/
theorem divmod_eq {j m r : ℕ} (hj : j < m) : (j + m * r) / m = r ∧ (j + m * r) % m = j := by
  have hm : 0 < m := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hj, Nat.zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- **The next level**: past a level's own keys, a key of the level is the next level's key `m`
below it. -/
theorem fget_next {ts : List (Trie ℕ)} {k : ℕ} (hk : ts.length ≤ k) (hm : 0 < ts.length) :
    fget ts k = fget (ts.map lftK ++ ts.map rgtK) (k - ts.length) := by
  set m := ts.length with hmdef
  obtain ⟨j, hj, r, hk'⟩ : ∃ j, j < m ∧ ∃ r, k = j + m * (r + 1) := by
    refine ⟨k % m, Nat.mod_lt _ hm, k / m - 1, ?_⟩
    have h1 := Nat.mod_add_div k m
    have h2 : 1 ≤ k / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
    rw [Nat.sub_add_cancel h2]
    omega
  have hsub : k - m = (j + m * (r % 2)) + (2 * m) * (r / 2) := by
    have h := Nat.mod_add_div r 2
    rw [hk', Nat.mul_succ]
    have e : m * r = m * (r % 2) + 2 * m * (r / 2) := by
      rw [Nat.mul_comm 2 m, Nat.mul_assoc, ← Nat.mul_add, h]
    omega
  have hlt : j + m * (r % 2) < 2 * m := by
    have : r % 2 < 2 := Nat.mod_lt _ (by decide)
    have : m * (r % 2) ≤ m * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have hlen : (ts.map lftK ++ ts.map rgtK).length = 2 * m := by simp [hmdef]; omega
  unfold fget
  rw [hlen, hsub, (divmod_eq hlt).1, (divmod_eq hlt).2, hk', (divmod_eq hj).1, (divmod_eq hj).2, getF_succ]
  have hd : ∀ (f : Trie ℕ → Trie ℕ), f .nil = .nil → ∀ i, ((ts.map f)[i]?).getD .nil = f (ts.getD i .nil) := by
    intro f hf i
    rw [List.getElem?_map, List.getD_eq_getElem?_getD]
    cases ts[i]? <;> simp [hf]
  congr 1
  rw [List.getD_eq_getElem?_getD (l := ts.map lftK ++ ts.map rgtK)]
  by_cases h : r % 2 = 0
  · rw [h, Nat.mul_zero, Nat.add_zero, List.getElem?_append_left (by simp; omega), hd _ rfl]
    simp
  · have h1 : r % 2 = 1 := by omega
    rw [h1, Nat.mul_one, List.getElem?_append_right (by simp [hmdef]),
      show j + m - (ts.map lftK).length = j by simp [hmdef], hd _ rfl]
    simp

/-- **The levels' check**: the levels from `ts` read as `l`, `l`'s cells are below `2 ^ indexDepth`
and at most the keys of `f` more levels. -/
theorem lvlOk_spec : ∀ (f : ℕ) (ts : List (Trie ℕ)) (l : List ℕ), lvlOk f ts l = true → 0 < ts.length →
    (∀ k, fget ts k = l[k]?) ∧ (∀ c ∈ l, c + 1 < 2 ^ indexDepth) ∧ l.length ≤ ts.length * (2 ^ f - 1)
  | f, ts, [], h, _ => by
    have h' : zipK (fun _ ↦ true) ts [] = true := by cases f <;> exact h
    have hz := (zipK_spec _ ts [] h').1
    refine ⟨fun k ↦ ?_, by simp, by simp⟩
    unfold fget
    rw [List.getElem?_nil, List.getD_eq_getElem?_getD]
    by_cases hk : k % ts.length < ts.length
    · have h0 := hz _ hk
      rw [List.getElem?_nil] at h0
      rw [List.getElem?_eq_getElem hk, show ts[k % ts.length] = .nil from h0]
      rfl
    · rw [List.getElem?_eq_none (by omega)]
      rfl
  | 0, ts, c :: cs, h, _ => by cases h
  | f + 1, ts, c :: cs, h, hm => by
    obtain ⟨hz, hr⟩ := zipK_spec _ ts _ h
    set l := c :: cs
    set m := ts.length
    -- the level's own keys
    have hlo : ∀ k, k < m → fget ts k = l[k]? := fun k hk ↦ by
      unfold fget
      rw [Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk, getF_zero, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk, Option.getD_some]
      have := hz k hk
      cases hl : l[k]? with
      | none => rw [hl] at this; rw [this]; rfl
      | some x => rw [hl] at this; exact this.1
    have hcl : ∀ i (hi : i < l.length), i < m → l[i] + 1 < 2 ^ indexDepth := fun i hi him ↦ by
      have := hz i him
      rw [List.getElem?_eq_getElem hi] at this
      exact this.2
    have hp : 2 ^ (f + 1) - 1 = 2 * (2 ^ f - 1) + 1 := by
      have := Nat.one_le_two_pow (n := f)
      rw [Nat.pow_succ]
      omega
    have hd := List.length_drop (l := l) (i := m)
    cases hdr : l.drop m with
    | nil =>
      -- the entries end in this level: no key below it
      rw [hdr] at hr
      have hleaf := leafK_spec ts hr
      have hlm : l.length ≤ m := by rw [hdr] at hd; simp at hd; omega
      refine ⟨fun k ↦ ?_, fun x hx ↦ ?_, ?_⟩
      · by_cases hk : k < m
        · exact hlo k hk
        · have hmod : k % m < m := Nat.mod_lt _ hm
          have hq : 1 ≤ k / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
          unfold fget
          rw [List.getElem?_eq_none (Nat.le_trans hlm (Nat.le_of_not_lt hk)),
            show k / ts.length = (k / m - 1) + 1 from (Nat.sub_add_cancel hq).symm, getF_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmod, Option.getD_some]
          have := hleaf _ (List.getElem_mem hmod)
          split
          · rw [this.1]; rfl
          · rw [this.2]; rfl
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact hcl i hi (by omega)
      · rw [hp, Nat.mul_add, Nat.mul_one]
        omega
    | cons c' cs' =>
      rw [hdr] at hr
      have hr' : lvlOk f (ts.map lftK ++ ts.map rgtK) (l.drop m) = true := by rw [hdr, ← nextK_eq]; exact hr
      obtain ⟨ih1, ih2, ih3⟩ := lvlOk_spec f _ _ hr' (by simp; omega)
      refine ⟨fun k ↦ ?_, fun x hx ↦ ?_, ?_⟩
      · by_cases hk : k < m
        · exact hlo k hk
        · rw [fget_next (by omega) hm, ih1, List.getElem?_drop, Nat.add_sub_cancel' (by omega)]
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        by_cases him : i < m
        · exact hcl i hi him
        · apply ih2
          rw [List.mem_iff_getElem?]
          exact ⟨i - m, by rw [List.getElem?_drop, Nat.add_sub_cancel' (by omega), List.getElem?_eq_getElem hi]⟩
      · have hw : (ts.map lftK ++ ts.map rgtK).length = 2 * m := by simp [m]; omega
        rw [hw] at ih3
        rw [hp, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm m 2]
        generalize 2 * m * (2 ^ f - 1) = p at ih3 ⊢
        omega

/-- **The trie the generator writes reads as `mkT`'s**: `locOk T l` gives `l`'s length below
`2 ^ indexDepth`, its cells below too, and `T`'s cells `l`'s. -/
theorem locOk_spec {T : Trie ℕ} {l : List ℕ} (h : locOk T l = true) :
    l.length < 2 ^ indexDepth ∧ (∀ c ∈ l, c + 1 < 2 ^ indexDepth) ∧ cellOf T = cellOf (mkT indexDepth l) := by
  obtain ⟨h1, h2, h3⟩ := lvlOk_spec 20 [T] l h (by simp)
  have hlen : l.length < 2 ^ indexDepth := by
    simp only [List.length_singleton, Nat.one_mul] at h3
    unfold indexDepth
    omega
  refine ⟨hlen, h2, funext fun v ↦ ?_⟩
  have hT : getF T v.idx = l[v.idx]? := by
    have := h1 v.idx
    simpa [fget, Nat.mod_one, Nat.div_one] using this
  simp only [cellOf, hT, getF_eq, get_mkT _ _ hlen]

end
end LeanVM.Guest.Emit.LocT

namespace LeanVM.Guest.Emit

/-! The check and its soundness, under the emitter's names. -/
export LocT (locOk locOk_spec)

end LeanVM.Guest.Emit
