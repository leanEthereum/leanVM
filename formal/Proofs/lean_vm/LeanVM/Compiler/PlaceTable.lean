/-
  LeanVM.Compiler.PlaceTable

  The places of a function's values as a packed table, and the map of places it stands for.
-/

module

public import LeanVM.Compiler.Place
public import LeanVM.Compiler.Kernel.Trie

/-!
# The places of a function's values, packed

A `PlaceTable` holds the places of the values `val 0`, `val 1`, and so on (`⟨[], 0, k⟩`, as the renumbered input names
them): 64 values a number, 40 bits a value, the numbers in a trie by position. A value's bits are its place's code in
the decoder's table (`unpackLoc`). A lookup reads one path of the trie and one number.

`PlaceTable.places` is the lookup a kernel check evaluates, and `PlaceTable.locs` the map of places (`Placed.locs`) the
proofs read. `PlaceTable.locs_get` says they agree on every value, so no check evaluates the map.
`PlaceTable.ofRow` is the table of a list of codes: a table equal to it has the list's places (`IsRow`).
-/

namespace LeanVM.Compiler

open LeanVM.Core

@[expose] public section

/-- The place a code gives, the decoder's table's code (`Cpl.codeOf`): `0` for none, `n` for cell `n`, and
`n + 2^20 * (e + 1)` for cell `n` shifted by `g^e`. Cell `0`, which holds no value, has no code. -/
def unpackLoc (w : Nat) : Option Loc :=
  Nat.casesOn (motive := fun _ => Option Loc) (Nat.shiftRight w 20)
    (Nat.casesOn (motive := fun _ => Option Loc) w none fun _ => some (.cell w)) fun e =>
      some (.shifted (Nat.land w 1048575) e)

/-- The code of a place whose cell is below `2^20`. -/
def packLoc : Option Loc → Nat
  | none => 0
  | some (.cell n) => n
  | some (.shifted n e) => n + 2 ^ 20 * (e + 1)

/-- The places of the values numbered `k`, by `k`: number `i` of the trie holds the codes, 40 bits each, of the values
`64 i` to `64 i + 63`. -/
abbrev PlaceTable := Trie Nat

namespace PlaceTable

/-- Value `k` of a renumbered function. -/
abbrev val (k : Nat) : V := ⟨[], 0, k⟩

/-- The code of the place of the value `val k`. -/
def code (t : PlaceTable) (k : Nat) : Nat :=
  Option.casesOn (motive := fun _ => Nat) (t.get (Nat.div k 64)) 0 fun w =>
    Nat.land (Nat.shiftRight w (Nat.mul 40 (Nat.mod k 64))) 1099511627775

/-- The place of the value `val k`. The case on the code hands `unpackLoc` a literal: the code is evaluated once, and
the place's numbers are read off it, not off the lookup. -/
def find (t : PlaceTable) (k : Nat) : Option Loc :=
  Nat.casesOn (motive := fun _ => Option Loc) (t.code k) none fun m => unpackLoc (Nat.succ m)

theorem find_eq (t : PlaceTable) (k : Nat) : t.find k = unpackLoc (t.code k) := by
  unfold find
  cases t.code k <;> rfl

/-- **The place of a value**, `none` for a value that is no `val k`. -/
def places (t : PlaceTable) (v : V) : Option Loc :=
  V.casesOn (motive := fun _ => Option Loc) v fun path tag k =>
    List.casesOn (motive := fun _ => Option Loc) path
      (Nat.casesOn (motive := fun _ => Option Loc) tag (t.find k) fun _ => none) fun _ _ => none

/-- The positions of a trie that hold a value. -/
def keys : Trie Nat → List Nat
  | .nil => []
  | .node v l r => (if v.isSome then [0] else []) ++ (keys l).map (2 * · + 1) ++ (keys r).map (2 * · + 2)

/-- The values the table has room for. -/
def vals (t : PlaceTable) : List Nat := (keys t).flatMap fun i => (List.range 64).map (64 * i + ·)

/-- **The map of places a table stands for.** -/
def locs (t : PlaceTable) : VMap Loc :=
  t.vals.foldl (fun m k => match t.find k with | some l => m.insert (val k) l | none => m) {}

theorem mem_keys : ∀ (t : Trie Nat) (k : Nat), t.get k ≠ none → k ∈ keys t := by
  intro t
  rw [Trie.get_eq_getC]
  induction t with
  | nil => intro k h; exact absurd (Trie.getC_nil k) h
  | node v l r ihl ihr =>
      intro k h
      rw [Trie.getC_node] at h
      simp only [keys, List.mem_append, List.mem_map]
      by_cases h0 : k = 0
      · subst h0
        rw [ite_eq_left rfl] at h
        exact Or.inl (Or.inl (by simp [Option.isSome_iff_ne_none.mpr h]))
      · rw [ite_eq_right h0] at h
        by_cases h1 : k % 2 = 1
        · rw [ite_eq_left h1] at h
          exact Or.inl (Or.inr ⟨k / 2, ihl _ h, by omega⟩)
        · rw [ite_eq_right h1] at h
          exact Or.inr ⟨k / 2 - 1, ihr _ h, by omega⟩

theorem mem_vals {t : PlaceTable} {k : Nat} (h : t.find k ≠ none) : k ∈ t.vals := by
  have hk : t.get (k / 64) ≠ none := by
    intro e
    apply h
    unfold find code
    rw [show Nat.div k 64 = k / 64 from rfl, e]
    exact (rfl : (none : Option Loc) = none)
  simp only [vals, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨k / 64, mem_keys t _ hk, k % 64, Nat.mod_lt _ (by decide), Nat.div_add_mod k 64⟩

theorem places_n (t : PlaceTable) (k : Nat) : t.places (val k) = t.find k := rfl

theorem places_of_ne {t : PlaceTable} {v : V} (h : ∀ k, v ≠ val k) : t.places v = none := by
  obtain ⟨path, tag, k⟩ := v
  cases path with
  | cons _ _ => rfl
  | nil => cases tag with
    | zero => exact absurd rfl (h k)
    | succ _ => rfl

theorem foldl_get (t : PlaceTable) (v : V) : ∀ (l : List Nat) (m : VMap Loc),
    (l.foldl (fun m k => match t.find k with | some l => m.insert (val k) l | none => m) m)[v]? =
      if ∃ k ∈ l, v = val k ∧ t.find k ≠ none then t.places v else m[v]?
  | [], m => by simp
  | k :: l, m => by
      rw [List.foldl_cons, foldl_get t v l]
      by_cases hl : ∃ k ∈ l, v = val k ∧ t.find k ≠ none
      · rw [ite_eq_left hl, ite_eq_left]
        obtain ⟨j, hj, h⟩ := hl
        exact ⟨j, List.mem_cons_of_mem _ hj, h⟩
      · rw [ite_eq_right hl]
        by_cases hk : v = val k ∧ t.find k ≠ none
        · rw [ite_eq_left ⟨k, List.mem_cons_self, hk⟩]
          obtain ⟨rfl, hk⟩ := hk
          obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hk
          simp only [hx]
          rw [KMap.getElem?_insert, ite_eq_left rfl, places_n, hx]
        · rw [ite_eq_right]
          · cases hf : t.find k with
            | none => rfl
            | some x =>
                simp only
                rw [KMap.getElem?_insert, ite_eq_right]
                intro e
                exact hk ⟨e, by rw [hf]; exact Option.some_ne_none x⟩
          · rintro ⟨j, hj, h⟩
            rcases List.mem_cons.mp hj with rfl | hj
            · exact hk h
            · exact hl ⟨j, hj, h⟩

/-- **The map of a table is its lookup**, on every value. -/
theorem locs_get (t : PlaceTable) (v : V) : t.locs[v]? = t.places v := by
  rw [locs, foldl_get, KMap.getElem?_empty]
  split
  · rfl
  · next h =>
      symm
      by_cases hv : ∃ k, v = val k
      · obtain ⟨k, rfl⟩ := hv
        by_contra hne
        exact h ⟨k, mem_vals hne, rfl, hne⟩
      · exact places_of_ne fun k e => hv ⟨k, e⟩

/-- A place the lookup gives is the map's: what a check that reads `places` asks of `locs`. -/
theorem locs_of_places {t : PlaceTable} {v : V} {l : Loc} (h : t.places v = some l) : t.locs[v]? = some l :=
  (locs_get t v).trans h

/-! ## The table of a list of codes -/

/-- The first `n` codes as one number, the first lowest. -/
noncomputable def packLeaf (cs : List Nat) (n : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun c _ r n => Nat.casesOn (motive := fun _ => Nat) n 0 fun m => Nat.add c (Nat.mul 1099511627776 (r m))) cs n

/-- The `n` leaves of the codes `row`. -/
noncomputable def leaves : Nat → List Nat → List Nat
  | 0, _ => []
  | n + 1, row => packLeaf row 64 :: leaves n (dropR row 64)

/-- **The table of the codes `row`**, value `k`'s its entry `k`, in `n` leaves. -/
noncomputable def ofRow (n : Nat) (row : List Nat) : PlaceTable := (NMap.ofListK (leaves n row)).t

theorem packLeaf_get : ∀ (cs : List Nat) (n : Nat), (∀ c ∈ cs, c < 2 ^ 40) → ∀ k, k < n →
    packLeaf cs n / 2 ^ (40 * k) % 2 ^ 40 = cs.getD k 0
  | [], _, _, k, _ => by simp [packLeaf]
  | _ :: _, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | c :: cs, n + 1, h, k, hk => by
      have hc : c < 2 ^ 40 := h c List.mem_cons_self
      have e : packLeaf (c :: cs) (n + 1) = c + 2 ^ 40 * packLeaf cs n := rfl
      rw [e]
      cases k with
      | zero =>
          simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.getD_cons_zero, Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt hc
      | succ k =>
          rw [show 40 * (k + 1) = 40 + 40 * k by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos 40), Nat.div_eq_of_lt hc, Nat.zero_add,
            packLeaf_get cs n (fun c hc => h c (List.mem_cons_of_mem _ hc)) k (Nat.lt_of_succ_lt_succ hk),
            List.getD_cons_succ]

theorem leaves_get : ∀ (n : Nat) (row : List Nat) (i : Nat),
    (leaves n row)[i]? = if i < n then some (packLeaf (row.drop (64 * i)) 64) else none
  | 0, row, i => by simp [leaves]
  | n + 1, row, 0 => by simp [leaves]
  | n + 1, row, i + 1 => by
      rw [leaves, List.getElem?_cons_succ, leaves_get n, dropR_eq, List.drop_drop,
        show 64 + 64 * i = 64 * (i + 1) by omega]
      simp

/-- **The code the table of a row gives is the row's.** -/
theorem code_ofRow {n : Nat} {row : List Nat} (hn : row.length ≤ 64 * n) (hr : ∀ c ∈ row, c < 2 ^ 40) (k : Nat) :
    (ofRow n row).code k = row.getD k 0 := by
  have hg : (ofRow n row).get (k / 64) = _ := (NMap.get?_ofListK (leaves n row) (k / 64)).trans (leaves_get n row _)
  unfold code
  rw [show Nat.div k 64 = k / 64 from rfl, hg]
  by_cases hk : k / 64 < n
  · rw [ite_eq_left hk]
    show Nat.land (Nat.shiftRight _ (40 * (k % 64))) (2 ^ 40 - 1) = _
    rw [show ∀ a b, Nat.land a b = a &&& b from fun _ _ => rfl, Nat.and_two_pow_sub_one_eq_mod,
      show ∀ a b, Nat.shiftRight a b = a >>> b from fun _ _ => rfl, Nat.shiftRight_eq_div_pow,
      packLeaf_get _ 64 (fun c hc => hr c (List.mem_of_mem_drop hc)) _ (Nat.mod_lt k (by decide))]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.div_add_mod]
  · rw [ite_eq_right hk, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

/-- The length by the recursor. -/
noncomputable def lenR (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ r => Nat.succ r) l

theorem lenR_eq : ∀ l : List Nat, lenR l = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (lenR_eq l)

/-- **The table holds the places the codes `row` give**, and no others. -/
structure IsRow (t : PlaceTable) (row : List Nat) : Prop where
  small : ∀ c ∈ row, c < 2 ^ 40
  code : ∀ k, t.code k = row.getD k 0

theorem isRow_of {t : PlaceTable} {n : Nat} {row : List Nat} (ht : t = ofRow n row) (hn : row.length ≤ 64 * n)
    (hr : ∀ c ∈ row, c < 2 ^ 40) : t.IsRow row :=
  ⟨hr, fun k => ht ▸ code_ofRow hn hr k⟩

end PlaceTable

end
end LeanVM.Compiler
