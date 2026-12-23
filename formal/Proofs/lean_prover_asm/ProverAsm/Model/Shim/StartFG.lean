module

public import ProverAsm.Model.Shim.Consumes

/-!
# `decode`'s hint lists and streams, step by step

The model of the loops of `start`'s phases F (the hint lists, `groupHints`) and G (the streams,
`decodeStreams`) at each loop head of the machine code, so the walk of `start` (`Shim/Start/`) can
take one iteration, one callee's oracle segment, at a time:

- `Leads x o y`: running `x` on the answers `o` then anything leaves `y` to run on the anything;
  `Leads.trans` joins segments in call order, `Leads.consumes` ends a run in `pure` or `fail`;
- phase F: `hintsAt` (the outer loop's head: the map so far, the records and sizes left) and
  `listAt` (the inner loop's head: the list so far, its records left), with one lemma per edge
  (`hintsAt_cons`, `listAt_cons`, `listAt_nil`, `hintsAt_nil`) and the entry
  (`groupHints_hintsAt`); `runLen` is the count of records at the first one's `pc`;
- phase G: `streamsAt` (the outer loop's head: the streams so far, the stream records, entries and
  values left) and `entriesAt` (the inner loop's head: the stream's entries so far, its value counts
  left), likewise.

The loops' guards the machine checks before a callee (a name's index, the entries and values left)
are the `if`s of `decodeStreams` and `decodeEntries`, exposed by `streamsAt_cons` and
`entriesAt_cons`.
-/

namespace ProverAsm.Model.Shim

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover ProverAsm.Model.Execute

@[expose] public section

/-! ## Oracle segments -/

/-- **`x` leads to `y` on the answers `o`**: whatever follows `o`, `x` run on it all is `y` run on
what follows. -/
def Leads {α : Type} (x : Dec α) (o : List Bool) (y : Dec α) : Prop :=
  ∀ rest, x (o ++ rest) = y rest

namespace Leads

variable {α β : Type}

theorem refl (x : Dec α) : Leads x [] x := fun _ ↦ rfl

theorem of_eq {x y : Dec α} (h : x = y) : Leads x [] y := fun _ ↦ by rw [h]; rfl

theorem trans {x y z : Dec α} {o o' : List Bool} (h1 : Leads x o y) (h2 : Leads y o' z) :
    Leads x (o ++ o') z := fun rest ↦ by rw [List.append_assoc, h1, h2]

/-- A run that leads to `pure a`, or to a failure, consumes its answers with that result. -/
theorem consumes {x : Dec α} {o : List Bool} {r : Except Nat α}
    (h : Leads x o (fun s ↦ r.map (·, s))) : Consumes x o r := h

theorem consumes_pure {x : Dec α} {o : List Bool} {a : α} (h : Leads x o (Pure.pure a)) :
    Consumes x o (.ok a) := fun rest ↦ h rest

theorem consumes_fail {x : Dec α} {o : List Bool} {s : Nat} (h : Leads x o (fail s)) :
    Consumes x o (.error s) := fun rest ↦ h rest

/-- A first computation's segment, then the rest on its result. -/
theorem bind {x : Dec α} {f : α → Dec β} {o : List Bool} {a : α} (hx : Consumes x o (.ok a)) :
    Leads (x >>= f) o (f a) := fun rest ↦ by
  show StateT.bind x f (o ++ rest) = _
  simp only [StateT.bind, hx rest]
  rfl

/-- A first computation that fails on its segment: the whole fails alike. -/
theorem bind_error {x : Dec α} {f : α → Dec β} {o : List Bool} {s : Nat}
    (hx : Consumes x o (.error s)) : Consumes (x >>= f) o (.error s) :=
  Consumes.bind_error hx

end Leads

/-! ## Phase F: the hint lists -/

/-- **The records at the first one's `pc`**, the run `start` counts (`take_while`). -/
def runLen (rest : List (List Nat)) : Nat :=
  match rest with
  | [] => 0
  | first :: _ => (rest.takeWhile (·.getD 0 0 == first.getD 0 0)).length

theorem runLen_pos {first : List Nat} {tl : List (List Nat)} : 0 < runLen (first :: tl) := by
  simp [runLen]

theorem runLen_le (rest : List (List Nat)) : runLen rest ≤ rest.length := by
  cases rest with
  | nil => exact Nat.le_refl _
  | cons first tl => exact (List.takeWhile_prefix _).length_le

/-- **The outer loop's head**: the map `m` so far, the records `rest` and the sizes `arms` left. -/
def hintsAt (names : List String) (m : List (Nat × List RHint)) (rest : List (List Nat))
    (arms : List Nat) : Dec (List (Nat × List RHint) × List Nat) :=
  groupHints names m rest arms rest.length

/-- **The inner loop's head**: the list `acc` so far of the records at `pc`, their records `these`
left, then the records `tail` past them. -/
def listAt (names : List String) (m : List (Nat × List RHint)) (pc : Nat) (acc : List RHint)
    (these tail : List (List Nat)) (arms : List Nat) :
    Dec (List (Nat × List RHint) × List Nat) := do
  let (hs, arms) ← decodeHints names these arms
  hintsAt names (insertList m pc (acc ++ hs)) tail arms

/-- More fuel than records changes nothing. -/
theorem groupHints_fuel (names : List String) :
    ∀ (fuel : Nat) (m : List (Nat × List RHint)) (rest : List (List Nat)) (arms : List Nat),
      rest.length ≤ fuel → groupHints names m rest arms fuel = hintsAt names m rest arms
  | fuel, m, [], arms, _ => by cases fuel <;> rfl
  | 0, m, _ :: _, arms, h => by simp at h
  | fuel + 1, m, first :: tl, arms, h => by
    unfold hintsAt
    rw [List.length_cons]
    simp only [groupHints]
    congr 1; funext _; congr 1; funext p
    obtain ⟨list, arms'⟩ := p
    have hpos := runLen_pos (first := first) (tl := tl)
    have hle := runLen_le (first :: tl)
    simp only [runLen] at hpos hle
    rw [groupHints_fuel names fuel _ _ _ (by simp at h ⊢; omega),
      groupHints_fuel names tl.length _ _ _ (by simp)]

/-- **Phase F's entry**: `decode`'s call of `groupHints` is the outer loop's head on the empty
map. -/
theorem groupHints_hintsAt (names : List String) (hints : List (List Nat)) (arms : List Nat) :
    groupHints names [] hints arms hints.length = hintsAt names [] hints arms := rfl

/-- **No record left**: the map and the sizes left. -/
theorem hintsAt_nil (names : List String) (m : List (Nat × List RHint)) (arms : List Nat) :
    hintsAt names m [] arms = Pure.pure (m, arms) := rfl

/-- **A record left**: `vec_with` of the run's count (an allocation), then the inner loop on the
run's records. -/
theorem hintsAt_cons (names : List String) (m : List (Nat × List RHint)) (first : List Nat)
    (tl : List (List Nat)) (arms : List Nat) :
    hintsAt names m (first :: tl) arms = (reserve >>= fun _ ↦
      listAt names m (first.getD 0 0) [] ((first :: tl).take (runLen (first :: tl)))
        ((first :: tl).drop (runLen (first :: tl))) arms) := by
  unfold hintsAt
  rw [List.length_cons]
  simp only [groupHints, listAt, List.nil_append]
  congr 1; funext _; congr 1; funext p
  obtain ⟨list, arms'⟩ := p
  have hle := runLen_le (first :: tl)
  have hpos := runLen_pos (first := first) (tl := tl)
  simp only [runLen] at hle hpos ⊢
  rw [groupHints_fuel _ _ _ _ _ (by simp at hle ⊢)]

/-- The run's records: `vec_with`'s answer `true` leads to the inner loop. -/
theorem hintsAt_reserve (names : List String) (m : List (Nat × List RHint)) (first : List Nat)
    (tl : List (List Nat)) (arms : List Nat) :
    Leads (hintsAt names m (first :: tl) arms) [true]
      (listAt names m (first.getD 0 0) [] ((first :: tl).take (runLen (first :: tl)))
        ((first :: tl).drop (runLen (first :: tl))) arms) := by
  rw [hintsAt_cons]
  exact Leads.bind Consumes.reserve_true

/-- `vec_with`'s answer `false`: `ALLOC_FAILED`. -/
theorem hintsAt_reserve_fail (names : List String) (m : List (Nat × List RHint))
    (first : List Nat) (tl : List (List Nat)) (arms : List Nat) :
    Consumes (hintsAt names m (first :: tl) arms) [false] (.error allocFailed) := by
  rw [hintsAt_cons]
  exact Leads.bind_error Consumes.reserve_false

/-- **A record of the run left**: `decode_hint` on it, then `push` onto the list. -/
theorem listAt_cons (names : List String) (m : List (Nat × List RHint)) (pc : Nat)
    (acc : List RHint) (rec : List Nat) (these tail : List (List Nat)) (arms : List Nat) :
    listAt names m pc acc (rec :: these) tail arms = (decodeHint rec names arms >>= fun p ↦
      listAt names m pc (acc ++ [p.1]) these tail p.2) := by
  simp only [listAt, decodeHints, bind_assoc, pure_bind]
  congr 1; funext p
  obtain ⟨h, a⟩ := p
  congr 1; funext q
  obtain ⟨hs, a'⟩ := q
  simp

/-- `decode_hint` gives the hint `h` on its segment `o`: the next record. -/
theorem listAt_hint {names : List String} {m : List (Nat × List RHint)} {pc : Nat}
    {acc : List RHint} {rec : List Nat} {these tail : List (List Nat)} {arms arms' : List Nat}
    {o : List Bool} {h : RHint} (hd : Consumes (decodeHint rec names arms) o (.ok (h, arms'))) :
    Leads (listAt names m pc acc (rec :: these) tail arms) o
      (listAt names m pc (acc ++ [h]) these tail arms') := by
  rw [listAt_cons]
  exact Leads.bind hd

/-- `decode_hint` fails with `s` on its segment `o`: the phase fails alike. -/
theorem listAt_hint_fail {names : List String} {m : List (Nat × List RHint)} {pc : Nat}
    {acc : List RHint} {rec : List Nat} {these tail : List (List Nat)} {arms : List Nat}
    {o : List Bool} {s : Nat} (hd : Consumes (decodeHint rec names arms) o (.error s)) :
    Consumes (listAt names m pc acc (rec :: these) tail arms) o (.error s) := by
  rw [listAt_cons]
  exact Leads.bind_error hd

/-- **The run's records done**: `insert` of the list at `pc`, the outer loop's head. -/
theorem listAt_nil (names : List String) (m : List (Nat × List RHint)) (pc : Nat)
    (acc : List RHint) (tail : List (List Nat)) (arms : List Nat) :
    listAt names m pc acc [] tail arms = hintsAt names (insertList m pc acc) tail arms := by
  simp [listAt, decodeHints]

/-- An `insert` at a `pc` the map does not hold appends it. -/
theorem insertList_fresh {m : List (Nat × List RHint)} {pc : Nat} (h : ∀ e ∈ m, e.1 ≠ pc)
    (list : List RHint) : insertList m pc list = m ++ [(pc, list)] := by
  unfold insertList
  rw [List.filter_eq_self.mpr fun e he ↦ by simpa using h e he]

/-- The run's records are at the first one's `pc`. -/
theorem runLen_take_pc {first : List Nat} {tl : List (List Nat)} :
    ∀ r ∈ (first :: tl).take (runLen (first :: tl)), r.getD 0 0 = first.getD 0 0 := by
  intro r hr
  simp only [runLen] at hr
  rw [← List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)] at hr
  have h := List.all_eq_true.mp List.all_takeWhile r hr
  simpa using h

/-- Past the run, on ascending `pc`s, every record is above the run's `pc`. -/
theorem runLen_drop_gt {first : List Nat} {tl : List (List Nat)}
    (hs : ((first :: tl).map (·.getD 0 0)).Pairwise (· ≤ ·)) :
    ∀ r ∈ (first :: tl).drop (runLen (first :: tl)), first.getD 0 0 < r.getD 0 0 := by
  intro r hr
  simp only [runLen] at hr
  generalize hp : first.getD 0 0 = pc at hr
  have hfirst : ∀ r ∈ first :: tl, pc ≤ r.getD 0 0 := by
    rw [List.map_cons, List.pairwise_cons] at hs
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · omega
    · exact hp ▸ hs.1 _ (List.mem_map_of_mem hr)
  -- The records past the run: the first is not at `pc`, the later ones not below it.
  generalize first :: tl = l at hfirst hs hr
  clear hp first tl
  induction l with
  | nil => simp at hr
  | cons a l ih =>
    rw [List.map_cons, List.pairwise_cons] at hs
    by_cases ha : a.getD 0 0 = pc
    · rw [List.takeWhile_cons_of_pos (by simpa using ha), List.length_cons,
        List.drop_succ_cons] at hr
      exact ih (fun r' hr' ↦ hfirst r' (List.mem_cons_of_mem _ hr')) hs.2 hr
    · rw [List.takeWhile_cons_of_neg (by simpa using ha), List.length_nil, List.drop_zero] at hr
      have hpa : pc < a.getD 0 0 := by have := hfirst a List.mem_cons_self; omega
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hpa
      · exact Nat.lt_of_lt_of_le hpa (hs.1 _ (List.mem_map_of_mem hr))

/-! ## Phase G: the streams -/

/-- **The outer loop's head**: the streams `acc` so far, the stream records `recs`, the value
counts `entries` and the values `values` left. -/
def streamsAt (names : List String) (acc : List (String × List (List E))) (recs : List (Nat × Nat))
    (entries : List Nat) (values : List (List Nat)) :
    Dec (List (String × List (List E)) × List Nat × List (List Nat)) := do
  let (ss, entries, values) ← decodeStreams names recs entries values
  pure (acc ++ ss, entries, values)

/-- **The inner loop's head**: in the stream `name`, its entries `es` so far, its value counts
`lens` left, the values `values` left; the stream records `recs` and value counts `entries` past
it. -/
def entriesAt (names : List String) (acc : List (String × List (List E))) (name : String)
    (es : List (List E)) (lens : List Nat) (values : List (List Nat)) (recs : List (Nat × Nat))
    (entries : List Nat) :
    Dec (List (String × List (List E)) × List Nat × List (List Nat)) := do
  let (more, values) ← decodeEntries lens values
  streamsAt names (acc ++ [(name, es ++ more)]) recs entries values

/-- **Phase G's entry**: `decode`'s call of `decodeStreams` is the outer loop's head on no
streams. -/
theorem decodeStreams_streamsAt (names : List String) (recs : List (Nat × Nat))
    (entries : List Nat) (values : List (List Nat)) :
    decodeStreams names recs entries values = streamsAt names [] recs entries values := by
  simp [streamsAt]

/-- **No stream record left.** -/
theorem streamsAt_nil (names : List String) (acc : List (String × List (List E)))
    (entries : List Nat) (values : List (List Nat)) :
    streamsAt names acc [] entries values = Pure.pure (acc, entries, values) := by
  simp [streamsAt, decodeStreams]

/-- **A stream record left**: the name's index checked, `string_of` (an allocation), the entries
left checked, `vec_with` (an allocation), then the inner loop. -/
theorem streamsAt_cons (names : List String) (acc : List (String × List (List E))) (i n : Nat)
    (recs : List (Nat × Nat)) (entries : List Nat) (values : List (List Nat)) :
    streamsAt names acc ((i, n) :: recs) entries values = (do
      let name ← nameAt names i
      if entries.length < n then fail badInput
      reserve
      entriesAt names acc name [] (entries.take n) values recs (entries.drop n)) := by
  simp only [streamsAt, decodeStreams, entriesAt, bind_assoc]
  congr 1; funext name
  split
  · simp [fail]
  · simp

/-- The name's index out of range: `BAD_INPUT`. -/
theorem streamsAt_name_bad {names : List String} {acc : List (String × List (List E))} {i n : Nat}
    {recs : List (Nat × Nat)} {entries : List Nat} {values : List (List Nat)}
    (h : names.length ≤ i) :
    Consumes (streamsAt names acc ((i, n) :: recs) entries values) [] (.error badInput) := by
  rw [streamsAt_cons]
  refine Leads.bind_error ?_
  intro rest
  simp [nameAt, List.getElem?_eq_none h, fail]
  rfl

/-- `string_of`'s answer `false`: `ALLOC_FAILED`. -/
theorem streamsAt_name_fail {names : List String} {acc : List (String × List (List E))} {i n : Nat}
    {recs : List (Nat × Nat)} {entries : List Nat} {values : List (List Nat)}
    (h : i < names.length) :
    Consumes (streamsAt names acc ((i, n) :: recs) entries values) [false] (.error allocFailed) := by
  rw [streamsAt_cons]
  refine Leads.bind_error ?_
  intro rest
  simp [nameAt, List.getElem?_eq_getElem h]
  rfl

/-- The name copied, more value counts asked for than are left: `BAD_INPUT`. -/
theorem streamsAt_entries_bad {names : List String} {acc : List (String × List (List E))}
    {i n : Nat} {recs : List (Nat × Nat)} {entries : List Nat} {values : List (List Nat)}
    (h : i < names.length) (hn : entries.length < n) :
    Consumes (streamsAt names acc ((i, n) :: recs) entries values) [true] (.error badInput) := by
  intro rest
  rw [streamsAt_cons]
  simp [nameAt, List.getElem?_eq_getElem h, reserve, hn, fail, bind, StateT.bind]
  rfl

/-- The name copied, the entries there, `vec_with`'s answer `false`: `ALLOC_FAILED`. -/
theorem streamsAt_stream_fail {names : List String} {acc : List (String × List (List E))}
    {i n : Nat} {recs : List (Nat × Nat)} {entries : List Nat} {values : List (List Nat)}
    (h : i < names.length) (hn : n ≤ entries.length) :
    Consumes (streamsAt names acc ((i, n) :: recs) entries values) [true, false]
      (.error allocFailed) := by
  intro rest
  rw [streamsAt_cons]
  simp [nameAt, List.getElem?_eq_getElem h, reserve, Nat.not_lt.mpr hn, bind, StateT.bind]
  rfl

/-- **The stream's two allocations granted**: the inner loop on its value counts. -/
theorem streamsAt_reserve {names : List String} {acc : List (String × List (List E))}
    {i n : Nat} {recs : List (Nat × Nat)} {entries : List Nat} {values : List (List Nat)}
    (h : i < names.length) (hn : n ≤ entries.length) :
    Leads (streamsAt names acc ((i, n) :: recs) entries values) [true, true]
      (entriesAt names acc names[i] [] (entries.take n) values recs (entries.drop n)) := by
  intro rest
  rw [streamsAt_cons]
  simp [nameAt, List.getElem?_eq_getElem h, reserve, Nat.not_lt.mpr hn, bind, StateT.bind]
  rfl

/-- **A value count left**: the values left checked, `vec_with` (an allocation), the entry's
values. -/
theorem entriesAt_cons (names : List String) (acc : List (String × List (List E))) (name : String)
    (es : List (List E)) (len : Nat) (lens : List Nat) (values : List (List Nat))
    (recs : List (Nat × Nat)) (entries : List Nat) :
    entriesAt names acc name es (len :: lens) values recs entries = (do
      if values.length < len then fail badInput
      reserve
      entriesAt names acc name (es ++ [(values.take len).map eOf]) lens (values.drop len) recs
        entries) := by
  simp only [entriesAt, decodeEntries]
  split
  · simp [fail]
  · simp only [pure_bind, bind_assoc]
    congr 1; funext _; congr 1; funext p
    obtain ⟨rest, vs⟩ := p
    simp

/-- More values asked for than are left: `BAD_INPUT`. -/
theorem entriesAt_values_bad {names : List String} {acc : List (String × List (List E))}
    {name : String} {es : List (List E)} {len : Nat} {lens : List Nat} {values : List (List Nat)}
    {recs : List (Nat × Nat)} {entries : List Nat} (h : values.length < len) :
    Consumes (entriesAt names acc name es (len :: lens) values recs entries) [] (.error badInput) := by
  intro rest
  rw [entriesAt_cons]
  simp [h, fail, bind, StateT.bind]
  rfl

/-- The values there, `vec_with`'s answer `false`: `ALLOC_FAILED`. -/
theorem entriesAt_fail {names : List String} {acc : List (String × List (List E))}
    {name : String} {es : List (List E)} {len : Nat} {lens : List Nat} {values : List (List Nat)}
    {recs : List (Nat × Nat)} {entries : List Nat} (h : len ≤ values.length) :
    Consumes (entriesAt names acc name es (len :: lens) values recs entries) [false]
      (.error allocFailed) := by
  intro rest
  rw [entriesAt_cons]
  simp [Nat.not_lt.mpr h, reserve, bind, StateT.bind]
  rfl

/-- **The entry's allocation granted**: its values, the next value count. -/
theorem entriesAt_reserve {names : List String} {acc : List (String × List (List E))}
    {name : String} {es : List (List E)} {len : Nat} {lens : List Nat} {values : List (List Nat)}
    {recs : List (Nat × Nat)} {entries : List Nat} (h : len ≤ values.length) :
    Leads (entriesAt names acc name es (len :: lens) values recs entries) [true]
      (entriesAt names acc name (es ++ [(values.take len).map eOf]) lens (values.drop len) recs
        entries) := by
  intro rest
  rw [entriesAt_cons]
  simp [Nat.not_lt.mpr h, reserve, bind, StateT.bind]
  rfl

/-- **The stream's value counts done**: `push` of the stream, the outer loop's head. -/
theorem entriesAt_nil (names : List String) (acc : List (String × List (List E))) (name : String)
    (es : List (List E)) (values : List (List Nat)) (recs : List (Nat × Nat))
    (entries : List Nat) :
    entriesAt names acc name es [] values recs entries =
      streamsAt names (acc ++ [(name, es)]) recs entries values := by
  simp [entriesAt, decodeEntries]

end

end ProverAsm.Model.Shim
