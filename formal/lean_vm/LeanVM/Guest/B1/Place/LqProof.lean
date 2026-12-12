/-
  LeanVM.Guest.B1.Place.LqProof

  `level_queries`' specializations: their walks and facts, for the placed proofs with pops (`LqProofP.lean`).
-/

module

public import LeanVM.Guest.B1.Place.OsMean
public import LeanVM.Guest.B1.Place.SqAt
public import LeanVM.Guest.B1.Whir.FfSound
public import LeanVM.Guest.B1.Whir.OqKey
public import LeanVM.Guest.B1.Whir.TableKeys
public import LeanVM.Guest.B1.Whir.DataSpec
import LeanVM.Guest.B1.Whir.HelperAll
import LeanVM.Guest.StmtsAppend

/-!
# `level_queries`, placed

At every frame pointer, the specialization's walk is straight-line (the eq table of the alphas, its
`HeapBuf` and its levels, the cap's and the flags' `HeapBuf`s, their hints, the distinct positions' count and its
range check, `verify_merkle_cap`, `opening_queries`, `level_repeats`, the final level's `final_folds`, `λ^q` by
square and multiply); it loads the alphas and the eq table only (`lqPreB_loads`). `LqFacts`: the facts an entry of
`lqTable` gives the placed proof (`LqProofP.lean`'s `lq_placedEP`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout

@[expose] public section

/-! ## The `opening_queries` it calls -/

/-- The `opening_queries` specialization of `level_queries` at the entry's numbers. -/
abbrev lqOqN (base folds leaf d cd : ℕ) : FnId := oqName base folds leaf (d - cd)

/-- Its shape. -/
abbrev lqOqS (base folds leaf d cd : ℕ) : Oq := (oqShapeOf (lqOqN base folds leaf d cd)).oq

/-! ## The eq table -/

/-- A statement of the eq table: a load, a constant, a sum or a product. -/
def EqAtom (s : Stmt) : Prop :=
  (∃ d p o, s = osLd d p o) ∨ (∃ d c, s = osCst d c) ∨ (∃ d a b, s = osAdd d a b) ∨ ∃ d a b, s = osMul d a b

theorem eqLevel_mem (t k : ℕ) : ∀ s ∈ eqLevel t k, EqAtom s ∧
    ∀ p o, Stmt.loadS s = some (p, o) → (p = .n 1 ∧ o = t) ∨ p = .n 7 := by
  intro s hs
  simp only [eqLevel, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatten,
    List.mem_map, List.mem_range] at hs
  rcases hs with (rfl | rfl | rfl) | ⟨_, ⟨i, -, rfl⟩, hs⟩
  · exact ⟨Or.inl ⟨_, _, _, rfl⟩, fun p o h ↦ by simp [Stmt.loadS] at h; exact Or.inl ⟨h.1.symm, h.2.symm⟩⟩
  · exact ⟨Or.inr (Or.inl ⟨_, _, rfl⟩), fun p o h ↦ by simp [Stmt.loadS] at h⟩
  · exact ⟨Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩)), fun p o h ↦ by simp [Stmt.loadS] at h⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Or.inl ⟨_, _, _, rfl⟩, fun p o h ↦ by simp [Stmt.loadS] at h; exact Or.inr h.1.symm⟩
    · exact ⟨Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl⟩)), fun p o h ↦ by simp [Stmt.loadS] at h⟩
    · exact ⟨Or.inl ⟨_, _, _, rfl⟩, fun p o h ↦ by simp [Stmt.loadS] at h; exact Or.inr h.1.symm⟩
    · exact ⟨Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl⟩)), fun p o h ↦ by simp [Stmt.loadS] at h⟩
    · exact ⟨Or.inl ⟨_, _, _, rfl⟩, fun p o h ↦ by simp [Stmt.loadS] at h; exact Or.inr h.1.symm⟩

theorem eqLevels_mem : ∀ (t f k : ℕ), ∀ s ∈ eqLevels t f k, EqAtom s ∧
    ∀ p o, Stmt.loadS s = some (p, o) → (p = .n 1 ∧ t ≤ o ∧ o < t + f) ∨ p = .n 7
  | _, 0, _, s, hs => by simp [eqLevels] at hs
  | t, f + 1, k, s, hs => by
    simp only [eqLevels, List.mem_append] at hs
    rcases hs with hs | hs
    · obtain ⟨h1, h2⟩ := eqLevel_mem t k s hs
      refine ⟨h1, fun p o h ↦ ?_⟩
      rcases h2 p o h with ⟨hp, ho⟩ | hp
      · exact Or.inl ⟨hp, by omega, by omega⟩
      · exact Or.inr hp
    · obtain ⟨h1, h2⟩ := eqLevels_mem (t + 1) f _ s hs
      refine ⟨h1, fun p o h ↦ ?_⟩
      rcases h2 p o h with ⟨hp, ho1, ho2⟩ | hp
      · exact Or.inl ⟨hp, by omega, by omega⟩
      · exact Or.inr hp

theorem eqLevels_filterMap {β : Type} (F : Stmt → Option β) (hl : ∀ d p o, F (osLd d p o) = none)
    (hc : ∀ d c, F (osCst d c) = none) (ha : ∀ d a b, F (osAdd d a b) = none)
    (hm : ∀ d a b, F (osMul d a b) = none) (t f k : ℕ) : (eqLevels t f k).filterMap F = [] :=
  List.filterMap_eq_nil_iff.mpr fun s hs ↦ by
    rcases (eqLevels_mem t f k s hs).1 with ⟨d, p, o, rfl⟩ | ⟨d, c, rfl⟩ | ⟨d, a, b, rfl⟩ | ⟨d, a, b, rfl⟩
    exacts [hl d p o, hc d c, ha d a b, hm d a b]

theorem eqLevels_straight (t f k : ℕ) : (eqLevels t f k).all Main.Stmt.straight = true :=
  List.all_eq_true.mpr fun s hs ↦ by
    rcases (eqLevels_mem t f k s hs).1 with ⟨d, p, o, rfl⟩ | ⟨d, c, rfl⟩ | ⟨d, a, b, rfl⟩ | ⟨d, a, b, rfl⟩ <;> rfl

/-! ## The body -/

/-- The first value past the head. -/
def lqE (q base folds cd : ℕ) : ℕ := (lqHead q base folds cd (eqEnd folds)).2.2.2.2.2.2.2

/-- The first returned value. -/
def lqF (q base folds cd fin : ℕ) : ℕ := lqE q base folds cd + 3 + fin

/-- The `opening_queries` call's arguments, read off the head (`Whir.lqOqArgsV`). -/
def lqOqArgsL (q base folds cd : ℕ) : List V :=
  let o := eqEnd folds
  let h := lqHead q base folds cd o
  [.n h.2.2.2.2.1, .n h.2.2.2.2.2.1, .n h.2.2.2.2.2.2.1, .n 3, .n 5, .n (lqItersG o), .n h.2.1,
    .n h.2.2.2.1, .n 4]

/-- The body's calls and products after the head: `opening_queries`, the repeats' count, `level_repeats`,
the final level's `final_folds`, the root copied. -/
def lqRestB (q base folds leaf d cd mu fin : ℕ) : List Stmt :=
  let o := eqEnd folds
  let h := lqHead q base folds cd o
  let e := lqE q base folds cd
  let f := lqF q base folds cd fin
  [.call (oqName base folds leaf (d - cd)) (lqOqArgsL q base folds cd) [],
      osCst e (gw q), osMul e (e + 1) h.2.2.1, osCst (e + 2) (gw (q - 1)),
      .call levelRepeatsName [.n 3, .n (e + 1), .n (e + 2)] []] ++
    ((if fin = 1 then [osCst (e + 3) (gw q), .call (finalFoldsName mu) [.n 3, .n 2, .n (e + 3)] []] else []) ++
    [osCp f (lqRoot base o), osCp (f + 1) (lqRoot base o + 1)])

/-- The body before its `ret`. -/
abbrev lqPreB (q base folds leaf d cd mu fin : ℕ) : List Stmt := (lqBodyR q base folds leaf d cd mu fin).1

theorem lqBody_pre (q base folds leaf d cd mu fin : ℕ) :
    lqBody q base folds leaf d cd mu fin =
      lqPreB q base folds leaf d cd mu fin ⧺ [.ret ((lqBodyR q base folds leaf d cd mu fin).2.map V.n)] :=
  rfl

theorem lq_pow_filterMap {β : Type} (f : Stmt → Option β) (hf : ∀ d a b, f (osMul d a b) = none)
    (ds : List Bool) (acc k : ℕ) : (osPowSteps 0 ds acc k).1.filterMap f = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro s hs
  obtain ⟨d, a, b, rfl⟩ := osPowSteps_mem_mul 0 ds acc k s hs
  exact hf d a b

/-- The body's statements: the eq table's levels, the rest, its powers. -/
theorem lqPreB_eq (q base folds leaf d cd mu fin : ℕ) :
    lqPreB q base folds leaf d cd mu fin = osHeap (2 ^ (folds + 1) - 2) 6 ++
      ([osLd 8 1 0, osCst 9 (word 1 0), osAdd 10 9 8, osLd 10 7 0, osLd 8 7 1] ++ eqLevels 1 (folds - 1) 11) ++
      ((lqHead q base folds cd (eqEnd folds)).1 ++ (lqRestB q base folds leaf d cd mu fin ++
        (osPowSteps 0 (osPowDigits q) 0 (lqF q base folds cd fin + 2)).1 ++
        [osCp (lqF q base folds cd fin + 2 + osPowLen q)
          (osPowSteps 0 (osPowDigits q) 0 (lqF q base folds cd fin + 2)).2])) := by
  simp only [lqPreB, lqBodyR, eqTreeT, lqRestB, lqF, lqE, lqOqArgsL, List.append_assoc, List.cons_append,
    List.nil_append]

theorem lqPreB_straight (q base folds leaf d cd mu fin : ℕ) :
    (lqPreB q base folds leaf d cd mu fin).all Main.Stmt.straight = true := by
  rw [lqPreB_eq]
  by_cases hb : base = 1 <;> by_cases hfin : fin = 1 <;>
    simp [lqHead, lqRestB, eqwT, hb, hfin, osHeap, os_powSteps_straight, eqLevels_straight, Main.Stmt.straight] <;>
    split_ifs <;> simp

theorem lqPreB_allocs (q base folds leaf d cd mu fin : ℕ) :
    (lqPreB q base folds leaf d cd mu fin).filterMap Main.Stmt.allocSz =
      [(.n 7, .inr (.n 6)), (.n (lqCap (eqEnd folds)), .inr (.n (eqEnd folds))),
        (.n (lqFlags (eqEnd folds)), .inr (.n (eqEnd folds + 2)))] := by
  rw [lqPreB_eq]
  simp only [List.filterMap_append, lq_pow_filterMap Main.Stmt.allocSz (fun _ _ _ ↦ rfl),
    eqLevels_filterMap Main.Stmt.allocSz (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  by_cases hb : base = 1 <;> by_cases hfin : fin = 1 <;>
    simp only [lqHead, lqRestB, eqwT, hb, hfin, ↓reduceIte] <;> split_ifs <;> rfl

theorem lqPreB_addrs (q base folds leaf d cd mu fin : ℕ) :
    (lqPreB q base folds leaf d cd mu fin).filterMap Main.Stmt.addrS = [] := by
  rw [lqPreB_eq]
  simp only [List.filterMap_append, lq_pow_filterMap Main.Stmt.addrS (fun _ _ _ ↦ rfl),
    eqLevels_filterMap Main.Stmt.addrS (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  by_cases hb : base = 1 <;> by_cases hfin : fin = 1 <;>
    simp only [lqHead, lqRestB, eqwT, hb, hfin, ↓reduceIte] <;> split_ifs <;> rfl

/-- The final level's call of `final_folds`. -/
def lqFfCall (q base folds cd mu fin : ℕ) : List (Option V × FnId × List V × List V) :=
  if fin = 1 then [(none, finalFoldsName mu, [.n 3, .n 2, .n (lqE q base folds cd + 3)], [])] else []

theorem lqPreB_calls (q base folds leaf d cd mu fin : ℕ) :
    (lqPreB q base folds leaf d cd mu fin).filterMap Main.Stmt.callS =
      [(none, merkleCapName cd, [.n (lqCap (eqEnd folds)), .n (lqFlags (eqEnd folds))],
          [.n (lqRoot base (eqEnd folds)), .n (lqRoot base (eqEnd folds) + 1)]),
        (none, oqName base folds leaf (d - cd), lqOqArgsL q base folds cd, []),
        (none, levelRepeatsName, [.n 3, .n (lqE q base folds cd + 1), .n (lqE q base folds cd + 2)], [])] ++
        lqFfCall q base folds cd mu fin := by
  rw [lqPreB_eq]
  simp only [List.filterMap_append, lq_pow_filterMap Main.Stmt.callS (fun _ _ _ ↦ rfl),
    eqLevels_filterMap Main.Stmt.callS (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  by_cases hb : base = 1 <;> by_cases hfin : fin = 1 <;>
    simp only [lqHead, lqRestB, lqFfCall, lqOqArgsL, lqE, eqwT, hb, hfin, ↓reduceIte] <;> split_ifs <;> rfl

/-- **The body's loads**: the alphas at `1` (offsets below `folds`, or `0`), the eq table at `7`. -/
theorem lqPreB_loads (q base folds leaf d cd mu fin : ℕ) :
    ∀ x ∈ (lqPreB q base folds leaf d cd mu fin).filterMap Stmt.loadS,
      (x.1 = .n 1 ∧ (x.2 = 0 ∨ x.2 < folds)) ∨ x.1 = .n 7 := by
  intro x hx
  rw [lqPreB_eq] at hx
  have hh : ((lqHead q base folds cd (eqEnd folds)).1 ++ (lqRestB q base folds leaf d cd mu fin ++
      (osPowSteps 0 (osPowDigits q) 0 (lqF q base folds cd fin + 2)).1 ++
      [osCp (lqF q base folds cd fin + 2 + osPowLen q)
        (osPowSteps 0 (osPowDigits q) 0 (lqF q base folds cd fin + 2)).2])).filterMap Stmt.loadS = [] := by
    simp only [List.filterMap_append, lq_pow_filterMap Stmt.loadS (fun _ _ _ ↦ rfl)]
    by_cases hb : base = 1 <;> by_cases hfin : fin = 1 <;>
      simp only [lqHead, lqRestB, eqwT, hb, hfin, ↓reduceIte] <;> split_ifs <;> rfl
  simp only [List.filterMap_append, hh, List.append_nil, List.mem_append] at hx
  rcases hx with hx | hx | hx
  · simp [osHeap, Stmt.loadS] at hx
  · simp only [List.filterMap_cons, Stmt.loadS, osLd, osCst, osAdd, List.filterMap_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inr rfl
    · exact Or.inr rfl
  · obtain ⟨s, hs, he⟩ := List.mem_filterMap.mp hx
    rcases (eqLevels_mem 1 (folds - 1) 11 s hs).2 x.1 x.2 he with ⟨h1, h2, h3⟩ | h
    · exact Or.inl ⟨h1, Or.inr (by omega)⟩
    · exact Or.inr h

/-- **`level_queries` ends with its returns**: it is no loop helper. -/
theorem lq_notLoop {q base folds leaf d cd mu fin : ℕ} {name : FnId} {fn : Fn}
    (hf : coreProgram.find? name = some fn) (hb : fn.body = lqBody q base folds leaf d cd mu fin) :
    coreProgram.loop name = false := by
  rw [Program.loop_of_find? hf, Fn.loop, hb, lqBody_pre]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  rfl

/-! ## Placed -/

theorem lq_cap_lt {pd cd x e : ℕ} (hx : x < 2 ^ (pd + cd)) (he : e < 2) :
    2 * (2 ^ cd + x / 2 ^ pd) + e < 4 * 2 ^ cd := by
  have : x / 2 ^ pd < 2 ^ cd := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm]; exact hx
  omega

theorem lq_flag_lt {pd cd x : ℕ} (hx : x < 2 ^ (pd + cd)) : 2 ^ cd + x / 2 ^ pd < 2 * 2 ^ cd := by
  have : x / 2 ^ pd < 2 ^ cd := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm]; exact hx
  omega

/-! ## Every specialization -/

/-- The facts an entry of `lqTable` gives `lq_placedEP`: its `opening_queries` deployed, of its
base; the cap's depth, its check named; `λ^q`'s digits; the queries within a level's cells; the
final level's `final_folds` deployed. -/
def LqFacts (q base folds leaf d cd mu fin : ℕ) : Prop :=
  (oqEntry (lqOqN base folds leaf d cd)).map (·.1) = some (lqOqN base folds leaf d cd) ∧
    (lqOqS base folds leaf d cd).base = base ∧ base ≤ 1 ∧
    1 ≤ cd ∧ cd ≤ 8 ∧ osKindOf (merkleCapName cd) = some (.cap cd) ∧
    digitsVal (osPowDigits q) 1 = q ∧ 1 ≤ q ∧ q < ligPosCap ∧ fin ≤ 1 ∧
    (fin = 1 → (mu, ffLoopK mu) ∈ ffTable.map (·.2) ∧ 1 ≤ mu ∧ finalFoldsName mu ≠ levelRepeatsName)

/-- `LqFacts` by numbers: the entry and shape of the numbers `k` (`Whir/OqKey`). -/
def LqFactsK (k : List ℕ) (q base cd mu fin : ℕ) : Prop :=
  (oqEntryK k).isSome ∧ (oqShapeK k).base = base ∧ base ≤ 1 ∧
    1 ≤ cd ∧ cd ≤ 8 ∧ osKindOf (merkleCapName cd) = some (.cap cd) ∧
    digitsVal (osPowDigits q) 1 = q ∧ 1 ≤ q ∧ q < ligPosCap ∧ fin ≤ 1 ∧
    (fin = 1 → (mu, ffLoopK mu) ∈ ffTable.map (·.2) ∧ 1 ≤ mu ∧ finalFoldsName mu ≠ levelRepeatsName)

instance (k : List ℕ) (q base cd mu fin : ℕ) : Decidable (LqFactsK k q base cd mu fin) := by
  unfold LqFactsK; infer_instance

instance (q base folds leaf d cd mu fin : ℕ) : Decidable (LqFacts q base folds leaf d cd mu fin) :=
  decidable_of_iff (LqFactsK (oqKey base folds leaf (d - cd)) q base cd mu fin) <| by
    unfold LqFacts LqFactsK lqOqS lqOqN
    rw [oqEntry_name_iff', oqShapeOf_oqName]
    exact Iff.rfl

/-- **Every entry of `lqTable` has its facts**, by the kernel. -/
theorem lqTable_facts : ∀ e ∈ lqTable,
    LqFacts e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.1
      e.2.2.2.2.2.2.2.2 := by
  decide +kernel

theorem oq_mem_of_entry {name : FnId} (h : (oqEntry name).map (·.1) = some name) :
    (name, oqLoopOf name, oqFirstOf name, oqShapeOf name) ∈ openingQueriesLoops := by
  obtain ⟨e, hE, he1⟩ : ∃ e, oqEntry name = some e ∧ e.1 = name := by
    rcases hE : oqEntry name with _ | e
    · rw [hE] at h; simp at h
    · rw [hE] at h; simp at h; exact ⟨e, rfl, h⟩
  have heq : e = (name, oqLoopOf name, oqFirstOf name, oqShapeOf name) := by
    obtain ⟨a, b, c, d⟩ := e
    simp only at he1
    simp [oqLoopOf, oqFirstOf, oqShapeOf, hE, he1]
  rw [← heq]
  exact List.mem_of_find?_eq_some hE

/-- The final level's `final_folds` and its loop are their templates. -/
theorem lq_ff_fn {mu : ℕ} (h : (mu, ffLoopK mu) ∈ ffTable.map (·.2)) :
    FnIs (finalFoldsName mu) (osParams 3) (Whir.ffBody (ffLoopK mu)) ∧
      FnIs (ffLoopK mu) (osParams 4) (Whir.ffLoopBody mu (ffLoopK mu)) :=
  ffTable_ok _ ((ff_mem _ _).mpr h)

end
end LeanVM.Guest.B1
