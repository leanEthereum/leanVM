/-
  LeanVM.Guest.B1.Place.LqProof

  `level_queries`' specializations: their walks and facts, for the placed proofs with pops (`LqProofP.lean`).
-/

module

public import LeanVM.Guest.B1.Place.Lq
public import LeanVM.Guest.B1.Place.OsMean
import LeanVM.Guest.B1.Place.SqAt
public import LeanVM.Guest.B1.Whir.OqKey
public import LeanVM.Guest.B1.Whir.TableKeys
public import LeanVM.Guest.B1.Whir.DataSpec
import LeanVM.Guest.B1.Whir.HelperAll
import LeanVM.Core.StmtsAppend
public import LeanVM.Guest.B1.Whir.Witness

/-!
# `level_queries`, placed

At every frame pointer, the specialization's walk is straight-line (the eq table, the cap's and the flags'
`HeapBuf`s, their hints, `verify_merkle_cap`, the counts, `opening_queries`, the final level's `final_folds`, `λ^q`
by square and multiply). `LqFacts`: the facts an entry of `lqTable` gives the placed proof (`LqProofP.lean`'s
`lq_placedEP`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout

@[expose] public section

/-! ## The body -/

/-- The body before its `ret`. -/
abbrev lqPreB (q base folds leaf d cd mu fin : ℕ) : List Stmt := (lqBodyR q base folds leaf d cd mu fin).1

/-- The values it returns. -/
abbrev lqRetsB (q base folds leaf d cd mu fin : ℕ) : List ℕ := (lqBodyR q base folds leaf d cd mu fin).2

theorem lqBody_pre (q base folds leaf d cd mu fin : ℕ) :
    lqBody q base folds leaf d cd mu fin =
      lqPreB q base folds leaf d cd mu fin ⧺ [.ret ((lqRetsB q base folds leaf d cd mu fin).map V.n)] :=
  rfl

theorem lq_pow_filterMap {β : Type} (f : Stmt → Option β) (hf : ∀ d a b, f (osMul d a b) = none)
    (ds : List Bool) (acc k : ℕ) : (osPowSteps 0 ds acc k).1.filterMap f = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro s hs
  obtain ⟨d, a, b, rfl⟩ := osPowSteps_mem_mul 0 ds acc k s hs
  exact hf d a b

/-- A statement of the eq table's levels below level `n`: a challenge's load (offset below `n`),
a load of the table (offset below `2^(n+1) - 2`), a constant, a sum or a product. -/
def EqStmt (n : ℕ) (s : Stmt) : Prop :=
  (∃ d o, s = osLd d 1 o ∧ o < n) ∨ (∃ d o, s = osLd d 7 o ∧ o < 2 ^ (n + 1) - 2) ∨
    (∃ k c, s = osCst k c) ∨ (∃ d a b, s = osAdd d a b) ∨ (∃ d a b, s = osMul d a b)

theorem EqStmt.mono {n m : ℕ} (h : n ≤ m) {s : Stmt} (hs : EqStmt n s) : EqStmt m s := by
  have : 2 ^ (n + 1) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rcases hs with ⟨d, o, rfl, ho⟩ | ⟨d, o, rfl, ho⟩ | h3 | h4 | h5
  · exact .inl ⟨d, o, rfl, by omega⟩
  · exact .inr (.inl ⟨d, o, rfl, by omega⟩)
  · exact .inr (.inr (.inl h3))
  · exact .inr (.inr (.inr (.inl h4)))
  · exact .inr (.inr (.inr (.inr h5)))

theorem eqLevel_stmts {t k : ℕ} (ht : 1 ≤ t) : ∀ s ∈ eqLevel t k, EqStmt (t + 1) s := by
  intro s hs
  have h2 : 2 ≤ 2 ^ t := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht
  have e1 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
  have e2 : 2 ^ (t + 1 + 1) = 4 * 2 ^ t := by rw [pow_succ, pow_succ]; ring
  unfold eqLevel at hs
  rcases List.mem_append.mp hs with hs | hs
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact .inl ⟨k, t, rfl, by omega⟩
    · exact .inr (.inr (.inl ⟨_, _, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))
  · obtain ⟨l, hl, hsl⟩ := List.mem_flatten.mp hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    rw [List.mem_range] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
    rcases hsl with rfl | rfl | rfl | rfl | rfl
    · exact .inr (.inl ⟨_, _, rfl, by omega⟩)
    · exact .inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩)))
    · exact .inr (.inl ⟨_, _, rfl, by omega⟩)
    · exact .inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩)))
    · exact .inr (.inl ⟨_, _, rfl, by omega⟩)

theorem eqLevels_stmts : ∀ (f t k : ℕ), 1 ≤ t → ∀ s ∈ eqLevels t f k, EqStmt (t + f) s
  | 0, _, _, _, s, hs => by simp [eqLevels] at hs
  | f + 1, t, k, ht, s, hs => by
    rw [eqLevels, List.mem_append] at hs
    rcases hs with hs | hs
    · exact (eqLevel_stmts ht s hs).mono (by omega)
    · have := eqLevels_stmts f (t + 1) _ (by omega) s hs
      exact this.mono (by omega)

/-- **Every statement of the eq table but its buffer**, below `n ≥ 1` levels. -/
theorem eqTree_stmts {n : ℕ} (hn : 1 ≤ n) :
    ∀ s ∈ [osLd 8 1 0, osCst 9 (word 1 0), osAdd 10 9 8, osLd 10 7 0, osLd 8 7 1] ++ eqLevels 1 (n - 1) 11,
      EqStmt n s := by
  have h2 : 2 ≤ 2 ^ (n + 1) - 2 := by
    have : 4 ≤ 2 ^ (n + 1) := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact .inl ⟨_, _, rfl, by omega⟩
    · exact .inr (.inr (.inl ⟨_, _, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))
    · exact .inr (.inl ⟨_, _, rfl, by omega⟩)
    · exact .inr (.inl ⟨_, _, rfl, by omega⟩)
  · have := eqLevels_stmts (n - 1) 1 11 le_rfl s hs
    rwa [show 1 + (n - 1) = n by omega] at this

theorem EqStmt.straight {n : ℕ} {s : Stmt} (h : EqStmt n s) : Main.Stmt.straight s = true := by
  rcases h with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl

theorem EqStmt.none {n : ℕ} {β : Type} (f : Stmt → Option β) (hl : ∀ d p o, f (osLd d p o) = none)
    (hc : ∀ k c, f (osCst k c) = none) (ha : ∀ d a b, f (osAdd d a b) = none)
    (hm : ∀ d a b, f (osMul d a b) = none) {s : Stmt} (h : EqStmt n s) : f s = none := by
  rcases h with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  exacts [hl _ _ _, hl _ _ _, hc _ _, ha _ _ _, hm _ _ _]

/-- The eq table's statements, but its buffer. -/
abbrev eqTreeA (n : ℕ) : List Stmt :=
  [osLd 8 1 0, osCst 9 (word 1 0), osAdd 10 9 8, osLd 10 7 0, osLd 8 7 1] ++ eqLevels 1 (n - 1) 11

theorem eqTreeT_eq (n : ℕ) : eqTreeT n = osHeap (2 ^ (n + 1) - 2) 6 ++ eqTreeA n := rfl

theorem eqTreeA_filterMap {n : ℕ} (hn : 1 ≤ n) {β : Type} (f : Stmt → Option β)
    (hl : ∀ d p o, f (osLd d p o) = none) (hc : ∀ k c, f (osCst k c) = none)
    (ha : ∀ d a b, f (osAdd d a b) = none) (hm : ∀ d a b, f (osMul d a b) = none) :
    (eqTreeA n).filterMap f = [] :=
  List.filterMap_eq_nil_iff.mpr fun s hs ↦ (eqTree_stmts hn s hs).none f hl hc ha hm

theorem eqTreeA_straight {n : ℕ} (hn : 1 ≤ n) : (eqTreeA n).all Main.Stmt.straight = true :=
  List.all_eq_true.mpr fun s hs ↦ (eqTree_stmts hn s hs).straight

/-- **The eq table's loads**: the challenges below `n` and the table below `2^(n+1) - 2`. -/
theorem eqTreeA_loads {n : ℕ} (hn : 1 ≤ n) :
    ∀ x ∈ (eqTreeA n).filterMap Stmt.loadS, (x.1 = .n 1 ∧ x.2 < n) ∨ (x.1 = .n 7 ∧ x.2 < 2 ^ (n + 1) - 2) := by
  intro x hx
  obtain ⟨s, hs, hsx⟩ := List.mem_filterMap.mp hx
  rcases eqTree_stmts hn s hs with ⟨d, o, rfl, ho⟩ | ⟨d, o, rfl, ho⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
      ⟨_, _, _, rfl⟩
  · simp only [Stmt.loadS, Option.some.injEq] at hsx; subst hsx; exact .inl ⟨rfl, ho⟩
  · simp only [Stmt.loadS, Option.some.injEq] at hsx; subst hsx; exact .inr ⟨rfl, ho⟩
  all_goals simp [Stmt.loadS] at hsx

/-! ### What a level's rows fold by -/

/-- `lqTabT`'s statements, but its buffer. -/
def lqTabA (base folds : ℕ) : List Stmt := if base = 1 then l0TabA else eqTreeA folds

theorem lqTabT_eq (base folds : ℕ) : lqTabT base folds = osHeap (lqTabLen base folds) 6 ++ lqTabA base folds := by
  unfold lqTabT lqTabLen lqTabA
  split
  · rfl
  · exact eqTreeT_eq folds

theorem lqTabA_filterMap {base folds : ℕ} (hn : 1 ≤ folds) {β : Type} (f : Stmt → Option β)
    (hl : ∀ d p o, f (osLd d p o) = none) (hc : ∀ k c, f (osCst k c) = none)
    (ha : ∀ d a b, f (osAdd d a b) = none) (hm : ∀ d a b, f (osMul d a b) = none)
    (hh : ∀ v ds, f (.atom (.hint (.limbs v ds))) = none) (hk : ∀ a b, f (.atom (.assertInK a b)) = none) :
    (lqTabA base folds).filterMap f = [] := by
  unfold lqTabA
  split
  · simp only [osLd, osCst, osAdd, osMul] at hl hc ha hm
    simp [l0TabA, l0HalfW, conjT, List.range_succ, osLd, osCst, osAdd, osMul, hl, hc, ha, hm,
      hh, hk]
  · exact eqTreeA_filterMap hn f hl hc ha hm

theorem lqTabA_straight {base folds : ℕ} (hn : 1 ≤ folds) : (lqTabA base folds).all Main.Stmt.straight = true := by
  unfold lqTabA
  split
  · decide +kernel
  · exact eqTreeA_straight hn

/-- **The loads of what a level's rows fold by**: the challenges below `folds` (`6` at level `0`) and the buffer. -/
theorem lqTabA_loads {base folds : ℕ} (hn : 1 ≤ folds) (hb6 : base = 1 → folds = 6) :
    ∀ x ∈ (lqTabA base folds).filterMap Stmt.loadS,
      (x.1 = .n 1 ∧ x.2 < folds) ∨ (x.1 = .n 7 ∧ x.2 < lqTabLen base folds) := by
  by_cases hb : base = 1
  · obtain rfl := hb6 hb
    subst hb
    rw [lqTabA, ite_eq_left rfl]
    decide +kernel
  · rw [lqTabA, lqTabLen, ite_eq_right hb, ite_eq_right hb]
    exact eqTreeA_loads hn

/-- The eq table's last row's statements fall through, with no buffer, frame run, call or load. -/
theorem eqwT_filterMap {β : Type} (f : Stmt → Option β) (hc : ∀ k c, f (osCst k c) = none)
    (hm : ∀ d a b, f (osMul d a b) = none) (n k : ℕ) : (eqwT n k).1.filterMap f = [] := by
  unfold eqwT; split <;> simp [hc, hm]

theorem eqwT_straight (n k : ℕ) : (eqwT n k).1.all Main.Stmt.straight = true := by
  unfold eqwT; split <;> rfl

theorem lqPreB_straight {q base folds leaf d cd mu fin : ℕ} (hn : 1 ≤ folds) :
    (lqPreB q base folds leaf d cd mu fin).all Main.Stmt.straight = true := by
  rw [lqPreB, lqBodyR]
  simp only [List.all_append, lqTabT_eq, lqTabA_straight hn, Bool.and_true]
  by_cases hb : base = 1 <;> by_cases hfin : fin = 1 <;>
    simp [lqHead, eqwT_straight, hb, hfin, osHeap, os_powSteps_straight, Main.Stmt.straight]

theorem lqPreB_allocs {q base folds leaf d cd mu fin : ℕ} (hn : 1 ≤ folds) :
    (lqPreB q base folds leaf d cd mu fin).filterMap Main.Stmt.allocSz =
      [(.n 7, .inr (.n 6)), (.n (lqCap (lqTabEnd base folds)), .inr (.n (lqTabEnd base folds))),
        (.n (lqFlags (lqTabEnd base folds)), .inr (.n (lqTabEnd base folds + 2)))] := by
  rw [lqPreB, lqBodyR]
  simp only [List.filterMap_append, lqTabT_eq, lqTabA_filterMap hn Main.Stmt.allocSz (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl), lq_pow_filterMap Main.Stmt.allocSz (fun _ _ _ ↦ rfl)]
  by_cases hb : base = 1 <;> by_cases hfin : fin = 1 <;>
    simp [-List.filterMap_eq_nil_iff, List.filterMap_cons, lqHead,
      eqwT_filterMap Main.Stmt.allocSz (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl), osHeap, hb, hfin,
      Main.Stmt.allocSz]

theorem lqPreB_addrs {q base folds leaf d cd mu fin : ℕ} (hn : 1 ≤ folds) :
    (lqPreB q base folds leaf d cd mu fin).filterMap Main.Stmt.addrS = [] := by
  rw [lqPreB, lqBodyR]
  simp only [List.filterMap_append, lqTabT_eq, lqTabA_filterMap hn Main.Stmt.addrS (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl), lq_pow_filterMap Main.Stmt.addrS (fun _ _ _ ↦ rfl)]
  by_cases hb : base = 1 <;> by_cases hfin : fin = 1 <;>
    simp [-List.filterMap_eq_nil_iff, List.filterMap_cons, lqHead,
      eqwT_filterMap Main.Stmt.addrS (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl), osHeap, hb, hfin,
      Main.Stmt.addrS]

/-- The final level's call of `final_folds`, at its value `k` of `g^q`. -/
def lqFfCall (mu fin k : ℕ) : List (Option V × FnId × List V × List V) :=
  if fin = 1 then [(none, finalFoldsName mu, [.n 3, .n 2, .n k], [])] else []

/-- `level_queries`' first value past its head: the final level's `g^q` (`osCst e (gw q)`). -/
abbrev lqE (q base folds cd : ℕ) : ℕ := (lqHead q base folds cd (lqTabEnd base folds)).2.2.2.2.2.2.2

theorem lqPreB_calls {q base folds leaf d cd mu fin : ℕ} (hn : 1 ≤ folds) :
    (lqPreB q base folds leaf d cd mu fin).filterMap Main.Stmt.callS =
      [(none, merkleCapName cd, [.n (lqCap (lqTabEnd base folds)), .n (lqFlags (lqTabEnd base folds))],
          [.n (lqRoot (lqTabEnd base folds)), .n (lqRoot (lqTabEnd base folds) + 1)]),
        (none, oqName base folds leaf (d - cd), lqOqArgsV q base folds cd, [])] ++
        lqFfCall mu fin (lqE q base folds cd) := by
  rw [lqPreB, lqBodyR]
  simp only [List.filterMap_append, lqTabT_eq, lqTabA_filterMap hn Main.Stmt.callS (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl), lq_pow_filterMap Main.Stmt.callS (fun _ _ _ ↦ rfl)]
  by_cases hb : base = 1 <;> by_cases hfin : fin = 1 <;>
    simp [-List.filterMap_eq_nil_iff, List.filterMap_cons, lqHead,
      eqwT_filterMap Main.Stmt.callS (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl), osHeap, hb, hfin,
      Main.Stmt.callS, lqFfCall, lqOqArgsV, lqE]

theorem lqPreB_loads (q base folds leaf d cd mu fin : ℕ) :
    (lqPreB q base folds leaf d cd mu fin).filterMap Stmt.loadS = (lqTabA base folds).filterMap Stmt.loadS := by
  rw [lqPreB, lqBodyR]
  simp only [List.filterMap_append, lqTabT_eq, lq_pow_filterMap Stmt.loadS (fun _ _ _ ↦ rfl)]
  by_cases hb : base = 1 <;> by_cases hfin : fin = 1 <;>
    simp [-List.filterMap_eq_nil_iff, List.filterMap_cons, lqHead,
      eqwT_filterMap Stmt.loadS (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl), osHeap, hb, hfin, Stmt.loadS]

/-- **`level_queries` ends with its returns**: it is no loop helper. -/
theorem lq_notLoop {q base folds leaf d cd mu fin : ℕ} {name : FnId} {fn : Fn}
    (hf : coreProgram.find? name = some fn)
    (hb : fn.body = lqBody q base folds leaf d cd mu fin) :
    coreProgram.loop name = false := by
  rw [Program.loop_of_find? hf, Fn.loop, hb, lqBody_pre]
  simp [lqRetsB, lqBodyR]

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
rows' folds; the final level's `final_folds` deployed. -/
def LqFacts (q base folds leaf d cd mu fin : ℕ) : Prop :=
  (oqEntry (lqOqN base folds leaf d cd)).map (·.1) = some (lqOqN base folds leaf d cd) ∧
    (lqOqS base folds leaf d cd).base = base ∧ base ≤ 1 ∧
    1 ≤ cd ∧ cd ≤ 8 ∧ osKindOf (merkleCapName cd) = some (.cap cd) ∧
    digitsVal (osPowDigits q) 1 = q ∧ 1 ≤ q ∧ q < ligPosCap ∧ fin ≤ 1 ∧ 1 ≤ folds ∧ folds < 7 ∧ (base = 1 → folds = 6) ∧
    (fin = 1 → (mu, ffLoopK mu) ∈ ffTable.map (·.2) ∧ 1 ≤ mu)

/-- `LqFacts` by numbers: the entry and shape of the numbers `k` (`Whir/OqKey`). -/
def LqFactsK (k : List ℕ) (q base folds cd mu fin : ℕ) : Prop :=
  (oqEntryK k).isSome ∧ (oqShapeK k).base = base ∧ base ≤ 1 ∧
    1 ≤ cd ∧ cd ≤ 8 ∧ osKindOf (merkleCapName cd) = some (.cap cd) ∧
    digitsVal (osPowDigits q) 1 = q ∧ 1 ≤ q ∧ q < ligPosCap ∧ fin ≤ 1 ∧ 1 ≤ folds ∧ folds < 7 ∧ (base = 1 → folds = 6) ∧
    (fin = 1 → (mu, ffLoopK mu) ∈ ffTable.map (·.2) ∧ 1 ≤ mu)

instance (k : List ℕ) (q base folds cd mu fin : ℕ) : Decidable (LqFactsK k q base folds cd mu fin) := by
  unfold LqFactsK; infer_instance

instance (q base folds leaf d cd mu fin : ℕ) : Decidable (LqFacts q base folds leaf d cd mu fin) :=
  decidable_of_iff (LqFactsK (oqKey base folds leaf (d - cd)) q base folds cd mu fin) <| by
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
