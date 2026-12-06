/-
  LeanVM.Guest.B1.Place.LqProof

  `level_queries`' specializations: their walks and facts, for the placed proofs with pops (`LqProofP.lean`).
-/

module

public import LeanVM.Guest.B1.Place.Lq
public import LeanVM.Guest.B1.Place.LpProof
public import LeanVM.Guest.B1.Place.OsMean
public import LeanVM.Guest.B1.Place.SqAt
public import LeanVM.Guest.B1.Opening.QueriesFns
public import LeanVM.Guest.B1.Whir.OqKey
public import LeanVM.Guest.B1.Whir.TableKeys
public import LeanVM.Guest.B1.Whir.DataSpec
public import LeanVM.Guest.B1.Whir.HelperAll
import LeanVM.Guest.StmtsAppend

/-!
# `level_queries`, placed

At every frame pointer, the specialization's walk is straight-line (the cap's and the flags' `HeapBuf`s, their
hints, the distinct positions' count and its range check, `verify_merkle_cap`, `opening_queries`,
`level_repeats`, the final level's `final_folds`, `λ^q` by square and multiply). `LqFacts`: the facts an entry of
`lqTable` gives the placed proof (`LqProofP.lean`'s `lq_placedEP`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout

@[expose] public section

/-! ## The body -/

/-- The body before its `ret`. -/
abbrev lqPreB (q base folds leaf d cd mu nhs hbits fin : ℕ) : List Stmt :=
  lqBodyA q base folds leaf d cd mu nhs hbits fin

theorem lqBody_pre (q base folds leaf d cd mu nhs hbits fin : ℕ) :
    lqBody q base folds leaf d cd mu nhs hbits fin =
      lqPreB q base folds leaf d cd mu nhs hbits fin ⧺
        [.ret [.n (lqAll base + 3 + fin), .n (lqAll base + 4 + fin),
          .n (lqAll base + 5 + fin + osPowLen q)]] :=
  rfl

theorem lq_pow_filterMap {β : Type} (f : Stmt → Option β) (hf : ∀ d a b, f (osMul d a b) = none)
    (ds : List Bool) (acc k : ℕ) : (osPowSteps 0 ds acc k).1.filterMap f = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro s hs
  obtain ⟨d, a, b, rfl⟩ := osPowSteps_mem_mul 0 ds acc k s hs
  exact hf d a b

theorem lqPreB_straight (q base folds leaf d cd mu nhs hbits fin : ℕ) :
    (lqPreB q base folds leaf d cd mu nhs hbits fin).all Main.Stmt.straight = true := by
  by_cases hb : base = 1 <;> by_cases hfin : fin = 1 <;>
    simp [lqBodyA, lqHead, lqCalls, hb, hfin, osHeap, os_powSteps_straight, Main.Stmt.straight]

theorem lqPreB_allocs (q base folds leaf d cd mu nhs hbits fin : ℕ) :
    (lqPreB q base folds leaf d cd mu nhs hbits fin).filterMap Main.Stmt.allocSz =
      [(.n lqCap, .inr (.n 6)), (.n 9, .inr (.n 8))] := by
  simp only [lqPreB, lqBodyA, List.filterMap_append,
    lq_pow_filterMap Main.Stmt.allocSz (fun _ _ _ ↦ rfl)]
  by_cases hb : base = 1 <;> by_cases hfin : fin = 1 <;> simp only [lqHead, lqCalls, hb, hfin, ↓reduceIte] <;> rfl

theorem lqPreB_addrs (q base folds leaf d cd mu nhs hbits fin : ℕ) :
    (lqPreB q base folds leaf d cd mu nhs hbits fin).filterMap Main.Stmt.addrS = [] := by
  simp only [lqPreB, lqBodyA, List.filterMap_append,
    lq_pow_filterMap Main.Stmt.addrS (fun _ _ _ ↦ rfl)]
  by_cases hb : base = 1 <;> by_cases hfin : fin = 1 <;> simp only [lqHead, lqCalls, hb, hfin, ↓reduceIte] <;> rfl

/-- The final level's call of `final_folds`. -/
def lqFfCall (base mu nhs hbits fin : ℕ) : List (Option V × FnId × List V × List V) :=
  if fin = 1 then [(none, finalFoldsName mu nhs hbits, [.n 3, .n 2, .n (lqAll base + 3)], [])] else []

theorem lqPreB_calls (q base folds leaf d cd mu nhs hbits fin : ℕ) :
    (lqPreB q base folds leaf d cd mu nhs hbits fin).filterMap Main.Stmt.callS =
      [(none, merkleCapName cd, [.n lqCap, .n 9], [.n (lqRoot base), .n (lqRoot base + 1)]),
        (none, oqName base folds leaf (d - cd),
          [.n (lqCapL base), .n (lqFlagsL base), .n 1, .n 3, .n 5, .n lqItersG, .n (lqOddG base),
            .n (lqLast base), .n 4], []),
        (none, levelRepeatsName, [.n 3, .n (lqAll base + 1), .n (lqAll base + 2)], [])] ++
        lqFfCall base mu nhs hbits fin := by
  simp only [lqPreB, lqBodyA, List.filterMap_append,
    lq_pow_filterMap Main.Stmt.callS (fun _ _ _ ↦ rfl)]
  by_cases hb : base = 1 <;> by_cases hfin : fin = 1 <;>
    simp only [lqHead, lqCalls, lqFfCall, lqRoot, hb, hfin, ↓reduceIte] <;> rfl

theorem lqPreB_loads (q base folds leaf d cd mu nhs hbits fin : ℕ) :
    (lqPreB q base folds leaf d cd mu nhs hbits fin).filterMap Stmt.loadS = [] := by
  simp only [lqPreB, lqBodyA, List.filterMap_append,
    lq_pow_filterMap Stmt.loadS (fun _ _ _ ↦ rfl)]
  by_cases hb : base = 1 <;> by_cases hfin : fin = 1 <;> simp only [lqHead, lqCalls, hb, hfin, ↓reduceIte] <;> rfl

/-- **`level_queries` ends with its returns**: it is no loop helper. -/
theorem lq_notLoop {q base folds leaf d cd mu nhs hbits fin : ℕ} {name : FnId} {fn : Fn}
    (hf : coreProgram.find? name = some fn)
    (hb : fn.body = lqBody q base folds leaf d cd mu nhs hbits fin) :
    coreProgram.loop name = false := by
  rw [Program.loop_of_find? hf, Fn.loop, hb, lqBody_pre]
  simp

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
def LqFacts (q base folds leaf d cd mu nhs hbits fin : ℕ) : Prop :=
  (oqEntry (lqOqN base folds leaf d cd)).map (·.1) = some (lqOqN base folds leaf d cd) ∧
    (lqOqS base folds leaf d cd).base = base ∧ base ≤ 1 ∧
    1 ≤ cd ∧ cd ≤ 8 ∧ osKindOf (merkleCapName cd) = some (.cap cd) ∧
    digitsVal (osPowDigits q) 1 = q ∧ 1 ≤ q ∧ q < ligPosCap ∧ fin ≤ 1 ∧
    (fin = 1 → (mu, nhs, hbits, ffLoopK mu nhs hbits) ∈ ffTable.map (·.2) ∧ 1 ≤ nhs ∧ hbits ≤ mu + 1 ∧
      finalFoldsName mu nhs hbits ≠ levelRepeatsName)

/-- `LqFacts` by numbers: the entry and shape of the numbers `k` (`Whir/OqKey`). -/
def LqFactsK (k : List ℕ) (q base cd mu nhs hbits fin : ℕ) : Prop :=
  (oqEntryK k).isSome ∧ (oqShapeK k).base = base ∧ base ≤ 1 ∧
    1 ≤ cd ∧ cd ≤ 8 ∧ osKindOf (merkleCapName cd) = some (.cap cd) ∧
    digitsVal (osPowDigits q) 1 = q ∧ 1 ≤ q ∧ q < ligPosCap ∧ fin ≤ 1 ∧
    (fin = 1 → (mu, nhs, hbits, ffLoopK mu nhs hbits) ∈ ffTable.map (·.2) ∧ 1 ≤ nhs ∧ hbits ≤ mu + 1 ∧
      finalFoldsName mu nhs hbits ≠ levelRepeatsName)

instance (k : List ℕ) (q base cd mu nhs hbits fin : ℕ) :
    Decidable (LqFactsK k q base cd mu nhs hbits fin) := by
  unfold LqFactsK; infer_instance

instance (q base folds leaf d cd mu nhs hbits fin : ℕ) :
    Decidable (LqFacts q base folds leaf d cd mu nhs hbits fin) :=
  decidable_of_iff (LqFactsK (oqKey base folds leaf (d - cd)) q base cd mu nhs hbits fin) <| by
    unfold LqFacts LqFactsK lqOqS lqOqN
    rw [oqEntry_name_iff', oqShapeOf_oqName]
    exact Iff.rfl

/-- **Every entry of `lqTable` has its facts**, by the kernel. -/
theorem lqTable_facts : ∀ e ∈ lqTable,
    LqFacts e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.1
      e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.2 := by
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
theorem lq_ff_fn {mu nhs hbits : ℕ} (h : (mu, nhs, hbits, ffLoopK mu nhs hbits) ∈ ffTable.map (·.2)) :
    FnIs (finalFoldsName mu nhs hbits) (osParams 3) (Whir.ffBody (ffLoopK mu nhs hbits)) ∧
      FnIs (ffLoopK mu nhs hbits) (osParams 4) (Whir.ffLoopBody mu nhs hbits (ffLoopK mu nhs hbits)) :=
  ffTable_ok _ ((ff_mem _ _ _ _).mpr h)

end
end LeanVM.Guest.B1
