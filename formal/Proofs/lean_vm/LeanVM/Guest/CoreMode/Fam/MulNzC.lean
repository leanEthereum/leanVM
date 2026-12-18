/-
  LeanVM.Guest.CoreMode.Fam.MulNzC

  The back-solved products' check (`Res.mulNzB`) by runs of a body's statements, each run from
  explicitly stated named and nonzero values, so that each run is decided on its own.
-/

module

public import LeanVM.Guest.CoreMode.Fam.MulNz
public import LeanVM.Core.Renumber
public import LeanVM.Guest.Bridge.Track

/-!
# The back-solved products' check by runs

`mulNzB`'s one pass keeps the values named so far (`N`) and known nonzero (`K`). `mnRunB N K ss N' K'`: the pass over a
run `ss` from `N` and `K`, stated as lists, passes, and after it the named values include `N'` and the nonzero ones
`K'`. `mnChainB ss N K o runs`: the statements of `ss` from `o` in runs of the listed lengths, each from the values
the previous one states, the last run the rest. `mulNzC nz fn mz`: `mulNzB` when `mz` lists no run, else the chain from
`fn`'s parameters and `nz` (`vsOf`: values by index ranges, to state the values compactly). `mulNzC_sound` gives
`mulNzB_sound`'s conclusion (`walk_mn` over each run, the stated values within what the pass keeps).
-/

namespace LeanVM.Guest.Res

open LeanVM.Parameters LeanVM.Core LeanVM.Core.Memory LeanVM.Compiler

@[expose] public section

/-! ## The check -/

/-- The values `V.n i` of the index ranges `[lo, hi)`. -/
def vsOf (rs : List (ℕ × ℕ)) : List V := rs.flatMap fun r ↦ (List.range' r.1 (r.2 - r.1)).map V.n

/-- **A run's pass from stated values**: from the named values `N` and the nonzero ones `K`, the run `ss` passes, and
after it the named values include `N'` and the nonzero ones `K'`. -/
def mnRunB (N K : List V) (ss : List Stmt) (N' K' : List V) : Bool :=
  let r := mnL (nameAll {} N) (nameAll {} K) ss
  r.1 && N'.all (nameAll (nameAll {} N) r.2.2).contains && K'.all r.2.1.contains

/-- **The pass by runs**: the statements of `ss` from `o` in runs of the listed lengths, each from the values the
previous run states (`N`, `K` the first's), the last run the rest. -/
def mnChainB (ss : List Stmt) (N K : List V) (o : ℕ) : List (ℕ × List V × List V) → Bool
  | [] => mnRunB N K (ss.drop o) [] []
  | (n, N', K') :: rest => mnRunB N K ((ss.drop o).take n) N' K' && mnChainB ss N' K' (o + n) rest

/-- **The check, by runs `mz`** when it lists any (`mnChainB` from the parameters and the values `nz`), else in one
pass (`mulNzB`). -/
def mulNzC (nz : List V) (fn : Fn) (mz : List (ℕ × List V × List V)) : Bool :=
  bif mz.isEmpty then mulNzB nz fn else mnChainB fn.body fn.params nz 0 mz

theorem mnChainB_nil {ss : List Stmt} {N K : List V} {o : ℕ} (h : mnRunB N K (ss.drop o) [] [] = true) :
    mnChainB ss N K o [] = true := h

theorem mnChainB_cons {ss : List Stmt} {N K : List V} {o n : ℕ} {N' K' : List V} {rest : List (ℕ × List V × List V)}
    (h1 : mnRunB N K ((ss.drop o).take n) N' K' = true) (h2 : mnChainB ss N' K' (o + n) rest = true) :
    mnChainB ss N K o ((n, N', K') :: rest) = true := by
  simp only [mnChainB, h1, h2, Bool.and_self]

/-- **The check by runs**, its runs' passes decided apart. -/
theorem mulNzC_of_chain {nz : List V} {fn : Fn} {mz : List (ℕ × List V × List V)} (hne : mz ≠ [])
    (h : mnChainB fn.body fn.params nz 0 mz = true) : mulNzC nz fn mz = true := by
  cases mz with
  | nil => exact absurd rfl hne
  | cons p ps => exact h

/-! ## A run of one `match`, by its arms

A `match` of many arms is too heavy for one evaluation; its run is decided by groups of its arms instead
(`mnRunB_of_arms`): each arm passes from the stated values, and names (with them) each value of `D`, which the values
stated after the run are among. -/

/-- A statement's arms: a `match`'s, else none. -/
def armsOf : Stmt → List (List Stmt)
  | .match_ _ arms => arms
  | _ => []

/-- Whether a statement is a `match` of at least one arm. -/
def isMatch : Stmt → Bool
  | .match_ _ (_ :: _) => true
  | _ => false

/-- **Arms' passes from stated values**: each arm passes from `N` and `K`, and with `N` names each value of `D`. -/
def mnArmsB (N K : List V) (arms : List (List Stmt)) (D : List V) : Bool :=
  arms.all fun arm ↦ (mnL (nameAll {} N) (nameAll {} K) arm).1 &&
    D.all (nameAll (nameAll {} N) (mnL (nameAll {} N) (nameAll {} K) arm).2.2).contains

theorem mnA_fst {N K : VMap Unit} : ∀ arms : List (List Stmt), (mnA N K arms).1 = arms.all fun a ↦ (mnL N K a).1
  | [] => rfl
  | a :: as => by rw [mnA_cons, List.all_cons, mnA_fst as]

theorem mnA_snd {N K : VMap Unit} :
    ∀ arms : List (List Stmt), (mnA N K arms).2 = arms.map fun a ↦ (mnL N K a).2.2
  | [] => rfl
  | a :: as => by rw [mnA_cons, List.map_cons, mnA_snd as]

/-- **A run of one `match`, by its arms**: each arm's pass (`mnArmsB`), the values stated after it among those
stated before it and `D`, the nonzero ones among those before it (a `match` keeps them). -/
theorem mnRunB_of_arms {N K N' K' D : List V} {ss : List Stmt} (hl : ss.length = 1)
    (hm : isMatch (ss.headD (.ret [])) = true) (ha : mnArmsB N K ((armsOf (ss.headD (.ret []))).drop 0) D = true)
    (hN : N'.all (nameAll (nameAll {} N) D).contains = true) (hK : K'.all (nameAll {} K).contains = true) :
    mnRunB N K ss N' K' = true := by
  obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp hl
  rw [List.drop_zero] at ha
  simp only [List.headD_cons] at hm ha
  cases s with
  | match_ x arms =>
    cases arms with
    | nil => simp [isMatch] at hm
    | cons a as =>
      simp only [armsOf, mnArmsB, List.all_eq_true, Bool.and_eq_true] at ha
      simp only [List.all_eq_true] at hN hK
      have hr : mnL (nameAll {} N) (nameAll {} K) [.match_ x (a :: as)] =
          ((mnA (nameAll {} N) (nameAll {} K) (a :: as)).1, nameAll {} K,
            common (nameAll {} N) (mnA (nameAll {} N) (nameAll {} K) (a :: as)).2) := by
        rw [mnL_cons, mnS_match]
        simp [mnL]
      simp only [mnRunB, hr, Bool.and_eq_true, List.all_eq_true, mnA_fst, mnA_snd]
      refine ⟨⟨fun arm harm ↦ (ha arm harm).1, fun v hv ↦ ?_⟩, hK⟩
      rw [contains_nameAll]
      by_cases h0 : (nameAll {} N).contains v = true
      · exact Or.inr h0
      left
      have hD : v ∈ D := by
        rcases (contains_nameAll D _ v).mp (hN v hv) with h | h
        · exact h
        · exact absurd h h0
      have hin : ∀ arm ∈ a :: as, v ∈ (mnL (nameAll {} N) (nameAll {} K) arm).2.2 := fun arm harm ↦ by
        rcases (contains_nameAll _ _ v).mp ((ha arm harm).2 v hD) with h | h
        · exact h
        · exact absurd h h0
      have h0' : (nameAll {} N).contains v = false := by simpa using h0
      simp only [common, List.map_cons, List.map_map, List.mem_filter, List.all_eq_true, List.mem_map,
        Function.comp_def, List.contains_iff_mem, h0', Bool.not_false, and_true]
      refine ⟨hin a List.mem_cons_self, ?_⟩
      rintro _ ⟨a', ha', rfl⟩
      exact List.mem_filter.mpr ⟨hin a' (List.mem_cons_of_mem _ ha'), by simp [h0']⟩
  | _ => simp [isMatch] at hm

/-- **Arms by groups**: those of the group from `a` of at most `b` arms, then those from `a + b`. -/
theorem mnArmsB_chunk {N K D : List V} {arms : List (List Stmt)} {a b : ℕ}
    (h1 : mnArmsB N K ((arms.drop a).take b) D = true) (h2 : mnArmsB N K (arms.drop (a + b)) D = true) :
    mnArmsB N K (arms.drop a) D = true := by
  rw [← List.take_append_drop b (arms.drop a), List.drop_drop]
  unfold mnArmsB at h1 h2 ⊢
  rw [List.all_append, h1, Bool.true_and]
  simpa [Nat.add_comm] using h2

/-- **No arm left.** -/
theorem mnArmsB_end {N K D : List V} {arms : List (List Stmt)} {a : ℕ} (h : arms.length ≤ a) :
    mnArmsB N K (arms.drop a) D = true := by
  rw [List.drop_eq_nil_of_le h]
  rfl

/-! ## Soundness -/

section Sound

variable {rd : Reader} {σ : Val} {params : List V}

/-- The values of a list, as a map from the empty one, within a map `M` holding each. -/
theorem contains_of_all {L : List V} {M : VMap Unit} (h : ∀ x ∈ L, M.contains x = true) {v : V}
    (hv : (nameAll {} L).contains v = true) : M.contains v = true := by
  rcases (contains_nameAll L {} v).mp hv with hv | hv
  · exact h v hv
  · simp [KMap.contains] at hv

/-- **A run's pass is sound**: `walk_mn`, and after a run that falls through, the stated values named and nonzero. -/
theorem mnRun_sound {N K N' K' : List V} {ss : List Stmt} {pre es : List Ev} (h : mnRunB N K ss N' K' = true)
    (hN : NInv (nameAll {} N) params pre) (hK : KInv σ (nameAll {} K)) (he : outEvs (walk σ ss) = some es)
    (hh : ∀ e ∈ es, e.Holds rd σ) :
    GoodM params σ pre es ∧ ∀ es', walk σ ss = .fall es' →
      KInv σ (nameAll {} K') ∧ NInv (nameAll {} N') params (pre ++ es') := by
  simp only [mnRunB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hb, hN'⟩, hK'⟩ := h
  obtain ⟨hg, hf⟩ := walk_mn ss hb hN hK he hh
  refine ⟨hg, fun es' hw ↦ ?_⟩
  obtain ⟨hK1, hN1⟩ := hf es' hw
  exact ⟨fun v hv ↦ hK1 v (contains_of_all hK' hv), fun v hv ↦ hN1 v (contains_of_all hN' hv)⟩

/-- **The pass by runs is sound**: each run's (`mnRun_sound`), the next from the values the previous one states. -/
theorem mnChain_sound {ss : List Stmt} : ∀ (rest : List (ℕ × List V × List V)) {N K : List V} {o : ℕ}
    {pre es : List Ev}, mnChainB ss N K o rest = true → NInv (nameAll {} N) params pre → KInv σ (nameAll {} K) →
      outEvs (walk σ (ss.drop o)) = some es → (∀ e ∈ es, e.Holds rd σ) → GoodM params σ pre es
  | [], _, _, _, _, _, h, hN, hK, he, hh => (mnRun_sound h hN hK he hh).1
  | (n, N', K') :: rest, N, K, o, pre, es, h, hN, hK, he, hh => by
    simp only [mnChainB, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hsplit : ss.drop o = (ss.drop o).take n ++ ss.drop (o + n) := by
      rw [← List.drop_drop]
      exact (List.take_append_drop n _).symm
    rw [hsplit, Bridge.walk_append] at he
    cases hA : walk σ ((ss.drop o).take n) with
    | fall es1 =>
      rw [hA] at he
      simp only [Out.seq] at he
      rw [outEvs_pre] at he
      obtain ⟨es2, h2e, rfl⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨hg1, hf1⟩ := mnRun_sound h1 hN hK (by rw [hA]; rfl) fun e he' ↦ hh e (List.mem_append_left _ he')
      obtain ⟨hK1, hN1⟩ := hf1 es1 hA
      exact goodM_append hg1 (mnChain_sound rest h2 hN1 hK1 h2e fun e he' ↦ hh e (List.mem_append_right _ he'))
    | ret es1 vs =>
      rw [hA] at he
      simp only [Out.seq] at he
      exact (mnRun_sound h1 hN hK (by rw [hA]; exact he) hh).1
    | stuck =>
      rw [hA] at he
      simp [Out.seq, outEvs] at he

/-- **The check by runs is sound**: `mulNzB_sound`'s conclusion. -/
theorem mulNzC_sound {nz : List V} {fn : Fn} {mz : List (ℕ × List V × List V)} (h : mulNzC nz fn mz = true)
    (hnz : ∀ v ∈ nz, σ v ≠ 0) {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs)
    (hh : ∀ e ∈ es, e.Holds rd σ) :
    ∀ pre d a b rest, es = pre ++ .atom (.mul d a b) :: rest →
      (¬ NamedBy fn.params pre a → σ b ≠ 0) ∧ (¬ NamedBy fn.params pre b → σ a ≠ 0) := by
  unfold mulNzC at h
  cases hm : mz.isEmpty
  · rw [hm, Bool.cond_false] at h
    intro pre d a b rest he
    have h0 : NInv (nameAll {} fn.params) fn.params [] := fun v hv => by
      rcases (contains_nameAll fn.params {} v).mp hv with hv | hv
      · exact Or.inl hv
      · simp [KMap.contains] at hv
    have hK0 : KInv σ (nameAll {} nz) := fun v hv => by
      rcases (contains_nameAll nz {} v).mp hv with hv | hv
      · exact hnz v hv
      · simp [KMap.contains] at hv
    simpa using mnChain_sound mz h h0 hK0 (by rw [List.drop_zero, hw]; rfl) hh pre d a b rest he
  · rw [hm, Bool.cond_true] at h
    exact mulNzB_sound h hnz hw hh

end Sound

end

end LeanVM.Guest.Res

/-- info: 'LeanVM.Guest.Res.mulNzC_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Res.mulNzC_sound
