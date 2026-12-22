/-
  LeanVM.Guest.B1.Pcs.PathPlacedWalk

  `pcs_path`, placed: a function's calls by their index, the statements of its shapes, and the
  calls of the walked windows.
-/

module

public import LeanVM.Guest.B1.Pcs.PathPlacedSame
public import LeanVM.Guest.B1.Pcs.PathOwn
public import LeanVM.Guest.B1.Pcs.Walk
import LeanVM.Guest.Memory.GuestWf

/-!
# `pcs_path`, placed: the walked windows

A tie of `pcs_path` that hashes calls `shake_window` once a window. Each call reads the node above
the window before in that call's run, and leaves a run that the path returns. The placed framework
(`completeAt_flatDemO`) takes the calls as a list; here they are read by their index.

* `atAllO_range`, `outsOk_at`, `takenOuts_at`, `regionsOk_at`, `callsMatch_at`, `outRegion_at`,
  `memL_lins_at`, `kidsDemO_map`, `kidsOBound_map`: what the framework asks of the calls
  `(List.range m).map kid`, call by call;
* `kidsValid_range`, `popsKids_map`: a valid node's callees and their pops, call by call;
* `pathStB`, `quietB`, `dispOf`: the statements of `pcs_path`'s shapes, those that set up no frame
  and pop nothing, and a dispatch's parts; `filterMap_around`, `filterMap_blocks`: what a body
  filters to around its walk;
* `pwWinT_*`, `pcsWalkT_*`: the walk's statements, frames and dispatches;
* `winKid`, `winKid_dem`: window `v`'s call, complete from `shake_window`'s placed lemma;
* `winKid_out`, `winKid_lin`, `winNode_held`, `winNode_region`: its results, the node it reads and
  where that node lies;
* `flatten_windows_take`, `shakePops_windows`, `getD_popsKids`: the windows' siblings in a row,
  a callee's pops by its index;
* `runW_win`, `walkWords`: a whole window's run, the words of the windows' frames.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## Lists by their index -/

/-- A list is its entries by index. -/
theorem eq_map_range_getD {α : Type} (d : α) (l : List α) :
    l = (List.range' 0 l.length).map fun v ↦ l.getD v d := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul]
  rw [List.getD_eq_getElem _ _ h1]

theorem getD_append_length {α : Type} (l : List α) (a : α) (l' : List α) (d : α) {s : ℕ}
    (h : l.length = s) : (l ++ a :: l').getD s d = a := by
  subst h
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem getD_take_pred (l : List ℕ) {v : ℕ} (hv : v ≠ 0) :
    (l.take v).getD (v - 1) 0 = l.getD (v - 1) 0 := by
  simp [List.getD_eq_getElem?_getD, Nat.sub_lt (Nat.pos_of_ne_zero hv) Nat.one_pos]

/-- What a list filters to, block by block, each block one entry. -/
theorem filterMap_blocks {α β : Type} (g : α → Option β) (f : ℕ → List α) (h : ℕ → β) :
    ∀ l : List ℕ, (∀ v ∈ l, (f v).filterMap g = [h v]) →
      ((l.map f).flatten).filterMap g = l.map h
  | [], _ => rfl
  | v :: l, hl => by
    rw [List.map_cons, List.flatten_cons, List.filterMap_append, hl v (List.Mem.head _),
      filterMap_blocks g f h l fun u hu ↦ hl u (List.Mem.tail _ hu)]
    rfl

/-- What a list filters to, where the lists around a part of it filter to nothing. -/
theorem filterMap_around {α β : Type} (g : α → Option β) {l1 l3 : List α} (W : List α)
    (h1 : l1.filterMap g = []) (h3 : l3.filterMap g = []) :
    (l1 ++ (W ++ l3)).filterMap g = W.filterMap g := by
  rw [List.filterMap_append, List.filterMap_append, h1, h3, List.nil_append, List.append_nil]

/-! ## Calls by their index -/

/-- The calls `(List.range' s n).map kid` placed, each after the frame pointers, results and
demands before it. -/
theorem atAllO_range' (kid : ℕ → KidO) (n : ℕ) : ∀ (s : ℕ) (pre : List ℕ)
    (po : List (List E × Layout)) (pd : List Layout) (fps : List ℕ)
    (outs : List (List E × Layout)) (dems : List Layout),
    pre.length = s → po.length = s → pd.length = s → fps.length = n → outs.length = n →
    dems.length = n →
    atAllO pre po pd ((List.range' s n).map kid) fps outs dems =
      (List.range' s n).map fun v ↦ (kid v).at ((pre ++ fps).take v) ((po ++ outs).take v)
        ((pd ++ dems).take v) ((pre ++ fps).getD v 0) ((pd ++ dems).getD v []) := by
  induction n with
  | zero =>
    intro s pre po pd fps outs dems _ _ _ _ _ _
    simp [atAllO]
  | succ n ih =>
    intro s pre po pd fps outs dems h1 h2 h3 h4 h5 h6
    rcases fps with _ | ⟨p, ps⟩
    · simp at h4
    rcases outs with _ | ⟨o, os⟩
    · simp at h5
    rcases dems with _ | ⟨d, ds⟩
    · simp at h6
    have e1 : (pre ++ p :: ps).take s = pre := List.take_left' h1
    have e2 : (po ++ o :: os).take s = po := List.take_left' h2
    have e3 : (pd ++ d :: ds).take s = pd := List.take_left' h3
    have e4 : (pre ++ p :: ps).getD s 0 = p := getD_append_length _ _ _ _ h1
    have e5 : (pd ++ d :: ds).getD s [] = d := getD_append_length _ _ _ _ h3
    have h := ih (s + 1) (pre ++ [p]) (po ++ [o]) (pd ++ [d]) ps os ds (by simp [h1])
      (by simp [h2]) (by simp [h3]) (by simpa using h4) (by simpa using h5) (by simpa using h6)
    simp only [List.append_assoc, List.singleton_append] at h
    rw [List.range'_succ, List.map_cons, List.map_cons, atAllO, h, e1, e2, e3, e4, e5]

section ByIndex

variable (K : ℕ → Kid) (O : ℕ → List E × Layout)

theorem outsOk_range' (n : ℕ) : ∀ s : ℕ,
    OutsOk ((List.range' s n).map K) ((List.range' s n).map O) →
    ∀ v, s ≤ v → v < s + n → (K v).taken = true → (K v).Out (O v).1 (O v).2 := by
  induction n with
  | zero =>
    intro s _ v h1 h2
    omega
  | succ n ih =>
    intro s h v h1 h2 ht
    rw [List.range'_succ, List.map_cons, List.map_cons] at h
    obtain ⟨h0, hs⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
    · exact h0 ht
    · exact ih (s + 1) hs v h1' (by omega) ht

theorem takenOuts_range' (n : ℕ) : ∀ s : ℕ,
    takenOuts ((List.range' s n).map K) ((List.range' s n).map O) =
      (List.range' s n).flatMap fun v ↦ if (K v).taken then (O v).2 else [] := by
  induction n with
  | zero =>
    intro s
    simp [takenOuts]
  | succ n ih =>
    intro s
    rw [List.range'_succ, List.map_cons, List.map_cons, takenOuts, ih (s + 1), List.flatMap_cons]

theorem regionsOk_range' {R : ℕ → Prop} (n : ℕ) : ∀ (s : ℕ) (Dacc : ℕ → Prop),
    (∀ v, s ≤ v → v < s + n → (K v).taken = true → ∀ i, RegionL (K v).Lin i →
      R i ∨ Dacc i ∨ ∃ u, s ≤ u ∧ u < v ∧ (K u).taken = true ∧ RegionL (O u).2 i) →
    RegionsOk R Dacc ((List.range' s n).map K) ((List.range' s n).map O) := by
  induction n with
  | zero =>
    intro s Dacc _
    show True
    trivial
  | succ n ih =>
    intro s Dacc h
    rw [List.range'_succ, List.map_cons, List.map_cons]
    refine ⟨fun ht i hi ↦ ?_, ih (s + 1) _ fun v h1 h2 ht i hi ↦ ?_⟩
    · rcases h s le_rfl (by omega) ht i hi with h | h | ⟨u, hu1, hu2, -⟩
      · exact Or.inl h
      · exact Or.inr h
      · omega
    · rcases h v (by omega) (by omega) ht i hi with h | h | ⟨u, hu1, hu2, hu3, hu4⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl h))
      · rcases Nat.eq_or_lt_of_le hu1 with rfl | hu1'
        · exact Or.inr (Or.inl (Or.inr ⟨hu3, hu4⟩))
        · exact Or.inr (Or.inr ⟨u, hu1', hu2, hu3, hu4⟩)

theorem callsMatch_range' {σ : Val} (C : ℕ → Call) (n : ℕ) : ∀ s : ℕ,
    (∀ v, s ≤ v → v < s + n → (C v).f = (K v).f ∧ (C v).taken = (K v).taken ∧
      ((K v).taken = true → (C v).args.map σ = (K v).args ∧ (C v).rets.map σ = (O v).1)) →
    CallsMatch σ ((List.range' s n).map C) ((List.range' s n).map K) ((List.range' s n).map O) := by
  induction n with
  | zero =>
    intro s _
    show True
    trivial
  | succ n ih =>
    intro s h
    rw [List.range'_succ, List.map_cons, List.map_cons, List.map_cons]
    obtain ⟨a, b, c⟩ := h s le_rfl (by omega)
    exact ⟨a, b, c, ih (s + 1) fun v h1 h2 ↦ h v (by omega) (by omega)⟩

theorem outRegion_range' {i : ℕ} (n : ℕ) : ∀ (s v : ℕ), s ≤ v → v < s + n → (K v).taken = true →
    RegionL (O v).2 i → outRegion ((List.range' s n).map K) ((List.range' s n).map O) i := by
  induction n with
  | zero =>
    intro s v h1 h2
    omega
  | succ n ih =>
    intro s v h1 h2 ht hi
    rw [List.range'_succ, List.map_cons, List.map_cons]
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
    · exact Or.inl ⟨ht, hi⟩
    · exact Or.inr (ih (s + 1) v h1' (by omega) ht hi)

end ByIndex

/-- The entered calls complete with demands, call by call. -/
theorem kidsDemO_map {κ : ℕ} {T : Reader → Tree → Prop} (kid : ℕ → KidO) (B : ℕ → ℕ) :
    ∀ l : List ℕ, (∀ v ∈ l, (kid v).taken = true → ∀ ps os ds, CompleteAtDem fs cert κ (kid v).f
      (fun p ↦ (kid v).Lin (ps ++ [p]) os ds) ((kid v).args ps) (fun p ↦ (kid v).Out (ps ++ [p]))
      T (B v)) → KidsDemO fs cert κ T (l.map kid) (l.map B)
  | [], _ => trivial
  | v :: l, h => ⟨h v (List.Mem.head _), kidsDemO_map kid B l fun u hu ↦ h u (List.Mem.tail _ hu)⟩

/-- The words of calls that are all entered: the sum of their bounds. -/
theorem kidsOBound_map (kid : ℕ → KidO) (B : ℕ → ℕ) : ∀ l : List ℕ,
    (∀ v ∈ l, (kid v).taken = true) → kidsOBound fs (l.map kid) (l.map B) = (l.map B).sum
  | [], _ => rfl
  | v :: l, h => by
    have ih := kidsOBound_map kid B l fun u hu ↦ h u (List.Mem.tail _ hu)
    simp only [List.map_cons, kidsOBound, List.headD_cons, List.tail_cons, List.sum_cons,
      h v (List.Mem.head _), ↓reduceIte, ih]

/-! ## The calls `(List.range m).map kid`, placed -/

section Placed

variable (kid : ℕ → KidO)

/-- Call `v` of the calls placed at `fps`, with the results `outs` and the demands `dems`. -/
def kidAt (fps : List ℕ) (outs : List (List E × Layout)) (dems : List Layout) (v : ℕ) : Kid :=
  (kid v).at (fps.take v) (outs.take v) (dems.take v) (fps.getD v 0) (dems.getD v [])

variable {m : ℕ} {fps : List ℕ} {outs : List (List E × Layout)} {dems : List Layout}

theorem atAllO_range (h4 : fps.length = m) (h5 : outs.length = m) (h6 : dems.length = m) :
    atAllO [] [] [] ((List.range m).map kid) fps outs dems =
      (List.range' 0 m).map (kidAt kid fps outs dems) := by
  rw [List.range_eq_range']
  exact atAllO_range' kid m 0 [] [] [] fps outs dems rfl rfl rfl h4 h5 h6

theorem outs_range (h5 : outs.length = m) :
    outs = (List.range' 0 m).map fun v ↦ outs.getD v ([], []) := by
  have h := eq_map_range_getD (([], []) : List E × Layout) outs
  rw [h5] at h
  exact h

/-- The results of an entered call satisfy its `Out`. -/
theorem outsOk_at (h4 : fps.length = m) (h5 : outs.length = m) (h6 : dems.length = m)
    (hok : OutsOk (atAllO [] [] [] ((List.range m).map kid) fps outs dems) outs) {v : ℕ}
    (hv : v < m) (ht : (kid v).taken = true) :
    (kid v).Out (fps.take v ++ [fps.getD v 0]) (outs.getD v ([], [])).1 (outs.getD v ([], [])).2
      (dems.getD v []) := by
  have h : OutsOk ((List.range' 0 m).map (kidAt kid fps outs dems))
      ((List.range' 0 m).map fun v ↦ outs.getD v ([], [])) := by
    rw [← outs_range h5, ← atAllO_range kid h4 h5 h6]
    exact hok
  exact outsOk_range' _ _ m 0 h v (Nat.zero_le _) (by omega) ht

/-- The layouts the entered calls return, in order. -/
theorem takenOuts_at (h4 : fps.length = m) (h5 : outs.length = m) (h6 : dems.length = m) :
    takenOuts (atAllO [] [] [] ((List.range m).map kid) fps outs dems) outs =
      (List.range m).flatMap fun v ↦ if (kid v).taken then (outs.getD v ([], [])).2 else [] := by
  have h := takenOuts_range' (kidAt kid fps outs dems) (fun v ↦ outs.getD v ([], [])) m 0
  rw [← outs_range h5, ← atAllO_range kid h4 h5 h6] at h
  rw [h, List.range_eq_range']
  rfl

/-- Each entered call reads the caller's region or an earlier call's returned layout. -/
theorem regionsOk_at {R Dacc : ℕ → Prop} (h4 : fps.length = m) (h5 : outs.length = m)
    (h6 : dems.length = m)
    (h : ∀ v < m, (kid v).taken = true → ∀ i,
      RegionL ((kid v).Lin (fps.take v ++ [fps.getD v 0]) (outs.take v) (dems.take v) ++
        dems.getD v []) i →
      R i ∨ Dacc i ∨ ∃ u < v, (kid u).taken = true ∧ RegionL (outs.getD u ([], [])).2 i) :
    RegionsOk R Dacc (atAllO [] [] [] ((List.range m).map kid) fps outs dems) outs := by
  have h' := regionsOk_range' (R := R) (kidAt kid fps outs dems) (fun v ↦ outs.getD v ([], [])) m 0
    Dacc fun v _ h2 ht i hi ↦ by
      rcases h v (by omega) ht i hi with a | a | ⟨u, hu, b⟩
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr ⟨u, Nat.zero_le _, hu, b⟩)
  rw [← outs_range h5, ← atAllO_range kid h4 h5 h6] at h'
  exact h'

/-- The frames a body sets up match the calls. -/
theorem callsMatch_at {σ : Val} (C : ℕ → Call) (h4 : fps.length = m) (h5 : outs.length = m)
    (h6 : dems.length = m)
    (h : ∀ v < m, (C v).f = (kid v).f ∧ (C v).taken = (kid v).taken ∧
      ((kid v).taken = true → (C v).args.map σ = (kid v).args (fps.take v) ∧
        (C v).rets.map σ = (outs.getD v ([], [])).1)) :
    CallsMatch σ ((List.range' 0 m).map C)
      (atAllO [] [] [] ((List.range m).map kid) fps outs dems) outs := by
  have h' := callsMatch_range' (σ := σ) (kidAt kid fps outs dems) (fun v ↦ outs.getD v ([], [])) C
    m 0 fun v _ h2 ↦ h v (by omega)
  rw [← outs_range h5, ← atAllO_range kid h4 h5 h6] at h'
  exact h'

/-- An entered call's returned layout is in the calls' out region. -/
theorem outRegion_at {i : ℕ} (h4 : fps.length = m) (h5 : outs.length = m) (h6 : dems.length = m)
    {v : ℕ} (hv : v < m) (ht : (kid v).taken = true) (hi : RegionL (outs.getD v ([], [])).2 i) :
    outRegion (atAllO [] [] [] ((List.range m).map kid) fps outs dems) outs i := by
  have h' := outRegion_range' (i := i) (kidAt kid fps outs dems) (fun v ↦ outs.getD v ([], [])) m 0
    v (Nat.zero_le _) (by omega) ht hi
  rw [← outs_range h5, ← atAllO_range kid h4 h5 h6] at h'
  exact h'

/-- The memory holds the calls' words, call by call. -/
theorem memL_lins_at {rd : Reader} (h4 : fps.length = m) (h5 : outs.length = m)
    (h6 : dems.length = m)
    (h : ∀ v < m, MemL rd ((kid v).Lin (fps.take v ++ [fps.getD v 0]) (outs.take v) (dems.take v) ++
      dems.getD v [])) :
    MemL rd (Kid.lins (atAllO [] [] [] ((List.range m).map kid) fps outs dems)) := by
  rw [atAllO_range kid h4 h5 h6]
  intro q hq
  obtain ⟨k, hk, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hk
  have hv' : v < m := by
    have := (List.mem_range'_1.mp hv).2
    omega
  exact h v hv' q hq

end Placed

/-! ## A valid node's callees -/

theorem kidsValid_range' {P : Core.Program} {rd : Reader} {σ : Val} (C : ℕ → Call) (t : ℕ → Tree)
    (n : ℕ) : ∀ s : ℕ,
    Tree.KidsValid P rd σ ((List.range' s n).map C) ((List.range' s n).map t) →
    ∀ v, s ≤ v → v < s + n → (t v).name = (C v).f ∧
      ((C v).taken = true → (t v).Valid P rd ((C v).args.map σ) ((C v).rets.map σ)) := by
  induction n with
  | zero =>
    intro s _ v h1 h2
    omega
  | succ n ih =>
    intro s h v h1 h2
    rw [List.range'_succ, List.map_cons, List.map_cons] at h
    obtain ⟨hn, hv, hs⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
    · exact ⟨hn, fun ht ↦ by rwa [ite_eq_left ht] at hv⟩
    · exact ih (s + 1) hs v h1' (by omega)

/-- The callees' pops, tree by tree. -/
theorem popsKids_map {P : Core.Program} {rd : Reader} (t : ℕ → Tree) : ∀ l : List ℕ,
    Tree.popsKids P rd (l.map t) = l.map fun v ↦ (t v).pops P rd
  | [] => by simp [Tree.popsKids]
  | v :: l => by simp [Tree.popsKids, popsKids_map t l]

theorem length_popsKids {P : Core.Program} {rd : Reader} : ∀ ks : List Tree,
    (Tree.popsKids P rd ks).length = ks.length
  | [] => by simp [Tree.popsKids]
  | k :: ks => by simp [Tree.popsKids, length_popsKids ks]

end
end LeanVM.Guest.B1

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL spliceS)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanVM.Guest.B1.Digest (popSD flatND splice_flatND)
open LeanPcs

@[expose] public noncomputable section

/-! ## The statements of `pcs_path`'s shapes -/

/-- A statement of `pcs_path`'s shapes: a load, a check, a constant, a product, a range check, a
witness hint, a dispatch or a call. -/
def pathStB : Stmt → Bool
  | .atom (.load _ _ _) => true
  | .atom (.assertEq _ _) => true
  | .atom (.const _ _) => true
  | .atom (.mul _ _ _) => true
  | .atom (.rangeCheck _ _ _ _ _) => true
  | .atom (.hint (.witness _ _)) => true
  | .dispatch _ _ _ _ => true
  | .call _ _ _ => true
  | _ => false

/-- An atom that is no computed hint passes, whatever follows it. -/
theorem nextOk_of_not_computed {a : Atom} (h : isComputed a = false) (rest : List Stmt) :
    Stmt.nextOk isComputed pinsInverse (.atom a) rest = true := by
  cases rest with
  | nil => simp [Stmt.nextOk, Stmt.headOk, h]
  | cons t _ => cases t <;> simp [Stmt.nextOk, Stmt.headOk, h]

/-- **What the placed framework asks of every statement of `pcs_path`'s shapes**: it is flat,
allocates nothing, names no run and is no computed hint. -/
theorem pathStB_facts : ∀ s : Stmt, pathStB s = true →
    Stmt.flat s = true ∧ noLoadIte s = true ∧ flatND s = true ∧ Main.Stmt.allocSz s = none ∧
      Main.Stmt.addrS s = none ∧ ∀ rest, Stmt.nextOk isComputed pinsInverse s rest = true := by
  intro s h
  cases s with
  | atom a =>
    cases a with
    | hint x =>
      cases x with
      | witness _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl, nextOk_of_not_computed rfl⟩
      | _ => exact absurd h (by simp [pathStB])
    | _ =>
      first
        | exact ⟨rfl, rfl, rfl, rfl, rfl, nextOk_of_not_computed rfl⟩
        | exact absurd h (by simp [pathStB])
  | dispatch _ _ _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩
  | call _ _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩
  | _ => exact absurd h (by simp [pathStB])

/-- A dispatch's selector, callees, arguments and results. -/
def dispOf : Stmt → Option (V × List FnId × List V × List V)
  | .dispatch x fs args rets => some (x, fs, args, rets)
  | _ => none

/-- A statement that sets up no frame and pops nothing: a load, a check, a constant, a product or
a range check. -/
def quietB : Stmt → Bool
  | .atom (.load _ _ _) => true
  | .atom (.assertEq _ _) => true
  | .atom (.const _ _) => true
  | .atom (.mul _ _ _) => true
  | .atom (.rangeCheck _ _ _ _ _) => true
  | _ => false

theorem quietB_facts : ∀ s : Stmt, quietB s = true →
    pathStB s = true ∧ popSD s = none ∧ dispOf s = none ∧ ∀ σ : Val, Stmt.callSF σ s = none := by
  intro s h
  cases s with
  | atom a =>
    cases a <;> first
      | exact ⟨rfl, rfl, rfl, fun _ ↦ rfl⟩
      | exact absurd h (by simp [quietB])
  | _ => exact absurd h (by simp [quietB])

section Quiet

variable {l : List Stmt}

theorem quiet_st (h : l.all quietB = true) : l.all pathStB = true :=
  List.all_eq_true.mpr fun s hs ↦ (quietB_facts s (List.all_eq_true.mp h s hs)).1

theorem quiet_popSD (h : l.all quietB = true) : l.filterMap popSD = [] :=
  List.filterMap_eq_nil_iff.mpr fun s hs ↦ (quietB_facts s (List.all_eq_true.mp h s hs)).2.1

theorem quiet_dispOf (h : l.all quietB = true) : l.filterMap dispOf = [] :=
  List.filterMap_eq_nil_iff.mpr fun s hs ↦ (quietB_facts s (List.all_eq_true.mp h s hs)).2.2.1

theorem quiet_callSF (h : l.all quietB = true) (σ : Val) : l.filterMap (Stmt.callSF σ) = [] :=
  List.filterMap_eq_nil_iff.mpr fun s hs ↦ (quietB_facts s (List.all_eq_true.mp h s hs)).2.2.2 σ

end Quiet

section Static

variable {l : List Stmt} (h : l.all pathStB = true)
include h

theorem st_flat : l.all Stmt.flat = true :=
  List.all_eq_true.mpr fun s hs ↦ (pathStB_facts s (List.all_eq_true.mp h s hs)).1

theorem st_noLoadIte : l.all noLoadIte = true :=
  List.all_eq_true.mpr fun s hs ↦ (pathStB_facts s (List.all_eq_true.mp h s hs)).2.1

theorem st_flatND : l.all flatND = true :=
  List.all_eq_true.mpr fun s hs ↦ (pathStB_facts s (List.all_eq_true.mp h s hs)).2.2.1

theorem st_allocSz : l.filterMap Main.Stmt.allocSz = [] :=
  List.filterMap_eq_nil_iff.mpr fun s hs ↦
    (pathStB_facts s (List.all_eq_true.mp h s hs)).2.2.2.1

theorem st_addrS : l.filterMap Main.Stmt.addrS = [] :=
  List.filterMap_eq_nil_iff.mpr fun s hs ↦
    (pathStB_facts s (List.all_eq_true.mp h s hs)).2.2.2.2.1

/-- A body of such statements and its return has no unpinned computed hint. -/
theorem st_pinned (vs : List V) :
    Stmt.blockNextOk isComputed pinsInverse (l ⧺ [.ret vs]) = true := by
  refine blockNextOk_of_all fun s hs rest ↦ ?_
  rcases List.mem_append.mp hs with hs | hs
  · exact (pathStB_facts s (List.all_eq_true.mp h s hs)).2.2.2.2.2 rest
  · rw [List.mem_singleton.mp hs]
    rfl

end Static

/-- Every dispatch of a body picks a callee, where each one's selector is a power of `g` naming
one. -/
theorem dispOk_of {σ : Val} {l : List Stmt}
    (h : ∀ q ∈ l.filterMap dispOf, ∃ j < q.2.1.length, j < 2 ^ 64 - 1 ∧
      σ q.1 = ofK (addressOfIndex j)) : ∀ s ∈ l, DispOk σ s := by
  intro s hs
  cases s with
  | dispatch x fs a r => exact h (x, fs, a, r) (List.mem_filterMap.mpr ⟨_, hs, rfl⟩)
  | _ => trivial

/-! ## The walk's statements -/

section WalkStatic

variable (leaf wins rec : V) (c : ℕ)

theorem pwWinT_st (v : ℕ) : (pwWinT leaf wins rec c v).all pathStB = true := by
  rcases v with _ | u <;> rfl

theorem pwWinT_popSD (v : ℕ) : (pwWinT leaf wins rec c v).filterMap popSD = [none] := by
  rcases v with _ | u <;> rfl

theorem pwWinT_dispOf (v : ℕ) : (pwWinT leaf wins rec c v).filterMap dispOf =
    [(.n (pwAt c v), shakeWindowNames, [pwUp leaf c v], [.n (pwRun c v)])] := by
  rcases v with _ | u <;> rfl

theorem pwWinT_callSF (σ : Val) (v : ℕ) : (pwWinT leaf wins rec c v).filterMap (Stmt.callSF σ) =
    [(none, shakeWindowNames.getD (logG (σ (.n (pwAt c v)))) 0, [pwUp leaf c v],
      [.n (pwRun c v)])] := by
  rcases v with _ | u <;> rfl

theorem pcsWalkT_st (n : ℕ) : (pcsWalkT leaf wins rec n c).all pathStB = true :=
  List.all_eq_true.mpr fun s hs ↦ by
    obtain ⟨_, hl, hs⟩ := List.mem_flatten.mp hs
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hl
    exact List.all_eq_true.mp (pwWinT_st leaf wins rec c v) s hs

/-- A walk's skeleton: a frame a window. -/
theorem pcsWalkT_popSD (n : ℕ) :
    (pcsWalkT leaf wins rec n c).filterMap popSD = List.replicate n none := by
  rw [pcsWalkT, filterMap_blocks popSD _ (fun _ ↦ none) _ fun v _ ↦ pwWinT_popSD leaf wins rec c v,
    List.map_const', List.length_range]

/-- A walk's dispatches: a window's selector, `shake_window`'s arms, the node it starts from and
its run. -/
theorem pcsWalkT_dispOf (n : ℕ) : (pcsWalkT leaf wins rec n c).filterMap dispOf =
    (List.range n).map fun v ↦
      (.n (pwAt c v), shakeWindowNames, [pwUp leaf c v], [.n (pwRun c v)]) := by
  rw [pcsWalkT, filterMap_blocks dispOf _ _ _ fun v _ ↦ pwWinT_dispOf leaf wins rec c v]

/-- A walk's frames under a valuation. -/
theorem pcsWalkT_callSF (σ : Val) (n : ℕ) :
    (pcsWalkT leaf wins rec n c).filterMap (Stmt.callSF σ) = (List.range n).map fun v ↦
      (none, shakeWindowNames.getD (logG (σ (.n (pwAt c v)))) 0, [pwUp leaf c v],
        [.n (pwRun c v)]) := by
  rw [pcsWalkT, filterMap_blocks (Stmt.callSF σ) _ _ _ fun v _ ↦ pwWinT_callSF leaf wins rec c σ v]

end WalkStatic

/-- The frame a window's dispatch sets up, at a valuation that holds the walk's honest values. -/
def winCall (leaf : V) (c q v : ℕ) : Call :=
  ⟨shakeWindowNames.getD (pathWindow q v) 0, [pwUp leaf c v], [.n (pwRun c v)], true⟩

/-- **A walk's frames at its honest values**: window `v`'s is the arm of its order bits. -/
theorem pcsWalkT_calls {rd : Reader} {σ : Val} {c n q : ℕ} {run : ℕ → E}
    (hσ : PwHonest rd σ c n q run) (leaf wins rec : V) :
    flatCalls (pcsWalkT leaf wins rec n c) σ = (List.range' 0 n).map (winCall leaf c q) := by
  rw [flatCalls, pcsWalkT_callSF, List.map_map, List.range_eq_range']
  refine List.map_congr_left fun v hv ↦ ?_
  have hv' : v < n := by
    have := (List.mem_range'_1.mp hv).2
    omega
  have h64 : pathWindow q v < 2 ^ 64 - 1 := lt_of_lt_of_le (pathWindow_lt q v) (by decide)
  show Main.mkCall σ (none, shakeWindowNames.getD (logG (σ (.n (pwAt c v)))) 0, _, _) = _
  rw [hσ.win_eq hv', logG_gen_pow h64]
  rfl

/-- **A walk's dispatches pick an arm**, at a valuation that holds the walk's honest values. -/
theorem pcsWalkT_disp {rd : Reader} {σ : Val} {c n q : ℕ} {run : ℕ → E}
    (hσ : PwHonest rd σ c n q run) (leaf wins rec : V) :
    ∀ y ∈ (pcsWalkT leaf wins rec n c).filterMap dispOf, ∃ j < y.2.1.length, j < 2 ^ 64 - 1 ∧
      σ y.1 = ofK (addressOfIndex j) := by
  intro y hy
  rw [pcsWalkT_dispOf] at hy
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
  have hv' := List.mem_range.mp hv
  exact ⟨pathWindow q v, pathWindow_lt q v, lt_of_lt_of_le (pathWindow_lt q v) (by decide),
    by rw [← gen_pow_eq_ofK]; exact hσ.win_eq hv'⟩

/-! ## A window's call -/

/-- Where a window's run lies, its call's frame at `fp`. -/
def winRunE (q v fp : ℕ) : ℕ :=
  fp + LeanVM.Guest.B2C.cert (shakeWindowNames.getD (pathWindow q v) 0) (.n 1)

/-- Where the node window `v` starts from lies: the leaf's node, or the node above the window
before, its call's frame at `prev`. -/
def winNodeE (q leafE v prev : ℕ) : ℕ := if v = 0 then leafE else winRunE q (v - 1) prev + pcsTop

/-- The words of window `v`'s run. -/
def winRunW (p : Walked) (v : ℕ) : List E :=
  shakeRunW (pathWindow p.leafIndex v) qw (p.nodes.getD (qw * v) default)
    ((p.siblings.drop (qw * v)).take qw)

/-- The pointer to window `v`'s run, the calls' frames at `fps`. -/
def winRunP (q : ℕ) (fps : List ℕ) (v : ℕ) : E := ptr (winRunE q v (fps.getD v 0))

/-- **Window `v`'s call**: the arm of the window's order bits, on the node it starts from, which
it reads; it returns the pointer to its run and the run's words, and demands nothing. -/
def winKid (p : Walked) (leafE v : ℕ) : KidO :=
  ⟨shakeWindowNames.getD (pathWindow p.leafIndex v) 0, true,
    fun ps ↦ [ptr (winNodeE p.leafIndex leafE v (ps.getD (v - 1) 0))],
    fun ps _ _ ↦ [(winNodeE p.leafIndex leafE v (ps.dropLast.getD (v - 1) 0),
      digestOdd (p.nodes.getD (qw * v) default))],
    fun ps rets Lout Ldem ↦ (rets = [ptr (winRunE p.leafIndex v (ps.getLastD 0))] ∧
      Lout = [(winRunE p.leafIndex v (ps.getLastD 0), winRunW p v)]) ∧ Ldem = []⟩

/-- **A window's call is complete**, within its frame, by a tree exact at every node. -/
theorem winKid_dem (p : Walked) (leafE : ℕ) {v : ℕ}
    (hlen : ((p.siblings.drop (qw * v)).take qw).length = qw) (ps : List ℕ)
    (os : List (List E × Main.Layout)) (ds : List Main.Layout) :
    CompleteAtDem LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 (winKid p leafE v).f
      (fun fp ↦ (winKid p leafE v).Lin (ps ++ [fp]) os ds) ((winKid p leafE v).args ps)
      (fun fp ↦ (winKid p leafE v).Out (ps ++ [fp]))
      (fun rd t ↦ t.Every (ExactAt coreProgram rd))
      (LeanVM.Guest.B2C.fs (shakeWindowNames.getD (pathWindow p.leafIndex v) 0)) := by
  have h := CompleteAtDem.ofFBT (shake_window_placedF (pathWindow_lt p.leafIndex v)
    (p.nodes.getD (qw * v) default) hlen (winNodeE p.leafIndex leafE v (ps.getD (v - 1) 0))
    [(winNodeE p.leafIndex leafE v (ps.getD (v - 1) 0), digestOdd (p.nodes.getD (qw * v) default))]
    (List.mem_singleton_self _))
  show CompleteAtDem _ _ _ (shakeWindowNames.getD (pathWindow p.leafIndex v) 0)
    (fun fp ↦ [(winNodeE p.leafIndex leafE v ((ps ++ [fp]).dropLast.getD (v - 1) 0),
      digestOdd (p.nodes.getD (qw * v) default))])
    [ptr (winNodeE p.leafIndex leafE v (ps.getD (v - 1) 0))]
    (fun fp rets Lout Ldem ↦
      (rets = [ptr (winRunE p.leafIndex v ((ps ++ [fp]).getLastD 0))] ∧
        Lout = [(winRunE p.leafIndex v ((ps ++ [fp]).getLastD 0), winRunW p v)]) ∧ Ldem = []) _ _
  simp only [dropLast_snoc, getLastD_snoc]
  exact h.mono (fun rd t hT ↦ hT.2) le_rfl

/-- A window's results: the pointer to its run, the run's words, no demand. -/
theorem winKid_out {p : Walked} {leafE v : ℕ} {pre : List ℕ} {fp : ℕ} {r : List E}
    {Lo Ld : Main.Layout} (h : (winKid p leafE v).Out (pre ++ [fp]) r Lo Ld) :
    r = [ptr (winRunE p.leafIndex v fp)] ∧ Lo = [(winRunE p.leafIndex v fp, winRunW p v)] ∧
      Ld = [] := by
  have h' : (r = [ptr (winRunE p.leafIndex v ((pre ++ [fp]).getLastD 0))] ∧
      Lo = [(winRunE p.leafIndex v ((pre ++ [fp]).getLastD 0), winRunW p v)]) ∧ Ld = [] := h
  rw [getLastD_snoc] at h'
  exact ⟨h'.1.1, h'.1.2, h'.2⟩

theorem winNodeE_take (q leafE : ℕ) (fps : List ℕ) (v : ℕ) :
    winNodeE q leafE v ((fps.take v).getD (v - 1) 0) = winNodeE q leafE v (fps.getD (v - 1) 0) := by
  unfold winNodeE
  by_cases h : v = 0
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, getD_take_pred fps h]

/-- The words a window's call reads, the calls placed at `fps`: the node it starts from. -/
theorem winKid_lin (p : Walked) (leafE v : ℕ) (fps : List ℕ) (x : ℕ)
    (po : List (List E × Main.Layout)) (pd : List Main.Layout) :
    (winKid p leafE v).Lin (fps.take v ++ [x]) po pd =
      [(winNodeE p.leafIndex leafE v (fps.getD (v - 1) 0),
        digestOdd (p.nodes.getD (qw * v) default))] := by
  show [(winNodeE p.leafIndex leafE v ((fps.take v ++ [x]).dropLast.getD (v - 1) 0), _)] = _
  rw [dropLast_snoc, winNodeE_take]

/-- A window's argument, the calls placed at `fps`. -/
theorem winKid_args (p : Walked) (leafE v : ℕ) (fps : List ℕ) :
    (winKid p leafE v).args (fps.take v) =
      [ptr (winNodeE p.leafIndex leafE v (fps.getD (v - 1) 0))] := by
  show [ptr (winNodeE p.leafIndex leafE v ((fps.take v).getD (v - 1) 0))] = _
  rw [winNodeE_take]

/-- The pointer to the node a window starts from: the leaf's, or the run before moved by
`PCS_TOP`. -/
theorem winNode_ptr (q leafE : ℕ) (fps : List ℕ) (v : ℕ) :
    ptr (winNodeE q leafE v (fps.getD (v - 1) 0)) =
      if v = 0 then ptr leafE else winRunP q fps (v - 1) * gen ^ pcsTop := by
  unfold winNodeE winRunP
  by_cases h : v = 0
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, VerifySub.ptr_add]

section Held

variable {cap : ℕ → ℕ → Digest320} {flag : ℕ → ℕ → Prop} {depth height j : ℕ} {ws : List Walked}
  {p : Walked} {rd : Reader}

/-- **The node above `v` walked windows is held where window `v`'s call reads it**: on a memory
that holds the leaf's node and the runs of the `n` windows, `v ≤ n`. -/
theorem winNode_held (hok : p.Ok treeHash cap flag depth height ws j) {n : ℕ}
    (hn : qw * n ≤ p.tie.hashed depth) {leafE : ℕ}
    (hleaf : NodeAt rd (ptr leafE) (p.nodes.getD 0 default)) {fps : List ℕ}
    (hruns : ∀ u < n, ReadsAt rd (winRunP p.leafIndex fps u) (winRunW p u)) {v : ℕ} (hv : v ≤ n) :
    NodeAt rd (ptr (winNodeE p.leafIndex leafE v (fps.getD (v - 1) 0)))
      (p.nodes.getD (qw * v) default) := by
  rw [winNode_ptr]
  exact (ownWalk hok hn hleaf hruns).1 v hv

end Held

/-- `PCS_TOP` and a node's three cells lie inside a run. -/
theorem pcsTop_in_run : pcsTop + 3 ≤ 133 := by decide

/-- **The node a window after the first reads lies in the run before.** -/
theorem winNode_region {p : Walked} {leafE v : ℕ} (hv : v ≠ 0) {fps : List ℕ} {i : ℕ}
    (hi : RegionL [(winNodeE p.leafIndex leafE v (fps.getD (v - 1) 0),
      digestOdd (p.nodes.getD (qw * v) default))] i) :
    RegionL [(winRunE p.leafIndex (v - 1) (fps.getD (v - 1) 0), winRunW p (v - 1))] i := by
  obtain ⟨q, hq, h1, h2⟩ := hi
  obtain rfl := List.mem_singleton.mp hq
  have e : winNodeE p.leafIndex leafE v (fps.getD (v - 1) 0) =
      winRunE p.leafIndex (v - 1) (fps.getD (v - 1) 0) + pcsTop := ite_eq_right hv
  have h3 : (digestOdd (p.nodes.getD (qw * v) default)).length = 3 := rfl
  have h4 : (winRunW p (v - 1)).length = 133 := length_shakeRunW
  have h5 := pcsTop_in_run
  refine ⟨_, List.mem_singleton_self _, ?_, ?_⟩
  · show winRunE p.leafIndex (v - 1) (fps.getD (v - 1) 0) ≤ i
    have h1' : winNodeE p.leafIndex leafE v (fps.getD (v - 1) 0) ≤ i := h1
    omega
  · show i < winRunE p.leafIndex (v - 1) (fps.getD (v - 1) 0) + (winRunW p (v - 1)).length
    have h2' : i < winNodeE p.leafIndex leafE v (fps.getD (v - 1) 0) +
        (digestOdd (p.nodes.getD (qw * v) default)).length := h2
    omega

/-! ## The pops -/

/-- The first `n` windows of `m` entries each, in a row. -/
theorem flatten_windows_take {α : Type} (m : ℕ) (l : List α) : ∀ n : ℕ,
    ((List.range n).map fun v ↦ (l.drop (m * v)).take m).flatten = l.take (m * n)
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.flatten_append, flatten_windows_take m l n,
      Nat.mul_succ, List.take_add]
    simp

/-- The pops of the first `n` windows, in a row. -/
theorem shakePops_windows (sibs : List Digest320) (n : ℕ) :
    ((List.range n).map fun v ↦ shakePops ((sibs.drop (qw * v)).take qw)).flatten =
      shakePops (sibs.take (qw * n)) := by
  rw [← flatten_windows_take qw sibs n]
  unfold shakePops
  rw [List.map_flatten, List.map_map]
  rfl

/-- A callee's pops, by its index. -/
theorem getD_popsKids {P : Core.Program} {rd : Reader} (d : Tree) : ∀ (ks : List Tree) (v : ℕ),
    v < ks.length → (Tree.popsKids P rd ks).getD v [] = (ks.getD v d).pops P rd
  | [], v, h => by simp at h
  | k :: ks, 0, _ => by simp [Tree.popsKids]
  | k :: ks, v + 1, h => by
    have := getD_popsKids (P := P) (rd := rd) d ks v (by simpa using h)
    simpa [Tree.popsKids] using this

/-- A run a path keeps of a window it hashes whole is the window's. -/
theorem runW_win (X : Lvl) {j v : ℕ} (h : qw * (v + 1) ≤ X.hashed j) :
    X.runW j v = winRunW (X.path j) v := by
  rw [Lvl.runW, pathRunW, ite_eq_left h]
  rfl

/-- The words of the frames of the first `n` windows' calls. -/
def walkWords (q n : ℕ) : ℕ :=
  ((List.range n).map fun v ↦
    LeanVM.Guest.B2C.fs (shakeWindowNames.getD (pathWindow q v) 0)).sum

/-- The path walked `k`-th, among the walked paths. -/
theorem Lvl.path_get (X : Lvl) {k : ℕ} (hk : k < X.ws.length) : X.ws[k]? = some (X.path k) := by
  rw [Lvl.path, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

/-- The trees of a node's callees, by index. -/
theorem trees_range (ks : List Tree) (σ : Val) :
    ks = (List.range' 0 ks.length).map fun v ↦ ks.getD v (.phantom 0 σ) :=
  eq_map_range_getD _ ks

end
end LeanVM.Guest.B1.Pcs
