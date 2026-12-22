module

public import ProverAsm.Model.Gkr.Vertical.Message

/-!
# The fold kernel is the specification's fold and the next round's message

An input stands for a row table (`rowsOf`): its rows, or the rows of the groups the last fold
wrote (`toRows`). `fold` of three layers of `4·2^k` rows each, by the challenge `r`, writes groups
whose rows are the specification's `foldStride 2 r` of the layer (`fold_eq`), and returns the
next round's message of each, weighted by `SplitEq.new vars` (`k = vars.length ≥ 3`).

An output group is its two input groups folded (`foldPairs_loadL`), the input groups being the
logical table's (`get_eq`). A task writes its groups and adds their messages (`foldStep_fst`,
`foldStep_snd`); the tasks, in order, write every group the identity runs do not cover once, each
tree's alone (`fold_inv`), and add every group's message (`vis_tasks`).
-/

@[expose] public section

namespace ProverAsm.Model.Gkr.Vertical

open LeanVM.Parameters LeanVM.Prover

/-! ## Inputs as row tables -/

/-- The rows an input stands for: the row table, or the rows of the groups the last fold wrote. -/
def rowsOf (x : Input) : Array E :=
  match x.data with
  | .rows v => v
  | .groups g => toRows g x.ones

theorem size_toRows (gs : Array (Option Group)) (ones : List (Nat × Nat)) :
    (toRows gs ones).size = 64 * gs.size := by
  simp [toRows]

/-- `to_rows` of no groups is no rows. -/
theorem toRows_empty (ones : List (Nat × Nat)) : toRows #[] ones = #[] := by
  simp [toRows]

theorem written_of_le {gs : Array (Option Group)} {g : Nat} (h : gs.size ≤ g) :
    written gs g = onesGroup := by
  simp [written, Array.getElem?_eq_none h]

/-- Entry `8p + j` of group `g` of the rows of some groups: the identity where `ones` covers the
group, else the group's lane `p` of vector `j`. -/
theorem toRows_getD (gs : Array (Option Group)) (ones : List (Nat × Nat)) (g : Nat) (j p : Fin 8) :
    (toRows gs ones).getD (64 * g + 8 * p.1 + j.1) 1 =
      if covered ones (16 * g) (16 * g + 16) then 1 else written gs g j p := by
  obtain ⟨j, hj⟩ := j
  obtain ⟨p, hp⟩ := p
  by_cases hg : g < gs.size
  · simp only [toRows, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
      show 64 * g + 8 * p + j < 64 * gs.size by omega, dite_true, Option.getD_some,
      show (64 * g + 8 * p + j) / 64 = g by omega, show (64 * g + 8 * p + j) % 8 = j by omega,
      show (64 * g + 8 * p + j) % 64 / 8 = p by omega]
  · rw [written_of_le (by omega), Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (by rw [size_toRows]; omega)]
    simp [onesGroup]

theorem size_rowsOf_le (x : Input) : (rowsOf x).size ≤ 64 * x.len := by
  obtain ⟨data, ones⟩ := x
  cases data with
  | rows v => simp only [rowsOf, Input.len]; omega
  | groups gs => simp [rowsOf, Input.len, size_toRows]

theorem len_le (x : Input) {m : Nat} (h : (rowsOf x).size ≤ 64 * m) : x.len ≤ m := by
  obtain ⟨data, ones⟩ := x
  cases data with
  | rows v => simp only [rowsOf, Input.len] at h ⊢; omega
  | groups gs => simp only [rowsOf, Input.len, size_toRows] at h ⊢; omega

/-- **`get` reads the logical table's group**, where the runs of `ones` are the identity. -/
theorem get_eq (x : Input)
    (hv : ∀ q ∈ x.ones, ∀ j, q.1 ≤ j → j < q.2 → ∀ c < 4, (rowsOf x).getD (4 * j + c) 1 = 1) (g : Nat) :
    x.get g = loadL (fun i ↦ (rowsOf x).getD i 1) g := by
  unfold Input.get
  split
  · rename_i hc
    exact (loadL_covered hv hc).symm
  · rename_i hc
    obtain ⟨data, ones⟩ := x
    cases data with
    | rows v => exact load_eq v g
    | groups gs =>
      funext j p
      simp only [rowsOf, loadL, toRows_getD, hc, Bool.false_eq_true, ↓reduceIte]

/-! ## A fold of two groups -/

/-- The fold by `r` of the logical table `L`, entry by entry: child `i mod 4` of rows `2·(i / 4)`
and `2·(i / 4) + 1` interpolated. -/
def foldL (r : E) (L : Nat → E) (i : Nat) : E :=
  L (i % 4 + 8 * (i / 4)) + r * (L (i % 4 + 8 * (i / 4)) + L (i % 4 + 8 * (i / 4) + 4))

/-- **Two groups of a logical table, folded, are the folded table's group.** -/
theorem foldPairs_loadL (r : E) (L : Nat → E) (g : Nat) :
    foldPairs (loadL L (2 * g)) (loadL L (2 * g + 1)) (splat r) = loadL (foldL r L) g := by
  have close : ∀ a b a' b' : Nat, a = a' → b = b' →
      L a + r * (L a + L b) = L a' + r * (L a' + L b') := by
    rintro _ _ _ _ rfl rfl; rfl
  funext j p
  obtain ⟨j, hj⟩ := j
  obtain ⟨p, hp⟩ := p
  simp only [foldPairs, evenOdd, loadL, foldL, vmul, splat, Pi.add_apply]
  by_cases hj4 : j < 4 <;> by_cases hp4 : p < 4 <;>
    simp only [hj4, hp4, dite_true, dite_false] <;>
    exact close _ _ _ _ (by omega) (by omega)

/-- The folded table's entries: the specification's fold of the logical table. -/
theorem foldStride_getD (r : E) (v : Array E) (n : Nat) (hn : n % 2 = 0) {i : Nat} (hi : i < 2 * n) :
    (foldStride 2 r (fullT v n)).getD i 0 = foldL r (fun i ↦ v.getD i 1) i := by
  rw [getD_foldStride r _ (by simp [fullT]; omega), fullT_getD v _ _ (by omega),
    fullT_getD v _ _ (by omega), foldL]
  ring

theorem size_foldStride (r : E) (T : Array E) : (foldStride 2 r T).size = T.size / 2 := by
  simp [foldStride]

/-- Rows of a coarsened run fold to the identity. -/
theorem foldL_covered (r : E) {L : Nat → E} {ones : List (Nat × Nat)}
    (hv : ∀ q ∈ ones, ∀ j, q.1 ≤ j → j < q.2 → ∀ c < 4, L (4 * j + c) = 1) :
    ∀ q ∈ coarsen ones 1, ∀ j, q.1 ≤ j → j < q.2 → ∀ c < 4, foldL r L (4 * j + c) = 1 := by
  intro q hq j h1 h2 c hc
  obtain ⟨-, q0, hq0, hq1, hq2⟩ := mem_coarsen hq
  have e0 := hv q0 hq0 (2 * j) (by omega) (by omega) c hc
  have e1 := hv q0 hq0 (2 * j + 1) (by omega) (by omega) c hc
  rw [foldL, show (4 * j + c) % 4 + 8 * ((4 * j + c) / 4) = 4 * (2 * j) + c by omega,
    show 4 * (2 * j) + c + 4 = 4 * (2 * j + 1) + c by omega, e0, e1, CharTwo.add_self_eq_zero,
    mul_zero, add_zero]

/-! ## A task -/

section Tasks

variable (inputs : Fin 3 → Input) (rr : F192x8) (eq : SplitEq) (ones : Fin 3 → List (Nat × Nat))
  (t : Fin 3)

/-- A task's message is the loop of `add`s alone. -/
theorem foldStep_snd : ∀ (gs : List Nat) (acc : Array (Option Group) × Message),
    (gs.foldl (foldStep inputs rr eq ones t) acc).2 =
      gs.foldl (fun m g ↦ if covered (ones t) (16 * g) (16 * g + 16) then m
        else m.add eq g (foldGroup inputs rr t g)) acc.2
  | [], _ => rfl
  | g :: gs, acc => by
    rw [List.foldl_cons, List.foldl_cons, foldStep_snd gs]
    congr 1
    unfold foldStep
    split <;> rfl

/-- **A task writes the groups it folds, and only those.** -/
theorem foldStep_fst : ∀ (gs : List Nat) (acc : Array (Option Group) × Message),
    (gs.foldl (foldStep inputs rr eq ones t) acc).1.size = acc.1.size ∧
      (∀ g, g ∉ gs → (gs.foldl (foldStep inputs rr eq ones t) acc).1[g]? = acc.1[g]?) ∧
      (∀ g ∈ gs, covered (ones t) (16 * g) (16 * g + 16) = false → g < acc.1.size →
        (gs.foldl (foldStep inputs rr eq ones t) acc).1[g]? = some (some (foldGroup inputs rr t g))) ∧
      (∀ g, covered (ones t) (16 * g) (16 * g + 16) = true →
        (gs.foldl (foldStep inputs rr eq ones t) acc).1[g]? = acc.1[g]?)
  | [], acc => ⟨rfl, fun _ _ ↦ rfl, fun _ h ↦ by simp at h, fun _ _ ↦ rfl⟩
  | g0 :: gs, acc => by
    obtain ⟨hs, ho, hw, hcov⟩ := foldStep_fst gs (foldStep inputs rr eq ones t acc g0)
    have step_size : (foldStep inputs rr eq ones t acc g0).1.size = acc.1.size := by
      unfold foldStep; split <;> simp
    have step_other : ∀ g, g ≠ g0 → (foldStep inputs rr eq ones t acc g0).1[g]? = acc.1[g]? := by
      intro g hg
      unfold foldStep; split
      · rfl
      · simp [Array.set!_eq_setIfInBounds, Ne.symm hg]
    have step_cov : ∀ g, covered (ones t) (16 * g) (16 * g + 16) = true →
        (foldStep inputs rr eq ones t acc g0).1[g]? = acc.1[g]? := by
      intro g hg
      by_cases hg0 : g = g0
      · subst hg0
        unfold foldStep
        simp only [hg, ↓reduceIte]
      · exact step_other g hg0
    rw [List.foldl_cons]
    refine ⟨by rw [hs, step_size], fun g hg ↦ ?_, fun g hg hc hlt ↦ ?_,
      fun g hg ↦ by rw [hcov g hg, step_cov g hg]⟩
    · rw [List.mem_cons, not_or] at hg
      rw [ho g hg.2, step_other g hg.1]
    · by_cases hgs : g ∈ gs
      · exact hw g hgs hc (by rwa [step_size])
      · have : g = g0 := by simpa [hgs] using hg
        subst this
        rw [ho g hgs]
        unfold foldStep
        simp [hc, Array.set!_eq_setIfInBounds, hlt]

end Tasks

/-! ## The tasks -/

section Dispatch

variable (inputs : Fin 3 → Input) (rr : F192x8) (eq : SplitEq) (ones : Fin 3 → List (Nat × Nat))
  (nOut : Fin 3 → Nat)

/-- The groups of tree `t` a list of tasks visits, in order. -/
def vis (t : Fin 3) (L : List (Fin 3 × Nat)) : List Nat :=
  L.flatMap fun task ↦ if task.1 = t then
    List.range' task.2 (min (task.2 + TASK) (nOut t) - task.2) else []

/-- Group `g`'s message, zero where it is skipped. -/
def contrib (t : Fin 3) (g : Nat) : Msg :=
  if covered (ones t) (16 * g) (16 * g + 16) then 0 else groupMsg eq g (foldGroup inputs rr t g)

/-- The initial outputs: every group unwritten. -/
def unwritten (nOut : Fin 3 → Nat) : FoldState := ⟨fun t ↦ Array.replicate (nOut t) none, 0⟩

/-- **After some tasks, each tree's output holds every group they folded, and the unwritten groups
where the identity's runs cover them.** -/
theorem foldOuts_inv (L : List (Fin 3 × Nat)) (t : Fin 3) :
    let st := L.foldl (foldTask inputs rr eq ones nOut) (unwritten nOut)
    (st.outs t).size = nOut t ∧
      (∀ g ∈ vis nOut t L, covered (ones t) (16 * g) (16 * g + 16) = false → g < nOut t →
        (st.outs t)[g]? = some (some (foldGroup inputs rr t g))) ∧
      (∀ g, covered (ones t) (16 * g) (16 * g + 16) = true →
        (st.outs t)[g]? = (Array.replicate (nOut t) none)[g]?) := by
  induction L using List.reverseRecOn with
  | nil => exact ⟨by simp [unwritten], fun _ h ↦ by simp [vis] at h, fun _ _ ↦ rfl⟩
  | append_singleton L task ih =>
    obtain ⟨hs, hw, hcv⟩ := ih
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize L.foldl (foldTask inputs rr eq ones nOut) (unwritten nOut) = st at hs hw hcv
    obtain ⟨u, first⟩ := task
    have hvis : vis nOut t (L ++ [(u, first)]) = vis nOut t L ++
        (if u = t then List.range' first (min (first + TASK) (nOut t) - first) else []) := by
      simp [vis, List.flatMap_append]
    rw [hvis]
    by_cases hu : u = t
    · subst hu
      set gs := List.range' first (min (first + TASK) (nOut u) - first)
      obtain ⟨fs, fo, fw, fc⟩ := foldStep_fst inputs rr eq ones u gs (st.outs u, Message.new eq first)
      simp only [foldTask, Function.update_self, ↓reduceIte]
      refine ⟨by rw [fs, hs], fun g hg hc hlt ↦ ?_, fun g hg ↦ by rw [fc g hg, hcv g hg]⟩
      by_cases hgs : g ∈ gs
      · exact fw g hgs hc (by rw [hs]; exact hlt)
      · rw [fo g hgs]
        exact hw g (by simpa [hgs] using hg) hc hlt
    · simp only [foldTask, hu, List.append_nil, Ne.symm hu, ne_eq, not_false_eq_true,
        Function.update_of_ne, ↓reduceIte]
      exact ⟨hs, hw, hcv⟩

/-- **After some tasks, each tree's message is their groups' messages.** -/
theorem foldMsgs_inv (h3 : 3 ≤ eq.loBits) (L : List (Fin 3 × Nat)) (t : Fin 3) :
    (L.foldl (foldTask inputs rr eq ones nOut) (unwritten nOut)).messages t =
      ((vis nOut t L).map (contrib inputs rr eq ones t)).sum := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L task ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize L.foldl (foldTask inputs rr eq ones nOut) (unwritten nOut) = st at ih
    obtain ⟨u, first⟩ := task
    have hvis : vis nOut t (L ++ [(u, first)]) = vis nOut t L ++
        (if u = t then List.range' first (min (first + TASK) (nOut t) - first) else []) := by
      simp [vis, List.flatMap_append]
    rw [hvis]
    by_cases hu : u = t
    · subst hu
      simp only [foldTask, ↓reduceIte]
      rw [ih, Message.finish_eq, foldStep_snd, Message.value_foldl eq h3, Message.value_new, zero_add,
        List.map_append, List.sum_append]
      rfl
    · simp only [foldTask, hu, List.append_nil, Ne.symm hu, ↓reduceIte]
      rw [← ih]
      funext i
      simp [add4]

/-- **The tasks of `fold` visit each tree's groups once, in order.** -/
theorem vis_tasks (t : Fin 3) :
    vis nOut t ((List.finRange 3).flatMap fun u ↦
      (List.range ((nOut u + TASK - 1) / TASK)).map fun k ↦ (u, k * TASK)) = List.range (nOut t) := by
  have hmap : ∀ u : Fin 3, vis nOut t ((List.range ((nOut u + TASK - 1) / TASK)).map fun k ↦ (u, k * TASK)) =
      if u = t then (List.range ((nOut u + TASK - 1) / TASK)).flatMap (chunk (nOut t)) else [] := by
    intro u
    by_cases hu : u = t
    · subst hu
      simp [vis, List.flatMap_map]
      rfl
    · simp [vis, List.flatMap_map, hu]
  have happ : ∀ L₁ L₂, vis nOut t (L₁ ++ L₂) = vis nOut t L₁ ++ vis nOut t L₂ := by
    intro L₁ L₂; simp [vis, List.flatMap_append]
  rw [show List.finRange 3 = [0, 1, 2] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, happ, hmap]
  have hc := flatMap_chunks (nOut t) ((nOut t + TASK - 1) / TASK)
  rw [show min (TASK * ((nOut t + TASK - 1) / TASK)) (nOut t) = nOut t by
    rw [show TASK = 32 from rfl]; omega] at hc
  fin_cases t <;> simpa using hc

/-- A task's message: its groups' `add`s from a new message, the covered ones skipped. -/
def taskMsg (u : Fin 3) (first : Nat) : Msg :=
  ((List.range' first (min (first + TASK) (nOut u) - first)).foldl
    (fun m g ↦ if covered (ones u) (16 * g) (16 * g + 16) then m else m.add eq g (foldGroup inputs rr u g))
    (Message.new eq first)).finish eq

/-- A task's messages: its own in its tree's slot, zero in the others'. -/
def taskVec (task : Fin 3 × Nat) : Fin 3 → Msg :=
  fun w ↦ if w = task.1 then taskMsg inputs rr eq ones nOut task.1 task.2 else 0

theorem foldTask_messages (st : FoldState) (task : Fin 3 × Nat) :
    (foldTask inputs rr eq ones nOut st task).messages = st.messages + taskVec inputs rr eq ones nOut task := by
  funext w
  simp only [foldTask, Pi.add_apply, taskVec, foldStep_snd]
  rfl

/-- **The tasks add their messages.** -/
theorem foldl_messages : ∀ (L : List (Fin 3 × Nat)) (st : FoldState),
    (L.foldl (foldTask inputs rr eq ones nOut) st).messages =
      st.messages + (L.map (taskVec inputs rr eq ones nOut)).sum
  | [], st => by simp
  | task :: L, st => by
    rw [List.foldl_cons, foldl_messages L, foldTask_messages, List.map_cons, List.sum_cons, add_assoc]

end Dispatch

/-! ## The fold -/

/-- **The fold kernel folds each tree's layer as the specification does, and returns the next
round's message of the folded layer.** For a layer of `4·2^k` rows, `k = vars.length ≥ 3`, stored as
`Rep` says: the output groups' rows (`toRows`, with the coarsened runs) are a `Rep` of the folded
layer `foldStride 2 r`, and the message is the tree's message of its next round polynomial. -/
theorem fold_eq (inputs : Fin 3 → Input) (r : E) (vars : List E) (x : E) (t : Fin 3)
    (hin : Rep (rowsOf (inputs t)) (inputs t).ones (4 * 2 ^ vars.length)) (h3 : 3 ≤ vars.length) :
    let T := foldStride 2 r (fullT (rowsOf (inputs t)) (4 * 2 ^ vars.length))
    let R := toRows ((fold inputs r (SplitEq.new vars)).1 t) (coarsen (inputs t).ones 1)
    Rep R (coarsen (inputs t).ones 1) (2 * 2 ^ vars.length) ∧ fullT R (2 * 2 ^ vars.length) = T ∧
      (fold inputs r (SplitEq.new vars)).2 t = msg4 (treeRound T (x :: vars)) := by
  intro T R
  simp only [T, R]
  clear R T
  obtain ⟨-, hsize, hvalid⟩ := hin
  set eq := SplitEq.new vars
  set ones := fun u ↦ coarsen (inputs u).ones 1
  set nOut := fun u ↦ ((inputs u).len + 1) / 2
  set L := fun i ↦ (rowsOf (inputs t)).getD i 1
  set Lf := foldL r L
  have hk : 2 ^ vars.length = 8 * 2 ^ (vars.length - 3) := by
    rw [show vars.length = vars.length - 3 + 3 by omega, Nat.pow_add]; simp; ring
  have hlen := size_rowsOf_le (inputs t)
  -- the stored rows fill at most the layer, and its groups at most `2^vars.length / 4`
  have hN : 8 * nOut t ≤ 2 ^ vars.length := by
    have : (inputs t).len ≤ 2 * 2 ^ (vars.length - 3) := len_le _ (by omega)
    simp only [nOut]; omega
  have hL := onesValid_iff hsize hvalid
  have hLf := foldL_covered r (L := L) hL
  -- an output group is the folded table's
  have hG : ∀ g, foldGroup inputs (splat r) t g = loadL Lf g := by
    intro g
    rw [foldGroup, get_eq _ hL, get_eq _ hL, foldPairs_loadL]
  -- past the output groups the folded table is the identity
  have hone : ∀ i, 64 * nOut t ≤ i → Lf i = 1 := by
    intro i hi
    have h1 : L (i % 4 + 8 * (i / 4)) = 1 := by
      simp [L, Array.getD_eq_getD_getElem?, show ¬ i % 4 + 8 * (i / 4) < (rowsOf (inputs t)).size by
        simp only [nOut] at hi; omega]
    have h2 : L (i % 4 + 8 * (i / 4) + 4) = 1 := by
      simp [L, Array.getD_eq_getD_getElem?, show ¬ i % 4 + 8 * (i / 4) + 4 < (rowsOf (inputs t)).size by
        simp only [nOut] at hi; omega]
    simp only [Lf, foldL, h1, h2, CharTwo.add_self_eq_zero, mul_zero, add_zero]
  -- the state the tasks leave
  have hinv := foldOuts_inv inputs (splat r) eq ones nOut
    ((List.finRange 3).flatMap fun u ↦ (List.range ((nOut u + TASK - 1) / TASK)).map fun j ↦ (u, j * TASK)) t
  have hm := foldMsgs_inv inputs (splat r) eq ones nOut (SplitEq.three_le_loBits h3)
    ((List.finRange 3).flatMap fun u ↦ (List.range ((nOut u + TASK - 1) / TASK)).map fun j ↦ (u, j * TASK)) t
  rw [vis_tasks] at hinv hm
  obtain ⟨hs, hw, -⟩ := hinv
  have hfold : fold inputs r eq = ((List.foldl (foldTask inputs (splat r) eq ones nOut)
      (unwritten nOut) ((List.finRange 3).flatMap fun u ↦
        (List.range ((nOut u + TASK - 1) / TASK)).map fun j ↦ (u, j * TASK))).outs,
      (List.foldl (foldTask inputs (splat r) eq ones nOut)
      (unwritten nOut) ((List.finRange 3).flatMap fun u ↦
        (List.range ((nOut u + TASK - 1) / TASK)).map fun j ↦ (u, j * TASK))).messages) := rfl
  -- the output rows are the folded table
  set R := toRows ((fold inputs r eq).1 t) (ones t)
  set T := foldStride 2 r (fullT (rowsOf (inputs t)) (4 * 2 ^ vars.length))
  have hR : ∀ i, R.getD i 1 = Lf i := by
    intro i
    have hi : i = 64 * (i / 64) + 8 * (i % 64 / 8) + i % 8 := by omega
    have := toRows_getD ((fold inputs r eq).1 t) (ones t) (i / 64) ⟨i % 8, by omega⟩ ⟨i % 64 / 8, by omega⟩
    simp only at this
    rw [← hi] at this
    simp only [R, this]
    split
    · rename_i hc
      have := congrFun (congrFun (loadL_covered hLf hc) ⟨i % 8, by omega⟩) ⟨i % 64 / 8, by omega⟩
      simp only [loadL, onesGroup] at this
      rw [← hi] at this
      exact this.symm
    · rename_i hc
      by_cases hg : i / 64 < nOut t
      · have hwg := hw (i / 64) (List.mem_range.mpr hg) (by simpa using hc) hg
        rw [hfold]
        simp only [written, hwg, hG, loadL]
        rw [← hi]
      · rw [written_of_le (by rw [hfold]; simp only [hs]; omega)]
        exact (hone i (by omega)).symm
  have hRsize : R.size = 64 * nOut t := by
    simp only [R, size_toRows, hfold, hs]
  have hfull : fullT R (2 * 2 ^ vars.length) = T := by
    apply Array.ext
    · simp [fullT, T, size_foldStride]; omega
    · intro i h1 h2
      have hi : i < 4 * (2 * 2 ^ vars.length) := by simpa [fullT] using h1
      have e1 := fullT_getD R i 0 hi
      have e2 := foldStride_getD r (rowsOf (inputs t)) (4 * 2 ^ vars.length) (by omega) (i := i) (by omega)
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some] at e1
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some] at e2
      rw [e1, e2, hR]
  refine ⟨⟨by rw [hRsize]; omega, by rw [hRsize]; omega, ?_⟩, hfull, ?_⟩
  · rw [hfull]
    exact onesValid_foldStride hvalid (by simp [fullT]; omega) r
  · rw [show (fold inputs r (SplitEq.new vars)).2 t = (fold inputs r eq).2 t from rfl, hfold]
    simp only
    rw [hm, listSum_range]
    have hc : ∀ g, contrib inputs (splat r) eq ones t g = groupMsg eq g (loadL Lf g) := by
      intro g
      simp only [contrib]
      split
      · rename_i hc
        rw [loadL_covered hLf hc, groupMsg_ones]
      · rw [hG]
    simp only [hc]
    exact sum_groupMsg vars x Lf (nOut t) hN hone T fun i hi ↦
      foldStride_getD r (rowsOf (inputs t)) (4 * 2 ^ vars.length) (by omega) (by omega)

/-! ## `fold` as its tasks -/

/-- `fold`'s tasks: for each tree in order, a task per `TASK` of its output groups. -/
def foldTasks (nOut : Fin 3 → Nat) : List (Fin 3 × Nat) :=
  (List.finRange 3).flatMap fun u ↦ (List.range ((nOut u + TASK - 1) / TASK)).map fun j ↦ (u, j * TASK)

/-- `fold`'s output groups per tree. -/
def nOutOf (inputs : Fin 3 → Input) (t : Fin 3) : Nat := ((inputs t).len + 1) / 2

/-- **`fold`'s outputs**: group `g` below `n_out` of tree `t` is the folded pairs, or unwritten where
the identity's runs cover it. -/
theorem fold_outs (inputs : Fin 3 → Input) (r : E) (eq : SplitEq) (t : Fin 3) {g : Nat}
    (hg : g < nOutOf inputs t) :
    ((fold inputs r eq).1 t)[g]? =
      some (if covered (coarsen (inputs t).ones 1) (16 * g) (16 * g + 16) then none
        else some (foldGroup inputs (splat r) t g)) := by
  obtain ⟨hs, hw, hc⟩ := foldOuts_inv inputs (splat r) eq (fun u ↦ coarsen (inputs u).ones 1)
    (nOutOf inputs) (foldTasks (nOutOf inputs)) t
  rw [foldTasks, vis_tasks] at hw
  show (((foldTasks (nOutOf inputs)).foldl (foldTask inputs (splat r) eq
    (fun u ↦ coarsen (inputs u).ones 1) (nOutOf inputs)) (unwritten (nOutOf inputs))).outs t)[g]? = _
  split
  · rename_i hcov
    rw [hc g hcov]
    simp [hg]
  · rename_i hcov
    exact hw g (List.mem_range.mpr hg) (by simpa using hcov) hg

/-- **`fold`'s messages are its tasks' messages, added.** -/
theorem fold_messages (inputs : Fin 3 → Input) (r : E) (eq : SplitEq) :
    (fold inputs r eq).2 = ((foldTasks (nOutOf inputs)).map
      (taskVec inputs (splat r) eq (fun u ↦ coarsen (inputs u).ones 1) (nOutOf inputs))).sum := by
  show ((foldTasks (nOutOf inputs)).foldl (foldTask inputs (splat r) eq
    (fun u ↦ coarsen (inputs u).ones 1) (nOutOf inputs)) (unwritten (nOutOf inputs))).messages = _
  rw [foldl_messages]
  simp only [unwritten, zero_add]

end ProverAsm.Model.Gkr.Vertical

end
