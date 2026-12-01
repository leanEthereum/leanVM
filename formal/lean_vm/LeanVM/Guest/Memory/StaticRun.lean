/-
  LeanVM.Guest.Memory.StaticRun

  The static checkers' walk of a body, cut into ranges of its statements: each range's result and
  the constants after it, so that a function too large for one kernel check is checked a range at a
  time. Generic over the program: the families' steps are in `StaticCut`.
-/

module

public import LeanVM.Core.Memory.StaticVec
import LeanVM.Core.StmtsAppend

/-!
# Cutting a checker's walk

Both checkers walk a body statement by statement (`blockR`, `blockRV`): a statement gives its
bound and the constants after it, or stops the walk (`ret`), and the bounds add up. `runB add zero
step` is that walk for any statement step and any associative addition (`blockR_run`,
`blockRV_run`), and `runS` a range's: its bounds added and the constants after it. A walk is its
first range's followed by the rest's (`runB_cut`, `runB_drop`), so a body is checked by ranges
whose constants at each cut, and results, are literals the generator writes, each range one kernel
check. A loop helper's body must also be without `ret`, which the ranges check through its step
(`guardRet`, `runB_guard`), and its tail is checked apart (`loopTail`). `chkFn_of_run` and
`chkFnV_of_run` give a function's check from its walk's result. The generator (`scripts/count`,
`family.write_cuts`) cuts a function costlier than a module of the family, its walk mirrored in
Python (`checker.run_range`) for the literals.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Core LeanVM.Core.Memory LeanVM.Guest

@[expose] public section

/-! ## Runs -/

section Run

variable {σ A : Type} (add : A → A → A) (zero : A) (step : Stmt → σ → Option (A × Option σ))

/-- **A block's walk** from the state `ρ`: its statements' results added, up to its first stop. -/
def runB : List Stmt → σ → Option A
  | [], _ => some zero
  | s :: ss, ρ => match step s ρ with
    | none => none
    | some (r, some ρ') => (runB ss ρ').map (add r)
    | some (r, none) => some r

/-- **A nonempty range's walk**: its results added, and the state after it (`none` once stopped). On the
recursors, for the kernel (`runS_one`, `runS_cons`). -/
noncomputable def runS (l : List Stmt) : σ → Option (A × Option σ) :=
  List.rec (motive := fun _ => σ → Option (A × Option σ)) (fun _ => none)
    (fun s ss ih ρ => Option.rec none (fun q => Prod.casesOn q fun r o =>
      Option.rec (some (r, none)) (fun ρ' => List.casesOn ss (some (r, some ρ')) fun _ _ =>
        Option.rec none (fun q' => Prod.casesOn q' fun r' o' => some (add r r', o')) (ih ρ')) o) (step s ρ)) l

variable {add zero step}

theorem runS_one (s : Stmt) (ρ : σ) : runS add step [s] ρ = step s ρ := by
  show Option.rec (motive := fun _ => Option (A × Option σ)) _ _ (step s ρ) = _
  rcases step s ρ with _ | ⟨r, _ | ρ'⟩ <;> rfl

theorem runS_cons (s s' : Stmt) (ss : List Stmt) (ρ : σ) :
    runS add step (s :: s' :: ss) ρ = match step s ρ with
      | none => none
      | some (r, some ρ') => (runS add step (s' :: ss) ρ').map fun q => (add r q.1, q.2)
      | some (r, none) => some (r, none) := by
  show Option.rec (motive := fun _ => Option (A × Option σ)) _ _ (step s ρ) = _
  rcases step s ρ with _ | ⟨r, _ | ρ'⟩
  · rfl
  · rfl
  · show Option.rec (motive := fun _ => Option (A × Option σ)) _ _ (runS add step (s' :: ss) ρ') =
      (runS add step (s' :: ss) ρ').map fun q => (add r q.1, q.2)
    rcases runS add step (s' :: ss) ρ' with _ | ⟨r', o'⟩ <;> rfl

theorem runB_cut (hassoc : ∀ a b c, add (add a b) c = add a (add b c)) :
    ∀ {l : List Stmt} {ρ : σ} {r : A} {ρ' : σ} (l' : List Stmt), runS add step l ρ = some (r, some ρ') →
      runB add zero step (l ++ l') ρ = (runB add zero step l' ρ').map (add r)
  | [], _, _, _, _, h => by cases h
  | [s], ρ, r, ρ', l', h => by
      rw [runS_one] at h
      simp only [List.cons_append, List.nil_append, runB, h]
  | s :: s' :: ss, ρ, r, ρ', l', h => by
      rw [runS_cons] at h
      rcases hs : step s ρ with _ | ⟨r1, _ | ρ1⟩ <;> rw [hs] at h
      · cases h
      · cases h
      · simp only at h
        rcases hq : runS add step (s' :: ss) ρ1 with _ | ⟨q1, q2⟩ <;> rw [hq] at h
        · cases h
        · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have ih := runB_cut hassoc l' hq
          rw [List.cons_append, runB, hs]
          simp only
          rw [ih, Option.map_map]
          congr 1
          funext x
          simp [hassoc]

theorem runB_stop : ∀ {l : List Stmt} {ρ : σ} {r : A} (l' : List Stmt), runS add step l ρ = some (r, none) →
    runB add zero step (l ++ l') ρ = some r
  | [], _, _, _, h => by cases h
  | [s], ρ, r, l', h => by
      rw [runS_one] at h
      simp only [List.cons_append, List.nil_append, runB, h]
  | s :: s' :: ss, ρ, r, l', h => by
      rw [runS_cons] at h
      rcases hs : step s ρ with _ | ⟨r1, _ | ρ1⟩ <;> rw [hs] at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        rw [List.cons_append, runB, hs]
      · simp only at h
        rcases hq : runS add step (s' :: ss) ρ1 with _ | ⟨q1, q2⟩ <;> rw [hq] at h
        · cases h
        · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have ih := runB_stop l' hq
          rw [List.cons_append, runB, hs]
          simp only
          rw [ih]; rfl

/-- The range from `a` and the walk from `a + n` make the walk from `a`. -/
theorem runB_drop (hassoc : ∀ a b c, add (add a b) c = add a (add b c)) {l : List Stmt} {a n : ℕ}
    {ρ ρ' : σ} {r R : A} (h : runS add step ((l.drop a).take n) ρ = some (r, some ρ'))
    (h' : runB add zero step (l.drop (a + n)) ρ' = some R) :
    runB add zero step (l.drop a) ρ = some (add r R) := by
  rw [← List.take_append_drop n (l.drop a), runB_cut hassoc _ h, List.drop_drop, h']; rfl

/-- A range that stops ends the walk. -/
theorem runB_dropStop {l : List Stmt} {a n : ℕ} {ρ : σ} {r : A}
    (h : runS add step ((l.drop a).take n) ρ = some (r, none)) :
    runB add zero step (l.drop a) ρ = some r := by
  rw [← List.take_append_drop n (l.drop a), runB_stop _ h]

/-- A range to the end of the walk, which stops. -/
theorem runB_dropStopAll {l : List Stmt} {a : ℕ} {ρ : σ} {r : A}
    (h : runS add step (l.drop a) ρ = some (r, none)) : runB add zero step (l.drop a) ρ = some r := by
  rw [← List.append_nil (l.drop a), runB_stop _ h]

/-- A range to the end of the walk, which does not stop. -/
theorem runB_dropAll (hassoc : ∀ a b c, add (add a b) c = add a (add b c)) {l : List Stmt} {a : ℕ} {ρ ρ' : σ} {r : A}
    (h : runS add step (l.drop a) ρ = some (r, some ρ')) : runB add zero step (l.drop a) ρ = some (add r zero) := by
  rw [← List.append_nil (l.drop a), runB_cut hassoc _ h]; rfl

theorem runB_end {l : List Stmt} {a : ℕ} {ρ : σ} (ha : l.length ≤ a) :
    runB add zero step (l.drop a) ρ = some zero := by
  rw [List.drop_eq_nil_of_le ha]; rfl

/-! ### Without `ret` -/

/-- `Memory.Stmt.noRet`, by the recursor (`noRetR_eq`). -/
noncomputable def noRetR (s : Stmt) : Bool :=
  Stmt.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    (fun _ => true) (fun _ _ _ bz bn => bz && bn) (fun _ _ ba => ba) (fun _ _ _ => true)
    (fun _ _ _ => true) (fun _ _ _ _ => true) (fun _ => false) true (fun _ _ b bs => b && bs) true
    (fun _ _ b bs => b && bs) s

/-- `Stmt.noRetListS`, by the recursor. -/
noncomputable def noRetLR (ss : List Stmt) : Bool :=
  Stmt.rec_1 (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    (fun _ => true) (fun _ _ _ bz bn => bz && bn) (fun _ _ ba => ba) (fun _ _ _ => true)
    (fun _ _ _ => true) (fun _ _ _ _ => true) (fun _ => false) true (fun _ _ b bs => b && bs) true
    (fun _ _ b bs => b && bs) ss

/-- `Stmt.noRetArms`, by the recursor. -/
noncomputable def noRetAR (as : List (List Stmt)) : Bool :=
  Stmt.rec_2 (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    (fun _ => true) (fun _ _ _ bz bn => bz && bn) (fun _ _ ba => ba) (fun _ _ _ => true)
    (fun _ _ _ => true) (fun _ _ _ _ => true) (fun _ => false) true (fun _ _ b bs => b && bs) true
    (fun _ _ b bs => b && bs) as

theorem noRetR_eq (s : Stmt) : noRetR s = Memory.Stmt.noRet s :=
  Stmt.rec (motive_1 := fun s => noRetR s = Memory.Stmt.noRet s)
    (motive_2 := fun ss => noRetLR ss = Stmt.noRetListS ss)
    (motive_3 := fun as => noRetAR as = Memory.Stmt.noRetArms as)
    (fun _ => rfl)
    (fun _ z n hz hn => by
      show (noRetLR z && noRetLR n) = _
      rw [hz, hn, Memory.Stmt.noRet])
    (fun _ arms ha => by
      show noRetAR arms = _
      rw [ha, Memory.Stmt.noRet])
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) rfl
    (fun s ss hs hss => by
      show (noRetR s && noRetLR ss) = _
      rw [hs, hss, Stmt.noRetListS])
    rfl
    (fun a as ha has => by
      show (noRetLR a && noRetAR as) = _
      rw [ha, has, Memory.Stmt.noRetArms])
    s

/-- The step on a statement without `ret`, failing on any other. -/
noncomputable def guardRet (step : Stmt → σ → Option (A × Option σ)) (s : Stmt) (ρ : σ) :
    Option (A × Option σ) :=
  if noRetR s then step s ρ else none

/-- A step stopping only at a `ret`. -/
def StopsAtRet (step : Stmt → σ → Option (A × Option σ)) : Prop :=
  ∀ s ρ r, step s ρ = some (r, none) → Memory.Stmt.noRet s = false

/-- **A guarded walk** is the walk of a block without `ret`. -/
theorem runB_guard (hstop : StopsAtRet step) : ∀ {l : List Stmt} {ρ : σ} {R : A},
    runB add zero (guardRet step) l ρ = some R →
      Stmt.noRetListS l = true ∧ runB add zero step l ρ = some R
  | [], _, _, h => ⟨rfl, h⟩
  | s :: ss, ρ, R, h => by
      simp only [runB, guardRet, noRetR_eq] at h
      by_cases hn : Memory.Stmt.noRet s = true
      · simp only [hn, ↓reduceIte] at h
        rcases hs : step s ρ with _ | ⟨r, _ | ρ'⟩ <;> rw [hs] at h
        · cases h
        · exact absurd (hstop s ρ r hs) (by rw [hn]; decide)
        · simp only at h
          rcases hq : runB add zero (guardRet step) ss ρ' with _ | R' <;> rw [hq] at h
          · cases h
          · obtain ⟨h1, h2⟩ := runB_guard hstop hq
            refine ⟨by simp [Stmt.noRetListS, hn, h1], ?_⟩
            simp only [runB, hs, h2]
            exact h
      · simp only [hn, Bool.false_eq_true, ↓reduceIte] at h; cases h

end Run

/-! ## The checkers' walks -/

/-- The checkers' constants and bounds, compared: a range's literal result is decided through it, which
instance search does not reach unaided. -/
instance : DecidableEq (Env × BEnv) := inferInstance

theorem Acc.add_assoc (a b c : Acc) : (a.add b).add c = a.add (b.add c) := by
  simp [Acc.add, Aff.add, Nat.add_assoc]

theorem Vec.add_assoc : ∀ a b c : Vec, (a.add b).add c = a.add (b.add c)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | x :: a, y :: b, z :: c => by simp [Vec.add, Nat.add_assoc, Vec.add_assoc a b c]

theorem AccV.add_assoc (a b c : AccV) : (a.add b).add c = a.add (b.add c) := by
  simp [AccV.add, AffV.add, Vec.add_assoc]

section Scalar

variable (cert : FnId → Cert) (wl : FnId → Option ℕ) (α : Bool) (ks : List (V × ℕ))
  (ps : List V) (self : FnId)

/-- **`blockR` is a walk.** -/
theorem blockR_run : ∀ (l : List Stmt) (ρ : Env × BEnv),
    blockR cert wl α ks ps self l ρ = runB Acc.add Acc.zero (stmtR cert wl α ks ps self) l ρ
  | [], _ => rfl
  | s :: ss, ρ => by
      rw [show blockR cert wl α ks ps self (s :: ss) ρ =
        consK Acc.addK (stmtR cert wl α ks ps self s ρ) (blockR cert wl α ks ps self ss) from rfl, consK_eq]
      simp only [runB]
      rcases stmtR cert wl α ks ps self s ρ with _ | ⟨r, _ | ρ'⟩
      · rfl
      · rfl
      · simp only
        rw [blockR_run ss ρ']
        cases runB Acc.add Acc.zero (stmtR cert wl α ks ps self) ss ρ' with
        | none => rfl
        | some _ => rfl

theorem stmtR_stops : StopsAtRet (stmtR cert wl α ks ps self) := by
  intro s ρ r h
  cases s with
  | ret => rfl
  | atom a => simp [stmtR] at h
  | ite => simp [stmtR] at h
  | match_ => simp [stmtR] at h
  | call => simp [stmtR] at h
  | callIf => simp only [stmtR] at h; split_ifs at h; simp at h
  | dispatch => simp [stmtR] at h

end Scalar

section Vector

variable (cert : FnId → CertV) (ks : List (V × ℕ)) (ps : List V) (self : FnId)

/-- **`blockRV` is a walk.** -/
theorem blockRV_run : ∀ (l : List Stmt) (ρ : Env × BEnv),
    blockRV cert ks ps self l ρ = runB AccV.add AccV.zero (stmtRV cert ks ps self) l ρ
  | [], _ => rfl
  | s :: ss, ρ => by
      rw [show blockRV cert ks ps self (s :: ss) ρ =
        consK AccV.addK (stmtRV cert ks ps self s ρ) (blockRV cert ks ps self ss) from rfl, consKV_eq]
      simp only [runB]
      rcases stmtRV cert ks ps self s ρ with _ | ⟨r, _ | ρ'⟩
      · rfl
      · rfl
      · simp only
        rw [blockRV_run ss ρ']
        cases runB AccV.add AccV.zero (stmtRV cert ks ps self) ss ρ' with
        | none => rfl
        | some _ => rfl

theorem stmtRV_stops : StopsAtRet (stmtRV cert ks ps self) := by
  intro s ρ r h
  cases s with
  | ret => rfl
  | atom a => simp [stmtRV] at h
  | ite => simp [stmtRV] at h
  | match_ => simp [stmtRV] at h
  | call => simp [stmtRV] at h
  | callIf => simp only [stmtRV] at h; split_ifs at h; simp at h
  | dispatch => simp [stmtRV] at h

end Vector

/-! ## A function's check from its walk -/

/-- A loop helper's body without its tail. -/
def loopBody (fn : Fn) : List Stmt := fn.body.take (fn.body.length - 2)

theorem loopTail_eq {fn : Fn} {endc : Option ℕ} {pre : List Stmt} (h : loopTail fn endc = some pre) :
    pre = loopBody fn := by
  unfold loopTail at h
  split at h
  · rename_i c g i' rest rpre p0 prest hrev hps
    simp only at h
    split_ifs at h
    cases h
    have hb : fn.body = rpre.reverse ⧺ [.callIf c g (i' :: rest), .ret []] := by
      have := congrArg List.reverse hrev
      rw [List.reverse_reverse] at this
      rw [this]; simp
    unfold loopBody
    rw [hb]; simp
  · cases h

theorem loopShape_of {fn : Fn} {endc : Option ℕ} (ht : (loopTail fn endc).isSome = true)
    (hn : Stmt.noRetListS (loopBody fn) = true) : loopShape fn endc = some (loopBody fn) := by
  rcases h : loopTail fn endc with _ | pre
  · rw [h] at ht; cases ht
  rw [loopTail_eq h] at h
  simp [loopShape, h, hn]

/-- What a scalar certificate's check walks: the body, a loop helper's without its tail. -/
def _root_.LeanVM.Core.Memory.Cert.walk : Cert → Fn → List Stmt
  | .loop .., fn => loopBody fn
  | _, fn => fn.body

/-- A scalar certificate's constants. -/
def _root_.LeanVM.Core.Memory.Cert.ks : Cert → List (V × ℕ)
  | .none => []
  | .stat _ _ ks => ks
  | .loop _ _ _ ks => ks

/-- A scalar certificate's check of its walk's result `r` at the frame weight `w`. -/
def _root_.LeanVM.Core.Memory.Cert.final (w : ℕ) (r : Acc) : Cert → Bool
  | .none => true
  | .stat pre b _ => Aff.leB ⟨w + r.1.c, r.1.cs⟩ b && r.2.all (· ∈ pre)
  | .loop _ pre b _ => Aff.leB ⟨w + r.1.c, r.1.cs⟩ b && r.2.all (· ∈ pre) &&
      b.cs.all (·.1 ≠ 0) && pre.all (·.1 ≠ 0)

/-- A loop helper's tail. -/
def _root_.LeanVM.Core.Memory.Cert.tail (fn : Fn) : Cert → Bool
  | .loop endc .. => (loopTail fn endc).isSome
  | _ => true

/-- A scalar certificate's step: a loop helper's guarded (`guardRet`). -/
noncomputable def _root_.LeanVM.Core.Memory.Cert.guard {σ A : Type} (step : Stmt → σ → Option (A × Option σ)) :
    Cert → Stmt → σ → Option (A × Option σ)
  | .loop .. => guardRet step
  | _ => step

/-- **A function's scalar check from its walk.** -/
theorem chkFn_of_run {look : FnId → Cert} {wl : FnId → Option ℕ} {α : Bool} {own : Cert} {w : ℕ}
    {fn : Fn} {r : Acc} (ht : own.tail fn = true)
    (hb : runB Acc.add Acc.zero (own.guard (stmtR look wl α own.ks fn.params fn.id)) (own.walk fn)
      ([], []) = some r)
    (hc : own.final w r = true) : chkFn look wl α own w fn = true := by
  cases own with
  | none => rfl
  | stat pre b ks =>
      simp only [chkFn, Cert.walk, Cert.ks, Cert.guard] at hb ⊢
      rw [← blockR_run] at hb
      rw [Bool.or_eq_true]; left
      unfold statB; rw [hb]; exact hc
  | loop endc pre b ks =>
      simp only [Cert.walk, Cert.ks, Cert.guard, Cert.tail] at hb ht
      obtain ⟨hn, hb⟩ := runB_guard (stmtR_stops _ _ _ _ _ _) hb
      rw [← blockR_run] at hb
      simp only [chkFn]
      rw [loopShape_of ht hn]; simp only; rw [hb]; exact hc

/-- What a vector certificate's check walks. -/
def _root_.LeanVM.Core.Memory.CertV.walk : CertV → Fn → List Stmt
  | .loop .., fn => loopBody fn
  | _, fn => fn.body

/-- A vector certificate's constants. -/
def _root_.LeanVM.Core.Memory.CertV.ks : CertV → List (V × ℕ)
  | .none => []
  | .stat _ _ ks => ks
  | .loop _ _ _ ks => ks

/-- A vector certificate's check of its walk's result `r` at the frame weights `w`. -/
def _root_.LeanVM.Core.Memory.CertV.final (w : Vec) (r : AccV) : CertV → Bool
  | .none => true
  | .stat pre b _ => AffV.leB ⟨w.add r.1.c, r.1.cs⟩ b && r.2.all (· ∈ pre)
  | .loop _ pre b _ => AffV.leB ⟨w.add r.1.c, r.1.cs⟩ b && r.2.all (· ∈ pre) &&
      b.cs.all (·.1 ≠ 0) && pre.all (·.1 ≠ 0)

/-- A vector certificate's loop helper's tail. -/
def _root_.LeanVM.Core.Memory.CertV.tail (fn : Fn) : CertV → Bool
  | .loop endc .. => (loopTail fn endc).isSome
  | _ => true

/-- A vector certificate's step: a loop helper's guarded (`guardRet`). -/
noncomputable def _root_.LeanVM.Core.Memory.CertV.guard {σ A : Type} (step : Stmt → σ → Option (A × Option σ)) :
    CertV → Stmt → σ → Option (A × Option σ)
  | .loop .. => guardRet step
  | _ => step

/-- **A function's vector check from its walk.** -/
theorem chkFnV_of_run {look : FnId → CertV} {own : CertV} {w : Vec} {fn : Fn} {r : AccV}
    (ht : own.tail fn = true)
    (hb : runB AccV.add AccV.zero (own.guard (stmtRV look own.ks fn.params fn.id)) (own.walk fn)
      ([], []) = some r)
    (hc : own.final w r = true) : chkFnV look own w fn = true := by
  cases own with
  | none => rfl
  | stat pre b ks =>
      simp only [chkFnV, CertV.walk, CertV.ks, CertV.guard] at hb ⊢
      rw [← blockRV_run] at hb
      rw [Bool.or_eq_true]; left
      unfold statBV; rw [hb]; exact hc
  | loop endc pre b ks =>
      simp only [CertV.walk, CertV.ks, CertV.guard, CertV.tail] at hb ht
      obtain ⟨hn, hb⟩ := runB_guard (stmtRV_stops _ _ _ _) hb
      rw [← blockRV_run] at hb
      simp only [chkFnV]
      rw [loopShape_of ht hn]; simp only; rw [hb]; exact hc

end
end LeanVM.Guest.Memory
