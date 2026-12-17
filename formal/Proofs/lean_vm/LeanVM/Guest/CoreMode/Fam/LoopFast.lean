/-
  LeanVM.Guest.CoreMode.Fam.LoopFast

  A function's loop facts (`Fn.loop`, `endOfFn`) in a form the kernel evaluates in a few passes over its body.
-/

module

public import LeanVM.Guest.CoreMode.Fam.LoopDefs
public import LeanVM.Guest.ExecCore

/-!
# The loop facts, evaluated fast

`Fn.loop` and `loopTail` match on the reversed body and `loopTail` checks the tail's shape on the reversed-back
prefix, so the kernel reverses a body twice per evaluation, and `endOfFn` evaluates `loopTail` up to 257 times.
`loopFactsF` reads the body's last two statements in one pass (`last2`) and its definitions on the body itself
(no `ret` or call statement defines a value), and reaches `endOfFn` only for a loop helper: it is
`loopFacts` (`loopFactsF_eq`).
-/

namespace LeanVM.Guest.Res

open LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- A function's loop flag and loop end. -/
def loopFacts (fn : Fn) : Bool × Option (Option ℕ) := (fn.loop, endOfFn fn)

/-- `loopBody`, by the recursor. -/
theorem loopBody_eq (fn : Fn) : loopBody fn = dropLast2 fn.body := by
  rw [loopBody, dropLast2_eq]

/-- `Fn.loop`, from the last two statements. -/
noncomputable def loopF (fn : Fn) : Bool :=
  match last2 fn.body with
  | some (.callIf _ g _, .ret []) => g == fn.id
  | _ => false

theorem loopF_eq (fn : Fn) : loopF fn = fn.loop := by
  unfold loopF Fn.loop
  rw [last2_eq]
  unfold last2S
  generalize fn.body.reverse = l
  rcases l with _ | ⟨b, _ | ⟨a, r⟩⟩
  · rfl
  · rcases b with _ | _ | _ | _ | _ | _ | ⟨_ | ⟨_, _⟩⟩ <;> rfl
  · rcases b with _ | _ | _ | _ | _ | _ | ⟨_ | ⟨_, _⟩⟩ <;> rcases a with _ | _ | _ | _ | _ | _ | _ <;> rfl

/-- No `ret` or call statement defines a value. -/
theorem defAtom_tail (d : V) (pre : List Stmt) (c : V) (g : FnId) (args vs : List V) :
    defAtom d (pre ++ [.callIf c g args, .ret vs] : List Stmt) = defAtom d pre := by
  induction pre with
  | nil => rfl
  | cons s pre ih => cases s <;> simp only [defAtom, List.cons_append] at ih ⊢ <;> rw [ih]

/-- `(loopTail fn endc).isSome`, the tail's shape checked on the whole body. -/
noncomputable def loopTailB (fn : Fn) (endc : Option ℕ) : Bool :=
  match last2 fn.body, fn.params with
  | some (.callIf c g (i' :: rest), .ret []), p0 :: prest =>
      decide (g = fn.id) && decide (rest = prest) && isStep fn.body p0 i' &&
        (match defAtom c fn.body with
          | some (.add _ x y) => (isStep fn.body p0 x && isEnd fn.body prest.head? endc y) ||
              (isStep fn.body p0 y && isEnd fn.body prest.head? endc x)
          | _ => false)
  | _, _ => false

theorem loopTailB_eq (fn : Fn) (endc : Option ℕ) : loopTailB fn endc = (loopTail fn endc).isSome := by
  unfold loopTailB loopTail
  rw [last2_eq]
  unfold last2S
  rcases hp : fn.params with _ | ⟨p0, prest⟩
  · split <;> split <;> simp_all
  rcases h : fn.body.reverse with _ | ⟨b, _ | ⟨a, r⟩⟩
  · rfl
  · rcases b with _ | _ | _ | _ | _ | _ | ⟨_ | ⟨_, _⟩⟩ <;> rfl
  have hb : fn.body = (r.reverse ++ [a, b] : List Stmt) := by
    have := congrArg List.reverse h
    rw [List.reverse_reverse] at this
    rw [this]; simp
  rcases b with _ | _ | _ | _ | _ | _ | ⟨_ | ⟨_, _⟩⟩ <;>
    rcases a with _ | _ | _ | _ | ⟨c, g, _ | ⟨i', rest⟩⟩ | _ | _ <;> try rfl
  have hd : ∀ d, defAtom d fn.body = defAtom d r.reverse := fun d ↦ by rw [hb, defAtom_tail]
  have hs : ∀ p d, isStep fn.body p d = isStep r.reverse p d := fun p d ↦ by simp only [isStep, hd]
  have he : ∀ p1 e y, isEnd fn.body p1 e y = isEnd r.reverse p1 e y := fun p1 e y ↦ by simp only [isEnd, hd]
  simp only [hs, he, hd]
  split_ifs with hc
  · obtain ⟨h1, h2, h3, h4⟩ := hc
    simp only [Option.isSome_some, h1, h2, h3, decide_true, Bool.and_self, Bool.true_and]
    exact h4
  · simp only [Option.isSome_none, Bool.eq_false_iff, ne_eq, Bool.and_eq_true, decide_eq_true_eq]
    tauto

/-- **`loopTailB` over the body's defining atoms, listed once** (`defsOf`): each of its definitions is a walk of
the body. -/
noncomputable def loopTailK (fn : Fn) (endc : Option ℕ) : Bool :=
  match last2 fn.body, fn.params with
  | some (.callIf c g (i' :: rest), .ret []), p0 :: prest =>
      decide (g = fn.id) && decide (rest = prest) &&
      Exec.listSeq (defsOf fn.body) fun as ↦ isStepD as p0 i' &&
        (match findDef c as with
          | some (.add _ x y) => (isStepD as p0 x && isEndD as prest.head? endc y) ||
              (isStepD as p0 y && isEndD as prest.head? endc x)
          | _ => false)
  | _, _ => false

/-- The kernel's `loopTailK` says whether `loopTail` finds the loop's tail. -/
theorem loopTailK_eq (fn : Fn) (endc : Option ℕ) : loopTailK fn endc = (loopTail fn endc).isSome := by
  rw [← loopTailB_eq]
  unfold loopTailK loopTailB
  simp only [Exec.listSeq_eq, isStep_eq, isEnd_eq, defAtom_eq_findDef, Bool.and_assoc]

/-- A function with a tail of the loop shape is a loop helper. -/
theorem loop_of_loopTail {fn : Fn} {endc : Option ℕ} (h : (loopTail fn endc).isSome = true) : fn.loop = true := by
  unfold loopTail at h
  unfold Fn.loop
  split at h
  · rename_i c g i' rest rpre p0 prest hr hp
    rw [hr]
    simp only at h
    split_ifs at h with hc
    · simp [hc.1]
    · cases h
  · cases h

theorem endOfFn_of_loop {fn : Fn} (h : fn.loop = false) : endOfFn fn = none := by
  have hn : ∀ e, (loopTail fn e).isSome = false := fun e ↦ by
    cases ht : (loopTail fn e).isSome
    · rfl
    · rw [loop_of_loopTail ht] at h; cases h
  unfold endOfFn
  simp [hn]

theorem endOfFn_tail {fn : Fn} {e : Option ℕ} (h : endOfFn fn = some e) : (loopTail fn e).isSome = true := by
  unfold endOfFn at h
  split_ifs at h with h0
  · cases h; exact h0
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    exact List.find?_some (p := fun e ↦ (loopTail fn (some e)).isSome) hx

theorem endOfFn_lt {fn : Fn} {N : ℕ} (h : endOfFn fn = some (some N)) : N < 256 := by
  unfold endOfFn at h
  split_ifs at h
  · cases h
  · obtain ⟨x, hx, hxN⟩ := Option.map_eq_some_iff.mp h
    cases hxN
    exact List.mem_range.mp (List.mem_of_find?_eq_some hx)

/-- `endOfFn`, the tail's shape checked on the whole body. -/
noncomputable def endOfFnF (fn : Fn) : Option (Option ℕ) :=
  bif loopTailB fn none then some none
  else ((List.range 256).find? fun e => loopTailB fn (some e)).map some

/-- **`loopFacts`, evaluated fast.** -/
noncomputable def loopFactsF (fn : Fn) : Bool × Option (Option ℕ) :=
  bif loopF fn then (true, endOfFnF fn) else (false, none)

theorem loopFactsF_eq : loopFactsF = loopFacts := by
  funext fn
  unfold loopFactsF loopFacts
  rw [loopF_eq]
  cases hl : fn.loop
  · simp [endOfFn_of_loop hl]
  · simp only [Bool.cond_true, Prod.mk.injEq, true_and]
    unfold endOfFnF endOfFn
    simp only [loopTailB_eq, Bool.cond_eq_ite]

end

end LeanVM.Guest.Res
