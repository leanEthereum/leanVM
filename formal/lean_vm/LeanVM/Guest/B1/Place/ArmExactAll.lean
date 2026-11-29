/-
  LeanVM.Guest.B1.Place.ArmExactAll

  Every arm of `open_stacked` passes the exactness check, so its node is exact at every node once its `is_zero` and
  `level_positions` callees' trees are.
-/

module

public import LeanVM.Guest.B1.Place.ArmOkA
public import LeanVM.Guest.B1.Place.ArmOkB
public import LeanVM.Guest.B1.Place.ArmFree0
public import LeanVM.Guest.B1.Place.ArmFree1
public import LeanVM.Guest.B1.Place.ArmFree2
public import LeanVM.Guest.B1.Place.ArmFree3
public import LeanVM.Guest.B1.Place.ArmFree4
public import LeanVM.Guest.B1.Place.ArmFree5
public import LeanVM.Guest.B1.Place.OsPlace
public import LeanVM.Guest.B1.Whir.Sound
public import LeanVM.Guest.B1.Whir.WinEx
import LeanVM.Guest.StmtsAppend

/-!
# The arms, exact at every node

`armExact_all`: the arm of `μ` passes `armExactOk` (`ArmOkA`, `ArmOkB`), and every root its callees exact for free
or `armExactS` (`exRootsOk`, `ArmFree0` to `ArmFree5`). `flatNodeT_every`: so a valid tree of
it satisfying `FlatNodeT` is exact at every node, given that each entered `armExactS` callee's predicate (its
`is_zero`, `level_positions`) gives `Every` exact on its valid trees; every other callee is exact
for free. `winHint_exact_of_winEx`: a flat body's window hints exact (`WinEx`, the honest valuation's) give the window
hints on its path exact, as `flatNodeT_every` asks.
-/

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B1 LeanVM.Guest.B1.Whir

@[expose] public section

/-- **Every root is exact for free or `armExactS`.** -/
theorem exRootsOk : ExRootsOk := exRootsOk_of armFreeE0 armFreeE1 armFreeE2 armFreeE3 armFreeE4 armFreeE5

/-- **The arm of `μ` passes the exactness check.** -/
theorem armExact_all {μ : ℕ} (hm : μ - minOpenLog < 11) : ∃ j, armExactOk (openName μ) j = true := by
  rw [openName_eq hm]
  generalize μ - minOpenLog = m at hm
  interval_cases m
  · exact ⟨_, armOk0.1⟩
  · exact ⟨_, armOk1.1⟩
  · exact ⟨_, armOk2.1⟩
  · exact ⟨_, armOk3.1⟩
  · exact ⟨_, armOk4.1⟩
  · exact ⟨_, armOk5.1⟩
  · exact ⟨_, armOk6.1⟩
  · exact ⟨_, armOk7.1⟩
  · exact ⟨_, armOk8.1⟩
  · exact ⟨_, armOk9.1⟩
  · exact ⟨_, armOk10.1⟩

/-- **A valid arm node of `FlatNodeT` is exact at every node** when its window hints are exact at the valuations
`Q` admits, its predicates cover its calls and each entered `armExactS` callee's predicate gives `Every` exact on its
valid trees. -/
theorem flatNodeT_every {μ : ℕ} (hm : μ - minOpenLog < 11) {fn : Fn} {pre : List Stmt} {Q : Val → Prop}
    {Ts : Val → Reader → List (Memory.Tree → Prop)} {rd : Reader} {t : Memory.Tree} {args rets : List E}
    (hf : coreProgram.find? (openName μ) = some fn) (h : FlatNodeT (openName μ) fn pre Q Ts rd t)
    (hv : t.Valid coreProgram rd args rets)
    (hW : ∀ σ es vs, Q σ → walk σ fn.body = .ret es vs → ∀ a, Ev.atom a ∈ es → isWinHint a = true →
      a.Exact rd σ)
    (hlen : ∀ σ, (pre.filterMap (Stmt.callSF σ)).length ≤ (Ts σ rd).length)
    (hE : ∀ σ c T, (c, T) ∈ ((pre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ)).zip (Ts σ rd) → c.taken = true →
      armExactS c.f = true → ∀ t : Memory.Tree, t.name = c.f → t.Valid coreProgram rd (c.args.map σ) (c.rets.map σ) →
      T t → t.Every (ExactAt coreProgram rd)) :
    t.Every (ExactAt coreProgram rd) := by
  obtain ⟨σ, bufs, ks, es, vs, rfl, hw, hc, hQ, hK⟩ := h
  obtain ⟨j, hj⟩ := armExact_all hm
  refine armExact_every exRootsOk (Ts := Ts σ rd) hj hv (fun fn' es' vs' hf' hw' => ?_)
    fun fn' es' vs' hf' hw' => ?_
  · rw [hf, Option.some.injEq] at hf'
    subst hf'
    exact hW σ es' vs' hQ hw'
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  rw [hw, Out.ret.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  rw [hc]
  exact ⟨by simpa using hlen σ, hc ▸ hK, hE σ⟩

/-! ## The atoms of a block -/

mutual
/-- The atoms of a statement. -/
def stmtAtoms : Stmt → List Atom
  | .atom a => [a]
  | .ite _ z n => blockAtoms z ++ blockAtoms n
  | .match_ _ arms => armsAtoms arms
  | _ => []

/-- The atoms of a block. -/
def blockAtoms : List Stmt → List Atom
  | [] => []
  | s :: ss => stmtAtoms s ++ blockAtoms ss

/-- The atoms of arms. -/
def armsAtoms : List (List Stmt) → List Atom
  | [] => []
  | a :: as => blockAtoms a ++ armsAtoms as
end

section Atoms

variable {σ : Val}

theorem evs_seq_mem {o k : Out} {e : Ev} (h : e ∈ (o.seq k).evs) : e ∈ o.evs ∨ e ∈ k.evs := by
  rcases o with es | ⟨es, vs⟩ | _ <;> rcases k with es' | ⟨es', vs'⟩ | _ <;>
    simp_all [Out.seq, Out.pre, Out.evs]

theorem evs_pre_mem {o : Out} {es : List Ev} {e : Ev} (h : e ∈ (o.pre es).evs) : e ∈ es ∨ e ∈ o.evs := by
  rcases o with es' | ⟨es', vs⟩ | _ <;> simp_all [Out.pre, Out.evs]

theorem pick_noAtom {x : V} {args rets : List V} : ∀ (gs : List String) (j : ℕ) {a : Atom},
    Ev.atom a ∉ (pick σ x args rets j gs).evs
  | [], _, a => by simp [pick, Out.evs]
  | g :: gs, j, a => by
    unfold pick
    split_ifs
    · simp [Out.evs]
    · exact pick_noAtom gs (j + 1)

mutual
/-- **A statement's path's atoms are its atoms.** -/
theorem walk1_blockAtoms : ∀ (s : Stmt) {a : Atom}, Ev.atom a ∈ (walk1 σ s).evs → a ∈ stmtAtoms s
  | .atom b, a, h => by
    simp only [walk1, Out.evs, List.mem_singleton, Ev.atom.injEq] at h
    simp [stmtAtoms, h]
  | .ite c z m, a, h => by
    rw [walk1] at h
    rcases evs_pre_mem h with h | h
    · simp at h
    · simp only [stmtAtoms, List.mem_append]
      split_ifs at h
      · exact Or.inl (walk_blockAtoms z h)
      · exact Or.inr (walk_blockAtoms m h)
  | .match_ x arms, a, h => by
    rw [walk1] at h
    exact walkArms_blockAtoms x arms 0 h
  | .call .., a, h => by simp [walk1, Out.evs] at h
  | .callIf c f args, a, h => by
    rw [walk1] at h
    split_ifs at h <;> simp [Out.evs] at h
  | .dispatch x gs args rets, a, h => by
    rw [walk1] at h
    exact absurd h (pick_noAtom gs 0)
  | .ret _, a, h => by simp [walk1, Out.evs] at h

/-- **A block's path's atoms are its atoms.** -/
theorem walk_blockAtoms : ∀ (ss : List Stmt) {a : Atom}, Ev.atom a ∈ (walk σ ss).evs → a ∈ blockAtoms ss
  | [], a, h => by simp [walk, Out.evs] at h
  | s :: ss, a, h => by
    rw [walk] at h
    simp only [blockAtoms, List.mem_append]
    rcases evs_seq_mem h with h | h
    · exact Or.inl (walk1_blockAtoms s h)
    · exact Or.inr (walk_blockAtoms ss h)

theorem walkArms_blockAtoms (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ) {a : Atom},
    Ev.atom a ∈ (walkArms σ x j arms).evs → a ∈ armsAtoms arms
  | [], _, a, h => by simp [walkArms, Out.evs] at h
  | b :: bs, j, a, h => by
    unfold walkArms at h
    simp only [armsAtoms, List.mem_append]
    split_ifs at h
    · exact Or.inl (walk_blockAtoms b h)
    · exact Or.inr (walkArms_blockAtoms x bs (j + 1) h)
end

end Atoms

/-! ## Flat blocks -/

theorem mem_blockAtoms_of_atoms {a : Atom} : ∀ {arm : List Stmt}, arm.all Whir.Stmt.isAtom = true →
    a ∈ blockAtoms arm → Stmt.atom a ∈ arm
  | [], _, h => by simp [blockAtoms] at h
  | s :: ss, hat, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hat
    simp only [blockAtoms, List.mem_append] at h
    rcases h with h | h
    · cases s with
      | atom b =>
        simp only [stmtAtoms, List.mem_singleton] at h
        subst h
        exact List.mem_cons_self
      | _ => simp [Whir.Stmt.isAtom] at hat
    · exact List.mem_cons_of_mem _ (mem_blockAtoms_of_atoms hat.2 h)

theorem mem_armsAtoms {a : Atom} : ∀ {arms : List (List Stmt)}, a ∈ armsAtoms arms →
    ∃ arm ∈ arms, a ∈ blockAtoms arm
  | [], h => by simp [armsAtoms] at h
  | arm :: arms, h => by
    simp only [armsAtoms, List.mem_append] at h
    rcases h with h | h
    · exact ⟨arm, List.mem_cons_self, h⟩
    · obtain ⟨arm', h1, h2⟩ := mem_armsAtoms h
      exact ⟨arm', List.mem_cons_of_mem _ h1, h2⟩

/-- A flat block's atoms, its `match` arms' included, are window-exact where the block's window hints are. -/
theorem winA_of_blockAtoms {σ : Val} : ∀ {ss : List Stmt}, ss.all Whir.Stmt.flat = true → WinEx ss σ →
    ∀ a ∈ blockAtoms ss, WinA σ a
  | [], _, _, a, h => by simp [blockAtoms] at h
  | s :: ss, hfl, hW, a, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hfl
    simp only [blockAtoms, List.mem_append] at h
    rcases h with h | h
    · have hs := hW s List.mem_cons_self
      cases s with
      | atom b =>
        simp only [stmtAtoms, List.mem_singleton] at h
        subst h
        exact hs
      | match_ x arms =>
        simp only [stmtAtoms] at h
        obtain ⟨arm, harm, ha⟩ := mem_armsAtoms h
        have hf : arms.all (fun arm ↦ arm.all Whir.Stmt.isAtom) = true := hfl.1
        exact hs arm harm a (mem_blockAtoms_of_atoms (List.all_eq_true.mp hf arm harm) ha)
      | ite c z n => simp [Whir.Stmt.flat] at hfl
      | _ => simp [stmtAtoms] at h
    · exact winA_of_blockAtoms hfl.2 (fun t ht ↦ hW t (List.mem_cons_of_mem _ ht)) a h

/-- **The window hints on a flat body's path are exact** where the body's are (`WinEx`). -/
theorem winHint_exact_of_winEx {σ : Val} {pre : List Stmt} {body : List Stmt} {vs : List V}
    (hb : body = pre ++ [.ret vs]) (hfl : pre.all Whir.Stmt.flat = true) (hW : WinEx pre σ) {es : List Ev}
    {vs' : List V} (hw : walk σ body = .ret es vs') (rd : Reader) :
    ∀ a, Ev.atom a ∈ es → isWinHint a = true → a.Exact rd σ := by
  intro a ha hwin
  have hm : a ∈ blockAtoms body := walk_blockAtoms body (by rw [hw]; exact ha)
  have hpre : a ∈ blockAtoms pre := by
    have e : ∀ ss : List Stmt, a ∈ blockAtoms (ss ⧺ [.ret vs]) → a ∈ blockAtoms ss := by
      intro ss
      induction ss with
      | nil => simp [blockAtoms, stmtAtoms]
      | cons s ss ih =>
        simp only [List.cons_append, blockAtoms, List.mem_append]
        exact fun h ↦ h.imp_right ih
    exact e pre (hb ▸ hm)
  refine winA_of_blockAtoms hfl hW a hpre ?_ rd
  unfold isWinHint at hwin
  split at hwin
  · rfl
  · exact absurd hwin Bool.false_ne_true

end
end LeanVM.Guest.B1.Arm
