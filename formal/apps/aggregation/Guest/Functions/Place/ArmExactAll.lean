/-
  Guest.Functions.Place.ArmExactAll

  Every arm of `open_stacked` passes the exactness check, so its node is exact at every node once its `is_zero` and
  `level_positions` callees' trees are.
-/

module

import Guest.Functions.Place.ArmOkA
import Guest.Functions.Place.ArmOkB
import Guest.Functions.Place.ArmFree0
import Guest.Functions.Place.ArmFree1
import Guest.Functions.Place.ArmFree2
import Guest.Functions.Place.ArmFree3
import Guest.Functions.Place.ArmFree4
import Guest.Functions.Place.ArmFree5
public import Guest.Functions.Place.OsPlace
import Guest.Functions.Whir.Sound
public import Guest.Functions.Whir.WinEx
public import Guest.BytecodeLevel.Table
import Guest.StmtsAppend
public import Guest.Functions.Place.ArmExactDef
public import Guest.Functions.Whir.Flat
import Mathlib.Tactic.IntervalCases

/-!
# The arms, exact at every node

`armExact_all`: the arm of `μ` passes `armExactOk` (`ArmOkA`, `ArmOkB`), and every root its callees exact for free
or `armExactS` (`exRootsOk`, `ArmFree0` to `ArmFree5`). `flatNodeT_every`: so a valid tree of
it satisfying `FlatNodeT` is exact at every node, given that each entered `armExactS` callee's predicate (its
`is_zero`, `level_positions`) gives `Every` exact on its valid trees; every other callee is exact
for free. `winHint_exact_of_winEx`: a flat body's window hints exact (`WinEx`, the honest valuation's) give the window
hints on its path exact, as `flatNodeT_every` asks.
-/

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Guest.Functions.Whir LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Functions
  LeanVM.Guest.Functions.Whir Common.Parameters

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

theorem mem_blockAtoms_of_atoms {a : Atom} : ∀ {arm : List Stmt}, arm.all Whir.Stmt.isAtom = true →
    a ∈ BytecodeLevel.blockAtoms arm → Stmt.atom a ∈ arm
  | [], _, h => by simp [BytecodeLevel.blockAtoms] at h
  | s :: ss, hat, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hat
    simp only [BytecodeLevel.blockAtoms, List.mem_append] at h
    rcases h with h | h
    · cases s with
      | atom b =>
        simp only [BytecodeLevel.stmtAtoms, List.mem_singleton] at h
        subst h
        exact List.mem_cons_self
      | _ => simp [Whir.Stmt.isAtom] at hat
    · exact List.mem_cons_of_mem _ (mem_blockAtoms_of_atoms hat.2 h)

theorem mem_armsAtoms {a : Atom} : ∀ {arms : List (List Stmt)}, a ∈ BytecodeLevel.armsAtoms arms →
    ∃ arm ∈ arms, a ∈ BytecodeLevel.blockAtoms arm
  | [], h => by simp [BytecodeLevel.armsAtoms] at h
  | arm :: arms, h => by
    simp only [BytecodeLevel.armsAtoms, List.mem_append] at h
    rcases h with h | h
    · exact ⟨arm, List.mem_cons_self, h⟩
    · obtain ⟨arm', h1, h2⟩ := mem_armsAtoms h
      exact ⟨arm', List.mem_cons_of_mem _ h1, h2⟩

/-- A flat block's atoms, its `match` arms' included, are window-exact where the block's window hints are. -/
theorem winA_of_blockAtoms {σ : Val} : ∀ {ss : List Stmt}, ss.all Whir.Stmt.flat = true → WinEx ss σ →
    ∀ a ∈ BytecodeLevel.blockAtoms ss, WinA σ a
  | [], _, _, a, h => by simp [BytecodeLevel.blockAtoms] at h
  | s :: ss, hfl, hW, a, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hfl
    simp only [BytecodeLevel.blockAtoms, List.mem_append] at h
    rcases h with h | h
    · have hs := hW s List.mem_cons_self
      cases s with
      | atom b =>
        simp only [BytecodeLevel.stmtAtoms, List.mem_singleton] at h
        subst h
        exact hs
      | match_ x arms =>
        simp only [BytecodeLevel.stmtAtoms] at h
        obtain ⟨arm, harm, ha⟩ := mem_armsAtoms h
        have hf : arms.all (fun arm ↦ arm.all Whir.Stmt.isAtom) = true := hfl.1
        exact hs arm harm a (mem_blockAtoms_of_atoms (List.all_eq_true.mp hf arm harm) ha)
      | ite c z n => simp [Whir.Stmt.flat] at hfl
      | _ => simp [BytecodeLevel.stmtAtoms] at h
    · exact winA_of_blockAtoms hfl.2 (fun t ht ↦ hW t (List.mem_cons_of_mem _ ht)) a h

/-- **The window hints on a flat body's path are exact** where the body's are (`WinEx`). -/
theorem winHint_exact_of_winEx {σ : Val} {pre : List Stmt} {body : List Stmt} {vs : List V}
    (hb : body = pre ++ [.ret vs]) (hfl : pre.all Whir.Stmt.flat = true) (hW : WinEx pre σ) {es : List Ev}
    {vs' : List V} (hw : walk σ body = .ret es vs') (rd : Reader) :
    ∀ a, Ev.atom a ∈ es → isWinHint a = true → a.Exact rd σ := by
  intro a ha hwin
  have hm : a ∈ BytecodeLevel.blockAtoms body := BytecodeLevel.walk_blockAtoms body (by rw [hw]; exact ha)
  have hpre : a ∈ BytecodeLevel.blockAtoms pre := by
    have e : ∀ ss : List Stmt, a ∈ BytecodeLevel.blockAtoms (ss ⧺ [.ret vs]) → a ∈ BytecodeLevel.blockAtoms ss := by
      intro ss
      induction ss with
      | nil => simp [BytecodeLevel.blockAtoms, BytecodeLevel.stmtAtoms]
      | cons s ss ih =>
        simp only [List.cons_append, BytecodeLevel.blockAtoms, List.mem_append]
        exact fun h ↦ h.imp_right ih
    exact e pre (hb ▸ hm)
  refine winA_of_blockAtoms hfl hW a hpre ?_ rd
  unfold isWinHint at hwin
  split at hwin
  · rfl
  · rfl
  · exact absurd hwin Bool.false_ne_true

end
end LeanVM.Guest.Functions.Arm
