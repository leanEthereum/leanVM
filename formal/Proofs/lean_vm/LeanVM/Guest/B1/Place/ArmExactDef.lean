/-
  LeanVM.Guest.B1.Place.ArmExactDef

  The check that an arm of `open_stacked` has its own computed hints but its window hints pinned by the atoms around them and
  calls only `is_zero`, `level_positions` or functions exact for free, and what it gives.
-/

module

import LeanVM.Guest.B1.Common.Find
public import LeanVM.Guest.B1.Whir.HelperTables
import LeanVM.Guest.Exact.Kids
public import LeanVM.Guest.B1.Place.ArmRoots
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Exact.Free
public import LeanVM.Guest.B1.Main.KidsT
import LeanVM.Guest.Memory.CalleeIdx

/-!
# The arms' exactness check

* `armExactS g`: `g` is `is_zero`, `assert_small_g_power` or an entry of `lpTable`: the callees whose exactness the
  arm's composition carries;
* `isWinHint`: a `windowsExp` hint, as the inlined grind checks (`gcInlineT`) write, or a `digitsExp` hint, the head's
  lane count, pinned by no next atom: their exactness comes from the honest valuation (`Whir.WinEx`), not from the
  check;
* `armExactOk name j`: function `j` is an arm of id `name`, its computed hints but the window hints are pinned by the
  atoms around them (`pinsAll`), and its callees have indices, decided by the kernel per arm (`ArmOkA`, `ArmOkB`);
* `exLoc`: `exactJ`'s own step (`exactJ_succ`); `ExRootsOk`: every root (`armRoots`) is `armExactS` by id or
  exact for free, from the groups' checks (`exRootsOk_of`);
* `armExact_find`: so an arm's callees not `armExactS` are exact for free;
  `armExact_every`: so a valid node of it whose window hints are exact and whose `armExactS` callees' predicates give
  `Every` exact is exact at every node.
-/

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B1.Whir

@[expose] public section

/-- `is_zero`, `assert_small_g_power` or an entry of `lpTable`. -/
def armExactS (g : FnId) : Bool :=
  g == fn_idx% «is_zero» || g == fn_idx% «assert_small_g_power» || lpTable.any (·.1 == g)

/-- A `windowsExp` or a `digitsExp` hint. -/
def isWinHint : Atom → Bool
  | .hint (.windowsExp ..) => true
  | .hint (.digitsExp ..) => true
  | _ => false

/-- A computed hint but a window or digit hint. -/
def isComputedNW (a : Atom) : Bool := isComputed a && !isWinHint a

/-- **Function `j`, of id `name`, is an arm, has its computed hints but the window and digit hints pinned (`pinsAll`),
and its callees have indices** (each `armExactS` or exact for free, `armExact_find`, by the roots' check). -/
noncomputable def armExactOk (name : FnId) (j : ℕ) : Bool :=
  match coreProgram[j]? with
  | some fn => fn.id == name && armIdxs.contains j && Stmt.blockPinOk isComputedNW pinsAll [] fn.body &&
      (Stmt.blockCallees fn.body).all fun g => (calleeIdx j g).isSome
  | none => false

/-- `exactJ`'s own step on function `j`: its body's computed hints pinned (`pinsAll`), its callees indexed. -/
noncomputable def exLoc (j : ℕ) : Bool :=
  match coreAt j with
  | some fn => Stmt.blockPinOk isComputed pinsAll [] fn.body &&
      (Stmt.blockCallees fn.body).all (fun g => (calleeIdx j g).isSome)
  | none => false

theorem exactJ_succ (d j : ℕ) :
    exactJ (d + 1) j = (exLoc j && (Data.calleesJ j).all fun k ↦ k == j || exactJ d k) := by
  rw [exactJ, exLoc, coreAt_eq]
  cases coreProgram[j]? <;> rfl

/-- Root `k`'s id is `armExactS`. -/
def exRootS (k : ℕ) : Bool := armExactS (k + 1)

/-! ### The forms the kernel evaluates -/

/-- `Stmt.pinOk p q`, by the recursor. -/
noncomputable def pinR (p : Atom → Bool) (q : List Atom → Atom → List Stmt → Bool) (s : Stmt) :
    List Atom → List Stmt → Bool :=
  Stmt.rec (motive_1 := fun _ ↦ List Atom → List Stmt → Bool) (motive_2 := fun _ ↦ List Atom → Bool)
    (motive_3 := fun _ ↦ Bool)
    (fun a pre rest ↦ !p a || q pre a rest) (fun _ _ _ rz rn _ _ ↦ rz [] && rn []) (fun _ _ ra _ _ ↦ ra)
    (fun _ _ _ _ _ ↦ true) (fun _ _ _ _ _ ↦ true) (fun _ _ _ _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ ↦ true) (fun s rest r rs pre ↦ r pre rest && rs (Stmt.preAfter pre s)) true
    (fun _ _ rb rbs ↦ rb [] && rbs) s

/-- `Stmt.blockPinOk p q`, by the recursor. -/
noncomputable def pinLR (p : Atom → Bool) (q : List Atom → Atom → List Stmt → Bool) (ss : List Stmt) :
    List Atom → Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ List Atom → List Stmt → Bool) (motive_2 := fun _ ↦ List Atom → Bool)
    (motive_3 := fun _ ↦ Bool)
    (fun a pre rest ↦ !p a || q pre a rest) (fun _ _ _ rz rn _ _ ↦ rz [] && rn []) (fun _ _ ra _ _ ↦ ra)
    (fun _ _ _ _ _ ↦ true) (fun _ _ _ _ _ ↦ true) (fun _ _ _ _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ ↦ true) (fun s rest r rs pre ↦ r pre rest && rs (Stmt.preAfter pre s)) true
    (fun _ _ rb rbs ↦ rb [] && rbs) ss

/-- `Stmt.armsPinOk p q`, by the recursor. -/
noncomputable def pinAR (p : Atom → Bool) (q : List Atom → Atom → List Stmt → Bool) (bs : List (List Stmt)) :
    Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ List Atom → List Stmt → Bool) (motive_2 := fun _ ↦ List Atom → Bool)
    (motive_3 := fun _ ↦ Bool)
    (fun a pre rest ↦ !p a || q pre a rest) (fun _ _ _ rz rn _ _ ↦ rz [] && rn []) (fun _ _ ra _ _ ↦ ra)
    (fun _ _ _ _ _ ↦ true) (fun _ _ _ _ _ ↦ true) (fun _ _ _ _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ ↦ true) (fun s rest r rs pre ↦ r pre rest && rs (Stmt.preAfter pre s)) true
    (fun _ _ rb rbs ↦ rb [] && rbs) bs

mutual
theorem pinR_eq (p : Atom → Bool) (q : List Atom → Atom → List Stmt → Bool) :
    ∀ (s : Stmt) (pre : List Atom) (rest : List Stmt), pinR p q s pre rest = Stmt.pinOk p q pre s rest
  | .atom a, pre, rest => by
    show (!p a || q pre a rest) = _
    rw [Stmt.pinOk]
  | .ite _ z n, _, _ => by
    show (pinLR p q z [] && pinLR p q n []) = _
    rw [pinLR_eq p q z, pinLR_eq p q n, Stmt.pinOk]
  | .match_ _ arms, _, _ => by
    show pinAR p q arms = _
    rw [pinAR_eq p q arms, Stmt.pinOk]
  | .call .., _, _ => by simp [pinR, Stmt.pinOk]
  | .callIf .., _, _ => by simp [pinR, Stmt.pinOk]
  | .dispatch .., _, _ => by simp [pinR, Stmt.pinOk]
  | .ret _, _, _ => by simp [pinR, Stmt.pinOk]

theorem pinLR_eq (p : Atom → Bool) (q : List Atom → Atom → List Stmt → Bool) :
    ∀ (ss : List Stmt) (pre : List Atom), pinLR p q ss pre = Stmt.blockPinOk p q pre ss
  | [], _ => by simp [pinLR, Stmt.blockPinOk]
  | s :: ss, pre => by
    show (pinR p q s pre ss && pinLR p q ss (Stmt.preAfter pre s)) = _
    rw [pinR_eq p q s pre ss, pinLR_eq p q ss, Stmt.blockPinOk]

theorem pinAR_eq (p : Atom → Bool) (q : List Atom → Atom → List Stmt → Bool) :
    ∀ bs : List (List Stmt), pinAR p q bs = Stmt.armsPinOk p q bs
  | [] => by simp [pinAR, Stmt.armsPinOk]
  | b :: bs => by
    show (pinLR p q b [] && pinAR p q bs) = _
    rw [pinLR_eq p q b, pinAR_eq p q bs, Stmt.armsPinOk]
end

/-- `exLoc j`, as the kernel evaluates it: the callees once (`idxdCallees`), the body by the recursor. -/
noncomputable def exLocR (j : ℕ) : Bool :=
  cond (idxdCallees j) (match coreAt j with | some fn => pinLR isComputed pinsAll fn.body [] | none => false) false

theorem exLocR_eq (j : ℕ) : exLocR j = exLoc j := by
  unfold exLocR exLoc idxdCallees
  cases coreAt j with
  | none => rfl
  | some fn => simp only [cond_false_eq, pinLR_eq, calleeOkLR_eq]

/-- `armExactOk name j`, as the kernel evaluates it: its shared part once (`armHead`), the body by the recursor. -/
noncomputable def armExactOkR (name : FnId) (j : ℕ) : Bool :=
  cond (armHead name j) (match coreAt j with | some fn => pinLR isComputedNW pinsAll fn.body [] | none => false)
    false

theorem armExactOkR_eq (name : FnId) (j : ℕ) : armExactOkR name j = armExactOk name j := by
  unfold armExactOkR armHead idxdCallees armExactOk
  rw [coreAt_eq]
  cases coreProgram[j]? with
  | none => rfl
  | some fn =>
    simp only [cond_false_eq, pinLR_eq, calleeOkLR_eq]
    generalize (fn.id == name) = a
    generalize armIdxs.contains j = b
    generalize Stmt.blockPinOk isComputedNW pinsAll [] fn.body = c
    generalize (Stmt.blockCallees fn.body).all (fun g => (calleeIdx j g).isSome) = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- **Each root's id is `armExactS` or it is exact for free**, from the groups' checks (`ArmFree0` to
`ArmFree5`). -/
def ExRootsOk : Prop := ∀ k ∈ armRoots, exRootS k = true ∨ ∃ d, exactJ d k = true

theorem exRootsOk_of (e0 : armGrpOk exLoc exRootS 0 = true) (e1 : armGrpOk exLoc exRootS 1 = true)
    (e2 : armGrpOk exLoc exRootS 2 = true) (e3 : armGrpOk exLoc exRootS 3 = true)
    (e4 : armGrpOk exLoc exRootS 4 = true) (e5 : armGrpOk exLoc exRootS 5 true = true) : ExRootsOk :=
  have s := fun {i last} (e : armGrpOk exLoc exRootS i last = true) ↦
    armGrpOk_sound (J := exactJ) (fun _ ↦ rfl) exactJ_succ e
  armRoots_all (s e0) (s e1) (s e2) (s e3) (s e4) (s e5)

theorem armExact_find (hR : ExRootsOk) {name : FnId} {j : ℕ} (h : armExactOk name j = true) :
    ∃ fn, coreProgram.find? name = some fn ∧ Stmt.blockPinOk isComputedNW pinsAll [] fn.body = true ∧
      ∀ g ∈ Stmt.blockCallees fn.body, armExactS g = true ∨ ExactFreeG g := by
  unfold armExactOk at h
  split at h
  · next fn hj =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.all_eq_true] at h
    obtain ⟨⟨⟨hn, hA⟩, hp⟩, hc⟩ := h
    refine ⟨fn, coreProgram_find?_at hj hn, hp, fun g hg ↦ ?_⟩
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (hc g hg)
    obtain ⟨hr, hnk⟩ := calleeIdx_root hA hk
    rcases hR k hr with hs | ⟨d, hd⟩
    · left
      rwa [exRootS, ← hnk] at hs
    · exact .inr ⟨d, k, calleeIdx_spec hk, hd⟩
  · exact absurd h Bool.false_ne_true

/-- **A valid node of an arm passing the check is exact at every node** when its window hints are exact and each
entered `armExactS` callee's predicate gives `Every` exact on its valid trees. -/
theorem armExact_every (hR : ExRootsOk) {name : FnId} {j : ℕ} (h : armExactOk name j = true) {rd : Reader} {σ : Val}
    {bufs : List ℕ} {ks : List Tree} {args rets : List E} {Ts : List (Memory.Tree → Prop)}
    (hv : (Memory.Tree.node name σ bufs ks).Valid coreProgram rd args rets)
    (hW : ∀ fn es vs, coreProgram.find? name = some fn → walk σ fn.body = .ret es vs →
      ∀ a, Ev.atom a ∈ es → isWinHint a = true → a.Exact rd σ)
    (hT : ∀ fn es vs, coreProgram.find? name = some fn → walk σ fn.body = .ret es vs →
      (calls es).length ≤ Ts.length ∧ KidsT (calls es) Ts ks ∧
      ∀ c T, (c, T) ∈ (calls es).zip Ts → c.taken = true → armExactS c.f = true → ∀ t : Memory.Tree, t.name = c.f →
        t.Valid coreProgram rd (c.args.map σ) (c.rets.map σ) → T t → t.Every (ExactAt coreProgram rd)) :
    (Memory.Tree.node name σ bufs ks).Every (ExactAt coreProgram rd) := by
  obtain ⟨fn, hf, hp, hc⟩ := armExact_find hR h
  obtain ⟨fn', hf', -, es, vs, hw, -, hes, hkv⟩ := hv
  rw [hf] at hf'
  cases hf'
  obtain ⟨hlen, hK, hE⟩ := hT fn es vs hf hw
  refine Tree.every_node.mpr ⟨exactAt_of_walk hf hw (exact_of_pins_except (p2 := isWinHint) hp hw hes
    (hW fn es vs hf hw)),
    everyKids_of_kidsT hkv hlen hK fun c T hcT ht t hn htv hTt => ?_⟩
  have hcal : c.f ∈ Stmt.blockCallees fn.body :=
    walk_callees (σ := σ) fn.body (by rw [hw]; exact (List.of_mem_zip hcT).1)
  rcases hc c.f hcal with hs | hfree
  · exact hE c T hcT ht hs t hn htv hTt
  · exact every_exact_of_free hfree htv hn rd

end
end LeanVM.Guest.B1.Arm
