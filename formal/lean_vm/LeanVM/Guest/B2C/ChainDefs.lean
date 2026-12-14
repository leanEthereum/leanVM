/-
  LeanVM.Guest.B2C.ChainDefs

  The chained `match`es' static check (`B2C/Chain.lean` proves it sound), apart from the proofs
  on function `j`'s data: the checks of `ChainCheck.lean` (`chainFn_eq`, `chainWin_eq`, by `rfl`).
-/

module

public import LeanVM.Guest.B2C.Defs
public import LeanVM.Guest.B2C.CLoc
public import LeanVM.Guest.B2C.ShareDefs
public import LeanVM.Guest.Memory.Fresh
public import LeanVM.Guest.B2C.ChainCheck
public import LeanVM.Guest.ListK
meta import LeanVM.Guest.KernelCopy

/-!
The generated checks decide each window on its kernel form `chainWinK.kc` (`chainWin_of`): the chain of a
statement found and its statements walked by the recursors, a window's cells read by `elemR`, `lengthK` and
`testBitK`, copied by `kernel_copy` (`KernelCopy.lean`).
-/

namespace LeanVM.Guest.B2C

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Check LeanVM.Guest.Exec

@[expose] public section

/-- The fixed, temporaries', runs', call sites' and `match` targets' cells of function `j`. -/
noncomputable def fixedBits (j : ℕ) : ℕ :=
  bitsOf ((plumbOf j).stat.map Prod.fst ++ (plumbOf j).tmps.map Prod.snd ++
    (plumbOf j).runs.map Prod.snd ++ siteCells (plumbOf j) ++ (plumbOf j).arms.map (·.2.1))

/-- **The chains' static check of function `j`.** -/
noncomputable def chainFn (j : ℕ) : Bool :=
  chainsPw (plumbOf j).chains &&
  (plumbOf j).chains.all fun ch ↦
    ch.2.2.1.all (fun t ↦ !(fixedBits j).testBit t) && Nat.ble ch.2.2.1.length 65536 &&
    match (coreOf j).body[ch.1]?, (coreOf j).body[ch.1 + 1]? with
    | some (.match_ x arms), some (.match_ y arms') =>
      decide (x = V.n ch.2.1) && decide (y = V.n ch.2.2.2.1) && Nat.beq arms.length ch.2.2.1.length &&
        (List.range arms'.length).all fun e ↦ (getF glob.jt (Nat.add ch.2.2.2.2 e)).isSome
    | _, _ => false

/-- The targets of function `j`'s chains, as bits. -/
noncomputable def chainF (j : ℕ) : ℕ := bitsOf ((plumbOf j).chains.flatMap (·.2.2.1))

/-- `chainWin j i` at the targets' bits `F`, which a generated check reads from a literal computed
once per function (`kernel_lit`, `chainWin_of`). -/
noncomputable def chainWinF (j i F : ℕ) : Bool :=
  (plumbOf j).chains.isEmpty ||
  ((listElementOrDefault (certOf j).cells i []).all (fun c ↦ Nat.blt c 65536) &&
    (clocW (certOf j) i).seq fun loc ↦
      (bif Nat.beq i 0 then avoidL loc F (coreOf j).params else true) &&
      chainStmts (plumbOf j).chains loc F ((certOf j).cutAt i).start ((certOf j).stmtsAt (coreOf j) i))

/-- **The chains' check of window `i` of function `j`.** -/
noncomputable def chainWin (j i : ℕ) : Bool := natSeq (chainF j) (chainWinF j i)

/-! ## The kernel's form -/

universe u in
/-- `List.length`, by the recursor, the count forced at each step. -/
noncomputable def lengthK {α : Type u} (l : List α) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ → ℕ) (fun n ↦ n) (fun _ _ r n ↦ natSeq (Nat.succ n) r) l 0

theorem lengthK_eq : @lengthK = @List.length := by
  funext α l
  suffices h : ∀ n, List.rec (motive := fun _ ↦ ℕ → ℕ) (fun n ↦ n) (fun _ _ r n ↦ natSeq (Nat.succ n) r) l n =
      l.length + n from h 0
  induction l with
  | nil => intro n; simp
  | cons a l ih => intro n; show natSeq (Nat.succ n) _ = _; rw [natSeq_eq, ih, List.length_cons]; omega

/-- `Nat.testBit` on the raw operations. -/
def testBitK (m n : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m n) 1) 1

theorem testBitK_eq : @testBitK = @Nat.testBit := by
  funext m n
  unfold testBitK
  rw [Nat.testBit, show Nat.land (Nat.shiftRight m n) 1 = (m >>> n) &&& 1 from rfl, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (m >>> n) with h | h
  · simp [h]; rfl
  · simp [h]

/-- `chainStmt`, the chain found by the recursor. -/
noncomputable def chainStmtR (chs : List Chain) (loc : CLoc) (F s : ℕ) (st : Stmt) : Bool :=
  Option.rec (usesAllR (avoidV loc F) st)
    (fun ch ↦ match st with
      | .match_ x arms => decide (x = V.n ch.2.1) && avoidL loc F [x] &&
          chainArms loc F (bitsOf ch.2.2.1) arms ch.2.2.1
      | _ => false) (ListK.findK (fun ch ↦ Nat.beq ch.1 s) chs)

/-- `chainStmts` by the recursor, the statement's index forced at each step. -/
noncomputable def chainStmtsR (chs : List Chain) (loc : CLoc) (F s : ℕ) (l : List Stmt) : Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true)
    (fun st _ r s ↦ chainStmtR chs loc F s st && natSeq (Nat.succ s) r) l s

/-- **`chainWinF` for the kernel** (`chainWinK_eq`). -/
noncomputable def chainWinK (j i F : ℕ) : Bool :=
  (plumbOf j).chains.isEmpty ||
  (ListK.allK (listElementOrDefault (certOf j).cells i []) (fun c ↦ Nat.blt c 65536) &&
    (clocW (certOf j) i).seq fun loc ↦
      (bif Nat.beq i 0 then avoidL loc F (coreOf j).params else true) &&
      chainStmtsR (plumbOf j).chains loc F ((certOf j).cutAt i).start ((certOf j).stmtsAt (coreOf j) i))

theorem chainStmtR_eq (chs : List Chain) (loc : CLoc) (F s : ℕ) (st : Stmt) :
    chainStmtR chs loc F s st = chainStmt chs loc F s st := by
  rw [chainStmtR, chainStmt, ListK.findK_eq]
  cases List.find? (fun ch ↦ Nat.beq ch.1 s) chs <;> rfl

theorem chainStmtsR_eq (chs : List Chain) (loc : CLoc) (F : ℕ) :
    ∀ (l : List Stmt) (s : ℕ), chainStmtsR chs loc F s l = chainStmts chs loc F s l
  | [], _ => rfl
  | st :: l, s => by
    show (chainStmtR chs loc F s st && natSeq (Nat.succ s) fun s ↦ chainStmtsR chs loc F s l) = _
    rw [natSeq_eq, chainStmtsR_eq chs loc F l, chainStmtR_eq, chainStmts]

theorem chainWinK_eq (j i F : ℕ) : chainWinK j i F = chainWinF j i F := by
  simp only [chainWinK, chainWinF, ListK.allK_eq, chainStmtsR_eq]

kernel_copy chainWinK within LeanVM.Guest.B2C replace LeanVM.Guest.elemR_csimp lengthK_eq testBitK_eq

/-- A window passes from its kernel form, at the targets' bits `F` computed once per function. -/
theorem chainWin_of {j i F : ℕ} (hF : chainF j = F) (h : chainWinK.kc j i F = true) : chainWin j i = true := by
  rw [chainWin, natSeq_eq, hF, ← chainWinK_eq, ← chainWinK.kc_eq]; exact h

/-- **The chains' checks of function `j`.** -/
def ChainOk (j : ℕ) : Prop := chainFn j = true ∧ ∀ i ≤ (certOf j).cuts.length, chainWin j i = true

/-- A function without chains passes. -/
theorem chainOk_of_nil {j : ℕ} (h : (plumbOf j).chains.isEmpty = true) : ChainOk j := by
  have h' : (plumbOf j).chains = [] := List.isEmpty_iff.mp h
  refine ⟨?_, fun i _ ↦ ?_⟩
  · simp [chainFn, h', chainsPw, chainsPwA]
  · simp [chainWin, chainWinF, natSeq_eq, h']

theorem chainFn_eq (j : ℕ) : chainFn j = chainFnD glob.jt (plumbOf j) (coreOf j) := rfl

theorem chainWin_eq (j i : ℕ) : chainWin j i = chainWinD (plumbOf j) (coreOf j) (certOf j) i := rfl

end
end LeanVM.Guest.B2C
