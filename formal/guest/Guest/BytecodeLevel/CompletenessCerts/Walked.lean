/-
  Guest.BytecodeLevel.CompletenessCerts.Walked

  What the completeness skeleton's walk shows of a function's positions and blocks, for the facts
  a block cites: each block's place among the body's positions, each position's step, each
  control record's position, each chained table read's arm.
-/

module

public import Guest.BytecodeLevel.CompletenessCerts.SkelNorm

/-!
# The walked body

`Walked X body` is what the skeleton's walk of `body` (`skelOk`, or its pieces) gives beside the
run: the layout's blocks are the body's blocks (each the arm of a branch of its parent, its
positions inside its parent's), every position steps from a state whose block is the position's,
every control record is a control statement's, every chained table read an arm's. `Taken`: the
body, or an arm its running branch picks. The facts a block cites are in force where it is taken
(`Force.lean`).
-/

namespace LeanVM.Guest.BytecodeLevel.CompletenessCerts

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec LeanVM.Guest.Memory

@[expose] public section

/-- The body's context: `n` positions. -/
def bodyCtx (n : ℕ) : Local.Ctx := ⟨n, 0, 0⟩

/-- Arm `k`'s first position, of the arms `arms` of a `match` at `q`. -/
def armAt (q : ℕ) (arms : List (List Stmt)) (k : ℕ) : ℕ := q + 1 + Local.sizeA (arms.take k)

/-- Block `b` is `B` or, by the layout's parents, an ancestor of it. -/
inductive Up (L : Local.Layout) (b : ℕ) : ℕ → Prop
  | refl : Up L b b
  | par {B : ℕ} : 0 < B → Up L b (L.blk B).par → Up L b B

/-- The values whose selectors statement `s` may name (`atomStep`, a `call`'s or a `dispatch`'s
returns). -/
def Names (s : Stmt) (u : V) : Prop :=
  match s with
  | .atom a => u ∈ atomUses a
  | .call _ _ rets => u ∈ rets
  | .dispatch _ _ _ rets => u ∈ rets
  | _ => False

/-- **The selectors state `st` names are named**: each, a value `V.n` of that selector index, by a
statement of `body` top-level in `st`'s block or an ancestor. -/
def NmOk (X : SX) (body : List Stmt) (st : SkSt) : Prop :=
  ∀ s, bitK st.nm s = true → ∃ b q s' u, Up X.D.L b st.B ∧
    Local.AtL (bodyCtx (Local.sizeL body)) 0 body q s' (X.D.L.blk b).ctx ∧ Names s' u ∧ u.path = [] ∧
    u.tag = 0 ∧ bits (vlane X.vc u.idx) 16 16 = s

/-- The arms of a branch: an `ite`'s two blocks, a `match`'s arms. -/
def armsOf : Stmt → List (List Stmt)
  | .ite _ z m => [z, m]
  | .match_ _ arms => arms
  | _ => []

/-- A `match`'s jump table base `+ 1` at state `st` (the chained one's, or its own record's), `0`
for any other statement. -/
noncomputable def baseOf (X : SX) (s : Stmt) (st : SkSt) : ℕ :=
  match s with
  | .match_ .. => bif st.ch then (st.cn >>> 16) + 1 else cBase (gv Local.ctlW X.D.T.ctls st.ci) + 1
  | _ => 0

/-- **Each arm of branch `s` at state `st` has its jump table slot** (`slotOk`). -/
def Slots (X : SX) (s : Stmt) (st : SkSt) : Prop :=
  ∀ k < (armsOf s).length, ∃ a, slotOk X (baseOf X s st) k a = true

/-- **What the skeleton's walk of `body` shows**, its layout's blocks the body's. -/
structure Walked (X : SX) (body : List Stmt) : Prop where
  /-- The body's block. -/
  root : (X.D.L.blk 0).ctx = bodyCtx (Local.sizeL body) ∧ 0 < X.D.L.nb
  /-- Every other block within its parent, numbered after it. -/
  nest : ∀ b, 0 < b → b < X.D.L.nb → (X.D.L.blk b).par < b ∧
    (X.D.L.blk (X.D.L.blk b).par).sa ≤ (X.D.L.blk b).sa ∧ (X.D.L.blk b).se ≤ (X.D.L.blk (X.D.L.blk b).par).se
  /-- Every other block an arm of a branch of its parent: an `ite`'s zero or nonzero arm, or a
  `match`'s arm by its index. -/
  arm : ∀ b, 0 < b → b < X.D.L.nb → ∃ s, Local.AtL (bodyCtx (Local.sizeL body)) 0 body (X.D.L.blk b).br s
      (X.D.L.blk (X.D.L.blk b).par).ctx ∧
    ((∃ x z m, s = .ite x z m ∧ ((X.D.L.blk b).kind = Local.kindZero ∧
        (X.D.L.blk b).ctx = ⟨(X.D.L.blk b).br + 1 + Local.sizeL z, (X.D.L.blk b).br, (X.D.L.blk b).br + 1⟩ ∨
      (X.D.L.blk b).kind = Local.kindNonzero ∧ (X.D.L.blk b).ctx = ⟨(X.D.L.blk b).br + 1 + Local.sizeL z +
        Local.sizeL m, (X.D.L.blk b).br, (X.D.L.blk b).br + 1 + Local.sizeL z⟩)) ∨
     (∃ x arms, s = .match_ x arms ∧ (X.D.L.blk b).kind = Local.kindArm ∧ (X.D.L.blk b).arm < arms.length ∧
      (X.D.L.blk b).ctx = ⟨armAt (X.D.L.blk b).br arms (X.D.L.blk b).arm + Local.sizeL (arms.getD (X.D.L.blk b).arm []),
        (X.D.L.blk b).br, armAt (X.D.L.blk b).br arms (X.D.L.blk b).arm⟩))
  /-- Every position steps from a state of its block. -/
  pos : ∀ q s c, Local.AtL (bodyCtx (Local.sizeL body)) 0 body q s c → ∃ st, st.B < X.D.L.nb ∧
    (X.D.L.blk st.B).ctx = c ∧ NmOk X body st ∧ Slots X s st ∧
    ((∃ a, s = .atom a ∧ ∃ st', atomStep X st q a = some st') ∨ ((∀ a, s ≠ .atom a) ∧ ∃ st', ctlStep X st q s = some st'))
  /-- An atom row only at an atom's position. -/
  row : ∀ q, atomRow X.D q ≠ 0 → ∃ a c, Local.AtL (bodyCtx (Local.sizeL body)) 0 body q (.atom a) c
  /-- Every control record a control statement's, the walk's cursor there. -/
  ctl : ∀ i, gv Local.ctlW X.D.T.ctls i ≠ 0 → ∃ q s c st, Local.AtL (bodyCtx (Local.sizeL body)) 0 body q s c ∧
    st.B < X.D.L.nb ∧ (X.D.L.blk st.B).ctx = c ∧ NmOk X body st ∧ Slots X s st ∧ st.ci = i ∧ (∀ a, s ≠ .atom a) ∧
    ∃ st', ctlStep X st q s = some st'
  /-- Every chained table read an arm's: arm `k` of a `match` at `q`, its block `b`. -/
  chain : ∀ b, gv wChain X.D.chain b ≠ 0 → 0 < b ∧ b < X.D.L.nb ∧ ∃ q x arms c st,
    Local.AtL (bodyCtx (Local.sizeL body)) 0 body q (.match_ x arms) c ∧ st.B < X.D.L.nb ∧
    (X.D.L.blk st.B).ctx = c ∧ NmOk X body st ∧ (∃ st', ctlStep X st q (.match_ x arms) = some st') ∧
    (X.D.L.blk b).arm < arms.length ∧ (X.D.L.blk b).par = st.B ∧
    (X.D.L.blk b).ctx = ⟨armAt q arms (X.D.L.blk b).arm + Local.sizeL (arms.getD (X.D.L.blk b).arm []), q,
      armAt q arms (X.D.L.blk b).arm⟩ ∧
    ∃ ct chn, chainPreS X st.nm x (arms.length - 1 + 1) = some (ct, chn) ∧
      chainRowOk X b (ct.drop (X.D.L.blk b).arm) chn = true
  /-- Every atom's row passes (`rowsOk`). -/
  rows : ∀ q a c, Local.AtL (bodyCtx (Local.sizeL body)) 0 body q (.atom a) c → atomRowOk X (atomRow X.D q) a = true

/-- The branch `s` picks the arm of kind `kd` and index `k` (`Local.Block`) under `σ`. -/
def Picks (σ : Val) (s : Stmt) (kd k : ℕ) : Prop :=
  match s with
  | .ite x _ _ => (kd = Local.kindZero ∧ σ x = 0) ∨ (kd = Local.kindNonzero ∧ σ x ≠ 0)
  | .match_ x _ => kd = Local.kindArm ∧ σ x = ofK (addressOfIndex k)
  | _ => False

/-- **Block `B` is taken** on the path of `σ`: the body, or an arm its branch, running, picks. -/
def Taken (L : Local.Layout) (σ : Val) (body : List Stmt) (B : ℕ) : Prop :=
  B < L.nb ∧ (B = 0 ∨ ∃ s c, Local.AtL (bodyCtx (Local.sizeL body)) 0 body (L.blk B).br s c ∧
    Local.RunsL σ 0 body (L.blk B).br ∧ Picks σ s (L.blk B).kind (L.blk B).arm)

end
end LeanVM.Guest.BytecodeLevel.CompletenessCerts
