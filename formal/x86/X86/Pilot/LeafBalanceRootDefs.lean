module

public import X86.Pilot.LeafBalanceDrop

/-!
# `prove_balance`: a tree's root (665 to 665, 779 or 1441) by its parts

`RootOk` split at the product loop's head (701), its end (718, `.L…_84`) and the store of the root (745, `.L…_88`):
`StepPop` pops tree `t`'s top (its length written back less one, its runs freed), `StepProd` is one product
(`field::mul`), `StepPush` pushes the top's values back alone (odd `mu`) or frees them, `StepStore` stores the root and
goes on to the next
tree, or after the third checks the roots, sends two of them and starts the layers (779) or, with no layer, drops the
levels (1410, `dropLoop`) to the boundary (1441). `Pop`: what the points between the pop and the push share.
-/

namespace X86.Pilot.LeafBalanceRoot

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)
open X86.Code.F.Leaf_prove_balance (code)

@[expose] public section

/-- Tree `t`'s top's values. -/
def valsT (I : In) (al : List V) (be : V) (t : Nat) : List V :=
  (((levelsT I al be t).getLast?).map (·.1)).getD []

/-- The levels of tree `t'` while tree `t`'s top is popped. -/
def popLv (I : In) (al : List V) (be : V) (t t' : Nat) : List (List V × Ones) :=
  if t' < t then stackOf (muP I al be) (levelsT I al be t') else
  if t' = t then (levelsT I al be t').dropLast else levelsT I al be t'

/-- The levels of tree `t'` once tree `t`'s top is pushed back or freed. -/
def pushLv (I : In) (al : List V) (be : V) (t t' : Nat) : List (List V × Ones) :=
  if t' ≤ t then stackOf (muP I al be) (levelsT I al be t') else levelsT I al be t'

/-- The product of the first `j` values. -/
def accT (I : In) (al : List V) (be : V) (t j : Nat) : V := ((valsT I al be t).take j).foldl mulE oneE

section
variable [XHost] [AllocModel]

/-- The popped top: right past the levels left. -/
def topE (d : DataMem) (m : MachineData) (t : Nat) : BitVec 64 :=
  at' (ptrAt d (fa m (1728 + 24 * t))) (48 * lenAt d (fa m (1728 + 24 * t)))

/-- The blocks while tree `t`'s top is popped: the trees', the levels', the top's values'. -/
def popBlks (d : DataMem) (m : MachineData) (t : Nat) : List (BitVec 64 × Nat) :=
  treeBlks d (fa m 2080) ++ ((List.range 3).flatMap fun t' => levBlks d (fa m (1728 + 24 * t'))) ++
    [blkR d (topE d m t) 16]

variable (C : LeafBalanceModel.Callees) (I : In) (k K : Nat)

/-- **What the points between the pop and the push share** (tree `t`): the frame's words (the references to the
levels, the tree, the levels' length before the pop and the levels' header, the top's values' header), the levels
(tree `t`'s top popped, the trees before stacked), the roots before, the top's values in place, the blocks. -/
structure Pop (m : MachineData) (al : List V) (be : V) (t : Nat) (st : MachineState) : Prop where
  bd : Body K m st
  lt : t < 3
  ws : WordsAt st.data.dmem (B m) [(80, BitVec.ofNat 64 (muP I al be)), (400, fa m 1728), (408, fa m 1752),
    (416, fa m 1776), (8, fa m (400 + 8 * t)), (112, BitVec.ofNat 64 t),
    (40, BitVec.ofNat 64 (lenAt st.data.dmem (fa m (1728 + 24 * t)) + 1)), (56, fa m (1728 + 24 * t)),
    (16, word st.data.dmem (topE st.data.dmem m t)), (32, ptrAt st.data.dmem (topE st.data.dmem m t)),
    (24, BitVec.ofNat 64 (valsT I al be t).length)]
  tr : TreesAt st.data.dmem m I al be
  lvs : ∀ t' < 3, LevelsAt st.data.dmem (fa m (1728 + 24 * t')) (popLv I al be t t')
  roots : ∀ t' < t, pair (word st.data.dmem (fa m (680 + 16 * t'))) (word st.data.dmem (fa m (672 + 16 * t'))) =
    rootT I al be t'
  top : VecAt st.data.dmem (topE st.data.dmem m t) 16 ∧ vecE st.data.dmem (topE st.data.dmem m t) = valsT I al be t
  cap : lenAt st.data.dmem (fa m (1728 + 24 * t)) < capAt st.data.dmem (fa m (1728 + 24 * t))
  own : Own K m st.data.dmem (popBlks st.data.dmem m t)
  cont : CT0 C I m (afterLeaves C I al be) st.data.dmem

/-- **The product loop's head** (701) at value `j`: RBX past value `j`'s low word, R13 the values left, R15 and R12 the
product's words, R14 the top. -/
structure P701 (m : MachineData) (al : List V) (be : V) (t j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 701)
  pop : Pop C I K m al be t st
  lt : j < (valsT I al be t).length
  rbx : reg st.data .rbx = ptrAt st.data.dmem (topE st.data.dmem m t) + BitVec.ofNat 64 (16 * j + 8)
  r13 : reg st.data .r13 = BitVec.ofNat 64 ((valsT I al be t).length - j)
  r15 : reg st.data .r15 = FieldPowers.lo (accT I al be t j)
  r12 : reg st.data .r12 = FieldPowers.hi (accT I al be t j)
  r14 : reg st.data .r14 = topE st.data.dmem m t

/-- **The product's end** (718): the root in R15 and R12, R14 the top. -/
structure P718 (m : MachineData) (al : List V) (be : V) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 718)
  pop : Pop C I K m al be t st
  r15 : reg st.data .r15 = FieldPowers.lo (rootT I al be t)
  r12 : reg st.data .r12 = FieldPowers.hi (rootT I al be t)
  r14 : reg st.data .r14 = topE st.data.dmem m t

/-- **The root's store** (745): tree `t`'s top pushed back or freed, the root in R15 and R12. -/
structure R745 (m : MachineData) (al : List V) (be : V) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 745)
  bd : Body K m st
  lt : t < 3
  rbx : reg st.data .rbx = fa m (400 + 8 * t)
  r13 : reg st.data .r13 = BitVec.ofNat 64 t
  r15 : reg st.data .r15 = FieldPowers.lo (rootT I al be t)
  r12 : reg st.data .r12 = FieldPowers.hi (rootT I al be t)
  ws : WordsAt st.data.dmem (B m) [(80, BitVec.ofNat 64 (muP I al be)), (400, fa m 1728), (408, fa m 1752),
    (416, fa m 1776)]
  tr : TreesAt st.data.dmem m I al be
  lvs : ∀ t' < 3, LevelsAt st.data.dmem (fa m (1728 + 24 * t')) (pushLv I al be t t')
  roots : ∀ t' < t, pair (word st.data.dmem (fa m (680 + 16 * t'))) (word st.data.dmem (fa m (672 + 16 * t'))) =
    rootT I al be t'
  own : Own K m st.data.dmem (treeBlks st.data.dmem (fa m 2080) ++
    (List.range 3).flatMap fun t' => levBlks st.data.dmem (fa m (1728 + 24 * t')))
  cont : CT0 C I m (afterLeaves C I al be) st.data.dmem

variable (Kc Kg D : Nat)

/-- **The pop** (665 to 701 or 718). -/
def StepPop : Prop := Placed code k → LeafBalanceCuts.Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be t st,
  CR C I k K m al be t st →
  Eventually stepX (fun st' => P701 C I k K m al be t 0 st' ∨ ((valsT I al be t).length = 0 ∧
    P718 C I k K m al be t st')) st

/-- **A product** (701 to 701 or 718). -/
def StepProd : Prop := Placed code k → LeafBalanceCuts.Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be t j st,
  P701 C I k K m al be t j st →
  Eventually stepX (fun st' => P701 C I k K m al be t (j + 1) st' ∨ P718 C I k K m al be t st') st

/-- **The push** (718 to 745). -/
def StepPush : Prop := Placed code k → LeafBalanceCuts.Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be t st,
  P718 C I k K m al be t st → Eventually stepX (R745 C I k K m al be t) st

/-- **The store** (745 to the next tree, or past the last to 779 or 1441). -/
def StepStore : Prop := Placed code k → LeafBalanceCuts.Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be t st,
  R745 C I k K m al be t st →
  Eventually stepX (fun st' => CR C I k K m al be (t + 1) st' ∨
    (t = 2 ∧ (CG C I k K m al be [] (stacksT I al be) st' ∨ CB C I k K m al be [] 0 [] st'))) st

variable {C I k K Kc Kg D}

/-- The product loop, to its end. -/
theorem prodLoop (h : StepProd C I k K Kc Kg D) (hp : Placed code k) (hc : LeafBalanceCuts.Calls C Kc Kg D)
    {m : MachineData} (hpre : Pre C I K m) {al : List V} {be : V} {t j : Nat} {st : MachineState}
    (h0 : P701 C I k K m al be t j st) : Eventually stepX (P718 C I k K m al be t) st :=
  Sym.loop (Q := P718 C I k K m al be t)
    (fun r st => ∃ j, r = (valsT I al be t).length - j ∧ P701 C I k K m al be t j st)
    (fun _ st ⟨j, hr, hj⟩ => Eventually.mono (h hp hc m hpre al be t j st hj) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := hj.lt; have := h'.lt; omega, j + 1, rfl, h'⟩) .inl)
    ⟨j, rfl, h0⟩

/-- **A tree's root from its four parts.** -/
theorem rootOk (h665 : StepPop C I k K Kc Kg D) (h701 : StepProd C I k K Kc Kg D)
    (h718 : StepPush C I k K Kc Kg D) (h745 : StepStore C I k K Kc Kg D) : RootOk C I k K Kc Kg D := by
  intro hp hc m hpre al be t st h
  refine Eventually.bind (h665 hp hc m hpre al be t st h) fun st1 h1 => ?_
  have h2 : Eventually stepX (P718 C I k K m al be t) st1 :=
    h1.elim (prodLoop h701 hp hc hpre) fun h => .done _ h.2
  refine Eventually.bind h2 fun st2 h2 => ?_
  exact Eventually.bind (h718 hp hc m hpre al be t st2 h2) fun st3 h3 => h745 hp hc m hpre al be t st3 h3

end

end

end X86.Pilot.LeafBalanceRoot
