/-
  LeanVM.Guest.B2C.ChainCheck

  The chained `match`es' static check of a function, from its data (`B2C/Chain.lean` proves it
  sound).
-/

module

public import LeanVM.Guest.B2C.CLoc
public import LeanVM.Guest.B2C.ShareDefs
public import LeanVM.Guest.Memory.Fresh
public import LeanVM.Guest.B2C.KernelList

namespace LeanVM.Guest.B2C

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Check LeanVM.Guest.Exec

@[expose] public section

/-! ## The check -/

/-- A chain `(p, x, ts, y, b)`. -/
abbrev Chain := ℕ × ℕ × List ℕ × ℕ × ℕ

/-- The chains from statement `p` on in increasing statement order, each one's targets apart from
the earlier ones' (their bits `acc`, carried forward). -/
def chainsPwA : List Chain → ℕ → ℕ → Bool
  | [], _, _ => true
  | ch :: rest, p, acc => Nat.ble p ch.1 && ch.2.2.1.all (fun t ↦ !acc.testBit t) &&
      natSeq (Nat.lor acc (bitsOf ch.2.2.1)) (chainsPwA rest (Nat.succ ch.1))

/-- The chains in increasing statement order, each one's targets apart from the earlier ones'. -/
def chainsPw (l : List Chain) : Bool := chainsPwA l 0 0

/-- Value `v` has a cell in `loc`, not in the bits `F`. -/
def avoidV (loc : CLoc) (F : ℕ) (v : V) : Bool :=
  match loc.get? v.idx with
  | some c => !F.testBit c
  | none => false

/-- The values `vs` have cells in `loc`, none in the bits `F`. -/
def avoidL (loc : CLoc) (F : ℕ) (vs : List V) : Bool := vs.all (avoidV loc F)

/-- Value `v` of an arm of target `t` has a cell in `loc`, not in the bits `F` but among the arm's
own chain's targets `own`, and not `t`. -/
def avoidAV (loc : CLoc) (F own t : ℕ) (v : V) : Bool :=
  match loc.get? v.idx with
  | some c => !F.testBit c || (own.testBit c && !Nat.beq c t)
  | none => false

/-! The values a statement names, tested by the recursors: `(Stmt.uses s).all p` without building
the list (`usesAllR_eq`), an atom's by one dispatch. -/

/-- `(atomUses a).all p`, one dispatch. -/
noncomputable def atomAllR (p : V → Bool) (a : Core.Atom) : Bool :=
  Core.Atom.casesOn (motive := fun _ ↦ Bool) a
    (fun d _ ↦ p d) (fun d x y ↦ p d && (p x && p y)) (fun d x y ↦ p d && (p x && p y))
    (fun d s ↦ p d && p s) (fun d x _ ↦ p d && p x) (fun x y ↦ p x && p y)
    (fun x i y ↦ p x && (p i && p y)) (fun x y _ _ k ↦ p x && (p y && p k)) (fun x y ↦ p x && p y)
    (fun ins outs _ ↦ ListK.allK ins p && ListK.allK outs p)
    (fun x run ↦ p x && ListK.allK run p)
    (fun h ↦ ListK.allK (hintUses h) p) (fun _ x ↦ p x)

/-- `(Stmt.uses s).all p` by the recursors. -/
noncomputable def usesAllR (p : V → Bool) (s : Stmt) : Bool :=
  Stmt.rec (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ atomAllR p a) (fun c _ _ rz rn ↦ p c && (rz && rn)) (fun x _ ra ↦ p x && ra)
    (fun _ args rets ↦ ListK.allK args p && ListK.allK rets p)
    (fun c _ args ↦ p c && ListK.allK args p)
    (fun x _ args rets ↦ p x && (ListK.allK args p && ListK.allK rets p)) (fun vs ↦ ListK.allK vs p)
    true (fun _ _ r rs ↦ r && rs) true (fun _ _ rb rbs ↦ rb && rbs) s

@[inherit_doc usesAllR]
noncomputable def usesAllLR (p : V → Bool) (ss : List Stmt) : Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ atomAllR p a) (fun c _ _ rz rn ↦ p c && (rz && rn)) (fun x _ ra ↦ p x && ra)
    (fun _ args rets ↦ ListK.allK args p && ListK.allK rets p)
    (fun c _ args ↦ p c && ListK.allK args p)
    (fun x _ args rets ↦ p x && (ListK.allK args p && ListK.allK rets p)) (fun vs ↦ ListK.allK vs p)
    true (fun _ _ r rs ↦ r && rs) true (fun _ _ rb rbs ↦ rb && rbs) ss

@[inherit_doc usesAllR]
noncomputable def usesAllAR (p : V → Bool) (bs : List (List Stmt)) : Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ atomAllR p a) (fun c _ _ rz rn ↦ p c && (rz && rn)) (fun x _ ra ↦ p x && ra)
    (fun _ args rets ↦ ListK.allK args p && ListK.allK rets p)
    (fun c _ args ↦ p c && ListK.allK args p)
    (fun x _ args rets ↦ p x && (ListK.allK args p && ListK.allK rets p)) (fun vs ↦ ListK.allK vs p)
    true (fun _ _ r rs ↦ r && rs) true (fun _ _ rb rbs ↦ rb && rbs) bs

theorem atomAllR_eq (p : V → Bool) (a : Core.Atom) : atomAllR p a = (atomUses a).all p := by
  cases a <;> simp [atomAllR, atomUses, ListK.allK_eq]

mutual
theorem usesAllR_eq (p : V → Bool) : ∀ s : Stmt, usesAllR p s = (Stmt.uses s).all p
  | .atom a => by show atomAllR p a = _; rw [atomAllR_eq]; rfl
  | .ite c z n => by
    show (p c && (usesAllLR p z && usesAllLR p n)) = _
    rw [usesAllLR_eq p z, usesAllLR_eq p n]; simp [Stmt.uses]
  | .match_ x arms => by
    show (p x && usesAllAR p arms) = _
    rw [usesAllAR_eq p arms]; simp [Stmt.uses]
  | .call _ args rets => by
    show (ListK.allK args p && ListK.allK rets p) = _; simp [ListK.allK_eq, Stmt.uses]
  | .callIf c _ args => by show (p c && ListK.allK args p) = _; simp [ListK.allK_eq, Stmt.uses]
  | .dispatch x _ args rets => by
    show (p x && (ListK.allK args p && ListK.allK rets p)) = _; simp [ListK.allK_eq, Stmt.uses]
  | .ret vs => by show ListK.allK vs p = _; simp [ListK.allK_eq, Stmt.uses]

theorem usesAllLR_eq (p : V → Bool) : ∀ ss : List Stmt, usesAllLR p ss = (Stmt.usesList ss).all p
  | [] => rfl
  | s :: ss => by
    show (usesAllR p s && usesAllLR p ss) = _
    rw [usesAllR_eq p s, usesAllLR_eq p ss]; simp [Stmt.usesList]

theorem usesAllAR_eq (p : V → Bool) : ∀ bs : List (List Stmt), usesAllAR p bs = (Stmt.usesArms bs).all p
  | [] => rfl
  | b :: bs => by
    show (usesAllLR p b && usesAllAR p bs) = _
    rw [usesAllLR_eq p b, usesAllAR_eq p bs]; simp [Stmt.usesArms]
end

/-- Each arm's values apart from its target. -/
noncomputable def chainArms (loc : CLoc) (F own : ℕ) : List (List Stmt) → List ℕ → Bool
  | [], [] => true
  | a :: as, t :: ts => usesAllLR (avoidAV loc F own t) a && chainArms loc F own as ts
  | _, _ => false

/-- Top-level statement `s`'s values: apart from every target (`F`), or, the chained `match` of a
chain, its selector apart from every target and each arm's values apart from its target. -/
noncomputable def chainStmt (chs : List Chain) (loc : CLoc) (F s : ℕ) (st : Stmt) : Bool :=
  match chs.find? (fun ch ↦ Nat.beq ch.1 s) with
  | none => usesAllR (avoidV loc F) st
  | some ch => match st with
    | .match_ x arms => decide (x = V.n ch.2.1) && avoidL loc F [x] &&
        chainArms loc F (bitsOf ch.2.2.1) arms ch.2.2.1
    | _ => false

/-- The statements from `s` on. -/
noncomputable def chainStmts (chs : List Chain) (loc : CLoc) (F : ℕ) : ℕ → List Stmt → Bool
  | _, [] => true
  | s, st :: ss => chainStmt chs loc F s st && chainStmts chs loc F (s + 1) ss

/-- The fixed, temporaries', runs', call sites' and `match` targets' cells of a function. -/
noncomputable def fixedBitsD (P : Plumb) : ℕ :=
  bitsOf (P.stat.map Prod.fst ++ P.tmps.map Prod.snd ++ P.runs.map Prod.snd ++ siteCells P ++ P.arms.map (·.2.1))

/-- **The chains' static check of a function**, of completeness data `P` and core IR `cf`, against
the jump table `jt`. -/
noncomputable def chainFnD (jt : Trie ℕ) (P : Plumb) (cf : Core.Fn) : Bool :=
  chainsPw P.chains &&
  P.chains.all fun ch ↦
    ch.2.2.1.all (fun t ↦ !(fixedBitsD P).testBit t) && Nat.ble ch.2.2.1.length 65536 &&
    match cf.body[ch.1]?, cf.body[ch.1 + 1]? with
    | some (.match_ x arms), some (.match_ y arms') =>
      decide (x = V.n ch.2.1) && decide (y = V.n ch.2.2.2.1) && Nat.beq arms.length ch.2.2.1.length &&
        (List.range arms'.length).all fun e ↦ (jt.get (ch.2.2.2.2 + e)).isSome
    | _, _ => false

/-- **The chains' check of window `i` of a function.** -/
noncomputable def chainWinD (P : Plumb) (cf : Core.Fn) (C : Cert) (i : ℕ) : Bool :=
  P.chains.isEmpty ||
  ((listElementOrDefault C.cells i []).all (fun c ↦ Nat.blt c 65536) &&
    natSeq (bitsOf (P.chains.flatMap (·.2.2.1))) fun F ↦ (clocW C i).seq fun loc ↦
      (bif Nat.beq i 0 then avoidL loc F cf.params else true) &&
      chainStmts P.chains loc F (C.cutAt i).start (C.stmtsAt cf i))

/-- **The chains' checks of a function.** -/
def ChainOkD (jt : Trie ℕ) (P : Plumb) (cf : Core.Fn) (C : Cert) : Prop :=
  chainFnD jt P cf = true ∧ ∀ i ≤ C.cuts.length, chainWinD P cf C i = true

end
end LeanVM.Guest.B2C
