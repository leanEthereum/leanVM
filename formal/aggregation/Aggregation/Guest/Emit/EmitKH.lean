/-
  Aggregation.Guest.Emit.EmitKH

  The kernel walk of the emitter with a companion state threaded alongside, for checks that ride
  the emitter's run (completeness): the emitter's state unchanged (`walkLH_fst`).
-/

module

public import Aggregation.Guest.Emit.EmitK

/-!
# A companion to the kernel walk

`walkLH H` walks a function's body as `walkL` does, threading a companion `c : C` next to the
emitter's state, updated by the hooks `H` (`Hooks`): after each statement that does not branch
(`stmt`, with the state before it, forced, and after it), at an `ite`'s header, between its blocks
and at its join, at a `match`'s header, each arm's entry and exit and its end, and at each block's
end. The hooks see states, never change them: the emitter's state of `walkLH H` is `walkL`'s
(`walkLH_fst`), so a check of the final companion adds to `emitOkK` without a second walk
(`emitOkKH_spec`).

`sIteH`, `sMatchH`, `aConsH` are `sIte`, `sMatch`, `aCons` (the emitter's `emitS` at `.ite`,
`.match_` and `emitArms`' step) with the blocks' walks on pairs and the hooks called.

For the kernel, a hook should force the fields it builds (the recursors of `nseqK`, `bseqK`,
`lseqK`; `force`, called before each statement) and read the states' fields directly.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-- **The hooks of a companion `C`.** -/
structure Hooks (C : Type) where
  /-- After a statement other than `ite` and `match_`: the statement, the state before it and after. -/
  stmt : Core.Stmt → St → St → C → C
  /-- An `ite` on `cv`: the companion entering its zero block, from the state before the `ite` and
  the state at the end of its header (before `open1`). -/
  iteIn : Core.V → St → St → C → C
  /-- The companion entering the nonzero block: the zero block's end `sA`, the state `sA'` past the
  jump to the join, the header's companion and the zero block's. -/
  iteElse : St → St → C → C → C
  /-- An `ite` with an empty nonzero block, at its join: `sA`, the header's companion, the zero block's. -/
  iteEnd1 : St → C → C → C
  /-- An `ite` at its join: `sA`, `sA'`, the header's companion, the zero block's, the nonzero block's. -/
  iteEnd : St → St → C → C → C → C
  /-- A `match_` on `x`: the arms' header companion, from the state before and at the header's end. -/
  matchIn : Core.V → St → St → C → C
  /-- An arm's entry companion: the header's, the running one. -/
  armIn : C → C → C
  /-- Past an arm: its end `sA`, the state `sJ` past its closing jump, the header's companion, the
  running one, the arm's. -/
  armOut : St → St → C → C → C → C
  /-- A `match_`'s companion: the one before it, the arms' running one at their end. -/
  matchOut : C → C → C
  /-- A block's end: the state there. -/
  nil : St → C → C
  /-- The companion evaluated (the identity), before each statement. -/
  force : C → C

variable {C : Type} (H : Hooks C)

section Stmts

set_option linter.unusedVariables false

/-- `sIte` with its blocks walked on pairs, the hooks called. -/
noncomputable def sIteH (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (cv : Core.V) (z n : List Core.Stmt)
    (rz rn : St × C → St × C) (p : St × C) : St × C :=
      match pop p.1 with
      | (s, st0) =>
        match s.cells, s.tgts, plumbsS X s.pre st0 with
        | bd :: fp :: cs, tB :: ts, st1 =>
          match put (.jump (cl cv) bd fp)
              (put (.set bd (.pc tB)) (need (fpOk X st1.sc fp) 30 st1)) with
          | st2 =>
            match rz (open1 st2, H.iteIn cv p.1 st2 p.2) with
            | qA =>
            match nest st2 qA.1 with
            | sA =>
            bif n.isEmpty then
                (join2 st1.sc st2 (need (Nat.beq sA.pc tB) 31 sA), H.iteEnd1 sA (H.iteIn cv p.1 st2 p.2) qA.2)
            else match cs, ts with
            | ed :: one :: _, tJ :: _ =>
                match put (.jump one ed fp) (put (.set ed (.pc tJ)) (need (holds st1.sc one 1) 35 sA)) with
                | sA' =>
                  match fork st1.sc st2 (need (Nat.beq sA'.pc tB) 31 sA') with
                  | sF =>
                  match rn (open1 sF, H.iteElse sA sA' (H.iteIn cv p.1 st2 p.2) qA.2) with
                  | qB =>
                  match nest sF qB.1 with
                  | sB => (join2 st1.sc sA' (need (Nat.beq sB.pc tJ) 32 sB),
                      H.iteEnd sA sA' (H.iteIn cv p.1 st2 p.2) qA.2 qB.2)
            | _, _ => (push (.fail 33) sA, qA.2)
        | _, _, st1 => (push (.fail 34) st1, p.2)

/-- `sMatch` with its arms walked on pairs, the hooks called. -/
noncomputable def sMatchH (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (x : Core.V) (arms : List (List Core.Stmt))
    (ra : ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → C → ℕ → St × C → St × C) (p : St × C) : St × C :=
      match pop p.1 with
      | (s, st0) =>
        match plumbsS X s.pre st0 with
        | st1 =>
          match matchHead X cl x arms s st1 with
          | some (jn, fp, one, tJ, st2) =>
            match Nat.beq (Nat.land s.form 1) 1, s.chain with
            | false, _ =>
              match ra s.tbl jn one fp [] st1.sc st2 (H.matchIn x p.1 st2 p.2) 0
                  (st2, H.matchIn x p.1 st2 p.2) with
              | qE => (need (Nat.beq qE.1.pc tJ) 41 { qE.1 with sc := st1.sc }, H.matchOut p.2 qE.2)
            | true, nx@(_ :: xn :: nf :: _) =>
              match ra s.tbl jn one fp nx st1.sc st2 (H.matchIn x p.1 st2 p.2) 0
                  (st2, H.matchIn x p.1 st2 p.2) with
              | qE => ({ qE.1 with sc := st1.sc, chain := [jn, fp, one, tJ, xn, nf] }, H.matchOut p.2 qE.2)
            | true, _ => (push (.fail 44) st2, p.2)
          | none => (push (.fail 42) st1, p.2)

/-- `aCons` with the arm and the next arms walked on pairs, the hooks called. -/
noncomputable def aConsH (X : Ctx) (cl : Core.V → ℕ) (fs np first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope)
    (ent : St) (c0 : C) (j : ℕ) (a : List Core.Stmt) (as : List (List Core.Stmt)) (ra : St × C → St × C)
    (ras : ℕ → St × C → St × C) (p : St × C) : St × C :=
      match { fork sc0 ent p.1 with tbl := (Nat.add first j, .pc p.1.pc) :: p.1.tbl } with
      | sF =>
      match ra (open1 sF, H.armIn c0 p.2) with
      | qA =>
      match nest sF qA.1 with
      | sA =>
        match (match nx, as.isEmpty with
            | en2 :: xn :: nf :: _, _ => put (.jump one en2 fpc) (put (.slot xn nf en2) sA)
            | _, true => sA
            | _, false => put (.jump one jn fpc) sA) with
        | sJ =>
          bif as.isEmpty then (sJ, H.armOut sA sJ c0 p.2 qA.2) else
            match ras (Nat.succ j) (sJ, H.armOut sA sJ c0 p.2 qA.2) with
            | qR => ({ qR.1 with may := Nat.lor sJ.may qR.1.may, must := Nat.land sJ.must qR.1.must }, qR.2)

end Stmts

/-- A statement that does not branch, on pairs. -/
noncomputable def liftH (s : Core.Stmt) (f : St → St) (p : St × C) : St × C :=
  (f p.1, H.stmt s p.1 (f p.1) p.2)

/-- The walk's minor premises on pairs. -/
noncomputable def walkLH (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) : List Core.Stmt → St × C → St × C :=
  Core.Stmt.rec_1 (motive_1 := fun _ ↦ St × C → St × C) (motive_2 := fun _ ↦ St × C → St × C)
    (motive_3 := fun _ ↦ ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → C → ℕ → St × C → St × C)
    (fun a ↦ liftH H (.atom a) (sAtom X cl fs np a)) (fun c z n rz rn ↦ sIteH H X cl fs np c z n rz rn)
    (fun x arms ra ↦ sMatchH H X cl fs np x arms ra)
    (fun f args rets ↦ liftH H (.call f args rets) (sCall X cl fs np f args rets))
    (fun c f args ↦ liftH H (.callIf c f args) (sCallIf X cl fs np c f args))
    (fun x fs' args rets ↦ liftH H (.dispatch x fs' args rets) (sDispatch X cl fs np x fs' args rets))
    (fun vs ↦ liftH H (.ret vs) (sRet X cl fs np vs)) (fun p ↦ (lNil p.1, H.nil p.1 p.2))
    (fun s _ rs rss p ↦ rss (rs (chainOk s (forceS p.1), H.force p.2)))
    (fun _ _ _ _ _ _ _ _ _ p ↦ p)
    (fun a as ra ras first jn one fpc nx sc0 ent c0 j ↦
      aConsH H X cl fs np first jn one fpc nx sc0 ent c0 j a as ra (ras first jn one fpc nx sc0 ent c0))

/-- A statement's walk on pairs. -/
noncomputable def walkSH (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) : Core.Stmt → St × C → St × C :=
  Core.Stmt.rec (motive_1 := fun _ ↦ St × C → St × C) (motive_2 := fun _ ↦ St × C → St × C)
    (motive_3 := fun _ ↦ ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → C → ℕ → St × C → St × C)
    (fun a ↦ liftH H (.atom a) (sAtom X cl fs np a)) (fun c z n rz rn ↦ sIteH H X cl fs np c z n rz rn)
    (fun x arms ra ↦ sMatchH H X cl fs np x arms ra)
    (fun f args rets ↦ liftH H (.call f args rets) (sCall X cl fs np f args rets))
    (fun c f args ↦ liftH H (.callIf c f args) (sCallIf X cl fs np c f args))
    (fun x fs' args rets ↦ liftH H (.dispatch x fs' args rets) (sDispatch X cl fs np x fs' args rets))
    (fun vs ↦ liftH H (.ret vs) (sRet X cl fs np vs)) (fun p ↦ (lNil p.1, H.nil p.1 p.2))
    (fun s _ rs rss p ↦ rss (rs (chainOk s (forceS p.1), H.force p.2)))
    (fun _ _ _ _ _ _ _ _ _ p ↦ p)
    (fun a as ra ras first jn one fpc nx sc0 ent c0 j ↦
      aConsH H X cl fs np first jn one fpc nx sc0 ent c0 j a as ra (ras first jn one fpc nx sc0 ent c0))

/-- A `match_`'s arms' walk on pairs. -/
noncomputable def walkAH (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) :
    List (List Core.Stmt) → ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → C → ℕ → St × C → St × C :=
  Core.Stmt.rec_2 (motive_1 := fun _ ↦ St × C → St × C) (motive_2 := fun _ ↦ St × C → St × C)
    (motive_3 := fun _ ↦ ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → C → ℕ → St × C → St × C)
    (fun a ↦ liftH H (.atom a) (sAtom X cl fs np a)) (fun c z n rz rn ↦ sIteH H X cl fs np c z n rz rn)
    (fun x arms ra ↦ sMatchH H X cl fs np x arms ra)
    (fun f args rets ↦ liftH H (.call f args rets) (sCall X cl fs np f args rets))
    (fun c f args ↦ liftH H (.callIf c f args) (sCallIf X cl fs np c f args))
    (fun x fs' args rets ↦ liftH H (.dispatch x fs' args rets) (sDispatch X cl fs np x fs' args rets))
    (fun vs ↦ liftH H (.ret vs) (sRet X cl fs np vs)) (fun p ↦ (lNil p.1, H.nil p.1 p.2))
    (fun s _ rs rss p ↦ rss (rs (chainOk s (forceS p.1), H.force p.2)))
    (fun _ _ _ _ _ _ _ _ _ p ↦ p)
    (fun a as ra ras first jn one fpc nx sc0 ent c0 j ↦
      aConsH H X cl fs np first jn one fpc nx sc0 ent c0 j a as ra (ras first jn one fpc nx sc0 ent c0))

/-! ## The emitter's state is `walkL`'s -/

section Fst

variable (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ)

theorem sIteH_fst (cv : Core.V) (z n : List Core.Stmt) (rzH rnH : St × C → St × C) (rz rn : St → St)
    (hz : ∀ q, (rzH q).1 = rz q.1) (hn : ∀ q, (rnH q).1 = rn q.1) (p : St × C) :
    (sIteH H X cl fs np cv z n rzH rnH p).1 = sIte X cl fs np cv z n rz rn p.1 := by
  unfold sIteH sIte
  rcases pop p.1 with ⟨s, st0⟩
  dsimp only
  rcases hcs : s.cells with _ | ⟨bd, _ | ⟨fp, cs⟩⟩ <;> rcases hts : s.tgts with _ | ⟨tB, ts⟩ <;> dsimp only
  rw [hz]
  dsimp only
  cases n with
  | nil => rfl
  | cons a l =>
    dsimp only [List.isEmpty_cons, Bool.cond_false]
    rcases cs with _ | ⟨ed, _ | ⟨one, cs⟩⟩ <;> rcases ts with _ | ⟨tJ, ts⟩ <;> dsimp only
    rw [hn]

theorem sMatchH_fst (x : Core.V) (arms : List (List Core.Stmt))
    (raH : ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → C → ℕ → St × C → St × C)
    (ra : ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → ℕ → St → St)
    (ha : ∀ first jn one fpc nx sc0 ent c0 j q, (raH first jn one fpc nx sc0 ent c0 j q).1 =
      ra first jn one fpc nx sc0 ent j q.1) (p : St × C) :
    (sMatchH H X cl fs np x arms raH p).1 = sMatch X cl fs np x arms ra p.1 := by
  unfold sMatchH sMatch
  rcases pop p.1 with ⟨s, st0⟩
  dsimp only
  rcases matchHead X cl x arms s (plumbsS X s.pre st0) with _ | ⟨jn, fp, one, tJ, st2⟩
  · rfl
  · dsimp only
    cases Nat.beq (Nat.land s.form 1) 1 with
    | false => dsimp only; rw [ha]
    | true =>
      rcases s.chain with _ | ⟨a0, _ | ⟨xn, _ | ⟨nf, nx⟩⟩⟩ <;> dsimp only
      rw [ha]

theorem aConsH_fst (first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope) (ent : St) (c0 : C) (j : ℕ)
    (a : List Core.Stmt) (as : List (List Core.Stmt)) (raH : St × C → St × C) (rasH : ℕ → St × C → St × C)
    (ra : St → St) (ras : ℕ → St → St) (hr : ∀ q, (raH q).1 = ra q.1) (hs : ∀ j q, (rasH j q).1 = ras j q.1)
    (p : St × C) :
    (aConsH H X cl fs np first jn one fpc nx sc0 ent c0 j a as raH rasH p).1 =
      aCons X cl fs np first jn one fpc nx sc0 ent j a as ra ras p.1 := by
  simp only [aConsH, aCons, hr, hs]
  cases as.isEmpty <;> rfl

end Fst

mutual
theorem walkLH_fst (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) :
    ∀ (ss : List Core.Stmt) (p : St × C), (walkLH H X cl fs np ss p).1 = walkL X cl fs np ss p.1
  | [], p => rfl
  | s :: ss, p => by
      show (walkLH H X cl fs np ss (walkSH H X cl fs np s (chainOk s (forceS p.1), H.force p.2))).1 =
        walkL X cl fs np ss (walkS X cl fs np s (chainOk s (forceS p.1)))
      rw [walkLH_fst X cl fs np ss, walkSH_fst X cl fs np s]

theorem walkSH_fst (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) :
    ∀ (s : Core.Stmt) (p : St × C), (walkSH H X cl fs np s p).1 = walkS X cl fs np s p.1
  | .atom _, _ => rfl
  | .ite c z n, p => by
      show (sIteH H X cl fs np c z n (walkLH H X cl fs np z) (walkLH H X cl fs np n) p).1 =
        sIte X cl fs np c z n (walkL X cl fs np z) (walkL X cl fs np n) p.1
      exact sIteH_fst H X cl fs np c z n _ _ _ _ (walkLH_fst X cl fs np z) (walkLH_fst X cl fs np n) p
  | .match_ x arms, p => by
      show (sMatchH H X cl fs np x arms (walkAH H X cl fs np arms) p).1 =
        sMatch X cl fs np x arms (walkA X cl fs np arms) p.1
      exact sMatchH_fst H X cl fs np x arms _ _
        (fun first jn one fpc nx sc0 ent c0 j q ↦ walkAH_fst X cl fs np arms first jn one fpc nx sc0 ent c0 j q) p
  | .call _ _ _, _ => rfl
  | .callIf _ _ _, _ => rfl
  | .dispatch _ _ _ _, _ => rfl
  | .ret _, _ => rfl

theorem walkAH_fst (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) :
    ∀ (as : List (List Core.Stmt)) (first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope) (ent : St) (c0 : C) (j : ℕ)
      (p : St × C), (walkAH H X cl fs np as first jn one fpc nx sc0 ent c0 j p).1 =
        walkA X cl fs np as first jn one fpc nx sc0 ent j p.1
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | a :: as, first, jn, one, fpc, nx, sc0, ent, c0, j, p => by
      show (aConsH H X cl fs np first jn one fpc nx sc0 ent c0 j a as (walkLH H X cl fs np a)
          (walkAH H X cl fs np as first jn one fpc nx sc0 ent c0) p).1 =
        aCons X cl fs np first jn one fpc nx sc0 ent j a as (walkL X cl fs np a)
          (walkA X cl fs np as first jn one fpc nx sc0 ent) p.1
      exact aConsH_fst H X cl fs np first jn one fpc nx sc0 ent c0 j a as _ _ _ _ (walkLH_fst X cl fs np a)
        (fun j q ↦ walkAH_fst X cl fs np as first jn one fpc nx sc0 ent c0 j q) p
end

/-! ## The check with a companion -/

/-- `runK` with a companion from `c0`. -/
noncomputable def runKH (X : Ctx) (cf : Core.Fn) (A : Choices) (c0 : C) : St × C :=
  walkLH H X (cellOf (mkT indexDepth A.locs)) A.fs cf.params.length cf.body
    (init cf.params.length X.main A.fp0 A.sites, c0)

theorem runKH_fst (X : Ctx) (cf : Core.Fn) (A : Choices) (c0 : C) : (runKH H X cf A c0).1 = runK X cf A :=
  walkLH_fst H _ _ _ _ _ _

/-- **`emitOkK` with a companion's final check** `fin`, from one run. -/
noncomputable def emitOkKH (X : Ctx) (jt : Trie ℕ) (cf : Core.Fn) (A : Choices) (code : List OffsetInstruction)
    (fresh : Bool) (c0 : C) (fin : St → C → Bool) : Bool :=
  Nat.blt A.locs.length 1048576 &&
    (fun q : St × C ↦ finalOk X jt code fresh q.1 && fin q.1 q.2) (runKH H X cf A c0)

theorem emitOkKH_spec {X : Ctx} {jt : Trie ℕ} {cf : Core.Fn} {A : Choices} {code : List OffsetInstruction}
    {fresh : Bool} {c0 : C} {fin : St → C → Bool} (h : emitOkKH H X jt cf A code fresh c0 fin = true) :
    emitOkK X jt cf A code fresh = true ∧ fin (runK X cf A) (runKH H X cf A c0).2 = true := by
  simp only [emitOkKH, Bool.and_eq_true] at h
  obtain ⟨hn, h1, h2⟩ := h
  rw [runKH_fst] at h1 h2
  exact ⟨by simp only [emitOkK, Bool.and_eq_true]; exact ⟨hn, h1⟩, h2⟩

end
end LeanVM.Guest.Emit
