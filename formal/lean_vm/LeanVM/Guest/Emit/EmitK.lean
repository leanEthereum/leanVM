/-
  LeanVM.Guest.Emit.EmitK

  The emitter's check as the kernel evaluates it in linear time: the same walk with the state's
  fields evaluated at each statement, equal to `emitOk`, `tablesOk` and `freshOk`.
-/

module

public import LeanVM.Guest.Emit.Check

/-!
# The kernel's form of the emitter's check

The kernel evaluates by substitution and caches the head normal form of a term it was asked
about, not of the terms it passed on the way. `{ st with pc := … }` rebuilds the state with each
field it keeps as a projection of the previous state, so a field the walk reads often and writes
rarely (`St.chain` and `St.tail`, read by `chainOk` at every statement; `St.fas`; the scope's `fp`,
`loads` and `fa`) becomes a chain of projections as long as the walk, which every read walks
again: `emitOk` costs time quadratic in the function's statements.

`emitLK`, `emitSK`, `emitArmsK` are `emitL`, `emitS`, `emitArms` with the state's fields evaluated
before each statement (`forceS`), each by its recursor, so that every read finds a value at most
one statement old. They equal the emitter's (`emitLK_eq`), so `emitOkK`, which the packs decide,
gives `emitOk`, `tablesOk` and `freshOk` (`emitOkK_spec`), from one run of the walk.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-! ## Evaluating the state -/

section Seq

variable {α β : Type}

/-- `k n`, `n` evaluated first (a literal's predecessor is a literal, its successor one step). -/
def nseqK (n : ℕ) (k : ℕ → β) : β := Nat.rec (motive := fun _ ↦ β) (k 0) (fun m _ ↦ k (Nat.succ m)) n

/-- `k b`, `b` evaluated first. -/
def bseqK (b : Bool) (k : Bool → β) : β := Bool.rec (k false) (k true) b

/-- `k l`, `l`'s head evaluated first. -/
def lseqK (l : List α) (k : List α → β) : β := List.casesOn (motive := fun _ ↦ β) l (k []) fun a as ↦ k (a :: as)

/-- `k t`, `t`'s root evaluated first. -/
def tseqK (t : Trie α) (k : Trie α → β) : β :=
  Trie.casesOn (motive := fun _ ↦ β) t (k .nil) fun v l r ↦ k (.node v l r)

theorem nseqK_eq (n : ℕ) (k : ℕ → β) : nseqK n k = k n := by cases n <;> rfl
theorem bseqK_eq (b : Bool) (k : Bool → β) : bseqK b k = k b := by cases b <;> rfl
theorem lseqK_eq (l : List α) (k : List α → β) : lseqK l k = k l := by cases l <;> rfl
theorem tseqK_eq (t : Trie α) (k : Trie α → β) : tseqK t k = k t := by cases t <;> rfl

end Seq

/-- **The state, every field evaluated**: rebuilt from values, so that no field is a projection
of an earlier state. -/
def forceS (st : St) : St :=
  St.casesOn (motive := fun _ ↦ St) st fun pc out sites sc tbl may must bad chain tail fas fasOut ↦
  Scope.casesOn (motive := fun _ ↦ St) sc fun fp avail loads fa ↦
  nseqK pc fun pc ↦ lseqK out fun out ↦ lseqK sites fun sites ↦
  nseqK fp fun fp ↦ tseqK avail fun avail ↦ tseqK loads fun loads ↦ tseqK fa fun fa ↦
  lseqK tbl fun tbl ↦ nseqK may fun may ↦ nseqK must fun must ↦ nseqK bad fun bad ↦
  lseqK chain fun chain ↦ bseqK tail fun tail ↦ lseqK fas fun fas ↦ lseqK fasOut fun fasOut ↦
  ⟨pc, out, sites, ⟨fp, avail, loads, fa⟩, tbl, may, must, bad, chain, tail, fas, fasOut⟩

theorem forceS_eq (st : St) : forceS st = st := by
  obtain ⟨pc, out, sites, ⟨fp, avail, loads, fa⟩, tbl, may, must, bad, chain, tail, fas, fasOut⟩ := st
  simp only [forceS, nseqK_eq, bseqK_eq, lseqK_eq, tseqK_eq]

/-! ## The walk -/

mutual
/-- `emitL`, the state forced at each statement. -/
noncomputable def emitLK (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) : List Core.Stmt → St → St
  | [], st => need (fasOk st st.fas) 48 (need (st.chain.isEmpty && !st.tail) 45 st)
  | s :: ss, st => emitLK X loc fs np ss (emitSK X loc fs np s (chainOk s (forceS st)))


/-- `emitS` over `emitLK`. -/
noncomputable def emitSK (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) : Core.Stmt → St → St
  | .atom a, st =>
      match pop st with
      | (s, st0) => emitAtom X loc s a (plumbs X s.pre st0)
  | .ite c z n, st =>
      match pop st with
      | (s, st0) =>
        match s.cells, s.tgts, plumbs X s.pre st0 with
        | bd :: fp :: cs, tB :: ts, st1 =>
          match put (.jump (cellOf loc c) bd fp)
              (put (.set bd (.pc tB)) (need (fpOk X st1.sc fp) 30 st1)) with
          | st2 =>
            match nest st2 (emitLK X loc fs np z (open1 st2)), n.isEmpty, cs, ts with
            | sA, true, _, _ => join2 st1.sc st2 (need (Nat.beq sA.pc tB) 31 sA)
            | sA, false, ed :: one :: _, tJ :: _ =>
                match put (.jump one ed fp) (put (.set ed (.pc tJ)) (need (holds st1.sc one 1) 35 sA)) with
                | sA' =>
                  match fork st1.sc st2 (need (Nat.beq sA'.pc tB) 31 sA') with
                  | sF =>
                  match nest sF (emitLK X loc fs np n (open1 sF)) with
                  | sB => join2 st1.sc sA' (need (Nat.beq sB.pc tJ) 32 sB)
            | sA, _, _, _ => push (.fail 33) sA
        | _, _, st1 => push (.fail 34) st1
  | .match_ x arms, st =>
      match pop st with
      | (s, st0) =>
        match plumbs X s.pre st0 with
        | st1 =>
          match (bif Nat.beq (Nat.land s.form 2) 2 then
              (match st1.chain with
                | [jn, fp, one, tJ, xc, nf] =>
                    some (jn, fp, one, tJ,
                      need (selOk X st1.sc xc arms.length s.sel) 46 (need s.pre.isEmpty 47
                        (need (Nat.beq (cellOf loc x) xc && Nat.beq s.tbl nf) 43 { st1 with chain := [] })))
                | _ => none)
            else
              (match s.cells, s.tgts with
                | jn :: en :: fp :: one :: _, tJ :: _ =>
                    some (jn, fp, one, tJ, put (.jump one en fp) (put (.slot (cellOf loc x) s.tbl en)
                      (put (.set jn (.pc tJ))
                        (need (selOk X st1.sc (cellOf loc x) arms.length s.sel) 46
                          (need (fpOk X st1.sc fp && holds st1.sc one 1 && st1.chain.isEmpty) 40 st1)))))
                | _, _ => none)) with
          | some (jn, fp, one, tJ, st2) =>
            match Nat.beq (Nat.land s.form 1) 1, s.chain with
            | false, _ =>
              match emitArmsK X loc fs np s.tbl jn one fp [] st1.sc st2 0 arms st2 with
              | sE => need (Nat.beq sE.pc tJ) 41 { sE with sc := st1.sc }
            | true, nx@(_ :: xn :: nf :: _) =>
              match emitArmsK X loc fs np s.tbl jn one fp nx st1.sc st2 0 arms st2 with
              | sE => { sE with sc := st1.sc, chain := [jn, fp, one, tJ, xn, nf] }
            | true, _ => push (.fail 44) st2
          | none => push (.fail 42) st1
  | .call f args rets, st =>
      match pop st with
      | (s, st0) =>
        match s.cells, plumbs X s.pre st0 with
        | nfp :: en :: one :: _, st1 =>
            emitCall (Nat.land s.form 1) f nfp en one (cellsOf loc args) (cellsOf loc rets)
              (need (holds st1.sc one 1) 52 st1)
        | _, st1 => push (.fail 50) st1
  | .callIf c f args, st =>
      match pop st with
      | (s, st0) =>
        match Nat.beq (Nat.land s.form 4) 4, s.cells, plumbs X s.pre st0 with
        | true, nfp :: en :: _, st1 =>
            bif Nat.beq (Nat.land s.form 2) 2 then
              { emitCall s.form f nfp en (cellOf loc c) (cellsOf loc args) [] (need (!X.main) 62 st1) with
                tail := true }
            else emitCall s.form f nfp en (cellOf loc c) (cellsOf loc args) [] st1
        | false, scale :: nfp :: en :: fpc :: _, st1 =>
            { emitTail X fs f s.mid scale nfp en fpc (cellOf loc c) (cellsOf loc args) (need (!X.main) 62 st1) with
              tail := true }
        | _, _, st1 => push (.fail 61) st1
  | .dispatch x fs' args rets, st =>
      match pop st with
      | (s, st0) =>
        match s.cells, s.tgts, plumbs X s.pre st0 with
        | nfp :: jn :: en :: one :: _, tJ :: _, st1 =>
            emitDispatch (cellOf loc x) fs' s.tbl nfp jn en one tJ (cellsOf loc args) (cellsOf loc rets)
              (need (selOk X st1.sc (cellOf loc x) fs'.length s.sel) 73 st1)
        | _, _, st1 => push (.fail 72) st1
  | .ret vs, st =>
      match pop st with
      | (s, st0) =>
        match X.main, s.cells,
            (match plumbs X s.pre st0 with | st' => need (fasOk st' (st'.fas ++ st'.fasOut)) 49 st') with
        | true, d :: one :: _, st1 =>
            put (.jump one d one) (put (.set d .halt) (need (holds st1.sc one 1) 80 st1))
        | true, _, st1 => push (.fail 81) st1
        | false, _, st1 =>
            match plumbs X s.mid (retCopies (cell0 s) (Nat.add 2 np) (cellsOf loc vs) st1) with
            | st2 => put (.jump (cell0 s) 0 1) (need (holds st2.sc (cell0 s) 1) 82 st2)

/-- `emitArms` over `emitLK`. -/
noncomputable def emitArmsK (X : Ctx) (loc : Trie ℕ) (fs np first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope)
    (ent : St) : ℕ → List (List Core.Stmt) → St → St
  | _, [], st => st
  | j, a :: as, st =>
      match { fork sc0 ent st with tbl := (Nat.add first j, .pc st.pc) :: st.tbl } with
      | sF =>
      match nest sF (emitLK X loc fs np a (open1 sF)) with
      | sA =>
        match (match nx, as.isEmpty with
            | en2 :: xn :: nf :: _, _ => put (.jump one en2 fpc) (put (.slot xn nf en2) sA)
            | _, true => sA
            | _, false => put (.jump one jn fpc) sA) with
        | sJ =>
          bif as.isEmpty then sJ else
            match emitArmsK X loc fs np first jn one fpc nx sc0 ent (Nat.succ j) as sJ with
            | sR => { sR with may := Nat.lor sJ.may sR.may, must := Nat.land sJ.must sR.must }
end


mutual
theorem emitLK_eq (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (ss : List Core.Stmt) (st : St), emitLK X loc fs np ss st = emitL X loc fs np ss st
  | [], st => by simp only [emitLK, emitL]
  | s :: ss, st => by
      simp only [emitLK, emitL, forceS_eq, emitSK_eq X loc fs np s, emitLK_eq X loc fs np ss]

theorem emitSK_eq (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (s : Core.Stmt) (st : St), emitSK X loc fs np s st = emitS X loc fs np s st
  | .atom a, st => by simp only [emitSK, emitS]
  | .ite c z n, st => by simp only [emitSK, emitS, emitLK_eq X loc fs np z, emitLK_eq X loc fs np n]; rfl
  | .match_ x arms, st => by
      simp only [emitSK, emitS, emitArmsK_eq X loc fs np _ _ _ _ _ _ _ _ arms]; rfl
  | .call f args rets, st => by simp only [emitSK, emitS]; rfl
  | .callIf c f args, st => by simp only [emitSK, emitS]; rfl
  | .dispatch x fs' args rets, st => by simp only [emitSK, emitS]; rfl
  | .ret vs, st => by simp only [emitSK, emitS]; rfl

theorem emitArmsK_eq (X : Ctx) (loc : Trie ℕ) (fs np first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope)
    (ent : St) : ∀ (j : ℕ) (as : List (List Core.Stmt)) (st : St),
      emitArmsK X loc fs np first jn one fpc nx sc0 ent j as st = emitArms X loc fs np first jn one fpc nx sc0 ent j as st
  | _, [], st => by simp only [emitArmsK, emitArms]
  | j, a :: as, st => by
      simp only [emitArmsK, emitArms, emitLK_eq X loc fs np a,
        emitArmsK_eq X loc fs np first jn one fpc nx sc0 ent (Nat.succ j) as]; rfl
end

/-! ## The check -/

/-- `run`, the state forced at each statement. -/
noncomputable def runK (X : Ctx) (cf : Core.Fn) (A : Choices) : St :=
  emitLK X (locTrieFrom A.locs 0 .nil) A.fs cf.params.length cf.body (init cf.params.length X.main A.fp0 A.sites)

theorem runK_eq (X : Ctx) (cf : Core.Fn) (A : Choices) : runK X cf A = run X cf A := by
  simp only [runK, run, emitLK_eq]

/-- The jump-table obligations `tbl` hold in the program's table `jt` (`tablesOk`'s test). -/
noncomputable def tblOk (X : Ctx) (jt : Trie ℕ) (tbl : List (ℕ × Imm)) : Bool :=
  tbl.all fun p ↦ match slotTgt X p.2 with
    | some pc => getF jt (Nat.add X.tblBase p.1) == some pc
    | none => false

/-- The checks of a final state: the code is its output, its table obligations hold, and, with
`fresh`, it met no freshness violation. -/
noncomputable def finalOk (X : Ctx) (jt : Trie ℕ) (code : List OffsetInstruction) (fresh : Bool) (st : St) : Bool :=
  lockstep X code st.out.reverse && tblOk X jt st.tbl && (!fresh || Nat.beq st.bad 0)

/-- **The emitter's check, for the kernel**: one run of the walk, its final state checked. -/
noncomputable def emitOkK (X : Ctx) (jt : Trie ℕ) (cf : Core.Fn) (A : Choices) (code : List OffsetInstruction)
    (fresh : Bool) : Bool :=
  finalOk X jt code fresh (runK X cf A)

theorem emitOkK_spec {X : Ctx} {jt : Trie ℕ} {cf : Core.Fn} {A : Choices} {code : List OffsetInstruction}
    {fresh : Bool} (h : emitOkK X jt cf A code fresh = true) :
    (emitOk X cf A code && tablesOk X jt cf A) = true ∧ (fresh = true → freshOk X cf A = true) := by
  simp only [emitOkK, finalOk, runK_eq, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, fun hf ↦ ?_⟩
  · simp only [emitOk, emit, tablesOk, Bool.and_eq_true]
    exact ⟨h1, h2⟩
  · subst hf
    simpa [freshOk] using h3

end
end LeanVM.Guest.Emit
