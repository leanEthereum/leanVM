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

`walkL` is `emitL` with the state's fields evaluated before each statement (`forceS`), each by its
recursor, so that every read finds a value at most one statement old. It walks the body with
`Core.Stmt.rec` itself rather than through the structural recursion's `brecOn`, whose every step
substitutes into the whole mutual body: each statement kind is its own function (`sAtom`, `sIte`,
…, `aCons`, `lNil`, the cases of `emitS`, `emitArms` and `emitL` copied as they are, their
recursive calls the walks they are given), so a step substitutes into one small minor premise.
`walkL` equals `emitL` (`walkL_eq`), so `emitOkK`, which the packs decide, gives `emitOk`,
`tablesOk` and `freshOk` (`emitOkK_spec`), from one run of the walk.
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

/-! ## The statements -/

section Stmts

set_option linter.unusedVariables false

/-- `emitS` at `.ite`, its blocks walked by `rz` and `rn`. -/
noncomputable def sIte (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (c : Core.V) (z n : List Core.Stmt) (rz rn : St → St) (st : St) : St :=
      match pop st with
      | (s, st0) =>
        match s.cells, s.tgts, plumbsS X s.pre st0 with
        | bd :: fp :: cs, tB :: ts, st1 =>
          match put (.jump (cellOf loc c) bd fp)
              (put (.set bd (.pc tB)) (need (fpOk X st1.sc fp) 30 st1)) with
          | st2 =>
            match nest st2 (rz (open1 st2)), n.isEmpty, cs, ts with
            | sA, true, _, _ => join2 st1.sc st2 (need (Nat.beq sA.pc tB) 31 sA)
            | sA, false, ed :: one :: _, tJ :: _ =>
                match put (.jump one ed fp) (put (.set ed (.pc tJ)) (need (holds st1.sc one 1) 35 sA)) with
                | sA' =>
                  match fork st1.sc st2 (need (Nat.beq sA'.pc tB) 31 sA') with
                  | sF =>
                  match nest sF (rn (open1 sF)) with
                  | sB => join2 st1.sc sA' (need (Nat.beq sB.pc tJ) 32 sB)
            | sA, _, _, _ => push (.fail 33) sA
        | _, _, st1 => push (.fail 34) st1

/-- `emitS` at `.match_`, its arms walked by `ra`. -/
noncomputable def sMatch (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (x : Core.V) (arms : List (List Core.Stmt))
    (ra : ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → ℕ → St → St) (st : St) : St :=
      match pop st with
      | (s, st0) =>
        match plumbsS X s.pre st0 with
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
              match ra s.tbl jn one fp [] st1.sc st2 0 st2 with
              | sE => need (Nat.beq sE.pc tJ) 41 { sE with sc := st1.sc }
            | true, nx@(_ :: xn :: nf :: _) =>
              match ra s.tbl jn one fp nx st1.sc st2 0 st2 with
              | sE => { sE with sc := st1.sc, chain := [jn, fp, one, tJ, xn, nf] }
            | true, _ => push (.fail 44) st2
          | none => push (.fail 42) st1

/-- `emitS` at `.call`. -/
noncomputable def sCall (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (f : String) (args rets : List Core.V) (st : St) : St :=
      match pop st with
      | (s, st0) =>
        match s.cells, plumbsS X s.pre st0 with
        | nfp :: en :: one :: _, st1 =>
            emitCall (Nat.land s.form 1) f nfp en one (cellsOf loc args) (cellsOf loc rets)
              (need (holds st1.sc one 1) 52 st1)
        | _, st1 => push (.fail 50) st1

/-- `emitS` at `.callIf`. -/
noncomputable def sCallIf (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (c : Core.V) (f : String) (args : List Core.V) (st : St) : St :=
      match pop st with
      | (s, st0) =>
        match Nat.beq (Nat.land s.form 4) 4, s.cells, plumbsS X s.pre st0 with
        | true, nfp :: en :: _, st1 =>
            bif Nat.beq (Nat.land s.form 2) 2 then
              { emitCall s.form f nfp en (cellOf loc c) (cellsOf loc args) [] (need (!X.main) 62 st1) with
                tail := true }
            else emitCall s.form f nfp en (cellOf loc c) (cellsOf loc args) [] st1
        | false, scale :: nfp :: en :: fpc :: _, st1 =>
            { emitTail X fs f s.mid scale nfp en fpc (cellOf loc c) (cellsOf loc args) (need (!X.main) 62 st1) with
              tail := true }
        | _, _, st1 => push (.fail 61) st1

/-- `emitS` at `.dispatch`. -/
noncomputable def sDispatch (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (x : Core.V) (fs' : List String) (args rets : List Core.V) (st : St) : St :=
      match pop st with
      | (s, st0) =>
        match s.cells, s.tgts, plumbsS X s.pre st0 with
        | nfp :: jn :: en :: one :: _, tJ :: _, st1 =>
            emitDispatch (cellOf loc x) fs' s.tbl nfp jn en one tJ (cellsOf loc args) (cellsOf loc rets)
              (need (selOk X st1.sc (cellOf loc x) fs'.length s.sel) 73 st1)
        | _, _, st1 => push (.fail 72) st1

/-- `emitS` at `.ret`. -/
noncomputable def sRet (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (vs : List Core.V) (st : St) : St :=
      match pop st with
      | (s, st0) =>
        match X.main, s.cells,
            (match plumbsS X s.pre st0 with | st' => need (fasOk st' (st'.fas ++ st'.fasOut)) 49 st') with
        | true, d :: one :: _, st1 =>
            put (.jump one d one) (put (.set d .halt) (need (holds st1.sc one 1) 80 st1))
        | true, _, st1 => push (.fail 81) st1
        | false, _, st1 =>
            match plumbs X s.mid (retCopies (cell0 s) (Nat.add 2 np) (cellsOf loc vs) st1) with
            | st2 => put (.jump (cell0 s) 0 1) (need (holds st2.sc (cell0 s) 1) 82 st2)

/-- `emitArms`'s step at arm `j`, the arm walked by `ra`, the next arms by `ras`. -/
noncomputable def aCons (X : Ctx) (loc : Trie ℕ) (fs np first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope)
    (ent : St) (j : ℕ) (a : List Core.Stmt) (as : List (List Core.Stmt)) (ra : St → St) (ras : ℕ → St → St)
    (st : St) : St :=
      match { fork sc0 ent st with tbl := (Nat.add first j, .pc st.pc) :: st.tbl } with
      | sF =>
      match nest sF (ra (open1 sF)) with
      | sA =>
        match (match nx, as.isEmpty with
            | en2 :: xn :: nf :: _, _ => put (.jump one en2 fpc) (put (.slot xn nf en2) sA)
            | _, true => sA
            | _, false => put (.jump one jn fpc) sA) with
        | sJ =>
          bif as.isEmpty then sJ else
            match ras (Nat.succ j) sJ with
            | sR => { sR with may := Nat.lor sJ.may sR.may, must := Nat.land sJ.must sR.must }

/-- `emitL` at a block's end. -/
noncomputable def lNil (st : St) : St :=
  need (fasOk st st.fas) 48 (need (st.chain.isEmpty && !st.tail) 45 st)

/-- `emitAtom` at `.const`. -/
noncomputable def atConst (X : Ctx) (loc : Trie ℕ) (s : Site) (d : Core.V) (x : E) (st : St) : St :=
      bif Nat.beq s.form 1 then need (availSet st.sc (cellOf loc d) (.lit (limbNat x 0) (limbNat x 1))) 10 st
      else setConst (cellOf loc d) (limbNat x 0) (limbNat x 1) st

/-- `emitAtom` at `.add`. -/
noncomputable def atAdd (X : Ctx) (loc : Trie ℕ) (s : Site) (d : Core.V) (a : Core.V) (b : Core.V) (st : St) : St :=
      bif Nat.beq s.form 1 then need (availXor st.sc (cellOf loc d) (cellOf loc a) (cellOf loc b)) 11 st
      else putArith (cellOf loc d) (.xor (cellOf loc a) (cellOf loc b) (cellOf loc d)) st

/-- `emitAtom` at `.mul`. -/
noncomputable def atMul (X : Ctx) (loc : Trie ℕ) (s : Site) (d : Core.V) (a : Core.V) (b : Core.V) (st : St) : St :=
      bif Nat.beq s.form 1 then need (availMul st.sc (cellOf loc d) (cellOf loc a) (cellOf loc b)) 12 st
      else putArith (cellOf loc d) (.mul (cellOf loc a) (cellOf loc b) (cellOf loc d)) st

/-- `emitAtom` at `.copy`. -/
noncomputable def atCopy (X : Ctx) (loc : Trie ℕ) (s : Site) (d : Core.V) (s' : Core.V) (st : St) : St :=
      bif Nat.beq (cellOf loc d) (cellOf loc s') then st
      else put (.mul (cellOf loc s') (cell0 s) (cellOf loc d)) (need (holds st.sc (cell0 s) 1) 13 st)

/-- `emitAtom` at `.load`. -/
noncomputable def atLoad (X : Ctx) (loc : Trie ℕ) (s : Site) (d : Core.V) (p : Core.V) (off : ℕ) (st : St) : St :=
      bif Nat.beq s.form 1 then need (availLoad st.sc (cellOf loc d) (cellOf loc p) off) 18 st
      else bif Nat.beq s.form 2 then
        (match getF st.sc.fa (cellOf loc p) with
          | some (b, e, _) => put (.deref b (Nat.add e off) (cellOf loc d) .cell) st
          | none => push (.fail 17) st)
      else put (.deref (cellOf loc p) off (cellOf loc d) .cell) st

/-- `emitAtom` at `.assertEq`. -/
noncomputable def atAssertEq (X : Ctx) (loc : Trie ℕ) (s : Site) (a : Core.V) (b : Core.V) (st : St) : St :=
      put (.mul (cellOf loc a) (cell0 s) (cellOf loc b)) (need (holds st.sc (cell0 s) 1) 14 st)

/-- `emitAtom` at `.assertNe`. -/
noncomputable def atAssertNe (X : Ctx) (loc : Trie ℕ) (s : Site) (x : Core.V) (i : Core.V) (p : Core.V) (st : St) : St :=
      setAvail (cellOf loc p) (.set (cellOf loc p) (.lit 1 0))
        (bif Nat.beq s.form 1 then
          put (.mul (cellOf loc x) (cellOf loc i) (cellOf loc p)) (put (.set (cellOf loc p) (.lit 1 0)) st)
        else push (.set (cellOf loc p) (.lit 1 0)) (put (.mul (cellOf loc x) (cellOf loc i) (cellOf loc p)) st))

/-- `emitAtom` at `.rangeCheck`. -/
noncomputable def atRangeCheck (X : Ctx) (loc : Trie ℕ) (s : Site) (x : Core.V) (y : Core.V) (t1 : Core.V) (t2 : Core.V) (k : Core.V) (st : St) : St :=
      setAvail (cellOf loc t2) (.mul (cellOf loc y) (cellOf loc x) (cellOf loc k))
        (put (.deref (cellOf loc y) 0 (cellOf loc t2) .cell)
          (put (.mul (cellOf loc y) (cellOf loc x) (cellOf loc k))
            (put (.deref (cellOf loc x) 0 (cellOf loc t1) .cell) st)))

/-- `emitAtom` at `.assertInK`. -/
noncomputable def atAssertInK (X : Ctx) (loc : Trie ℕ) (s : Site) (a : Core.V) (b : Core.V) (st : St) : St :=
      put (.jump (cell0 s) (cellOf loc a) (cellOf loc b)) (need (holds st.sc (cell0 s) 0) 15 st)

/-- `emitAtom` at `.keccak`. -/
noncomputable def atKeccak (X : Ctx) (loc : Trie ℕ) (s : Site) (ins : List Core.V) (outs : List Core.V) (iO : Bool) (oO : Bool) (st : St) : St :=
  emitKeccak (cellsOf loc ins) (cellsOf loc outs) iO oO st

/-- `emitAtom` at `.frameAddr`. -/
noncomputable def atFrameAddr (X : Ctx) (loc : Trie ℕ) (s : Site) (p : Core.V) (run : List Core.V) (st : St) : St :=
      match cellsOf loc run with
      | r0 :: rs =>
          bif fpOk X st.sc (cell0 s) && runCells r0 (r0 :: rs) then fileFa (cellOf loc p) (cell0 s) r0 st
          else push (.fail 16) st
      | [] => push (.fail 16) st

/-- `emitAtom` at `.hint`. -/
noncomputable def atHint (X : Ctx) (loc : Trie ℕ) (s : Site) (h : Core.Hint) (st : St) : St :=
  hintW loc h st

/-- `emitAtom` at `.touch`. -/
noncomputable def atTouch (X : Ctx) (loc : Trie ℕ) (s : Site) (t : Core.V) (p : Core.V) (st : St) : St :=
  put (.deref (cellOf loc p) 0 (cellOf loc t) .cell) st

/-- `emitAtom`, one dispatch on the atom to its kind's function. -/
noncomputable def emitAtomK (X : Ctx) (loc : Trie ℕ) (s : Site) (a : Core.Atom) (st : St) : St :=
  Core.Atom.casesOn (motive := fun _ ↦ St) a
    (fun x0 x1 ↦ atConst X loc s x0 x1 st)
    (fun x0 x1 x2 ↦ atAdd X loc s x0 x1 x2 st)
    (fun x0 x1 x2 ↦ atMul X loc s x0 x1 x2 st)
    (fun x0 x1 ↦ atCopy X loc s x0 x1 st)
    (fun x0 x1 x2 ↦ atLoad X loc s x0 x1 x2 st)
    (fun x0 x1 ↦ atAssertEq X loc s x0 x1 st)
    (fun x0 x1 x2 ↦ atAssertNe X loc s x0 x1 x2 st)
    (fun x0 x1 x2 x3 x4 ↦ atRangeCheck X loc s x0 x1 x2 x3 x4 st)
    (fun x0 x1 ↦ atAssertInK X loc s x0 x1 st)
    (fun x0 x1 x2 x3 ↦ atKeccak X loc s x0 x1 x2 x3 st)
    (fun x0 x1 ↦ atFrameAddr X loc s x0 x1 st)
    (fun x0 ↦ atHint X loc s x0 st)
    (fun x0 x1 ↦ atTouch X loc s x0 x1 st)

theorem emitAtomK_eq (X : Ctx) (loc : Trie ℕ) (s : Site) (a : Core.Atom) (st : St) :
    emitAtomK X loc s a st = emitAtom X loc s a st := by
  cases a <;> rfl

/-- `emitS` at `.atom`. -/
noncomputable def sAtom (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (a : Core.Atom) (st : St) : St :=
      match pop st with
      | (s, st0) => emitAtomK X loc s a (plumbs X s.pre st0)



end Stmts

/-! ## The walk on the recursor -/

/-- **A block's walk**: `emitL` on `Core.Stmt.rec`, the state forced before each statement. -/
noncomputable def walkL (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) : List Core.Stmt → St → St :=
  Core.Stmt.rec_1 (motive_1 := fun _ ↦ St → St) (motive_2 := fun _ ↦ St → St)
    (motive_3 := fun _ ↦ ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → ℕ → St → St)
    (fun a ↦ sAtom X loc fs np a) (fun c z n rz rn ↦ sIte X loc fs np c z n rz rn)
    (fun x arms ra ↦ sMatch X loc fs np x arms ra) (fun f args rets ↦ sCall X loc fs np f args rets)
    (fun c f args ↦ sCallIf X loc fs np c f args) (fun x fs' args rets ↦ sDispatch X loc fs np x fs' args rets)
    (fun vs ↦ sRet X loc fs np vs) lNil (fun s _ rs rss st ↦ rss (rs (chainOk s (forceS st))))
    (fun _ _ _ _ _ _ _ _ st ↦ st)
    (fun a as ra ras first jn one fpc nx sc0 ent j ↦
      aCons X loc fs np first jn one fpc nx sc0 ent j a as ra (ras first jn one fpc nx sc0 ent))

/-- A statement's walk: `emitS`. -/
noncomputable def walkS (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) : Core.Stmt → St → St :=
  Core.Stmt.rec (motive_1 := fun _ ↦ St → St) (motive_2 := fun _ ↦ St → St)
    (motive_3 := fun _ ↦ ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → ℕ → St → St)
    (fun a ↦ sAtom X loc fs np a) (fun c z n rz rn ↦ sIte X loc fs np c z n rz rn)
    (fun x arms ra ↦ sMatch X loc fs np x arms ra) (fun f args rets ↦ sCall X loc fs np f args rets)
    (fun c f args ↦ sCallIf X loc fs np c f args) (fun x fs' args rets ↦ sDispatch X loc fs np x fs' args rets)
    (fun vs ↦ sRet X loc fs np vs) lNil (fun s _ rs rss st ↦ rss (rs (chainOk s (forceS st))))
    (fun _ _ _ _ _ _ _ _ st ↦ st)
    (fun a as ra ras first jn one fpc nx sc0 ent j ↦
      aCons X loc fs np first jn one fpc nx sc0 ent j a as ra (ras first jn one fpc nx sc0 ent))

/-- A `match`'s arms' walk: `emitArms`, its arguments reordered. -/
noncomputable def walkA (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) : List (List Core.Stmt) → ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → ℕ → St → St :=
  Core.Stmt.rec_2 (motive_1 := fun _ ↦ St → St) (motive_2 := fun _ ↦ St → St)
    (motive_3 := fun _ ↦ ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → ℕ → St → St)
    (fun a ↦ sAtom X loc fs np a) (fun c z n rz rn ↦ sIte X loc fs np c z n rz rn)
    (fun x arms ra ↦ sMatch X loc fs np x arms ra) (fun f args rets ↦ sCall X loc fs np f args rets)
    (fun c f args ↦ sCallIf X loc fs np c f args) (fun x fs' args rets ↦ sDispatch X loc fs np x fs' args rets)
    (fun vs ↦ sRet X loc fs np vs) lNil (fun s _ rs rss st ↦ rss (rs (chainOk s (forceS st))))
    (fun _ _ _ _ _ _ _ _ st ↦ st)
    (fun a as ra ras first jn one fpc nx sc0 ent j ↦
      aCons X loc fs np first jn one fpc nx sc0 ent j a as ra (ras first jn one fpc nx sc0 ent))

section Eq

variable (X : Ctx) (loc : Trie ℕ) (fs np : ℕ)

/-! The walks' steps, by the recursors' rules. -/

theorem walkL_nil (st : St) : walkL X loc fs np [] st = lNil st := rfl
theorem walkL_cons (s : Core.Stmt) (ss : List Core.Stmt) (st : St) :
    walkL X loc fs np (s :: ss) st = walkL X loc fs np ss (walkS X loc fs np s (chainOk s (forceS st))) := rfl
theorem walkA_nil (first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope) (ent : St) (j : ℕ) (st : St) :
    walkA X loc fs np [] first jn one fpc nx sc0 ent j st = st := rfl
theorem walkA_cons (a : List Core.Stmt) (as : List (List Core.Stmt)) (first jn one fpc : ℕ) (nx : List ℕ)
    (sc0 : Scope) (ent : St) (j : ℕ) (st : St) :
    walkA X loc fs np (a :: as) first jn one fpc nx sc0 ent j st =
      aCons X loc fs np first jn one fpc nx sc0 ent j a as (walkL X loc fs np a)
        (walkA X loc fs np as first jn one fpc nx sc0 ent) st := rfl

/-! The emitter's steps, in the same form. -/

theorem emitL_nil (st : St) : emitL X loc fs np [] st = lNil st := by simp only [emitL, lNil]
theorem emitL_cons (s : Core.Stmt) (ss : List Core.Stmt) (st : St) :
    emitL X loc fs np (s :: ss) st = emitL X loc fs np ss (emitS X loc fs np s (chainOk s st)) := by
  simp only [emitL]
theorem emitArms_nil (first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope) (ent : St) (j : ℕ) (st : St) :
    emitArms X loc fs np first jn one fpc nx sc0 ent j [] st = st := by simp only [emitArms]
theorem emitArms_cons (a : List Core.Stmt) (as : List (List Core.Stmt)) (first jn one fpc : ℕ) (nx : List ℕ)
    (sc0 : Scope) (ent : St) (j : ℕ) (st : St) :
    emitArms X loc fs np first jn one fpc nx sc0 ent j (a :: as) st =
      aCons X loc fs np first jn one fpc nx sc0 ent j a as (emitL X loc fs np a)
        (fun j ↦ emitArms X loc fs np first jn one fpc nx sc0 ent j as) st := by
  simp only [emitArms, aCons]; rfl
theorem emitS_atom (a : Core.Atom) (st : St) : emitS X loc fs np (.atom a) st = sAtom X loc fs np a st := by
  simp only [emitS, sAtom, emitAtomK_eq]
theorem emitS_ite (c : Core.V) (z n : List Core.Stmt) (st : St) :
    emitS X loc fs np (.ite c z n) st = sIte X loc fs np c z n (emitL X loc fs np z) (emitL X loc fs np n) st := by
  simp only [emitS, sIte]; rfl
theorem emitS_match (x : Core.V) (arms : List (List Core.Stmt)) (st : St) :
    emitS X loc fs np (.match_ x arms) st =
      sMatch X loc fs np x arms (fun first jn one fpc nx sc0 ent j ↦ emitArms X loc fs np first jn one fpc nx sc0 ent j arms) st := by
  simp only [emitS, sMatch]; rfl
theorem emitS_call (f : String) (args rets : List Core.V) (st : St) :
    emitS X loc fs np (.call f args rets) st = sCall X loc fs np f args rets st := by simp only [emitS, sCall]; rfl
theorem emitS_callIf (c : Core.V) (f : String) (args : List Core.V) (st : St) :
    emitS X loc fs np (.callIf c f args) st = sCallIf X loc fs np c f args st := by simp only [emitS, sCallIf]; rfl
theorem emitS_dispatch (x : Core.V) (fs' : List String) (args rets : List Core.V) (st : St) :
    emitS X loc fs np (.dispatch x fs' args rets) st = sDispatch X loc fs np x fs' args rets st := by
  simp only [emitS, sDispatch]; rfl
theorem emitS_ret (vs : List Core.V) (st : St) : emitS X loc fs np (.ret vs) st = sRet X loc fs np vs st := by
  simp only [emitS, sRet]; rfl

end Eq

mutual
theorem walkL_eq (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (ss : List Core.Stmt) (st : St), walkL X loc fs np ss st = emitL X loc fs np ss st
  | [], st => by rw [walkL_nil, emitL_nil]
  | s :: ss, st => by rw [walkL_cons, walkS_eq X loc fs np s, forceS_eq, walkL_eq X loc fs np ss, emitL_cons]

theorem walkS_eq (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (s : Core.Stmt) (st : St), walkS X loc fs np s st = emitS X loc fs np s st
  | .atom a, st => (emitS_atom X loc fs np a st).symm
  | .ite c z n, st => by
      have hz := funext (walkL_eq X loc fs np z)
      have hn := funext (walkL_eq X loc fs np n)
      show sIte X loc fs np c z n (walkL X loc fs np z) (walkL X loc fs np n) st = _
      rw [hz, hn, emitS_ite]
  | .match_ x arms, st => by
      have ha : walkA X loc fs np arms = fun first jn one fpc nx sc0 ent j ↦
          emitArms X loc fs np first jn one fpc nx sc0 ent j arms := by
        funext first jn one fpc nx sc0 ent j st
        exact walkA_eq X loc fs np arms first jn one fpc nx sc0 ent j st
      show sMatch X loc fs np x arms (walkA X loc fs np arms) st = _
      rw [ha, emitS_match]
  | .call f args rets, st => (emitS_call X loc fs np f args rets st).symm
  | .callIf c f args, st => (emitS_callIf X loc fs np c f args st).symm
  | .dispatch x fs' args rets, st => (emitS_dispatch X loc fs np x fs' args rets st).symm
  | .ret vs, st => (emitS_ret X loc fs np vs st).symm

theorem walkA_eq (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (as : List (List Core.Stmt)) (first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope) (ent : St) (j : ℕ) (st : St),
      walkA X loc fs np as first jn one fpc nx sc0 ent j st = emitArms X loc fs np first jn one fpc nx sc0 ent j as st
  | [], first, jn, one, fpc, nx, sc0, ent, j, st => by rw [walkA_nil, emitArms_nil]
  | a :: as, first, jn, one, fpc, nx, sc0, ent, j, st => by
      have h1 := funext (walkL_eq X loc fs np a)
      have h2 : walkA X loc fs np as first jn one fpc nx sc0 ent =
          fun j ↦ emitArms X loc fs np first jn one fpc nx sc0 ent j as := by
        funext j st
        exact walkA_eq X loc fs np as first jn one fpc nx sc0 ent j st
      rw [walkA_cons, h1, h2, emitArms_cons]
end


/-! ## A window's step -/

/-- **A window's walk**: the statements `ss` from state `st`, no test at their end (`Emit/Win.lean`'s
`emitF`), each statement's walk on the recursor (`walkS`), the state forced before it. -/
noncomputable def emitFK (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (ss : List Core.Stmt) (st : St) : St :=
  List.rec (motive := fun _ ↦ St → St) (fun st ↦ st)
    (fun s _ r st ↦ r (walkS X loc fs np s (chainOk s (forceS st)))) ss st

theorem emitFK_nil (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (st : St) : emitFK X loc fs np [] st = st := rfl

theorem emitFK_cons (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (s : Core.Stmt) (ss : List Core.Stmt) (st : St) :
    emitFK X loc fs np (s :: ss) st = emitFK X loc fs np ss (emitS X loc fs np s (chainOk s st)) := by
  show emitFK X loc fs np ss (walkS X loc fs np s (chainOk s (forceS st))) = _
  rw [walkS_eq, forceS_eq]

/-! ## The code's check

`lockstep`, `instrOk` and `List.reverse` are structural recursions and one `match` on a pair of
instructions; the kernel's forms below walk on the recursors and dispatch once on each side. -/

/-- `perm3` on `Nat.beq`. -/
def perm3K (x y z p q r : ℕ) : Bool :=
  (Nat.beq x p && Nat.beq y q && Nat.beq z r) || (Nat.beq x q && Nat.beq y p && Nat.beq z r) ||
  (Nat.beq x p && Nat.beq y r && Nat.beq z q) || (Nat.beq x r && Nat.beq y p && Nat.beq z q) ||
  (Nat.beq x q && Nat.beq y r && Nat.beq z p) || (Nat.beq x r && Nat.beq y q && Nat.beq z p)

theorem beq_eq_nat_beq (a b : ℕ) : (a == b) = Nat.beq a b := by
  cases h : Nat.beq a b
  · simpa using Nat.ne_of_beq_eq_false h
  · simpa using Nat.eq_of_beq_eq_true h

theorem perm3K_eq (x y z p q r : ℕ) : perm3K x y z p q r = perm3 x y z p q r := by
  simp only [perm3K, perm3, beq_eq_nat_beq]

/-- `instrOk` at an `XOR`. -/
def okXor (a b c : ℕ) : EInstr → Bool
  | .xor x y z => perm3K a b c x y z
  | _ => false

/-- `instrOk` at a `MUL`. -/
def okMul (a b c : ℕ) : EInstr → Bool
  | .mul x y z => Nat.beq c z && ((Nat.beq a x && Nat.beq b y) || (Nat.beq a y && Nat.beq b x))
  | _ => false

/-- `instrOk` at a `SET`. -/
noncomputable def okSet (X : Ctx) (o k0 k1 : ℕ) : EInstr → Bool
  | .set o' k => Nat.beq o o' && immOk X k0 k1 k
  | _ => false

/-- `instrOk` at a `DEREF`. -/
def okDeref (X : Ctx) (o1 o2 o3 : ℕ) (m : DerefMode) : EInstr → Bool
  | .deref p1 p2 p3 m' => Nat.beq o1 p1 && Nat.beq o2 p2 && Nat.beq o3 p3 && modeEq m m'
  | .slot x first d => Nat.beq o1 x && Nat.beq o2 (Nat.add X.tblBase first) && Nat.beq o3 d && modeEq m .cell
  | _ => false

/-- `instrOk` at a `JUMP`. -/
def okJump (a b c : ℕ) : EInstr → Bool
  | .jump x y z => Nat.beq a x && Nat.beq b y && Nat.beq c z
  | _ => false

/-- `instrOk` at a `KECCAK`. -/
def okKeccak (m0 m1 m2 m3 t b8 cap out : ℕ) (iO oO : Bool) (oc : KeccakOutputCells) : EInstr → Bool
  | .keccak n0 n1 n2 n3 t' b8' cap' out' iO' oO' oc' =>
      Nat.beq m0 n0 && Nat.beq m1 n1 && Nat.beq m2 n2 && Nat.beq m3 n3 && Nat.beq t t' &&
        Nat.beq b8 b8' && Nat.beq cap cap' && Nat.beq out out' && iO == iO' && oO == oO' && outEq oc oc'
  | _ => false

/-- `instrOk`, one dispatch on each side. -/
noncomputable def instrOkK (X : Ctx) (i : OffsetInstruction) (e : EInstr) : Bool :=
  OffsetInstruction.casesOn (motive := fun _ ↦ Bool) i (fun a b c ↦ okXor a b c e) (fun a b c ↦ okMul a b c e)
    (fun o k0 k1 ↦ okSet X o k0 k1 e) (fun o1 o2 o3 m ↦ okDeref X o1 o2 o3 m e) (fun a b c ↦ okJump a b c e)
    (fun m0 m1 m2 m3 t b8 cap out iO oO oc ↦ okKeccak m0 m1 m2 m3 t b8 cap out iO oO oc e)

theorem instrOkK_eq (X : Ctx) (i : OffsetInstruction) (e : EInstr) : instrOkK X i e = instrOk X i e := by
  cases i <;> cases e <;> simp only [instrOkK, okXor, okMul, okSet, okDeref, okJump, okKeccak, instrOk, perm3K_eq]

/-- `lockstep` on the recursor. -/
noncomputable def lockstepK (X : Ctx) (code : List OffsetInstruction) : List EInstr → Bool :=
  List.rec (motive := fun _ ↦ List EInstr → Bool)
    (fun es ↦ List.casesOn (motive := fun _ ↦ Bool) es true fun _ _ ↦ false)
    (fun i _ r es ↦ List.casesOn (motive := fun _ ↦ Bool) es false fun e es ↦ instrOkK X i e && r es) code

theorem lockstepK_eq (X : Ctx) : ∀ (code : List OffsetInstruction) (es : List EInstr),
    lockstepK X code es = lockstep X code es
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | i :: is, e :: es => by
      show (instrOkK X i e && lockstepK X is es) = _
      rw [instrOkK_eq, lockstepK_eq X is es, lockstep]

/-- `l.reverse ++ acc` on the recursor. -/
def revK {α : Type} (l : List α) : List α → List α :=
  List.rec (motive := fun _ ↦ List α → List α) (fun acc ↦ acc) (fun a _ r acc ↦ r (a :: acc)) l

theorem revK_eq {α : Type} : ∀ (l acc : List α), revK l acc = l.reverse ++ acc
  | [], _ => rfl
  | a :: l, acc => by
      show revK l (a :: acc) = _
      rw [revK_eq l, List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ## The check -/

/-- `run`, on the recursor walk. -/
noncomputable def runK (X : Ctx) (cf : Core.Fn) (A : Choices) : St :=
  walkL X (locTrieFrom A.locs 0 .nil) A.fs cf.params.length cf.body (init cf.params.length X.main A.fp0 A.sites)

theorem runK_eq (X : Ctx) (cf : Core.Fn) (A : Choices) : runK X cf A = run X cf A := by
  simp only [runK, run, walkL_eq]

/-- The jump-table obligations `tbl` hold in the program's table `jt` (`tablesOk`'s test). -/
noncomputable def tblOk (X : Ctx) (jt : Trie ℕ) (tbl : List (ℕ × Imm)) : Bool :=
  tbl.all fun p ↦ match slotTgt X p.2 with
    | some pc => getF jt (Nat.add X.tblBase p.1) == some pc
    | none => false

/-- The checks of a final state: the code is its output, its table obligations hold, and, with
`fresh`, it met no freshness violation. -/
noncomputable def finalOk (X : Ctx) (jt : Trie ℕ) (code : List OffsetInstruction) (fresh : Bool) (st : St) : Bool :=
  lockstepK X code (revK st.out []) && tblOk X jt st.tbl && (!fresh || Nat.beq st.bad 0)

/-- **The emitter's check, for the kernel**: one run of the walk, its final state checked. -/
noncomputable def emitOkK (X : Ctx) (jt : Trie ℕ) (cf : Core.Fn) (A : Choices) (code : List OffsetInstruction)
    (fresh : Bool) : Bool :=
  finalOk X jt code fresh (runK X cf A)

theorem emitOkK_spec {X : Ctx} {jt : Trie ℕ} {cf : Core.Fn} {A : Choices} {code : List OffsetInstruction}
    {fresh : Bool} (h : emitOkK X jt cf A code fresh = true) :
    (emitOk X cf A code && tablesOk X jt cf A) = true ∧ (fresh = true → freshOk X cf A = true) := by
  simp only [emitOkK, finalOk, runK_eq, lockstepK_eq, revK_eq, List.append_nil, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, fun hf ↦ ?_⟩
  · simp only [emitOk, emit, tablesOk, Bool.and_eq_true]
    exact ⟨h1, h2⟩
  · subst hf
    simpa [freshOk] using h3

end
end LeanVM.Guest.Emit
