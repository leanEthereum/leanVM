/-
  LeanVM.Guest.Emit.EmitK

  The emitter's check as the kernel evaluates it in linear time: the same walk with the state's
  fields evaluated at each statement, equal to `emitOk`, `tablesOk` and `freshOk`.
-/

module

public import LeanVM.Guest.Emit.Check
import LeanVM.Guest.TrieFacts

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

/-- **The state, its fields evaluated**: rebuilt from values, so that no field read often and written
rarely is a projection of an earlier state (`out`, `sites`, `may`, `must` change at almost every
statement, and forcing the bitsets would copy them). -/
def forceS (st : St) : St :=
  St.casesOn (motive := fun _ ↦ St) st fun pc out sites sc tbl may must bad chain tail fas fasOut ↦
  Scope.casesOn (motive := fun _ ↦ St) sc fun fp avail loads fa ↦
  nseqK pc fun pc ↦
  nseqK fp fun fp ↦ tseqK avail fun avail ↦ tseqK loads fun loads ↦ tseqK fa fun fa ↦
  lseqK tbl fun tbl ↦ nseqK bad fun bad ↦
  lseqK chain fun chain ↦ bseqK tail fun tail ↦ lseqK fas fun fas ↦ lseqK fasOut fun fasOut ↦
  ⟨pc, out, sites, ⟨fp, avail, loads, fa⟩, tbl, may, must, bad, chain, tail, fas, fasOut⟩

theorem forceS_eq (st : St) : forceS st = st := by
  obtain ⟨pc, out, sites, ⟨fp, avail, loads, fa⟩, tbl, may, must, bad, chain, tail, fas, fasOut⟩ := st
  simp only [forceS, nseqK_eq, bseqK_eq, lseqK_eq, tseqK_eq]

/-! ## The statements -/

section Stmts

set_option linter.unusedVariables false

/-- The cells of values, by the cell function `cl` (`cellsOf`). -/
noncomputable def cellsOfK (cl : Core.V → ℕ) (vs : List Core.V) : List ℕ := vs.map cl

/-- The cells a hint's destination writes. -/
noncomputable def destWK (cl : Core.V → ℕ) : Core.Dest → St → St
  | .stack cells, st => freshL (cellsOfK cl cells) st
  | .heap _ _ _, st => st

/-- The cells a hint writes. -/
noncomputable def hintWK (cl : Core.V → ℕ) : Core.Hint → St → St
  | .witness _ d, st => destWK cl d st
  | .bits _ _ _ d, st => destWK cl d st
  | .bitsExp _ _ d, st => destWK cl d st
  | .digitsExp _ _ _ _ _ _ d, st => destWK cl d st
  | .windowsExp _ _ _ _ d, st => destWK cl d st
  | .limbs _ ds, st => freshL (cellsOfK cl ds) st
  | .log2Ceil _ _ _ dst, st => freshW (cl dst) st
  | .inverse _ dst, st => freshW (cl dst) st
  | .alloc dst _, st => freshW (cl dst) st
  | .allocDyn dst _, st => freshW (cl dst) st

/-- `emitS` at `.ite`, its blocks walked by `rz` and `rn`. -/
noncomputable def sIte (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (c : Core.V) (z n : List Core.Stmt) (rz rn : St → St) (st : St) : St :=
      match pop st with
      | (s, st0) =>
        match s.cells, s.tgts, plumbsS X s.pre st0 with
        | bd :: fp :: cs, tB :: ts, st1 =>
          match put (.jump (cl c) bd fp)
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

/-- A `match_`'s header: its join, frame pointer, `1` cells, join offset and the state entering its arms. -/
noncomputable def matchHead (X : Ctx) (cl : Core.V → ℕ) (x : Core.V) (arms : List (List Core.Stmt)) (s : Site)
    (st1 : St) : Option (ℕ × ℕ × ℕ × ℕ × St) :=
  bif Nat.beq (Nat.land s.form 2) 2 then
              (match st1.chain with
                | [jn, fp, one, tJ, xc, nf] =>
                    some (jn, fp, one, tJ,
                      need (selOk X st1.sc xc arms.length s.sel) 46 (need s.pre.isEmpty 47
                        (need (Nat.beq (cl x) xc && Nat.beq s.tbl nf) 43 { st1 with chain := [] })))
                | _ => none)
            else
              (match s.cells, s.tgts with
                | jn :: en :: fp :: one :: _, tJ :: _ =>
                    some (jn, fp, one, tJ, put (.jump one en fp) (put (.slot (cl x) s.tbl en)
                      (put (.set jn (.pc tJ))
                        (need (selOk X st1.sc (cl x) arms.length s.sel) 46
                          (need (fpOk X st1.sc fp && holds st1.sc one 1 && st1.chain.isEmpty) 40 st1)))))
                | _, _ => none)

/-- `emitS` at `.match_`, its arms walked by `ra`. -/
noncomputable def sMatch (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (x : Core.V) (arms : List (List Core.Stmt))
    (ra : ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → ℕ → St → St) (st : St) : St :=
      match pop st with
      | (s, st0) =>
        match plumbsS X s.pre st0 with
        | st1 =>
          match matchHead X cl x arms s st1 with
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
noncomputable def sCall (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (f : String) (args rets : List Core.V) (st : St) : St :=
      match pop st with
      | (s, st0) =>
        match s.cells, plumbsS X s.pre st0 with
        | nfp :: en :: one :: _, st1 =>
            emitCall (Nat.land s.form 1) f nfp en one (cellsOfK cl args) (cellsOfK cl rets)
              (need (holds st1.sc one 1) 52 st1)
        | _, st1 => push (.fail 50) st1

/-- `emitS` at `.callIf`. -/
noncomputable def sCallIf (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (c : Core.V) (f : String) (args : List Core.V) (st : St) : St :=
      match pop st with
      | (s, st0) =>
        match Nat.beq (Nat.land s.form 4) 4, s.cells, plumbsS X s.pre st0 with
        | true, nfp :: en :: _, st1 =>
            bif Nat.beq (Nat.land s.form 2) 2 then
              { emitCall s.form f nfp en (cl c) (cellsOfK cl args) [] (need (!X.main) 62 st1) with
                tail := true }
            else emitCall s.form f nfp en (cl c) (cellsOfK cl args) [] st1
        | false, scale :: nfp :: en :: fpc :: _, st1 =>
            { emitTail X fs f s.mid scale nfp en fpc (cl c) (cellsOfK cl args) (need (!X.main) 62 st1) with
              tail := true }
        | _, _, st1 => push (.fail 61) st1

/-- `emitS` at `.dispatch`. -/
noncomputable def sDispatch (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (x : Core.V) (fs' : List String) (args rets : List Core.V) (st : St) : St :=
      match pop st with
      | (s, st0) =>
        match s.cells, s.tgts, plumbsS X s.pre st0 with
        | nfp :: jn :: en :: one :: _, tJ :: _, st1 =>
            emitDispatch (cl x) fs' s.tbl nfp jn en one tJ (cellsOfK cl args) (cellsOfK cl rets)
              (need (selOk X st1.sc (cl x) fs'.length s.sel) 73 st1)
        | _, _, st1 => push (.fail 72) st1

/-- `emitS` at `.ret`. -/
noncomputable def sRet (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (vs : List Core.V) (st : St) : St :=
      match pop st with
      | (s, st0) =>
        match X.main, s.cells,
            (match plumbsS X s.pre st0 with | st' => need (fasOk st' (st'.fas ++ st'.fasOut)) 49 st') with
        | true, d :: one :: _, st1 =>
            put (.jump one d one) (put (.set d .halt) (need (holds st1.sc one 1) 80 st1))
        | true, _, st1 => push (.fail 81) st1
        | false, _, st1 =>
            match plumbs X s.mid (retCopies (cell0 s) (Nat.add 2 np) (cellsOfK cl vs) st1) with
            | st2 => put (.jump (cell0 s) 0 1) (need (holds st2.sc (cell0 s) 1) 82 st2)

/-- `emitArms`'s step at arm `j`, the arm walked by `ra`, the next arms by `ras`. -/
noncomputable def aCons (X : Ctx) (cl : Core.V → ℕ) (fs np first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope)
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
noncomputable def atConst (X : Ctx) (cl : Core.V → ℕ) (s : Site) (d : Core.V) (x : E) (st : St) : St :=
      bif Nat.beq s.form 1 then need (availSet st.sc (cl d) (.lit (limbNat x 0) (limbNat x 1))) 10 st
      else setConst (cl d) (limbNat x 0) (limbNat x 1) st

/-- `emitAtom` at `.add`. -/
noncomputable def atAdd (X : Ctx) (cl : Core.V → ℕ) (s : Site) (d : Core.V) (a : Core.V) (b : Core.V) (st : St) : St :=
      bif Nat.beq s.form 1 then need (availXor st.sc (cl d) (cl a) (cl b)) 11 st
      else putArith (cl d) (.xor (cl a) (cl b) (cl d)) st

/-- `emitAtom` at `.mul`. -/
noncomputable def atMul (X : Ctx) (cl : Core.V → ℕ) (s : Site) (d : Core.V) (a : Core.V) (b : Core.V) (st : St) : St :=
      bif Nat.beq s.form 1 then need (availMul st.sc (cl d) (cl a) (cl b)) 12 st
      else putArith (cl d) (.mul (cl a) (cl b) (cl d)) st

/-- `emitAtom` at `.copy`. -/
noncomputable def atCopy (X : Ctx) (cl : Core.V → ℕ) (s : Site) (d : Core.V) (s' : Core.V) (st : St) : St :=
      bif Nat.beq (cl d) (cl s') then st
      else put (.mul (cl s') (cell0 s) (cl d)) (need (holds st.sc (cell0 s) 1) 13 st)

/-- `emitAtom` at `.load`. -/
noncomputable def atLoad (X : Ctx) (cl : Core.V → ℕ) (s : Site) (d : Core.V) (p : Core.V) (off : ℕ) (st : St) : St :=
      bif Nat.beq s.form 1 then need (availLoad st.sc (cl d) (cl p) off) 18 st
      else bif Nat.beq s.form 2 then
        (match getF st.sc.fa (cl p) with
          | some (b, e, _) => put (.deref b (Nat.add e off) (cl d) .cell) st
          | none => push (.fail 17) st)
      else put (.deref (cl p) off (cl d) .cell) st

/-- `emitAtom` at `.assertEq`. -/
noncomputable def atAssertEq (X : Ctx) (cl : Core.V → ℕ) (s : Site) (a : Core.V) (b : Core.V) (st : St) : St :=
      put (.mul (cl a) (cell0 s) (cl b)) (need (holds st.sc (cell0 s) 1) 14 st)

/-- `emitAtom` at `.assertNe`. -/
noncomputable def atAssertNe (X : Ctx) (cl : Core.V → ℕ) (s : Site) (x : Core.V) (i : Core.V) (p : Core.V) (st : St) : St :=
      setAvail (cl p) (.set (cl p) (.lit 1 0))
        (bif Nat.beq s.form 1 then
          put (.mul (cl x) (cl i) (cl p)) (put (.set (cl p) (.lit 1 0)) st)
        else push (.set (cl p) (.lit 1 0)) (put (.mul (cl x) (cl i) (cl p)) st))

/-- `emitAtom` at `.rangeCheck`. -/
noncomputable def atRangeCheck (X : Ctx) (cl : Core.V → ℕ) (s : Site) (x : Core.V) (y : Core.V) (t1 : Core.V) (t2 : Core.V) (k : Core.V) (st : St) : St :=
      setAvail (cl t2) (.mul (cl y) (cl x) (cl k))
        (put (.deref (cl y) 0 (cl t2) .cell)
          (put (.mul (cl y) (cl x) (cl k))
            (put (.deref (cl x) 0 (cl t1) .cell) st)))

/-- `emitAtom` at `.assertInK`. -/
noncomputable def atAssertInK (X : Ctx) (cl : Core.V → ℕ) (s : Site) (a : Core.V) (b : Core.V) (st : St) : St :=
      put (.jump (cell0 s) (cl a) (cl b)) (need (holds st.sc (cell0 s) 0) 15 st)

/-- `emitAtom` at `.keccak`. -/
noncomputable def atKeccak (X : Ctx) (cl : Core.V → ℕ) (s : Site) (ins : List Core.V) (outs : List Core.V) (iO : Bool) (oO : Bool) (st : St) : St :=
  emitKeccak (cellsOfK cl ins) (cellsOfK cl outs) iO oO st

/-- `emitAtom` at `.frameAddr`. -/
noncomputable def atFrameAddr (X : Ctx) (cl : Core.V → ℕ) (s : Site) (p : Core.V) (run : List Core.V) (st : St) : St :=
      match cellsOfK cl run with
      | r0 :: rs =>
          bif fpOk X st.sc (cell0 s) && runCells r0 (r0 :: rs) then fileFa (cl p) (cell0 s) r0 st
          else push (.fail 16) st
      | [] => push (.fail 16) st

/-- `emitAtom` at `.hint`. -/
noncomputable def atHint (X : Ctx) (cl : Core.V → ℕ) (s : Site) (h : Core.Hint) (st : St) : St :=
  hintWK cl h st

/-- `emitAtom` at `.touch`. -/
noncomputable def atTouch (X : Ctx) (cl : Core.V → ℕ) (s : Site) (t : Core.V) (p : Core.V) (st : St) : St :=
  put (.deref (cl p) 0 (cl t) .cell) st

/-- `emitAtom`, one dispatch on the atom to its kind's function. -/
noncomputable def emitAtomK (X : Ctx) (cl : Core.V → ℕ) (s : Site) (a : Core.Atom) (st : St) : St :=
  Core.Atom.casesOn (motive := fun _ ↦ St) a
    (fun x0 x1 ↦ atConst X cl s x0 x1 st)
    (fun x0 x1 x2 ↦ atAdd X cl s x0 x1 x2 st)
    (fun x0 x1 x2 ↦ atMul X cl s x0 x1 x2 st)
    (fun x0 x1 ↦ atCopy X cl s x0 x1 st)
    (fun x0 x1 x2 ↦ atLoad X cl s x0 x1 x2 st)
    (fun x0 x1 ↦ atAssertEq X cl s x0 x1 st)
    (fun x0 x1 x2 ↦ atAssertNe X cl s x0 x1 x2 st)
    (fun x0 x1 x2 x3 x4 ↦ atRangeCheck X cl s x0 x1 x2 x3 x4 st)
    (fun x0 x1 ↦ atAssertInK X cl s x0 x1 st)
    (fun x0 x1 x2 x3 ↦ atKeccak X cl s x0 x1 x2 x3 st)
    (fun x0 x1 ↦ atFrameAddr X cl s x0 x1 st)
    (fun x0 ↦ atHint X cl s x0 st)
    (fun x0 x1 ↦ atTouch X cl s x0 x1 st)

theorem emitAtomK_eq (X : Ctx) (loc : Trie ℕ) (s : Site) (a : Core.Atom) (st : St) :
    emitAtomK X (cellOf loc) s a st = emitAtom X loc s a st := by
  cases a <;> rfl

/-- `emitS` at `.atom`. -/
noncomputable def sAtom (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (a : Core.Atom) (st : St) : St :=
      match pop st with
      | (s, st0) => emitAtomK X cl s a (plumbs X s.pre st0)



end Stmts

/-! ## The walk on the recursor -/

/-- **A block's walk**: `emitL` on `Core.Stmt.rec`, the state forced before each statement. -/
noncomputable def walkL (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) : List Core.Stmt → St → St :=
  Core.Stmt.rec_1 (motive_1 := fun _ ↦ St → St) (motive_2 := fun _ ↦ St → St)
    (motive_3 := fun _ ↦ ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → ℕ → St → St)
    (fun a ↦ sAtom X cl fs np a) (fun c z n rz rn ↦ sIte X cl fs np c z n rz rn)
    (fun x arms ra ↦ sMatch X cl fs np x arms ra) (fun f args rets ↦ sCall X cl fs np f args rets)
    (fun c f args ↦ sCallIf X cl fs np c f args) (fun x fs' args rets ↦ sDispatch X cl fs np x fs' args rets)
    (fun vs ↦ sRet X cl fs np vs) lNil (fun s _ rs rss st ↦ rss (rs (chainOk s (forceS st))))
    (fun _ _ _ _ _ _ _ _ st ↦ st)
    (fun a as ra ras first jn one fpc nx sc0 ent j ↦
      aCons X cl fs np first jn one fpc nx sc0 ent j a as ra (ras first jn one fpc nx sc0 ent))

/-- A statement's walk: `emitS`. -/
noncomputable def walkS (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) : Core.Stmt → St → St :=
  Core.Stmt.rec (motive_1 := fun _ ↦ St → St) (motive_2 := fun _ ↦ St → St)
    (motive_3 := fun _ ↦ ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → ℕ → St → St)
    (fun a ↦ sAtom X cl fs np a) (fun c z n rz rn ↦ sIte X cl fs np c z n rz rn)
    (fun x arms ra ↦ sMatch X cl fs np x arms ra) (fun f args rets ↦ sCall X cl fs np f args rets)
    (fun c f args ↦ sCallIf X cl fs np c f args) (fun x fs' args rets ↦ sDispatch X cl fs np x fs' args rets)
    (fun vs ↦ sRet X cl fs np vs) lNil (fun s _ rs rss st ↦ rss (rs (chainOk s (forceS st))))
    (fun _ _ _ _ _ _ _ _ st ↦ st)
    (fun a as ra ras first jn one fpc nx sc0 ent j ↦
      aCons X cl fs np first jn one fpc nx sc0 ent j a as ra (ras first jn one fpc nx sc0 ent))

/-- A `match`'s arms' walk: `emitArms`, its arguments reordered. -/
noncomputable def walkA (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) : List (List Core.Stmt) → ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → ℕ → St → St :=
  Core.Stmt.rec_2 (motive_1 := fun _ ↦ St → St) (motive_2 := fun _ ↦ St → St)
    (motive_3 := fun _ ↦ ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → ℕ → St → St)
    (fun a ↦ sAtom X cl fs np a) (fun c z n rz rn ↦ sIte X cl fs np c z n rz rn)
    (fun x arms ra ↦ sMatch X cl fs np x arms ra) (fun f args rets ↦ sCall X cl fs np f args rets)
    (fun c f args ↦ sCallIf X cl fs np c f args) (fun x fs' args rets ↦ sDispatch X cl fs np x fs' args rets)
    (fun vs ↦ sRet X cl fs np vs) lNil (fun s _ rs rss st ↦ rss (rs (chainOk s (forceS st))))
    (fun _ _ _ _ _ _ _ _ st ↦ st)
    (fun a as ra ras first jn one fpc nx sc0 ent j ↦
      aCons X cl fs np first jn one fpc nx sc0 ent j a as ra (ras first jn one fpc nx sc0 ent))

section Eq

variable (X : Ctx) (loc : Trie ℕ) (fs np : ℕ)

/-! The walks' steps, by the recursors' rules. -/

theorem walkL_nil (st : St) : walkL X (cellOf loc) fs np [] st = lNil st := rfl
theorem walkL_cons (s : Core.Stmt) (ss : List Core.Stmt) (st : St) :
    walkL X (cellOf loc) fs np (s :: ss) st = walkL X (cellOf loc) fs np ss (walkS X (cellOf loc) fs np s (chainOk s (forceS st))) := rfl
theorem walkA_nil (first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope) (ent : St) (j : ℕ) (st : St) :
    walkA X (cellOf loc) fs np [] first jn one fpc nx sc0 ent j st = st := rfl
theorem walkA_cons (a : List Core.Stmt) (as : List (List Core.Stmt)) (first jn one fpc : ℕ) (nx : List ℕ)
    (sc0 : Scope) (ent : St) (j : ℕ) (st : St) :
    walkA X (cellOf loc) fs np (a :: as) first jn one fpc nx sc0 ent j st =
      aCons X (cellOf loc) fs np first jn one fpc nx sc0 ent j a as (walkL X (cellOf loc) fs np a)
        (walkA X (cellOf loc) fs np as first jn one fpc nx sc0 ent) st := rfl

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
      aCons X (cellOf loc) fs np first jn one fpc nx sc0 ent j a as (emitL X loc fs np a)
        (fun j ↦ emitArms X loc fs np first jn one fpc nx sc0 ent j as) st := by
  simp only [emitArms, aCons]; rfl
theorem emitS_atom (a : Core.Atom) (st : St) : emitS X loc fs np (.atom a) st = sAtom X (cellOf loc) fs np a st := by
  simp only [emitS, sAtom, emitAtomK_eq]
theorem emitS_ite (c : Core.V) (z n : List Core.Stmt) (st : St) :
    emitS X loc fs np (.ite c z n) st = sIte X (cellOf loc) fs np c z n (emitL X loc fs np z) (emitL X loc fs np n) st := by
  simp only [emitS, sIte]; rfl
theorem emitS_match (x : Core.V) (arms : List (List Core.Stmt)) (st : St) :
    emitS X loc fs np (.match_ x arms) st =
      sMatch X (cellOf loc) fs np x arms (fun first jn one fpc nx sc0 ent j ↦ emitArms X loc fs np first jn one fpc nx sc0 ent j arms) st := by
  simp only [emitS, sMatch]; rfl
theorem emitS_call (f : String) (args rets : List Core.V) (st : St) :
    emitS X loc fs np (.call f args rets) st = sCall X (cellOf loc) fs np f args rets st := by simp only [emitS, sCall]; rfl
theorem emitS_callIf (c : Core.V) (f : String) (args : List Core.V) (st : St) :
    emitS X loc fs np (.callIf c f args) st = sCallIf X (cellOf loc) fs np c f args st := by simp only [emitS, sCallIf]; rfl
theorem emitS_dispatch (x : Core.V) (fs' : List String) (args rets : List Core.V) (st : St) :
    emitS X loc fs np (.dispatch x fs' args rets) st = sDispatch X (cellOf loc) fs np x fs' args rets st := by
  simp only [emitS, sDispatch]; rfl
theorem emitS_ret (vs : List Core.V) (st : St) : emitS X loc fs np (.ret vs) st = sRet X (cellOf loc) fs np vs st := by
  simp only [emitS, sRet]; rfl

end Eq

mutual
theorem walkL_eq (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (ss : List Core.Stmt) (st : St), walkL X (cellOf loc) fs np ss st = emitL X loc fs np ss st
  | [], st => by rw [walkL_nil, emitL_nil]
  | s :: ss, st => by rw [walkL_cons, walkS_eq X loc fs np s, forceS_eq, walkL_eq X loc fs np ss, emitL_cons]

theorem walkS_eq (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (s : Core.Stmt) (st : St), walkS X (cellOf loc) fs np s st = emitS X loc fs np s st
  | .atom a, st => (emitS_atom X loc fs np a st).symm
  | .ite c z n, st => by
      have hz := funext (walkL_eq X loc fs np z)
      have hn := funext (walkL_eq X loc fs np n)
      show sIte X (cellOf loc) fs np c z n (walkL X (cellOf loc) fs np z) (walkL X (cellOf loc) fs np n) st = _
      rw [hz, hn, emitS_ite]
  | .match_ x arms, st => by
      have ha : walkA X (cellOf loc) fs np arms = fun first jn one fpc nx sc0 ent j ↦
          emitArms X loc fs np first jn one fpc nx sc0 ent j arms := by
        funext first jn one fpc nx sc0 ent j st
        exact walkA_eq X loc fs np arms first jn one fpc nx sc0 ent j st
      show sMatch X (cellOf loc) fs np x arms (walkA X (cellOf loc) fs np arms) st = _
      rw [ha, emitS_match]
  | .call f args rets, st => (emitS_call X loc fs np f args rets st).symm
  | .callIf c f args, st => (emitS_callIf X loc fs np c f args st).symm
  | .dispatch x fs' args rets, st => (emitS_dispatch X loc fs np x fs' args rets st).symm
  | .ret vs, st => (emitS_ret X loc fs np vs st).symm

theorem walkA_eq (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (as : List (List Core.Stmt)) (first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope) (ent : St) (j : ℕ) (st : St),
      walkA X (cellOf loc) fs np as first jn one fpc nx sc0 ent j st = emitArms X loc fs np first jn one fpc nx sc0 ent j as st
  | [], first, jn, one, fpc, nx, sc0, ent, j, st => by rw [walkA_nil, emitArms_nil]
  | a :: as, first, jn, one, fpc, nx, sc0, ent, j, st => by
      have h1 := funext (walkL_eq X loc fs np a)
      have h2 : walkA X (cellOf loc) fs np as first jn one fpc nx sc0 ent =
          fun j ↦ emitArms X loc fs np first jn one fpc nx sc0 ent j as := by
        funext j st
        exact walkA_eq X loc fs np as first jn one fpc nx sc0 ent j st
      rw [walkA_cons, h1, h2, emitArms_cons]
end


/-! ## A window's step -/

/-- **A window's walk**: the statements `ss` from state `st`, no test at their end (`Emit/Win.lean`'s
`emitF`), each statement's walk on the recursor (`walkS`), the state forced before it. -/
noncomputable def emitFK (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (ss : List Core.Stmt) (st : St) : St :=
  List.rec (motive := fun _ ↦ St → St) (fun st ↦ st)
    (fun s _ r st ↦ r (walkS X cl fs np s (chainOk s (forceS st)))) ss st

theorem emitFK_nil (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (st : St) : emitFK X (cellOf loc) fs np [] st = st := rfl

theorem emitFK_cons (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (s : Core.Stmt) (ss : List Core.Stmt) (st : St) :
    emitFK X (cellOf loc) fs np (s :: ss) st = emitFK X (cellOf loc) fs np ss (emitS X loc fs np s (chainOk s st)) := by
  show emitFK X (cellOf loc) fs np ss (walkS X (cellOf loc) fs np s (chainOk s (forceS st))) = _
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

/-! Callee names. A `String` literal is compared in the kernel through its UTF-8 bytes, which it
builds a byte at a time, and two names of the program share long prefixes: `strEqK` compares the
byte lists from their ends, and `entryOfK` finds a callee's entry on the recursor. -/

/-- Two byte lists, equal, by `Nat.beq` on the bytes. -/
def bytesEq : List UInt8 → List UInt8 → Bool :=
  List.rec (motive := fun _ ↦ List UInt8 → Bool) (fun l ↦ List.casesOn (motive := fun _ ↦ Bool) l true fun _ _ ↦ false)
    (fun x _ r l ↦ List.casesOn (motive := fun _ ↦ Bool) l false fun y ys ↦ Nat.beq x.toNat y.toNat && r ys)

theorem bytesEq_iff : ∀ (xs ys : List UInt8), bytesEq xs ys = true ↔ xs = ys
  | [], [] => by simp [bytesEq]
  | [], _ :: _ => by simp [bytesEq]
  | _ :: _, [] => by simp [bytesEq]
  | x :: xs, y :: ys => by
      have h : bytesEq (x :: xs) (y :: ys) = (Nat.beq x.toNat y.toNat && bytesEq xs ys) := rfl
      rw [h, Bool.and_eq_true, bytesEq_iff xs ys, List.cons.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨UInt8.toNat_inj.mp (Nat.eq_of_beq_eq_true h1), h2⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨Nat.beq_refl _, rfl⟩

/-- Two strings, equal: their bytes compared from the end. -/
def strEqK (a b : String) : Bool :=
  bytesEq a.toByteArray.data.toList.reverse b.toByteArray.data.toList.reverse

theorem strEqK_eq (a b : String) : strEqK a b = (a == b) := by
  have hi : strEqK a b = true ↔ a = b := by
    rw [strEqK, bytesEq_iff, List.reverse_inj, Array.toList_inj]
    constructor
    · intro h
      obtain ⟨⟨a⟩, ha⟩ := a
      obtain ⟨⟨b⟩, hb⟩ := b
      simp only at h
      subst h
      rfl
    · rintro rfl; rfl
  cases h : strEqK a b
  · exact (beq_eq_false_iff_ne.mpr fun he ↦ by simp [hi.mpr he] at h).symm
  · exact (beq_iff_eq.mpr (hi.mp h)).symm

/-- `entryOf` on the recursor, the names compared by `strEqK`. -/
def entryOfK (X : Ctx) (f : String) : Option ℕ :=
  List.rec (motive := fun _ ↦ Option ℕ) none (fun p _ r ↦ bif strEqK p.1 f then some p.2 else r) X.entries

theorem entryOfK_go (f : String) : ∀ (l : List (String × ℕ)),
    List.rec (motive := fun _ ↦ Option ℕ) none (fun p _ r ↦ bif strEqK p.1 f then some p.2 else r) l =
      (l.find? fun p ↦ p.1 == f).map (·.2)
  | [] => rfl
  | p :: l => by
      show (bif strEqK p.1 f then some p.2 else _) = _
      rw [entryOfK_go f l, strEqK_eq, List.find?_cons]
      cases p.1 == f <;> rfl

theorem entryOfK_eq (X : Ctx) (f : String) : entryOfK X f = entryOf X f := entryOfK_go f X.entries

/-- `immOk` with `entryOfK`. -/
noncomputable def immOkK (X : Ctx) (k0 k1 : ℕ) : Imm → Bool
  | .lit a b => Nat.beq k0 a && Nat.beq k1 b
  | .gp e => Nat.beq k1 0 && gpOk X k0 e
  | .pc t => Nat.beq k1 0 && gpOk X k0 (Nat.add X.entry t)
  | .entry f => Nat.beq k1 0 && (match entryOfK X f with
      | some e => gpOk X k0 e
      | none => false)
  | .halt => Nat.beq k1 0 && gpOk X k0 X.halt

theorem immOkK_eq (X : Ctx) (k0 k1 : ℕ) (k : Imm) : immOkK X k0 k1 k = immOk X k0 k1 k := by
  cases k with
  | entry f => simp only [immOkK, immOk, entryOfK_eq]; rfl
  | _ => rfl

/-- `slotTgt` with `entryOfK`. -/
def slotTgtK (X : Ctx) : Imm → Option ℕ
  | .pc t => some (Nat.add X.entry t)
  | .entry f => entryOfK X f
  | _ => none

theorem slotTgtK_eq (X : Ctx) (k : Imm) : slotTgtK X k = slotTgt X k := by
  cases k <;> simp only [slotTgtK, slotTgt, entryOfK_eq]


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
  | .set o' k => Nat.beq o o' && immOkK X k0 k1 k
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
  cases i <;> cases e <;> simp only [instrOkK, okXor, okMul, okSet, okDeref, okJump, okKeccak, instrOk, perm3K_eq, immOkK_eq]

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

/-! ## The value cells

`run` reads a value's cell through `locTrieFrom A.locs 0 .nil`, built by one `setF` per value, a
dozen kernel steps per level of the key. `mkT` builds a trie of the same reads from the list
directly, by halves (the key `0` at the root, the keys `2m+1` from the entries at even positions
after it on the left, the keys `2m+2` from the odd ones on the right), lazily: the kernel builds
the paths the walk reads. The walk reads cells only through `cellOf` (the `s*`, `at*` functions
take a cell function `cl`), so the two tries' equal reads (`cellOf_mkT`) suffice. -/

/-- A list's entries at even and at odd positions. -/
def evOd {α : Type} (l : List α) : List α × List α :=
  List.rec (motive := fun _ ↦ List α × List α) ([], []) (fun a _ r ↦ (a :: r.2, r.1)) l

/-- The trie of `l` (key `i` holds `l[i]`), within `f` levels. -/
noncomputable def mkT {α : Type} (f : ℕ) : List α → Trie α :=
  Nat.rec (motive := fun _ ↦ List α → Trie α) (fun _ ↦ .nil)
    (fun _ r l ↦ List.casesOn (motive := fun _ ↦ Trie α) l .nil
      fun a rest ↦ .node (some a) (r (evOd rest).1) (r (evOd rest).2)) f

theorem evOd_get {α : Type} : ∀ (l : List α) (m : ℕ),
    (evOd l).1[m]? = l[2 * m]? ∧ (evOd l).2[m]? = l[2 * m + 1]?
  | [], m => by simp [evOd]
  | a :: l, m => by
      have h : evOd (a :: l) = (a :: (evOd l).2, (evOd l).1) := rfl
      rw [h]
      refine ⟨?_, ?_⟩
      · cases m with
        | zero => simp
        | succ m =>
          simp only [List.getElem?_cons_succ]
          rw [(evOd_get l m).2, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, List.getElem?_cons_succ]
      · simp only
        rw [(evOd_get l m).1, show 2 * m + 1 = 2 * m + 1 from rfl, List.getElem?_cons_succ]

theorem evOd_length {α : Type} : ∀ (l : List α),
    (evOd l).1.length = (l.length + 1) / 2 ∧ (evOd l).2.length = l.length / 2
  | [] => by simp [evOd]
  | a :: l => by
      have h : evOd (a :: l) = (a :: (evOd l).2, (evOd l).1) := rfl
      rw [h]
      have := evOd_length l
      simp only [List.length_cons]
      omega

theorem get_mkT {α : Type} : ∀ (f : ℕ) (l : List α), l.length < 2 ^ f → ∀ x, (mkT f l).get x = l[x]?
  | 0, l, h, x => by
      have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
      subst this; rfl
  | f + 1, [], _, x => rfl
  | f + 1, a :: rest, h, x => by
      have hm : mkT (f + 1) (a :: rest) = .node (some a) (mkT f (evOd rest).1) (mkT f (evOd rest).2) := rfl
      have hl := evOd_length rest
      have hp : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
      simp only [List.length_cons] at h
      rw [hm, Trie.get_node]
      by_cases h0 : x = 0
      · subst h0; simp
      · obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
        rw [List.getElem?_cons_succ]
        by_cases h1 : (k + 1) % 2 = 1
        · simp only [h0, h1, ↓reduceIte]
          rw [get_mkT f _ (by omega), (evOd_get rest _).1]
          congr 1; omega
        · simp only [h0, h1, ↓reduceIte]
          rw [get_mkT f _ (by omega), (evOd_get rest _).2]
          congr 1; omega

theorem getF_setF_eqK {α : Type} (a : α) {d : ℕ} (t : Trie α) {n : ℕ} (m : ℕ)
    (h : n + 1 < 2 ^ d) : getF (setF a d t n) m = if m = n then some a else getF t m := by
  rw [getF_eq, setF_eq, get_set_eq a d t n m h, getF_eq]

theorem locTrieFrom_getK : ∀ (cs : List ℕ) (k : ℕ) (t : Trie ℕ) (x : ℕ),
    k + cs.length < 2 ^ indexDepth →
      getF (locTrieFrom cs k t) x = if k ≤ x ∧ x < k + cs.length then cs[x - k]? else getF t x
  | [], k, t, x, _ => by simp [locTrieFrom]
  | c :: cs, k, t, x, h => by
    simp only [locTrieFrom, natSeq_eq, Trie.seq_eq]
    rw [locTrieFrom_getK cs (k + 1) _ x (by simp at h; omega), getF_setF_eqK c t x (by simp at h; omega)]
    simp only [List.length_cons]
    by_cases hx : x = k
    · subst hx; simp
    · by_cases hr : k + 1 ≤ x ∧ x < k + 1 + cs.length
      · have h2 : k ≤ x ∧ x < k + (cs.length + 1) := ⟨by omega, by omega⟩
        simp only [hr, h2, and_self, ↓reduceIte]
        rw [show x - k = (x - (k + 1)) + 1 by omega, List.getElem?_cons_succ]
      · have h2 : ¬ (k ≤ x ∧ x < k + (cs.length + 1)) := by omega
        simp only [hr, h2, hx, ↓reduceIte]

/-- **The two tries read the same cells.** -/
theorem cellOf_mkT {l : List ℕ} (h : l.length < 2 ^ indexDepth) :
    cellOf (mkT indexDepth l) = cellOf (locTrieFrom l 0 .nil) := by
  funext v
  simp only [cellOf]
  rw [getF_eq, get_mkT _ _ h, locTrieFrom_getK l 0 .nil v.idx (by omega)]
  by_cases hv : v.idx < l.length
  · simp [hv]
  · simp [hv, getF_eq]

/-! ## The check -/

/-- `run`, on the recursor walk, the cells read through `mkT`. -/
noncomputable def runK (X : Ctx) (cf : Core.Fn) (A : Choices) : St :=
  walkL X (cellOf (mkT indexDepth A.locs)) A.fs cf.params.length cf.body (init cf.params.length X.main A.fp0 A.sites)

theorem runK_eq (X : Ctx) (cf : Core.Fn) (A : Choices) (h : A.locs.length < 2 ^ indexDepth) :
    runK X cf A = run X cf A := by
  simp only [runK, run, cellOf_mkT h, walkL_eq]

/-- The jump-table obligations `tbl` hold in the program's table `jt` (`tablesOk`'s test). -/
noncomputable def tblOk (X : Ctx) (jt : Trie ℕ) (tbl : List (ℕ × Imm)) : Bool :=
  tbl.all fun p ↦ match slotTgt X p.2 with
    | some pc => getF jt (Nat.add X.tblBase p.1) == some pc
    | none => false

/-- `o = some n`, on the recursor and `Nat.beq`. -/
def optIsN (o : Option ℕ) (n : ℕ) : Bool := Option.casesOn (motive := fun _ ↦ Bool) o false fun m ↦ Nat.beq m n

/-- `tblOk` on the recursor, the slots compared by `Nat.beq`. -/
noncomputable def tblOkK (X : Ctx) (jt : Trie ℕ) (tbl : List (ℕ × Imm)) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true
    (fun p _ r ↦ Option.casesOn (motive := fun _ ↦ Bool) (slotTgtK X p.2) false
      (fun pc ↦ optIsN (getF jt (Nat.add X.tblBase p.1)) pc) && r) tbl

theorem tblOkK_eq (X : Ctx) (jt : Trie ℕ) : ∀ tbl, tblOkK X jt tbl = tblOk X jt tbl
  | [] => rfl
  | p :: tbl => by
      have h : tblOkK X jt (p :: tbl) = (Option.casesOn (motive := fun _ ↦ Bool) (slotTgtK X p.2) false
          (fun pc ↦ optIsN (getF jt (Nat.add X.tblBase p.1)) pc) && tblOkK X jt tbl) := rfl
      rw [h, tblOkK_eq X jt tbl, slotTgtK_eq]
      simp only [tblOk, List.all_cons]
      congr 1
      cases slotTgt X p.2 with
      | none => rfl
      | some pc =>
        cases getF jt (Nat.add X.tblBase p.1) with
        | none => rfl
        | some m => simp [optIsN, beq_eq_nat_beq]

/-- The checks of a final state: the code is its output, its table obligations hold, and, with
`fresh`, it met no freshness violation. -/
noncomputable def finalOk (X : Ctx) (jt : Trie ℕ) (code : List OffsetInstruction) (fresh : Bool) (st : St) : Bool :=
  lockstepK X code (revK st.out []) && tblOkK X jt st.tbl && (!fresh || Nat.beq st.bad 0)

/-- **The emitter's check, for the kernel**: one run of the walk, its final state checked. -/
noncomputable def emitOkK (X : Ctx) (jt : Trie ℕ) (cf : Core.Fn) (A : Choices) (code : List OffsetInstruction)
    (fresh : Bool) : Bool :=
  Nat.blt A.locs.length 1048576 && finalOk X jt code fresh (runK X cf A)

theorem emitOkK_spec {X : Ctx} {jt : Trie ℕ} {cf : Core.Fn} {A : Choices} {code : List OffsetInstruction}
    {fresh : Bool} (h : emitOkK X jt cf A code fresh = true) :
    (emitOk X cf A code && tablesOk X jt cf A) = true ∧ (fresh = true → freshOk X cf A = true) := by
  simp only [emitOkK, Bool.and_eq_true] at h
  obtain ⟨hn, h⟩ := h
  have hl : A.locs.length < 2 ^ indexDepth := by
    have := Nat.blt_eq.mp hn
    unfold indexDepth
    omega
  simp only [finalOk, runK_eq X cf A hl, lockstepK_eq, revK_eq, tblOkK_eq, List.append_nil, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, fun hf ↦ ?_⟩
  · simp only [emitOk, emit, tablesOk, Bool.and_eq_true]
    exact ⟨h1, h2⟩
  · subst hf
    simpa [freshOk] using h3

end
end LeanVM.Guest.Emit
