/-
  LeanVM.Guest.Emit.Win

  The emitter's check of a long function in windows: the walk of the body split at top-level
  statements, each piece checked by the kernel from a named state to the next, the output and the
  table obligations never read by the walk, the sites a piece's own.
-/

module

public import LeanVM.Guest.Emit.EmitK2
public import LeanVM.Guest.Bridge.ProgAlSlice

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check

/-!
# Windows

A long function's `emitOkK2` (`EmitK2.lean`) is one evaluation of the whole walk, past what one module can hold.
`emitOkK2_of_winsR` gives it from windows: the body cut at top-level statements, each window's walk an equation
from a named state to the next (`WinEq`), checked by `kernel_rfl` in its own module.

* **The output and the table obligations are never read** (`St.app`): every emitter step only conses onto them,
  so a walk from a state whose output and obligations are `o`, `t` is the walk from the state without them, then
  `o`, `t` after (`walkL_app`, `walkS_app`, `walkA_app`). A window therefore starts from a state with none and
  produces its own, `W` and `T`, which a second check lockstep-compares with its slice of the code
  (`Bridge.slice`, reading only the chunks it covers) and against the jump table.
* **Each window pops only its own sites**: its state carries its sites `ch` before the closed rest `R` of the later
  windows' (`St.setSites`); the equation ends with the rest `R`, so the kernel never walks it.

Each emitter function has its `_app` lemma below, by cases on the tests it makes, none of which reads the output or
the obligations; a new emitter step needs one in the same form. The `generator` is `scripts/emit/win.py`, and a
failing window names its statement and code offsets in its docstring.
-/

@[expose] public section

/-! ## The output and the table obligations are never read -/

/-- `st` with `o` past its output (its earlier instructions, the output being last first). -/
def St.app (o : List EInstr) (t : List (ℕ × Imm)) (st : St) : St := { st with out := st.out ++ o, tbl := st.tbl ++ t }

@[simp] theorem St.app_pc (o : List EInstr) (t : List (ℕ × Imm)) (st : St) : (st.app o t).pc = st.pc := rfl
@[simp] theorem St.app_out (o : List EInstr) (t : List (ℕ × Imm)) (st : St) : (st.app o t).out = st.out ++ o := rfl
@[simp] theorem St.app_sites (o : List EInstr) (t : List (ℕ × Imm)) (st : St) : (st.app o t).sites = st.sites := rfl
@[simp] theorem St.app_sc (o : List EInstr) (t : List (ℕ × Imm)) (st : St) : (st.app o t).sc = st.sc := rfl
@[simp] theorem St.app_tbl (o : List EInstr) (t : List (ℕ × Imm)) (st : St) : (st.app o t).tbl = st.tbl ++ t := rfl
@[simp] theorem St.app_may (o : List EInstr) (t : List (ℕ × Imm)) (st : St) : (st.app o t).may = st.may := rfl
@[simp] theorem St.app_must (o : List EInstr) (t : List (ℕ × Imm)) (st : St) : (st.app o t).must = st.must := rfl
@[simp] theorem St.app_bad (o : List EInstr) (t : List (ℕ × Imm)) (st : St) : (st.app o t).bad = st.bad := rfl
@[simp] theorem St.app_chain (o : List EInstr) (t : List (ℕ × Imm)) (st : St) : (st.app o t).chain = st.chain := rfl
@[simp] theorem St.app_tail (o : List EInstr) (t : List (ℕ × Imm)) (st : St) : (st.app o t).tail = st.tail := rfl
@[simp] theorem St.app_fas (o : List EInstr) (t : List (ℕ × Imm)) (st : St) : (st.app o t).fas = st.fas := rfl
@[simp] theorem St.app_fasOut (o : List EInstr) (t : List (ℕ × Imm)) (st : St) : (st.app o t).fasOut = st.fasOut := rfl

/-- Adding nothing. -/
theorem St.app_nil (st : St) : st.app [] [] = st := by simp [St.app]

/-- Adding twice is adding the concatenations. -/
theorem St.app_app (o o' : List EInstr) (t t' : List (ℕ × Imm)) (st : St) : (st.app o t).app o' t' = st.app (o ++ o') (t ++ t') := by
  simp [St.app]

/-- A branch of two states with the same additions is the branch, then the additions. -/
theorem cond_app (b : Bool) (o : List EInstr) (t : List (ℕ × Imm)) (x y : St) : (bif b then x.app o t else y.app o t) = (bif b then x else y).app o t := by
  cases b <;> rfl

/-! Each emitter step commutes with `St.app`: the step from the state with the additions is the step, then
the additions. -/

section App

variable (o : List EInstr) (t : List (ℕ × Imm)) (st : St)

theorem push_app (i : EInstr) : push i (st.app o t) = (push i st).app o t := rfl
theorem need_app (b : Bool) (w : ℕ) : need b w (st.app o t) = (need b w st).app o t := by cases b <;> rfl
theorem bad1_app : bad1 (st.app o t) = (bad1 st).app o t := rfl
theorem wrt_app (c : ℕ) : wrt c (st.app o t) = (wrt c st).app o t := rfl
theorem freshW_app (c : ℕ) : freshW c (st.app o t) = (freshW c st).app o t := by
  unfold freshW; simp only [St.app_may]; cases has c <;> cases bit st.may c <;> rfl
theorem rdC_app (c : ℕ) : rdC c (st.app o t) = (rdC c st).app o t := by
  unfold rdC; simp only [St.app_must]; cases bit st.must c <;> rfl
theorem wArith_app (a b c : ℕ) : wArith a b c (st.app o t) = (wArith a b c st).app o t := by
  unfold wArith
  simp only [St.app_must]
  cases bit st.must a <;> cases bit st.must b <;> cases bit st.must c <;> first | rfl | exact freshW_app o t st _
theorem wSet_app (c : ℕ) (k : Imm) : wSet c k (st.app o t) = (wSet c k st).app o t := by
  unfold wSet; simp only [St.app_must, St.app_may, St.app_sc]; cases bit st.must c <;> cases bit st.may c <;> cases availSet st.sc c k <;> rfl
theorem wDeref_app (c : ℕ) : wDeref c (st.app o t) = (wDeref c st).app o t := by
  unfold wDeref; simp only [St.app_must, St.app_may]; cases bit st.must c <;> cases bit st.may c <;> rfl

end App

theorem freshL_app (o : List EInstr) (t : List (ℕ × Imm)) : ∀ (cs : List ℕ) (st : St), freshL cs (st.app o t) = (freshL cs st).app o t
  | [], _ => rfl
  | c :: cs, st => by
    show freshL cs (freshW c (st.app o t)) = (freshL cs (freshW c st)).app o t
    rw [freshW_app, freshL_app o t cs]

theorem rdL_app (o : List EInstr) (t : List (ℕ × Imm)) : ∀ (cs : List ℕ) (st : St), rdL cs (st.app o t) = (rdL cs st).app o t
  | [], _ => rfl
  | c :: cs, st => by
    show rdL cs (rdC c (st.app o t)) = (rdL cs (rdC c st)).app o t
    rw [rdC_app, rdL_app o t cs]

theorem wDerefL_app (o : List EInstr) (t : List (ℕ × Imm)) : ∀ (cs : List ℕ) (st : St), wDerefL cs (st.app o t) = (wDerefL cs st).app o t
  | [], _ => rfl
  | c :: cs, st => by
    show wDerefL cs (wDeref c (st.app o t)) = (wDerefL cs (wDeref c st)).app o t
    rw [wDeref_app, wDerefL_app o t cs]

theorem eff_app (o : List EInstr) (t : List (ℕ × Imm)) (i : EInstr) (st : St) : eff i (st.app o t) = (eff i st).app o t := by
  cases i with
  | xor a b c => exact wArith_app o t st a b c
  | mul a b c => exact wArith_app o t st a b c
  | set c k => exact wSet_app o t st c k
  | deref o1 o2 o3 m => cases m <;> simp only [eff, rdC_app, wDeref_app]
  | slot x f d => simp only [eff, rdC_app, freshW_app]
  | jump a b c => simp only [eff, rdC_app]
  | keccak => simp only [eff, rdL_app, wDerefL_app]
  | fail => rfl

theorem fileLoad_app (o : List EInstr) (t : List (ℕ × Imm)) (i : EInstr) (st : St) : fileLoad i (st.app o t) = (fileLoad i st).app o t := by
  cases i with
  | deref o1 o2 o3 m => cases m <;> rfl
  | _ => rfl

theorem put_app (o : List EInstr) (t : List (ℕ × Imm)) (i : EInstr) (st : St) : put i (st.app o t) = (put i st).app o t := by
  unfold put; rw [eff_app, push_app, fileLoad_app]

theorem setAvail_app (o : List EInstr) (t : List (ℕ × Imm)) (c : ℕ) (i : EInstr) (st : St) :
    setAvail c i (st.app o t) = (setAvail c i st).app o t := rfl

theorem setConst_app (o : List EInstr) (t : List (ℕ × Imm)) (c k0 k1 : ℕ) (st : St) :
    setConst c k0 k1 (st.app o t) = (setConst c k0 k1 st).app o t := by
  unfold setConst; rw [put_app, setAvail_app]

theorem emitFa_app (o : List EInstr) (t : List (ℕ × Imm)) (X : Ctx) (src k p : ℕ) (st : St) :
    emitFa X src k p (st.app o t) = (emitFa X src k p st).app o t := by
  unfold emitFa
  simp only [St.app_sc]
  split
  · simp only [need_app, put_app, setAvail_app]; rfl
  · rfl

theorem plumb1_app (o : List EInstr) (t : List (ℕ × Imm)) (X : Ctx) (p : Plumb) (st : St) :
    plumb1 X p (st.app o t) = (plumb1 X p st).app o t := by
  cases p with
  | const c k0 k1 => exact setConst_app o t c k0 k1 st
  | gp c e => simp only [plumb1, put_app, setAvail_app]
  | selfFp q c => simp only [plumb1, freshW_app, put_app]; rfl
  | fa src k p => exact emitFa_app o t X src k p st

theorem plumbs_app (o : List EInstr) (t : List (ℕ × Imm)) (X : Ctx) : ∀ (ps : List Plumb) (st : St),
    plumbs X ps (st.app o t) = (plumbs X ps st).app o t
  | [], _ => rfl
  | p :: ps, st => by
    show plumbs X ps (plumb1 X p (st.app o t)) = (plumbs X ps (plumb1 X p st)).app o t
    rw [plumb1_app, plumbs_app o t X ps]

/-- The next site is the same; the state past it keeps the additions. -/
theorem pop_app (o : List EInstr) (t : List (ℕ × Imm)) (st : St) : pop (st.app o t) = ((pop st).1, (pop st).2.app o t) := by
  unfold pop; simp only [St.app_sites]; split <;> rfl

theorem emitKeccak_app (o : List EInstr) (t : List (ℕ × Imm)) (ins outs : List ℕ) (iO oO : Bool) (st : St) :
    emitKeccak ins outs iO oO (st.app o t) = (emitKeccak ins outs iO oO st).app o t := by
  unfold emitKeccak
  split
  · split <;> simp only [put_app, push_app, cond_app]
  · rfl

theorem destW_app (o : List EInstr) (t : List (ℕ × Imm)) (loc : Trie ℕ) (d : Core.Dest) (st : St) :
    destW loc d (st.app o t) = (destW loc d st).app o t := by
  cases d <;> simp only [destW, freshL_app]

theorem hintW_app (o : List EInstr) (t : List (ℕ × Imm)) (loc : Trie ℕ) (h : Core.Hint) (st : St) :
    hintW loc h (st.app o t) = (hintW loc h st).app o t := by
  cases h <;> simp only [hintW, destW_app, freshL_app, freshW_app]

theorem putArith_app (o : List EInstr) (t : List (ℕ × Imm)) (d : ℕ) (i : EInstr) (st : St) :
    putArith d i (st.app o t) = (putArith d i st).app o t := by
  unfold putArith; simp only [St.app_must, St.app_sc]
  cases bit st.must d && !idemNew st.sc d i <;> simp only [put_app, setAvail_app, Bool.cond_true, Bool.cond_false]

theorem fileFa_app (o : List EInstr) (t : List (ℕ × Imm)) (p fpc r0 : ℕ) (st : St) :
    fileFa p fpc r0 (st.app o t) = (fileFa p fpc r0 st).app o t := by
  unfold fileFa; simp only [St.app_sc]; split
  · exact need_app o t st _ _
  · rfl

theorem fasOk_app (o : List EInstr) (t : List (ℕ × Imm)) (st : St) (ps : List ℕ) : fasOk (st.app o t) ps = fasOk st ps := rfl

theorem fileBnd_app (o : List EInstr) (t : List (ℕ × Imm)) (c n : ℕ) (st : St) :
    fileBnd c n (st.app o t) = (fileBnd c n st).app o t := rfl

theorem copyBnd_app (o : List EInstr) (t : List (ℕ × Imm)) (d s : ℕ) (st : St) :
    copyBnd d s (st.app o t) = (copyBnd d s st).app o t := by
  unfold copyBnd; simp only [St.app_sc]; split <;> rfl

theorem filePost_app (o : List EInstr) (t : List (ℕ × Imm)) (r : ℕ) (cs : List ℕ) : ∀ (ps : List (ℕ × ℕ)) (st : St),
    filePost r cs ps (st.app o t) = (filePost r cs ps st).app o t
  | [], _ => rfl
  | p :: ps, st => by
    rw [filePost_cons, filePost_cons, fileBnd_app, cond_app, filePost_app o t r cs ps]

theorem fileRange_app (o : List EInstr) (t : List (ℕ × Imm)) (X : Ctx) (x k : ℕ) (st : St) :
    fileRange X x k (st.app o t) = (fileRange X x k st).app o t := by
  unfold fileRange; simp only [St.app_sc]; split
  · rw [fileBnd_app]; exact cond_app _ o t _ _
  · rfl

theorem plumbsS_app (o : List EInstr) (t : List (ℕ × Imm)) (X : Ctx) (ps : List Plumb) (st : St) :
    plumbsS X ps (st.app o t) = (plumbsS X ps st).app o t := by
  unfold plumbsS; rw [plumbs_app]; exact need_app o t _ _ _

theorem emitAtom_app (o : List EInstr) (t : List (ℕ × Imm)) (X : Ctx) (loc : Trie ℕ) (s : Site) (a : Core.Atom) (st : St) :
    emitAtom X loc s a (st.app o t) = (emitAtom X loc s a st).app o t := by
  cases a with
  | const d x => simp only [emitAtom, St.app_sc, need_app, setConst_app, cond_app]
  | add d a b => simp only [emitAtom, St.app_sc, need_app, putArith_app, cond_app]
  | mul d a b => simp only [emitAtom, St.app_sc, need_app, putArith_app, cond_app]
  | copy d s' => simp only [emitAtom, St.app_sc, need_app, put_app, copyBnd_app]; exact cond_app _ o t _ _
  | load d p off =>
    simp only [emitAtom, St.app_sc]
    cases Nat.beq s.form 1 <;> cases Nat.beq s.form 2 <;> simp only [Bool.cond_true, Bool.cond_false]
    · rw [put_app]
    · split
      · rw [put_app]
      · rfl
    all_goals rw [need_app]
  | assertEq a b => simp only [emitAtom, St.app_sc, need_app, put_app]
  | assertNe x i p => simp only [emitAtom, put_app, push_app, cond_app, setAvail_app]
  | rangeCheck x y t1 t2 k => simp only [emitAtom, put_app, setAvail_app, fileRange_app]
  | assertInK a b => simp only [emitAtom, St.app_sc, need_app, put_app]
  | keccak ins outs iO oO => exact emitKeccak_app o t _ _ iO oO st
  | frameAddr p run =>
    simp only [emitAtom, St.app_sc]
    split
    · cases fpOk _ _ _ && runCells _ _
      · rfl
      · exact fileFa_app o t _ _ _ st
    · rfl
  | hint h => exact hintW_app o t loc h st
  | touch u p => exact put_app o t _ st

theorem derefsFrom_app (o : List EInstr) (t : List (ℕ × Imm)) (nfp : ℕ) : ∀ (k : ℕ) (cs : List ℕ) (st : St),
    derefsFrom nfp k cs (st.app o t) = (derefsFrom nfp k cs st).app o t
  | _, [], _ => rfl
  | k, c :: cs, st => by simp only [derefsFrom, put_app, derefsFrom_app o t nfp _ cs]

theorem storesNext_app (o : List EInstr) (t : List (ℕ × Imm)) (nfp fs : ℕ) : ∀ (k : ℕ) (cs : List ℕ) (st : St),
    storesNext nfp fs k cs (st.app o t) = (storesNext nfp fs k cs st).app o t
  | _, [], _ => rfl
  | k, c :: cs, st => by
    simp only [storesNext]
    cases Nat.beq c (Nat.add fs k) <;>
      simp only [put_app, Bool.cond_true, Bool.cond_false, storesNext_app o t nfp fs _ cs]

theorem emitCall_app (o : List EInstr) (t : List (ℕ × Imm)) (form : ℕ) (f : FnId) (nfp en oc : ℕ) (args rets : List ℕ) (st : St) :
    emitCall form f nfp en oc args rets (st.app o t) = (emitCall form f nfp en oc args rets st).app o t := by
  unfold emitCall
  cases Nat.beq (Nat.land form 2) 2 <;> cases Nat.beq (Nat.land form 1) 1 <;>
    simp only [need_app, put_app, freshW_app, derefsFrom_app, Bool.cond_true, Bool.cond_false]

theorem emitTail_app (o : List EInstr) (t : List (ℕ × Imm)) (X : Ctx) (fs : ℕ) (f : FnId) (mid : List Plumb) (scale nfp en fpc oc : ℕ)
    (args : List ℕ) (st : St) :
    emitTail X fs f mid scale nfp en fpc oc args (st.app o t) = (emitTail X fs f mid scale nfp en fpc oc args st).app o t := by
  unfold emitTail
  cases Nat.beq nfp (Nat.add fs (Nat.add 2 args.length)) <;>
    simp only [St.app_sc, need_app, put_app, plumbs_app, storesNext_app, Bool.cond_true, Bool.cond_false]

/-- A dispatch's slot obligations are consed onto the earlier ones. -/
theorem entriesObl_app (t : List (ℕ × Imm)) : ∀ (first : ℕ) (fs : List FnId) (l : List (ℕ × Imm)),
    entriesObl first fs (l ++ t) = entriesObl first fs l ++ t
  | _, [], _ => rfl
  | first, f :: fs, l => entriesObl_app t (Nat.succ first) fs ((first, .entry f) :: l)

theorem emitDispatch_app (o : List EInstr) (t : List (ℕ × Imm)) (xc : ℕ) (fs : List FnId) (first nfp jn en one tJ : ℕ)
    (args rets : List ℕ) (st : St) :
    emitDispatch xc fs first nfp jn en one tJ args rets (st.app o t) =
      (emitDispatch xc fs first nfp jn en one tJ args rets st).app o t := by
  unfold emitDispatch
  simp only [St.app_sc, need_app, put_app, freshW_app, derefsFrom_app]
  rw [← derefsFrom_app]
  congr 1
  simp only [St.app_pc, St.app_tbl, entriesObl_app]
  rfl

theorem retCopies_app (o : List EInstr) (t : List (ℕ × Imm)) (one : ℕ) : ∀ (k : ℕ) (cs : List ℕ) (st : St),
    retCopies one k cs (st.app o t) = (retCopies one k cs st).app o t
  | _, [], _ => rfl
  | k, c :: cs, st => by
    simp only [retCopies]
    cases Nat.beq c k <;>
      simp only [St.app_sc, need_app, put_app, Bool.cond_true, Bool.cond_false, retCopies_app o t one _ cs]

theorem fork_app (o : List EInstr) (t : List (ℕ × Imm)) (sc0 : Scope) (ent st : St) : fork sc0 ent (st.app o t) = (fork sc0 ent st).app o t := rfl
theorem fork_ent (o : List EInstr) (t : List (ℕ × Imm)) (sc0 : Scope) (ent st : St) : fork sc0 (ent.app o t) st = fork sc0 ent st := rfl
theorem join2_app (o o' : List EInstr) (t t' : List (ℕ × Imm)) (sc0 : Scope) (other st : St) :
    join2 sc0 (other.app o' t') (st.app o t) = (join2 sc0 other st).app o t := rfl
theorem open1_app (o : List EInstr) (t : List (ℕ × Imm)) (st : St) : open1 (st.app o t) = (open1 st).app o t := rfl
theorem nest_app (o o' : List EInstr) (t t' : List (ℕ × Imm)) (outer st : St) : nest (outer.app o' t') (st.app o t) = (nest outer st).app o t := rfl

/-- A block's end. -/
theorem lNil_app (o : List EInstr) (t : List (ℕ × Imm)) (st : St) : lNil (st.app o t) = (lNil st).app o t := by
  unfold lNil; rw [need_app, fasOk_app, need_app]; rfl

/-- The chain and tail tests before a statement. -/
theorem chainOk_app (o : List EInstr) (t : List (ℕ × Imm)) (s : Core.Stmt) (st : St) : chainOk s (st.app o t) = (chainOk s st).app o t := by
  cases s
  case ret vs =>
    cases vs
    · exact need_app o t { st with tail := false } _ _
    · exact need_app o t st _ _
  all_goals exact need_app o t st _ _

/-- An `ite`, its blocks' walks `rz`, `rn` never reading the additions. -/
theorem sIte_app (o : List EInstr) (t : List (ℕ × Imm)) (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (c : Core.V) (z n : List Core.Stmt)
    (rz rn : St → St) (hz : ∀ st, rz (st.app o t) = (rz st).app o t) (hn : ∀ st, rn (st.app o t) = (rn st).app o t)
    (st : St) : sIte X cl fs np c z n rz rn (st.app o t) = (sIte X cl fs np c z n rz rn st).app o t := by
  unfold sIte
  rw [pop_app]
  rcases pop st with ⟨s, st0⟩
  dsimp only
  rw [plumbsS_app]
  generalize plumbsS X s.pre st0 = st1
  rcases s.cells with _ | ⟨bd, _ | ⟨fp, cs⟩⟩ <;> rcases s.tgts with _ | ⟨tB, ts⟩ <;> try rfl
  dsimp only
  simp only [St.app_sc, need_app, put_app, open1_app, hz, nest_app]
  cases n.isEmpty
  · rcases cs with _ | ⟨ed, _ | ⟨one, cs⟩⟩ <;> rcases ts with _ | ⟨tJ, ts⟩ <;> try rfl
    simp only [St.app_pc, need_app, put_app, fork_app, fork_ent, open1_app, hn, nest_app, join2_app]
  · simp only [St.app_pc, need_app, join2_app]

/-- A `match`'s header: its state keeps the additions. -/
theorem matchHead_app (o : List EInstr) (t : List (ℕ × Imm)) (X : Ctx) (cl : Core.V → ℕ) (x : Core.V) (arms : List (List Core.Stmt))
    (s : Site) (st : St) :
    matchHead X cl x arms s (st.app o t) =
      (matchHead X cl x arms s st).map fun q ↦ (q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.app o t) := by
  unfold matchHead
  cases Nat.beq (Nat.land s.form 2) 2
  · simp only [Bool.cond_false, St.app_sc, St.app_pc, St.app_chain]
    rcases s.cells with _ | ⟨jn, _ | ⟨en, _ | ⟨fp, _ | ⟨one, cs⟩⟩⟩⟩ <;> rcases s.tgts with _ | ⟨tJ, ts⟩ <;> try rfl
    simp only [need_app, put_app, Option.map_some]
  · simp only [Bool.cond_true, St.app_sc, St.app_pc, St.app_chain]
    split
    · simp only [Option.map_some]
      rw [← need_app, ← need_app, ← need_app]
      rfl
    · rfl

/-- A `match`, its arms' walk `ra` never reading the additions, the branch point's own included. -/
theorem sMatch_app (o : List EInstr) (t : List (ℕ × Imm)) (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (x : Core.V)
    (arms : List (List Core.Stmt)) (ra : ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → ℕ → St → St)
    (ha : ∀ first jn one fpc nx sc0 ent o' t' j st,
      ra first jn one fpc nx sc0 (ent.app o' t') j (st.app o t) = (ra first jn one fpc nx sc0 ent j st).app o t)
    (st : St) : sMatch X cl fs np x arms ra (st.app o t) = (sMatch X cl fs np x arms ra st).app o t := by
  unfold sMatch
  rw [pop_app]
  rcases pop st with ⟨s, st0⟩
  dsimp only
  rw [plumbsS_app]
  generalize plumbsS X s.pre st0 = st1
  rw [matchHead_app]
  rcases matchHead X cl x arms s st1 with _ | ⟨jn, fp, one, tJ, st2⟩
  · rfl
  · dsimp only [Option.map_some]
    cases Nat.beq (Nat.land s.form 1) 1
    · simp only [St.app_sc, ha]
      generalize ra s.tbl jn one fp [] st1.sc st2 0 st2 = sE
      exact need_app o t { sE with sc := st1.sc } _ _
    · rcases s.chain with _ | ⟨a, _ | ⟨xn, _ | ⟨nf, cs⟩⟩⟩ <;> try rfl
      simp only [St.app_sc, ha]
      rfl

/-- A call. -/
theorem sCall_app (o : List EInstr) (t : List (ℕ × Imm)) (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (f : FnId) (args rets : List Core.V)
    (st : St) : sCall X cl fs np f args rets (st.app o t) = (sCall X cl fs np f args rets st).app o t := by
  unfold sCall
  rw [pop_app]
  rcases pop st with ⟨s, st0⟩
  dsimp only
  rw [plumbsS_app]
  generalize plumbsS X s.pre st0 = st1
  rcases s.cells with _ | ⟨nfp, _ | ⟨en, _ | ⟨one, cs⟩⟩⟩ <;> try rfl
  simp only [St.app_sc, St.app_pc, need_app, emitCall_app, filePost_app]

/-- A conditional call or a loop's tail call. -/
theorem sCallIf_app (o : List EInstr) (t : List (ℕ × Imm)) (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (c : Core.V) (f : FnId)
    (args : List Core.V) (st : St) : sCallIf X cl fs np c f args (st.app o t) = (sCallIf X cl fs np c f args st).app o t := by
  unfold sCallIf
  rw [pop_app]
  rcases pop st with ⟨s, st0⟩
  dsimp only
  rw [plumbsS_app]
  generalize plumbsS X s.pre st0 = st1
  cases Nat.beq (Nat.land s.form 4) 4
  · rcases s.cells with _ | ⟨scale, _ | ⟨nfp, _ | ⟨en, _ | ⟨fpc, cs⟩⟩⟩⟩ <;> try rfl
    simp only [St.app_sc, need_app, emitTail_app]
    rfl
  · rcases s.cells with _ | ⟨nfp, _ | ⟨en, cs⟩⟩ <;> try rfl
    cases Nat.beq (Nat.land s.form 2) 2
    · simp only [Bool.cond_false, St.app_sc, St.app_pc, need_app, emitCall_app]
    · simp only [Bool.cond_true, St.app_sc, St.app_pc, need_app, emitCall_app]
      rfl

/-- A dispatch. -/
theorem sDispatch_app (o : List EInstr) (t : List (ℕ × Imm)) (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (x : Core.V) (fs' : List FnId)
    (args rets : List Core.V) (st : St) :
    sDispatch X cl fs np x fs' args rets (st.app o t) = (sDispatch X cl fs np x fs' args rets st).app o t := by
  unfold sDispatch
  rw [pop_app]
  rcases pop st with ⟨s, st0⟩
  dsimp only
  rw [plumbsS_app]
  generalize plumbsS X s.pre st0 = st1
  rcases s.cells with _ | ⟨nfp, _ | ⟨jn, _ | ⟨en, _ | ⟨one, cs⟩⟩⟩⟩ <;> rcases s.tgts with _ | ⟨tJ, ts⟩ <;> try rfl
  simp only [St.app_sc, St.app_pc, need_app, emitDispatch_app]

/-- A return. -/
theorem sRet_app (o : List EInstr) (t : List (ℕ × Imm)) (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (vs : List Core.V) (st : St) :
    sRet X cl fs np vs (st.app o t) = (sRet X cl fs np vs st).app o t := by
  unfold sRet
  rw [pop_app]
  rcases pop st with ⟨s, st0⟩
  dsimp only
  rw [plumbsS_app]
  generalize plumbsS X s.pre st0 = st1
  simp only [St.app_fas, St.app_fasOut, fasOk_app, need_app]
  generalize need (fasOk st1 (st1.fas ++ st1.fasOut)) 49 st1 = st2
  cases X.main
  · simp only [retCopies_app, plumbs_app, St.app_sc, need_app, put_app]
  · rcases s.cells with _ | ⟨d, _ | ⟨one, cs⟩⟩ <;> try rfl
    simp only [St.app_sc, need_app, put_app]

/-- An atom. -/
theorem sAtom_app (o : List EInstr) (t : List (ℕ × Imm)) (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (a : Core.Atom) (st : St)
    (loc : Trie ℕ) (hcl : cl = cellOf loc) :
    sAtom X cl fs np a (st.app o t) = (sAtom X cl fs np a st).app o t := by
  subst hcl
  unfold sAtom
  rw [pop_app]
  rcases pop st with ⟨s, st0⟩
  dsimp only
  rw [plumbs_app, emitAtomK_eq, emitAtomK_eq, emitAtom_app]

/-- A `match`'s arm and the next arms, the arm's walk `ra` and the next arms' (`ras`, `ras'` on the two sides) never reading the additions. -/
theorem aCons_app (o : List EInstr) (t : List (ℕ × Imm)) (X : Ctx) (cl : Core.V → ℕ) (fs np first jn one fpc : ℕ) (nx : List ℕ)
    (sc0 : Scope) (ent : St) (o' : List EInstr) (t' : List (ℕ × Imm)) (j : ℕ) (a : List Core.Stmt) (as : List (List Core.Stmt))
    (ra : St → St) (ras ras' : ℕ → St → St) (h1 : ∀ st, ra (st.app o t) = (ra st).app o t)
    (h2 : ∀ j st, ras j (st.app o t) = (ras' j st).app o t) (st : St) :
    aCons X cl fs np first jn one fpc nx sc0 (ent.app o' t') j a as ra ras (st.app o t) =
      (aCons X cl fs np first jn one fpc nx sc0 ent j a as ra ras' st).app o t := by
  unfold aCons
  have hF : { fork sc0 (ent.app o' t') (st.app o t) with tbl := (Nat.add first j, Imm.pc (st.app o t).pc) :: (st.app o t).tbl } =
      ({ fork sc0 ent st with tbl := (Nat.add first j, Imm.pc st.pc) :: st.tbl }).app o t := rfl
  rw [hF]
  generalize { fork sc0 ent st with tbl := (Nat.add first j, Imm.pc st.pc) :: st.tbl } = sF
  simp only [open1_app, h1, nest_app]
  generalize nest sF (ra (open1 sF)) = sA
  cases as.isEmpty <;> rcases nx with _ | ⟨en2, _ | ⟨xn, _ | ⟨nf, nx⟩⟩⟩ <;>
    simp only [Bool.cond_true, Bool.cond_false, put_app, h2] <;> rfl

/-! ## The walk

The statement-level lemmas above take the nested blocks' walks as hypotheses; these close the recursion over the
body, in the shape of `walkL_eq`. -/

mutual
/-- **A block's walk never reads the output or the obligations.** -/
theorem walkL_app (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (o : List EInstr) (t : List (ℕ × Imm)) :
    ∀ (ss : List Core.Stmt) (st : St), walkL X (cellOf loc) fs np ss (st.app o t) = (walkL X (cellOf loc) fs np ss st).app o t
  | [], st => by rw [walkL_nil, walkL_nil, lNil_app]
  | s :: ss, st => by
    rw [walkL_cons, walkL_cons, forceS_eq, forceS_eq, chainOk_app, walkS_app X loc fs np o t s, walkL_app X loc fs np o t ss]

/-- A statement's walk never reads the output or the obligations. -/
theorem walkS_app (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (o : List EInstr) (t : List (ℕ × Imm)) :
    ∀ (s : Core.Stmt) (st : St), walkS X (cellOf loc) fs np s (st.app o t) = (walkS X (cellOf loc) fs np s st).app o t
  | .atom a, st => sAtom_app o t X _ fs np a st loc rfl
  | .ite c z n, st => sIte_app o t X _ fs np c z n _ _ (walkL_app X loc fs np o t z) (walkL_app X loc fs np o t n) st
  | .match_ x arms, st => sMatch_app o t X _ fs np x arms _
      (fun first jn one fpc nx sc0 ent o' t' j st ↦ walkA_app X loc fs np o t arms first jn one fpc nx sc0 ent o' t' j st) st
  | .call f args rets, st => sCall_app o t X _ fs np f args rets st
  | .callIf c f args, st => sCallIf_app o t X _ fs np c f args st
  | .dispatch x fs' args rets, st => sDispatch_app o t X _ fs np x fs' args rets st
  | .ret vs, st => sRet_app o t X _ fs np vs st

/-- A `match`'s arms' walk never reads the output or the obligations, nor those of the branch point's state. -/
theorem walkA_app (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (o : List EInstr) (t : List (ℕ × Imm)) :
    ∀ (as : List (List Core.Stmt)) (first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope) (ent : St) (o' : List EInstr) (t' : List (ℕ × Imm))
      (j : ℕ) (st : St),
      walkA X (cellOf loc) fs np as first jn one fpc nx sc0 (ent.app o' t') j (st.app o t) =
        (walkA X (cellOf loc) fs np as first jn one fpc nx sc0 ent j st).app o t
  | [], first, jn, one, fpc, nx, sc0, ent, o', t', j, st => by rw [walkA_nil, walkA_nil]
  | a :: as, first, jn, one, fpc, nx, sc0, ent, o', t', j, st => by
    rw [walkA_cons, walkA_cons]
    exact aCons_app o t X _ fs np first jn one fpc nx sc0 ent o' t' j a as _ _ _ (walkL_app X loc fs np o t a)
      (fun j st ↦ walkA_app X loc fs np o t as first jn one fpc nx sc0 ent o' t' j st) st
end


/-! ## Windows -/

/-- **A prefix of a block's walk**: its statements walked as `walkL` does, without the block's end. -/
noncomputable def walkP (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (ss : List Core.Stmt) : St → St :=
  List.rec (motive := fun _ ↦ St → St) (fun st ↦ st)
    (fun s _ r st ↦ r (walkS X cl fs np s (chainOk s (forceS st)))) ss

/-- No statement: the state. -/
theorem walkP_nil (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (st : St) : walkP X cl fs np [] st = st := rfl

/-- One statement more, as `walkL` steps. -/
theorem walkP_cons (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (s : Core.Stmt) (ss : List Core.Stmt) (st : St) :
    walkP X cl fs np (s :: ss) st = walkP X cl fs np ss (walkS X cl fs np s (chainOk s (forceS st))) := rfl

/-- A prefix's walk is its pieces' walks in turn. -/
theorem walkP_append (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) :
    ∀ (xs ys : List Core.Stmt) (st : St), walkP X cl fs np (xs ++ ys) st = walkP X cl fs np ys (walkP X cl fs np xs st)
  | [], _, _ => rfl
  | _ :: xs, ys, _ => walkP_append X cl fs np xs ys _

/-- A block's walk is its prefix walk, then the block's end. -/
theorem walkL_walkP (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (ss : List Core.Stmt) (st : St), walkL X (cellOf loc) fs np ss st = lNil (walkP X (cellOf loc) fs np ss st)
  | [], _ => rfl
  | s :: ss, st => by rw [walkL_cons, walkL_walkP X loc fs np ss]; rfl

/-- A prefix's walk never reads the output or the obligations. -/
theorem walkP_app (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (o : List EInstr) (t : List (ℕ × Imm)) :
    ∀ (ss : List Core.Stmt) (st : St),
      walkP X (cellOf loc) fs np ss (st.app o t) = (walkP X (cellOf loc) fs np ss st).app o t
  | [], _ => rfl
  | s :: ss, st => by
    rw [walkP_cons, walkP_cons, forceS_eq, forceS_eq, chainOk_app, walkS_app, walkP_app X loc fs np o t ss]

/-- The code against the emitted list, piece by piece. -/
theorem lockstep_append (X : Ctx) : ∀ (c1 c2 : List OffsetInstruction) (e1 e2 : List EInstr),
    lockstep X c1 e1 = true → lockstep X c2 e2 = true → lockstep X (c1 ++ c2) (e1 ++ e2) = true
  | [], _, [], _, _, h => h
  | [], _, _ :: _, _, h, _ => by simp [lockstep] at h
  | _ :: _, _, [], _, h, _ => by simp [lockstep] at h
  | i :: c1, c2, e :: e1, e2, h1, h2 => by
    simp only [lockstep, Bool.and_eq_true, List.cons_append] at h1 ⊢
    exact ⟨h1.1, lockstep_append X c1 c2 e1 e2 h1.2 h2⟩

/-- The obligations hold, piece by piece. -/
theorem tblOkK_append (X : Ctx) (jt : Trie ℕ) (t1 t2 : List (ℕ × Imm)) :
    tblOkK X jt (t1 ++ t2) = (tblOkK X jt t1 && tblOkK X jt t2) := by
  simp only [tblOkK_eq, tblOk, List.all_append]

/-- The piece of `l` from `a` to `a'`. -/
def seg {α : Type} (l : List α) (a a' : ℕ) : List α := (l.drop a).take (a' - a)

/-- Adjacent pieces make the piece from the first's start to the second's end. -/
theorem seg_append {α : Type} (l : List α) {a a' a'' : ℕ} (h1 : a ≤ a') (h2 : a' ≤ a'') :
    seg l a a' ++ seg l a' a'' = seg l a a'' := by
  unfold seg
  rw [show a'' - a = (a' - a) + (a'' - a') by omega, List.take_add, List.drop_drop, Nat.add_sub_cancel' h1]

/-! ## Windows by equations

A window is an equation the kernel checks by unfolding both sides (`kernel_rfl`, `WinEq`): the walk of a segment of
the body from a named state, its own sites `ch` before the rest `R` of the sites, ends in the next named state with
the rest `R`, its output `W` and its table obligations `T`. The rest is never popped, so the kernel never walks it,
and the two states are compared structurally, at no cost beyond the walk. The rest is the closed list of the later
windows' sites: under a free variable for it the kernel would not compute the bitsets' `Nat` operations, whose
arguments would then mention it. -/

/-- `st` with the sites `S`. -/
def St.setSites (S : List Site) (st : St) : St := { st with sites := S }

@[simp] theorem St.setSites_out (S : List Site) (st : St) : (st.setSites S).out = st.out := rfl
@[simp] theorem St.setSites_tbl (S : List Site) (st : St) : (st.setSites S).tbl = st.tbl := rfl
@[simp] theorem St.setSites_bad (S : List Site) (st : St) : (st.setSites S).bad = st.bad := rfl

/-- A block's end reads no site. -/
theorem lNil_setSites (S : List Site) (st : St) : lNil (st.setSites S) = (lNil st).setSites S := by
  have h1 : fasOk (st.setSites S) (st.setSites S).fas = fasOk st st.fas := rfl
  have h2 : ((st.setSites S).chain.isEmpty && !(st.setSites S).tail) = (st.chain.isEmpty && !st.tail) := rfl
  unfold lNil need
  rw [h1, h2]
  cases st.chain.isEmpty && !st.tail <;> cases fasOk st st.fas <;> rfl

/-- **One window**: the walk of `b` from `L` with its own sites `ch` before the rest `R` ends in `L'` with the rest
`R`, its output `W` and its table obligations `T`. -/
def WinEq (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) (b : List Core.Stmt) (L : St) (ch R : List Site) (L' : St)
    (W : List EInstr) (T : List (ℕ × Imm)) : Prop :=
  walkP X cl fs np b (L.setSites (ch ++ R)) = (L'.setSites R).app W T

/-- A window entry: statement and code offsets, the state, the window's sites, output and table obligations. -/
abbrev WinE := ℕ × Bridge.PCut × St × List Site × List EInstr × List (ℕ × Imm)

/-- The sites of the windows from an entry on. -/
def sitesOf (ws : List WinE) : List Site := (ws.map fun e ↦ e.2.2.2.1).flatten

/-- **Windows**: entries `(a, c, L, ch, W, T)`, the statement offset and the code cut (`Bridge.PCut`, a part of the
code's chunks `C` and an offset in it) a window starts at, its state, sites, output and table obligations. Each
window's equation, the rest of the sites the later windows', its output the code between its cuts
(`Bridge.slice`, which reads the chunks it covers only) and its obligations holding, to the next entry's state, whose
output and obligations are empty. -/
def WinsR (X : Ctx) (jt : Trie ℕ) (cl : Core.V → ℕ) (fs np : ℕ) (body : List Core.Stmt)
    (C : List (List OffsetInstruction)) : List WinE → Prop
  | [] => True
  | [_] => True
  | (a, c, L, ch, W, T) :: (a', c', L', ch', W', T') :: rest =>
      (WinEq X cl fs np (seg body a a') L ch (sitesOf ((a', c', L', ch', W', T') :: rest)) L' W T ∧
        (lockstepK X (Bridge.slice C c c') (revK W []) && tblOkK X jt T && Bridge.sliceOk C c c') = true ∧
          L'.out = [] ∧ L'.tbl = [] ∧ a ≤ a') ∧
        WinsR X jt cl fs np body C ((a', c', L', ch', W', T') :: rest)

/-- **The windows from an entry to the last**: from the entry's state with the sites of the windows from it on,
under any earlier output and obligations, the walk of the body between their statement offsets ends in the last
entry's state with its sites, the windows' outputs and obligations added; the code from the entry's cut is those
outputs then the code from the last entry's; the obligations hold. -/
theorem winsR_spec (X : Ctx) (jt : Trie ℕ) (loc : Trie ℕ) (fs np : ℕ) (body : List Core.Stmt)
    (C : List (List OffsetInstruction)) :
    ∀ (ws : List WinE) (a : ℕ) (c : Bridge.PCut) (L : St) (ch : List Site) (W0 : List EInstr) (T0 : List (ℕ × Imm))
      (aE : ℕ) (cE : Bridge.PCut) (LE : St) (chE : List Site) (WE : List EInstr) (TE : List (ℕ × Imm)),
      WinsR X jt (cellOf loc) fs np body C ((a, c, L, ch, W0, T0) :: ws) →
      ((a, c, L, ch, W0, T0) :: ws).getLast? = some (aE, cE, LE, chE, WE, TE) → ∀ o t, ∃ W T,
        walkP X (cellOf loc) fs np (seg body a aE)
            ((L.setSites (sitesOf ((a, c, L, ch, W0, T0) :: ws))).app o t) =
          (LE.setSites chE).app (W ++ o) (T ++ t) ∧
          (∀ rest, lockstep X (Bridge.restL C cE) rest = true →
            lockstep X (Bridge.restL C c) (W.reverse ++ rest) = true) ∧
          tblOkK X jt T = true ∧ a ≤ aE
  | [], a, c, L, ch, W0, T0, aE, cE, LE, chE, WE, TE, _, hl, o, t => by
    simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hl
    refine ⟨[], [], ?_, fun rest h ↦ by simpa using h, rfl, le_refl _⟩
    simp [seg, walkP_nil, sitesOf]
  | (a', c', L', ch', W', T') :: ws, a, c, L, ch, W0, T0, aE, cE, LE, chE, WE, TE, h, hl, o, t => by
    obtain ⟨⟨hw, hk, hout, htb, ha⟩, hrest⟩ := h
    have hl' : ((a', c', L', ch', W', T') :: ws).getLast? = some (aE, cE, LE, chE, WE, TE) := by
      rw [List.getLast?_cons_cons] at hl; exact hl
    obtain ⟨W2, T2, h1, h2, h3, ha'⟩ :=
      winsR_spec X jt loc fs np body C ws a' c' L' ch' W' T' aE cE LE chE WE TE hrest hl' [] []
    simp only [Bool.and_eq_true, lockstepK_eq, revK_eq, List.append_nil] at hk
    obtain ⟨⟨hlk, htk⟩, hsl⟩ := hk
    have hs : sitesOf ((a, c, L, ch, W0, T0) :: (a', c', L', ch', W', T') :: ws) =
        ch ++ sitesOf ((a', c', L', ch', W', T') :: ws) := rfl
    refine ⟨W2 ++ W0, T2 ++ T0, ?_, fun rest hr ↦ ?_, ?_, le_trans ha ha'⟩
    · rw [St.app_nil, List.append_nil, List.append_nil] at h1
      have hL' : (L'.setSites (sitesOf ((a', c', L', ch', W', T') :: ws))).app W0 T0 =
          ((L'.setSites (sitesOf ((a', c', L', ch', W', T') :: ws))).app [] []).app W0 T0 := by
        rw [St.app_nil]
      rw [← seg_append body ha ha', walkP_append, walkP_app, hs, hw, walkP_app, hL', walkP_app, St.app_nil, h1,
        St.app_app, St.app_app, List.append_assoc, List.append_assoc]
    · rw [← Bridge.slice_rest hsl, List.reverse_append, List.append_assoc]
      exact lockstep_append X _ _ _ _ hlk (h2 rest hr)
    · rw [tblOkK_append, h3, htk]; rfl

/-- The entry's state with the sites `S` is the entry's state with none, then the sites `S`. -/
theorem init_setSites (np : ℕ) (main : Bool) (fp0 : ℕ) (S : List Site) :
    init np main fp0 S = (init np main fp0 []).setSites S := by
  unfold init
  cases main <;> cases has fp0 <;> rfl

/-- With no cuts, the body's walk with the cuts' tests is its walk, passing. -/
theorem walkCuts_noCuts (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) :
    ∀ (ss : List Core.Stmt) (i : ℕ) (st : St), walkCuts X cl fs np ss i [] true st = (walkL X cl fs np ss st, true)
  | [], _, _ => rfl
  | s :: ss, i, st => by
    show walkCuts X cl fs np ss (Nat.succ i) [] true (walkS X cl fs np s (chainOk s (forceS st))) = _
    rw [walkCuts_noCuts X cl fs np ss]
    rfl

/-- **The body's walk by windows** ends in a state the pack's final check (`finalOk`) passes: the code the chunks `C`,
the choices' sites the windows' in order, the windows from the entry's state and the start of the code to the end of
the body and of the chunks, the block's end, which emits nothing and files no obligation, and with freshness no
violation. -/
theorem finalOk_of_winsR {X : Ctx} {jt : Trie ℕ} {cf : Core.Fn} {A : Choices} {code : List OffsetInstruction} {fresh : Bool}
    {C : List (List OffsetInstruction)} {T : Trie ℕ} {ch0 : List Site}
    {W0 : List EInstr} {T0 : List (ℕ × Imm)} {ws : List WinE} {aE : ℕ} {LE : St} {chE : List Site}
    {WE : List EInstr} {TE : List (ℕ × Imm)}
    (hcode : code = C.flatten)
    (hs : A.sites = sitesOf ((0, (0, 0), init cf.params.length X.main A.fp0 [], ch0, W0, T0) :: ws))
    (hw : WinsR X jt (cellOf T) A.fs cf.params.length cf.body C
      ((0, (0, 0), init cf.params.length X.main A.fp0 [], ch0, W0, T0) :: ws))
    (hl : ((0, (0, 0), init cf.params.length X.main A.fp0 [], ch0, W0, T0) :: ws).getLast? =
      some (aE, (C.length, 0), LE, chE, WE, TE))
    (ha : aE = cf.body.length)
    (hE : ((lNil LE).out.isEmpty && (lNil LE).tbl.isEmpty) = true) (hB : (!fresh || Nat.beq (lNil LE).bad 0) = true) :
    finalOk X jt code fresh (walkL X (cellOf T) A.fs cf.params.length cf.body
      (init cf.params.length X.main A.fp0 A.sites)) = true := by
  subst ha hcode
  obtain ⟨W, T', h1, h2, h3, -⟩ := winsR_spec X jt T A.fs cf.params.length cf.body C ws
    0 (0, 0) _ ch0 W0 T0 _ _ LE chE WE TE hw hl [] []
  have hb : seg cf.body 0 cf.body.length = cf.body := by simp [seg]
  rw [hb, St.app_nil, List.append_nil, List.append_nil, ← hs, ← init_setSites] at h1
  have h2' := h2 [] (by rw [Bridge.restL_end]; rfl)
  simp only [Bridge.restL, List.drop_zero, List.append_nil] at h2'
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hE
  rw [walkL_walkP, h1, lNil_app, lNil_setSites]
  simp only [finalOk, St.app_out, St.app_tbl, St.app_bad, St.setSites_out, St.setSites_tbl, St.setSites_bad, hE.1, hE.2,
    List.nil_append, lockstepK_eq, revK_eq, List.append_nil, h2', h3, hB, Bool.and_self]

/-- **A pack's emitter check by windows** (`emitOkK2L` without freshness, a function without cuts): the
windows as in `finalOk_of_winsR`, the generator's cell trie `T`, and the returns', arities' and entry's checks. -/
theorem emitOkK2_of_winsR {X : Ctx} {jt : Trie ℕ} {cf : Core.Fn} {A : Choices} {code : List OffsetInstruction}
    {C : List (List OffsetInstruction)} {T : Trie ℕ} {Cs : Cert} {ss : List Sig} {ch0 : List Site}
    {W0 : List EInstr} {T0 : List (ℕ × Imm)} {ws : List WinE} {aE : ℕ} {LE : St} {chE : List Site}
    {WE : List EInstr} {TE : List (ℕ × Imm)}
    (hcode : code = C.flatten) (hT : locOk T A.locs = true) (hX : X.cuts = [])
    (hs : A.sites = sitesOf ((0, (0, 0), init cf.params.length X.main A.fp0 [], ch0, W0, T0) :: ws))
    (hw : WinsR X jt (cellOf T) A.fs cf.params.length cf.body C
      ((0, (0, 0), init cf.params.length X.main A.fp0 [], ch0, W0, T0) :: ws))
    (hl : ((0, (0, 0), init cf.params.length X.main A.fp0 [], ch0, W0, T0) :: ws).getLast? =
      some (aE, (C.length, 0), LE, chE, WE, TE))
    (ha : aE = cf.body.length)
    (hE : ((lNil LE).out.isEmpty && (lNil LE).tbl.isEmpty) = true)
    (hr : (retOkK cf Cs && arityOkK cf ss && entryOkR cf Cs A (cellOf T)) = true) :
    emitOkK2L X jt cf A code false Cs ss T = true := by
  have hfin := finalOk_of_winsR (fresh := false) hcode hs hw hl ha hE rfl
  show (locOk T A.locs && ((fun q : St × Bool ↦ finalOk X jt code false q.1 && q.2)
    (walkCuts X (cellOf T) A.fs cf.params.length cf.body 0 X.cuts true (init cf.params.length X.main A.fp0 A.sites)) &&
    retOkK cf Cs && arityOkK cf ss && entryOkR cf Cs A (cellOf T))) = true
  rw [hT, hX, walkCuts_noCuts]
  simp only [hfin, Bool.and_true, Bool.true_and]
  simpa only [Bool.and_assoc] using hr

end
end LeanVM.Guest.Emit
