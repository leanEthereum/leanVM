/-
  LeanVM.Guest.Emit.FaDefer

  A frame address's deferral: the word of an `addr()` value the block writes later, learnt by a
  first pass of the walk.
-/

module

public import LeanVM.Guest.Emit.AtomSim
import LeanVM.Guest.TrieFacts

/-!
# A frame address's word, learnt ahead

`emitAtom`'s `frameAddr` emits nothing: it files `p ↦ (fpc, r0, false)` in the scope (`fileFa`)
and the block's own list (`St.fas`), and the emitter requires it written (`Plumb.fa`) before the
block's next non-atom statement and before the block ends (`fasOk`). The atom's relation reads
the word of `p`, `fp·g^r0`, which only that later instruction gives.

* **The tracked entry** (`FaInv cp fpc r0 st`): `cp` is among the block's own frame addresses and
  the scope files it at `(fpc, r0)`. Every step of a block's straight-line statements keeps it
  (`faInv_*`): only `Plumb.fa` changes `cp`'s entry, to written, at the same pair.
* **The first pass** runs in `E.pass1`, `E` with `Q := False`: no frame address's word is claimed,
  so the walk needs none (`Sim.pass1`).
-/

namespace LeanVM.Guest.EmitFacts

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
  LeanVM.Guest.Local LeanVM.Guest.Emit

@[expose] public section

/-! ## Tries: a store leaves the other keys -/

theorem get_set_ne {α : Type} (a : α) : ∀ (d : ℕ) (t : Exec.Trie α) (n m : ℕ), m ≠ n →
    (t.set a d n).get m = t.get m
  | 0, _, _, _, _ => rfl
  | d + 1, t, n, m, h => by
    rw [Exec.Trie.set_succ, Exec.Trie.get_eq_node t m]
    by_cases h0 : n = 0
    · subst h0
      simp only [↓reduceIte, Exec.Trie.get_node]
      simp [h]
    · by_cases h1 : n % 2 = 1
      · simp only [h0, h1, ↓reduceIte, Exec.Trie.get_node]
        by_cases hm : m = 0
        · simp [hm]
        · by_cases hm1 : m % 2 = 1
          · rw [get_set_ne a d _ _ _ (by omega)]
          · simp [hm, hm1]
      · simp only [h0, h1, ↓reduceIte, Exec.Trie.get_node]
        by_cases hm : m = 0
        · simp [hm]
        · by_cases hm1 : m % 2 = 1
          · simp [hm, hm1]
          · rw [get_set_ne a d _ _ _ (by omega)]

theorem getF_setF_ne {α : Type} {t : Exec.Trie α} {a : α} {d n m : ℕ} (h : m ≠ n) :
    getF (setF a d t n) m = getF t m := by
  rw [getF_eq, setF_eq, get_set_ne a d t n m h, getF_eq]

theorem get_set_self_or {α : Type} (a : α) : ∀ (d : ℕ) (t : Exec.Trie α) (n : ℕ),
    (t.set a d n).get n = some a ∨ (t.set a d n).get n = t.get n
  | 0, _, _ => Or.inr rfl
  | d + 1, t, n => by
    rw [Exec.Trie.set_succ]
    by_cases h0 : n = 0
    · subst h0
      left
      simp [Exec.Trie.get_node]
    · by_cases h1 : n % 2 = 1
      · simp only [h0, h1, ↓reduceIte, Exec.Trie.get_node]
        rw [Exec.Trie.get_eq_node t n, Exec.Trie.get_node]
        simp only [h0, h1, ↓reduceIte]
        exact get_set_self_or a d _ _
      · simp only [h0, h1, ↓reduceIte, Exec.Trie.get_node]
        rw [Exec.Trie.get_eq_node t n, Exec.Trie.get_node]
        simp only [h0, h1, ↓reduceIte]
        exact get_set_self_or a d _ _

theorem getF_setF_self_or {α : Type} {t : Exec.Trie α} {a : α} {d n : ℕ} :
    getF (setF a d t n) n = some a ∨ getF (setF a d t n) n = getF t n := by
  rw [getF_eq, setF_eq, getF_eq]
  exact get_set_self_or a d t n

/-! ## The tracked entry -/

/-- `cp` is among the block's own frame addresses, filed at `(fpc, r0)`. -/
def FaInv (cp fpc r0 : ℕ) (st : Emit.St) : Prop :=
  cp ∈ st.fas ∧ ∃ w, getF st.sc.fa cp = some (fpc, r0, w)

/-- `st'` has `st`'s frame addresses and their entries. -/
def KeepFa (st st' : Emit.St) : Prop := st'.sc.fa = st.sc.fa ∧ st'.fas = st.fas

theorem KeepFa.inv {cp fpc r0 : ℕ} {st st' : Emit.St} (h : KeepFa st st') (hi : FaInv cp fpc r0 st) :
    FaInv cp fpc r0 st' := by
  rw [FaInv, h.1, h.2]
  exact hi

theorem KeepFa.trans {a b c : Emit.St} (h₁ : KeepFa a b) (h₂ : KeepFa b c) : KeepFa a c :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem keepFa_freshW (c : ℕ) (st : Emit.St) : KeepFa st (freshW c st) := by
  unfold freshW; cases has c <;> cases bit st.may c <;> exact ⟨rfl, rfl⟩

theorem keepFa_rdC (c : ℕ) (st : Emit.St) : KeepFa st (rdC c st) := by
  unfold rdC; cases bit st.must c <;> exact ⟨rfl, rfl⟩

theorem keepFa_freshL : ∀ (cs : List ℕ) (st : Emit.St), KeepFa st (freshL cs st)
  | [], _ => ⟨rfl, rfl⟩
  | c :: cs, st => (keepFa_freshW c st).trans (keepFa_freshL cs (freshW c st))

theorem keepFa_rdL : ∀ (cs : List ℕ) (st : Emit.St), KeepFa st (rdL cs st)
  | [], _ => ⟨rfl, rfl⟩
  | c :: cs, st => (keepFa_rdC c st).trans (keepFa_rdL cs (rdC c st))

theorem keepFa_wArith (a b c : ℕ) (st : Emit.St) : KeepFa st (wArith a b c st) := by
  unfold wArith
  split <;> first | exact ⟨rfl, rfl⟩ | exact keepFa_freshW _ _

theorem keepFa_wSet (o : ℕ) (k : Imm) (st : Emit.St) : KeepFa st (wSet o k st) := by
  unfold wSet; cases bit st.must o <;> cases bit st.may o <;> cases availSet st.sc o k <;> exact ⟨rfl, rfl⟩

theorem keepFa_wDeref (o : ℕ) (st : Emit.St) : KeepFa st (wDeref o st) := by
  unfold wDeref; cases bit st.must o <;> cases bit st.may o <;> exact ⟨rfl, rfl⟩

theorem keepFa_wDerefL : ∀ (cs : List ℕ) (st : Emit.St), KeepFa st (wDerefL cs st)
  | [], _ => ⟨rfl, rfl⟩
  | c :: cs, st => (keepFa_wDeref c st).trans (keepFa_wDerefL cs (wDeref c st))

theorem keepFa_kTok (f : LeanVM.Semantics.KeccakFlags) (t : ℕ) (st : Emit.St) : KeepFa st (kTok f t st) := by
  unfold kTok
  cases f.linked
  · exact ⟨rfl, rfl⟩
  · exact keepFa_rdC _ _

theorem keepFa_eff (i : EInstr) (st : Emit.St) : KeepFa st (eff i st) := by
  cases i with
  | xor => exact keepFa_wArith _ _ _ _
  | mul => exact keepFa_wArith _ _ _ _
  | set => exact keepFa_wSet _ _ _
  | deref o1 o2 o3 m =>
    cases m
    · exact (keepFa_rdC _ _).trans (keepFa_wDeref _ _)
    · exact keepFa_rdC _ _
    · exact keepFa_rdC _ _
  | slot => exact (keepFa_rdC _ _).trans (keepFa_freshW _ _)
  | jump => exact ((keepFa_rdC _ _).trans (keepFa_rdC _ _)).trans (keepFa_rdC _ _)
  | keccak => exact ((keepFa_rdL _ _).trans (keepFa_kTok _ _ _)).trans (keepFa_wDerefL _ _)
  | fail => exact ⟨rfl, rfl⟩

theorem keepFa_fileLoad (i : EInstr) (st : Emit.St) : KeepFa st (fileLoad i st) := by
  cases i with
  | deref o1 o2 o3 m => cases m <;> exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

theorem keepFa_push (i : EInstr) (st : Emit.St) : KeepFa st (push i st) := ⟨rfl, rfl⟩

theorem keepFa_put (i : EInstr) (st : Emit.St) : KeepFa st (put i st) :=
  ((keepFa_eff i st).trans (keepFa_push i _)).trans (keepFa_fileLoad i _)

theorem keepFa_need (b : Bool) (w : ℕ) (st : Emit.St) : KeepFa st (need b w st) := by
  unfold need; cases b <;> exact ⟨rfl, rfl⟩

theorem keepFa_setAvail (c : ℕ) (i : EInstr) (st : Emit.St) : KeepFa st (setAvail c i st) := ⟨rfl, rfl⟩

theorem keepFa_fileUnless (u : Bool) (c : ℕ) (i : EInstr) (st : Emit.St) : KeepFa st (fileUnless u c i st) := by
  cases u <;> exact ⟨rfl, rfl⟩

theorem keepFa_fileRange (X : Emit.Ctx) (x k : ℕ) (st : Emit.St) : KeepFa st (fileRange X x k st) := by
  unfold fileRange
  split
  · cases Nat.blt _ (2 ^ 32) <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem keepFa_copyBnd (d s : ℕ) (st : Emit.St) : KeepFa st (copyBnd d s st) := by
  unfold copyBnd
  split <;> exact ⟨rfl, rfl⟩

theorem keepFa_cond {st a b : Emit.St} {c : Bool} (ha : KeepFa st a) (hb : KeepFa st b) :
    KeepFa st (bif c then a else b) := by
  cases c
  · exact hb
  · exact ha

/-! ### Through a block's straight-line statements -/

theorem faInv_plumb1 (X : Emit.Ctx) (p : Plumb) {cp fpc r0 : ℕ} {st : Emit.St} (hi : FaInv cp fpc r0 st) :
    FaInv cp fpc r0 (plumb1 X p st) := by
  cases p with
  | const c k0 k1 => exact ((keepFa_put _ _).trans (keepFa_setAvail _ _ _)).inv hi
  | gp c e => exact ((keepFa_put _ _).trans (keepFa_setAvail _ _ _)).inv hi
  | selfFp q o =>
    exact (((keepFa_freshW q st).trans (keepFa_put (.deref q 0 0 .fp) _)).trans
      (keepFa_put (.deref q 0 o .cell) _)).inv hi
  | fa src k p =>
    show FaInv cp fpc r0 (emitFa X src k p st)
    cases hfa : getF st.sc.fa p with
    | none =>
      rw [emitFa_none hfa]
      exact (keepFa_push _ _).inv hi
    | some v =>
      obtain ⟨base, e, w'⟩ := v
      rw [emitFa_some hfa]
      have hk := ((keepFa_need (faCond X st src k base e) 19 st).trans (keepFa_put (.mul src k p) _)).trans
        (keepFa_setAvail p (.mul src k p) _)
      have h := hk.inv hi
      refine ⟨h.1, ?_⟩
      show ∃ w, getF (setF (base, e, true) indexDepth
        (setAvail p (.mul src k p) (put (.mul src k p) (need (faCond X st src k base e) 19 st))).sc.fa p) cp =
          some (fpc, r0, w)
      by_cases hp : cp = p
      · subst hp
        obtain ⟨w, hw⟩ := hi.2
        rw [hfa] at hw
        cases hw
        have hold : getF (setAvail cp (.mul src k cp) (put (.mul src k cp)
            (need (faCond X st src k fpc r0) 19 st))).sc.fa cp = some (fpc, r0, w') := by
          rw [hk.1]; exact hfa
        rcases getF_setF_self_or (a := (fpc, r0, true)) (d := indexDepth) (n := cp)
          (t := (setAvail cp (.mul src k cp) (put (.mul src k cp) (need (faCond X st src k fpc r0) 19 st))).sc.fa)
          with h1 | h1
        · exact ⟨true, h1⟩
        · exact ⟨w', h1.trans hold⟩
      · rw [getF_setF_ne hp]
        exact h.2

theorem faInv_plumbs (X : Emit.Ctx) {cp fpc r0 : ℕ} : ∀ (ps : List Plumb) {st : Emit.St}, FaInv cp fpc r0 st →
    FaInv cp fpc r0 (plumbs X ps st)
  | [], _, hi => hi
  | p :: ps, _, hi => faInv_plumbs X ps (faInv_plumb1 X p hi)

theorem keepFa_destW (loc : Trie ℕ) (d : Core.Dest) (st : Emit.St) : KeepFa st (destW loc d st) := by
  cases d
  · exact keepFa_freshL _ _
  · exact ⟨rfl, rfl⟩

theorem keepFa_hintW (loc : Trie ℕ) (h : Core.Hint) (st : Emit.St) : KeepFa st (hintW loc h st) := by
  cases h <;> first | exact keepFa_destW _ _ _ | exact keepFa_freshL _ _ | exact keepFa_freshW _ _ | exact ⟨rfl, rfl⟩

theorem keepFa_emitKeccak (msgs : List ℕ) (tok : ℕ) (outs : List ℕ) (imm : ℕ)
    (f : LeanVM.Semantics.KeccakFlags) (st : Emit.St) :
    KeepFa st (emitKeccak msgs tok outs imm f st) := by
  unfold emitKeccak
  split
  · exact keepFa_cond (keepFa_put _ _) (keepFa_push _ _)
  · exact keepFa_push _ _

theorem keepFa_putArith (u : Bool) (d : ℕ) (i : EInstr) (st : Emit.St) : KeepFa st (putArith u d i st) :=
  keepFa_cond (keepFa_put i st) ((keepFa_put i st).trans (keepFa_fileUnless u d i _))

theorem faInv_fileFa {cp fpc r0 : ℕ} {st : Emit.St} (hi : FaInv cp fpc r0 st) (p b e : ℕ) :
    FaInv cp fpc r0 (fileFa p b e st) := by
  unfold fileFa
  cases hfa : getF st.sc.fa p with
  | some v => exact (keepFa_need _ _ _).inv hi
  | none =>
    have hne : cp ≠ p := by
      rintro rfl
      obtain ⟨w, hw⟩ := hi.2
      rw [hfa] at hw
      cases hw
    refine ⟨List.mem_cons_of_mem _ hi.1, ?_⟩
    show ∃ w, getF (setF (b, e, false) indexDepth st.sc.fa p) cp = some (fpc, r0, w)
    rw [getF_setF_ne hne]
    exact hi.2

/-- **An atom's instructions keep the tracked entry.** -/
theorem faInv_emitAtom (X : Emit.Ctx) (loc : Trie ℕ) (s : Site) (a : Core.Atom) {cp fpc r0 : ℕ} {st : Emit.St}
    (hi : FaInv cp fpc r0 st) : FaInv cp fpc r0 (emitAtom X loc s a st) := by
  cases a with
  | const d x =>
    simp only [emitAtom]
    cases Nat.beq s.form 1
    · exact ((keepFa_put _ _).trans (keepFa_fileUnless _ _ _ _)).inv hi
    · exact (keepFa_need _ _ _).inv hi
  | add d a b =>
    simp only [emitAtom]
    cases Nat.beq s.form 1
    · exact (keepFa_putArith _ _ _ _).inv hi
    · exact (keepFa_need _ _ _).inv hi
  | mul d a b =>
    simp only [emitAtom]
    cases Nat.beq s.form 1
    · exact (keepFa_putArith _ _ _ _).inv hi
    · exact (keepFa_need _ _ _).inv hi
  | copy d s' =>
    simp only [emitAtom]
    cases Nat.beq (cellOf loc d) (cellOf loc s')
    · exact (((keepFa_need _ _ _).trans (keepFa_put _ _)).trans (keepFa_copyBnd _ _ _)).inv hi
    · exact hi
  | load d p off =>
    simp only [emitAtom]
    cases Nat.beq s.form 1 <;> cases Nat.beq s.form 2 <;> simp only [Bool.cond_true, Bool.cond_false]
    · exact (keepFa_put _ _).inv hi
    · split
      · exact (keepFa_put _ _).inv hi
      · exact (keepFa_push _ _).inv hi
    · exact (keepFa_need _ _ _).inv hi
    · exact (keepFa_need _ _ _).inv hi
  | assertEq a b => exact ((keepFa_need _ _ _).trans (keepFa_put _ _)).inv hi
  | assertNe x i p =>
    simp only [emitAtom]
    exact ((keepFa_cond ((keepFa_put _ _).trans (keepFa_put _ _)) ((keepFa_put _ _).trans (keepFa_push _ _))).trans
      (keepFa_setAvail _ _ _)).inv hi
  | rangeCheck => exact (((((keepFa_put _ _).trans (keepFa_put _ _)).trans (keepFa_put _ _)).trans
      (keepFa_setAvail _ _ _)).trans (keepFa_fileRange _ _ _ _)).inv hi
  | assertInK => exact ((keepFa_need _ _ _).trans (keepFa_put _ _)).inv hi
  | keccak => exact (keepFa_emitKeccak _ _ _ _ _ _).inv hi
  | frameAddr p run =>
    simp only [emitAtom]
    split
    · cases (fpOk X st.sc (cell0 s) && runCells _ _)
      · exact (keepFa_push _ _).inv hi
      · exact faInv_fileFa hi _ _ _
    · exact (keepFa_push _ _).inv hi
  | hint h => exact (keepFa_hintW _ _ _).inv hi
  | touch => exact (keepFa_put _ _).inv hi

theorem keepFa_chainOk (s : Core.Stmt) (st : Emit.St) : KeepFa st (Emit.chainOk s st) := by
  unfold Emit.chainOk
  split
  · exact keepFa_need _ _ _
  · exact keepFa_need _ _ _
  · exact keepFa_need _ _ _

theorem keepFa_pop (st : Emit.St) : KeepFa st (pop st).2 := by
  unfold pop; cases st.sites <;> exact ⟨rfl, rfl⟩

/-- **An atom statement keeps the tracked entry.** -/
theorem faInv_atomStmt (E : Env) (a : Core.Atom) {cp fpc r0 : ℕ} {st : Emit.St} (hi : FaInv cp fpc r0 st) :
    FaInv cp fpc r0 (E.S (.atom a) st) := by
  have h0 := ((keepFa_chainOk (.atom a) st).trans (keepFa_pop _)).inv hi
  exact faInv_emitAtom E.X E.loc _ a (faInv_plumbs E.X _ h0)

/-! ## The first pass -/

/-- **A statement other than an atom grows from its plumbing**, test 54 included. -/
theorem grows_preS (X : Emit.Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (s : Core.Stmt), (∀ a, s ≠ .atom a) → ∀ (st : Emit.St),
      Grows (plumbsS X (pop st).1.pre (pop st).2) (emitS X loc fs np s st)
  | .atom a, h, _ => absurd rfl (h a)
  | .ite c z n, _, st => by
    simp only [emitS]
    generalize hp : pop st = p
    obtain ⟨s, st0⟩ := p
    dsimp only
    have h1 := Grows.refl (plumbsS X s.pre st0)
    generalize plumbsS X s.pre st0 = st1 at h1 ⊢
    cases hc : s.cells with
    | nil => dsimp only; exact h1.push _
    | cons bd cs =>
      cases cs with
      | nil => dsimp only; exact h1.push _
      | cons fp cs =>
      cases ht : s.tgts with
      | nil => dsimp only; exact h1.push _
      | cons tB ts =>
        dsimp only
        have h2 := ((h1.need (fpOk X st1.sc fp) 30).put (.set bd (.pc tB))).put (.jump (cellOf loc c) bd fp)
        generalize put (.jump (cellOf loc c) bd fp) (put (.set bd (.pc tB)) (need (fpOk X st1.sc fp) 30 st1)) = st2 at h2 ⊢
        have hA := ((h2.trans (keeps_open1 st2).grows).trans (grows_emitL X loc fs np z (open1 st2))).trans
          (keeps_nest st2 _).grows
        generalize nest st2 (emitL X loc fs np z (open1 st2)) = sA at hA ⊢
        cases hn : n.isEmpty with
        | true => dsimp only; exact (hA.need _ _).trans (keeps_join2 _ _ _).grows
        | false =>
          cases cs with
          | nil => dsimp only; exact hA.push _
          | cons ed cs' =>
            cases cs' with
            | nil => dsimp only; exact hA.push _
            | cons one cs'' =>
            cases ts with
            | nil => dsimp only; exact hA.push _
            | cons tJ ts' =>
              dsimp only
              have hA' := ((hA.need (holds st1.sc one 1) 35).put (.set ed (.pc tJ))).put (.jump one ed fp)
              generalize put (.jump one ed fp) (put (.set ed (.pc tJ)) (need (holds st1.sc one 1) 35 sA)) = sA' at hA' ⊢
              have hF := (hA'.need (Nat.beq sA'.pc tB) 31).trans (keeps_fork st1.sc st2 _).grows
              generalize fork st1.sc st2 (need (Nat.beq sA'.pc tB) 31 sA') = sF at hF ⊢
              have hB := ((hF.trans (keeps_open1 sF).grows).trans (grows_emitL X loc fs np n (open1 sF))).trans
                (keeps_nest sF _).grows
              exact (hB.need _ _).trans (keeps_join2 _ _ _).grows
  | .match_ x arms, _, st => by
    simp only [emitS]
    generalize hp : pop st = p
    obtain ⟨s, st0⟩ := p
    dsimp only
    have h1 := Grows.refl (plumbsS X s.pre st0)
    generalize plumbsS X s.pre st0 = st1 at h1 ⊢
    have hhead : ∀ v, (bif Nat.beq (Nat.land s.form 2) 2 then
              (match st1.chain with
                | [jn, fp, one, tJ, xc, nf] =>
                    some (jn, fp, one, tJ,
                      need (selChain X st1.sc st1.pc xc arms.length s.sel) 46 (need s.pre.isEmpty 47
                        (need (Nat.beq (cellOf loc x) xc && Nat.beq s.tbl nf) 43 { st1 with chain := [] })))
                | _ => none)
            else
              (match s.cells, s.tgts with
                | jn :: en :: fp :: one :: _, tJ :: _ =>
                    some (jn, fp, one, tJ, put (.jump one en fp) (put (.slot (cellOf loc x) s.tbl en)
                      (put (.set jn (.pc tJ))
                        (need (selOk X st1.sc st1.pc (cellOf loc x) arms.length s.sel) 46
                          (need (fpOk X st1.sc fp && holds st1.sc one 1 && st1.chain.isEmpty) 40 st1)))))
                | _, _ => none)) = some v → Grows st1 v.2.2.2.2 := by
      intro v hv
      cases hf : Nat.beq (Nat.land s.form 2) 2 <;> rw [hf] at hv <;> simp only [Bool.cond_true, Bool.cond_false] at hv
      · split at hv
        · obtain rfl := Option.some.inj hv
          exact ((((h1.need _ _).need _ _).put _).put _).put _
        · exact absurd hv (by simp)
      · split at hv
        · obtain rfl := Option.some.inj hv
          exact (((Grows.congr h1 (b := { st1 with chain := [] }) rfl rfl rfl).need _ _).need _ _).need _ _
        · exact absurd hv (by simp)
    split
    · rename_i v jn fp one tJ st2 hv
      have h2 : Grows st1 st2 := hhead _ hv
      cases hb : Nat.beq (Nat.land s.form 1) 1
      · dsimp only
        refine Grows.need ?_ _ _
        exact Grows.congr (h2.trans (grows_emitArms X loc fs np s.tbl jn one fp [] st1.sc st2 0 arms st2)) rfl rfl rfl
      · split
        · refine Grows.need ?_ _ _
          exact Grows.congr (h2.trans (grows_emitArms X loc fs np s.tbl jn one fp [] st1.sc st2 0 arms st2)) rfl rfl rfl
        · exact Grows.congr (h2.trans (grows_emitArms X loc fs np s.tbl jn one fp _ st1.sc st2 0 arms st2)) rfl rfl rfl
        · exact h2.push _
    · exact h1.push _
  | .call f args rets, _, st => by
    simp only [emitS]
    generalize hp : pop st = p
    obtain ⟨s, st0⟩ := p
    dsimp only
    have h1 := Grows.refl (plumbsS X s.pre st0)
    generalize plumbsS X s.pre st0 = st1 at h1 ⊢
    cases hc : s.cells with
    | nil => dsimp only; exact h1.push _
    | cons nfp cs =>
      cases cs with
      | nil => dsimp only; exact h1.push _
      | cons en cs' =>
        cases cs' with
        | nil => dsimp only; exact h1.push _
        | cons one cs'' =>
          dsimp only
          exact ((h1.need _ _).trans (grows_emitCall _ _ _ _ _ _ _ _)).trans (keeps_filePost _ _ _ _).grows
  | .callIf c f args, _, st => by
    simp only [emitS]
    generalize hp : pop st = p
    obtain ⟨s, st0⟩ := p
    dsimp only
    have h1 := Grows.refl (plumbsS X s.pre st0)
    generalize plumbsS X s.pre st0 = st1 at h1 ⊢
    cases hf : Nat.beq (Nat.land s.form 4) 4 with
    | true =>
      cases hc : s.cells with
      | nil => dsimp only; exact h1.push _
      | cons nfp cs =>
        cases cs with
        | nil => dsimp only; exact h1.push _
        | cons en cs' =>
          dsimp only
          exact grows_cond (Grows.congr ((h1.need _ _).trans (grows_emitCall _ _ _ _ _ _ _ _)) rfl rfl rfl)
            ((h1.need _ _).trans (grows_emitCall _ _ _ _ _ _ _ _))
    | false =>
      cases hc : s.cells with
      | nil => dsimp only; exact h1.push _
      | cons scale cs =>
        cases cs with
        | nil => dsimp only; exact h1.push _
        | cons nfp cs' =>
          cases cs' with
          | nil => dsimp only; exact h1.push _
          | cons en cs'' =>
            cases cs'' with
            | nil => dsimp only; exact h1.push _
            | cons fpc cs''' =>
              dsimp only
              exact Grows.congr ((h1.need _ _).trans (grows_emitTail _ _ _ _ _ _ _ _ _ _ _)) rfl rfl rfl
  | .dispatch x fs' args rets, _, st => by
    simp only [emitS]
    generalize hp : pop st = p
    obtain ⟨s, st0⟩ := p
    dsimp only
    have h1 := Grows.refl (plumbsS X s.pre st0)
    generalize plumbsS X s.pre st0 = st1 at h1 ⊢
    cases hc : s.cells with
    | nil => dsimp only; exact h1.push _
    | cons nfp cs =>
      cases cs with
      | nil => dsimp only; exact h1.push _
      | cons jn cs' =>
        cases cs' with
        | nil => dsimp only; exact h1.push _
        | cons en cs'' =>
          cases cs'' with
          | nil => dsimp only; exact h1.push _
          | cons one cs''' =>
            cases ht : s.tgts with
            | nil => dsimp only; exact h1.push _
            | cons tJ ts => dsimp only; exact (h1.need _ _).trans (grows_emitDispatch _ _ _ _ _ _ _ _ _ _ _)
  | .ret vs, _, st => by
    simp only [emitS]
    generalize hp : pop st = p
    obtain ⟨s, st0⟩ := p
    dsimp only
    have h1 := Grows.refl (plumbsS X s.pre st0)
    generalize plumbsS X s.pre st0 = st1' at h1 ⊢
    have h1 := h1.need (fasOk st1' (st1'.fas ++ st1'.fasOut)) 49
    generalize need (fasOk st1' (st1'.fas ++ st1'.fasOut)) 49 st1' = st1 at h1 ⊢
    cases hm : X.main with
    | true =>
      cases hc : s.cells with
      | nil => dsimp only; exact h1.push _
      | cons d cs =>
        cases cs with
        | nil => dsimp only; exact h1.push _
        | cons one cs' => dsimp only; exact ((h1.need _ _).put _).put _
    | false =>
      dsimp only
      have h2 := ((h1.trans (grows_need (postOk X st1.sc np (cellsOf loc vs)) 84 st1)).trans
        (grows_retCopies (cell0 s) (Nat.add 2 np) (cellsOf loc vs) _)).trans (grows_plumbs X s.mid _)
      exact (h2.need _ _).put _

/-! ## The deferral -/

/-- The first pass's environment: no frame address's word claimed. -/
def Env.pass1 (E : Env) : Env := { E with Q := False }

theorem EnvOk.pass1 {E : Env} (h : EnvOk E) : EnvOk E.pass1 := ⟨h.pows, h.main, h.fetch, h.le, h.tbl⟩

theorem Sim.pass1 {E : Env} {st : Emit.St} {k : ℕ} (h : Sim E st k) : Sim E.pass1 st k :=
  ⟨h.le, h.run, ⟨h.scope.fp, h.scope.avail, h.scope.loads, fun p b e w hf ↦
    ⟨(h.scope.fa p b e w hf).1, fun hw ↦ (h.scope.fa p b e w hf).2 (Or.inl (hw.resolve_right id))⟩,
    h.scope.bnd⟩, h.pc⟩

/-- The frame addresses `fas` written, read off the scope: the tracked one's word. -/
theorem cellIs_of_fasOk {E : Env} {st : Emit.St} (hsc : ScopeHolds E st.sc) {cp fpc r0 : ℕ}
    (hi : FaInv cp fpc r0 st) (h : fasOk st st.fas = true) : CellIs E.L E.fp cp (.fpg r0) := by
  have h1 := List.all_eq_true.mp h cp hi.1
  obtain ⟨w, hw⟩ := hi.2
  rw [hw] at h1
  dsimp only at h1
  subst h1
  exact (hsc.fa cp fpc r0 true hw).2 (Or.inl rfl)

/-- **An atom statement simulated**: the chain test passed, the atom holds (guarded) and the run
is at the state after it. -/
theorem sim_atomStmt {E : Env} (hE : EnvOk E) (a : Core.Atom) {st fin : Emit.St} {k : ℕ}
    (hs : Sim E st k) (hag : Agrees E fin) (hg : Grows (E.S (.atom a) st) fin)
    (hPa : ∀ p run r0 rs, a = .frameAddr p run → cellsOf E.loc run = r0 :: rs → E.Q →
      CellIs E.L E.fp (cellOf E.loc p) (.fpg r0)) :
    st.chain = [] ∧ AtomStep E a (E.S (.atom a) st) k := by
  have hb : (st.chain.isEmpty && !st.tail) = true :=
    need_true hag ((grows_emitS E.X E.loc E.fs E.np (.atom a) _).trans hg)
  have hc : st.chain = [] := by
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hb
    exact hb.1
  have e := S_atom (E := E) (a := a) hb
  rw [e] at hg ⊢
  have hs0 := sim_pop hs
  have hc0 : (pop st).2.chain = [] := (keeps_pop st).2.2.2.trans hc
  obtain ⟨k1, hk1, hs1, hc1⟩ := sim_plumbs hE (pop st).1.pre hs0 hc0 hag ((grows_emitAtom _ _ _ _ _).trans hg)
  obtain ⟨hh, k2, hk2, hs2, hc2⟩ := sim_emitAtom hE (pop st).1 a hs1 hc1 hag hg hPa
  exact ⟨hc, hh, k2, by omega, hs2, hc2⟩

theorem need_sc (b : Bool) (w : ℕ) (st : Emit.St) : (need b w st).sc = st.sc := by
  cases b <;> rfl

theorem chainOk_sc (s : Core.Stmt) (st : Emit.St) : (Emit.chainOk s st).sc = st.sc := by
  unfold Emit.chainOk
  split
  · exact need_sc _ _ _
  · exact need_sc _ _ _
  · exact need_sc _ _ _

/-- **The first pass**: from a state with the tracked frame address filed and not a frame
address's word claimed, the block's straight-line statements up to its next statement other than
an atom (whose plumbing's test 54 reads it) or its end (test 48) write it: its word. -/
theorem pass1_learn {E : Env} (hE : EnvOk E) (hQ0 : ¬ E.Q) {cp fpc r0 : ℕ} :
    ∀ (ss : List Core.Stmt) {st fin : Emit.St} {k : ℕ}, Sim E st k → st.chain = [] → FaInv cp fpc r0 st →
      Agrees E fin → Grows (E.B ss st) fin → CellIs E.L E.fp cp (.fpg r0)
  | [], st, fin, k, hs, hc, hi, hag, hg => by
    have h45 := need_true hag ((grows_need _ 48 _).trans hg)
    have hg' : Grows (need (fasOk st st.fas) 48 st) fin := by
      have : E.B [] st = need (fasOk st st.fas) 48 st := by
        show need _ 48 (need _ 45 st) = _
        rw [need_eq h45]
      rw [← this]; exact hg
    exact cellIs_of_fasOk hs.scope hi (need_true hag hg')
  | s :: ss, st, fin, k, hs, hc, hi, hag, hg => by
    have hgS : Grows (E.S s st) fin := (grows_emitL _ _ _ _ ss _).trans hg
    by_cases ha : ∃ a, s = .atom a
    · obtain ⟨a, rfl⟩ := ha
      obtain ⟨-, -, k', -, hs', hc'⟩ := sim_atomStmt hE a hs hag hgS (fun _ _ _ _ _ _ hQ ↦ absurd hQ hQ0)
      exact pass1_learn hE hQ0 ss hs' hc' (faInv_atomStmt E a hi) hag hg
    · have hna : ∀ a, s ≠ .atom a := fun a h ↦ ha ⟨a, h⟩
      have hgC : Grows (Emit.chainOk s st) fin := (grows_emitS _ _ _ _ s _).trans hgS
      have hkC : Keeps st (Emit.chainOk s st) := by
        unfold Emit.chainOk at hgC ⊢
        split at hgC
        · rw [need_eq (need_true hag hgC)]; exact ⟨rfl, rfl, rfl, rfl⟩
        · rw [need_eq (need_true hag hgC)]; exact ⟨rfl, rfl, rfl, rfl⟩
        · rw [need_eq (need_true hag hgC)]; exact ⟨rfl, rfl, rfl, rfl⟩
      have hsC : Sim E (Emit.chainOk s st) k := hs.keepsSc hkC (by rw [chainOk_sc]; exact hs.scope)
      have hcC : (Emit.chainOk s st).chain = [] := hkC.2.2.2.trans hc
      have hiC : FaInv cp fpc r0 (Emit.chainOk s st) := (keepFa_chainOk s st).inv hi
      have hs0 := sim_pop hsC
      have hc0 : (pop (Emit.chainOk s st)).2.chain = [] := (keeps_pop _).2.2.2.trans hcC
      have hi0 := (keepFa_pop _).inv hiC
      have hgP : Grows (plumbsS E.X (pop (Emit.chainOk s st)).1.pre (pop (Emit.chainOk s st)).2) fin :=
        (grows_preS E.X E.loc E.fs E.np s hna _).trans hgS
      have hgP' : Grows (need (fasOk (plumbs E.X (pop (Emit.chainOk s st)).1.pre (pop (Emit.chainOk s st)).2)
          (plumbs E.X (pop (Emit.chainOk s st)).1.pre (pop (Emit.chainOk s st)).2).fas) 54
          (plumbs E.X (pop (Emit.chainOk s st)).1.pre (pop (Emit.chainOk s st)).2)) fin := hgP
      obtain ⟨k1, -, hs1, -⟩ := sim_plumbs hE _ hs0 hc0 hag ((grows_need _ _ _).trans hgP')
      exact cellIs_of_fasOk hs1.scope (faInv_plumbs E.X _ hi0) (need_true hag hgP')

/-- The state with frame address `p` newly filed at `(fpc, r0)` (`fileFa`). -/
noncomputable def faNew (st : Emit.St) (p fpc r0 : ℕ) : Emit.St :=
  { st with sc := { st.sc with fa := setF (fpc, r0, false) indexDepth st.sc.fa p }, fas := p :: st.fas }

/-- **What a frame address atom emits**, its code agreeing: its run's first cell `r0`, its base the
frame pointer cell, and either the address already filed at that pair (nothing changes) or filed
new. -/
theorem frameAddr_shape {E : Env} {s : Site} {p : Core.V} {rn : List Core.V} {st fin : Emit.St}
    (hag : Agrees E fin) (hg : Grows (emitAtom E.X E.loc s (.frameAddr p rn) st) fin) :
    ∃ r0 rs, cellsOf E.loc rn = r0 :: rs ∧ fpOk E.X st.sc (cell0 s) = true ∧
      ((∃ w, getF st.sc.fa (cellOf E.loc p) = some (cell0 s, r0, w) ∧
          emitAtom E.X E.loc s (.frameAddr p rn) st = st) ∨
       (getF st.sc.fa (cellOf E.loc p) = none ∧
          emitAtom E.X E.loc s (.frameAddr p rn) st = faNew st (cellOf E.loc p) (cell0 s) r0)) := by
  simp only [emitAtom] at hg ⊢
  generalize hR : cellsOf E.loc rn = R at hg ⊢
  cases R with
  | nil => exact absurd (by obtain ⟨new, ho, -⟩ := hg; rw [ho]; simp [push]) (hag.no_fail 16)
  | cons r0 rs =>
    dsimp only at hg ⊢
    have hb := cond_of_agrees hag hg
    rw [hb] at hg ⊢
    simp only [Bool.cond_true] at hg ⊢
    simp only [Bool.and_eq_true] at hb
    refine ⟨r0, rs, rfl, hb.1, ?_⟩
    unfold Emit.fileFa at hg ⊢
    cases hfa : getF st.sc.fa (cellOf E.loc p) with
    | some v =>
      obtain ⟨b, e, w⟩ := v
      rw [hfa] at hg
      dsimp only at hg ⊢
      have hbe := need_true hag hg
      rw [need_eq hbe]
      simp only [Bool.and_eq_true, Nat.beq_eq] at hbe
      obtain ⟨rfl, rfl⟩ := hbe
      exact Or.inl ⟨w, rfl, rfl⟩
    | none => exact Or.inr ⟨rfl, rfl⟩

/-- **A frame address at a block's head**: its word, which the block writes later, is learnt by
a first pass over the rest of the block (`pass1_learn`, `E.pass1`), unless the scope already files
it at its run (then the scope's promise); then the block holds as its rest does. -/
theorem blockSim_cons_fa {E : Env} (hE : EnvOk E) {Kn : Prop} {p : Core.V} {rn : List Core.V}
    {ss : List Core.Stmt} (hcl : cellOf E.loc p + 1 < 2 ^ indexDepth) (hb : BlockSim E Kn ss) :
    BlockSim E Kn (.atom (.frameAddr p rn) :: ss) := by
  intro st k hK hs hag N hN
  have hag' : Agrees E (E.B ss (E.S (.atom (.frameAddr p rn)) st)) := hag
  have hgS : Grows (E.S (.atom (.frameAddr p rn)) st) (E.B ss (E.S (.atom (.frameAddr p rn)) st)) :=
    grows_emitL _ _ _ _ ss _
  have hb45 : (st.chain.isEmpty && !st.tail) = true :=
    need_true hag' ((grows_emitS E.X E.loc E.fs E.np (.atom (.frameAddr p rn)) _).trans hgS)
  have hc : st.chain = [] := by
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hb45
    exact hb45.1
  have e := S_atom (E := E) (a := .frameAddr p rn) hb45
  have hgA : Grows (emitAtom E.X E.loc (pop st).1 (.frameAddr p rn) (plumbs E.X (pop st).1.pre (pop st).2))
      (E.B ss (E.S (.atom (.frameAddr p rn)) st)) := e ▸ hgS
  have hs0 := sim_pop hs
  have hc0 : (pop st).2.chain = [] := (keeps_pop st).2.2.2.trans hc
  obtain ⟨k1, hk1, hs1, hc1⟩ := sim_plumbs hE (pop st).1.pre hs0 hc0 hag' ((grows_emitAtom _ _ _ _ _).trans hgA)
  obtain ⟨r0, rs, hR, hfp, hshape⟩ := frameAddr_shape hag' hgA
  have hP : E.Q → CellIs E.L E.fp (cellOf E.loc p) (.fpg r0) := by
    rcases hshape with ⟨w, hw, -⟩ | ⟨hnone, heq⟩
    · exact fun hQ ↦ (hs1.scope.fa _ _ _ _ hw).2 (Or.inr hQ)
    · intro _
      have hs' : Sim E.pass1 (emitAtom E.X E.loc (pop st).1 (.frameAddr p rn) (plumbs E.X (pop st).1.pre (pop st).2))
          k1 := by
        rw [heq]
        exact hs1.pass1.keepsSc ⟨rfl, rfl, rfl, rfl⟩
          (hs1.pass1.scope.fileNew (hs1.scope.fpOk hE hfp) (fun h ↦ absurd h id))
      have hi' : FaInv (cellOf E.loc p) (cell0 (pop st).1) r0
          (emitAtom E.X E.loc (pop st).1 (.frameAddr p rn) (plumbs E.X (pop st).1.pre (pop st).2)) := by
        rw [heq]
        refine ⟨List.mem_cons_self, false, ?_⟩
        show getF (setF (cell0 (pop st).1, r0, false) indexDepth _ (cellOf E.loc p)) (cellOf E.loc p) = _
        rw [getF_eq, setF_eq, get_set_eq _ _ _ _ _ hcl]
        simp
      have hc' : (emitAtom E.X E.loc (pop st).1 (.frameAddr p rn) (plumbs E.X (pop st).1.pre (pop st).2)).chain = [] := by
        rw [heq]; exact hc1
      have hag1 : Agrees E.pass1 (E.B ss (E.S (.atom (.frameAddr p rn)) st)) := hag'
      exact pass1_learn hE.pass1 id ss hs' hc' hi' hag1 (by rw [e]; exact Grows.refl _)
  obtain ⟨hh, k2, hk2, hs2, -⟩ := sim_emitAtom hE (pop st).1 (.frameAddr p rn) hs1 hc1 hag' hgA
    (fun p' run' r0' rs' heq' hR' hQ ↦ by
      cases heq'
      rw [hR] at hR'
      cases hR'
      exact hP hQ)
  refine ⟨hh, ?_⟩
  exact hb (E.S _ st) k2 hK (by rw [e]; exact hs2) hag' N hN

end

end LeanVM.Guest.EmitFacts
