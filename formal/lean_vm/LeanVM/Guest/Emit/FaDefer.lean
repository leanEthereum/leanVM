/-
  LeanVM.Guest.Emit.FaDefer

  A frame address's deferral: the word of an `addr()` value the block writes later, learnt by a
  first pass of the walk.
-/

module

public import LeanVM.Guest.Emit.AtomSim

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

theorem keepFa_refl (st : Emit.St) : KeepFa st st := ⟨rfl, rfl⟩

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
  | keccak => exact (keepFa_rdL _ _).trans (keepFa_wDerefL _ _)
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
  cases h <;> first | exact keepFa_destW _ _ _ | exact keepFa_freshL _ _ | exact keepFa_freshW _ _

theorem keepFa_emitKeccak (ins outs : List ℕ) (iO oO : Bool) (st : Emit.St) :
    KeepFa st (emitKeccak ins outs iO oO st) := by
  unfold emitKeccak
  split
  · split
    · exact keepFa_cond (keepFa_put _ _) (keepFa_push _ _)
    · exact keepFa_cond (keepFa_push _ _) (keepFa_push _ _)
  · exact keepFa_push _ _

theorem keepFa_putArith (d : ℕ) (i : EInstr) (st : Emit.St) : KeepFa st (putArith d i st) :=
  keepFa_cond (keepFa_put i st) ((keepFa_put i st).trans (keepFa_setAvail d i _))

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
    · exact ((keepFa_put _ _).trans (keepFa_setAvail _ _ _)).inv hi
    · exact (keepFa_need _ _ _).inv hi
  | add d a b =>
    simp only [emitAtom]
    cases Nat.beq s.form 1
    · exact (keepFa_putArith _ _ _).inv hi
    · exact (keepFa_need _ _ _).inv hi
  | mul d a b =>
    simp only [emitAtom]
    cases Nat.beq s.form 1
    · exact (keepFa_putArith _ _ _).inv hi
    · exact (keepFa_need _ _ _).inv hi
  | copy d s' =>
    simp only [emitAtom]
    cases Nat.beq (cellOf loc d) (cellOf loc s')
    · exact ((keepFa_need _ _ _).trans (keepFa_put _ _)).inv hi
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
  | rangeCheck => exact ((((keepFa_put _ _).trans (keepFa_put _ _)).trans (keepFa_put _ _)).trans
      (keepFa_setAvail _ _ _)).inv hi
  | assertInK => exact ((keepFa_need _ _ _).trans (keepFa_put _ _)).inv hi
  | keccak => exact (keepFa_emitKeccak _ _ _ _ _).inv hi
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

end

end LeanVM.Guest.EmitFacts
