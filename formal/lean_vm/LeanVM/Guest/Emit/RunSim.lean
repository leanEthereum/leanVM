/-
  LeanVM.Guest.Emit.RunSim

  The soundness walk of the verified emitter, statement by statement: the run simulates the
  emitter's state, and each statement kind's claim composes into its block's.
-/

module

public import LeanVM.Guest.Emit.Check
public import LeanVM.Guest.Emit.AtomFacts

/-!
# The run simulates the emitter

The emitter (`Emit.emit`) walks a core body threading a state `St`; the soundness walk follows
the run of the machine along the same states. Everything is relative to an environment `Env`:
the function's context `X` and emitter parameters (`loc`, `fs`, `np`), its code, the memory, the
frame, the step bound `Kb`, the call relation and the return continuation; `Env.σ` is the
valuation by the cells (`valOf L fp (cellOf loc)`).

* **`Agrees E st`**: the instructions the state has emitted (`st.out`, last first) are the code's,
  instruction by instruction up to `instrOk`. `emitOk` gives it for the final state, and every
  earlier state's output is a suffix of a later one's (`Grows`), so it holds of every state the
  walk meets (`Agrees.of_grows`); a `fail` is never emitted (`Agrees.no_fail`, `need_of`).
* **`Sim E st k`**: the run is at the state's offset with `k ≤ Kb` steps left, the state's scope
  holds (`ScopeHolds`: its one, zero and frame pointer cells, the instructions it files as
  dominating), and its offset is its output's length.
* **`StmtSim E Kn s`**, a statement's claim: from any state `st` with `Sim E st k`, the facts `Kn`
  holding and the code agreeing with the state after the statement (`emitS … s st`), under any
  continuation `N` the run's arrival at that state gives, the statement holds (`Stmt.Holds`) under
  `E.σ`, with `E.kret` for a return. `BlockSim E Kn ss` is the same for a block (`emitL`,
  `Stmt.HoldsList`), and `ArmsSim` for a `match`'s arms.
* **Composition**: `blockSim_nil`, `blockSim_cons` (a statement's claim and the rest's give the
  block's). Each kind's claim is its own lemma, its arms' `BlockSim` as hypotheses: the tracks'
  step lemmas.

`Kn` is what the walk knows besides the run: the cuts' facts passed (the callees' preconditions
read them), constant along a top-level statement.
-/

namespace LeanVM.Guest.EmitFacts

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
  LeanVM.Guest.Local LeanVM.Guest.Emit

@[expose] public section

/-! ## The environment -/

/-- **What the soundness walk of one function fixes.** -/
structure Env where
  /-- The emitter's context and parameters (`Emit.run`: `loc` from the choices' cells, the frame
  size `fs`, the number of parameters `np`). -/
  X : Emit.Ctx
  loc : Trie ℕ
  fs : ℕ
  np : ℕ
  /-- The function's code. -/
  code : List OffsetInstruction
  /-- The memory and the frame. -/
  κ : ℕ
  L : MemoryImage κ
  fp : K
  /-- The steps left at the function's entry: every state of the walk has at most these. -/
  Kb : ℕ
  /-- The call relation and the return continuation of the body's semantics. -/
  CR : Core.CallRel
  kret : List E → Prop

/-- The valuation of the walk: every value is the word in its cell. -/
noncomputable def Env.σ (E : Env) : Core.Val := valOf E.L E.fp (cellOf E.loc)

/-- The emitter's run of a statement, a block and a `match`'s arms in `E`'s parameters. -/
noncomputable abbrev Env.S (E : Env) : Core.Stmt → Emit.St → Emit.St := emitS E.X E.loc E.fs E.np
noncomputable abbrev Env.B (E : Env) : List Core.Stmt → Emit.St → Emit.St := emitL E.X E.loc E.fs E.np

/-- The static facts every step reads: the powers are powers, `main`'s frame is `1`, the code is
fetched at the entry, the memory is the guest's size. -/
structure EnvOk (E : Env) : Prop where
  pows : E.X.pows.Ok
  main : E.X.main = true → E.fp = 1
  fetch : Fetches guestProgram E.X.entry E.code
  le : E.κ ≤ 32

/-! ## What an emitted instruction says -/

/-- The word a symbolic immediate denotes, in context `X`. -/
def ImmIs (X : Emit.Ctx) (w : E) : Imm → Prop
  | .lit k0 k1 => w = OffsetInstruction.immediateWord k0 k1
  | .gp e => w = ofK (addressOfIndex e)
  | .pc t => w = ofK (addressOfIndex (X.entry + t))
  | .entry f => ∃ e, entryOf X f = some e ∧ w = ofK (addressOfIndex e)
  | .halt => w = ofK (addressOfIndex X.halt)

/-- **What an emitted instruction says of the memory once the run passed it at pc `pc`**, on its
cells (a `JUMP`'s: that its three words are in `K`). -/
def ESem (E : Env) (pc : ℕ) : EInstr → Prop
  | .xor a b c => wd E.L E.fp c = wd E.L E.fp a + wd E.L E.fp b
  | .mul a b c => wd E.L E.fp c = wd E.L E.fp a * wd E.L E.fp b
  | .set o k => ∃ w, E.L.read (E.fp * addressOfIndex o) = some w ∧ ImmIs E.X w k
  | .deref o1 o2 o3 m => Guest.Holds E.L pc E.fp (.deref o1 o2 o3 m)
  | .slot x first d => Guest.Holds E.L pc E.fp (.deref x (E.X.tblBase + first) d .cell)
  | .jump oc od of => (Exec.Atom.jump oc od of).Holds E.L E.fp
  | .keccak m0 m1 m2 m3 t b8 cap out iO oO oC => Guest.Holds E.L pc E.fp (.keccak m0 m1 m2 m3 t b8 cap out iO oO oC)
  | .fail _ => False

/-! ## The scope -/

/-- **The scope holds**: its one, zero and frame pointer cells (when named) hold `1`, `0` and the
frame pointer, and every instruction it files as dominating held, at some pc. -/
structure ScopeHolds (E : Env) (sc : Scope) : Prop where
  one : has sc.one = true → CellIs E.L E.fp sc.one (.gp 0)
  zero : has sc.zero = true → CellIs E.L E.fp sc.zero .zero
  fp : has (fpOf E.X sc) = true → CellIs E.L E.fp (fpOf E.X sc) (.fpg 0)
  avail : ∀ c e, getF sc.avail c = some e → ∃ pc, ESem E pc e

/-! ## Agreement with the code -/

/-- **The state's output is the code's**, instruction by instruction up to `instrOk`. -/
def Agrees (E : Env) (st : Emit.St) : Prop :=
  ∀ (i : ℕ) (e : EInstr), st.out.reverse[i]? = some e →
    ∃ ins : OffsetInstruction, E.code[i]? = some ins ∧ instrOk E.X ins e = true

/-- `st'` comes after `st`: its output extends `st`'s, its offset by as many. -/
def Grows (st st' : Emit.St) : Prop := ∃ new : List EInstr, st'.out = new ++ st.out ∧ st'.pc = st.pc + new.length

/-! ## The run simulates the state -/

/-- **The run is at state `st`** with `k` steps left. -/
structure Sim (E : Env) (st : Emit.St) (k : ℕ) : Prop where
  le : k ≤ E.Kb
  safe : SafeReached guestProgram E.L k ⟨addressOfIndex (E.X.entry + st.pc), E.fp⟩
  scope : ScopeHolds E st.sc
  pc : st.pc = st.out.length

/-- **A statement's claim**: from a state the run simulates, the code agreeing with the state
after it, the statement holds under any continuation the run's arrival there gives. -/
def StmtSim (E : Env) (Kn : Prop) (s : Core.Stmt) : Prop :=
  ∀ st k, Kn → Sim E st k → Agrees E (E.S s st) → ∀ N : Prop, (∀ k', Sim E (E.S s st) k' → N) →
    Core.Stmt.Holds E.CR E.L.read E.σ s N E.kret

/-- **A block's claim.** -/
def BlockSim (E : Env) (Kn : Prop) (ss : List Core.Stmt) : Prop :=
  ∀ st k, Kn → Sim E st k → Agrees E (E.B ss st) → ∀ N : Prop, (∀ k', Sim E (E.B ss st) k' → N) →
    Core.Stmt.HoldsList E.CR E.L.read E.σ ss N E.kret

/-! ## Composition -/

theorem blockSim_nil (E : Env) (Kn : Prop) : BlockSim E Kn [] := by
  intro st k _ hs _ N hN
  exact hN k hs

/-! ## Growth -/

theorem Grows.refl (st : Emit.St) : Grows st st := ⟨[], rfl, rfl⟩

theorem Grows.trans {a b c : Emit.St} (h₁ : Grows a b) (h₂ : Grows b c) : Grows a c := by
  obtain ⟨n₁, h1, p1⟩ := h₁
  obtain ⟨n₂, h2, p2⟩ := h₂
  exact ⟨n₂ ++ n₁, by rw [h2, h1, List.append_assoc], by rw [p2, p1]; simp; omega⟩

/-- An earlier state agrees when a later one does. -/
theorem Agrees.of_grows {E : Env} {st st' : Emit.St} (h : Agrees E st') (hg : Grows st st') : Agrees E st := by
  obtain ⟨new, ho, -⟩ := hg
  intro i e he
  apply h i e
  rw [ho, List.reverse_append]
  have hi : i < st.out.reverse.length := (List.getElem?_eq_some_iff.mp he).1
  rw [List.getElem?_append_left hi]
  exact he

/-- An agreeing state emitted no `fail`. -/
theorem Agrees.no_fail {E : Env} {st : Emit.St} (h : Agrees E st) (w : ℕ) : EInstr.fail w ∉ st.out := by
  intro hm
  obtain ⟨i, he⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr hm)
  obtain ⟨ins, -, hok⟩ := h i _ he
  cases ins <;> simp [instrOk] at hok

/-! ### The emitter's steps only append -/

/-- `st'` has `st`'s output and offset. -/
def Keeps (st st' : Emit.St) : Prop := st'.out = st.out ∧ st'.pc = st.pc

theorem Keeps.grows {st st' : Emit.St} (h : Keeps st st') : Grows st st' := ⟨[], by simp [h.1], by simp [h.2]⟩

theorem Keeps.trans {a b c : Emit.St} (h₁ : Keeps a b) (h₂ : Keeps b c) : Keeps a c :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem keeps_bad1 (st : Emit.St) : Keeps st (bad1 st) := ⟨rfl, rfl⟩
theorem keeps_wrt (c : ℕ) (st : Emit.St) : Keeps st (wrt c st) := ⟨rfl, rfl⟩

theorem keeps_freshW (c : ℕ) (st : Emit.St) : Keeps st (freshW c st) := by
  unfold freshW; cases bit st.may c <;> exact ⟨rfl, rfl⟩

theorem keeps_rdC (c : ℕ) (st : Emit.St) : Keeps st (rdC c st) := by
  unfold rdC; cases bit st.must c <;> exact ⟨rfl, rfl⟩

theorem keeps_freshL : ∀ (cs : List ℕ) (st : Emit.St), Keeps st (freshL cs st)
  | [], _ => ⟨rfl, rfl⟩
  | c :: cs, st => (keeps_freshW c st).trans (keeps_freshL cs (freshW c st))

theorem keeps_rdL : ∀ (cs : List ℕ) (st : Emit.St), Keeps st (rdL cs st)
  | [], _ => ⟨rfl, rfl⟩
  | c :: cs, st => (keeps_rdC c st).trans (keeps_rdL cs (rdC c st))

theorem keeps_wArith (a b c : ℕ) (st : Emit.St) : Keeps st (wArith a b c st) := by
  unfold wArith
  split
  · exact ⟨rfl, rfl⟩
  · exact keeps_freshW _ _
  · exact keeps_freshW _ _
  · exact keeps_freshW _ _
  · exact ⟨rfl, rfl⟩

theorem keeps_wSet (o : ℕ) (k : Imm) (st : Emit.St) : Keeps st (wSet o k st) := by
  unfold wSet; cases bit st.may o <;> cases availSet st.sc o k <;> exact ⟨rfl, rfl⟩

theorem keeps_wDeref (o : ℕ) (st : Emit.St) : Keeps st (wDeref o st) := by
  unfold wDeref; cases bit st.must o <;> cases bit st.may o <;> exact ⟨rfl, rfl⟩

theorem keeps_eff (i : EInstr) (st : Emit.St) : Keeps st (eff i st) := by
  cases i with
  | xor => exact keeps_wArith _ _ _ _
  | mul => exact keeps_wArith _ _ _ _
  | set => exact keeps_wSet _ _ _
  | deref o1 o2 o3 m =>
    cases m
    · exact (keeps_rdC _ _).trans (keeps_wDeref _ _)
    · exact keeps_rdC _ _
    · exact keeps_rdC _ _
  | slot => exact (keeps_rdC _ _).trans (keeps_wDeref _ _)
  | jump => exact ((keeps_rdC _ _).trans (keeps_rdC _ _)).trans (keeps_rdC _ _)
  | keccak => exact (keeps_rdL _ _).trans (keeps_freshL _ _)
  | fail => exact ⟨rfl, rfl⟩

theorem keeps_setAvail (c : ℕ) (i : EInstr) (st : Emit.St) : Keeps st (setAvail c i st) := ⟨rfl, rfl⟩

theorem grows_push (i : EInstr) (st : Emit.St) : Grows st (push i st) := ⟨[i], rfl, by simp [push]⟩

theorem grows_put (i : EInstr) (st : Emit.St) : Grows st (put i st) :=
  (keeps_eff i st).grows.trans (grows_push i _)

theorem grows_need (b : Bool) (w : ℕ) (st : Emit.St) : Grows st (need b w st) := by
  unfold need; cases b
  · exact grows_push _ _
  · exact Grows.refl _

theorem grows_setConst (c k0 k1 : ℕ) (st : Emit.St) : Grows st (setConst c k0 k1 st) := by
  have h := (grows_put (.set c (.lit k0 k1)) st).trans (keeps_setAvail c (.set c (.lit k0 k1)) _).grows
  unfold setConst
  split
  next pc out sites one zr fp av tbl may must bad he =>
    obtain ⟨new, h1, h2⟩ := h
    rw [he] at h1 h2
    exact ⟨new, h1, h2⟩

theorem grows_plumb1 (p : Plumb) (st : Emit.St) : Grows st (plumb1 p st) := by
  cases p with
  | const c k0 k1 => exact grows_setConst c k0 k1 st
  | gp c e => exact (grows_put _ _).trans (keeps_setAvail _ _ _).grows
  | selfFp q o =>
    have h := ((keeps_freshW q st).grows.trans (grows_put (.deref q 0 0 .fp) _)).trans
      (grows_put (.deref q 0 o .cell) _)
    simp only [plumb1]
    obtain ⟨new, h1, h2⟩ := h
    exact ⟨new, h1, h2⟩

theorem grows_plumbs : ∀ (ps : List Plumb) (st : Emit.St), Grows st (plumbs ps st)
  | [], st => Grows.refl st
  | p :: ps, st => (grows_plumb1 p st).trans (grows_plumbs ps (plumb1 p st))

theorem grows_cond {st a b : Emit.St} {c : Bool} (ha : Grows st a) (hb : Grows st b) :
    Grows st (bif c then a else b) := by
  cases c
  · exact hb
  · exact ha

theorem keeps_pop (st : Emit.St) : Keeps st (pop st).2 := by
  unfold pop; cases st.sites <;> exact ⟨rfl, rfl⟩

theorem grows_derefsFrom (nfp : ℕ) : ∀ (o : ℕ) (cs : List ℕ) (st : Emit.St), Grows st (derefsFrom nfp o cs st)
  | _, [], st => Grows.refl st
  | o, _ :: cs, st => (grows_put _ st).trans (grows_derefsFrom nfp (o + 1) cs _)

theorem grows_storesNext (nfp fs : ℕ) : ∀ (o : ℕ) (as : List ℕ) (st : Emit.St), Grows st (storesNext nfp fs o as st)
  | _, [], st => Grows.refl st
  | o, a :: as, st => by
    unfold storesNext
    cases Nat.beq a (Nat.add fs o)
    · exact (grows_put _ st).trans (grows_storesNext nfp fs (o + 1) as _)
    · exact grows_storesNext nfp fs (o + 1) as _

theorem grows_retCopies : ∀ (o : ℕ) (cs : List ℕ) (st : Emit.St), Grows st (retCopies o cs st)
  | _, [], st => Grows.refl st
  | o, c :: cs, st => by
    unfold retCopies
    cases Nat.beq c o
    · exact ((grows_need _ _ st).trans (grows_put _ _)).trans (grows_retCopies (o + 1) cs _)
    · exact grows_retCopies (o + 1) cs _

theorem grows_emitKeccak (ins outs : List ℕ) (iO oO : Bool) (st : Emit.St) :
    Grows st (emitKeccak ins outs iO oO st) := by
  unfold emitKeccak
  split
  · split <;> exact grows_cond (grows_put _ _) (grows_push _ _)
  · exact grows_push _ _

theorem keeps_destW (loc : Trie ℕ) (d : Core.Dest) (st : Emit.St) : Keeps st (destW loc d st) := by
  cases d
  · exact keeps_freshL _ _
  · exact ⟨rfl, rfl⟩

theorem keeps_hintW (loc : Trie ℕ) (h : Core.Hint) (st : Emit.St) : Keeps st (hintW loc h st) := by
  cases h <;> first | exact keeps_destW _ _ _ | exact keeps_freshL _ _ | exact keeps_freshW _ _

theorem grows_emitAtom (X : Emit.Ctx) (loc : Trie ℕ) (s : Site) (a : Core.Atom) (st : Emit.St) :
    Grows st (emitAtom X loc s a st) := by
  cases a with
  | const d x =>
    simp only [emitAtom]
    cases Nat.beq s.form 1
    · exact grows_setConst _ _ _ _
    · exact grows_need _ _ _
  | add d a b =>
    simp only [emitAtom]
    cases Nat.beq s.form 1
    · exact (grows_put _ _).trans (keeps_setAvail _ _ _).grows
    · exact grows_need _ _ _
  | mul d a b =>
    simp only [emitAtom]
    cases Nat.beq s.form 1
    · exact (grows_put _ _).trans (keeps_setAvail _ _ _).grows
    · exact grows_need _ _ _
  | copy d s' =>
    simp only [emitAtom]
    cases Nat.beq (cellOf loc d) (cellOf loc s')
    · exact (grows_need _ _ _).trans (grows_put _ _)
    · exact Grows.refl _
  | load => exact grows_put _ _
  | assertEq a b =>
    simp only [emitAtom]
    cases Nat.beq (cellOf loc a) (cellOf loc b)
    · exact (grows_need _ _ _).trans (grows_put _ _)
    · exact Grows.refl _
  | assertNe x i p =>
    simp only [emitAtom]
    cases Nat.beq s.form 1
    · exact (grows_put _ _).trans (grows_put _ _)
    · exact (grows_put _ _).trans (grows_put _ _)
  | rangeCheck => exact ((grows_put _ _).trans (grows_put _ _)).trans (grows_put _ _)
  | assertInK => exact (grows_need _ _ _).trans (grows_put _ _)
  | keccak => exact grows_emitKeccak _ _ _ _ _
  | frameAddr p run =>
    simp only [emitAtom]
    split
    · exact ((grows_need _ _ _).trans (grows_put _ _)).trans (grows_put _ _)
    · exact grows_push _ _
  | hint h => exact (keeps_hintW _ _ _).grows
  | touch => exact grows_put _ _

end

end LeanVM.Guest.EmitFacts
