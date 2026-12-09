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
  instruction by instruction up to `instrOk`, and its jump-table obligations (`st.tbl`) hold
  (`SlotHolds`). `emitOk`, `tablesOk` and the jump table give it for the final state, and every
  earlier state's output and obligations are suffixes of a later one's (`Grows`, every emitter
  step: `grows_emitS`, `grows_emitL`, `grows_emitArms`), so it holds of every state the walk meets
  (`Agrees.of_grows`); a `fail` is never emitted (`Agrees.no_fail`).
* **`Sim E st k`**: the run is at the state's offset with `k ≤ Kb` steps left, the state's scope
  holds (`ScopeHolds`: its one, zero and frame pointer cells, the instructions it files as
  dominating), and its offset is its output's length.
* **`StmtSim E Kn s`**, a statement's claim: from any state `st` with `Sim E st k`, the facts
  `Kn` holding and the code agreeing with the state after the statement (`emitS … s st`), under
  any continuation `N` the run's arrival at that state gives, the statement holds under `E.σ`, with
  `E.kret` for a return, its frame address and load atoms guarded by `E.Q` (`HoldsQ`, the core's
  `Stmt.Holds` at `Q := True`, `holdsQ_true`). `BlockSim E Kn ss` is the same for a block
  (`emitL`, `HoldsListQ`). A frame address's relation reads its word, which the block writes later:
  its claim walks the rest of the block once with `E.Q := False` to learn it.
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
  /-- The `KECCAK` table the walk reads (`rd`). -/
  R : KeccakRows
  fp : K
  /-- The steps left at the function's entry: every state of the walk has at most these. -/
  Kb : ℕ
  /-- The call relation and the return continuation of the body's semantics. -/
  CR : Core.CallRel
  kret : List E → Prop
  /-- Whether the frame address and load atoms' relations are claimed (`HoldsQ`), and every
  frame address the scope records holds its word (`ScopeHolds.fa`): `True` but in the first pass
  of a frame address's deferral. -/
  Q : Prop

/-- The valuation of the walk: every value is the word in its cell. -/
noncomputable def Env.σ (E : Env) : Core.Val := valOf E.L E.fp (cellOf E.loc)

/-- The reader of the walk: the memory and the `KECCAK` table `R` (`rdG`). -/
noncomputable abbrev Env.rd (E : Env) : Core.Reader := rdG E.L E.R

/-- The emitter's run of a statement, a block and a `match`'s arms in `E`'s parameters. -/
noncomputable abbrev Env.S (E : Env) (s : Core.Stmt) (st : Emit.St) : Emit.St :=
  emitS E.X E.loc E.fs E.np s (chainOk s st)
noncomputable abbrev Env.B (E : Env) : List Core.Stmt → Emit.St → Emit.St := emitL E.X E.loc E.fs E.np

/-- The static facts every step reads: the powers are powers, `main`'s frame is `1`, the code is
fetched at the entry, the memory is the guest's size. -/
structure EnvOk (E : Env) : Prop where
  pows : E.X.pows.Ok
  main : E.X.main = true → E.fp = 1
  fetch : Fetches guestProgram E.X.entry E.code
  le : E.κ ≤ 32
  /-- `E.R` is a `KECCAK` table of the memory, the one `E.rd` reads. -/
  tbl : KeccakTable guestProgram E.L E.R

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
  | .xor a b c => Guest.Holds E.L pc E.fp (.xor a b c)
  | .mul a b c => Guest.Holds E.L pc E.fp (.mul a b c)
  | .set o k => ∃ w, E.L.read (E.fp * addressOfIndex o) = some w ∧ ImmIs E.X w k
  | .deref o1 o2 o3 m => Guest.Holds E.L pc E.fp (.deref o1 o2 o3 m)
  | .slot x first d => Guest.Holds E.L pc E.fp (.deref x (E.X.tblBase + first) d .cell)
  | .jump oc od of => (Exec.Atom.jump oc od of).Holds E.L E.rd E.fp
  | .keccak m0 m1 m2 m3 m4 m5 r b8 tok out imm f =>
    KeccakRowHolds E.L E.rd E.fp m0 m1 m2 m3 m4 m5 r b8 tok out imm f
  | .fail _ => False

/-! ## The scope -/

/-- **The scope holds**: its self frame pointer cell (when named) holds the frame pointer; every
instruction it files as dominating held, at some pc; every `DEREF` of mode `cell` it files under
its frame side held; and every frame address it records has a base cell holding the frame
pointer, and, once written, the address `fp·g^e`. -/
structure ScopeHolds (E : Env) (sc : Scope) : Prop where
  fp : has sc.fp = true → CellIs E.L E.fp sc.fp (.fpg 0)
  avail : ∀ c e, getF sc.avail c = some e → ∃ pc, ESem E pc e
  loads : ∀ d l, getF sc.loads d = some l → ∀ q ∈ l, ∃ pc, ESem E pc (.deref q.1 q.2 d .cell)
  fa : ∀ p b e w, getF sc.fa p = some (b, e, w) →
    CellIs E.L E.fp b (.fpg 0) ∧ (w = true ∨ E.Q → CellIs E.L E.fp p (.fpg e))
  bnd : ∀ c n, getF sc.bnd c = some n → ∃ e < n, CellIs E.L E.fp c (.gp e)

/-! ## Agreement with the code -/

/-- **A jump-table obligation holds**: slot `s` of the tables (from their base) holds `g^pc` of
the target `t` names. -/
def SlotHolds (E : Env) (p : ℕ × Imm) : Prop :=
  ∃ pc, slotTgt E.X p.2 = some pc ∧ E.L.read (addressOfIndex (E.X.tblBase + p.1)) = some (ofK (addressOfIndex pc))

/-- **The state's output is the code's**, instruction by instruction up to `instrOk`, and its
jump-table obligations hold. -/
def Agrees (E : Env) (st : Emit.St) : Prop :=
  (∀ (i : ℕ) (e : EInstr), st.out.reverse[i]? = some e →
    ∃ ins : OffsetInstruction, E.code[i]? = some ins ∧ instrOk E.X ins e = true) ∧
  ∀ p ∈ st.tbl, SlotHolds E p

/-- `st'` comes after `st`: its output extends `st`'s, its offset by as many, and its jump-table
obligations extend `st`'s. -/
def Grows (st st' : Emit.St) : Prop :=
  ∃ new : List EInstr, st'.out = new ++ st.out ∧ st'.pc = st.pc + new.length ∧ ∃ t, st'.tbl = t ++ st.tbl

/-! ## The run simulates the state -/

/-- **The run at an arm's end of a chained `match`** (`St.chain = [jn, fp, one, tJ, xc, nf]`),
`k` steps left: at offset `w`, the code reads the next table's slot (`SLOT xc nf en`) and jumps
there (`JUMP one en fp`), the chain's join cell holds `g^(entry + tJ)`, its one cell `1` and its
frame pointer cell the frame pointer. -/
def ChainAt (E : Env) (ch : List ℕ) (k : ℕ) : Prop :=
  match ch with
  | [jn, fp, one, tJ, xc, nf] => ∃ w en, SafeReached guestProgram E.L k ⟨addressOfIndex (E.X.entry + w), E.fp⟩ ∧
      (∃ i, E.code[w]? = some i ∧ instrOk E.X i (.slot xc nf en) = true) ∧
      (∃ i, E.code[w + 1]? = some i ∧ instrOk E.X i (.jump one en fp) = true) ∧
      CellIs E.L E.fp jn (.gp (E.X.entry + tJ)) ∧ CellIs E.L E.fp one (.gp 0) ∧ CellIs E.L E.fp fp (.fpg 0)
  | _ => False

/-- **Where the run is at state `st`**, `k` steps left: at the state's offset, or, a chain pending,
at an arm's end jumping into the next `match` (`ChainAt`). -/
def RunAt (E : Env) (st : Emit.St) (k : ℕ) : Prop :=
  match st.chain with
  | [] => SafeReached guestProgram E.L k ⟨addressOfIndex (E.X.entry + st.pc), E.fp⟩
  | ch => ChainAt E ch k

/-- **The run is at state `st`** with `k` steps left. -/
structure Sim (E : Env) (st : Emit.St) (k : ℕ) : Prop where
  le : k ≤ E.Kb
  run : RunAt E st k
  scope : ScopeHolds E st.sc
  pc : st.pc = st.out.length

theorem Sim.safe {E : Env} {st : Emit.St} {k : ℕ} (h : Sim E st k) (hc : st.chain = []) :
    SafeReached guestProgram E.L k ⟨addressOfIndex (E.X.entry + st.pc), E.fp⟩ := by
  have := h.run
  unfold RunAt at this
  rw [hc] at this
  exact this

theorem RunAt.of_safe {E : Env} {st : Emit.St} {k : ℕ} (hc : st.chain = [])
    (h : SafeReached guestProgram E.L k ⟨addressOfIndex (E.X.entry + st.pc), E.fp⟩) : RunAt E st k := by
  unfold RunAt
  rw [hc]
  exact h

/-! ## Guarded relations -/

/-- An atom's relation, a frame address's and a load's only under `Q`: they read a frame address's
word, which the walk learns later in the block (the first pass of a frame address's deferral runs
with `Q := False`). -/
def atomQ (Q : Prop) (rd : Core.Reader) (σ : Core.Val) : Core.Atom → Prop
  | .frameAddr p rn => Q → (Core.Atom.frameAddr p rn).Holds rd σ
  | .load d p off => Q → (Core.Atom.load d p off).Holds rd σ
  | a => a.Holds rd σ

mutual
/-- **`Core.Stmt.Holds` with the atoms guarded by `atomQ Q`.** -/
def HoldsQ (Q : Prop) (C : Core.CallRel) (rd : Core.Reader) (σ : Core.Val) :
    Core.Stmt → Prop → (List E → Prop) → Prop
  | .atom a, next, _ => atomQ Q rd σ a ∧ next
  | .ite c z n, next, kret =>
      IsInK (σ c) ∧ (σ c = 0 → HoldsListQ Q C rd σ z next kret) ∧
        (σ c ≠ 0 → HoldsListQ Q C rd σ n next kret)
  | .match_ x arms, next, kret => HoldsArmsQ Q C rd σ x 0 arms next kret
  | .call f args rets, next, _ => C f (args.map σ) (rets.map σ) ∧ next
  | .callIf c f args, next, _ => IsInK (σ c) ∧ (σ c ≠ 0 → C f (args.map σ) []) ∧ next
  | .dispatch x fs args rets, next, _ =>
      (∃ (j : ℕ) (h : j < fs.length), σ x = ofK (addressOfIndex j) ∧ C fs[j] (args.map σ)
          (rets.map σ)) ∧
        next
  | .ret vs, _, kret => kret (vs.map σ)

/-- A block, guarded. -/
def HoldsListQ (Q : Prop) (C : Core.CallRel) (rd : Core.Reader) (σ : Core.Val) :
    List Core.Stmt → Prop → (List E → Prop) → Prop
  | [], next, _ => next
  | s :: ss, next, kret => HoldsQ Q C rd σ s (HoldsListQ Q C rd σ ss next kret) kret

/-- A `match`'s arms, guarded. -/
def HoldsArmsQ (Q : Prop) (C : Core.CallRel) (rd : Core.Reader) (σ : Core.Val) (x : Core.V) :
    ℕ → List (List Core.Stmt) → Prop → (List E → Prop) → Prop
  | _, [], _, _ => False
  | j, a :: as, next, kret =>
      (σ x = ofK (addressOfIndex j) ∧ HoldsListQ Q C rd σ a next kret) ∨
        HoldsArmsQ Q C rd σ x (j + 1) as next kret
end

theorem atomQ_of_holds {Q : Prop} {rd : Core.Reader} {σ : Core.Val} {a : Core.Atom} (h : a.Holds rd σ) :
    atomQ Q rd σ a := by
  cases a <;> first | exact h | exact fun _ ↦ h

theorem atomQ_true {rd : Core.Reader} {σ : Core.Val} (a : Core.Atom) : atomQ True rd σ a ↔ a.Holds rd σ := by
  cases a <;> simp [atomQ]

section QTrue

variable {C : Core.CallRel} {rd : Core.Reader} {σ : Core.Val}

mutual
/-- **Unguarded, the guarded relation is the core's.** -/
theorem holdsQ_true : ∀ (s : Core.Stmt) (next : Prop) (kret : List E → Prop),
    HoldsQ True C rd σ s next kret ↔ Core.Stmt.Holds C rd σ s next kret
  | .atom a, next, kret => by
    simp only [HoldsQ, Core.Stmt.Holds, atomQ_true]
  | .ite c z n, next, kret => by
    simp only [HoldsQ, Core.Stmt.Holds, holdsListQ_true z, holdsListQ_true n]
  | .match_ x arms, next, kret => by
    simp only [HoldsQ, Core.Stmt.Holds]
    exact holdsArmsQ_true x 0 arms next kret
  | .call f args rets, next, kret => by simp only [HoldsQ, Core.Stmt.Holds]
  | .callIf c f args, next, kret => by simp only [HoldsQ, Core.Stmt.Holds]
  | .dispatch x fs args rets, next, kret => by simp only [HoldsQ, Core.Stmt.Holds]
  | .ret vs, next, kret => by simp only [HoldsQ, Core.Stmt.Holds]

theorem holdsListQ_true : ∀ (ss : List Core.Stmt) (next : Prop) (kret : List E → Prop),
    HoldsListQ True C rd σ ss next kret ↔ Core.Stmt.HoldsList C rd σ ss next kret
  | [], next, kret => by simp only [HoldsListQ, Core.Stmt.HoldsList]
  | s :: ss, next, kret => by
    simp only [HoldsListQ, Core.Stmt.HoldsList, holdsListQ_true ss next kret]
    exact holdsQ_true s _ kret

theorem holdsArmsQ_true (x : Core.V) : ∀ (j : ℕ) (arms : List (List Core.Stmt)) (next : Prop)
    (kret : List E → Prop), HoldsArmsQ True C rd σ x j arms next kret ↔ Core.Stmt.HoldsArms C rd σ x j arms next kret
  | j, [], next, kret => by simp only [HoldsArmsQ, Core.Stmt.HoldsArms]
  | j, a :: as, next, kret => by
    simp only [HoldsArmsQ, Core.Stmt.HoldsArms, holdsListQ_true a next kret, holdsArmsQ_true x (j + 1) as next kret]
end

end QTrue

/-! ## The claims -/

/-- **A statement's claim**, its frame address and load atoms guarded by `Q`: from a state the run
simulates, the code agreeing with the state after it, the statement holds under any continuation
the run's arrival there gives. -/
def StmtSim (E : Env) (Kn : Prop) (s : Core.Stmt) : Prop :=
  ∀ st k, Kn → Sim E st k → Agrees E (E.S s st) → ∀ N : Prop, (∀ k', Sim E (E.S s st) k' → N) →
    HoldsQ E.Q E.CR E.rd E.σ s N E.kret

/-- **A block's claim.** -/
def BlockSim (E : Env) (Kn : Prop) (ss : List Core.Stmt) : Prop :=
  ∀ st k, Kn → Sim E st k → Agrees E (E.B ss st) → ∀ N : Prop, (∀ k', Sim E (E.B ss st) k' → N) →
    HoldsListQ E.Q E.CR E.rd E.σ ss N E.kret

/-! ## Growth -/

theorem Grows.refl (st : Emit.St) : Grows st st := ⟨[], rfl, rfl, [], rfl⟩

theorem Grows.trans {a b c : Emit.St} (h₁ : Grows a b) (h₂ : Grows b c) : Grows a c := by
  obtain ⟨n₁, h1, p1, t₁, q1⟩ := h₁
  obtain ⟨n₂, h2, p2, t₂, q2⟩ := h₂
  exact ⟨n₂ ++ n₁, by rw [h2, h1, List.append_assoc], by rw [p2, p1]; simp; omega, t₂ ++ t₁,
    by rw [q2, q1, List.append_assoc]⟩

/-- An earlier state agrees when a later one does. -/
theorem Agrees.of_grows {E : Env} {st st' : Emit.St} (h : Agrees E st') (hg : Grows st st') : Agrees E st := by
  obtain ⟨new, ho, -, t, ht⟩ := hg
  refine ⟨fun i e he ↦ h.1 i e ?_, fun p hp ↦ h.2 p (by rw [ht]; exact List.mem_append_right _ hp)⟩
  rw [ho, List.reverse_append]
  have hi : i < st.out.reverse.length := (List.getElem?_eq_some_iff.mp he).1
  rw [List.getElem?_append_left hi]
  exact he

/-- An agreeing state emitted no `fail`. -/
theorem Agrees.no_fail {E : Env} {st : Emit.St} (h : Agrees E st) (w : ℕ) : EInstr.fail w ∉ st.out := by
  intro hm
  obtain ⟨i, he⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr hm)
  obtain ⟨ins, -, hok⟩ := h.1 i _ he
  cases ins <;> simp [instrOk] at hok

/-- `need b` before a state an agreeing one grows from: `b` held. -/
theorem need_true {E : Env} {b : Bool} {w : ℕ} {st st' : Emit.St} (hag : Agrees E st')
    (hg : Grows (need b w st) st') : b = true := by
  cases b
  · obtain ⟨new, ho, -⟩ := hg
    exact absurd (by rw [ho]; simp [need, push]) (hag.no_fail w)
  · rfl

/-- `need` that passed is the state itself. -/
theorem need_eq {b : Bool} {w : ℕ} {st : Emit.St} (h : b = true) : need b w st = st := by
  subst h; rfl

/-! ### The emitter's steps only append -/

/-- `st'` has `st`'s output and offset. -/
def Keeps (st st' : Emit.St) : Prop :=
  st'.out = st.out ∧ st'.pc = st.pc ∧ st'.tbl = st.tbl ∧ st'.chain = st.chain

theorem Keeps.grows {st st' : Emit.St} (h : Keeps st st') : Grows st st' :=
  ⟨[], by simp [h.1], by simp [h.2.1], [], by simp [h.2.2.1]⟩

theorem Keeps.trans {a b c : Emit.St} (h₁ : Keeps a b) (h₂ : Keeps b c) : Keeps a c :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.trans h₁.2.2.2⟩

theorem keeps_freshW (c : ℕ) (st : Emit.St) : Keeps st (freshW c st) := by
  unfold freshW; cases has c <;> cases bit st.may c <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_rdC (c : ℕ) (st : Emit.St) : Keeps st (rdC c st) := by
  unfold rdC; cases bit st.must c <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_freshL : ∀ (cs : List ℕ) (st : Emit.St), Keeps st (freshL cs st)
  | [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | c :: cs, st => (keeps_freshW c st).trans (keeps_freshL cs (freshW c st))

theorem keeps_rdL : ∀ (cs : List ℕ) (st : Emit.St), Keeps st (rdL cs st)
  | [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | c :: cs, st => (keeps_rdC c st).trans (keeps_rdL cs (rdC c st))

theorem keeps_wArith (a b c : ℕ) (st : Emit.St) : Keeps st (wArith a b c st) := by
  unfold wArith
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact keeps_freshW _ _
  · exact keeps_freshW _ _
  · exact keeps_freshW _ _
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_wSet (o : ℕ) (k : Imm) (st : Emit.St) : Keeps st (wSet o k st) := by
  unfold wSet; cases bit st.must o <;> cases bit st.may o <;> cases availSet st.sc o k <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_wDeref (o : ℕ) (st : Emit.St) : Keeps st (wDeref o st) := by
  unfold wDeref; cases bit st.must o <;> cases bit st.may o <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_wDerefL : ∀ (cs : List ℕ) (st : Emit.St), Keeps st (wDerefL cs st)
  | [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | c :: cs, st => (keeps_wDeref c st).trans (keeps_wDerefL cs (wDeref c st))

theorem keeps_kTok (f : LeanVM.Semantics.KeccakFlags) (t : ℕ) (st : Emit.St) : Keeps st (kTok f t st) := by
  unfold kTok
  cases f.linked
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact keeps_rdC _ _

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
  | slot => exact (keeps_rdC _ _).trans (keeps_freshW _ _)
  | jump => exact ((keeps_rdC _ _).trans (keeps_rdC _ _)).trans (keeps_rdC _ _)
  | keccak => exact ((keeps_rdL _ _).trans (keeps_kTok _ _ _)).trans (keeps_wDerefL _ _)
  | fail => exact ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_setAvail (c : ℕ) (i : EInstr) (st : Emit.St) : Keeps st (setAvail c i st) := ⟨rfl, rfl, rfl, rfl⟩

/-- Filing an instruction, or not, keeps the output and the offset. -/
theorem keeps_fileUnless (u : Bool) (c : ℕ) (i : EInstr) (st : Emit.St) : Keeps st (fileUnless u c i st) := by
  cases u <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_fileBnd (c n : ℕ) (st : Emit.St) : Keeps st (fileBnd c n st) := ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_fileRange (X : Emit.Ctx) (x k : ℕ) (st : Emit.St) : Keeps st (fileRange X x k st) := by
  unfold fileRange
  split
  · cases Nat.blt _ (2 ^ 32)
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact keeps_fileBnd _ _ _
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_copyBnd (d s : ℕ) (st : Emit.St) : Keeps st (copyBnd d s st) := by
  unfold copyBnd
  split
  · exact keeps_fileBnd _ _ _
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_filePost (r : ℕ) (cs : List ℕ) : ∀ (ps : List (ℕ × ℕ)) (st : Emit.St), Keeps st (filePost r cs ps st)
  | [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | _ :: ps, st => by
    rw [filePost_cons]
    refine Keeps.trans ?_ (keeps_filePost r cs ps _)
    cases Nat.ble _ _ && Nat.blt _ _
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact keeps_fileBnd _ _ st

theorem grows_push (i : EInstr) (st : Emit.St) : Grows st (push i st) := ⟨[i], rfl, by simp [push], [], rfl⟩

theorem keeps_fileLoad (i : EInstr) (st : Emit.St) : Keeps st (fileLoad i st) := by
  cases i with
  | deref o1 o2 o3 m => cases m <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | _ => exact ⟨rfl, rfl, rfl, rfl⟩

theorem put_out (i : EInstr) (st : Emit.St) : (put i st).out = i :: st.out := by
  unfold put
  rw [(keeps_fileLoad i _).1]
  show i :: (eff i st).out = i :: st.out
  rw [(keeps_eff i st).1]

theorem put_pc (i : EInstr) (st : Emit.St) : (put i st).pc = st.pc + 1 := by
  unfold put
  rw [(keeps_fileLoad i _).2.1]
  show (eff i st).pc + 1 = st.pc + 1
  rw [(keeps_eff i st).2.1]

theorem put_chain (i : EInstr) (st : Emit.St) : (put i st).chain = st.chain := by
  unfold put
  rw [(keeps_fileLoad i _).2.2.2]
  show (eff i st).chain = st.chain
  rw [(keeps_eff i st).2.2.2]

theorem grows_put (i : EInstr) (st : Emit.St) : Grows st (put i st) :=
  ((keeps_eff i st).grows.trans (grows_push i _)).trans (keeps_fileLoad i _).grows

theorem grows_need (b : Bool) (w : ℕ) (st : Emit.St) : Grows st (need b w st) := by
  unfold need; cases b
  · exact grows_push _ _
  · exact Grows.refl _

theorem grows_setConst (u : Bool) (c k0 k1 : ℕ) (st : Emit.St) : Grows st (setConst u c k0 k1 st) :=
  (grows_put (.set c (.lit k0 k1)) st).trans (keeps_fileUnless u c (.set c (.lit k0 k1)) _).grows

/-- A state with the output, offset and obligations of one `st` grows to grows to it. -/
theorem Grows.congr {st a b : Emit.St} (h : Grows st a) (h1 : b.out = a.out) (h2 : b.pc = a.pc)
    (h3 : b.tbl = a.tbl) : Grows st b := by
  obtain ⟨new, o, p, t, q⟩ := h
  exact ⟨new, h1.trans o, h2.trans p, t, h3.trans q⟩

/-- A state with the output, offset and obligations of `a` grows as `a` does. -/
theorem Grows.congr_left {a b fin : Emit.St} (h : Grows b fin) (h1 : b.out = a.out) (h2 : b.pc = a.pc)
    (h3 : b.tbl = a.tbl) : Grows a fin := by
  obtain ⟨new, o, p, t, q⟩ := h
  exact ⟨new, by rw [o, h1], by rw [p, h2], t, by rw [q, h3]⟩

theorem grows_emitFa (X : Emit.Ctx) (src k p : ℕ) (st : Emit.St) : Grows st (emitFa X src k p st) := by
  unfold emitFa
  split
  · exact Grows.congr ((((Grows.refl st).trans (grows_need _ 19 st)).trans (grows_put (.mul src k p) _)).trans
      (keeps_setAvail p (.mul src k p) _).grows) rfl rfl rfl
  · exact grows_push _ _

theorem grows_plumb1 (X : Emit.Ctx) (p : Plumb) (st : Emit.St) : Grows st (plumb1 X p st) := by
  cases p with
  | const c k0 k1 => exact grows_setConst false c k0 k1 st
  | gp c e => exact (grows_put _ _).trans (keeps_setAvail _ _ _).grows
  | selfFp q o =>
    have h := ((keeps_freshW q st).grows.trans (grows_put (.deref q 0 0 .fp) _)).trans
      (grows_put (.deref q 0 o .cell) _)
    simp only [plumb1]
    exact Grows.congr h rfl rfl rfl
  | fa src k p => exact grows_emitFa X src k p st

theorem grows_plumbs (X : Emit.Ctx) : ∀ (ps : List Plumb) (st : Emit.St), Grows st (plumbs X ps st)
  | [], st => Grows.refl st
  | p :: ps, st => (grows_plumb1 X p st).trans (grows_plumbs X ps (plumb1 X p st))

theorem grows_plumbsS (X : Emit.Ctx) (ps : List Plumb) (st : Emit.St) : Grows st (plumbsS X ps st) :=
  (grows_plumbs X ps st).trans (grows_need _ _ _)

theorem grows_cond {st a b : Emit.St} {c : Bool} (ha : Grows st a) (hb : Grows st b) :
    Grows st (bif c then a else b) := by
  cases c
  · exact hb
  · exact ha

theorem keeps_pop (st : Emit.St) : Keeps st (pop st).2 := by
  unfold pop; cases st.sites <;> exact ⟨rfl, rfl, rfl, rfl⟩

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

theorem grows_retCopies (one : ℕ) : ∀ (o : ℕ) (cs : List ℕ) (st : Emit.St), Grows st (retCopies one o cs st)
  | _, [], st => Grows.refl st
  | o, c :: cs, st => by
    unfold retCopies
    cases Nat.beq c o
    · exact ((grows_need _ _ st).trans (grows_put _ _)).trans (grows_retCopies one (o + 1) cs _)
    · exact grows_retCopies one (o + 1) cs _

theorem grows_emitKeccak (msgs : List ℕ) (tok : ℕ) (outs : List ℕ) (imm : ℕ)
    (f : LeanVM.Semantics.KeccakFlags) (st : Emit.St) : Grows st (emitKeccak msgs tok outs imm f st) := by
  unfold emitKeccak
  split
  · exact grows_cond (grows_put _ _) (grows_push _ _)
  · exact grows_push _ _

theorem keeps_destW (loc : Trie ℕ) (d : Core.Dest) (st : Emit.St) : Keeps st (destW loc d st) := by
  cases d
  · exact keeps_freshL _ _
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_hintW (loc : Trie ℕ) (h : Core.Hint) (st : Emit.St) : Keeps st (hintW loc h st) := by
  cases h <;>
    first | exact keeps_destW _ _ _ | exact keeps_freshL _ _ | exact keeps_freshW _ _ | exact ⟨rfl, rfl, rfl, rfl⟩

theorem grows_fileFa (p fpc r0 : ℕ) (st : Emit.St) : Grows st (fileFa p fpc r0 st) := by
  unfold fileFa
  split
  · exact grows_need _ _ _
  · exact Keeps.grows ⟨rfl, rfl, rfl, rfl⟩

theorem grows_putArith (u : Bool) (d : ℕ) (i : EInstr) (st : Emit.St) : Grows st (putArith u d i st) :=
  grows_cond (grows_put i st) ((grows_put i st).trans (keeps_fileUnless u d i _).grows)

theorem grows_emitAtom (X : Emit.Ctx) (loc : Trie ℕ) (s : Site) (a : Core.Atom) (st : Emit.St) :
    Grows st (emitAtom X loc s a st) := by
  cases a with
  | const d x =>
    simp only [emitAtom]
    cases Nat.beq s.form 1
    · exact grows_setConst _ _ _ _ _
    · exact grows_need _ _ _
  | add d a b =>
    simp only [emitAtom]
    cases Nat.beq s.form 1
    · exact grows_putArith _ _ _ _
    · exact grows_need _ _ _
  | mul d a b =>
    simp only [emitAtom]
    cases Nat.beq s.form 1
    · exact grows_putArith _ _ _ _
    · exact grows_need _ _ _
  | copy d s' =>
    simp only [emitAtom]
    cases Nat.beq (cellOf loc d) (cellOf loc s')
    · exact ((grows_need _ _ _).trans (grows_put _ _)).trans (keeps_copyBnd _ _ _).grows
    · exact Grows.refl _
  | load d p off =>
    simp only [emitAtom]
    cases Nat.beq s.form 1 <;> cases Nat.beq s.form 2 <;> simp only [Bool.cond_true, Bool.cond_false]
    · exact grows_put _ _
    · split
      · exact grows_put _ _
      · exact grows_push _ _
    · exact grows_need _ _ _
    · exact grows_need _ _ _
  | assertEq a b => exact (grows_need _ _ _).trans (grows_put _ _)
  | assertNe x i p =>
    simp only [emitAtom]
    cases Nat.beq s.form 1
    · exact ((grows_put _ _).trans (grows_push _ _)).trans (keeps_setAvail _ _ _).grows
    · exact ((grows_put _ _).trans (grows_put _ _)).trans (keeps_setAvail _ _ _).grows
  | rangeCheck => exact ((((grows_put _ _).trans (grows_put _ _)).trans (grows_put _ _)).trans
      (keeps_setAvail _ _ _).grows).trans (keeps_fileRange _ _ _ _).grows
  | assertInK => exact (grows_need _ _ _).trans (grows_put _ _)
  | keccak => exact grows_emitKeccak _ _ _ _ _ _
  | frameAddr p run =>
    simp only [emitAtom]
    split
    · exact grows_cond (grows_fileFa _ _ _ _) (grows_push _ _)
    · exact grows_push _ _
  | hint h => exact (keeps_hintW _ _ _).grows
  | touch => exact grows_put _ _

theorem keeps_withSc (st : Emit.St) (sc : Scope) : Keeps st { st with sc := sc } := ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_fork (sc0 : Scope) (ent st : Emit.St) : Keeps st (fork sc0 ent st) := ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_join2 (sc0 : Scope) (other st : Emit.St) : Keeps st (join2 sc0 other st) := ⟨rfl, rfl, rfl, rfl⟩

theorem Grows.put {st t : Emit.St} (h : Grows st t) (i : EInstr) : Grows st (put i t) := h.trans (grows_put i t)

theorem Grows.push {st t : Emit.St} (h : Grows st t) (i : EInstr) : Grows st (push i t) := h.trans (grows_push i t)

theorem Grows.need {st t : Emit.St} (h : Grows st t) (b : Bool) (w : ℕ) : Grows st (need b w t) :=
  h.trans (grows_need b w t)

/-- A state with its jump-table obligations extended. -/
theorem grows_tbl (st : Emit.St) (t : List (ℕ × Imm)) (h : ∃ u, t = u ++ st.tbl) : Grows st { st with tbl := t } := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨[], by simp, by simp, u, rfl⟩

theorem entriesObl_ext : ∀ (first : ℕ) (fs : List FnId) (t : List (ℕ × Imm)), ∃ u, entriesObl first fs t = u ++ t
  | _, [], t => ⟨[], rfl⟩
  | first, f :: fs, t => by
    obtain ⟨u, hu⟩ := entriesObl_ext (first + 1) fs ((first, .entry f) :: t)
    exact ⟨u ++ [(first, .entry f)], by simp only [entriesObl, Nat.succ_eq_add_one]; rw [hu]; simp⟩

theorem grows_emitCall (form : ℕ) (f : FnId) (nfp en oc : ℕ) (args rets : List ℕ) (st : Emit.St) :
    Grows st (emitCall form f nfp en oc args rets st) := by
  have hZ := (((Grows.refl st).need (has oc) 51).put (.set en (.entry f))).trans (keeps_freshW nfp _).grows
    |>.trans (grows_derefsFrom nfp 2 args _)
  have hY := grows_cond (c := Nat.beq (Nat.land form 1) 1) (hZ.put (.deref nfp (Nat.add 2 args.length) nfp .cell)) hZ
  have hX := grows_cond (c := Nat.beq (Nat.land form 2) 2)
    ((hY.put (.deref nfp 1 1 .cell)).put (.deref nfp 0 0 .cell)) ((hY.put (.deref nfp 1 0 .fp)).put (.deref nfp 0 0 .pc))
  exact (hX.put (.jump oc en nfp)).trans (grows_derefsFrom nfp (Nat.add 2 args.length) rets _)

theorem grows_emitTail (X : Emit.Ctx) (fs : ℕ) (f : FnId) (mid : List Plumb) (scale nfp en fpc oc : ℕ)
    (args : List ℕ) (st : Emit.St) : Grows st (emitTail X fs f mid scale nfp en fpc oc args st) := by
  have hZ := ((((Grows.refl st).need (fpOk X st.sc fpc && has oc) 60).put (.set scale (.gp fs))).put
    (.mul fpc scale nfp)).trans (grows_plumbs X mid _) |>.put (.set en (.entry f))
    |>.trans (grows_storesNext nfp fs 2 args _)
  have hY := grows_cond (c := Nat.beq nfp (Nat.add fs (Nat.add 2 args.length))) hZ
    (hZ.put (.deref nfp (Nat.add 2 args.length) nfp .cell))
  exact ((hY.put (.deref nfp 1 1 .cell)).put (.deref nfp 0 0 .cell)).put (.jump oc en nfp)

theorem grows_emitDispatch (xc : ℕ) (fs : List FnId) (first nfp jn en one tJ : ℕ) (args rets : List ℕ)
    (st : Emit.St) : Grows st (emitDispatch xc fs first nfp jn en one tJ args rets st) := by
  have hZ := (((Grows.refl st).need (holds st.sc one 1) 70).trans (keeps_freshW nfp _).grows).trans
    (grows_derefsFrom nfp 2 args _)
  have hY := ((((hZ.put (.deref nfp 1 0 .fp)).put (.set jn (.pc tJ))).put (.deref nfp 0 jn .cell)).put
    (.slot xc first en)).put (.jump one en nfp)
  have hW := hY.need (Nat.beq (put (.jump one en nfp) (put (.slot xc first en)
    (put (.deref nfp 0 jn .cell) (put (.set jn (.pc tJ)) (put (.deref nfp 1 0 .fp)
      (derefsFrom nfp 2 args (freshW nfp (need (holds st.sc one 1) 70 st)))))))).pc tJ) 71
  exact (hW.trans (grows_tbl _ _ (entriesObl_ext first fs _))).trans
    (grows_derefsFrom nfp (Nat.add 2 args.length) rets _)

theorem grows_pop {st : Emit.St} {s : Site} {st0 : Emit.St} (h : pop st = (s, st0)) : Grows st st0 := by
  have := keeps_pop st
  rw [h] at this
  exact this.grows

theorem keeps_open1 (st : Emit.St) : Keeps st (open1 st) := ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_nest (outer st : Emit.St) : Keeps st (nest outer st) := ⟨rfl, rfl, rfl, rfl⟩

theorem grows_chainOk (s : Core.Stmt) (st : Emit.St) : Grows st (Emit.chainOk s st) := by
  unfold Emit.chainOk
  split
  · exact grows_need _ _ _
  · exact (Keeps.grows (st' := { st with tail := false }) ⟨rfl, rfl, rfl, rfl⟩).trans (grows_need _ _ _)
  · exact grows_need _ _ _

mutual
theorem grows_emitL (X : Emit.Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (ss : List Core.Stmt) (st : Emit.St), Grows st (emitL X loc fs np ss st)
  | [], _ => (grows_need _ _ _).need _ _
  | s :: ss, st => ((grows_chainOk s st).trans (grows_emitS X loc fs np s _)).trans (grows_emitL X loc fs np ss _)

theorem grows_emitS (X : Emit.Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (s : Core.Stmt) (st : Emit.St), Grows st (emitS X loc fs np s st)
  | .atom a, st => by
    simp only [emitS]
    generalize hp : pop st = p
    obtain ⟨s, st0⟩ := p
    exact ((grows_pop hp).trans (grows_plumbs X _ _)).trans (grows_emitAtom _ _ _ _ _)
  | .ite c z n, st => by
    simp only [emitS]
    generalize hp : pop st = p
    obtain ⟨s, st0⟩ := p
    dsimp only
    have h1 := (grows_pop hp).trans (grows_plumbsS X s.pre st0)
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
  | .match_ x arms, st => by
    simp only [emitS]
    generalize hp : pop st = p
    obtain ⟨s, st0⟩ := p
    dsimp only
    have h1 := (grows_pop hp).trans (grows_plumbsS X s.pre st0)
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
                | _, _ => none)) = some v → Grows st v.2.2.2.2 := by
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
      have h2 : Grows st st2 := hhead _ hv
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
  | .call f args rets, st => by
    simp only [emitS]
    generalize hp : pop st = p
    obtain ⟨s, st0⟩ := p
    dsimp only
    have h1 := (grows_pop hp).trans (grows_plumbsS X s.pre st0)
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
  | .callIf c f args, st => by
    simp only [emitS]
    generalize hp : pop st = p
    obtain ⟨s, st0⟩ := p
    dsimp only
    have h1 := (grows_pop hp).trans (grows_plumbsS X s.pre st0)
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
  | .dispatch x fs' args rets, st => by
    simp only [emitS]
    generalize hp : pop st = p
    obtain ⟨s, st0⟩ := p
    dsimp only
    have h1 := (grows_pop hp).trans (grows_plumbsS X s.pre st0)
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
  | .ret vs, st => by
    simp only [emitS]
    generalize hp : pop st = p
    obtain ⟨s, st0⟩ := p
    dsimp only
    have h1 := (grows_pop hp).trans (grows_plumbsS X s.pre st0)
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
      have h2 := ((h1.trans (grows_need (postOk X st1.sc np (cellsOf loc vs)) 84 st1)).trans (grows_retCopies (cell0 s) (Nat.add 2 np) (cellsOf loc vs) _)).trans
        (grows_plumbs X s.mid _)
      exact (h2.need _ _).put _

theorem grows_emitArms (X : Emit.Ctx) (loc : Trie ℕ) (fs np first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope)
    (ent : Emit.St) : ∀ (j : ℕ) (arms : List (List Core.Stmt)) (st : Emit.St),
    Grows st (emitArms X loc fs np first jn one fpc nx sc0 ent j arms st)
  | _, [], st => Grows.refl st
  | j, a :: as, st => by
    simp only [emitArms]
    have hF := ((keeps_fork sc0 ent st).grows).trans
      (grows_tbl (fork sc0 ent st) ((Nat.add first j, Imm.pc st.pc) :: st.tbl) ⟨[_], rfl⟩)
    generalize { fork sc0 ent st with tbl := (Nat.add first j, Imm.pc st.pc) :: st.tbl } = sF at hF ⊢
    have hA := ((hF.trans (keeps_open1 sF).grows).trans (grows_emitL X loc fs np a (open1 sF))).trans
      (keeps_nest sF _).grows
    generalize nest sF (emitL X loc fs np a (open1 sF)) = sA at hA ⊢
    split
    · cases as.isEmpty <;> simp only [Bool.cond_true, Bool.cond_false]
      · exact Grows.congr (((hA.put _).put _).trans
          (grows_emitArms X loc fs np first jn one fpc _ sc0 ent (j + 1) as _)) rfl rfl rfl
      · exact (hA.put _).put _
    · cases as.isEmpty <;> simp only [Bool.cond_true, Bool.cond_false]
      · exact Grows.congr (hA.trans (grows_emitArms X loc fs np first jn one fpc _ sc0 ent (j + 1) as _)) rfl rfl rfl
      · exact hA
    · cases as.isEmpty <;> simp only [Bool.cond_true, Bool.cond_false]
      · exact Grows.congr ((hA.put _).trans
          (grows_emitArms X loc fs np first jn one fpc _ sc0 ent (j + 1) as _)) rfl rfl rfl
      · exact hA.put _
end

/-! ## Composition of the claims -/

theorem blockSim_nil (E : Env) (Kn : Prop) : BlockSim E Kn [] := by
  intro st k _ hs hag N hN
  have h1 := need_true hag (grows_need _ 48 _)
  have e1 : need (st.chain.isEmpty && !st.tail) 45 st = st := need_eq h1
  have hag' : Agrees E (need (fasOk st st.fas) 48 st) := by
    have : E.B [] st = need (fasOk st st.fas) 48 st := by
      show need _ 48 (need _ 45 st) = _
      rw [e1]
    rw [← this]; exact hag
  have e2 : need (fasOk st st.fas) 48 st = st := need_eq (need_true hag' (Grows.refl _))
  have e : E.B [] st = st := by
    show need _ 48 (need _ 45 st) = st
    rw [e1, e2]
  exact hN k (by rw [e]; exact hs)

/-- **A block's claim from its first statement's and the rest's.** -/
theorem blockSim_cons {E : Env} {Kn : Prop} {s : Core.Stmt} {ss : List Core.Stmt} (hs : StmtSim E Kn s)
    (hb : BlockSim E Kn ss) : BlockSim E Kn (s :: ss) := by
  intro st k hK hsim hag N hN
  have hag' : Agrees E (E.B ss (E.S s st)) := hag
  have hagS : Agrees E (E.S s st) := hag'.of_grows (grows_emitL _ _ _ _ ss _)
  show HoldsQ E.Q E.CR E.rd E.σ s (HoldsListQ E.Q E.CR E.rd E.σ ss N E.kret) E.kret
  exact hs st k hK hsim hagS _ (fun k' hk' ↦ hb (E.S s st) k' hK hk' hag' N hN)

/-- **A block's claim from each statement's.** -/
theorem blockSim_of {E : Env} {Kn : Prop} : ∀ {ss : List Core.Stmt}, (∀ s ∈ ss, StmtSim E Kn s) →
    BlockSim E Kn ss
  | [], _ => blockSim_nil E Kn
  | _ :: _, h => blockSim_cons (h _ List.mem_cons_self) (blockSim_of fun s hs ↦ h s (List.mem_cons_of_mem _ hs))

end

end LeanVM.Guest.EmitFacts
