module

public import Elf.X64.Sym.Walk

/-!
# Walks of a function's copy, its labels renamed

rustc compiles a generic function into each crate that uses it, and the copies are equal but for
their labels: the function's symbol and its local labels. `relabel ρ` renames a directive's labels
by `ρ`: a `.label`'s name, a `jcc`'s target and a relative `jmp`'s target.

`run_relabel`: a walk of `code` whose leaves do not leave the function has the same leaves on
`code.map (relabel ρ)`, with the same jump table. A proof of a function by its walks so serves each
copy once the kernel checks `copy = code.map (relabel ρ)`; `relabelOf code copy` reads `ρ` off the
two codes' `.label` directives.

The walk of the copy follows the original's path by path (`walk_rel`): the step of a renamed
directive is the original's with its target renamed (`stepD_relabel`), and the step of another is
the original's. A jump whose target the copy does not rename stops the same way in both walks: the
jump table lists only renamed jumps (`JtDirect`), so the copy's walk leaves the function there, as
the original's does. The code has no jump through a value (`noJmpVal`, which the kernel decides on
the code): the walk forks such a jump over the labels of a jump table in the code (`jmpFork`), which
the copy renames.
-/

namespace NativeRustcX64.Sym

@[expose] public section

/-- The target of a direct jump: a `jcc`'s, or a relative `jmp`'s (the jumps `jumpTable` lists). -/
def directTarget : Directive → Option Label
  | .instr (.regular _ _ (.jcc _ l)) => some l
  | .instr (.regular _ _ (.jmp t)) => relTarget t
  | _ => none

/-- A directive with its labels renamed by `ρ`: a `.label`'s name, a `jcc`'s target, a relative
`jmp`'s target. -/
def relabel (ρ : Label → Label) : Directive → Directive
  | .label l => .label (ρ l)
  | .instr (.regular aw ow (.jcc cc l)) => .instr (.regular aw ow (.jcc cc (ρ l)))
  | .instr (.regular aw ow (.jmp (.rel (.sub (.label l) .after_current_instruction)))) =>
    .instr (.regular aw ow (.jmp (.rel (.sub (.label (ρ l)) .after_current_instruction))))
  | d => d

/-- The renaming from `code` to `copy`: each label of `code` to the label at its index in `copy`,
every other label to itself. -/
def relabelOf (code copy : List Directive) (l : Label) : Label :=
  (((code.zip copy).filterMap fun
    | (.label a, .label b) => some (a, b)
    | _ => none).lookup l).getD l

/-- An exit with its target renamed. -/
def Exit.relabel (ρ : Label → Label) : Exit → Exit
  | .jump l => .jump (ρ l)
  | .cond c l => .cond c (ρ l)
  | e => e

/-- Where the copy's path stops, for the original's: the same place, or a jump out of the function
to the renamed label. -/
def StopRel (ρ : Label → Label) (s s' : Stop) : Prop := s' = s ∨ ∃ l, s = .out l ∧ s' = .out (ρ l)

/-- The copy's leaves, for the original's, one by one: the same conditions and states, related
stops. -/
def LeavesRel (ρ : Label → Label) : List Leaf → List Leaf → Prop
  | [], [] => True
  | a :: as, b :: bs => (b.conds = a.conds ∧ b.S = a.S ∧ StopRel ρ a.stop b.stop) ∧ LeavesRel ρ as bs
  | _, _ => False

/-- When the original walk has leaves, the copy's has related ones. -/
def OptRel (ρ : Label → Label) (o o' : Option (List Leaf)) : Prop :=
  ∀ lv, o = some lv → ∃ lv', o' = some lv' ∧ LeavesRel ρ lv lv'

/-- No leaf leaves the function (a check the kernel evaluates on a walk's literal leaves). -/
def noOut (lv : List Leaf) : Bool :=
  lv.all fun lf => match lf.stop with
    | .out _ => false
    | _ => true

/-- A `jmp` through a value: a register or memory target (`stepJmpVal`'s jumps). -/
def jmpVal : Directive → Bool
  | .instr (.regular .W64 _ (.jmp (.rel _))) => false
  | .instr (.regular .W64 _ (.jmp _)) => true
  | _ => false

/-- No jump through a value in `code`. -/
def noJmpVal (code : List Directive) : Bool := code.all fun d => !jmpVal d

/-- A jump table that lists only direct jumps of `code`, a code with no jump through a value. -/
def JtDirect (code : List Directive) (jt : List (Nat × Nat)) : Prop :=
  (∀ i j, jt.lookup i = some j → ((code[i]?).bind directTarget).isSome) ∧ noJmpVal code = true

/-- The step of the walk at directive `i`, `d`, from the result `x` of `stepD d S` (`walk`'s body,
`walk_succ`). -/
def walkStep (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat)
    (rec : List (SBool × Bool) → Nat → List Directive → SState → Option (List Leaf))
    (cs : List (SBool × Bool)) (i : Nat) (d : Directive) (ds : List Directive) (S : SState) :
    Option (SState × Exit) → Option (List Leaf)
  | some (S', .fall) => goOn cuts rec cs (i + 1) ds S'
  | some (S', .jump l) => goTo code jt cuts rec cs i ds l S'
  | some (S', .cond (.lit true) l) => goTo code jt cuts rec cs i ds l S'
  | some (S', .cond (.lit false) _) => goOn cuts rec cs (i + 1) ds S'
  | some (S', .cond c l) => do
    let a ← goTo code jt cuts rec ((c, true) :: cs) i ds l S'
    let b ← goOn cuts rec ((c, false) :: cs) (i + 1) ds S'
    some (a ++ b)
  | some (S', .call l) => some [⟨cs, S', .call l (i + 1)⟩]
  | some (S', .ret a) => some [⟨cs, S', .ret a⟩]
  | none =>
    match stepCmpxchg d S with
    | some (St, Sf, c) => do
      let a ← goOn cuts rec ((c, true) :: cs) (i + 1) ds St
      let b ← goOn cuts rec ((c, false) :: cs) (i + 1) ds Sf
      some (a ++ b)
    | none =>
    match stepCallVal d S with
    | some (S', t) => some [⟨cs, S', .callAt t (i + 1)⟩]
    | none =>
      match stepJmpVal d S with
      | some t => jmpFork code cuts rec t S cs (jtCands S t)
      | none => some [⟨cs, S, .stuck i⟩]

end

public section

variable {ρ : Label → Label}

theorem walk_succ (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) (fuel : Nat)
    (cs : List (SBool × Bool)) (i : Nat) (d : Directive) (ds : List Directive) (S : SState) :
    walk code jt cuts (fuel + 1) cs i (d :: ds) S =
      walkStep code jt cuts (walk code jt cuts fuel) cs i d ds S (stepD d S) := by
  simp only [walk, walkStep]
  rfl

/-! ## Related leaves -/

theorem LeavesRel.append {as bs as' bs' : List Leaf} (h : LeavesRel ρ as as')
    (h' : LeavesRel ρ bs bs') : LeavesRel ρ (as ++ bs) (as' ++ bs') := by
  induction as generalizing as' with
  | nil => cases as' with
    | nil => exact h'
    | cons => exact h.elim
  | cons a as ih => cases as' with
    | nil => exact h.elim
    | cons a' as' => exact ⟨h.1, ih h.2⟩

/-- Leaves related to leaves that do not leave the function are the same. -/
theorem LeavesRel.eq_of_noOut : ∀ {lv lv' : List Leaf}, LeavesRel ρ lv lv' → noOut lv = true →
    lv' = lv
  | [], [], _, _ => rfl
  | ⟨cs, S, s⟩ :: lv, ⟨cs', S', s'⟩ :: lv', ⟨⟨hc, hS, hs⟩, h⟩, hno => by
    simp only [noOut, List.all_cons, Bool.and_eq_true] at hno hc hS hs
    subst hc hS
    rw [LeavesRel.eq_of_noOut h hno.2]
    rcases hs with rfl | ⟨l, rfl, -⟩
    · rfl
    · simp at hno

theorem OptRel.single {cs : List (SBool × Bool)} {S : SState} {s s' : Stop}
    (h : StopRel ρ s s') : OptRel ρ (some [⟨cs, S, s⟩]) (some [⟨cs, S, s'⟩]) := by
  rintro lv ⟨⟩
  exact ⟨_, rfl, ⟨rfl, rfl, h⟩, trivial⟩

theorem OptRel.append {a a' b b' : Option (List Leaf)} (ha : OptRel ρ a a') (hb : OptRel ρ b b') :
    OptRel ρ (do let x ← a; let y ← b; some (x ++ y)) (do let x ← a'; let y ← b'; some (x ++ y)) := by
  intro lv h
  cases hx : a with
  | none => simp [hx] at h
  | some x =>
    cases hy : b with
    | none => simp [hx, hy] at h
    | some y =>
      simp only [hx, hy, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
      subst h
      obtain ⟨x', hx', hrx⟩ := ha x hx
      obtain ⟨y', hy', hry⟩ := hb y hy
      exact ⟨x' ++ y', by simp [hx', hy'], hrx.append hry⟩

/-! ## One directive -/

/-- A renamed directive is a label only if the original is. -/
theorem relabel_eq_label {d : Directive} {l' : Label} (h : relabel ρ d = .label l') :
    ∃ l, d = .label l ∧ l' = ρ l := by
  unfold relabel at h
  split at h
  · cases h; exact ⟨_, rfl, rfl⟩
  · cases h
  · cases h
  · subst h; rename_i h1 _ _; exact absurd rfl (h1 l')

/-- A directive is a label, a direct jump, or one `relabel` keeps and no jump table lists. -/
theorem relabel_cases (d : Directive) :
    (∃ l, d = .label l) ∨ (directTarget d).isSome ∨ (relabel ρ d = d ∧ directTarget d = none) := by
  unfold relabel
  split
  · exact .inl ⟨_, rfl⟩
  · exact .inr (.inl rfl)
  · exact .inr (.inl rfl)
  · rename_i h1 h2 h3
    refine .inr (.inr ⟨rfl, ?_⟩)
    unfold directTarget
    split
    · rename_i aw ow cc l; exact absurd rfl (h2 aw ow cc l)
    · rename_i aw ow t
      unfold relTarget
      split
      · rename_i l; exact absurd rfl (h3 aw ow l)
      · rfl
    · rfl

/-- **The step of a renamed directive**: a label's or a direct jump's, its target renamed. -/
theorem stepD_relabel {d : Directive} (hd : (∃ l, d = .label l) ∨ (directTarget d).isSome)
    (S : SState) : stepD (relabel ρ d) S = (stepD d S).map fun p => (p.1, p.2.relabel ρ) := by
  rcases hd with ⟨l, rfl⟩ | hd
  · rfl
  unfold directTarget at hd
  split at hd
  · rename_i aw ow cc l
    show stepD (.instr (.regular aw ow (.jcc cc (ρ l)))) S = _
    cases aw with
    | W64 =>
      show (condSym cc S.flags).bind (fun c => some (S, Exit.cond c (ρ l))) =
        ((condSym cc S.flags).bind fun c => some (S, Exit.cond c l)).map _
      cases condSym cc S.flags <;> rfl
    | _ => rfl
  · rename_i aw ow t
    unfold relTarget at hd
    split at hd
    · rename_i l
      show stepD (.instr (.regular aw ow (.jmp (.rel (.sub (.label (ρ l))
        .after_current_instruction))))) S = _
      cases aw with
      | W64 => rfl
      | _ => rfl
    · cases hd
  · cases hd

/-- Only a jump through a value has a target value. -/
theorem stepJmpVal_none {d : Directive} (h : jmpVal d = false) (S : SState) : stepJmpVal d S = none := by
  unfold stepJmpVal
  split
  · rename_i t
    cases t with
    | rel => rfl
    | reg => simp [jmpVal] at h
    | mem => simp [jmpVal] at h
  · rfl

/-- The other steps of the walk are the original's. -/
theorem steps_relabel (d : Directive) (S : SState) :
    stepCmpxchg (relabel ρ d) S = stepCmpxchg d S ∧ stepCallVal (relabel ρ d) S = stepCallVal d S ∧
      stepJmpVal (relabel ρ d) S = stepJmpVal d S := by
  unfold relabel
  split
  · exact ⟨rfl, rfl, rfl⟩
  · rename_i aw _ _ _; cases aw <;> exact ⟨rfl, rfl, rfl⟩
  · rename_i aw _ _; cases aw <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-! ## The walk -/

variable {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- The copy's continuation, for the original's. -/
abbrev RecRel (ρ : Label → Label) (code : List Directive)
    (rec rec' : List (SBool × Bool) → Nat → List Directive → SState → Option (List Leaf)) : Prop :=
  ∀ cs j ds S, code.drop j = ds → OptRel ρ (rec cs j ds S) (rec' cs j (ds.map (relabel ρ)) S)

theorem goOn_rel {rec rec'} (hrec : RecRel ρ code rec rec') {cs : List (SBool × Bool)} {j : Nat}
    {ds : List Directive} {S : SState} (hds : code.drop j = ds) :
    OptRel ρ (goOn cuts rec cs j ds S) (goOn cuts rec' cs j (ds.map (relabel ρ)) S) := by
  unfold goOn
  split
  · exact OptRel.single (.inl rfl)
  · exact hrec cs j ds S hds

/-- A jump to `l` in the original, to `l'` in the copy: the renamed target, or the same one where
the jump table has no entry. -/
theorem goTo_rel {rec rec'} (hrec : RecRel ρ code rec rec') {cs : List (SBool × Bool)} {i : Nat}
    {ds : List Directive} (hds : code.drop (i + 1) = ds)
    {l l' : Label} {S : SState} (hl : l' = ρ l ∨ (l' = l ∧ jt.lookup i = none)) :
    OptRel ρ (goTo code jt cuts rec cs i ds l S)
      (goTo (code.map (relabel ρ)) jt cuts rec' cs i (ds.map (relabel ρ)) l' S) := by
  unfold goTo
  cases hj : jt.lookup i with
  | none =>
    refine OptRel.single ?_
    rcases hl with rfl | ⟨rfl, -⟩
    · exact .inr ⟨l, rfl, rfl⟩
    · exact .inl rfl
  | some j =>
    obtain rfl : l' = ρ l := hl.resolve_right fun h => by rw [h.2] at hj; cases hj
    intro lv h
    simp only at h ⊢
    have hx : (if i + 1 ≤ j then dropN (j - (i + 1)) (ds.map (relabel ρ)) else dropN j (code.map (relabel ρ))) =
        (if i + 1 ≤ j then dropN (j - (i + 1)) ds else dropN j code).map (relabel ρ) := by
      split <;> simp only [dropN_eq, ← List.map_drop]
    have hdj : code.drop j = (if i + 1 ≤ j then dropN (j - (i + 1)) ds else dropN j code) := by
      split
      · rw [dropN_eq, ← hds, List.drop_drop]
        congr 1
        omega
      · rw [dropN_eq]
    rw [hx]
    generalize (if i + 1 ≤ j then dropN (j - (i + 1)) ds else dropN j code) = x at h hdj ⊢
    rcases x with _ | ⟨_ | l'', rest⟩ <;> try cases h
    dsimp only at h ⊢
    split at h
    · rename_i hll
      subst hll
      have g := goOn_rel (cuts := cuts) hrec hdj (cs := cs) (S := S)
      simp only [List.map_cons, relabel, ↓reduceIte] at g ⊢
      exact g lv h
    · cases h

theorem Exit.relabel_id (e : Exit) : e.relabel id = e := by cases e <;> rfl

/-- Renaming no label keeps the code. -/
theorem map_relabel_id (code : List Directive) : code.map (relabel id) = code := by
  conv => rhs; rw [← List.map_id code]
  refine List.map_congr_left fun d _ => ?_
  unfold relabel
  split <;> rfl

/-- **One step of the copy's walk follows the original's**: its `stepD` the original's with the
targets renamed by `g` (`ρ`, or nothing where the jump table has no entry), its other steps the
original's. -/
theorem walkStep_rel {rec rec'} (hrec : RecRel ρ code rec rec') {cs : List (SBool × Bool)} {i : Nat}
    {d d' : Directive} {ds : List Directive} {S : SState} (hds : code.drop (i + 1) = ds)
    (hx : stepCmpxchg d' S = stepCmpxchg d S) (hc : stepCallVal d' S = stepCallVal d S)
    (hj : stepJmpVal d' S = stepJmpVal d S) (hnj : stepJmpVal d S = none) {g : Label → Label}
    (hg : ∀ l, g l = ρ l ∨ (g l = l ∧ jt.lookup i = none)) {x x' : Option (SState × Exit)}
    (hxx : x' = x.map fun p => (p.1, p.2.relabel g)) :
    OptRel ρ (walkStep code jt cuts rec cs i d ds S x)
      (walkStep (code.map (relabel ρ)) jt cuts rec' cs i d' (ds.map (relabel ρ)) S x') := by
  subst hxx
  rcases x with _ | ⟨S', e⟩
  · simp only [Option.map_none, walkStep, hx, hc, hj, hnj]
    split
    · exact OptRel.append (goOn_rel hrec hds) (goOn_rel hrec hds)
    · split
      · exact OptRel.single (.inl rfl)
      · exact OptRel.single (.inl rfl)
  · cases e with
    | fall => exact goOn_rel hrec hds
    | jump l => exact goTo_rel hrec hds (hg l)
    | cond c l =>
      cases c
      case lit b =>
        cases b
        · exact goOn_rel hrec hds
        · exact goTo_rel hrec hds (hg l)
      all_goals exact OptRel.append (goTo_rel hrec hds (hg l)) (goOn_rel hrec hds)
    | call l => exact OptRel.single (.inl rfl)
    | ret a => exact OptRel.single (.inl rfl)

/-- **The copy's walk follows the original's**, with a jump table of the original's direct jumps. -/
theorem walk_rel (hjt : JtDirect code jt) :
    ∀ fuel, RecRel ρ code (walk code jt cuts fuel) (walk (code.map (relabel ρ)) jt cuts fuel) := by
  intro fuel
  induction fuel with
  | zero => intro cs j ds S _ lv h; simp [walk] at h
  | succ fuel ih =>
    intro cs i ds S hds
    cases ds with
    | nil => intro lv h; simp [walk] at h
    | cons d ds =>
      have hci : code[i]? = some d := by
        rw [← List.head?_drop, hds]; rfl
      have hds' : code.drop (i + 1) = ds := by
        rw [← List.drop_drop, hds]; rfl
      rw [List.map_cons, walk_succ, walk_succ]
      obtain ⟨hx, hc, hj⟩ := steps_relabel (ρ := ρ) d S
      have hnj : stepJmpVal d S = none := stepJmpVal_none (by
        have := List.all_eq_true.mp hjt.2 d (List.mem_of_getElem? hci)
        simpa using this) S
      rcases relabel_cases (ρ := ρ) d with hk | hk | ⟨hrd, hnd⟩
      · exact walkStep_rel ih hds' hx hc hj hnj (fun l => .inl rfl) (stepD_relabel (.inl hk) S)
      · exact walkStep_rel ih hds' hx hc hj hnj (fun l => .inl rfl) (stepD_relabel (.inr hk) S)
      · have hlk : jt.lookup i = none := by
          cases h : jt.lookup i with
          | none => rfl
          | some j => have := hjt.1 i j h; rw [hci] at this; simp [hnd] at this
        rw [hrd]
        exact walkStep_rel (g := id) ih hds' rfl rfl rfl hnj (fun l => .inr ⟨rfl, hlk⟩)
          (by cases stepD d S <;> simp [Exit.relabel_id])

/-- **A walk of the copy**: a walk of `code` whose leaves do not leave the function, with a jump
table of its direct jumps, has the same leaves on `code.map (relabel ρ)`. -/
theorem run_relabel (hjt : JtDirect code jt) {i : Nat} {S : SState} {lv : List Leaf}
    (h : run code jt cuts i S = some lv) (hno : noOut lv = true) :
    run (code.map (relabel ρ)) jt cuts i S = some lv := by
  unfold run at h
  rw [dropN_eq] at h
  obtain ⟨lv', h', hr⟩ := walk_rel (ρ := ρ) (cuts := cuts) hjt 100000 [] i _ S rfl lv h
  unfold run
  rw [dropN_eq, ← List.map_drop, h', hr.eq_of_noOut hno]

/-- `jumpTable` lists only direct jumps. -/
theorem jtDirect_jumpTable (code : List Directive) (hnj : noJmpVal code = true) :
    JtDirect code (jumpTable code) := by
  refine ⟨fun i j h ↦ ?_, hnj⟩
  obtain ⟨⟨d, i'⟩, hm, hf⟩ := List.mem_filterMap.mp (mem_of_lookup h)
  rw [List.mem_zipIdx_iff_getElem?] at hm
  simp only at hm hf
  split at hf
  · obtain ⟨_, -, hx⟩ := Option.map_eq_some_iff.mp hf
    cases hx
    rw [hm]; rfl
  · obtain ⟨l, hl, hf⟩ := Option.bind_eq_some_iff.mp hf
    obtain ⟨_, -, hx⟩ := Option.map_eq_some_iff.mp hf
    cases hx
    rw [hm]; simp [directTarget, hl]
  · cases hf

end

end NativeRustcX64.Sym
