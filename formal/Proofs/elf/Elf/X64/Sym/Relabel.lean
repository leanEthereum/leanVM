module

public import Elf.X64.Sym.Walk

/-!
# Walks of a function's copy, its labels renamed

rustc compiles a generic function into each crate that uses it, and the copies are equal but for
their labels: the function's symbol, its local labels and the symbols of the copies of the generic
functions it calls. `relabel ρ` renames a directive's labels by `ρ`: a `.label`'s name, a `jcc`'s
target, a relative `jmp`'s target and a direct `call`'s target.

`run_relabel_calls`: a walk of `code` whose leaves do not leave the function has on
`code.map (relabel ρ)`, with the same jump table, the same leaves but for their direct calls'
targets, renamed (`Leaf.relabelCall`); `run_relabel`: the same leaves when no leaf is a direct call.
A proof of a function by its walks so serves each copy once the kernel checks
`copy = code.map (relabel ρ)`; `relabelOf code copy` reads `ρ` off the two codes' `.label`
directives and direct calls.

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

/-- The target of a direct call, a relative `call`'s. -/
def callTarget : Directive → Option Label
  | .instr (.regular _ _ (.call t)) => relTarget t
  | _ => none

/-- A directive with its labels renamed by `ρ`: a `.label`'s name, a `jcc`'s target, a relative
`jmp`'s or `call`'s target. -/
def relabel (ρ : Label → Label) : Directive → Directive
  | .label l => .label (ρ l)
  | .instr (.regular aw ow (.jcc cc l)) => .instr (.regular aw ow (.jcc cc (ρ l)))
  | .instr (.regular aw ow (.jmp (.rel (.sub (.label l) .after_current_instruction)))) =>
    .instr (.regular aw ow (.jmp (.rel (.sub (.label (ρ l)) .after_current_instruction))))
  | .instr (.regular aw ow (.call (.rel (.sub (.label l) .after_current_instruction)))) =>
    .instr (.regular aw ow (.call (.rel (.sub (.label (ρ l)) .after_current_instruction))))
  | d => d

/-- The renaming from `code` to `copy`: each label and direct call's target of `code` to the one
at its index in `copy`, every other label to itself. -/
def relabelOf (code copy : List Directive) (l : Label) : Label :=
  (((code.zip copy).filterMap fun
    | (.label a, .label b) => some (a, b)
    | (d, d') => do some (← callTarget d, ← callTarget d')).lookup l).getD l

/-- The target the copy's call returning to directive `i` calls, for the original's `l`: renamed
where the call is direct. -/
def callName (ρ : Label → Label) (code : List Directive) (i : Nat) (l : Label) : Label :=
  if ((code[i - 1]?).bind callTarget).isSome then ρ l else l

/-- An exit with its call's target renamed by `c`. -/
def Exit.relabelCall (c : Label → Label) : Exit → Exit
  | .call l => .call (c l)
  | e => e

/-- A stop with its call's target renamed by `κ`, given the directive it returns to. -/
def Stop.relabelCall (κ : Nat → Label → Label) : Stop → Stop
  | .call l i => .call (κ i l) i
  | s => s

/-- A leaf with its call's target renamed by `κ`. -/
def Leaf.relabelCall (κ : Nat → Label → Label) (lf : Leaf) : Leaf :=
  { lf with stop := lf.stop.relabelCall κ }

/-- No leaf is a direct call of `code` (a check the kernel evaluates on a walk's literal leaves). -/
def callsKept (code : List Directive) (lv : List Leaf) : Bool :=
  lv.all fun lf => match lf.stop with
    | .call _ i => ((code[i - 1]?).bind callTarget).isNone
    | _ => true

/-- An exit with its target renamed. -/
def Exit.relabel (ρ : Label → Label) : Exit → Exit
  | .jump l => .jump (ρ l)
  | .cond c l => .cond c (ρ l)
  | e => e

/-- Where the copy's path stops, for the original's: the same place, its call's target renamed by
`κ`, or a jump out of the function to the renamed label. -/
def StopRel (ρ : Label → Label) (κ : Nat → Label → Label) (s s' : Stop) : Prop :=
  s' = s.relabelCall κ ∨ ∃ l, s = .out l ∧ s' = .out (ρ l)

/-- The copy's leaves, for the original's, one by one: the same conditions and states, related
stops. -/
def LeavesRel (ρ : Label → Label) (κ : Nat → Label → Label) : List Leaf → List Leaf → Prop
  | [], [] => True
  | a :: as, b :: bs => (b.conds = a.conds ∧ b.S = a.S ∧ StopRel ρ κ a.stop b.stop) ∧ LeavesRel ρ κ as bs
  | _, _ => False

/-- When the original walk has leaves, the copy's has related ones. -/
def OptRel (ρ : Label → Label) (κ : Nat → Label → Label) (o o' : Option (List Leaf)) : Prop :=
  ∀ lv, o = some lv → ∃ lv', o' = some lv' ∧ LeavesRel ρ κ lv lv'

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

variable {ρ : Label → Label} {κ : Nat → Label → Label}

theorem walk_succ (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) (fuel : Nat)
    (cs : List (SBool × Bool)) (i : Nat) (d : Directive) (ds : List Directive) (S : SState) :
    walk code jt cuts (fuel + 1) cs i (d :: ds) S =
      walkStep code jt cuts (walk code jt cuts fuel) cs i d ds S (stepD d S) := by
  simp only [walk, walkStep]
  rfl

/-! ## Related leaves -/

theorem LeavesRel.append {as bs as' bs' : List Leaf} (h : LeavesRel ρ κ as as')
    (h' : LeavesRel ρ κ bs bs') : LeavesRel ρ κ (as ++ bs) (as' ++ bs') := by
  induction as generalizing as' with
  | nil => cases as' with
    | nil => exact h'
    | cons => exact h.elim
  | cons a as ih => cases as' with
    | nil => exact h.elim
    | cons a' as' => exact ⟨h.1, ih h.2⟩

/-- Leaves related to leaves that do not leave the function are theirs with the calls' targets
renamed. -/
theorem LeavesRel.eq_map : ∀ {lv lv' : List Leaf}, LeavesRel ρ κ lv lv' → noOut lv = true →
    lv' = lv.map (Leaf.relabelCall κ)
  | [], [], _, _ => rfl
  | ⟨cs, S, s⟩ :: lv, ⟨cs', S', s'⟩ :: lv', ⟨⟨hc, hS, hs⟩, h⟩, hno => by
    simp only [noOut, List.all_cons, Bool.and_eq_true] at hno hc hS hs
    subst hc hS
    rw [List.map_cons, LeavesRel.eq_map h hno.2]
    rcases hs with rfl | ⟨l, rfl, -⟩
    · rfl
    · simp at hno

/-- Leaves with no direct call keep their stops. -/
theorem map_relabelCall_callName {code : List Directive} :
    ∀ {lv : List Leaf}, callsKept code lv = true → lv.map (Leaf.relabelCall (callName ρ code)) = lv
  | [], _ => rfl
  | ⟨cs, S, s⟩ :: lv, h => by
    simp only [callsKept, List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, map_relabelCall_callName (code := code) h.2]
    cases s with
    | call l i =>
      have h1 : (code[i - 1]?).bind callTarget = none := Option.isNone_iff_eq_none.mp h.1
      simp [Leaf.relabelCall, Stop.relabelCall, callName, h1]
    | _ => rfl

theorem OptRel.single {cs : List (SBool × Bool)} {S : SState} {s s' : Stop}
    (h : StopRel ρ κ s s') : OptRel ρ κ (some [⟨cs, S, s⟩]) (some [⟨cs, S, s'⟩]) := by
  rintro lv ⟨⟩
  exact ⟨_, rfl, ⟨rfl, rfl, h⟩, trivial⟩

theorem OptRel.append {a a' b b' : Option (List Leaf)} (ha : OptRel ρ κ a a') (hb : OptRel ρ κ b b') :
    OptRel ρ κ (do let x ← a; let y ← b; some (x ++ y)) (do let x ← a'; let y ← b'; some (x ++ y)) := by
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
  · cases h
  · subst h; rename_i h1 _ _ _; exact absurd rfl (h1 l')

/-- A directive is a label, a direct jump, a direct call, or one `relabel` keeps, which no jump
table lists and which calls no label directly. -/
theorem relabel_cases (d : Directive) :
    (∃ l, d = .label l) ∨ ((directTarget d).isSome ∧ callTarget d = none) ∨
      ((callTarget d).isSome ∧ directTarget d = none) ∨
      (relabel ρ d = d ∧ directTarget d = none ∧ callTarget d = none) := by
  unfold relabel
  split
  · exact .inl ⟨_, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  · rename_i h1 h2 h3 h4
    refine .inr (.inr (.inr ⟨rfl, ?_, ?_⟩))
    · unfold directTarget
      split
      · rename_i aw ow cc l; exact absurd rfl (h2 aw ow cc l)
      · rename_i aw ow t
        unfold relTarget
        split
        · rename_i l; exact absurd rfl (h3 aw ow l)
        · rfl
      · rfl
    · unfold callTarget
      split
      · rename_i aw ow t
        unfold relTarget
        split
        · rename_i l; exact absurd rfl (h4 aw ow l)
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

/-- **The step of a direct call, renamed**: the original's, its target renamed. -/
theorem stepD_relabel_call {d : Directive} (hd : (callTarget d).isSome) (S : SState) :
    stepD (relabel ρ d) S = (stepD d S).map fun p => (p.1, p.2.relabelCall ρ) := by
  unfold callTarget at hd
  split at hd
  · rename_i aw ow t
    unfold relTarget at hd
    split at hd
    · rename_i l
      show stepD (.instr (.regular aw ow (.call (.rel (.sub (.label (ρ l))
        .after_current_instruction))))) S = _
      cases aw with
      | W64 =>
        show Step.call _ S = (Step.call _ S).map _
        simp only [Step.call, SState.target, relTarget, Option.bind_eq_bind, Option.bind_some]
        cases S.reg .rsp with
        | none => rfl
        | some sp =>
          simp only [Option.bind_some]
          cases (SState.setReg S .rsp (some (mkSub64 sp (.lit 8)))).storeAt (mkSub64 sp (.lit 8)) 8
            .retAddr <;> rfl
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
  · rename_i aw _ _; cases aw <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-! ## The walk -/

variable {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- The copy's continuation, for the original's. -/
abbrev RecRel (ρ : Label → Label) (κ : Nat → Label → Label) (code : List Directive)
    (rec rec' : List (SBool × Bool) → Nat → List Directive → SState → Option (List Leaf)) : Prop :=
  ∀ cs j ds S, code.drop j = ds → OptRel ρ κ (rec cs j ds S) (rec' cs j (ds.map (relabel ρ)) S)

theorem goOn_rel {rec rec'} (hrec : RecRel ρ κ code rec rec') {cs : List (SBool × Bool)} {j : Nat}
    {ds : List Directive} {S : SState} (hds : code.drop j = ds) :
    OptRel ρ κ (goOn cuts rec cs j ds S) (goOn cuts rec' cs j (ds.map (relabel ρ)) S) := by
  unfold goOn
  split
  · exact OptRel.single (.inl rfl)
  · exact hrec cs j ds S hds

/-- A jump to `l` in the original, to `l'` in the copy: the renamed target, or the same one where
the jump table has no entry. -/
theorem goTo_rel {rec rec'} (hrec : RecRel ρ κ code rec rec') {cs : List (SBool × Bool)} {i : Nat}
    {ds : List Directive} (hds : code.drop (i + 1) = ds)
    {l l' : Label} {S : SState} (hl : l' = ρ l ∨ (l' = l ∧ jt.lookup i = none)) :
    OptRel ρ κ (goTo code jt cuts rec cs i ds l S)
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

theorem Exit.relabelCall_id (e : Exit) : e.relabelCall id = e := by cases e <;> rfl

/-- The copy's call returning to the directive after `d` calls `l` where `d` calls no label
directly. -/
theorem callName_none {d : Directive} {i : Nat} (hci : code[i]? = some d) (h : callTarget d = none)
    (l : Label) : callName ρ code (i + 1) l = l := by
  simp [callName, hci, h]

/-- The copy's direct call calls the renamed target. -/
theorem callName_direct {i : Nat} {l : Label} (h : ((code[i - 1]?).bind callTarget).isSome = true) :
    callName ρ code i l = ρ l := by simp [callName, h]

/-- A target the renaming keeps is the copy's call's. -/
theorem callName_fix {i : Nat} {l : Label} (h : ρ l = l) : callName ρ code i l = l := by
  unfold callName; split <;> simp [h]

/-- **One step of the copy's walk follows the original's**: its `stepD` the original's with the
jumps' targets renamed by `g` (`ρ`, or nothing where the jump table has no entry) and the calls' by
`c` (`κ`'s), its other steps the original's. -/
theorem walkStep_rel {rec rec'} (hrec : RecRel ρ κ code rec rec') {cs : List (SBool × Bool)} {i : Nat}
    {d d' : Directive} {ds : List Directive} {S : SState} (hds : code.drop (i + 1) = ds)
    (hx : stepCmpxchg d' S = stepCmpxchg d S) (hc : stepCallVal d' S = stepCallVal d S)
    (hj : stepJmpVal d' S = stepJmpVal d S) (hnj : stepJmpVal d S = none) {g c : Label → Label}
    (hg : ∀ l, g l = ρ l ∨ (g l = l ∧ jt.lookup i = none)) (hcn : ∀ l, c l = κ (i + 1) l)
    {x x' : Option (SState × Exit)}
    (hxx : x' = x.map fun p => (p.1, (p.2.relabel g).relabelCall c)) :
    OptRel ρ κ (walkStep code jt cuts rec cs i d ds S x)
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
    | call l =>
      exact OptRel.single (s' := .call (c l) (i + 1)) (.inl (by rw [hcn]; rfl))
    | ret a => exact OptRel.single (.inl rfl)

/-- **The copy's walk follows the original's**, with a jump table of the original's direct jumps:
its calls' targets renamed where the call is direct (`callName`). -/
theorem walk_rel (hjt : JtDirect code jt) :
    ∀ fuel, RecRel ρ (callName ρ code) code (walk code jt cuts fuel)
      (walk (code.map (relabel ρ)) jt cuts fuel) := by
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
      have hlk (hnd : directTarget d = none) : jt.lookup i = none := by
        cases h : jt.lookup i with
        | none => rfl
        | some j => have := hjt.1 i j h; rw [hci] at this; simp [hnd] at this
      have hid (x : Option (SState × Exit)) (g : Label → Label) :
          x.map (fun p => (p.1, p.2.relabel g)) =
            x.map fun p => (p.1, (p.2.relabel g).relabelCall id) := by
        cases x <;> simp [Exit.relabelCall_id]
      rcases relabel_cases (ρ := ρ) d with hk | ⟨hk, hkc⟩ | ⟨hk, hnd⟩ | ⟨hrd, hnd, hkc⟩
      · obtain ⟨l0, rfl⟩ := hk
        exact walkStep_rel (c := id) ih hds' hx hc hj hnj (fun l => .inl rfl)
          (fun l => (callName_none hci rfl l).symm) ((stepD_relabel (.inl ⟨l0, rfl⟩) S).trans (hid _ _))
      · exact walkStep_rel (c := id) ih hds' hx hc hj hnj (fun l => .inl rfl)
          (fun l => (callName_none hci hkc l).symm) ((stepD_relabel (.inr hk) S).trans (hid _ _))
      · exact walkStep_rel (g := id) (c := ρ) ih hds' hx hc hj hnj (fun l => .inr ⟨rfl, hlk hnd⟩)
          (fun l => by simp [callName, hci, hk]) ((stepD_relabel_call hk S).trans
            (by cases stepD d S <;> simp [Exit.relabel_id]))
      · rw [hrd]
        exact walkStep_rel (g := id) (c := id) ih hds' rfl rfl rfl hnj (fun l => .inr ⟨rfl, hlk hnd⟩)
          (fun l => (callName_none hci hkc l).symm)
          (by cases stepD d S <;> simp [Exit.relabel_id, Exit.relabelCall_id])

/-- **A walk of the copy**: a walk of `code` whose leaves do not leave the function, with a jump
table of its direct jumps, has on `code.map (relabel ρ)` the same leaves but for the direct calls'
targets, renamed. -/
theorem run_relabel_calls (hjt : JtDirect code jt) {i : Nat} {S : SState} {lv : List Leaf}
    (h : run code jt cuts i S = some lv) (hno : noOut lv = true) :
    run (code.map (relabel ρ)) jt cuts i S = some (lv.map (Leaf.relabelCall (callName ρ code))) := by
  unfold run at h
  rw [dropN_eq] at h
  obtain ⟨lv', h', hr⟩ := walk_rel (ρ := ρ) (cuts := cuts) hjt 100000 [] i _ S rfl lv h
  unfold run
  rw [dropN_eq, ← List.map_drop, h', hr.eq_map hno]

/-- **A walk of the copy**, no leaf a direct call: the same leaves. -/
theorem run_relabel (hjt : JtDirect code jt) {i : Nat} {S : SState} {lv : List Leaf}
    (h : run code jt cuts i S = some lv) (hno : (noOut lv && callsKept code lv) = true) :
    run (code.map (relabel ρ)) jt cuts i S = some lv := by
  rw [Bool.and_eq_true] at hno
  rw [run_relabel_calls hjt h hno.1, map_relabelCall_callName hno.2]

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
