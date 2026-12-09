/-
  LeanVM.Guest.Memory.RetokCheck

  A program's token typing as a check of each body: the token values and return kinds as bit sets,
  a pass over the statements with the tokens defined on every path (`must`) and on some (`may`), and its
  soundness for `TokTyped`.
-/

module

public import LeanVM.Guest.Memory.Retok

/-!
# Checking the token typing

`tkB f` holds bit `k` when value `V.n k` of `f` holds a token, `trB f` bit `i` when its `i`-th returned value
does. `chkList` passes over a block with two bit sets of token values: `must`, defined on every path to the
statement, and `may`, on some. A use of a token (a linked `KECCAK` aside, which the typing does not ask for: a
copy's source, an argument, a returned value) must be in `must`, a definition (a `more` output, a copy, a token
load that reads, a call's return) not in `may`; a token load whose value is in `must` stores it. Branches meet
by intersecting `must` and joining `may`.

`Fn.tokOk`: a function's parameters are `V.param 0, …` and its body passes from its token parameters.
`tokTyped_of_check`: a program each of whose functions passes is `TokTyped`.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

/-- `v` is `V.n v.idx`. -/
def vIsN (v : V) : Bool := v.path.isEmpty && Nat.beq v.tag 0

/-- Bit `v.idx` of `B`. -/
def tb (B : ℕ) (v : V) : Bool := Nat.testBit B v.idx

/-- `B` with bit `v.idx` set. -/
def addB (B : ℕ) (v : V) : ℕ := B ||| 1 <<< v.idx

/-- `k n`, `n` evaluated first (by the recursor), so that the kernel reads a literal. -/
def kseq {β : Sort _} (n : ℕ) (k : ℕ → β) : β := Nat.rec (motive := fun _ => β) (k 0) (fun m _ => k (Nat.succ m)) n

theorem kseq_eq {β : Sort _} (n : ℕ) (k : ℕ → β) : kseq n k = k n := by cases n <;> rfl

/-- The two bit sets of the check: tokens defined on every path, and on some. -/
abbrev KS := ℕ × ℕ

variable (P : Core.Program) (tkB trB : FnId → ℕ)

/-- The token values of the bit sets `tkB`. -/
def tkOf (f : FnId) (v : V) : Bool := tb (tkB f) v

/-- The return kinds of the bit sets `trB`. -/
def trOf (f : FnId) (i : ℕ) : Bool := Nat.testBit (trB f) i

/-- A use: no token, or one defined on every path. -/
def useOk (f : FnId) (s : KS) (v : V) : Bool := !tkOf tkB f v || (tb s.1 v && vIsN v)

/-- A definition: of no token, or of one defined on no path. -/
def defT (f : FnId) (s : KS) (v : V) : Option KS :=
  if tkOf tkB f v then (if tb s.2 v || !vIsN v then none else some (addB s.1 v, addB s.2 v)) else some s

/-- Definitions in order. -/
def defAll (f : FnId) : KS → List V → Option KS
  | s, [] => some s
  | s, v :: vs => (defT tkB f s v).bind fun s' => defAll f s' vs

/-- A call's arguments of its callee's parameters' kinds. -/
def kindsOk (f g : FnId) (args : List V) : Bool :=
  match P.find? g with
  | some fn => fn.params.map (tkOf tkB g) == args.map (tkOf tkB f)
  | none => false

/-- Returned values of `g`'s return kinds. -/
def retKindsOk (f g : FnId) (rets : List V) : Bool :=
  rets.map (tkOf tkB f) == (List.range rets.length).map (trOf trB g)

/-- An atom's check. -/
def chkAtom (f : FnId) (s : KS) : Atom → Option KS
  | .keccak _ _ outs _ fl =>
      if fl.more && tkOf tkB f (outs.getD 2 default) then defT tkB f s (outs.getD 2 default) else some s
  | .copy d x =>
      if tkOf tkB f d != tkOf tkB f x then none
      else if tkOf tkB f d then (if useOk tkB f s x then defT tkB f s d else none) else some s
  | .load d p _ =>
      if tkOf tkB f p then none
      else if tkOf tkB f d && !(tb s.1 d && vIsN d) then defT tkB f s d else some s
  | a => if (atomUses a ++ atomTmps a).all fun v => !tkOf tkB f v then some s else none

/-- Two branches meet. -/
def meetK : Option KS → Option KS → Option KS
  | some a, some b => some (a.1 &&& b.1, a.2 ||| b.2)
  | _, _ => none

mutual
/-- A statement's check. -/
def chkStmt (f : FnId) (s : KS) : Stmt → Option KS
  | .atom a => chkAtom tkB f s a
  | .ite c z n => if tkOf tkB f c then none else meetK (chkList f s z) (chkList f s n)
  | .match_ x arms => if tkOf tkB f x then none else chkArms f s arms
  | .call g args rets =>
      if kindsOk P tkB f g args && retKindsOk tkB trB f g rets && args.all (useOk tkB f s) then defAll tkB f s rets
      else none
  | .callIf c g args =>
      if !tkOf tkB f c && kindsOk P tkB f g args && args.all (useOk tkB f s) then some s else none
  | .dispatch x fs args rets =>
      if !tkOf tkB f x && fs.all (fun g => kindsOk P tkB f g args && retKindsOk tkB trB f g rets) &&
        args.all (useOk tkB f s) then defAll tkB f s rets else none
  | .ret vs => if retKindsOk tkB trB f f vs && vs.all (useOk tkB f s) then some s else none

/-- A block's check, in order. -/
def chkList (f : FnId) (s : KS) : List Stmt → Option KS
  | [] => some s
  | st :: ss => (chkStmt f s st).bind fun s' => chkList f s' ss

/-- Arms' checks, each from `s`, met. -/
def chkArms (f : FnId) (s : KS) : List (List Stmt) → Option KS
  | [] => some s
  | [a] => chkList f s a
  | a :: as => meetK (chkList f s a) (chkArms f s as)
end

/-- `tkB` with `f`'s entry `T`: the function's own entry read once. -/
def tkWith (tkB : FnId → ℕ) (f : FnId) (T : ℕ) : FnId → ℕ := fun g => bif Nat.beq g f then T else tkB g

theorem tkWith_self (tkB : FnId → ℕ) (f : FnId) : tkWith tkB f (tkB f) = tkB := by
  funext g
  unfold tkWith
  cases h : Nat.beq g f
  · rfl
  · rw [Nat.eq_of_beq_eq_true h]; rfl

/-- The bit set of values. -/
def bitsOf : List V → ℕ
  | [] => 0
  | v :: vs => addB (bitsOf vs) v

/-- **A function passes the check**: parameters `V.param 0, …`, its body from its token parameters. -/
def _root_.LeanVM.Guest.Core.Fn.tokOk (fn : Fn) : Bool :=
  fn.params == (List.range fn.params.length).map V.param &&
    kseq (tkB fn.id) fun T =>
      (chkList P (tkWith tkB fn.id T) trB fn.id (bitsOf (fn.params.filter (tkOf (tkWith tkB fn.id T) fn.id)),
        bitsOf (fn.params.filter (tkOf (tkWith tkB fn.id T) fn.id))) fn.body).isSome

/-! ## Soundness -/

theorem testBit_addB {B : ℕ} {v w : V} : tb (addB B v) w = (tb B w || w.idx == v.idx) := by
  simp only [tb, addB, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases h : v.idx = w.idx
  · rw [h]; simp
  · have h' : w.idx ≠ v.idx := Ne.symm h
    simp [h, h']

theorem eq_of_isN {v w : V} (hv : vIsN v = true) (hw : vIsN w = true) (h : w.idx = v.idx) : w = v := by
  simp only [vIsN, Bool.and_eq_true, List.isEmpty_iff, Nat.beq_eq] at hv hw
  cases v; cases w
  simp_all

variable {P tkB trB}

/-- The bit sets describe the defined tokens `D`. -/
def KInv (f : FnId) (D : List V) (s : KS) : Prop :=
  (∀ v ∈ D, tkOf tkB f v = true) ∧ (∀ v ∈ D, tb s.2 v = true) ∧
    ∀ v, tkOf tkB f v = true → tb s.1 v = true → vIsN v = true → v ∈ D

variable (P tkB trB) in
/-- Events typed from `D`, falling through to `D'`. -/
def PathFall (f : FnId) : List V → List Ev → List V → Prop
  | D, [], D' => D' = D
  | D, e :: es, D' => EvTyped P (tkOf tkB) (trOf trB) f D e ∧ PathFall f (D ++ evDefs (tkOf tkB f) D e) es D'


section Sound

variable {f : FnId}

theorem pathFall_append : ∀ {D D1 D2 : List V} {es1 es2 : List Ev}, PathFall P tkB trB f D es1 D1 →
    PathFall P tkB trB f D1 es2 D2 → PathFall P tkB trB f D (es1 ++ es2) D2
  | _, _, _, [], _, h1, h2 => by cases h1; exact h2
  | _, _, _, _ :: _, _, h1, h2 => ⟨h1.1, pathFall_append h1.2 h2⟩

theorem pathFall_typed : ∀ {D D1 : List V} {es1 es2 : List Ev} {vs : List V}, PathFall P tkB trB f D es1 D1 →
    PathTyped P (tkOf tkB) (trOf trB) f D1 es2 vs → PathTyped P (tkOf tkB) (trOf trB) f D (es1 ++ es2) vs
  | _, _, [], _, _, h1, h2 => by cases h1; exact h2
  | _, _, _ :: _, _, _, h1, h2 => ⟨h1.1, pathFall_typed h1.2 h2⟩

theorem pathFall_one {D : List V} {e : Ev} (h : EvTyped P (tkOf tkB) (trOf trB) f D e) :
    PathFall P tkB trB f D [e] (D ++ evDefs (tkOf tkB f) D e) := ⟨h, rfl⟩

theorem kinv_use {D : List V} {s : KS} {v : V} (hI : KInv (tkB := tkB) f D s) (h : useOk tkB f s v = true) :
    tkOf tkB f v = true → v ∈ D := fun ht => by
  simp only [useOk, ht, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact hI.2.2 v ht h.1 h.2

theorem kinv_append_nil {D : List V} {s : KS} (hI : KInv (tkB := tkB) f D s) : KInv (tkB := tkB) f (D ++ []) s := by
  rw [List.append_nil]; exact hI

theorem kinv_defT {D : List V} {s s' : KS} {v : V} (hI : KInv (tkB := tkB) f D s) (h : defT tkB f s v = some s') :
    (tkOf tkB f v = true → v ∉ D) ∧ KInv (tkB := tkB) f (D ++ if tkOf tkB f v = true then [v] else []) s' := by
  by_cases ht : tkOf tkB f v = true
  · simp only [defT, ht, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i hc
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
      cases h
      refine ⟨fun _ hv => hc.1 (hI.2.1 v hv), ?_⟩
      simp only [ht, ↓reduceIte]
      refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw h1 h2 => ?_⟩
      · rcases List.mem_append.mp hw with hw | hw
        · exact hI.1 w hw
        · rw [List.mem_singleton.mp hw]; exact ht
      · rw [testBit_addB]
        rcases List.mem_append.mp hw with hw | hw
        · rw [hI.2.1 w hw, Bool.true_or]
        · rw [List.mem_singleton.mp hw]; simp
      · rw [testBit_addB, Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · exact List.mem_append_left _ (hI.2.2 w hw h1 h2)
        · exact List.mem_append_right _ (List.mem_singleton.mpr (eq_of_isN hc.2 h2 (by simpa using h1)))
  · simp only [defT, ht, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    simp only [ht, Bool.false_eq_true, ↓reduceIte, false_imp_iff, true_and]
    exact kinv_append_nil hI

theorem kinv_defAll : ∀ {vs : List V} {D : List V} {s s' : KS}, KInv (tkB := tkB) f D s →
    defAll tkB f s vs = some s' →
    (∀ v ∈ vs, tkOf tkB f v = true → v ∉ D) ∧ (vs.filter (tkOf tkB f)).Nodup ∧
      KInv (tkB := tkB) f (D ++ vs.filter (tkOf tkB f)) s'
  | [], D, s, s', hI, h => by
      simp only [defAll, Option.some.injEq] at h; subst h
      simp only [List.not_mem_nil, false_imp_iff, implies_true, List.filter_nil, List.nodup_nil, true_and]
      exact kinv_append_nil hI
  | v :: vs, D, s, s', hI, h => by
      simp only [defAll, Option.bind_eq_some_iff] at h
      obtain ⟨s1, h1, h2⟩ := h
      obtain ⟨hv, hI1⟩ := kinv_defT hI h1
      obtain ⟨hvs, hnd, hI2⟩ := kinv_defAll hI1 h2
      by_cases ht : tkOf tkB f v = true
      · simp only [ht, ↓reduceIte] at hvs hI2
        refine ⟨fun w hw hwt => ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact hv hwt
          · exact fun h => hvs w hw hwt (List.mem_append_left _ h)
        · rw [List.filter_cons_of_pos ht, List.nodup_cons]
          exact ⟨fun h => hvs v (List.mem_filter.mp h).1 ht (List.mem_append_right _ (List.mem_singleton_self _)), hnd⟩
        · rw [List.filter_cons_of_pos ht]; simpa using hI2
      · simp only [ht, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hvs hI2
        refine ⟨fun w hw hwt => ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact absurd hwt ht
          · exact hvs w hw hwt
        · rw [List.filter_cons_of_neg ht]; exact hnd
        · rw [List.filter_cons_of_neg ht]; exact hI2

theorem kinv_meet_left {D : List V} {a b : KS} (hI : KInv (tkB := tkB) f D a) :
    KInv (tkB := tkB) f D (a.1 &&& b.1, a.2 ||| b.2) :=
  ⟨hI.1, fun v hv => by have := hI.2.1 v hv; simp only [tb] at this ⊢; simp [Nat.testBit_or, this],
    fun v ht h1 h2 => hI.2.2 v ht (by simp only [tb, Nat.testBit_and, Bool.and_eq_true] at h1; exact h1.1) h2⟩

theorem kinv_meet_right {D : List V} {a b : KS} (hI : KInv (tkB := tkB) f D b) :
    KInv (tkB := tkB) f D (a.1 &&& b.1, a.2 ||| b.2) :=
  ⟨hI.1, fun v hv => by have := hI.2.1 v hv; simp only [tb] at this ⊢; simp [Nat.testBit_or, this],
    fun v ht h1 h2 => hI.2.2 v ht (by simp only [tb, Nat.testBit_and, Bool.and_eq_true] at h1; exact h1.2) h2⟩

theorem meetK_some {x y : Option KS} {s' : KS} (h : meetK x y = some s') :
    ∃ a b, x = some a ∧ y = some b ∧ s' = (a.1 &&& b.1, a.2 ||| b.2) := by
  cases x <;> cases y <;> simp_all [meetK]

/-- **An atom that passes is typed**, and the bit sets describe what it defines. -/
theorem chkAtom_sound {D : List V} {s s' : KS} {a : Atom} (hI : KInv (tkB := tkB) f D s)
    (h : chkAtom tkB f s a = some s') :
    EvTyped P (tkOf tkB) (trOf trB) f D (.atom a) ∧ KInv (tkB := tkB) f (D ++ evDefs (tkOf tkB f) D (.atom a)) s' := by
  cases a with
  | keccak msgs tok outs imm fl =>
      simp only [chkAtom] at h
      by_cases hc : fl.more = true ∧ tkOf tkB f (outs.getD 2 default) = true
      · have hc' : (fl.more && tkOf tkB f (outs.getD 2 default)) = true := by rw [hc.1, hc.2]; rfl
        simp only [hc', ↓reduceIte] at h
        obtain ⟨hv, hI'⟩ := kinv_defT hI h
        refine ⟨fun _ => hv hc.2, ?_⟩
        simp only [evDefs, hc, and_self, ↓reduceIte]
        simp only [hc.2, ↓reduceIte] at hI'
        exact hI'
      · have hc' : (fl.more && tkOf tkB f (outs.getD 2 default)) = false := by
          cases h1 : fl.more <;> cases h2 : tkOf tkB f (outs.getD 2 default) <;> simp_all
        simp only [hc', Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨fun h' => absurd h' hc, ?_⟩
        simp only [evDefs, hc, ↓reduceIte, List.append_nil]
        exact hI
  | copy d x =>
      simp only [chkAtom] at h
      split at h
      · cases h
      · rename_i hk
        have hk' : tkOf tkB f d = tkOf tkB f x := by simpa using hk
        split at h
        · rename_i hd
          split at h
          · rename_i hu
            obtain ⟨hv, hI'⟩ := kinv_defT hI h
            refine ⟨⟨hk', fun _ => ⟨kinv_use hI hu (hk' ▸ hd), hv hd⟩⟩, ?_⟩
            simpa [evDefs, hd] using hI'
          · cases h
        · rename_i hd
          rw [Option.some.injEq] at h; subst h
          refine ⟨⟨hk', fun h' => absurd h' hd⟩, ?_⟩
          simpa [evDefs, hd] using kinv_append_nil hI
  | load d p off =>
      simp only [chkAtom] at h
      split at h
      · cases h
      · rename_i hp
        have hp' : tkOf tkB f p = false := by simpa using hp
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hc
          obtain ⟨hv, hI'⟩ := kinv_defT hI h
          have hdD : d ∉ D := hv hc.1
          refine ⟨hp', ?_⟩
          simpa [evDefs, hc.1, hdD] using hI'
        · rename_i hc
          rw [Option.some.injEq] at h; subst h
          refine ⟨hp', ?_⟩
          by_cases hd : tkOf tkB f d = true
          · have hm : tb s.1 d = true ∧ vIsN d = true := by
              simpa [hd] using hc
            have hdD : d ∈ D := hI.2.2 d hd hm.1 hm.2
            simpa [evDefs, hd, hdD] using kinv_append_nil hI
          · simpa [evDefs, hd] using kinv_append_nil hI
  | hint hh =>
      simp only [chkAtom] at h
      split at h
      · rename_i hu
        rw [Option.some.injEq] at h; subst h
        exact ⟨fun v hv => by simpa using List.all_eq_true.mp hu v hv, by simpa [evDefs] using kinv_append_nil hI⟩
      · cases h
  | _ =>
      simp only [chkAtom] at h
      split at h
      · rename_i hu
        rw [Option.some.injEq] at h; subst h
        exact ⟨fun v hv => by simpa using List.all_eq_true.mp hu v hv, by simpa [evDefs] using kinv_append_nil hI⟩
      · cases h


variable (P tkB trB f) in
/-- What a passing check gives a path's outcome from the defined tokens `D`: one that falls through typed, to
tokens the bit sets `s'` describe; one that returns typed. -/
def SoundOut (D : List V) (s' : KS) : Out → Prop
  | .fall es => ∃ D', PathFall P tkB trB f D es D' ∧ KInv (tkB := tkB) f D' s'
  | .ret es vs => PathTyped P (tkOf tkB) (trOf trB) f D es vs
  | .stuck => True

theorem soundOut_pre {D D1 : List V} {es : List Ev} {s' : KS} (h1 : PathFall P tkB trB f D es D1) :
    ∀ {o : Out}, SoundOut P tkB trB f D1 s' o → SoundOut P tkB trB f D s' (o.pre es)
  | .fall _, ⟨D', h2, hI⟩ => ⟨D', pathFall_append h1 h2, hI⟩
  | .ret _ _, h => pathFall_typed h1 h
  | .stuck, _ => trivial

theorem soundOut_mono {D : List V} {a b : KS} (hk : ∀ D', KInv (tkB := tkB) f D' a → KInv (tkB := tkB) f D' b) :
    ∀ {o : Out}, SoundOut P tkB trB f D a o → SoundOut P tkB trB f D b o
  | .fall _, ⟨D', h2, hI⟩ => ⟨D', h2, hk D' hI⟩
  | .ret _ _, h => h
  | .stuck, _ => trivial

theorem pick_out {σ : Val} {x : V} {args rets : List V} : ∀ (fs : List FnId) (j : ℕ),
    (∀ es, pick σ x args rets j fs = .fall es → ∃ g ∈ fs, es = [.call g args rets]) ∧
      ∀ es vs, pick σ x args rets j fs ≠ .ret es vs
  | [], _ => ⟨fun es h => by simp [pick] at h, fun es vs h => by simp [pick] at h⟩
  | g :: fs, j => by
      unfold pick
      split
      · exact ⟨fun es h => ⟨g, List.mem_cons_self, by cases h; rfl⟩, fun es vs h => by cases h⟩
      · obtain ⟨h1, h2⟩ := pick_out fs (j + 1)
        exact ⟨fun es h => let ⟨g', hg, e⟩ := h1 es h; ⟨g', List.mem_cons_of_mem _ hg, e⟩, h2⟩

theorem callKinds_of {g : FnId} {args : List V} (h : kindsOk P tkB f g args = true) :
    CallKinds P (tkOf tkB) f g args := by
  unfold kindsOk at h
  split at h
  · rename_i fn hf; exact ⟨fn, hf, by simpa using h⟩
  · cases h

theorem retKinds_of {g : FnId} {rets : List V} (h : retKindsOk tkB trB f g rets = true) :
    rets.map (tkOf tkB f) = (List.range rets.length).map (trOf trB g) := by
  simpa [retKindsOk] using h

theorem uses_of {D : List V} {s : KS} {args : List V} (hI : KInv (tkB := tkB) f D s)
    (h : args.all (useOk tkB f s) = true) : ∀ v ∈ args, tkOf tkB f v = true → v ∈ D :=
  fun v hv => kinv_use hI (List.all_eq_true.mp h v hv)

mutual
/-- **A statement that passes has typed paths.** -/
theorem chkStmt_sound {σ : Val} : ∀ (st : Stmt) {s s' : KS} {D : List V}, chkStmt P tkB trB f s st = some s' →
    KInv (tkB := tkB) f D s → SoundOut P tkB trB f D s' (walk1 σ st)
  | .atom a, s, s', D, h, hI => by
      obtain ⟨ht, hI'⟩ := chkAtom_sound (P := P) (trB := trB) hI h
      exact ⟨_, pathFall_one ht, hI'⟩
  | .ite c z n, s, s', D, h, hI => by
      simp only [chkStmt] at h
      split at h
      · cases h
      · rename_i hc
        obtain ⟨a, b, ha, hb, rfl⟩ := meetK_some h
        have hc' : tkOf tkB f c = false := by simpa using hc
        rw [walk1]
        refine soundOut_pre (pathFall_one (e := .inK c) hc') ?_
        split
        · exact soundOut_mono (fun _ h => kinv_meet_left h) (chkList_sound z ha (kinv_append_nil hI))
        · exact soundOut_mono (fun _ h => kinv_meet_right h) (chkList_sound n hb (kinv_append_nil hI))
  | .match_ x arms, s, s', D, h, hI => by
      simp only [chkStmt] at h
      split at h
      · cases h
      · rw [walk1]; exact chkArms_sound x arms 0 h hI
  | .call g args rets, s, s', D, h, hI => by
      simp only [chkStmt] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hv, hnd, hI'⟩ := kinv_defAll hI h
        exact ⟨_, pathFall_one ⟨callKinds_of hc.1.1, uses_of hI hc.2, retKinds_of hc.1.2, hv, hnd⟩, hI'⟩
      · cases h
  | .callIf c g args, s, s', D, h, hI => by
      simp only [chkStmt] at h
      split at h
      · rename_i hc
        rw [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        have hk := callKinds_of (P := P) hc.1.2
        have hu := uses_of hI hc.2
        rw [walk1]
        refine ⟨D ++ [] ++ [], ⟨hc.1.1, ?_, ?_⟩, kinv_append_nil (kinv_append_nil hI)⟩
        · split
          · exact ⟨hk, fun v hv ht => List.mem_append_left _ (hu v hv ht)⟩
          · exact ⟨hk, fun v hv ht => List.mem_append_left _ (hu v hv ht), by simp, by simp, by simp⟩
        · split <;> rfl
      · cases h
  | .dispatch x fs args rets, s, s', D, h, hI => by
      simp only [chkStmt] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hv, hnd, hI'⟩ := kinv_defAll hI h
        rw [walk1]
        obtain ⟨hf, hr⟩ := pick_out (σ := σ) (x := x) (args := args) (rets := rets) fs 0
        cases hp : pick σ x args rets 0 fs with
        | fall es =>
            obtain ⟨g, hg, rfl⟩ := hf es hp
            have hgk := List.all_eq_true.mp hc.1.2 g hg
            simp only [Bool.and_eq_true] at hgk
            exact ⟨_, pathFall_one ⟨callKinds_of hgk.1, uses_of hI hc.2, retKinds_of hgk.2, hv, hnd⟩, hI'⟩
        | ret es vs => exact absurd hp (hr es vs)
        | stuck => trivial
      · cases h
  | .ret vs, s, s', D, h, hI => by
      simp only [chkStmt] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        rw [walk1]
        exact ⟨retKinds_of hc.1, uses_of hI hc.2⟩
      · cases h

/-- **A block that passes has typed paths.** -/
theorem chkList_sound {σ : Val} : ∀ (ss : List Stmt) {s s' : KS} {D : List V},
    chkList P tkB trB f s ss = some s' → KInv (tkB := tkB) f D s → SoundOut P tkB trB f D s' (walk σ ss)
  | [], s, s', D, h, hI => by
      simp only [chkList, Option.some.injEq] at h; subst h
      rw [walk]; exact ⟨D, rfl, hI⟩
  | st :: ss, s, s', D, h, hI => by
      simp only [chkList, Option.bind_eq_some_iff] at h
      obtain ⟨s1, h1, h2⟩ := h
      have hst := chkStmt_sound (σ := σ) st h1 hI
      rw [walk]
      cases hw : walk1 σ st with
      | fall es1 =>
          rw [hw] at hst
          obtain ⟨D1, hp, hI1⟩ := hst
          exact soundOut_pre hp (chkList_sound ss h2 hI1)
      | ret es vs => rw [hw] at hst; exact hst
      | stuck => trivial

/-- **Arms that pass have typed paths.** -/
theorem chkArms_sound {σ : Val} (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ) {s s' : KS} {D : List V},
    chkArms P tkB trB f s arms = some s' → KInv (tkB := tkB) f D s → SoundOut P tkB trB f D s' (walkArms σ x j arms)
  | [], _, _, _, _, _, _ => by rw [walkArms]; trivial
  | [a], j, s, s', D, h, hI => by
      simp only [chkArms] at h
      unfold walkArms
      split
      · exact chkList_sound a h hI
      · rw [walkArms]; trivial
  | a :: b :: as, j, s, s', D, h, hI => by
      simp only [chkArms] at h
      obtain ⟨a', b', ha, hb, rfl⟩ := meetK_some h
      unfold walkArms
      split
      · exact soundOut_mono (fun _ h => kinv_meet_left h) (chkList_sound a ha hI)
      · exact soundOut_mono (fun _ h => kinv_meet_right h) (chkArms_sound x (b :: as) (j + 1) hb hI)
end


mutual
theorem chkStmt_conds : ∀ (st : Stmt) {s s' : KS}, chkStmt P tkB trB f s st = some s' →
    ∀ v ∈ Stmt.conds st, tkOf tkB f v = false
  | .atom _, _, _, _ => fun _ h => by simp [Stmt.conds] at h
  | .ite c z n, s, s', h => by
      simp only [chkStmt] at h
      split at h
      · cases h
      · rename_i hc
        obtain ⟨a, b, ha, hb, -⟩ := meetK_some h
        intro v hv
        simp only [Stmt.conds, List.mem_cons, List.mem_append] at hv
        rcases hv with rfl | hv | hv
        · simpa using hc
        · exact chkList_conds z ha v hv
        · exact chkList_conds n hb v hv
  | .match_ x arms, s, s', h => by
      simp only [chkStmt] at h
      split at h
      · cases h
      · rename_i hc
        intro v hv
        simp only [Stmt.conds, List.mem_cons] at hv
        rcases hv with rfl | hv
        · simpa using hc
        · exact chkArms_conds arms h v hv
  | .call .., _, _, _ => fun _ h => by simp [Stmt.conds] at h
  | .callIf c g args, s, s', h => by
      simp only [chkStmt] at h
      split at h
      · rename_i hc
        intro v hv
        simp only [Stmt.conds, List.mem_singleton] at hv
        subst hv
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact hc.1.1
      · cases h
  | .dispatch x fs args rets, s, s', h => by
      simp only [chkStmt] at h
      split at h
      · rename_i hc
        intro v hv
        simp only [Stmt.conds, List.mem_singleton] at hv
        subst hv
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact hc.1.1
      · cases h
  | .ret _, _, _, _ => fun _ h => by simp [Stmt.conds] at h

theorem chkList_conds : ∀ (ss : List Stmt) {s s' : KS}, chkList P tkB trB f s ss = some s' →
    ∀ v ∈ Stmt.condsList ss, tkOf tkB f v = false
  | [], _, _, _ => fun _ h => by simp [Stmt.condsList] at h
  | st :: ss, s, s', h => by
      simp only [chkList, Option.bind_eq_some_iff] at h
      obtain ⟨s1, h1, h2⟩ := h
      intro v hv
      simp only [Stmt.condsList, List.mem_append] at hv
      rcases hv with hv | hv
      · exact chkStmt_conds st h1 v hv
      · exact chkList_conds ss h2 v hv

theorem chkArms_conds : ∀ (arms : List (List Stmt)) {s s' : KS}, chkArms P tkB trB f s arms = some s' →
    ∀ v ∈ Stmt.condsArms arms, tkOf tkB f v = false
  | [], _, _, _ => fun _ h => by simp [Stmt.condsArms] at h
  | [a], s, s', h => by
      simp only [chkArms] at h
      intro v hv
      simp only [Stmt.condsArms, List.mem_append] at hv
      rcases hv with hv | hv
      · exact chkList_conds a h v hv
      · simp at hv
  | a :: b :: as, s, s', h => by
      simp only [chkArms] at h
      obtain ⟨a', b', ha, hb, -⟩ := meetK_some h
      intro v hv
      simp only [Stmt.condsArms, List.mem_append] at hv
      rcases hv with hv | hv
      · exact chkList_conds a ha v hv
      · exact chkArms_conds (b :: as) hb v (by simpa [Stmt.condsArms] using hv)
end

theorem tb_bitsOf : ∀ {vs : List V} {w : V}, tb (bitsOf vs) w = true ↔ ∃ v ∈ vs, v.idx = w.idx
  | [], w => by simp [bitsOf, tb]
  | v :: vs, w => by
      rw [bitsOf, testBit_addB, Bool.or_eq_true, tb_bitsOf]
      simp only [beq_iff_eq, List.mem_cons, exists_eq_or_imp]
      exact or_comm.trans (or_congr_left ⟨fun h => h.symm, fun h => h.symm⟩)

theorem kinv_params {params : List V} (hp : params = (List.range params.length).map V.param) :
    KInv (tkB := tkB) f (params.filter (tkOf tkB f))
      (bitsOf (params.filter (tkOf tkB f)), bitsOf (params.filter (tkOf tkB f))) := by
  have hN : ∀ v ∈ params, vIsN v = true := fun v hv => by
    rw [hp] at hv
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hv
    rfl
  refine ⟨fun v hv => (List.mem_filter.mp hv).2, fun v hv => tb_bitsOf.mpr ⟨v, hv, rfl⟩, fun w hw h1 h2 => ?_⟩
  obtain ⟨v, hv, he⟩ := tb_bitsOf.mp h1
  rw [eq_of_isN (hN v (List.mem_filter.mp hv).1) h2 he.symm]
  exact hv

end Sound

/-- **A program whose functions pass the check is typed by its token values.** -/
theorem tokTyped_of_check (h : ∀ fn ∈ P, fn.tokOk P tkB trB = true) : TokTyped P (tkOf tkB) (trOf trB) := by
  have hp : ∀ fn ∈ P, fn.params = (List.range fn.params.length).map V.param := fun fn hfn => by
    have := h fn hfn
    simp only [Fn.tokOk, Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  have hc : ∀ fn ∈ P, ∃ s', chkList P tkB trB fn.id (bitsOf (fn.params.filter (tkOf tkB fn.id)),
      bitsOf (fn.params.filter (tkOf tkB fn.id))) fn.body = some s' := fun fn hfn => by
    have := h fn hfn
    simp only [Fn.tokOk, kseq_eq, tkWith_self, Bool.and_eq_true, Option.isSome_iff_exists] at this
    exact this.2
  refine ⟨fun fn hfn => ?_, fun fn hfn v hv => ?_, fun fn hfn σ es vs hw => ?_⟩
  · rw [hp fn hfn]
    exact List.Nodup.map (fun a b e => by simpa [V.param] using e) List.nodup_range
  · obtain ⟨s', hs⟩ := hc fn hfn
    exact chkList_conds fn.body hs v hv
  · obtain ⟨s', hs⟩ := hc fn hfn
    have := chkList_sound (σ := σ) fn.body hs (kinv_params (hp fn hfn))
    rw [hw] at this
    exact this

end

end LeanVM.Guest.Memory
