/-
  LeanVM.Guest.Memory.RetokCheck

  A program's token typing as a check of each body: the token values as bit sets and each callee's kinds as one
  number, a pass over the statements with the tokens defined on every path (`must`), on some (`may`) and used on some
  (`used`), its soundness for `TokTyped` and `TokAffine`, and the form the kernel evaluates.
-/

module

public import LeanVM.Guest.Memory.RetokAffine
public import LeanVM.Guest.Local.Fold

/-!
# Checking the token typing

`tkB f` holds bit `k` when value `V.n k` of `f` holds a token. `sg g` is function `g`'s signature: its parameter
count, its parameters' kinds and its returned values' kinds (`sgN`, `sgP`, `sgR`), so that a call reads one number of
its callee; `trS sg` are the return kinds. `chkList` passes over a block with three bit sets of token values: `must`,
defined on every path to the statement, `may`, on some, and `used`, used on some. A use of a token (a linked
`KECCAK`'s token, a copy's source, an argument, a returned value, a token load that stores) must be in `must` and not
in `used`, and joins `used`; any other token a `KECCAK` names but its `more` output must be in `must`; a definition (a
`more` output, a copy, a token load that reads, a call's return) not in `may`; a token load whose value is in `must`
stores it. Branches meet by intersecting `must` and joining `may` and `used`.

`Fn.tokOk`: a function's parameters are `V.param 0, …`, its signature gives their count and kinds, and its body
passes from its token parameters. `tokTyped_of_check`, `tokAffine_of_check`: a program whose functions are numbered
`1` to `N` and each pass is `TokTyped` and `TokAffine`.

`Fn.tokOkK` is the check as the kernel evaluates it (`tokOkK_eq`): the statements by their recursors, one dispatch per
atom with closed cases, the bits by native operations, `Option` bound by `bindO`.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core
open LeanVM.Guest.Local (bindO seqN seqN_eq)

@[expose] public section

/-- `v` is `V.n v.idx`. -/
def vIsN (v : V) : Bool := v.path.isEmpty && Nat.beq v.tag 0

/-- Bit `v.idx` of `B`. -/
def tb (B : ℕ) (v : V) : Bool := Nat.testBit B v.idx

/-- `B` with bit `v.idx` set. -/
def addB (B : ℕ) (v : V) : ℕ := B ||| 1 <<< v.idx

/-- The three bit sets of the check: tokens defined on every path, on some, and used on some. -/
structure KS where
  must : ℕ
  may : ℕ
  used : ℕ

/-- Two branches' bit sets met. -/
def KS.meet (a b : KS) : KS := ⟨a.must &&& b.must, a.may ||| b.may, a.used ||| b.used⟩

/-- The parameter count of signature `S`. -/
def sgN (S : ℕ) : ℕ := S % 2 ^ 8

/-- The parameters' kinds of signature `S`, bit `i` for parameter `i`. -/
def sgP (S : ℕ) : ℕ := S / 2 ^ 8 % 2 ^ 32

/-- The returned values' kinds of signature `S`, bit `i` for the `i`-th. -/
def sgR (S : ℕ) : ℕ := S / 2 ^ 40

variable (N : ℕ) (tkB sg : FnId → ℕ)

/-- The token values of the bit sets `tkB`. -/
def tkOf (f : FnId) (v : V) : Bool := tb (tkB f) v

/-- The return kinds of the bit sets `trB`. -/
def trOf (trB : FnId → ℕ) (f : FnId) (i : ℕ) : Bool := Nat.testBit (trB f) i

/-- The return kinds of the signatures `sg`. -/
def trS (g : FnId) : ℕ := sgR (sg g)

/-- A use: of no token, or of one defined on every path and used on none, then used. -/
def useT (f : FnId) (s : KS) (v : V) : Option KS :=
  if tkOf tkB f v then
    (if tb s.must v && vIsN v && !tb s.used v then some { s with used := addB s.used v } else none)
  else some s

/-- A definition: of no token, or of one defined on no path. -/
def defT (f : FnId) (s : KS) (v : V) : Option KS :=
  if tkOf tkB f v then
    (if tb s.may v || !vIsN v then none else some { s with must := addB s.must v, may := addB s.may v })
  else some s

/-- A value a `KECCAK` names: no token, one defined on every path, or its `more` output `o`. -/
def kUseOk (f : FnId) (s : KS) (o : V) (more : Bool) (v : V) : Bool :=
  !tkOf tkB f v || (tb s.must v && vIsN v) || (more && decide (v = o))

/-- Uses in order. -/
def useAll (f : FnId) : KS → List V → Option KS
  | s, [] => some s
  | s, v :: vs => (useT tkB f s v).bind fun s' => useAll f s' vs

/-- Definitions in order. -/
def defAll (f : FnId) : KS → List V → Option KS
  | s, [] => some s
  | s, v :: vs => (defT tkB f s v).bind fun s' => defAll f s' vs

/-- A call's arguments, of a caller with token bits `T`, of its callee's parameters' kinds, the callee one of `1`
to `N`. -/
def kindsOk (T : ℕ) (g : FnId) (args : List V) : Bool :=
  Nat.ble 1 g && Nat.ble g N && args.map (tb T) == (List.range (sgN (sg g))).map (Nat.testBit (sgP (sg g)))

/-- Returned values, of a caller with token bits `T`, of `g`'s return kinds. -/
def retKindsOk (T : ℕ) (g : FnId) (rets : List V) : Bool :=
  rets.map (tb T) == (List.range rets.length).map (Nat.testBit (sgR (sg g)))

/-- An atom's check. -/
def chkAtom (f : FnId) (s : KS) : Atom → Option KS
  | .keccak msgs tok outs _ fl =>
      if (!fl.more || tkOf tkB f (outs.getD 2 default)) && (!fl.linked || tkOf tkB f tok) &&
        (msgs ++ tok :: outs).all (kUseOk tkB f s (outs.getD 2 default) fl.more)
      then (if fl.linked then useT tkB f s tok else some s).bind fun s1 =>
        if fl.more then defT tkB f s1 (outs.getD 2 default) else some s1
      else none
  | .copy d x =>
      if tkOf tkB f d != tkOf tkB f x then none
      else if tkOf tkB f d then (useT tkB f s x).bind fun s1 => defT tkB f s1 d else some s
  | .load d p _ =>
      if tkOf tkB f p then none
      else if tkOf tkB f d && !(tb s.must d && vIsN d) then defT tkB f s d else useT tkB f s d
  | a => if (atomUses a ++ atomTmps a).all fun v => !tkOf tkB f v then some s else none

/-- Two branches meet. -/
def meetK : Option KS → Option KS → Option KS
  | some a, some b => some (a.meet b)
  | _, _ => none

mutual
/-- A statement's check. -/
def chkStmt (f : FnId) (s : KS) : Stmt → Option KS
  | .atom a => chkAtom tkB f s a
  | .ite c z n => if tkOf tkB f c then none else meetK (chkList f s z) (chkList f s n)
  | .match_ x arms => if tkOf tkB f x then none else chkArms f s arms
  | .call g args rets =>
      if kindsOk N sg (tkB f) g args && retKindsOk sg (tkB f) g rets then
        (useAll tkB f s args).bind fun s1 => defAll tkB f s1 rets
      else none
  | .callIf c g args =>
      if !tkOf tkB f c && kindsOk N sg (tkB f) g args then useAll tkB f s args else none
  | .dispatch x fs args rets =>
      if !tkOf tkB f x && fs.all (fun g => kindsOk N sg (tkB f) g args && retKindsOk sg (tkB f) g rets) then
        (useAll tkB f s args).bind fun s1 => defAll tkB f s1 rets
      else none
  | .ret vs => if retKindsOk sg (tkB f) f vs then useAll tkB f s vs else none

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

/-- **A function passes the check**: parameters `V.param 0, …`, its signature their count and kinds, its body from
its token parameters (its token bits below its parameter count), none used. -/
def _root_.LeanVM.Guest.Core.Fn.tokOk (fn : Fn) : Bool :=
  fn.params == (List.range fn.params.length).map V.param &&
    (sgN (sg fn.id) == fn.params.length && sgP (sg fn.id) == tkB fn.id % 2 ^ fn.params.length) &&
    (chkList N tkB sg fn.id ⟨tkB fn.id % 2 ^ fn.params.length, tkB fn.id % 2 ^ fn.params.length, 0⟩
      fn.body).isSome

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

variable {P : Core.Program} {N : ℕ} {tkB sg trB : FnId → ℕ}

/-- The bit sets describe the defined tokens `D` and the used `U`. -/
structure KInv (f : FnId) (D U : List V) (s : KS) : Prop where
  tok : ∀ v ∈ D, tkOf tkB f v = true
  may : ∀ v ∈ D, tb s.may v = true
  must : ∀ v, tkOf tkB f v = true → tb s.must v = true → vIsN v = true → v ∈ D
  used : ∀ v ∈ U, tb s.used v = true
  nodup : U.Nodup

/-- A linked `KECCAK`'s token defined before it, among `D`. -/
def LinkDef (D : List V) : Ev → Prop
  | .atom (.keccak _ tok _ _ fl) => fl.linked = true → tok ∈ D
  | _ => True

variable (P tkB trB) in
/-- Events typed and affine from the used `U` and the defined `D`, falling through to `U'` and `D'`. -/
def PathFall (f : FnId) : List V → List V → List Ev → List V → List V → Prop
  | U, D, [], U', D' => U' = U ∧ D' = D
  | U, D, e :: es, U', D' => EvTyped P (tkOf tkB) (trOf trB) f D e ∧ LinkDef D e ∧
      PathFall f (U ++ evUses (tkOf tkB f) D e) (D ++ evDefs (tkOf tkB f) D e) es U' D'

section Sound

variable {f : FnId}

theorem pathFall_append : ∀ {U D U1 D1 U2 D2 : List V} {es1 es2 : List Ev}, PathFall P tkB trB f U D es1 U1 D1 →
    PathFall P tkB trB f U1 D1 es2 U2 D2 → PathFall P tkB trB f U D (es1 ++ es2) U2 D2
  | _, _, _, _, _, _, [], _, h1, h2 => by obtain ⟨rfl, rfl⟩ := h1; exact h2
  | _, _, _, _, _, _, _ :: _, _, h1, h2 => ⟨h1.1, h1.2.1, pathFall_append h1.2.2 h2⟩

theorem pathFall_ret : ∀ {U D U1 D1 : List V} {es1 es2 : List Ev} {vs : List V},
    PathFall P tkB trB f U D es1 U1 D1 →
    PathTyped P (tkOf tkB) (trOf trB) f D1 es2 vs ∧ PathAff (tkOf tkB f) U1 D1 es2 vs →
    PathTyped P (tkOf tkB) (trOf trB) f D (es1 ++ es2) vs ∧ PathAff (tkOf tkB f) U D (es1 ++ es2) vs
  | _, _, _, _, [], _, _, h1, h2 => by obtain ⟨rfl, rfl⟩ := h1; exact h2
  | _, _, _, _, e :: _, _, _, h1, h2 =>
      have ih := pathFall_ret h1.2.2 h2
      ⟨⟨h1.1, ih.1⟩, fun _ _ _ _ _ he => by subst he; exact h1.2.1, ih.2⟩

theorem pathFall_one {U D : List V} {e : Ev} (h : EvTyped P (tkOf tkB) (trOf trB) f D e) (hl : LinkDef D e) :
    PathFall P tkB trB f U D [e] (U ++ evUses (tkOf tkB f) D e) (D ++ evDefs (tkOf tkB f) D e) :=
  ⟨h, hl, rfl, rfl⟩

theorem kinv_append_nil {D U : List V} {s : KS} (hI : KInv (tkB := tkB) f D U s) :
    KInv (tkB := tkB) f (D ++ []) (U ++ []) s := by
  rw [List.append_nil, List.append_nil]; exact hI

theorem kinv_useT {D U : List V} {s s' : KS} {v : V} (hI : KInv (tkB := tkB) f D U s)
    (h : useT tkB f s v = some s') :
    (tkOf tkB f v = true → v ∈ D) ∧ KInv (tkB := tkB) f D (U ++ if tkOf tkB f v = true then [v] else []) s' := by
  by_cases ht : tkOf tkB f v = true
  · simp only [useT, ht, ↓reduceIte] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      cases h
      have hvU : v ∉ U := fun hv => by rw [hI.used v hv] at h3; cases h3
      refine ⟨fun _ => hI.must v ht h1 h2, ?_⟩
      simp only [ht, ↓reduceIte]
      refine ⟨hI.tok, hI.may, hI.must, fun w hw => ?_, ?_⟩
      · show tb (addB s.used v) w = true
        rw [testBit_addB]
        rcases List.mem_append.mp hw with hw | hw
        · rw [hI.used w hw, Bool.true_or]
        · rw [List.mem_singleton.mp hw]; simp
      · refine List.nodup_append.mpr ⟨hI.nodup, List.nodup_singleton v, fun a ha b hb e => hvU ?_⟩
        rw [← List.mem_singleton.mp hb, ← e]; exact ha
    · cases h
  · simp only [useT, ht, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    simp only [ht, Bool.false_eq_true, ↓reduceIte, false_imp_iff, true_and, List.append_nil]
    exact hI

theorem kinv_useAll : ∀ {vs : List V} {D U : List V} {s s' : KS}, KInv (tkB := tkB) f D U s →
    useAll tkB f s vs = some s' →
    (∀ v ∈ vs, tkOf tkB f v = true → v ∈ D) ∧ KInv (tkB := tkB) f D (U ++ vs.filter (tkOf tkB f)) s'
  | [], D, U, s, s', hI, h => by
      simp only [useAll, Option.some.injEq] at h; subst h
      simpa using hI
  | v :: vs, D, U, s, s', hI, h => by
      simp only [useAll, Option.bind_eq_some_iff] at h
      obtain ⟨s1, h1, h2⟩ := h
      obtain ⟨hv, hI1⟩ := kinv_useT hI h1
      obtain ⟨hvs, hI2⟩ := kinv_useAll hI1 h2
      refine ⟨fun w hw hwt => ?_, ?_⟩
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact hv hwt
        · exact hvs w hw hwt
      · by_cases ht : tkOf tkB f v = true
        · simp only [ht, ↓reduceIte] at hI2
          rw [List.filter_cons_of_pos ht]; simpa using hI2
        · simp only [ht, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hI2
          rw [List.filter_cons_of_neg ht]; exact hI2

theorem kinv_defT {D U : List V} {s s' : KS} {v : V} (hI : KInv (tkB := tkB) f D U s)
    (h : defT tkB f s v = some s') :
    (tkOf tkB f v = true → v ∉ D) ∧ KInv (tkB := tkB) f (D ++ if tkOf tkB f v = true then [v] else []) U s' := by
  by_cases ht : tkOf tkB f v = true
  · simp only [defT, ht, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i hc
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
      cases h
      refine ⟨fun _ hv => hc.1 (hI.may v hv), ?_⟩
      simp only [ht, ↓reduceIte]
      refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw h1 h2 => ?_, hI.used, hI.nodup⟩
      · rcases List.mem_append.mp hw with hw | hw
        · exact hI.tok w hw
        · rw [List.mem_singleton.mp hw]; exact ht
      · show tb (addB s.may v) w = true
        rw [testBit_addB]
        rcases List.mem_append.mp hw with hw | hw
        · rw [hI.may w hw, Bool.true_or]
        · rw [List.mem_singleton.mp hw]; simp
      · change tb (addB s.must v) w = true at h1
        rw [testBit_addB, Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · exact List.mem_append_left _ (hI.must w hw h1 h2)
        · exact List.mem_append_right _ (List.mem_singleton.mpr (eq_of_isN hc.2 h2 (by simpa using h1)))
  · simp only [defT, ht, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    simp only [ht, Bool.false_eq_true, ↓reduceIte, false_imp_iff, true_and, List.append_nil]
    exact hI

theorem kinv_defAll : ∀ {vs : List V} {D U : List V} {s s' : KS}, KInv (tkB := tkB) f D U s →
    defAll tkB f s vs = some s' →
    (∀ v ∈ vs, tkOf tkB f v = true → v ∉ D) ∧ (vs.filter (tkOf tkB f)).Nodup ∧
      KInv (tkB := tkB) f (D ++ vs.filter (tkOf tkB f)) U s'
  | [], D, U, s, s', hI, h => by
      simp only [defAll, Option.some.injEq] at h; subst h
      simp only [List.not_mem_nil, false_imp_iff, implies_true, List.filter_nil, List.nodup_nil, true_and,
        List.append_nil]
      exact hI
  | v :: vs, D, U, s, s', hI, h => by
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
          exact ⟨fun h => hvs v (List.mem_filter.mp h).1 ht
            (List.mem_append_right _ (List.mem_singleton_self _)), hnd⟩
        · rw [List.filter_cons_of_pos ht]; simpa using hI2
      · simp only [ht, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hvs hI2
        refine ⟨fun w hw hwt => ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact absurd hwt ht
          · exact hvs w hw hwt
        · rw [List.filter_cons_of_neg ht]; exact hnd
        · rw [List.filter_cons_of_neg ht]; exact hI2

theorem kinv_meet_left {D U : List V} {a b : KS} (hI : KInv (tkB := tkB) f D U a) :
    KInv (tkB := tkB) f D U (a.meet b) :=
  ⟨hI.tok, fun v hv => by have := hI.may v hv; simp only [tb, KS.meet] at this ⊢; simp [Nat.testBit_or, this],
    fun v ht h1 h2 => hI.must v ht (by simp only [tb, KS.meet, Nat.testBit_and, Bool.and_eq_true] at h1; exact h1.1)
      h2,
    fun v hv => by have := hI.used v hv; simp only [tb, KS.meet] at this ⊢; simp [Nat.testBit_or, this],
    hI.nodup⟩

theorem kinv_meet_right {D U : List V} {a b : KS} (hI : KInv (tkB := tkB) f D U b) :
    KInv (tkB := tkB) f D U (a.meet b) :=
  ⟨hI.tok, fun v hv => by have := hI.may v hv; simp only [tb, KS.meet] at this ⊢; simp [Nat.testBit_or, this],
    fun v ht h1 h2 => hI.must v ht (by simp only [tb, KS.meet, Nat.testBit_and, Bool.and_eq_true] at h1; exact h1.2)
      h2,
    fun v hv => by have := hI.used v hv; simp only [tb, KS.meet] at this ⊢; simp [Nat.testBit_or, this],
    hI.nodup⟩

theorem meetK_some {x y : Option KS} {s' : KS} (h : meetK x y = some s') :
    ∃ a b, x = some a ∧ y = some b ∧ s' = a.meet b := by
  cases x <;> cases y <;> simp_all [meetK]

/-- **An atom that passes is typed and affine**, and the bit sets describe what it defines and uses. -/
theorem chkAtom_sound {D U : List V} {s s' : KS} {a : Atom} (hI : KInv (tkB := tkB) f D U s)
    (h : chkAtom tkB f s a = some s') :
    EvTyped P (tkOf tkB) (trOf trB) f D (.atom a) ∧ LinkDef D (.atom a) ∧
      KInv (tkB := tkB) f (D ++ evDefs (tkOf tkB f) D (.atom a)) (U ++ evUses (tkOf tkB f) D (.atom a)) s' := by
  cases a with
  | keccak msgs tok outs imm fl =>
      simp only [chkAtom] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨⟨hm, hl⟩, hu⟩ := hc
        have huse : ∀ v ∈ msgs ++ tok :: outs, tkOf tkB f v = true →
            v ∈ D ∨ (fl.more = true ∧ v = outs.getD 2 default) := fun v hv ht => by
          have := List.all_eq_true.mp hu v hv
          simp only [kUseOk, ht, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq] at this
          rcases this with ⟨h1, h2⟩ | h
          · exact .inl (hI.must v ht h1 h2)
          · exact .inr h
        have hmore : fl.more = true → tkOf tkB f (outs.getD 2 default) = true := fun e => by
          rcases hm with hm | hm
          · rw [e] at hm; cases hm
          · exact hm
        have hlink : fl.linked = true → tkOf tkB f tok = true := fun e => by
          rcases hl with hl | hl
          · rw [e] at hl; cases hl
          · exact hl
        obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
        have hL : (fl.linked = true → tok ∈ D) ∧
            KInv (tkB := tkB) f D (U ++ evUses (tkOf tkB f) D (.atom (.keccak msgs tok outs imm fl))) s1 := by
          by_cases hli : fl.linked = true
          · simp only [hli, ↓reduceIte] at h1
            obtain ⟨hv, hI1⟩ := kinv_useT hI h1
            simp only [hlink hli, ↓reduceIte] at hI1
            exact ⟨fun _ => hv (hlink hli), by simpa [evUses, hli] using hI1⟩
          · simp only [hli, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h1
            subst h1
            exact ⟨fun e => absurd e hli, by simpa [evUses, hli] using hI⟩
        by_cases hmo : fl.more = true
        · simp only [hmo, ↓reduceIte] at h2
          obtain ⟨hv, hI'⟩ := kinv_defT hL.2 h2
          refine ⟨⟨hmore, hlink, huse, fun hc => hv hc.2⟩, hL.1, ?_⟩
          simp only [evDefs, hmo, hmore hmo, and_self, ↓reduceIte]
          simp only [hmore hmo, ↓reduceIte] at hI'
          exact hI'
        · simp only [hmo, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h2
          subst h2
          refine ⟨⟨fun e => absurd e hmo, hlink, huse, fun hc => absurd hc.1 hmo⟩, hL.1, ?_⟩
          have hmo' : fl.more = false := by simpa using hmo
          simp only [evDefs, hmo', Bool.false_eq_true, false_and, ↓reduceIte, List.append_nil]
          exact hL.2
      · cases h
  | copy d x =>
      simp only [chkAtom] at h
      split at h
      · cases h
      · rename_i hk
        have hk' : tkOf tkB f d = tkOf tkB f x := by simpa using hk
        split at h
        · rename_i hd
          have hxt : tkOf tkB f x = true := hk' ▸ hd
          obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨hx, hI1⟩ := kinv_useT hI h1
          obtain ⟨hv, hI'⟩ := kinv_defT hI1 h2
          refine ⟨⟨hk', fun _ => ⟨hx hxt, hv hd⟩⟩, trivial, ?_⟩
          simpa [evDefs, evUses, hd, hxt] using hI'
        · rename_i hd
          rw [Option.some.injEq] at h; subst h
          refine ⟨⟨hk', fun h' => absurd h' hd⟩, trivial, ?_⟩
          simpa [evDefs, evUses, hd] using hI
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
          refine ⟨hp', trivial, ?_⟩
          simpa [evDefs, evUses, hc.1, hdD] using hI'
        · obtain ⟨hdm, hI'⟩ := kinv_useT hI h
          refine ⟨hp', trivial, ?_⟩
          by_cases hd : tkOf tkB f d = true
          · simpa [evDefs, evUses, hd, hdm hd] using hI'
          · simpa [evDefs, evUses, hd] using hI'
  | hint hh =>
      simp only [chkAtom] at h
      split at h
      · rename_i hu
        rw [Option.some.injEq] at h; subst h
        exact ⟨fun v hv => by simpa using List.all_eq_true.mp hu v hv, trivial,
          by simpa [evDefs, evUses] using hI⟩
      · cases h
  | _ =>
      simp only [chkAtom] at h
      split at h
      · rename_i hu
        rw [Option.some.injEq] at h; subst h
        exact ⟨fun v hv => by simpa using List.all_eq_true.mp hu v hv, trivial,
          by simpa [evDefs, evUses] using hI⟩
      · cases h

variable (P tkB trB f) in
/-- What a passing check gives a path's outcome from the used `U` and the defined `D`: one that falls through typed
and affine, to tokens the bit sets `s'` describe; one that returns typed and affine. -/
def SoundOut (U D : List V) (s' : KS) : Out → Prop
  | .fall es => ∃ U' D', PathFall P tkB trB f U D es U' D' ∧ KInv (tkB := tkB) f D' U' s'
  | .ret es vs => PathTyped P (tkOf tkB) (trOf trB) f D es vs ∧ PathAff (tkOf tkB f) U D es vs
  | .stuck => True

theorem soundOut_pre {U D U1 D1 : List V} {es : List Ev} {s' : KS} (h1 : PathFall P tkB trB f U D es U1 D1) :
    ∀ {o : Out}, SoundOut P tkB trB f U1 D1 s' o → SoundOut P tkB trB f U D s' (o.pre es)
  | .fall _, ⟨U', D', h2, hI⟩ => ⟨U', D', pathFall_append h1 h2, hI⟩
  | .ret _ _, h => pathFall_ret h1 h
  | .stuck, _ => trivial

theorem soundOut_mono {U D : List V} {a b : KS}
    (hk : ∀ D' U', KInv (tkB := tkB) f D' U' a → KInv (tkB := tkB) f D' U' b) :
    ∀ {o : Out}, SoundOut P tkB trB f U D a o → SoundOut P tkB trB f U D b o
  | .fall _, ⟨U', D', h2, hI⟩ => ⟨U', D', h2, hk D' U' hI⟩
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

theorem retKinds_of {g : FnId} {rets : List V} (h : retKindsOk sg (tkB f) g rets = true) :
    rets.map (tkOf tkB f) = (List.range rets.length).map (trOf (trS sg) g) := by
  simp only [retKindsOk, beq_iff_eq] at h
  exact h

variable (P N tkB sg f) in
/-- The callees' kinds a call's check gives. -/
abbrev CallsOk : Prop :=
  ∀ {g : FnId} {args : List V}, kindsOk N sg (tkB f) g args = true → CallKinds P (tkOf tkB) f g args

mutual
/-- **A statement that passes has typed and affine paths.** -/
theorem chkStmt_sound {σ : Val} (hK : CallsOk P N tkB sg f) :
    ∀ (st : Stmt) {s s' : KS} {U D : List V}, chkStmt N tkB sg f s st = some s' →
    KInv (tkB := tkB) f D U s → SoundOut P tkB (trS sg) f U D s' (walk1 σ st)
  | .atom a, s, s', U, D, h, hI => by
      obtain ⟨ht, hl, hI'⟩ := chkAtom_sound (P := P) (trB := trS sg) hI h
      exact ⟨_, _, pathFall_one ht hl, hI'⟩
  | .ite c z n, s, s', U, D, h, hI => by
      simp only [chkStmt] at h
      split at h
      · cases h
      · rename_i hc
        obtain ⟨a, b, ha, hb, rfl⟩ := meetK_some h
        have hc' : tkOf tkB f c = false := by simpa using hc
        rw [walk1]
        refine soundOut_pre (pathFall_one (e := .inK c) hc' trivial) ?_
        split
        · exact soundOut_mono (fun _ _ h => kinv_meet_left h) (chkList_sound hK z ha (kinv_append_nil hI))
        · exact soundOut_mono (fun _ _ h => kinv_meet_right h) (chkList_sound hK n hb (kinv_append_nil hI))
  | .match_ x arms, s, s', U, D, h, hI => by
      simp only [chkStmt] at h
      split at h
      · cases h
      · rw [walk1]; exact chkArms_sound hK x arms 0 h hI
  | .call g args rets, s, s', U, D, h, hI => by
      simp only [chkStmt] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨hu, hI1⟩ := kinv_useAll hI h1
        obtain ⟨hv, hnd, hI'⟩ := kinv_defAll hI1 h2
        exact ⟨_, _, pathFall_one ⟨hK hc.1, hu, retKinds_of hc.2, hv, hnd⟩ trivial, hI'⟩
      · cases h
  | .callIf c g args, s, s', U, D, h, hI => by
      simp only [chkStmt] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        have hk := hK hc.2
        obtain ⟨hu, hI'⟩ := kinv_useAll hI h
        rw [walk1]
        by_cases hc0 : σ c = 0
        · simp only [hc0, ↓reduceIte]
          exact ⟨_, _, ⟨hc.1, trivial, ⟨hk, fun v hv ht => List.mem_append_left _ (hu v hv ht)⟩, trivial, rfl,
            rfl⟩, by simpa [evUses, evDefs] using hI'⟩
        · simp only [hc0, ↓reduceIte]
          exact ⟨_, _, ⟨hc.1, trivial, ⟨hk, fun v hv ht => List.mem_append_left _ (hu v hv ht), by simp, by simp,
            by simp⟩, trivial, rfl, rfl⟩, by simpa [evUses, evDefs] using hI'⟩
      · cases h
  | .dispatch x fs args rets, s, s', U, D, h, hI => by
      simp only [chkStmt] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨hu, hI1⟩ := kinv_useAll hI h1
        obtain ⟨hv, hnd, hI'⟩ := kinv_defAll hI1 h2
        rw [walk1]
        obtain ⟨hf, hr⟩ := pick_out (σ := σ) (x := x) (args := args) (rets := rets) fs 0
        cases hp : pick σ x args rets 0 fs with
        | fall es =>
            obtain ⟨g, hg, rfl⟩ := hf es hp
            have hgk := List.all_eq_true.mp hc.2 g hg
            simp only [Bool.and_eq_true] at hgk
            exact ⟨_, _, pathFall_one ⟨hK hgk.1, hu, retKinds_of hgk.2, hv, hnd⟩ trivial, hI'⟩
        | ret es vs => exact absurd hp (hr es vs)
        | stuck => trivial
      · cases h
  | .ret vs, s, s', U, D, h, hI => by
      simp only [chkStmt] at h
      split at h
      · rename_i hc
        obtain ⟨hu, hI'⟩ := kinv_useAll hI h
        rw [walk1]
        exact ⟨⟨retKinds_of hc, hu⟩, hI'.nodup⟩
      · cases h

/-- **A block that passes has typed and affine paths.** -/
theorem chkList_sound {σ : Val} (hK : CallsOk P N tkB sg f) : ∀ (ss : List Stmt) {s s' : KS} {U D : List V},
    chkList N tkB sg f s ss = some s' → KInv (tkB := tkB) f D U s → SoundOut P tkB (trS sg) f U D s' (walk σ ss)
  | [], s, s', U, D, h, hI => by
      simp only [chkList, Option.some.injEq] at h; subst h
      rw [walk]; exact ⟨U, D, ⟨rfl, rfl⟩, hI⟩
  | st :: ss, s, s', U, D, h, hI => by
      simp only [chkList, Option.bind_eq_some_iff] at h
      obtain ⟨s1, h1, h2⟩ := h
      have hst := chkStmt_sound (σ := σ) hK st h1 hI
      rw [walk]
      cases hw : walk1 σ st with
      | fall es1 =>
          rw [hw] at hst
          obtain ⟨U1, D1, hp, hI1⟩ := hst
          exact soundOut_pre hp (chkList_sound hK ss h2 hI1)
      | ret es vs => rw [hw] at hst; exact hst
      | stuck => trivial

/-- **Arms that pass have typed and affine paths.** -/
theorem chkArms_sound {σ : Val} (hK : CallsOk P N tkB sg f) (x : V) :
    ∀ (arms : List (List Stmt)) (j : ℕ) {s s' : KS} {U D : List V},
    chkArms N tkB sg f s arms = some s' → KInv (tkB := tkB) f D U s →
      SoundOut P tkB (trS sg) f U D s' (walkArms σ x j arms)
  | [], _, _, _, _, _, _, _ => by rw [walkArms]; trivial
  | [a], j, s, s', U, D, h, hI => by
      simp only [chkArms] at h
      unfold walkArms
      split
      · exact chkList_sound hK a h hI
      · rw [walkArms]; trivial
  | a :: b :: as, j, s, s', U, D, h, hI => by
      simp only [chkArms] at h
      obtain ⟨a', b', ha, hb, rfl⟩ := meetK_some h
      unfold walkArms
      split
      · exact soundOut_mono (fun _ _ h => kinv_meet_left h) (chkList_sound hK a ha hI)
      · exact soundOut_mono (fun _ _ h => kinv_meet_right h) (chkArms_sound hK x (b :: as) (j + 1) hb hI)
end

mutual
theorem chkStmt_conds : ∀ (st : Stmt) {s s' : KS}, chkStmt N tkB sg f s st = some s' →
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
        exact hc.1
      · cases h
  | .dispatch x fs args rets, s, s', h => by
      simp only [chkStmt] at h
      split at h
      · rename_i hc
        intro v hv
        simp only [Stmt.conds, List.mem_singleton] at hv
        subst hv
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact hc.1
      · cases h
  | .ret _, _, _, _ => fun _ h => by simp [Stmt.conds] at h

theorem chkList_conds : ∀ (ss : List Stmt) {s s' : KS}, chkList N tkB sg f s ss = some s' →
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

theorem chkArms_conds : ∀ (arms : List (List Stmt)) {s s' : KS}, chkArms N tkB sg f s arms = some s' →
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

theorem kinv_params {T n : ℕ} {params : List V} (hp : params = (List.range n).map V.param) (hT : tkB f = T) :
    KInv (tkB := tkB) f (params.filter (tkOf tkB f)) [] ⟨T % 2 ^ n, T % 2 ^ n, 0⟩ := by
  subst hT
  have hbit : ∀ i, Nat.testBit (tkB f % 2 ^ n) i = (decide (i < n) && Nat.testBit (tkB f) i) := fun i =>
    Nat.testBit_mod_two_pow _ _ _
  refine ⟨fun v hv => (List.mem_filter.mp hv).2, fun v hv => ?_, fun w hw h1 h2 => ?_, fun _ h => by simp at h,
    List.nodup_nil⟩
  · obtain ⟨hm, ht⟩ := List.mem_filter.mp hv
    rw [hp] at hm
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
    simp only [tkOf, tb, V.param] at ht ⊢
    rw [hbit, ht, decide_eq_true (List.mem_range.mp hi)]
    rfl
  · simp only [tb, hbit, Bool.and_eq_true, decide_eq_true_eq] at h1
    have hw' : w = V.param w.idx := by
      simp only [vIsN, Bool.and_eq_true, List.isEmpty_iff, Nat.beq_eq] at h2
      cases w; simp_all [V.param]
    refine List.mem_filter.mpr ⟨?_, hw⟩
    rw [hp, hw']
    exact List.mem_map.mpr ⟨w.idx, List.mem_range.mpr h1.1, rfl⟩

/-- A function of a program numbered `1` to `N` that passes the check gives its callees' kinds. -/
theorem callKinds_of (hids : P.map Fn.id = List.range' 1 N) (h : ∀ fn ∈ P, fn.tokOk N tkB sg = true)
    {g : FnId} {args : List V} (hk : kindsOk N sg (tkB f) g args = true) : CallKinds P (tkOf tkB) f g args := by
  simp only [kindsOk, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hk
  obtain ⟨⟨h1, h2⟩, h3⟩ := hk
  have hg : g ∈ P.map Fn.id := by rw [hids, List.mem_range'_1]; omega
  obtain ⟨fn0, hfn0, hid0⟩ := List.mem_map.mp hg
  obtain ⟨fn, hf⟩ : ∃ fn, P.find? g = some fn :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨fn0, hfn0, by simp [hid0]⟩)
  have hfn : fn ∈ P := List.mem_of_find?_eq_some hf
  have hid : fn.id = g := by simpa using List.find?_some hf
  refine ⟨fn, hf, show fn.params.map (tkOf tkB g) = args.map (tb (tkB f)) from ?_⟩
  have ht := h fn hfn
  simp only [Fn.tokOk, Bool.and_eq_true, beq_iff_eq] at ht
  obtain ⟨⟨hp, hn, hpk⟩, -⟩ := ht
  rw [h3, hp, List.map_map, ← hid, hn, hpk]
  refine List.map_congr_left fun i hi => ?_
  simp only [Function.comp, tkOf, tb, V.param, Nat.testBit_mod_two_pow, List.mem_range.mp hi, decide_true,
    Bool.true_and]

end Sound

theorem params_of_check {fn : Fn} (h : fn.tokOk N tkB sg = true) :
    fn.params = (List.range fn.params.length).map V.param := by
  simp only [Fn.tokOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

/-- A path of a function of a program numbered `1` to `N` whose functions pass the check, typed and affine. -/
theorem paths_of_check (hids : P.map Fn.id = List.range' 1 N) (h : ∀ fn ∈ P, fn.tokOk N tkB sg = true)
    {fn : Fn} (hfn : fn ∈ P) {σ : Val} {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) :
    PathTyped P (tkOf tkB) (trOf (trS sg)) fn.id (fn.params.filter (tkOf tkB fn.id)) es vs ∧
      PathAff (tkOf tkB fn.id) [] (fn.params.filter (tkOf tkB fn.id)) es vs := by
  have hc := h fn hfn
  simp only [Fn.tokOk, Bool.and_eq_true, Option.isSome_iff_exists] at hc
  obtain ⟨s', hs⟩ := hc.2
  have := chkList_sound (P := P) (σ := σ) (fun hk => callKinds_of hids h hk) fn.body hs
    (kinv_params (params_of_check (h fn hfn)) rfl)
  rw [hw] at this
  exact this

/-- **A program numbered `1` to `N` whose functions pass the check is typed by its token values.** -/
theorem tokTyped_of_check (hids : P.map Fn.id = List.range' 1 N) (h : ∀ fn ∈ P, fn.tokOk N tkB sg = true) :
    TokTyped P (tkOf tkB) (trOf (trS sg)) := by
  refine ⟨fun fn hfn => ?_, fun fn hfn v hv => ?_, fun fn hfn σ es vs hw => (paths_of_check hids h hfn hw).1⟩
  · rw [params_of_check (h fn hfn)]
    exact List.Nodup.map (fun a b e => by simpa [V.param] using e) List.nodup_range
  · have hc := h fn hfn
    simp only [Fn.tokOk, Bool.and_eq_true, Option.isSome_iff_exists] at hc
    obtain ⟨s', hs⟩ := hc.2
    exact chkList_conds fn.body hs v hv

/-- **A program numbered `1` to `N` whose functions pass the check uses its token values affinely.** -/
theorem tokAffine_of_check (hids : P.map Fn.id = List.range' 1 N) (h : ∀ fn ∈ P, fn.tokOk N tkB sg = true) :
    TokAffine P (tkOf tkB) :=
  fun _ hfn _ _ _ hw => (paths_of_check hids h hfn hw).2

/-! ## The kernel's form -/

/-- `Nat.testBit B i`, by native operations. -/
def bitK (B i : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) true false (Nat.beq (Nat.land (Nat.shiftRight B i) 1) 0)

/-- `vIsN`, by the recursors. -/
def vIsNK (v : V) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Nat.beq v.tag 0)
    (List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) v.path)

/-- `useT` of the token bits `T`. -/
def useTK (T : ℕ) (s : KS) (v : V) : Option KS :=
  Bool.rec (motive := fun _ => Option KS) (some s)
    (Bool.rec (motive := fun _ => Option KS) none
      (Bool.rec (motive := fun _ => Option KS) none
        (Bool.rec (motive := fun _ => Option KS) (some ⟨s.must, s.may, Nat.lor s.used (Nat.shiftLeft 1 v.idx)⟩)
          none (bitK s.used v.idx))
        (vIsNK v))
      (bitK s.must v.idx))
    (bitK T v.idx)

/-- `defT` of the token bits `T`. -/
def defTK (T : ℕ) (s : KS) (v : V) : Option KS :=
  Bool.rec (motive := fun _ => Option KS) (some s)
    (Bool.rec (motive := fun _ => Option KS)
      (Bool.rec (motive := fun _ => Option KS) none
        (some ⟨Nat.lor s.must (Nat.shiftLeft 1 v.idx), Nat.lor s.may (Nat.shiftLeft 1 v.idx), s.used⟩) (vIsNK v))
      none (bitK s.may v.idx))
    (bitK T v.idx)

/-- `useAll` of the token bits `T`. -/
noncomputable def useAllK (T : ℕ) (vs : List V) : KS → Option KS :=
  List.rec (motive := fun _ => KS → Option KS) some (fun v _ r s => bindO (useTK T s v) r) vs

/-- `defAll` of the token bits `T`. -/
noncomputable def defAllK (T : ℕ) (vs : List V) : KS → Option KS :=
  List.rec (motive := fun _ => KS → Option KS) some (fun v _ r s => bindO (defTK T s v) r) vs

/-- No token of the bits `T` among `vs`. -/
noncomputable def noTkK (T : ℕ) (vs : List V) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun v _ r => Bool.rec (motive := fun _ => Bool) r false (bitK T v.idx)) vs

/-- `some s` when no token of the bits `T` is among `vs`. -/
noncomputable def noneTkK (T : ℕ) (s : KS) (vs : List V) : Option KS :=
  Bool.rec (motive := fun _ => Option KS) none (some s) (noTkK T vs)

/-- `outs.getD 2 default`, by the recursors. -/
noncomputable def out2K (outs : List V) : V :=
  List.rec (motive := fun _ => V) default (fun _ t _ => List.rec (motive := fun _ => V) default
    (fun _ t' _ => List.rec (motive := fun _ => V) default (fun x _ _ => x) t') t) outs

/-- `kUseOk` of the token bits `T`. -/
def kUseK (T : ℕ) (s : KS) (o : V) (more : Bool) (v : V) : Bool :=
  Bool.rec (motive := fun _ => Bool) true
    (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (decide (v = o)) more) true
      (Bool.rec (motive := fun _ => Bool) false (vIsNK v) (bitK s.must v.idx)))
    (bitK T v.idx)

/-- `vs.all (kUseOk …)` of the token bits `T`. -/
noncomputable def kUsesK (T : ℕ) (s : KS) (o : V) (more : Bool) (vs : List V) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun v _ r => Bool.rec (motive := fun _ => Bool) false r (kUseK T s o more v)) vs

/-- The test of a `KECCAK`'s check of the token bits `T`, its messages `msgs`, token value `tok`, outputs `outs`
and third output `o`. -/
noncomputable def keccakOkK (T : ℕ) (s : KS) (msgs : List V) (tok : V) (outs : List V) (o : V) (more linked : Bool) :
    Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false (kUsesK T s o more (tok :: outs)) (kUsesK T s o more msgs))
    (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) true (bitK T tok.idx) linked)
      (Bool.rec (motive := fun _ => Bool) true (bitK T o.idx) more))

/-- A `KECCAK`'s check of the token bits `T`: its test, then its linked token used and its `more` output defined. -/
noncomputable def keccakK (T : ℕ) (s : KS) (msgs : List V) (tok : V) (outs : List V) (o : V) (more linked : Bool) :
    Option KS :=
  Bool.rec (motive := fun _ => Option KS) none
    (bindO (Bool.rec (motive := fun _ => Option KS) (some s) (useTK T s tok) linked)
      fun s1 => Bool.rec (motive := fun _ => Option KS) (some s1) (defTK T s1 o) more)
    (keccakOkK T s msgs tok outs o more linked)

/-- A copy's check of the token bits `T`. -/
def copyK (T : ℕ) (s : KS) (d x : V) : Option KS :=
  Bool.rec (motive := fun _ => Option KS) (Bool.rec (motive := fun _ => Option KS) (some s) none (bitK T x.idx))
    (Bool.rec (motive := fun _ => Option KS) none (bindO (useTK T s x) fun s1 => defTK T s1 d) (bitK T x.idx))
    (bitK T d.idx)

/-- A load's check of the token bits `T`. -/
def loadK (T : ℕ) (s : KS) (d p : V) : Option KS :=
  Bool.rec (motive := fun _ => Option KS)
    (Bool.rec (motive := fun _ => Option KS) (some s)
      (Bool.rec (motive := fun _ => Option KS) (defTK T s d)
        (Bool.rec (motive := fun _ => Option KS) (defTK T s d) (useTK T s d) (vIsNK d)) (bitK s.must d.idx))
      (bitK T d.idx))
    none (bitK T p.idx)

/-- **`chkAtom` of the token bits `T`**: one dispatch, its cases closed. -/
noncomputable def atomK (a : Atom) : ℕ → KS → Option KS :=
  Atom.rec (motive := fun _ => ℕ → KS → Option KS)
    (fun d _ T s => noneTkK T s [d])
    (fun d a b T s => noneTkK T s [d, a, b])
    (fun d a b T s => noneTkK T s [d, a, b])
    (fun d x T s => copyK T s d x)
    (fun d p _ T s => loadK T s d p)
    (fun a b T s => noneTkK T s [a, b])
    (fun x i p T s => noneTkK T s [x, i, p])
    (fun x y t1 t2 k T s => noneTkK T s [x, y, k, t1, t2])
    (fun a b T s => noneTkK T s [a, b])
    (fun msgs tok outs _ fl T s => keccakK T s msgs tok outs (out2K outs) fl.more fl.linked)
    (fun p run T s => noneTkK T s (p :: run))
    (fun h T s => noneTkK T s (hintUses h))
    (fun t p T s => noneTkK T s [p, t])
    a

/-- `meetK`, by the recursors. -/
def meetKK (x y : Option KS) : Option KS :=
  Option.rec (motive := fun _ => Option KS) none
    (fun a => Option.rec (motive := fun _ => Option KS) none
      (fun b => some ⟨Nat.land a.must b.must, Nat.lor a.may b.may, Nat.lor a.used b.used⟩) y) x

/-- An arm's outcome `x`, met with the later arms' `y` unless none follows. -/
def armK (as : List (List Stmt)) (x y : Option KS) : Option KS :=
  List.rec (motive := fun _ => Option KS) x (fun _ _ _ => meetKK x y) as

section Walk

variable (N : ℕ) (sg : FnId → ℕ) (T : ℕ) (f : FnId)

/-- **`chkStmt` of the token bits `T`**, by the recursor. -/
noncomputable def chkSK (st : Stmt) : KS → Option KS :=
  Stmt.rec (motive_1 := fun _ => KS → Option KS) (motive_2 := fun _ => KS → Option KS)
    (motive_3 := fun _ => KS → Option KS)
    (fun a s => atomK a T s)
    (fun c _ _ hz hn s => Bool.rec (motive := fun _ => Option KS) (meetKK (hz s) (hn s)) none (bitK T c.idx))
    (fun x _ ha s => Bool.rec (motive := fun _ => Option KS) (ha s) none (bitK T x.idx))
    (fun g args rets s => Bool.rec (motive := fun _ => Option KS) none (bindO (useAllK T args s) (defAllK T rets))
      (kindsOk N sg T g args && retKindsOk sg T g rets))
    (fun c g args s => Bool.rec (motive := fun _ => Option KS) none (useAllK T args s)
      (!bitK T c.idx && kindsOk N sg T g args))
    (fun x fs args rets s => Bool.rec (motive := fun _ => Option KS) none (bindO (useAllK T args s) (defAllK T rets))
      (!bitK T x.idx && fs.all (fun g => kindsOk N sg T g args && retKindsOk sg T g rets)))
    (fun vs s => Bool.rec (motive := fun _ => Option KS) none (useAllK T vs s) (retKindsOk sg T f vs))
    (fun s => some s) (fun _ _ hs hss s => bindO (hs s) hss)
    (fun s => some s) (fun _ as ha has s => armK as (ha s) (has s)) st

/-- **`chkList` of the token bits `T`**, by the recursor. -/
noncomputable def chkLK (ss : List Stmt) : KS → Option KS :=
  Stmt.rec_1 (motive_1 := fun _ => KS → Option KS) (motive_2 := fun _ => KS → Option KS)
    (motive_3 := fun _ => KS → Option KS)
    (fun a s => atomK a T s)
    (fun c _ _ hz hn s => Bool.rec (motive := fun _ => Option KS) (meetKK (hz s) (hn s)) none (bitK T c.idx))
    (fun x _ ha s => Bool.rec (motive := fun _ => Option KS) (ha s) none (bitK T x.idx))
    (fun g args rets s => Bool.rec (motive := fun _ => Option KS) none (bindO (useAllK T args s) (defAllK T rets))
      (kindsOk N sg T g args && retKindsOk sg T g rets))
    (fun c g args s => Bool.rec (motive := fun _ => Option KS) none (useAllK T args s)
      (!bitK T c.idx && kindsOk N sg T g args))
    (fun x fs args rets s => Bool.rec (motive := fun _ => Option KS) none (bindO (useAllK T args s) (defAllK T rets))
      (!bitK T x.idx && fs.all (fun g => kindsOk N sg T g args && retKindsOk sg T g rets)))
    (fun vs s => Bool.rec (motive := fun _ => Option KS) none (useAllK T vs s) (retKindsOk sg T f vs))
    (fun s => some s) (fun _ _ hs hss s => bindO (hs s) hss)
    (fun s => some s) (fun _ as ha has s => armK as (ha s) (has s)) ss

/-- **`chkArms` of the token bits `T`**, by the recursor. -/
noncomputable def chkAK (as : List (List Stmt)) : KS → Option KS :=
  Stmt.rec_2 (motive_1 := fun _ => KS → Option KS) (motive_2 := fun _ => KS → Option KS)
    (motive_3 := fun _ => KS → Option KS)
    (fun a s => atomK a T s)
    (fun c _ _ hz hn s => Bool.rec (motive := fun _ => Option KS) (meetKK (hz s) (hn s)) none (bitK T c.idx))
    (fun x _ ha s => Bool.rec (motive := fun _ => Option KS) (ha s) none (bitK T x.idx))
    (fun g args rets s => Bool.rec (motive := fun _ => Option KS) none (bindO (useAllK T args s) (defAllK T rets))
      (kindsOk N sg T g args && retKindsOk sg T g rets))
    (fun c g args s => Bool.rec (motive := fun _ => Option KS) none (useAllK T args s)
      (!bitK T c.idx && kindsOk N sg T g args))
    (fun x fs args rets s => Bool.rec (motive := fun _ => Option KS) none (bindO (useAllK T args s) (defAllK T rets))
      (!bitK T x.idx && fs.all (fun g => kindsOk N sg T g args && retKindsOk sg T g rets)))
    (fun vs s => Bool.rec (motive := fun _ => Option KS) none (useAllK T vs s) (retKindsOk sg T f vs))
    (fun s => some s) (fun _ _ hs hss s => bindO (hs s) hss)
    (fun s => some s) (fun _ as ha has s => armK as (ha s) (has s)) as

end Walk

/-- Values `V.param i, V.param (i + 1), …`, by the recursors. -/
noncomputable def paramsK (params : List V) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun v _ r i => Bool.rec (motive := fun _ => Bool) false (r (Nat.succ i))
      (Bool.rec (motive := fun _ => Bool) false (Nat.beq v.idx i) (vIsNK v))) params

variable (N tkB sg) in
/-- **`Fn.tokOk` as the kernel evaluates it** (`tokOkK_eq`): the body by `chkLK`, its token bits read once. -/
noncomputable def _root_.LeanVM.Guest.Core.Fn.tokOkK (fn : Fn) : Bool :=
  paramsK fn.params 0 &&
    (sgN (sg fn.id) == fn.params.length && sgP (sg fn.id) == tkB fn.id % 2 ^ fn.params.length) &&
    seqN (tkB fn.id) fun T =>
      (chkLK N sg T fn.id fn.body ⟨T % 2 ^ fn.params.length, T % 2 ^ fn.params.length, 0⟩).isSome

/-! ### Its equations -/

theorem brec_eq {α : Sort _} (e t : α) (c : Bool) :
    Bool.rec (motive := fun _ => α) e t c = if c = true then t else e := by
  cases c <;> rfl

theorem bindO_eq_bind {α β : Type} (o : Option α) (k : α → Option β) : bindO o k = o.bind k := by
  cases o <;> rfl

theorem bitK_eq (B i : ℕ) : bitK B i = Nat.testBit B i := by
  have h : Nat.land (Nat.shiftRight B i) 1 = B / 2 ^ i % 2 := by
    rw [← Nat.shiftRight_eq_div_pow]; exact Nat.and_one_is_mod _
  rw [bitK, h, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (B / 2 ^ i) with e | e <;> rw [e] <;> rfl

theorem vIsNK_eq (v : V) : vIsNK v = vIsN v := by
  rcases v with ⟨_ | _, _, _⟩ <;> rfl

variable {f : FnId}

theorem lor_addB (B : ℕ) (v : V) : Nat.lor B (Nat.shiftLeft 1 v.idx) = addB B v := rfl

theorem useTK_eq (s : KS) (v : V) : useTK (tkB f) s v = useT tkB f s v := by
  simp only [useTK, useT, brec_eq, bitK_eq, vIsNK_eq, tkOf, tb, lor_addB]
  by_cases h1 : Nat.testBit (tkB f) v.idx = true <;> by_cases h2 : Nat.testBit s.must v.idx = true <;>
    by_cases h3 : vIsN v = true <;> by_cases h4 : Nat.testBit s.used v.idx = true <;> simp_all

theorem defTK_eq (s : KS) (v : V) : defTK (tkB f) s v = defT tkB f s v := by
  simp only [defTK, defT, brec_eq, bitK_eq, vIsNK_eq, tkOf, tb, lor_addB]
  by_cases h1 : Nat.testBit (tkB f) v.idx = true <;> by_cases h2 : Nat.testBit s.may v.idx = true <;>
    by_cases h3 : vIsN v = true <;> simp_all

theorem useAllK_eq : ∀ (vs : List V) (s : KS), useAllK (tkB f) vs s = useAll tkB f s vs
  | [], _ => rfl
  | v :: vs, s => by
      show bindO (useTK (tkB f) s v) (useAllK (tkB f) vs) = _
      rw [useTK_eq, useAll]
      cases useT tkB f s v with
      | none => rfl
      | some s' => exact useAllK_eq vs s'

theorem defAllK_eq : ∀ (vs : List V) (s : KS), defAllK (tkB f) vs s = defAll tkB f s vs
  | [], _ => rfl
  | v :: vs, s => by
      show bindO (defTK (tkB f) s v) (defAllK (tkB f) vs) = _
      rw [defTK_eq, defAll]
      cases defT tkB f s v with
      | none => rfl
      | some s' => exact defAllK_eq vs s'

theorem noTkK_eq : ∀ vs : List V, noTkK (tkB f) vs = vs.all fun v => !tkOf tkB f v
  | [] => rfl
  | v :: vs => by
      show Bool.rec (motive := fun _ => Bool) (noTkK (tkB f) vs) false (bitK (tkB f) v.idx) = _
      rw [noTkK_eq vs, bitK_eq, List.all_cons, brec_eq]
      simp only [tkOf, tb]
      by_cases h : Nat.testBit (tkB f) v.idx = true <;> simp_all

theorem kUseK_eq (s : KS) (o : V) (more : Bool) (v : V) : kUseK (tkB f) s o more v = kUseOk tkB f s o more v := by
  simp only [kUseK, kUseOk, brec_eq, bitK_eq, vIsNK_eq, tkOf, tb]
  by_cases h1 : Nat.testBit (tkB f) v.idx = true <;> by_cases h2 : Nat.testBit s.must v.idx = true <;>
    by_cases h3 : vIsN v = true <;> by_cases h4 : more = true <;> simp_all

theorem kUsesK_eq (s : KS) (o : V) (more : Bool) :
    ∀ vs : List V, kUsesK (tkB f) s o more vs = vs.all (kUseOk tkB f s o more)
  | [] => rfl
  | v :: vs => by
      show Bool.rec (motive := fun _ => Bool) false (kUsesK (tkB f) s o more vs) (kUseK (tkB f) s o more v) = _
      rw [kUsesK_eq s o more vs, kUseK_eq, List.all_cons, brec_eq]
      by_cases h : kUseOk tkB f s o more v = true <;> simp_all

theorem out2K_eq (outs : List V) : out2K outs = outs.getD 2 default := by
  rcases outs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rfl

theorem noneTkK_eq (s : KS) (vs : List V) :
    noneTkK (tkB f) s vs = if (vs.all fun v => !tkOf tkB f v) then some s else none := by
  rw [noneTkK, noTkK_eq, brec_eq]

theorem keccakOkK_eq (s : KS) (msgs : List V) (tok : V) (outs : List V) (more linked : Bool) :
    keccakOkK (tkB f) s msgs tok outs (out2K outs) more linked =
      ((!more || tkOf tkB f (outs.getD 2 default)) && (!linked || tkOf tkB f tok) &&
        (msgs ++ tok :: outs).all (kUseOk tkB f s (outs.getD 2 default) more)) := by
  rw [keccakOkK, out2K_eq, kUsesK_eq, kUsesK_eq, bitK_eq, bitK_eq, List.all_append]
  simp only [tkOf, tb]
  generalize Nat.testBit (tkB f) (outs.getD 2 default).idx = a
  generalize Nat.testBit (tkB f) tok.idx = b
  generalize msgs.all (kUseOk tkB f s (outs.getD 2 default) more) = c
  generalize (tok :: outs).all (kUseOk tkB f s (outs.getD 2 default) more) = d
  cases more <;> cases linked <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- **`atomK` is `chkAtom`.** -/
theorem atomK_eq (s : KS) (a : Atom) : atomK a (tkB f) s = chkAtom tkB f s a := by
  cases a with
  | keccak msgs tok outs imm fl =>
      show keccakK (tkB f) s msgs tok outs (out2K outs) fl.more fl.linked = _
      rw [keccakK, keccakOkK_eq]
      simp only [chkAtom, brec_eq, bindO_eq_bind, out2K_eq, useTK_eq, defTK_eq]
  | copy d x =>
      show copyK (tkB f) s d x = _
      simp only [copyK, chkAtom, brec_eq, bitK_eq, defTK_eq, useTK_eq, bindO_eq_bind, tkOf, tb]
      by_cases h1 : Nat.testBit (tkB f) d.idx = true <;> by_cases h2 : Nat.testBit (tkB f) x.idx = true <;> simp_all
  | load d p off =>
      show loadK (tkB f) s d p = _
      simp only [loadK, chkAtom, brec_eq, bitK_eq, defTK_eq, useTK_eq, vIsNK_eq, tkOf, tb]
      by_cases h1 : Nat.testBit (tkB f) p.idx = true <;> by_cases h2 : Nat.testBit (tkB f) d.idx = true <;>
        by_cases h3 : Nat.testBit s.must d.idx = true <;> by_cases h4 : vIsN d = true <;>
        simp_all [useT, tkOf, tb]
  | const d c => exact (noneTkK_eq s [d]).trans (by simp [chkAtom, atomUses, atomTmps])
  | add d a b => exact (noneTkK_eq s [d, a, b]).trans (by simp [chkAtom, atomUses, atomTmps])
  | mul d a b => exact (noneTkK_eq s [d, a, b]).trans (by simp [chkAtom, atomUses, atomTmps])
  | assertEq a b => exact (noneTkK_eq s [a, b]).trans (by simp [chkAtom, atomUses, atomTmps])
  | assertNe x i p => exact (noneTkK_eq s [x, i, p]).trans (by simp [chkAtom, atomUses, atomTmps])
  | rangeCheck x y t1 t2 k => exact (noneTkK_eq s [x, y, k, t1, t2]).trans (by simp [chkAtom, atomUses, atomTmps])
  | assertInK a b => exact (noneTkK_eq s [a, b]).trans (by simp [chkAtom, atomUses, atomTmps])
  | frameAddr p run => exact (noneTkK_eq s (p :: run)).trans (by simp [chkAtom, atomUses, atomTmps])
  | hint h => exact (noneTkK_eq s (hintUses h)).trans (by simp [chkAtom, atomUses, atomTmps])
  | touch t p => exact (noneTkK_eq s [p, t]).trans (by simp [chkAtom, atomUses, atomTmps])

theorem meetKK_eq (x y : Option KS) : meetKK x y = meetK x y := by
  cases x <;> cases y <;> rfl

theorem bindAll_eq (s : KS) (args rets : List V) :
    bindO (useAllK (tkB f) args s) (defAllK (tkB f) rets) =
      (useAll tkB f s args).bind fun s1 => defAll tkB f s1 rets := by
  rw [bindO_eq_bind, useAllK_eq]
  congr 1
  funext s1
  exact defAllK_eq rets s1

mutual
theorem chkSK_eq : ∀ (st : Stmt) (s : KS), chkSK N sg (tkB f) f st s = chkStmt N tkB sg f s st
  | .atom a, s => atomK_eq s a
  | .ite c z n, s => by
      show Bool.rec (motive := fun _ => Option KS) (meetKK (chkLK N sg (tkB f) f z s) (chkLK N sg (tkB f) f n s))
        none (bitK (tkB f) c.idx) = _
      rw [chkLK_eq z s, chkLK_eq n s, meetKK_eq, brec_eq, bitK_eq]; rfl
  | .match_ x arms, s => by
      show Bool.rec (motive := fun _ => Option KS) (chkAK N sg (tkB f) f arms s) none (bitK (tkB f) x.idx) = _
      rw [chkAK_eq arms s, brec_eq, bitK_eq]; rfl
  | .call g args rets, s => by
      show Bool.rec (motive := fun _ => Option KS) none (bindO (useAllK (tkB f) args s) (defAllK (tkB f) rets)) _ = _
      rw [brec_eq, bindAll_eq]; rfl
  | .callIf c g args, s => by
      show Bool.rec (motive := fun _ => Option KS) none (useAllK (tkB f) args s) _ = _
      rw [brec_eq, useAllK_eq, bitK_eq]; rfl
  | .dispatch x fs args rets, s => by
      show Bool.rec (motive := fun _ => Option KS) none (bindO (useAllK (tkB f) args s) (defAllK (tkB f) rets)) _ = _
      rw [brec_eq, bindAll_eq, bitK_eq]; rfl
  | .ret vs, s => by
      show Bool.rec (motive := fun _ => Option KS) none (useAllK (tkB f) vs s) _ = _
      rw [brec_eq, useAllK_eq]; rfl

theorem chkLK_eq : ∀ (ss : List Stmt) (s : KS), chkLK N sg (tkB f) f ss s = chkList N tkB sg f s ss
  | [], _ => rfl
  | st :: ss, s => by
      show bindO (chkSK N sg (tkB f) f st s) (chkLK N sg (tkB f) f ss) = _
      rw [chkSK_eq st s, chkList]
      cases chkStmt N tkB sg f s st with
      | none => rfl
      | some s' => exact chkLK_eq ss s'

theorem chkAK_eq : ∀ (as : List (List Stmt)) (s : KS), chkAK N sg (tkB f) f as s = chkArms N tkB sg f s as
  | [], _ => rfl
  | [a], s => by
      show chkLK N sg (tkB f) f a s = _
      rw [chkLK_eq a s]; rfl
  | a :: b :: as, s => by
      show meetKK (chkLK N sg (tkB f) f a s) (chkAK N sg (tkB f) f (b :: as) s) = _
      rw [chkLK_eq a s, chkAK_eq (b :: as) s, meetKK_eq]; rfl
end

theorem paramsK_eq : ∀ (params : List V) (i : ℕ),
    paramsK params i = (params == (List.range' i params.length).map V.param)
  | [], _ => rfl
  | v :: vs, i => by
      show Bool.rec (motive := fun _ => Bool) false (paramsK vs (Nat.succ i))
        (Bool.rec (motive := fun _ => Bool) false (Nat.beq v.idx i) (vIsNK v)) = _
      rw [brec_eq, brec_eq, paramsK_eq vs, List.length_cons, List.range'_succ, List.map_cons, List.cons_beq_cons,
        vIsNK_eq]
      have hv : (v == V.param i) = (vIsN v && Nat.beq v.idx i) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, Bool.and_eq_true, Nat.beq_eq]
        rcases v with ⟨p, t, k⟩
        simp [vIsN, V.param, and_assoc]
      rw [hv]
      by_cases h1 : vIsN v = true <;> by_cases h2 : Nat.beq v.idx i = true <;> simp_all

/-- **`Fn.tokOkK` is `Fn.tokOk`.** -/
theorem tokOkK_eq (fn : Fn) : fn.tokOkK N tkB sg = fn.tokOk N tkB sg := by
  rw [Fn.tokOkK, Fn.tokOk, paramsK_eq, ← List.range_eq_range', seqN_eq, chkLK_eq (f := fn.id)]

end

end LeanVM.Guest.Memory
