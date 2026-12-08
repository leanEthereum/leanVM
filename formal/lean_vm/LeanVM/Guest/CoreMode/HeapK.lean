/-
  LeanVM.Guest.CoreMode.HeapK

  The heap check of a function with no call and no loop (`heapOk`) from its guarantees' check (`postOk`), and both as
  the kernel evaluates them: their passes by the recursors, equal to them.
-/

module

public import LeanVM.Guest.CoreMode.ListTrie
public import LeanVM.Guest.CoreMode.Post

/-!
# The heap check from the guarantees' pass

`postOk` runs `heapOk`'s pass (`chkL`) to the body's `ret` and checks the promised cells there; a pass that reaches
the `ret` is one that `chkL` completes (`chkL_of_postGo`). A function with a promised cell thus has its heap check
from `postOk` and the signature's shape (`heapOk_of_postOk`), one pass where the two checks would run it twice.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.Exec (Trie PowTree)

@[expose] public section

theorem chkL_of_postGo {X : HX} {post : List (CCell × Wit)} :
    ∀ (ss : List Stmt) (st : HSt), postGo X post ss st = true → (chkL X ss st).isSome = true
  | [], _, h => by simp [postGo] at h
  | .atom a :: ss, st, h => by
    simp only [postGo] at h
    cases ha : atomH X st a with
    | none => simp [ha] at h
    | some st' =>
      simp only [ha, HSt.seq_eq] at h
      simp only [chkL, ha, HSt.seq_eq]
      exact chkL_of_postGo ss st' h
  | .ite _ z n :: ss, st, h => by
    simp only [postGo, Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    cases h1 : chkL X z st with
    | none => simp [h1] at h
    | some s1 =>
      cases h2 : chkL X n (st.withN s1.n) with
      | none => simp [h1, h2] at h
      | some s2 =>
        simp only [h1, h2, HSt.seq_eq] at h
        simp only [chkL, h1, h2, HSt.seq_eq]
        exact chkL_of_postGo ss _ h
  | .match_ _ arms :: ss, st, h => by
    simp only [postGo, Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    cases h1 : chkArms X arms st with
    | none => simp [h1] at h
    | some n =>
      simp only [h1, HSt.seq_eq] at h
      simp only [chkL, h1, HSt.seq_eq]
      exact chkL_of_postGo ss _ h
  | .ret _ :: _, _, _ => by simp [chkL]
  | .call .. :: _, _, h => by simp [postGo] at h
  | .callIf .. :: _, _, h => by simp [postGo] at h
  | .dispatch .. :: _, _, h => by simp [postGo] at h

/-- **The heap check from the guarantees' check**, for a function with a promised cell: the same pass, to its `ret`. -/
theorem heapOk_of_postOk {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {post : List (CCell × Wit)}
    (h1 : (paramsN f.params 0 && preOver f.params.length H.sig.pre && H.sig.pointsOnly) = true)
    (hp : post.isEmpty = false) (h : postOk pows H post f.body = true) : heapOk pows sigOf f H = true := by
  rw [postOk, hp, Bool.false_or, Trie.seq_eq, Trie.seq_eq] at h
  rw [heapOk, h1, Bool.true_and, Trie.seq_eq, Trie.seq_eq]
  exact chkL_of_postGo _ _ h

end

end LeanVM.Guest.CoreMode

/-!
# The kernel's form of `heapOk` and `postOk`

`chkL`, `chkArms` and `postGo` are written by structural recursion over the body, which the kernel walks through
their `brecOn` encoding and their matchers at every statement. Here the same passes by the recursors (`Stmt.rec`,
`Stmt.rec_1`, `Stmt.rec_2`, `List.rec`, `Option.rec`), each case a definition of its own: a statement's pass takes the
rest of its block as a continuation (`chkSK`), so that a block's pass is its first statement's on the pass of the
rest; an atom's step is dispatched once by `Atom.rec` (`atomHK`); the state is taken apart between statements, not
forced (`hTake`). `chkLK_eq`, `chkArmsK_eq` and `postGoK_eq` state them equal to the originals, and the generated
checks decide the `K` forms (`heapOk_of_K`, `postOk_of_K`), which build the preconditions' trie breadth first
(`bfsTrie`, `trieFrom_eq_bfsTrie`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.Exec (Trie PowTree)

@[expose] public noncomputable section

/-! ## The heap check's pass -/

/-- `k st`, `st` taken apart and rebuilt from its fields, which are not forced: forcing each at every statement
substitutes the rest of the pass once per field (`HSt.seq`). -/
def hTake {β : Type} (st : HSt) (k : HSt → β) : β := HSt.casesOn (motive := fun _ => β) st fun e s n => k ⟨e, s, n⟩

theorem hTake_eq {β : Type} (st : HSt) (k : HSt → β) : hTake st k = k st := by cases st; rfl

/-- A `const`'s step (`atomH`). -/
def haConst (X : HX) (st : HSt) (d : V) (c : LeanVM.Parameters.E) : Option HSt :=
  Option.rec (motive := fun _ => Option HSt) (some st)
    (fun k => Option.rec (motive := fun _ => Option HSt) (some st) (fun e => some (st.def k ⟨[], e⟩)) (powOf X.pows c))
    (vnum d)

/-- A `mul`'s step (`atomH`). -/
def haMul (st : HSt) (d a b : V) : Option HSt :=
  Option.rec (motive := fun _ => Option HSt) (some st)
    (fun k => Option.rec (motive := fun _ => Option HSt) (some st)
      (fun ma => Option.rec (motive := fun _ => Option HSt) (some st) (fun mb => some (st.def k (ma.mul mb)))
        (monoOf st.env b)) (monoOf st.env a)) (vnum d)

/-- A `load`'s step (`atomH`). -/
def haLoad (X : HX) (st : HSt) (d p : V) (off : ℕ) : Option HSt :=
  Option.rec (motive := fun _ => Option HSt) none
    (fun m => (m.shift off).seq fun c => Bool.rec none (some (st.push c)) (loadOk X st.sc d p off c)) (monoOf st.env p)

/-- A hint's step (`atomH`). -/
def haHint (st : HSt) (h : Hint) : Option HSt :=
  Option.rec (motive := fun _ => Option HSt) (Bool.rec (some st) none (heapRead h))
    (fun q => Option.rec (motive := fun _ => Option HSt) none (fun m => some (st.pushN m q.2.1 q.2.2))
      (monoOf st.env q.1)) (hintHeap h)

/-- **An atom's step** (`atomH`), dispatched once by the recursor. -/
def atomHK (X : HX) (st : HSt) (a : Atom) : Option HSt :=
  Atom.rec (motive := fun _ => Option HSt) (haConst X st) (fun _ _ _ => some st) (haMul st)
    (fun d s => some (copyH st d s)) (haLoad X st) (fun a b => some (copyH st a b)) (fun _ _ _ => some st)
    (fun _ _ _ _ _ => some st) (fun _ _ => some st) (fun _ _ _ _ => some st) (fun _ _ _ => some st) (fun _ _ => some st)
    (haHint st)
    (fun _ _ => some st) a

theorem atomHK_eq (X : HX) (st : HSt) (a : Atom) : atomHK X st a = atomH X st a := by
  cases a with
  | const d c =>
    simp only [atomHK, haConst, atomH]
    cases vnum d <;> cases powOf X.pows c <;> rfl
  | mul d a b =>
    simp only [atomHK, haMul, atomH]
    cases vnum d <;> cases monoOf st.env a <;> cases monoOf st.env b <;> rfl
  | load d p off =>
    simp only [atomHK, haLoad, atomH]
    cases monoOf st.env p with
    | none => rfl
    | some m => simp only [CCell.seq_eq]; cases loadOk X st.sc d p off (m.shift off) <;> rfl
  | hint h =>
    simp only [atomHK, haHint, atomH]
    cases hintHeap h with
    | none => cases heapRead h <;> rfl
    | some q => obtain ⟨p, off, len⟩ := q; dsimp only; cases monoOf st.env p <;> rfl
  | _ => rfl

/-- An atom's pass, then `k`. -/
def hkAtom (X : HX) (a : Atom) (k : HSt → Option HSt) (st : HSt) : Option HSt :=
  Option.rec (motive := fun _ => Option HSt) none (fun st' => hTake st' k) (atomHK X st a)

/-- An `ite`'s pass, its blocks' `rz` and `rn`, then `k`. -/
def hkIte (rz rn : HSt → Option HSt) (k : HSt → Option HSt) (st : HSt) : Option HSt :=
  Option.rec (motive := fun _ => Option HSt) none
    (fun s1 => Option.rec (motive := fun _ => Option HSt) none (fun s2 => hTake (st.withN s2.n) k) (rn (st.withN s1.n)))
    (rz st)

/-- A `match`'s pass, its arms' `ra`, then `k`. -/
def hkMatch (ra : HSt → Option ℕ) (k : HSt → Option HSt) (st : HSt) : Option HSt :=
  Option.rec (motive := fun _ => Option HSt) none (fun n => hTake (st.withN n) k) (ra st)

/-- An arm's pass `rb`, then the next arms' `rbs`. -/
def hkArm (rb : HSt → Option HSt) (rbs : HSt → Option ℕ) (st : HSt) : Option ℕ :=
  Option.rec (motive := fun _ => Option ℕ) none (fun s1 => rbs (st.withN s1.n)) (rb st)

/-- **A statement's pass** (`chkL` at a block's head), `k` the pass of the rest of its block. -/
def chkSK (X : HX) (s : Stmt) : (HSt → Option HSt) → HSt → Option HSt :=
  Stmt.rec (motive_1 := fun _ => (HSt → Option HSt) → HSt → Option HSt) (motive_2 := fun _ => HSt → Option HSt)
    (motive_3 := fun _ => HSt → Option ℕ)
    (hkAtom X) (fun _ _ _ rz rn => hkIte rz rn) (fun _ _ ra => hkMatch ra)
    (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ st => some st)
    some (fun _ _ rs rss => rs rss) (fun st => some st.n) (fun _ _ rb rbs => hkArm rb rbs) s

/-- **A block's pass** (`chkL`). -/
def chkLK (X : HX) (ss : List Stmt) : HSt → Option HSt :=
  Stmt.rec_1 (motive_1 := fun _ => (HSt → Option HSt) → HSt → Option HSt) (motive_2 := fun _ => HSt → Option HSt)
    (motive_3 := fun _ => HSt → Option ℕ)
    (hkAtom X) (fun _ _ _ rz rn => hkIte rz rn) (fun _ _ ra => hkMatch ra)
    (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ st => some st)
    some (fun _ _ rs rss => rs rss) (fun st => some st.n) (fun _ _ rb rbs => hkArm rb rbs) ss

/-- **Arms' pass** (`chkArms`). -/
def chkArmsK (X : HX) (as : List (List Stmt)) : HSt → Option ℕ :=
  Stmt.rec_2 (motive_1 := fun _ => (HSt → Option HSt) → HSt → Option HSt) (motive_2 := fun _ => HSt → Option HSt)
    (motive_3 := fun _ => HSt → Option ℕ)
    (hkAtom X) (fun _ _ _ rz rn => hkIte rz rn) (fun _ _ ra => hkMatch ra)
    (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ st => some st)
    some (fun _ _ rs rss => rs rss) (fun st => some st.n) (fun _ _ rb rbs => hkArm rb rbs) as

mutual
theorem chkLK_eq (X : HX) : ∀ (ss : List Stmt) (st : HSt), chkLK X ss st = chkL X ss st
  | [], st => by show some st = _; simp [chkL]
  | .atom a :: ss, st => by
    show hkAtom X a (chkLK X ss) st = _
    simp only [hkAtom, atomHK_eq, chkL]
    cases atomH X st a with
    | none => rfl
    | some st' => simp only [hTake_eq, HSt.seq_eq]; exact chkLK_eq X ss st'
  | .ite x z n :: ss, st => by
    show hkIte (chkLK X z) (chkLK X n) (chkLK X ss) st = _
    simp only [hkIte, chkL, chkLK_eq X z st]
    cases chkL X z st with
    | none => rfl
    | some s1 =>
      simp only [chkLK_eq X n]
      cases chkL X n (st.withN s1.n) with
      | none => rfl
      | some s2 => simp only [hTake_eq, HSt.seq_eq]; exact chkLK_eq X ss _
  | .match_ x arms :: ss, st => by
    show hkMatch (chkArmsK X arms) (chkLK X ss) st = _
    simp only [hkMatch, chkL, chkArmsK_eq X arms st]
    cases chkArms X arms st with
    | none => rfl
    | some n => simp only [hTake_eq, HSt.seq_eq]; exact chkLK_eq X ss _
  | .call .. :: _, _ => by show none = _; simp [chkL]
  | .callIf .. :: _, _ => by show none = _; simp [chkL]
  | .dispatch .. :: _, _ => by show none = _; simp [chkL]
  | .ret _ :: _, st => by show some st = _; simp [chkL]

theorem chkArmsK_eq (X : HX) : ∀ (as : List (List Stmt)) (st : HSt), chkArmsK X as st = chkArms X as st
  | [], st => by show some st.n = _; simp [chkArms]
  | a :: as, st => by
    show hkArm (chkLK X a) (chkArmsK X as) st = _
    simp only [hkArm, chkArms, chkLK_eq X a st]
    cases chkL X a st with
    | none => rfl
    | some s1 => exact chkArmsK_eq X as _
end

/-- **`heapOk` for the kernel**: its pass by the recursors. -/
noncomputable def heapOkK (pows : PowTree) (f : Fn) (H : HCert) : Bool :=
  paramsN f.params 0 && preOver f.params.length H.sig.pre && H.sig.pointsOnly &&
    H.readT.seq fun R ↦ (bfsTrie Exec.indexDepth H.sig.pre).seq fun P ↦
      Option.rec (motive := fun _ => Bool) false (fun _ => true) (chkLK ⟨pows, R, P⟩ f.body ⟨.nil, .nil, 0⟩)

theorem heapOk_of_K {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} (h : heapOkK pows f H = true) :
    heapOk pows sigOf f H = true := by
  rw [heapOkK, ← trieFrom_eq_bfsTrie, Trie.seq_eq, Trie.seq_eq, chkLK_eq] at h
  rw [heapOk, Trie.seq_eq, Trie.seq_eq]
  cases hc : chkL ⟨pows, H.readT, trieFrom H.sig.pre 0 .nil⟩ f.body ⟨.nil, .nil, 0⟩ <;> simp_all

/-! ## The guarantees' pass -/

/-- The promised cells' witnesses at a `ret` (`postGo`'s last case). -/
def pgRet (X : HX) (post : List (CCell × Wit)) (st : HSt) : Bool :=
  post.all fun p ↦ witOk X.pre st.sc (substC st.env p.1) p.2

/-- An atom's step of the guarantees' pass, then `r`. -/
def pgAtom (X : HX) (a : Atom) (r : HSt → Bool) (st : HSt) : Bool :=
  Option.rec (motive := fun _ => Bool) false (fun st' => hTake st' r) (atomHK X st a)

/-- An `ite` of the guarantees' pass, then `r`. -/
def pgIte (X : HX) (z n : List Stmt) (r : HSt → Bool) (st : HSt) : Bool :=
  Stmt.noRetList z && Stmt.noRetList n &&
    Option.rec (motive := fun _ => Bool) false
      (fun s1 => Option.rec (motive := fun _ => Bool) false (fun s2 => hTake (st.withN s2.n) r) (chkLK X n (st.withN s1.n)))
      (chkLK X z st)

/-- A `match` of the guarantees' pass, then `r`. -/
def pgMatch (X : HX) (arms : List (List Stmt)) (r : HSt → Bool) (st : HSt) : Bool :=
  Stmt.noRetArms arms && Option.rec (motive := fun _ => Bool) false (fun n => hTake (st.withN n) r) (chkArmsK X arms st)

/-- **The guarantees' pass** (`postGo`): one dispatch on each statement of the block. -/
def postGoK (X : HX) (post : List (CCell × Wit)) (ss : List Stmt) : HSt → Bool :=
  List.rec (motive := fun _ => HSt → Bool) (fun _ => false)
    (fun s _ r => Stmt.rec (motive_1 := fun _ => HSt → Bool) (motive_2 := fun _ => Unit) (motive_3 := fun _ => Unit)
      (fun a => pgAtom X a r) (fun _ z n _ _ => pgIte X z n r) (fun _ arms _ => pgMatch X arms r)
      (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ => pgRet X post)
      () (fun _ _ _ _ => ()) () (fun _ _ _ _ => ()) s) ss

theorem postGoK_eq (X : HX) (post : List (CCell × Wit)) :
    ∀ (ss : List Stmt) (st : HSt), postGoK X post ss st = postGo X post ss st
  | [], _ => by show false = _; simp [postGo]
  | .atom a :: ss, st => by
    show pgAtom X a (postGoK X post ss) st = _
    simp only [pgAtom, atomHK_eq, postGo]
    cases atomH X st a with
    | none => rfl
    | some st' => simp only [hTake_eq, HSt.seq_eq]; exact postGoK_eq X post ss st'
  | .ite x z n :: ss, st => by
    show pgIte X z n (postGoK X post ss) st = _
    simp only [pgIte, postGo, chkLK_eq X z st]
    cases chkL X z st with
    | none => rfl
    | some s1 =>
      simp only [chkLK_eq X n]
      cases chkL X n (st.withN s1.n) with
      | none => rfl
      | some s2 => simp only [hTake_eq, HSt.seq_eq, postGoK_eq X post ss]
  | .match_ x arms :: ss, st => by
    show pgMatch X arms (postGoK X post ss) st = _
    simp only [pgMatch, postGo, chkArmsK_eq X arms st]
    cases chkArms X arms st with
    | none => rfl
    | some n => simp only [hTake_eq, HSt.seq_eq, postGoK_eq X post ss]
  | .call .. :: _, _ => by show false = _; simp [postGo]
  | .callIf .. :: _, _ => by show false = _; simp [postGo]
  | .dispatch .. :: _, _ => by show false = _; simp [postGo]
  | .ret _ :: _, st => by show pgRet X post st = _; simp [postGo, pgRet]

/-- **`postOk` for the kernel**: its pass by the recursors. -/
noncomputable def postOkK (pows : PowTree) (H : HCert) (post : List (CCell × Wit)) (body : List Stmt) : Bool :=
  post.isEmpty || H.readT.seq fun R ↦ (bfsTrie Exec.indexDepth H.sig.pre).seq fun P ↦
    postGoK ⟨pows, R, P⟩ post body ⟨.nil, .nil, 0⟩

theorem postOk_of_K {pows : PowTree} {H : HCert} {post : List (CCell × Wit)} {body : List Stmt}
    (h : postOkK pows H post body = true) : postOk pows H post body = true := by
  rw [postOkK, ← trieFrom_eq_bfsTrie, Trie.seq_eq, Trie.seq_eq, postGoK_eq] at h
  rwa [postOk, Trie.seq_eq, Trie.seq_eq]

end

end LeanVM.Guest.CoreMode
