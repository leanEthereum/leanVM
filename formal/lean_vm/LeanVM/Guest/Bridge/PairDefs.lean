/-
  LeanVM.Guest.Bridge.PairDefs

  The data check the computed hints' bridge reads of each function: every value a computed hint names at its certificate cell in the frame, and every buffer it writes or reads allocated on every path.
-/

module

public import LeanVM.Guest.Memory.HintsCheck
public import LeanVM.Guest.Memory.Static

/-!
# The computed hints' cells

A computed hint (`compHint`: neither a witness nor an allocation) reads and writes frame values (`hintFrame`: its input, its start cell, its frame destination, a `log2Ceil`'s frame bits) and at most one buffer (`hintBuf`: its heap destination, or the bits a `log2Ceil` reads). `pairChk extra locs n body`, for a function's hint-only cells `extra` (its alignment's), certificate cells `locs` and frame size `n`, checks every computed hint atom of the body at any depth (`blockAll`, by the recursor, for the kernel):

- each frame value at its certificate cell, in `[2, n)`, no hint-only cell, its number below `2^30`, where the alignment's cell map is the certificate's (`cellOk`);
- each buffer read from offset `0`, of length in `(0, 2^30)`, its pointer at its certificate cell or a hint-only cell, allocated and written whole by a hint among the body's spine (`spine`: its top-level atoms before the first return or branch or `match` that may return, on every path that returns).
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- A computed core hint: neither a witness nor an allocation. -/
def compHint : Core.Hint → Bool
  | .witness .. | .alloc .. | .allocDyn .. => false
  | _ => true

/-- A destination's frame values. -/
def stackVals : Dest → List V
  | .stack vs => vs
  | .heap .. => []

/-- **The frame values a computed hint names**: its input, its start cell, its frame destination,
a `log2Ceil`'s frame bits and output. -/
def hintFrame : Core.Hint → List V
  | .bits v _ _ d => v :: stackVals d
  | .bitsExp v _ d => v :: stackVals d
  | .digitsExp v _ _ _ _ sc d => v :: (sc.toList ++ stackVals d)
  | .windowsExp v _ _ _ d => v :: stackVals d
  | .limbs v ds => v :: ds
  | .log2Ceil b _ _ dst => dst :: stackVals b
  | .inverse x d => [x, d]
  | _ => []

/-- **The buffer a computed hint writes**, or a `log2Ceil` reads: pointer, offset, length. -/
def hintBuf : Core.Hint → Option (V × ℕ × ℕ)
  | .log2Ceil b _ _ _ => destHeap? b
  | h => (hintDest? h).bind destHeap?

/-- No `ret` in a block, nested ones included: by the recursor, for the kernel. -/
noncomputable def noRet : List Stmt → Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ false) true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- No `ret` in arms. -/
noncomputable def noRetArms : List (List Stmt) → Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ false) true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- **A body's spine**: its top-level atoms before the first return, a branch or `match` that may
return included. -/
noncomputable def spine : List Stmt → List Atom
  | .atom a :: ss => a :: spine ss
  | .call .. :: ss => spine ss
  | .callIf .. :: ss => spine ss
  | .dispatch .. :: ss => spine ss
  | .ite _ z n :: ss => bif noRet z && noRet n then spine ss else []
  | .match_ _ arms :: ss => bif noRetArms arms then spine ss else []
  | _ => []

/-- An allocation atom's pointer. -/
def allocOf : Atom → Option V
  | .hint (.alloc d _) => some d
  | .hint (.allocDyn d _) => some d
  | _ => none

/-- A frame value at its certificate cell (of the cell map `loc`), in `[2, n)`, no hint-only cell (of
`extra`), its number below `2^30`. -/
def cellOk (extra : List (ℕ × ℕ)) (loc : ℕ → ℕ) (n : ℕ) (v : V) : Bool :=
  (extra.lookup v.idx).isNone && Nat.blt v.idx (2 ^ 30) && Nat.ble 2 (loc v.idx) && Nat.blt (loc v.idx) n

/-- A frame value at its hint-only cell (of `extra`), in `[2, n)`. -/
def hintOnlyOk (extra : List (ℕ × ℕ)) (n : ℕ) (v : V) : Bool :=
  match extra.lookup v.idx with
  | some c => Nat.ble 2 c && Nat.blt c n
  | none => false

/-- A buffer from offset `0`, of length in `(0, 2^30)`, its pointer at its certificate cell or a
hint-only one, allocated and written whole on the spine `sp`. -/
def bufOk (extra : List (ℕ × ℕ)) (loc : ℕ → ℕ) (n : ℕ) (sp : List Atom) (b : V × ℕ × ℕ) : Bool :=
  Nat.beq b.2.1 0 && Nat.blt 0 b.2.2 && Nat.blt b.2.2 (2 ^ 30) &&
    (cellOk extra loc n b.1 || (extra.lookup b.1.idx).isSome) &&
    sp.any (fun a ↦ allocOf a == some b.1) && sp.any (fun a ↦ atomHeapDest? a == some b)

/-- **A computed hint atom's cells and buffer.** -/
def pairAtomOk (extra : List (ℕ × ℕ)) (loc : ℕ → ℕ) (n : ℕ) (sp : List Atom) : Atom → Bool
  | .hint h => !compHint h || ((hintFrame h).all (fun v ↦ cellOk extra loc n v || hintOnlyOk extra n v) &&
      match hintBuf h with
    | none => true
    | some b => bufOk extra loc n sp b)
  | _ => true

/-- Every atom of a block, at any depth, passes `p`: by the recursor, for the kernel. -/
noncomputable def blockAll (p : Atom → Bool) : List Stmt → Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ p a) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ true) true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- Every atom of arms, at any depth, passes `p`. -/
noncomputable def armsAll (p : Atom → Bool) : List (List Stmt) → Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ p a) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ true) true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- The computed hints' check of a function over a cell map `loc`. -/
noncomputable def pairChkAt (extra : List (ℕ × ℕ)) (loc : ℕ → ℕ) (n : ℕ) (body : List Stmt) : Bool :=
  blockAll (pairAtomOk extra loc n (spine body)) body

/-- `bufOk` over the spine's allocated pointers `pa` and heap destinations `ph`, each listed once. -/
def bufOkL (extra : List (ℕ × ℕ)) (loc : ℕ → ℕ) (n : ℕ) (pa : List V) (ph : List (V × ℕ × ℕ)) (b : V × ℕ × ℕ) :
    Bool :=
  Nat.beq b.2.1 0 && Nat.blt 0 b.2.2 && Nat.blt b.2.2 (2 ^ 30) &&
    (cellOk extra loc n b.1 || (extra.lookup b.1.idx).isSome) &&
    pa.any (fun p ↦ vBeq p b.1) && ph.any (fun q ↦ vBeq q.1 b.1 && Nat.beq q.2.1 b.2.1 && Nat.beq q.2.2 b.2.2)

/-- `pairAtomOk` of a computed hint, over the spine's lists `pa`, `ph`. -/
def pairHintL (extra : List (ℕ × ℕ)) (loc : ℕ → ℕ) (n : ℕ) (pa : List V) (ph : List (V × ℕ × ℕ)) (h : Core.Hint) :
    Bool :=
  (hintFrame h).all (fun v ↦ cellOk extra loc n v || hintOnlyOk extra n v) &&
    match hintBuf h with
    | none => true
    | some b => bufOkL extra loc n pa ph b

/-- `pairAtomOk` of a hint, by the recursor: a witness or an allocation passes, a computed hint as
`pairHintL`. -/
noncomputable def pairHintK (extra : List (ℕ × ℕ)) (loc : ℕ → ℕ) (n : ℕ) (pa : List V) (ph : List (V × ℕ × ℕ))
    (h : Core.Hint) : Bool :=
  Core.Hint.rec (motive := fun _ ↦ Bool) (fun _ _ ↦ true) (fun _ _ _ _ ↦ pairHintL extra loc n pa ph h)
    (fun _ _ _ ↦ pairHintL extra loc n pa ph h) (fun _ _ _ _ _ _ _ ↦ pairHintL extra loc n pa ph h)
    (fun _ _ _ _ _ ↦ pairHintL extra loc n pa ph h) (fun _ _ ↦ pairHintL extra loc n pa ph h)
    (fun _ _ _ _ ↦ pairHintL extra loc n pa ph h) (fun _ _ ↦ pairHintL extra loc n pa ph h)
    (fun _ _ ↦ true) (fun _ _ ↦ true) h

/-- **`pairAtomOk` by the recursor**, the spine's allocated pointers and heap destinations listed once. -/
noncomputable def pairAtomK (extra : List (ℕ × ℕ)) (loc : ℕ → ℕ) (n : ℕ) (pa : List V) (ph : List (V × ℕ × ℕ))
    (a : Atom) : Bool :=
  Atom.rec (motive := fun _ ↦ Bool) (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ ↦ true)
    (fun _ _ _ ↦ true) (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ _ _ ↦ true) (fun _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ _ ↦ true) (pairHintK extra loc n pa ph) (fun _ _ ↦ true) a

/-- **`pairChkAt`'s kernel form**: the spine's lists computed once, when a buffer is read, the atoms by the
recursor. -/
noncomputable def pairChkK (extra : List (ℕ × ℕ)) (loc : ℕ → ℕ) (n : ℕ) (body : List Stmt) : Bool :=
  blockAll (pairAtomK extra loc n ((spine body).filterMap allocOf) ((spine body).filterMap atomHeapDest?)) body

/-- **The computed hints' check of a function**: its hint-only cells, certificate cells, frame size
and body. -/
noncomputable def pairChk (extra : List (ℕ × ℕ)) (locs : List ℕ) (n : ℕ) (body : List Stmt) : Bool :=
  pairChkAt extra (locs.getD · 0) n body

end

public section

private theorem any_alloc (v : V) : ∀ sp : List Atom,
    (sp.filterMap allocOf).any (fun p ↦ vBeq p v) = sp.any (fun a ↦ allocOf a == some v)
  | [] => rfl
  | a :: sp => by
    rw [List.filterMap_cons, List.any_cons, ← any_alloc v sp]
    rcases allocOf a with _ | p
    · simp
    · have : vBeq p v = (some p == some v) := Bool.eq_iff_iff.mpr (by simp [vBeq_iff])
      simp [this]

private theorem any_heap (b : V × ℕ × ℕ) : ∀ sp : List Atom,
    (sp.filterMap atomHeapDest?).any (fun q ↦ vBeq q.1 b.1 && Nat.beq q.2.1 b.2.1 && Nat.beq q.2.2 b.2.2) =
      sp.any (fun a ↦ atomHeapDest? a == some b)
  | [] => rfl
  | a :: sp => by
    rw [List.filterMap_cons, List.any_cons, ← any_heap b sp]
    rcases atomHeapDest? a with _ | ⟨p, o, l⟩
    · simp
    · obtain ⟨p', o', l'⟩ := b
      have : (vBeq p p' && Nat.beq o o' && Nat.beq l l') = (some (p, o, l) == some (p', o', l')) :=
        Bool.eq_iff_iff.mpr (by simp [vBeq_iff, Nat.beq_eq, and_assoc])
      simp only [List.any_cons, ← this]

/-- **`pairChkAt` is its kernel form.** -/
theorem pairChkAt_eq_K (extra : List (ℕ × ℕ)) (loc : ℕ → ℕ) (n : ℕ) (body : List Stmt) :
    pairChkAt extra loc n body = pairChkK extra loc n body := by
  rw [pairChkAt, pairChkK]
  congr 1
  funext a
  cases a <;> try rfl
  rename_i h
  cases h <;> simp only [pairAtomK, pairHintK, pairHintL, pairAtomOk, compHint, Bool.not_true, Bool.false_or, bufOk,
    bufOkL, any_alloc, any_heap] <;> rfl

/-- **`pairChk` from its kernel form.** -/
theorem pairChk_of_K {extra : List (ℕ × ℕ)} {locs : List ℕ} {n : ℕ} {body : List Stmt}
    (h : pairChkK extra (locs.getD · 0) n body = true) : pairChk extra locs n body = true := by
  rwa [pairChk, pairChkAt_eq_K]

end

end LeanVM.Guest.Bridge
