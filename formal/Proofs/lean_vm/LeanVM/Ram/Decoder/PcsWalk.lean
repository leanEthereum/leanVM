module

public import LeanVM.Guest.Pcs.SkelBytes
public import LeanVM.Ram.Decoder.CompiledWalk
import LeanVM.Ram.Compiler
import LeanVM.Ram.Decoder.CompiledLog
import LeanVM.Ram.Decoder.CompiledReplay

/-!
# A leanPCS opening's walk, as the decoder's program runs it

The sibling of `Ram/Decoder/CompiledWalk.lean` for leanPCS's tree of five-word digests.
`LeanPcs.proofOfRead` walks the opening's skeleton over the scalars and the phases of openings a
run read. The program runs an equal form:

* a digest's bytes written out before a tail (`digestBytesOnto`), on the stock `wordBytesOnto`,
  `ksBytesOnto` and `eBytesOnto`: no list of lists flattened;
* the back of the proof as an accumulator: a phase's pruned bytes put before it a token at a time,
  each position's leaf and each level's pass computed once (`prunedK`, `prunedK_eq`), and the walk
  on them (`skelBytesK`, `skelBytesK_eq`), the front before the accumulated back. A commitment's
  root is written as its two scalars. No hash is computed;
* **`proofOfReadK_eq`**: the walk of the skeleton `skOpen n`, built from `n`, is `proofOfRead`.
  It reads no root, only the trees' shapes (`proofOfReadK_root`).
-/

namespace LeanVM.Ram.Decoder.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile (Bytes distinctPositions)
open LeanVM.Protocol.EndToEnd.Sound (Op)
open LeanPcs

@[expose] public section

/-! ## Bytes, written out -/

/-- A digest's bytes before `tl`, its five words' written out. -/
def digestBytesOnto (d : Digest320) (tl : Bytes) : Bytes :=
  wordBytesOnto (d.toArray.getD 0 0) (wordBytesOnto (d.toArray.getD 1 0)
    (wordBytesOnto (d.toArray.getD 2 0) (wordBytesOnto (d.toArray.getD 3 0)
      (wordBytesOnto (d.toArray.getD 4 0) tl))))

theorem digestBytesOnto_eq (d : Digest320) (tl : Bytes) :
    digestBytesOnto d tl = digestBytes d ++ tl := by
  obtain ⟨⟨l⟩, hl⟩ := d
  match l, hl with
  | [a, b, c, e, f], _ => rfl

/-! ## A phase's pruned bytes before the back, each part computed once -/

/-- `levelF`, its siblings put before `acc` in turn, the rest of the level computed once. -/
def levelFL : List (ℕ × Rep) → Bytes → Bytes × List (ℕ × Rep)
  | [], acc => (acc, [])
  | [(i, r)], acc => (digestBytesOnto (r.2.headD default) acc, [(i / 2, r.1, r.2.tail)])
  | (i, r) :: (j, s) :: tl, acc =>
    if i % 2 = 0 ∧ j = i + 1 then
      let rest := levelFL tl acc
      (rest.1, (i / 2, if r.1 ≤ s.1 then (r.1, r.2.tail) else (s.1, s.2.tail)) :: rest.2)
    else
      let rest := levelFL ((j, s) :: tl) (digestBytesOnto (r.2.headD default) acc)
      (rest.1, (i / 2, r.1, r.2.tail) :: rest.2)
termination_by l => l.length

theorem levelFL_eq : ∀ (l : List (ℕ × Rep)) (acc : Bytes),
    levelFL l acc = ((levelF l).1.reverse.flatten ++ acc, (levelF l).2)
  | [], acc => by rw [levelFL, levelF]; rfl
  | [(i, r)], acc => by
    rw [levelFL, levelF, digestBytesOnto_eq]
    simp
  | (i, r) :: (j, s) :: tl, acc => by
    by_cases h : i % 2 = 0 ∧ j = i + 1
    · rw [levelFL, levelF, ite_eq_left h, ite_eq_left h, levelFL_eq tl acc]
    · rw [levelFL, levelF, ite_eq_right h, ite_eq_right h, levelFL_eq ((j, s) :: tl),
        digestBytesOnto_eq]
      simp
termination_by l => l.length

/-- `siblingsF` before `acc`, a level's pass computed once. -/
def siblingsFL : ℕ → List (ℕ × Rep) → Bytes → Bytes
  | 0, _, acc => acc
  | h + 1, reps, acc =>
    let lv := levelFL reps acc
    siblingsFL h lv.2 lv.1

theorem siblingsFL_eq : ∀ (h : ℕ) (reps : List (ℕ × Rep)) (acc : Bytes),
    siblingsFL h reps acc = (siblingsF h reps).reverse.flatten ++ acc
  | 0, _, _ => rfl
  | h + 1, reps, acc => by
    rw [siblingsFL, siblingsF, levelFL_eq, siblingsFL_eq h]
    simp

/-- The rows at the positions `qs`, each put before `acc` in turn: each position's leaf found
once. -/
def rowsOnto (ops : List Opening) (row : ℕ) : List ℕ → Bytes → Bytes
  | [], acc => acc
  | q :: qs, acc =>
    let leaf := leafOf ops q
    rowsOnto ops row qs (ksBytesOnto (leaf.drop (leaf.length - row)) acc)

theorem rowsOnto_eq (ops : List Opening) (row : ℕ) : ∀ (qs : List ℕ) (acc : Bytes),
    rowsOnto ops row qs acc =
      (qs.map fun q ↦
        ((leafOf ops q).drop ((leafOf ops q).length - row)).flatMap K.toBytes).reverse.flatten ++
        acc
  | [], _ => rfl
  | q :: qs, acc => by
    rw [rowsOnto, rowsOnto_eq ops row qs, ksBytesOnto_eq]
    simp

/-- **`prunedOfOpeningsF` before `acc`, each part computed once**: the distinct positions, each
leaf, each level's pass. -/
def prunedK (height row : ℕ) (ops : List Opening) (acc : Bytes) : Bytes :=
  let qs := distinctPositions (ops.map (·.leafIndex))
  siblingsFL height (qs.map fun q ↦ (q, rep0 ops q)) (rowsOnto ops row qs acc)

theorem prunedK_eq (height row : ℕ) (ops : List Opening) (acc : Bytes) :
    prunedK height row ops acc = prunedOfOpeningsF height row ops ++ acc := by
  rw [prunedK, prunedOfOpeningsF, siblingsFL_eq, rowsOnto_eq]
  simp

/-! ## The walk -/

/-- `skelBytesF`, its front before its back and `acc`, the back accumulated: a phase's bytes by
`prunedK`, a commitment's root as its two scalars. -/
def skelBytesK :
    List Op → List (Digest320 × ℕ × ℕ × ℕ) → List E → List (List Opening) → Bytes → Bytes
  | [], _, _, _, acc => acc
  | .read :: sk, roots, x :: xs, os, acc => eBytesOnto x (skelBytesK sk roots xs os acc)
  | .sample :: sk, roots, xs, os, acc => skelBytesK sk roots xs os acc
  | .grind _ :: sk, roots, n :: xs, os, acc => eBytesOnto n (skelBytesK sk roots xs os acc)
  | .commit h w r :: sk, roots, x0 :: x1 :: xs, os, acc =>
    eBytesOnto x0 (eBytesOnto x1
      (skelBytesK sk (roots ++ [(rootOfScalars (x0, x1), h, w, r)]) xs os acc))
  | .query i _ _ :: sk, roots, xs, phase :: os, acc => match roots[i]? with
    | some (_, h, _, r) => skelBytesK sk roots xs os (prunedK h r phase acc)
    | none => acc
  | _, _, _, _, acc => acc

theorem skelBytesK_eq : ∀ (sk : List Op) (roots : List (Digest320 × ℕ × ℕ × ℕ)) (xs : List E)
    (os : List (List Opening)) (acc : Bytes),
    skelBytesK sk roots xs os acc =
      (skelBytesF sk roots xs os).1 ++ ((skelBytesF sk roots xs os).2 ++ acc) := by
  intro sk
  induction sk with
  | nil => intro roots xs os acc; rw [skelBytesK, skelBytesF]; rfl
  | cons op sk ih =>
    intro roots xs os acc
    cases op with
    | read =>
      rcases xs with _ | ⟨x, xs⟩
      · simp [skelBytesK, skelBytesF]
      · rw [skelBytesK, skelBytesF, eBytesOnto_eq, ih, List.append_assoc]
    | sample => rw [skelBytesK, skelBytesF, ih]
    | grind bits =>
      rcases xs with _ | ⟨x, xs⟩
      · simp [skelBytesK, skelBytesF]
      · rw [skelBytesK, skelBytesF, eBytesOnto_eq, ih, List.append_assoc]
    | commit ht w r =>
      rcases xs with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
      · simp [skelBytesK, skelBytesF]
      · simp [skelBytesK, skelBytesF]
      · rw [skelBytesK, skelBytesF, eBytesOnto_eq, eBytesOnto_eq, ih]
        simp only [List.append_assoc]
    | query i depth count =>
      rcases os with _ | ⟨phase, os⟩
      · simp [skelBytesK, skelBytesF]
      · rw [skelBytesK, skelBytesF]
        rcases roots[i]? with _ | ⟨root, ht, w, r⟩
        · rfl
        · dsimp only
          rw [ih, prunedK_eq, List.append_assoc]

/-! ## The opening -/

/-- **`proofOfRead`**: the opening's skeleton built from `n`, then walked from the commitment's
tree, the front before the back. -/
def proofOfReadK (n : ℕ) (root : Digest320) (xs : List E) (os : List (List Opening)) : Bytes :=
  skelBytesK (skOpen n) [(root, levelDepth n 0, 64, 64)] xs os []

theorem proofOfReadK_eq (n : ℕ) (root : Digest320) (xs : List E) (os : List (List Opening)) :
    proofOfReadK n root xs os = proofOfRead n root xs os := by
  rw [proofOfReadK, proofOfRead, skelBytesK_eq, List.append_nil]

/-- The walk reads the trees' shapes, not their roots. -/
private theorem skelBytesF_shapes : ∀ (sk : List Op) (roots roots' : List (Digest320 × ℕ × ℕ × ℕ))
    (xs : List E) (os : List (List Opening)), roots.map (·.2) = roots'.map (·.2) →
    skelBytesF sk roots xs os = skelBytesF sk roots' xs os := by
  intro sk
  induction sk with
  | nil => intro roots roots' xs os _; rw [skelBytesF, skelBytesF]
  | cons op sk ih =>
    intro roots roots' xs os h
    cases op with
    | read =>
      rcases xs with _ | ⟨x, xs⟩
      · simp [skelBytesF]
      · rw [skelBytesF, skelBytesF, ih roots roots' xs os h]
    | sample => rw [skelBytesF, skelBytesF, ih roots roots' xs os h]
    | grind bits =>
      rcases xs with _ | ⟨x, xs⟩
      · simp [skelBytesF]
      · rw [skelBytesF, skelBytesF, ih roots roots' xs os h]
    | commit ht w r =>
      rcases xs with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
      · simp [skelBytesF]
      · simp [skelBytesF]
      · rw [skelBytesF, skelBytesF, ih _ (roots' ++ [(rootOfScalars (x0, x1), ht, w, r)]) xs os
          (by rw [List.map_append, List.map_append, h])]
    | query i depth count =>
      rcases os with _ | ⟨phase, os⟩
      · simp [skelBytesF]
      · have hi : roots[i]?.map (·.2) = roots'[i]?.map (·.2) := by
          rw [← List.getElem?_map, ← List.getElem?_map, h]
        rw [skelBytesF, skelBytesF, ih roots roots' xs os h]
        generalize roots[i]? = a at hi ⊢
        generalize roots'[i]? = b at hi ⊢
        rcases a with _ | ⟨root, shape⟩ <;> rcases b with _ | ⟨root', shape'⟩ <;>
          simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hi
        · rfl
        · subst hi
          rfl

/-- **The program's output is `proofOfRead` whatever root it is given**: the caller need not
build the commitment's root. -/
theorem proofOfReadK_root (n : ℕ) (root root' : Digest320) (xs : List E)
    (os : List (List Opening)) : proofOfReadK n root xs os = proofOfRead n root' xs os := by
  rw [proofOfReadK_eq, proofOfRead, proofOfRead,
    skelBytesF_shapes (skOpen n) [(root, levelDepth n 0, 64, 64)]
      [(root', levelDepth n 0, 64, 64)] xs os rfl]

end

end LeanVM.Ram.Decoder.Pcs

/-!
# The fast decoder compiled: a leanPCS opening's walk

A digest's bytes, a phase's pruned bytes before the back (`prunedK`), the walk of an opening's
skeleton over what its run read (`skelBytesK`), the skeleton (`skOpen`) and the opening's proof
(`proofOfReadK`).
-/

namespace LeanVM.Ram.Decoder.Pcs

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

ram_enc LeanPcs.Opening
ram_enc LeanPcs.Level

ram_measure LeanPcs.firstFrom := fun _ ops _ ↦ ops.length
ram_measure LeanPcs.skLevels := fun _ _ _ ls ↦ ls.length

ram_compile digestBytesOntoC := digestBytesOnto

ram_compile levelFLC measure fun l _ ↦ l.length := levelFL

ram_compile siblingsFLC measure fun h _ _ ↦ h := siblingsFL

ram_compile rowsOntoC measure fun _ _ qs _ ↦ qs.length := rowsOnto

ram_compile prunedKC := prunedK

ram_compile skOpenC := LeanPcs.skOpen

ram_compile skelBytesKC measure fun sk _ _ _ _ ↦ sk.length := skelBytesK

ram_compile proofOfReadKC := proofOfReadK

end

end LeanVM.Ram.Decoder.Pcs
