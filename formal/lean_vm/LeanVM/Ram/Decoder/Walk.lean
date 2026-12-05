module

public import LeanVM.Guest.DecodeR.DecodeSites
public import LeanVM.Protocol.Extraction.AS.Lite
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main»

/-!
# A child's walk, as the decoder's program runs it

`DecodeR.kidOutsR` walks the verifier's skeleton over what each child's frame read. The program
runs an equal form:

* a word's, a digest's and `K` words' bytes written out before a tail (`wordBytesOnto`,
  `digestBytesOnto`, `ksBytesOnto`): no list of lists flattened;
* a phase's pruned bytes with each position's leaf and each level's pass computed once
  (`prunedK`), and the walk on them (`skelBytesK`, `skelBytesK_eq`); the compiler shares no
  subterm, so a term written twice is computed twice. No hash is computed;
* the skeleton from the bytecode's length, not the bytecode (`decoderSkelN`, `decoderSkel_eq`):
  the extractor's `sizesOfN` reads only the length, measured once for every child; the body is its
  part before the opening, the cut opening's skeleton and the final level's operations
  (`skBodyFullL`, `skWhirFullK`, `finalExtraFrom`);
* **`kidOutsK_eq`**: the children's walks are `kidOutsR`'s.
-/

namespace LeanVM.Ram.Decoder

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Extraction.AS LeanVM.Extraction.Fast
open LeanVM.Guest LeanVM.Guest.DecodeR LeanVM.Guest.Fast

@[expose] public section

/-! ## Bytes, written out -/

/-- A word's eight bytes before `tl`. -/
def wordBytesOnto (w : UInt64) (tl : Bytes) : Bytes :=
  (w >>> 0).toUInt8 :: (w >>> 8).toUInt8 :: (w >>> 16).toUInt8 :: (w >>> 24).toUInt8 ::
    (w >>> 32).toUInt8 :: (w >>> 40).toUInt8 :: (w >>> 48).toUInt8 :: (w >>> 56).toUInt8 :: tl

/-- A word's bytes, written out. -/
theorem wordBytes_lit (w : UInt64) : wordBytes w = wordBytesOnto w [] :=
  rfl

/-- A `K` word's bytes, written out. -/
theorem kToBytes_lit (a : K) : K.toBytes a = wordBytesOnto a.lane [] :=
  rfl

/-- A digest's bytes before `tl`, its four words' written out. -/
def digestBytesOnto (d : Digest256) (tl : Bytes) : Bytes :=
  wordBytesOnto (d.toArray.getD 0 0) (wordBytesOnto (d.toArray.getD 1 0)
    (wordBytesOnto (d.toArray.getD 2 0) (wordBytesOnto (d.toArray.getD 3 0) tl)))

theorem digestBytesOnto_eq (d : Digest256) (tl : Bytes) :
    digestBytesOnto d tl = digestBytes d ++ tl := by
  obtain ⟨⟨l⟩, hl⟩ := d
  match l, hl with
  | [a, b, c, e], _ => rfl

/-- A digest's bytes, written out. -/
theorem digestBytes_lit (d : Digest256) : digestBytes d = digestBytesOnto d [] := by
  rw [digestBytesOnto_eq, List.append_nil]

/-- The bytes of `K` words before `tl`, a word's eight at a time. -/
def ksBytesOnto : List K → Bytes → Bytes
  | [], tl => tl
  | a :: l, tl => wordBytesOnto a.lane (ksBytesOnto l tl)

theorem ksBytesOnto_eq : ∀ (l : List K) (tl : Bytes),
    ksBytesOnto l tl = l.flatMap K.toBytes ++ tl
  | [], _ => rfl
  | a :: l, tl => by
    rw [ksBytesOnto, ksBytesOnto_eq l tl, List.flatMap_cons, List.append_assoc]
    rfl

/-- `K` words' bytes, written out. -/
theorem flatMap_kToBytes (l : List K) : l.flatMap K.toBytes = ksBytesOnto l [] := by
  rw [ksBytesOnto_eq, List.append_nil]

/-! ## A phase's pruned bytes, each part computed once -/

/-- `levelF`, the rest of the level computed once. -/
def levelFL : List (ℕ × Rep) → Bytes × List (ℕ × Rep)
  | [] => ([], [])
  | [(i, r)] => (digestBytesOnto (r.2.headD default) [], [(i / 2, r.1, r.2.tail)])
  | (i, r) :: (j, s) :: tl =>
    if i % 2 = 0 ∧ j = i + 1 then
      let rest := levelFL tl
      (rest.1, (i / 2, if r.1 ≤ s.1 then (r.1, r.2.tail) else (s.1, s.2.tail)) :: rest.2)
    else
      let rest := levelFL ((j, s) :: tl)
      (digestBytesOnto (r.2.headD default) rest.1, (i / 2, r.1, r.2.tail) :: rest.2)
termination_by l => l.length

theorem levelFL_eq (l : List (ℕ × Rep)) : levelFL l = levelF l := by
  fun_induction levelF l with
  | case1 => rw [levelFL]
  | case2 i r => rw [levelFL, digestBytes_lit]
  | case3 i r j s tl h ih => rw [levelFL, ite_eq_left h, ih]
  | case4 i r j s tl h ih =>
    rw [levelFL, ite_eq_right h, ih]
    simp only [digestBytesOnto_eq]

/-- `siblingsF`, a level's pass computed once. -/
def siblingsFL : ℕ → List (ℕ × Rep) → Bytes
  | 0, _ => []
  | h + 1, reps =>
    let lv := levelFL reps
    lv.1 ++ siblingsFL h lv.2

theorem siblingsFL_eq : ∀ (h : ℕ) (reps : List (ℕ × Rep)), siblingsFL h reps = siblingsF h reps
  | 0, _ => rfl
  | h + 1, reps => by rw [siblingsFL, siblingsF, levelFL_eq, siblingsFL_eq h]

/-- The rows at the positions `qs` before `tl`: each position's leaf found once. -/
def rowsOnto (ops : List Opening) (row : ℕ) : List ℕ → Bytes → Bytes
  | [], tl => tl
  | q :: qs, tl =>
    let leaf := leafOf ops q
    ksBytesOnto (leaf.drop (leaf.length - row)) (rowsOnto ops row qs tl)

theorem rowsOnto_eq (ops : List Opening) (row : ℕ) : ∀ (qs : List ℕ) (tl : Bytes),
    rowsOnto ops row qs tl =
      (qs.flatMap fun q ↦
        ((leafOf ops q).drop ((leafOf ops q).length - row)).flatMap K.toBytes) ++ tl
  | [], _ => rfl
  | q :: qs, tl => by
    rw [rowsOnto, ksBytesOnto_eq, rowsOnto_eq ops row qs tl, List.flatMap_cons,
      List.append_assoc]

/-- **`prunedOfOpeningsF`, each part computed once**: the distinct positions, each leaf, each
level's pass. -/
def prunedK (height row : ℕ) (ops : List Opening) : Bytes :=
  let qs := distinctPositions (ops.map (·.leafIndex))
  rowsOnto ops row qs (siblingsFL height (qs.map fun q ↦ (q, rep0 ops q)))

theorem prunedK_eq (height row : ℕ) (ops : List Opening) :
    prunedK height row ops = prunedOfOpeningsF height row ops := by
  rw [prunedK, prunedOfOpeningsF, rowsOnto_eq, siblingsFL_eq]

/-! ## The walk -/

/-- `skelBytesF`, a phase's bytes by `prunedK`. -/
def skelBytesK :
    List Op → List (Digest256 × ℕ × ℕ × ℕ) → List E → List (List Opening) → Bytes
  | [], _, _, _ => []
  | .read :: sk, roots, x :: xs, os => x.toBytes ++ skelBytesK sk roots xs os
  | .sample :: sk, roots, xs, os => skelBytesK sk roots xs os
  | .grind _ :: sk, roots, n :: xs, os => n.toBytes ++ skelBytesK sk roots xs os
  | .commit h w r :: sk, roots, x0 :: x1 :: xs, os =>
    x0.toBytes ++ x1.toBytes ++
      skelBytesK sk (roots ++ [(digestFromHalves (x0, x1), h, w, r)]) xs os
  | .query i _ _ :: sk, roots, xs, phase :: os => match roots[i]? with
    | some (_, h, _, r) => prunedK h r phase ++ skelBytesK sk roots xs os
    | none => []
  | _, _, _, _ => []

theorem skelBytesK_eq : ∀ (sk : List Op) (roots : List (Digest256 × ℕ × ℕ × ℕ)) (xs : List E)
    (os : List (List Opening)),
    skelBytesK sk roots xs os = skelBytesF sk roots xs os := by
  intro sk
  induction sk with
  | nil => intro roots xs os; rw [skelBytesK, skelBytesF]
  | cons op sk ih =>
    intro roots xs os
    cases op with
    | read =>
      rcases xs with _ | ⟨x, xs⟩
      · simp [skelBytesK, skelBytesF]
      · rw [skelBytesK, skelBytesF, ih]
    | sample => rw [skelBytesK, skelBytesF, ih]
    | grind bits =>
      rcases xs with _ | ⟨x, xs⟩
      · simp [skelBytesK, skelBytesF]
      · rw [skelBytesK, skelBytesF, ih]
    | commit ht w r =>
      rcases xs with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
      · simp [skelBytesK, skelBytesF]
      · simp [skelBytesK, skelBytesF]
      · rw [skelBytesK, skelBytesF, ih]
    | query i depth count =>
      rcases os with _ | ⟨phase, os⟩
      · simp [skelBytesK, skelBytesF]
      · rw [skelBytesK, skelBytesF]
        rcases roots[i]? with _ | ⟨root, ht, w, r⟩
        · rfl
        · dsimp only
          rw [ih, prunedK_eq]

/-! ## The skeleton, from the bytecode's length -/

/-- The final level's operations after its folded polynomial: the proof of work, the positions'
samples and the echo of their first, the opening, the last sumcheck. -/
def finalExtra (logN index A : ℕ) (level : Whir.Level) : List Op :=
  skGrind Whir.queryGrindingBits ++
    List.replicate (sqFinalSamples (logN - A + level.logInvRate) level.queries) .sample ++
    [.read, .query index (logN - A + level.logInvRate) level.queries] ++
    skSum 3 (List.replicate (logN - A) false)

/-- `finalExtra` of the last of the levels from `index`, `A` the folds made before them. -/
def finalExtraFrom (logN : ℕ) : ℕ → ℕ → List Whir.Level → List Op
  | _, _, [] => []
  | index, A, [level] => finalExtra logN index (A + level.fold) level
  | index, A, level :: next :: rest =>
    finalExtraFrom logN (index + 1) (A + level.fold) (next :: rest)

private theorem skLevelsFull_eq_append (logN : ℕ) : ∀ (index A : ℕ) (levels : List Whir.Level),
    skLevelsFull logN index A levels =
      skLevels logN index A levels ++ finalExtraFrom logN index A levels
  | _, _, [] => rfl
  | index, A, [level] => by
    simp only [skLevelsFull, skLevels, finalExtraFrom, skFinalTail, finalExtra,
      List.append_assoc]
  | index, A, level :: next :: rest => by
    rw [skLevelsFull, skLevels, finalExtraFrom,
      skLevelsFull_eq_append logN (index + 1) (A + level.fold) (next :: rest)]
    simp only [List.append_assoc]

/-- The opening's whole skeleton: the cut opening's, then the final level's operations. -/
def skWhirFullK (logN logInvRate : ℕ) : List Op :=
  skWhir logN logInvRate ++
    match Whir.ladder logN logInvRate with
    | some config => finalExtraFrom logN 0 0 config
    | none => []

private theorem skWhirFullK_eq (logN logInvRate : ℕ) :
    skWhirFullK logN logInvRate = skWhirFull logN logInvRate := by
  unfold skWhirFullK skWhir skWhirFull
  rcases Whir.ladder logN logInvRate with _ | config
  · rfl
  · exact (skLevelsFull_eq_append logN 0 0 config).symm

/-- The whole body's skeleton on the lite layout (`skBodyFull`): the body's before the opening,
then the opening's. -/
def skBodyFullL (lay : LayoutLite) (ρ : ℕ) : List Op :=
  skBodyHeadL lay ρ ++ skWhirFullK lay.stackLog ρ

private theorem skBodyFull_built {bytecode : List K} {lm : ℕ} {rows : List ℕ} {layout : Layout}
    (h : buildLayout bytecode lm rows = some layout) (ρ : ℕ) :
    skBodyFull layout ρ = skBodyFullL (layoutLite layout) ρ := by
  unfold skBodyFull skBodyFullL skBodyHeadL
  rw [skFront_built h, skWhirFullK_eq]
  simp only [List.append_assoc]
  rfl

/-- The deferring verifier's skeleton (`decoderSkel`), from the bytecode's length. -/
def decoderSkelN (length : ℕ) (xs : List E) : List Op :=
  match sizesOfN length (xs.take skSizes.length) with
  | some a => skSizes ++ skBodyFullL a.1 a.2
  | none => []

private theorem mapM_readVal : ∀ l : List E, (l.map Ev.read).mapM Ev.readVal = some l
  | [] => rfl
  | x :: l => by
    rw [List.map_cons, List.mapM_cons, mapM_readVal l]
    rfl

theorem decoderSkel_eq (bytecode : List K) (xs : List E) :
    decoderSkel bytecode xs = decoderSkelN bytecode.length xs := by
  unfold decoderSkel decoderSkelN decSizes
  rw [mapM_readVal, Option.bind_some, ← sizesOfL, sizesOfL_eq]
  rcases h : sizesOf bytecode (xs.take skSizes.length) with _ | a
  · rfl
  · obtain ⟨lm, rows, hb⟩ := built_of_sizesOf h
    simp only [Option.map_some]
    rw [skBodyFull_built hb]

/-! ## The children's walks -/

/-- `readOut`, from the bytecode's length. -/
def readOutK (length : ℕ) (r : Read) : Bytes :=
  skelBytesK (decoderSkelN length r.scalars) [] r.scalars r.openings

theorem readOutK_eq (bytecode : List K) (r : Read) :
    readOutK bytecode.length r = readOut bytecode r := by
  rw [readOutK, readOut, decoderBytesF, skelBytesK_eq, decoderSkel_eq]

variable {κ : ℕ}

/-- **The walks of children `c, c + 1, …`** (`kidOutsR`), from the bytecode's length. -/
def kidOutsK (T : CellTabs) (W : WhirTabs) (length : ℕ) (d : Dict)
    (L : MemoryImage κ) (dl₀ : K → Option ℕ) : ℕ → ℕ → List Bytes
  | 0, _ => []
  | n + 1, c =>
    readOutK length
        (vsPiR T W d L dl₀ (frR d (fn_idx% verify_sub) (subArgsR T d L c) [])) ::
      kidOutsK T W length d L dl₀ n (c + 1)

theorem kidOutsK_eq (T : CellTabs) (W : WhirTabs) (bytecode : List K) (d : Dict)
    (L : MemoryImage κ) (dl₀ : K → Option ℕ) : ∀ n c,
    kidOutsK T W bytecode.length d L dl₀ n c = kidOutsR T W bytecode d L dl₀ n c
  | 0, _ => rfl
  | n + 1, c => by
    rw [kidOutsK, kidOutsR, kidOutsK_eq T W bytecode d L dl₀ n (c + 1), readOutK_eq, kidOutR]

/-- The bytecode's words: sixteen an instruction. -/
theorem length_bytecodeWords (prog : LeanIsaProgram) :
    (bytecodeWords prog).length = 16 * 2 ^ prog.logSize := by
  rw [EndToEnd.Front.length_bytecodeWords]
  ring

end

end LeanVM.Ram.Decoder
