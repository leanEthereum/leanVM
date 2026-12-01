module

public import LeanVM.Ram.Price.Extractor.LinkPreimage

/-!
# Price models: the committed words

The models (`AsmKit.lean`) of `AS/Fast/Words.lean` and the byte decoders it calls (`bytesWord`,
`bytesLanes`, `bytesWords`, `bytesDigest`, `splitNode`, `leafAt`, `lanesOf`, `laneRow`,
`laneRows`). A root is read as its shape `(n, w, h)`: `n` columns, `2^h` leaves of `w` words.
The store's lookup is `Gr.preimageM` (`LinkPreimage.lean`).

* **`leavesGoM_le`**: a root's leaves cost at most `2^h·leafUnitM w`, a unit per leaf: its
  lookup and decoding, and the lookup and split of the internal node above it (`nodeM`);
* **`leafUnitM_le`**: `2^20.8` per leaf and `2^14.8` per word: a leaf's lookup is `260000` a
  block of `136` bytes and `445000`, a node's `705000` and a split;
* **`wordsM_le`**: linear in the roots' leaves, leaf words, columns and column words
  (`leafCount`, `leafWords`, `colCount`, `colWords`).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price

@[expose] public section

/-! ## Bytes to words -/

/-- `bytesWord b`: eight bytes folded. -/
def bytesWordM : ℕ := call 1 + nth 8 + loop 8 (3 * word) + word + body

/-- `bytesLanes w b`. -/
def bytesLanesM : ℕ → ℕ
  | 0 => natCase + body
  | w + 1 => bytesLanesM w + (natCase + call 1 + bytesWordM + nth 8 + call 2 + ctor 2 + body)

theorem bytesLanesM_eq (w : ℕ) : bytesLanesM w =
    w * (natCase + call 1 + bytesWordM + nth 8 + call 2 + ctor 2 + body) + (natCase + body) :=
  rec_eq (fun _ ↦ rfl) _

/-- `bytesWords w b`. -/
def bytesWordsM (w : ℕ) : ℕ := call 2 + bytesLanesM w + loop w word + body

/-- `bytesDigest b`: per word, `bytesLanes 4 b` recomputed and walked. -/
def bytesDigestM : ℕ := call 1 + ofFn 4 (bytesLanesM 4 + nth 4) + body

/-- `splitNode b`. -/
def splitNodeM : ℕ := call 1 + 2 * (call 1 + bytesDigestM) + nth 32 + ctor 2 + body

/-! ## A root's leaves -/

/-- `leafOfD d w dg`: a lookup of `8w` bytes, its words or `w` zeros. -/
def leafOfM (w : ℕ) : ℕ :=
  call 3 + num + Gr.preimageM (8 * w) + opt + max (call 2 + bytesWordsM w) (loop w 0) + body

/-- `leavesGo d w h dg acc`: a node's lookup and split, or `2^h` zero leaves. -/
def leavesGoM (w : ℕ) : ℕ → ℕ
  | 0 => natCase + call 3 + leafOfM w + ctor 2 + body
  | h + 1 => natCase + call 3 + Gr.preimageM 64 + opt +
      max (call 1 + splitNodeM + opt + 2 * call 5 + 2 * leavesGoM w h)
        (pow2 + loop (2 ^ (h + 1)) 0 + loop w 0 + nth (2 ^ (h + 1))) + body

/-- An internal node's own price, with the zero branch's but its walks. -/
def nodeM (w : ℕ) : ℕ :=
  natCase + call 3 + Gr.preimageM 64 + 2 * opt + call 1 + splitNodeM + 2 * call 5 + pow2 +
    loop w 0 + step + 2 * stop + body

/-- A leaf's unit: its own price, an internal node's. -/
def leafUnitM (w : ℕ) : ℕ := leavesGoM w 0 + nodeM w

/-- **A root's leaves**: a unit per leaf, the leaf and the node above it. -/
theorem leavesGoM_le (w : ℕ) : ∀ h, leavesGoM w h + nodeM w ≤ 2 ^ h * leafUnitM w
  | 0 => by simp only [pow_zero, one_mul, leafUnitM]; omega
  | h + 1 => by
    have ih := leavesGoM_le w h
    have hx : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    have hl : 878 + 1000 ≤ leavesGoM w 0 := by
      simp only [leavesGoM, leafOfM, Gr.preimageM, Gr.preimageBlockM, Gr.preimageBaseM]; omega
    rw [leavesGoM, pow_succ]
    unfold leafUnitM at ih ⊢
    have hA : call 1 + splitNodeM + opt + 2 * call 5 + natCase + call 3 + Gr.preimageM 64 + opt +
        body ≤ nodeM w := by unfold nodeM; omega
    have hB : natCase + call 3 + Gr.preimageM 64 + opt + body + pow2 + loop w 0 + step +
        2 * stop ≤ nodeM w := by unfold nodeM; omega
    simp only [loop, nth_eq, zero_add, show step = 439 from rfl, show stop = 249 from rfl] at hB ⊢
    generalize 2 ^ h = x at ih hx ⊢
    generalize leavesGoM w h = L at ih ⊢
    generalize leavesGoM w 0 = G at ih hl ⊢
    generalize nodeM w = M at ih hA hB ⊢
    have hxG := Nat.mul_le_mul_left x hl
    have hxM := Nat.mul_le_mul_left M hx
    rcases le_total (call 1 + splitNodeM + opt + 2 * call 5 + 2 * L)
      (pow2 + (x * 2 * 439 + 249) + (w * 439 + 249) + ((x * 2 + 1) * 439 + 249)) with hm | hm
    · rw [max_eq_right hm]
      ring_nf at ih hxG hxM hA hB ⊢
      omega
    · rw [max_eq_left hm]
      ring_nf at ih hxG hxM hA hB ⊢
      omega

/-! ## A root's word -/

/-- `leavesD d x`: the leaves, as an array. -/
def leavesM (w h : ℕ) : ℕ := call 2 + 3 * field + leavesGoM w h + arrOfList (2 ^ h) + body

/-- `leafAt lv h w v`: the zero leaf, the index, the entry. -/
def leafAtM (w : ℕ) : ℕ := call 4 + loop w 0 + pow2 + num + get + body

/-- `lanesOf i row`: reversed and lifted, or regrouped. -/
def lanesOfM (w : ℕ) : ℕ := call 2 + num + case + 2 * loop w (ctor 2 + case + word) + body

/-- `laneRow i lv h w v`: a column's lanes. -/
def colM (w : ℕ) : ℕ := call 5 + leafAtM w + call 2 + lanesOfM w + arrOfList w + body

/-- `wordArrD d μ R i x` of a root of shape `(n, w, h)`: its level's size, the leaves, the
columns. -/
def wordArrM (n w h : ℕ) : ℕ :=
  call 5 + 2 * gLvC + 2 * field + num + pow2 + call 5 + ofFn n (call 5 + colM w) + body +
    call 2 + leavesM w h + 2 * field + body

/-- `wordsGoD d μ R i roots`, the roots' shapes `(n, w, h)`. -/
def wordsM : List (ℕ × ℕ × ℕ) → ℕ
  | [] => opt + body
  | x :: xs => opt + wordArrM x.1 x.2.1 x.2.2 + num + call 5 + wordsM xs + ctor 2 + body

/-! ## Closed forms -/

/-- The constants a leaf's unit and a column read. -/
theorem words_atoms : natCase = 85 ∧ call 1 = 33 ∧ call 2 = 45 ∧ call 3 = 57 ∧
    call 4 = 69 ∧ call 5 = 81 ∧ num = 24 ∧ opt = 53 ∧ ctor 2 = 37 ∧ ctor 1 = 25 ∧ body = 25 ∧
    step = 439 ∧ stop = 249 ∧ word = 22 ∧ letIn = 12 ∧ case = 29 ∧ splitNodeM = 455531 ∧
    pow2 = 22 ∧ bytesWordM = 8569 ∧ get = 63 ∧ A = 3 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

/-- **A leaf of `w` words**: about `2^14.8` a word, `2^20.8` a leaf (`2^21.9` at `w = 64`). -/
theorem leafUnitM_le (w : ℕ) : leafUnitM w ≤ w * 29189 + 1868044 := by
  obtain ⟨h1, h2, h3, h4, -, h5, h6, h7, h8, -, h10, h11, h12, h13, -, -, h16, h17, h18, -, -⟩ :=
    words_atoms
  simp only [leafUnitM, leavesGoM, nodeM, leafOfM, Gr.preimageM, Gr.preimageBlockM,
    Gr.preimageBaseM, bytesWordsM, bytesLanesM_eq, loop, nth_eq, h1, h2, h3, h4, h5, h6, h7, h8,
    h10, h11, h12, h13, h16, h17, h18]
  omega

/-- **A column of `w` words.** -/
theorem colM_le (w : ℕ) : colM w ≤ w * 1518 + 1258 := by
  obtain ⟨-, -, h2, -, h4, h5, h6, -, h8, -, h10, h11, h12, h13, -, h18, -, h20, -, h24, h25⟩ :=
    words_atoms
  simp only [colM, leafAtM, lanesOfM, loop, arrOfList, h2, h4, h5, h6, h8, h10, h11, h12, h13,
    h18, h20, h24, h25]
  omega

/-- The roots' leaves, `Σ 2^h`. -/
def leafCount : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | x :: xs => 2 ^ x.2.2 + leafCount xs

/-- The roots' leaves' words, `Σ 2^h·w`. -/
def leafWords : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | x :: xs => 2 ^ x.2.2 * x.2.1 + leafWords xs

/-- The roots' columns, `Σ n`. -/
def colCount : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | x :: xs => x.1 + colCount xs

/-- The roots' columns' words, `Σ n·w`. -/
def colWords : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | x :: xs => x.1 * x.2.1 + colWords xs

/-- A root's price but its leaves' and columns'. -/
def rootM : ℕ :=
  opt + num + call 5 + ctor 2 + body + call 5 + 2 * gLvC + 2 * field + num + pow2 + call 5 +
    stop + (10 * A + 4) + body + call 2 + call 2 + 3 * field + (10 * A + 4) + body + 2 * field +
    body

theorem wordArrM_le (n w h : ℕ) :
    opt + wordArrM n w h + num + call 5 + ctor 2 + body ≤
      2 ^ h * (w * 29189 + 1868069) + n * (w * 1518 + 1803) + rootM := by
  have hl := (leavesGoM_le w h).trans' (Nat.le_add_right _ (nodeM w))
  have hu := Nat.mul_le_mul_left (2 ^ h) (leafUnitM_le w)
  have hc := Nat.mul_le_mul_left n (colM_le w)
  obtain ⟨-, -, -, -, -, h5, -, -, -, -, -, h11, -, -, -, -, -, -, -, -, h25⟩ := words_atoms
  unfold wordArrM leavesM rootM
  simp only [ofFn, loop, arrOfList, h5, h11, h25] at hc ⊢
  generalize 2 ^ h = x at hl hu ⊢
  ring_nf at hl hu hc ⊢
  omega

/-- **The words**: per leaf `2^20.9` and `2^15.1` a word, per column `2^10.8` and `2^10.6` a
word, per root `rootM`. -/
theorem wordsM_le : ∀ rs : List (ℕ × ℕ × ℕ),
    wordsM rs ≤ 29189 * leafWords rs + 1868069 * leafCount rs + 1518 * colWords rs +
      1803 * colCount rs + rs.length * rootM + (opt + body)
  | [] => le_rfl
  | x :: xs => by
    have := wordsM_le xs
    have := wordArrM_le x.1 x.2.1 x.2.2
    simp only [wordsM, leafWords, leafCount, colWords, colCount, List.length_cons]
    ring_nf at *
    omega

end

end LeanVM.Ram.Price.Ext
