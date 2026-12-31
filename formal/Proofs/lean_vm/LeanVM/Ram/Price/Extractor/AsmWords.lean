module

public import LeanVM.Ram.Price.Extractor.AsmNodes
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Defs

/-!
# Price models: the committed words

The models (`AsmKit.lean`) of `AS/Fast/Words.lean` and the byte decoders it calls (`bytesWord`,
`bytesLanes`, `bytesWords`, `bytesDigest`, `splitNode`, `leafAt`, `lanesOf`, `laneRow`,
`laneRows`). A root is read as its shape `(n, w, h)`: `n` columns, `2^h` leaves of `w` words.

* **`leavesGoM_le`**: a root's leaves cost at most `2^h·leafUnitM w`, a unit per leaf: its
  lookup and decoding, and its share of the internal nodes' (`nodeM`);
* **`leafUnitM_le`**: `2^20.9` per leaf and `2^15.1` per word: the lookup walks its path's
  ancestors, each read once, its block's bytes off the packed states (`pathBytesM`);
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
  call 3 + num + preimageInM (8 * w) + opt + max (call 2 + bytesWordsM w) (loop w 0) + body

/-- `leavesGo d w h dg acc`: a node's lookup and split, or `2^h` zero leaves. -/
def leavesGoM (w : ℕ) : ℕ → ℕ
  | 0 => natCase + call 3 + leafOfM w + ctor 2 + body
  | h + 1 => natCase + call 3 + preimageInM 64 + opt +
      max (call 1 + splitNodeM + opt + 2 * call 5 + 2 * leavesGoM w h)
        (pow2 + loop (2 ^ (h + 1)) 0 + loop w 0 + nth (2 ^ (h + 1))) + body

/-- An internal node's own price, with the zero branch's but its walks. -/
def nodeM (w : ℕ) : ℕ :=
  natCase + call 3 + preimageInM 64 + 2 * opt + call 1 + splitNodeM + 2 * call 5 + pow2 +
    loop w 0 + step + 2 * stop + body

/-- A leaf's unit: its own price, twice an internal node's, two walk rounds. -/
def leafUnitM (w : ℕ) : ℕ := leavesGoM w 0 + 2 * nodeM w + 2 * step

/-- **A root's leaves**: a unit per leaf. -/
theorem leavesGoM_le (w : ℕ) : ∀ h, leavesGoM w h + nodeM w ≤ 2 ^ h * leafUnitM w
  | 0 => by simp only [pow_zero, one_mul, leafUnitM]; omega
  | h + 1 => by
    have ih := leavesGoM_le w h
    have hx : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    have hn := Nat.mul_le_mul_right (4 * nodeM w) hx
    rw [leavesGoM, pow_succ]
    unfold leafUnitM at ih ⊢
    have hA : call 1 + splitNodeM + opt + 2 * call 5 + natCase + call 3 + preimageInM 64 + opt +
        body ≤ nodeM w := by unfold nodeM; omega
    have hB : natCase + call 3 + preimageInM 64 + opt + body + pow2 + loop w 0 + step +
        2 * stop ≤ nodeM w := by unfold nodeM; omega
    simp only [loop, nth_eq, zero_add] at hB ⊢
    generalize 2 ^ h = x at ih hx hn ⊢
    generalize leavesGoM w h = L at ih ⊢
    generalize nodeM w = M at ih hn hA hB ⊢
    rcases le_total (call 1 + splitNodeM + opt + 2 * call 5 + 2 * L)
      (pow2 + (x * 2 * step + stop) + (w * step + stop) + ((x * 2 + 1) * step + stop)) with hm | hm
    · rw [max_eq_right hm]
      ring_nf at ih hn hA hB ⊢
      ring_nf at *
      omega
    · rw [max_eq_left hm]
      ring_nf at ih hn hA hB ⊢
      omega

/-! ## Closed forms -/

/-- The constants a leaf's unit and a column read. -/
theorem words_atoms : natCase = 85 ∧ call 1 = 33 ∧ call 2 = 45 ∧ call 3 = 57 ∧
    call 4 = 69 ∧ call 5 = 81 ∧ num = 24 ∧ opt = 53 ∧ ctor 2 = 37 ∧ ctor 1 = 25 ∧ body = 25 ∧
    step = 439 ∧ stop = 249 ∧ word = 22 ∧ gDigestKey = 4096 ∧ gTagKey = 256 ∧ dget = 103 ∧
    letIn = 12 ∧ case = 29 ∧ splitNodeM = 455531 ∧ pow2 = 22 ∧ entryM = 477 ∧
    blockBytesPM = 239595 ∧ bytesWordM = 8569 ∧ get = 63 ∧ A = 3 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **A leaf of `w` words**: about `2^15.1` a word, `2^20.9` a leaf (`2^22` at `w = 64`). -/
theorem leafUnitM_le (w : ℕ) : leafUnitM w ≤ w * 35587 + 1895211 := by
  obtain ⟨h1, h2, h3, h4, -, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, -, -⟩ := words_atoms
  simp only [leafUnitM, leavesGoM, nodeM, leafOfM, preimageInM, pathBytesM_eq, bytesWordsM,
    bytesLanesM_eq, loop, nth_eq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23]
  omega

end

end LeanVM.Ram.Price.Ext
