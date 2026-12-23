/-
  LeanVM.Guest.B1.Bits.Tables

  B1 for `exponent_tables`: the read-only exponent table.
-/

module

public import LeanVM.Guest.B1.Bits.Meaning
import LeanVM.Guest.B1.Common.Find
public import LeanVM.Guest.GuestConst
import LeanVM.Guest.Pow
import LeanVM.Parameters.MulN
import LeanVM.Guest.ValRef
import LeanVM.Guest.LitRef
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Data.ValNames.exponent_tables
meta import LeanVM.KernelRfl
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Bridge.AlignDefs
import LeanVM.Guest.Bridge.AlignRun
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# `exponent_tables`

`exponent_tables()` (`lean_ethereum.py`) fills a fresh `HeapBuf` of `expTabN` words with constants
the compiler folds: `expTabN` pairs `const`, `load`, the squares `0 .. 33` first, then the rank
keys and the groups' sides `178 .. 235`, then the nibble shares `34 .. 177`, then the bit windows
`236 + n`, then the split tables, a word of the first then a word of the second (`etOff`). The
first `236` words (`etWordsN`, by offset) are the honest values in `K`, decided by the kernel over
`etListK`, which computes them as the source does, one product a word: `squares`, `nibRuns`
(`powRun` sixteen at a time), `powRun (g^rankStride)`; window `n`'s word is `n`; a split table's word is
`0`, a power of two or `g^64` (`splitN`).

* `exponent_tables_holds`: its core IR is its meaning (`ExpTables`, `ExpWinTab` and `ExpSplitTab`,
  `Guest/ExpTables.lean`).
* `expTables_iff_words`: `ExpTables` is the `236` words `expTableWords` at the pointer;
  `expTabAll_iff`: with `ExpWinTab` and `ExpSplitTab`, the `expTabN` words `expTabAllWords`.
* `splitTabs_of_expSplitTab`: the split section through `tabs = q·g^236`; `splitTab_tie`: what
  `walk_link`'s two reads into one value say of the two windows.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Runs of products -/

/-- `n` successive squares from `x`: `x, x², x⁴, …`, as `sq_run *= sq_run` computes them. -/
def squares {R : Type} [Mul R] : ℕ → R → List R
  | 0, _ => []
  | n + 1, x => x :: squares n (x * x)

theorem length_squares {R : Type} [Mul R] (n : ℕ) (x : R) : (squares n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [squares, ih]

/-- Entry `j` of the squares from `x` is `x^(2^j)`. -/
theorem getElem_squares {R : Type} [Monoid R] (n : ℕ) (x : R) (j : ℕ)
    (hj : j < (squares n x).length) : (squares n x)[j] = x ^ 2 ^ j := by
  induction n generalizing x j with
  | zero => simp [squares] at hj
  | succ n ih =>
    cases j with
    | zero => simp [squares]
    | succ j =>
      simp only [squares, List.getElem_cons_succ]
      rw [ih (x * x) j (by simpa [squares] using hj), ← sq, ← pow_mul, pow_succ, Nat.mul_comm]

/-- `n` successive products by `b` from `s`: `s, s·b, s·b², …` (`share *= base`). -/
def powRun {R : Type} [Mul R] (b : R) : ℕ → R → List R
  | 0, _ => []
  | n + 1, s => s :: powRun b n (s * b)

theorem length_powRun {R : Type} [Mul R] (b : R) (n : ℕ) (s : R) : (powRun b n s).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [powRun, ih]

theorem getElem_powRun {R : Type} [Monoid R] (b : R) (n : ℕ) (s : R) (i : ℕ)
    (hi : i < (powRun b n s).length) : (powRun b n s)[i] = s * b ^ i := by
  induction n generalizing s i with
  | zero => simp [powRun] at hi
  | succ n ih =>
    cases i with
    | zero => simp [powRun]
    | succ i =>
      simp only [powRun, List.getElem_cons_succ]
      rw [ih (s * b) i (by simpa [powRun] using hi), pow_succ', mul_assoc]

/-- The nibble shares from the base `b`: sixteen powers of `b`, then of `b^16`, … -/
def nibRuns {R : Type} [Monoid R] (b : R) : ℕ → List R
  | 0 => []
  | j + 1 => powRun b 16 1 ++ nibRuns (b ^ 16) j

theorem length_nibRuns {R : Type} [Monoid R] (b : R) (j : ℕ) : (nibRuns b j).length = 16 * j := by
  induction j generalizing b with
  | zero => rfl
  | succ j ih => simp [nibRuns, ih, length_powRun]; omega

theorem getElem_nibRuns {R : Type} [Monoid R] (b : R) (J j u : ℕ) (hj : j < J) (hu : u < 16)
    (h : 16 * j + u < (nibRuns b J).length) : (nibRuns b J)[16 * j + u] = b ^ (u * 16 ^ j) := by
  induction J generalizing b j with
  | zero => omega
  | succ J ih =>
    simp only [nibRuns]
    cases j with
    | zero =>
      rw [List.getElem_append_left (by rw [length_powRun]; omega)]
      simp [getElem_powRun]
    | succ j =>
      rw [List.getElem_append_right (by rw [length_powRun]; omega)]
      simp only [length_powRun]
      have e : 16 * (j + 1) + u - 16 = 16 * j + u := by omega
      simp only [e]
      rw [ih (b ^ 16) j (by omega) (by rw [length_nibRuns] at h ⊢; omega), ← pow_mul, pow_succ]
      congr 1
      ring

/-! ## The table's words -/

private theorem sideGroupStart_eq : sideGroupStart = Data.arr_SIDE_GROUP_START.map (·.1) := by native_decide

/-- A bus block group's side (`SIDE_GROUP_START`, `[0, 9, 18, 24]`). -/
def groupSide (gi : ℕ) : ℕ := if gi < 9 then 0 else if gi < 18 then 1 else 2

/-- The table's honest words in `K`, by offset, computed as the source does. -/
def etListK : List K :=
  squares 34 g ++ nibRuns g 9 ++ powRun (g ^ rankStride) 34 1 ++
    (List.range 24).map fun gi ↦ K.ofBits (groupSide gi)

/-! The same runs on words in `ℕ`, products by `mulN`, which the kernel evaluates natively. -/

/-- `squares` on words. -/
private def squaresN : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, x => x :: squaresN n (mulN x x)

private theorem squaresN_map (n x : ℕ) : (squaresN n x).map K.ofBits = squares n (K.ofBits x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [squaresN, squares, ih, ofBits_mulN]

/-- `powRun` on words. -/
private def powRunN (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, s => s :: powRunN b n (mulN s b)

private theorem powRunN_map (b n s : ℕ) :
    (powRunN b n s).map K.ofBits = powRun (K.ofBits b) n (K.ofBits s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [powRunN, powRun, ih, ofBits_mulN]

/-- The square of a word. -/
private def sqN (x : ℕ) : ℕ := mulN x x

/-- `b ^ 16` on words, by four squarings. -/
private def pow16N (b : ℕ) : ℕ := sqN (sqN (sqN (sqN b)))

private theorem ofBits_pow16N (b : ℕ) : K.ofBits (pow16N b) = K.ofBits b ^ 16 := by
  simp only [pow16N, sqN, ofBits_mulN]
  ring

/-- `nibRuns` on words. -/
private def nibRunsN : ℕ → ℕ → List ℕ
  | _, 0 => []
  | b, j + 1 => powRunN b 16 1 ++ nibRunsN (pow16N b) j

private theorem nibRunsN_map (b j : ℕ) : (nibRunsN b j).map K.ofBits = nibRuns (K.ofBits b) j := by
  induction j generalizing b with
  | zero => rfl
  | succ j ih =>
    simp only [nibRunsN, nibRuns, List.map_append, powRunN_map, ih, ofBits_pow16N, K.ofBits_one]

/-- The table's honest words on words in `ℕ`. -/
private def etListN : List ℕ :=
  squaresN 34 2 ++ nibRunsN 2 9 ++ powRunN (Pow.gpowM rankStride) 34 1 ++ (List.range 24).map groupSide

private theorem etListK_eq : etListK = etListN.map K.ofBits := by
  have hp : K.ofBits (Pow.gpowM rankStride) = g ^ rankStride := Pow.ofBits_gpowM (by native_decide)
  rw [etListN, List.map_append, List.map_append, List.map_append, squaresN_map, nibRunsN_map,
    powRunN_map, hp, K.ofBits_one, List.map_map]
  rfl

/-- The table's words, by offset, as the compiler folds them. -/
def etWordsN : List ℕ := [
  2, 4, 0x10, 0x100, 0x10000, 0x100000000, 0x1b, 0x145, 0x11011, 0x101000101, 0x100000001001a, 0x1a00000144, 0x10dbc,
  0x100514550, 0x11011011111b, 0x10001011a1a015e, 0x15f0144001a114f, 0x1aad43011ba1e5, 0x11cefef6be466,
  0x5455145e48670f13, 0xbaf1bebe1ae4ad02, 0xb0ef530df44bb042, 0xe2170b43ee771735, 0x48380fd207a3b527,
  0xb6d535c542116f62, 0xa6df6baa62f965f5, 0xb9df3947cea0ffe7, 0xe1882807248fe588, 0x180d86953ed141c6,
  0x1894566cd1db8abf, 0x4cc78bf4ea999e25, 0xe333308087e402ba, 0x5c62236777028505, 0xb964dc682c67ddcd, 1, 2, 4, 8,
  0x10, 0x20, 0x40, 0x80, 0x100, 0x200, 0x400, 0x800, 0x1000, 0x2000, 0x4000, 0x8000, 1, 0x10000, 0x100000000,
  0x1000000000000, 0x1b, 0x1b0000, 0x1b00000000, 0x1b000000000000, 0x145, 0x1450000, 0x14500000000,
  0x145000000000000, 0x1db7, 0x1db70000, 0x1db700000000, 0x1db7000000000000, 1, 0x11011, 0x101000101,
  0x1110110110111, 0x100000001001a, 0x10110001100aa1a1, 0x100011a1b1a011a, 0x100baa100bb1aa0a, 0x1a00000144,
  0x1ba1ba01505504, 0x1a001b5f4401441a, 0xa0eb1eea544fee41, 0x15e0144001a1ce8, 0xf5ee551fbc9d4f5d,
  0x1b4543b0eee81b44, 0xb89a98b89a98b894, 1, 0x10dbc, 0x100514550, 0x10deeff7bf8c0, 0x11011011111b,
  0x11d7617607b1dce4, 0x5555155e522c4b1c, 0x1631292a1c9f84e3, 0x10001011a1a015e, 0xbd0cab0bf4085307,
  0x1b092fc78d4a92cc, 0xaa644ef5214e1933, 0xbbaeaefb0aefad57, 0xe43e44f979305954, 0x1b8c364e2acb3ea9,
  0x561ccc67eda76752, 1, 0x15f0144001a114f, 0x1aad43011ba1e5, 0xe34916e80106e21d, 0x11cefef6be466,
  0xab943b855d3d776b, 0x1c77b6cf4edf1bd0, 0x46923ddea5ce4e34, 0x5455145e48670f13, 0xfb7d34d8e2b804bb,
  0xbbe0dfe164a4d5b4, 0x431d528b1f73a8a2, 0xc259794b79e2607, 0x5945c54c76a8d132, 0xf5cb8b3860386917,
  0xb345180ffd7a5551, 1, 0xbaf1bebe1ae4ad02, 0xb0ef530df44bb042, 0xe1398cba3a3345d1, 0xe2170b43ee771735,
  0xef974077ab2e410a, 0x195f74d8d767e0ec, 0xe7a9ce1b1009ddf5, 0x48380fd207a3b527, 0x1c041e035dbcddcb,
  0x5f44de92a000c6c2, 0x46349d7a0998e7db, 0x4ccfb81392b73990, 0xb8cfaede33ecc098, 0x1cc1aa9d264d48e7,
  0xb8c0690563b0c7a0, 1, 0xb6d535c542116f62, 0xa6df6baa62f965f5, 0x43cd877666280ea1, 0xb9df3947cea0ffe7,
  0x4914ca4044188719, 0xa464732dc19282c6, 0xec96d1ac82c47367, 0xe1882807248fe588, 0xfc1a74c733a2f5ce,
  0xa6cb1bf736b8b15a, 0x14653a240571ca31, 0xfdb09cb587733b25, 0x46c5665415338185, 0x5b728acb7e18bf24,
  0x1257c0c0b80081b1, 1, 0x180d86953ed141c6, 0x1894566cd1db8abf, 0xe140c4c3e9685529, 0x4cc78bf4ea999e25,
  0xa4a5d5d6667950d6, 0x485ba44760a67477, 0x130c212db28e3452, 0xe333308087e402ba, 0x47a0b59555acba5e,
  0xb9a2b8ed7bac3b92, 0x17cd2ccc4fbbeca4, 0xa2c1e9a5b8a1a4c9, 0xb4812ccc0001799e, 0x5e734724690b7a6f,
  0x4b4f8209fddb26fb, 1, 0x5c62236777028505, 0xb964dc682c67ddcd, 0xb8f3ae623e1592a, 0xb58ac9a23d208acb,
  0x1a83edcac97c2423, 0x2b4930660ea1998, 0x12bc2b081f75d26c, 0xb3fcc2ab3699fc73, 0x1f0ccd02e5018031,
  0x4debd5201f7c72a9, 0xfebd6e55fb0a04b, 0x146ae2f2da36409c, 0xf4cfd90774d917b7, 0x1a3fa5613bb31290,
  0xa7c23c08867ab11f, 1, 0x880880000, 0x40004040000006c0, 0x2200355635635636, 0xb0000001b015e01b, 0x58707af7a28a80af,
  0x697d140567beafc8, 0x2cb2cb2f16f16f35, 0xf200011154000104, 0x8a20a8eb6dbee836, 0xe9c5874581ab4289,
  0x55636db4e13002bb, 0xcecf853f5ee551f0, 0xee0da2a1d8777405, 0x6a62e26a62e26e16, 0x21b780000000, 0x167c0000001a1b4a,
  0xddda27fdda2720, 0xd2fd2952fe871ff9, 0x6893c7d0980297ed, 0x5add35e8d1c2f1ab, 0xbdd89addb3ed245b,
  0xfeabd976db69f3ee, 0xc620097d0240cec9, 0x664f2310d0aa2546, 0x7deae8fd971e8c7a, 0x4a5c1278b97aac4b,
  0x38f142cc9e337bb0, 0xcea9886f0839dba3, 0xb12e6db10e45b101, 0x400000006c1db6c7, 0x56d6035836ee002d, 0x1addc13401451044,
  0x992aa2a8a80869bc, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]

theorem length_etWordsN : etWordsN.length = 236 := by native_decide

/-- **The folded words are the honest values**, decided by the kernel. -/
theorem etWordsN_eq : etWordsN.map K.ofBits = etListK := by
  rw [etListK_eq, show etWordsN = etListN by native_decide]

theorem length_etListK : etListK.length = 236 := by rw [← etWordsN_eq, List.length_map]; rfl

/-- The honest words of the table, in `E`. -/
def expTableWords : List E := etWordsN.map eOfNat

theorem expTableWords_getD (o : ℕ) (ho : o < 236) :
    expTableWords.getD o 0 = ofK (etListK[o]'(by rw [length_etListK]; exact ho)) := by
  have h1 : o < etWordsN.length := by rw [length_etWordsN]; exact ho
  have h2 := congrArg (fun l : List K ↦ l[o]?) etWordsN_eq
  simp only [List.getElem?_map, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem (show o < etListK.length by rw [length_etListK]; exact ho),
    Option.map_some, Option.some.injEq] at h2
  rw [expTableWords, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h1,
    Option.map_some, Option.getD_some, eOfNat, h2]

theorem getElem_idx {α : Type} {l : List α} {i j : ℕ} (h : i = j) (hi : i < l.length) :
    l[i] = l[j]'(h ▸ hi) := by
  subst h; rfl

theorem length_etA : (squares 34 g ++ nibRuns g 9).length = 178 := by
  simp [length_squares, length_nibRuns]

theorem length_etB :
    (squares 34 g ++ nibRuns g 9 ++ powRun (g ^ rankStride) 34 1).length = 212 := by
  simp [length_squares, length_nibRuns, length_powRun]

theorem etListK_sq (j : ℕ) (hj : j < 34) : etListK[j]'(by rw [length_etListK]; omega) =
    g ^ 2 ^ j := by
  simp only [etListK]
  rw [List.getElem_append_left (by rw [length_etB]; omega),
    List.getElem_append_left (by rw [length_etA]; omega),
    List.getElem_append_left (by rw [length_squares]; omega), getElem_squares]

theorem etListK_nib (j u : ℕ) (hj : j < 9) (hu : u < 16) :
    etListK[34 + 16 * j + u]'(by rw [length_etListK]; omega) = g ^ (u * 16 ^ j) := by
  simp only [etListK]
  rw [List.getElem_append_left (by rw [length_etB]; omega),
    List.getElem_append_left (by rw [length_etA]; omega),
    List.getElem_append_right (by rw [length_squares]; omega),
    getElem_idx (show 34 + 16 * j + u - (squares 34 g).length = 16 * j + u by
      rw [length_squares]; omega)]
  exact getElem_nibRuns g _ j u hj hu _

theorem etListK_rank (k : ℕ) (hk : k < 34) :
    etListK[178 + k]'(by rw [length_etListK]; omega) = g ^ (k * rankStride) := by
  simp only [etListK]
  rw [List.getElem_append_left (by rw [length_etB]; omega),
    List.getElem_append_right (by rw [length_etA]; omega),
    getElem_idx (show 178 + k - (squares 34 g ++ nibRuns g 9).length = k by
      rw [length_etA]; omega),
    getElem_powRun _ _ _ _ (by rw [length_powRun]; omega), one_mul, ← pow_mul, Nat.mul_comm]

theorem etListK_side (gi : ℕ) (hg : gi < 24) :
    etListK[212 + gi]'(by rw [length_etListK]; omega) = K.ofBits (groupSide gi) := by
  simp only [etListK]
  rw [List.getElem_append_right (by rw [length_etB]; omega),
    getElem_idx (show 212 + gi -
      (squares 34 g ++ nibRuns g 9 ++ powRun (g ^ rankStride) 34 1).length = gi by
        rw [length_etB]; omega), List.getElem_map, List.getElem_range]

/-- **The exponent table is its `236` words.** -/
theorem expTables_iff_words (rd : Reader) (q : E) :
    ExpTables rd q ↔ ∀ o < 236, LoadHolds rd q o (expTableWords.getD o 0) := by
  simp only [ExpTables, sizeBits, selTabNibbles, rankKeysAt, rankStride, sideTabAt, nGkrSides]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ o ho
    rw [expTableWords_getD o ho]
    by_cases a : o < 34
    · rw [etListK_sq o a, ofK_pow, ← gen_eq_ofK]; exact h1 o a
    by_cases b : o < 178
    · obtain ⟨j, u, hj, hu, rfl⟩ : ∃ j u, j < 9 ∧ u < 16 ∧ o = 34 + 16 * j + u :=
        ⟨(o - 34) / 16, (o - 34) % 16, by omega, by omega, by omega⟩
      rw [etListK_nib j u hj hu, ofK_pow, ← gen_eq_ofK]; exact h2 j hj u hu
    by_cases c : o < 212
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 34 ∧ o = 178 + k := ⟨o - 178, by omega, by omega⟩
      rw [etListK_rank k hk, ofK_pow, ← gen_eq_ofK]; exact h3 k hk
    · obtain ⟨gi, hg, rfl⟩ : ∃ gi, gi < 24 ∧ o = 212 + gi := ⟨o - 212, by omega, by omega⟩
      rw [etListK_side gi hg, ← eOfNat]
      unfold groupSide
      split_ifs with s0 s1
      · exact h4 0 (by native_decide) gi (by simp [sideGroupStart]) (by simp [sideGroupStart]; omega)
      · exact h4 1 (by native_decide) gi (by simp [sideGroupStart]; omega) (by simp [sideGroupStart]; omega)
      · exact h4 2 (by native_decide) gi (by simp [sideGroupStart]; omega) (by simp [sideGroupStart]; omega)
  · intro h
    refine ⟨fun j hj ↦ ?_, fun j hj u hu ↦ ?_, fun k hk ↦ ?_, fun s hs gi h1 h2 ↦ ?_⟩
    · have := h j (by omega)
      rwa [expTableWords_getD j (by omega), etListK_sq j hj, ofK_pow, ← gen_eq_ofK] at this
    · have := h (34 + 16 * j + u) (by omega)
      rwa [expTableWords_getD _ (by omega), etListK_nib j u hj hu, ofK_pow, ← gen_eq_ofK] at this
    · have := h (178 + k) (by omega)
      rwa [expTableWords_getD _ (by omega), etListK_rank k hk, ofK_pow, ← gen_eq_ofK] at this
    · have hg : gi < 24 := by
        interval_cases s <;> simp [sideGroupStart] at h2 <;> omega
      have := h (212 + gi) (by omega)
      rw [expTableWords_getD _ (by omega), etListK_side gi hg, ← eOfNat] at this
      convert this using 2
      unfold groupSide
      interval_cases s <;> simp [sideGroupStart] at h1 h2 <;> split_ifs <;> omega

/-! ## The split tables -/

/-- The small powers of `g` as words: `g^k` is the bit `k` below `64`, and `g^64` is `27`. -/
private theorem gpowM_small : ∀ k < 65, Pow.gpowM k = if k < 64 then 2 ^ k else 27 := by
  native_decide

theorem eOfNat_two_pow {k : ℕ} (hk : k < 64) : eOfNat (2 ^ k) = gen ^ k := by
  have h : Pow.gpowM k = 2 ^ k := (gpowM_small k (by omega)).trans (ite_pos' hk)
  rw [← h, eOfNat, Pow.ofBits_gpowM (lt_trans hk (by native_decide)), ← gen_pow_eq_ofK]

theorem eOfNat_gen_pow_64 : eOfNat 27 = gen ^ 64 := by
  have h : Pow.gpowM 64 = 27 := (gpowM_small 64 (by native_decide)).trans (ite_neg' (Nat.lt_irrefl 64))
  rw [← h, eOfNat, Pow.ofBits_gpowM (by native_decide), ← gen_pow_eq_ofK]

/-- The split section's word `m` past its start, folded: bit `m / 64 % 6` of the window `m % 64`,
in the first table below `384`, in the second from there. -/
def splitN (m : ℕ) : ℕ :=
  if m % 64 / 2 ^ (m / 64 % 6) % 2 = 0 then
    (if m < 384 then 2 ^ (m % 64 / 2 ^ (m / 64 % 6 + 1)) else 27)
  else (if m < 384 then 0 else 2 ^ (m % 64 / 2 ^ (m / 64 % 6 + 1)))

theorem eOfNat_splitN_lo {b n : ℕ} (hb : b < 6) (hn : n < 64) :
    eOfNat (splitN (64 * b + n)) = splitLo b n := by
  have e1 : (64 * b + n) / 64 % 6 = b := by omega
  have e2 : (64 * b + n) % 64 = n := by omega
  have hk : n / 2 ^ (b + 1) < 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hn
  have hm : 64 * b + n < 384 := by omega
  rw [splitN, splitLo, e1, e2, ite_pos' hm, ite_pos' hm]
  by_cases h : n / 2 ^ b % 2 = 0
  · rw [ite_pos' h, ite_pos' h, eOfNat_two_pow hk]
  · rw [ite_neg' h, ite_neg' h, eOfNat_zero]

theorem eOfNat_splitN_hi {b n : ℕ} (hb : b < 6) (hn : n < 64) :
    eOfNat (splitN (384 + (64 * b + n))) = splitHi b n := by
  have e1 : (384 + (64 * b + n)) / 64 % 6 = b := by omega
  have e2 : (384 + (64 * b + n)) % 64 = n := by omega
  have hk : n / 2 ^ (b + 1) < 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hn
  have hm : ¬384 + (64 * b + n) < 384 := by omega
  rw [splitN, splitHi, e1, e2, ite_neg' hm, ite_neg' hm]
  by_cases h : n / 2 ^ b % 2 = 0
  · rw [ite_pos' h, ite_pos' h, eOfNat_gen_pow_64]
  · rw [ite_neg' h, ite_neg' h, eOfNat_two_pow hk]

/-- The table's split section, read through `tabs = q·g^236`, is `SplitTabs`. -/
theorem splitTabs_of_expSplitTab {rd : Reader} {q : E} (h : ExpSplitTab rd q) :
    SplitTabs rd (q * gen ^ winTabAt) := fun b hb n hn ↦
  ⟨(loadHolds_mul_gen_pow rd q winTabAt _ _).mpr
      (by simpa only [Nat.add_assoc] using (h b hb n hn).1),
    (loadHolds_mul_gen_pow rd q winTabAt _ _).mpr
      (by simpa only [Nat.add_assoc] using (h b hb n hn).2)⟩

/-! ## The whole table -/

/-- The table's honest word at offset `o`: `expTableWords` below `236`, then window `o - 236`,
then the split tables' words. -/
def expTabWord (o : ℕ) : E :=
  if o < 236 then expTableWords.getD o 0
  else if o < 2284 then eOfNat (o - 236) else eOfNat (splitN (o - 2284))

/-- **The table's size**: its `236` words, the bit windows and the two split tables
(`WIN_TAB_AT + SPLIT_TAB + 2 * SPLIT_TAB_LEN`), what `main`'s proofs restate as
`lit% B1.expTabN`. -/
def expTabN : ℕ := guest_const% WIN_TAB_AT + guest_const% SPLIT_TAB + 2 * guest_const% SPLIT_TAB_LEN

/-- The whole table's `expTabN` honest words. -/
def expTabAllWords : List E := (List.range lit% expTabN).map expTabWord

theorem length_expTabAllWords : expTabAllWords.length = lit% expTabN := by simp [expTabAllWords]

theorem expTabAllWords_getD (o : ℕ) :
    expTabAllWords.getD o 0 = if o < lit% expTabN then expTabWord o else 0 := by
  by_cases h : o < lit% expTabN <;> simp [expTabAllWords, h]

/-- **The exponent table, its bit windows and its split tables are its `expTabN` words.** -/
theorem expTabAll_iff (rd : Reader) (q : E) :
    ExpTables rd q ∧ ExpWinTab rd q ∧ ExpSplitTab rd q ↔
      ∀ o < lit% expTabN, LoadHolds rd q o (expTabWord o) := by
  rw [expTables_iff_words]
  have eLo : ∀ b n, winTabAt + splitTab + 64 * b + n = 2284 + (64 * b + n) := fun b n ↦ by
    simp only [winTabAt, splitTab]; omega
  have eHi : ∀ b n, winTabAt + splitTab + splitTabLen + 64 * b + n = 2284 + (384 + (64 * b + n)) :=
    fun b n ↦ by simp only [winTabAt, splitTab, splitTabLen]; omega
  constructor
  · rintro ⟨h1, h2, h3⟩ o ho
    by_cases a : o < 236
    · rw [expTabWord, ite_pos' a]; exact h1 o a
    by_cases c : o < 2284
    · rw [expTabWord, ite_neg' a, ite_pos' c]
      have := h2 (o - 236) (by simp only [winTabBits]; omega)
      rwa [winTabAt, Nat.add_sub_cancel' (by omega)] at this
    rw [expTabWord, ite_neg' a, ite_neg' c]
    by_cases d : o < 2668
    · obtain ⟨b, n, hb, hn, rfl⟩ : ∃ b n, b < 6 ∧ n < 64 ∧ o = 2284 + (64 * b + n) :=
        ⟨(o - 2284) / 64, (o - 2284) % 64, by omega, by omega, by omega⟩
      rw [Nat.add_sub_cancel_left, eOfNat_splitN_lo hb hn, ← eLo]
      exact (h3 b hb n hn).1
    · obtain ⟨b, n, hb, hn, rfl⟩ : ∃ b n, b < 6 ∧ n < 64 ∧ o = 2284 + (384 + (64 * b + n)) :=
        ⟨(o - 2668) / 64, (o - 2668) % 64, by omega, by omega, by omega⟩
      rw [Nat.add_sub_cancel_left, eOfNat_splitN_hi hb hn, ← eHi]
      exact (h3 b hb n hn).2
  · intro h
    refine ⟨fun o ho ↦ ?_, fun n hn ↦ ?_, fun b hb n hn ↦ ⟨?_, ?_⟩⟩
    · have := h o (by omega); rwa [expTabWord, ite_pos' ho] at this
    · simp only [winTabBits] at hn
      have := h (236 + n) (by omega)
      rwa [expTabWord, ite_neg' (show ¬236 + n < 236 by omega),
        ite_pos' (show 236 + n < 2284 by omega), Nat.add_sub_cancel_left] at this
    · have := h (2284 + (64 * b + n)) (by omega)
      rwa [expTabWord, ite_neg' (show ¬2284 + (64 * b + n) < 236 by omega),
        ite_neg' (show ¬2284 + (64 * b + n) < 2284 by omega), Nat.add_sub_cancel_left,
        eOfNat_splitN_lo hb hn, ← eLo] at this
    · have := h (2284 + (384 + (64 * b + n))) (by omega)
      rwa [expTabWord, ite_neg' (show ¬2284 + (384 + (64 * b + n)) < 236 by omega),
        ite_neg' (show ¬2284 + (384 + (64 * b + n)) < 2284 by omega), Nat.add_sub_cancel_left,
        eOfNat_splitN_hi hb hn, ← eHi] at this

/-! ## The function -/

/-- Body position `t`'s offset: the squares, then the rank keys and sides, then the shares, then
the windows, then the split tables, a word of the first then a word of the second. -/
def etOff (t : ℕ) : ℕ :=
  if t < 34 then t else if t < 92 then t + 144 else if t < 236 then t - 58
  else if t < 2284 then t else 2284 + ((t - 2284) / 2 + (t - 2284) % 2 * 384)

/-- The word body position `t` writes, folded. -/
def etWord (t : ℕ) : ℕ :=
  if t < 236 then Bridge.getR etWordsN (etOff t) 0
  else if t < 2284 then t - 236 else splitN ((t - 2284) / 2 + (t - 2284) % 2 * 384)

/-- `g_squares[g^o] = w`, folded: the word at offset `etOff t`. -/
def etBlk (t : ℕ) : List Stmt :=
  [.atom (.const (.n (t + 1)) (word (etWord t) 0)), .atom (.load (.n (t + 1)) (.n (val% «exponent_tables» "g_squares")) (etOff t))]

/-- The expansion of `exponent_tables`. -/
def etBody : List Stmt :=
  [.atom (.hint (.alloc (.n (val% «exponent_tables» "g_squares")) lit% expTabN))] ⧺ ((List.range lit% expTabN).map etBlk).flatten ⧺
  [.atom (.copy (.n (val% «exponent_tables» "s9#0")) (.n (val% «exponent_tables» "g_squares"))), .ret [.n (val% «exponent_tables» "s9#0")]]

theorem exponent_tables_body : Fn.body fn% «exponent_tables» = etBody := by
  kernel_rfl

theorem find_exponent_tables : coreProgram.find? fn_idx% «exponent_tables» = some fn% «exponent_tables» :=
  coreProgram_find?_at (j := idx% «exponent_tables») rfl

theorem etOff_lt {t : ℕ} (ht : t < lit% expTabN) : etOff t < lit% expTabN := by
  simp only [etOff]; split_ifs <;> omega

/-- The word body position `t` writes is the honest word at its offset. -/
theorem word_etWord (t : ℕ) : word (etWord t) 0 = expTabWord (etOff t) := by
  rw [word_eOfNat, etWord, Bridge.getR_eq, expTabWord]
  by_cases a : t < 236
  · have e : etOff t < 236 := by simp only [etOff]; split_ifs <;> omega
    rw [ite_pos' a, ite_pos' e, expTableWords, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_map]
    cases etWordsN[etOff t]? <;> simp [eOfNat_zero]
  · by_cases c : t < 2284
    · have e : etOff t = t := by simp only [etOff]; split_ifs <;> omega
      rw [ite_neg' a, ite_pos' c, e, ite_neg' a, ite_pos' c]
    · have e : etOff t = 2284 + ((t - 2284) / 2 + (t - 2284) % 2 * 384) := by
        simp only [etOff]; split_ifs <;> omega
      have h1 : ¬etOff t < 236 := by rw [e]; omega
      have h2 : ¬etOff t < 2284 := by rw [e]; omega
      rw [ite_neg' a, ite_neg' c, ite_neg' h1, ite_neg' h2, e, Nat.add_sub_cancel_left]

/-- The offsets the body writes are every offset below `expTabN`, once. -/
theorem etOff_iff (rd : Reader) (q : E) :
    (∀ t < lit% expTabN, LoadHolds rd q (etOff t) (expTabWord (etOff t))) ↔
      ∀ o < lit% expTabN, LoadHolds rd q o (expTabWord o) := by
  constructor
  · intro h o ho
    obtain ⟨t, ht, rfl⟩ : ∃ t < lit% expTabN, etOff t = o := by
      by_cases a : o < 34
      · exact ⟨o, by omega, by simp [etOff, a]⟩
      by_cases b : o < 178
      · exact ⟨o + 58, by omega, by simp only [etOff]; split_ifs <;> omega⟩
      by_cases c : o < 236
      · exact ⟨o - 144, by omega, by simp only [etOff]; split_ifs <;> omega⟩
      by_cases d : o < 2284
      · exact ⟨o, ho, by simp only [etOff]; split_ifs <;> omega⟩
      by_cases e : o < 2668
      · exact ⟨2284 + 2 * (o - 2284), by omega, by simp only [etOff]; split_ifs <;> omega⟩
      · exact ⟨2284 + 2 * (o - 2668) + 1, by omega, by simp only [etOff]; split_ifs <;> omega⟩
    exact h t ht
  · intro h t ht
    exact h _ (etOff_lt ht)

/-- **`exponent_tables`' core IR is its meaning.** -/
theorem exponent_tables_holds : exponent_tables_Spec := by
  intro rd args rets
  rw [rel_iff_sem find_exponent_tables, exponent_tables_body,
      show Fn.params fn% «exponent_tables» = [] from rfl, etBody]
  simp only [holdsList_append, Stmt.HoldsList]
  simp only [holdsList_range_flatten lit% expTabN etBlk (fun _ => rfl), etBlk]
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil, true_and,
    and_true]
  simp only [word_etWord]
  constructor
  · rintro ⟨σ, hp, ht, hcopy, hret⟩
    subst hp hret
    rw [hcopy]
    exact (expTabAll_iff rd _).2 ((etOff_iff rd _).1 fun t h ↦ by
      obtain ⟨c, l⟩ := ht t h
      rwa [c] at l)
  · intro hm
    obtain ⟨rfl, q, rfl, ht⟩ :
        args = [] ∧ ∃ q, rets = [q] ∧ ExpTables rd q ∧ ExpWinTab rd q ∧ ExpSplitTab rd q := by
      match args, rets, hm with
      | [], [q], h => exact ⟨rfl, q, rfl, h⟩
    have hl := (etOff_iff rd q).2 ((expTabAll_iff rd q).1 ht)
    refine ⟨setl (setv (setl (Val.ofArgs []) 0 [q]) 1 lit% expTabN fun t ↦ expTabWord (etOff t))
      (val% «exponent_tables» "s9#0") [q], rfl, fun t ht ↦ ?_, ?_, ?_⟩
    all_goals b1_look
    · exact ⟨by rw [Nat.add_sub_cancel], hl t ht⟩

end
end LeanVM.Guest.B1
