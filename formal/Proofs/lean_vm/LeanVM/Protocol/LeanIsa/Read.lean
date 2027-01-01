/-
  LeanVM.Protocol.LeanIsa.Read

  Reading the leanISA stack: a committed column's cells at its block's offset, an output word's as
  the permutation of the input lanes, a run word's as a word of the input slots and `F`, the other
  `KECCAK` input words' as their whole slots of `QKECCAK`.
-/

module

public import LeanVM.Protocol.LeanIsa
import LeanVM.Facts.LayoutNumbers

/-!
# Reading the leanISA stack

The leanISA instance reads every column off the one stack `q`. Cell `x` of a committed column `c`
is the stack's cell `x + offset`, at the offset of `c`'s block (`column_committed`). The virtual
columns are derived: cell `x` of output word `w` is word `w` of the second segment of the middle
state committed at step `x` (`column_outCol`), of Keccak-f[1600] of the state the region's slots
`0 … 24` hold there with the Keccak predicate; run word `v` at `x` is word `v` of the state of
slots `0 … 24` and `F` at `x` (`column_inwCol`); cell `x` of another virtual column, an input lane
or a column of the head, is word `x` of its slot of the Keccak region (`column_wholeSlot`).
-/

namespace LeanVM.Protocol.LeanIsa

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization CompPoly CMlPolynomialEval
open LeanVM.Protocol.Verifier (keccakOutputWords keccakRunWords keccakIn keccakHeadAt)

@[expose] public section

variable (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s))

/-- Only the virtual columns are derived. -/
theorem derived_eq_none {c : Col} (h : ¬ IsVirtual c) : derived prog s c = none := by
  simp [derived, h]

/-- A column that is not virtual is read off the stack through the layout. -/
theorem column_of_not_isVirtual {c : Col} (h : ¬ IsVirtual c) :
    (leanIsaInstance prog s).column q c = (leanIsaInstance prog s).layout.read q c := by
  unfold M3Instance.column
  rw [show (leanIsaInstance prog s).derived c = none from derived_eq_none prog s h]
  rfl

/-- A column that is not virtual is read off the stack: its cell is the stack's cell at the
lifted cube point. -/
private theorem column_get (c : Col) (h : ¬ IsVirtual c) (x : Fin (2 ^ kappa prog s c)) :
    ((leanIsaInstance prog s).column q c).values.get x =
      q.values.get (boolIndex ((layout prog s).extend c (boolVec x))) := by
  unfold M3Instance.column
  rw [show (leanIsaInstance prog s).derived c = none from derived_eq_none prog s h]
  simp only [Option.elim, Layout.read, Layout.readWith]
  exact Vector.get_ofFn _ _

/-- The pieces of the layout, before the renaming. -/
private abbrev pieces :
    Layout (leanIsaμ prog s) (Fin (blocks prog s).n ⊕ Fin 64)
      (Sum.elim (blocks prog s).size fun _ ↦ s.τ 5) :=
  ((blocks prog s).layout (blocks_fits prog s)).piecewise
    ((blocks prog s).sliceLayout (blocks_fits prog s) (keccakBlock prog s) 6
      (fun l : Fin 64 ↦ (⟨l, by omega⟩ : Fin (2 ^ 6)))
      (κ := fun _ ↦ s.τ 5) fun _ ↦ size_keccakBlock prog s)

/-- Through a route to a block, a cell is the stack's cell at the block's offset. -/
private theorem get_inl (c : Col) (x : Fin (2 ^ kappa prog s c))
    (b : Fin (blocks prog s).n) (hb : (blocks prog s).size b = kappa prog s c) :
    ∀ (r : Fin (blocks prog s).n ⊕ Fin 64)
      (e : Sum.elim (blocks prog s).size (fun _ ↦ s.τ 5) r = kappa prog s c), r = .inl b →
      q.values.get (boolIndex ((pieces prog s).extend r (Vector.cast e.symm (boolVec x)))) =
        q.values[x.val + (blocks prog s).offset b]'(by
          have := (blocks prog s).offset_add_pow_le_total b
          have := blocks_fits prog s
          have h1 := x.isLt
          have h2 : 2 ^ kappa prog s c = 2 ^ (blocks prog s).size b := by rw [hb]
          omega) := by
  rintro r e rfl
  simp only [pieces, Layout.piecewise, boolVec_cast]
  exact (blocks prog s).get_extendPoint (blocks_fits prog s) q b (Fin.cast (by rw [hb]) x)

/-- Cell `x` of a committed column is the stack's cell `x` past its block's offset. -/
theorem column_committed (c : Col) (h : ¬ IsVirtual c) (x : Fin (2 ^ kappa prog s c)) :
    ((leanIsaInstance prog s).column q c).values.get x =
      q.values[x.val + (blocks prog s).offset (blockOf c h)]'(by
        have := (blocks prog s).offset_add_pow_le_total (blockOf c h)
        have := blocks_fits prog s
        have h1 := x.isLt
        have h2 : 2 ^ kappa prog s c = 2 ^ (blocks prog s).size (blockOf c h) := by
          rw [size_blockOf]
        omega) := by
  refine (column_get prog s q c h x).trans ?_
  exact get_inl prog s q c x (blockOf c h) (size_blockOf prog s c h) (route prog s c)
    (route_kappa prog s c) (by simp [route, h])

/-- Word `x` of slot `slot < 64` is a cell of `QKECCAK`. -/
theorem slot_lt {n : ℕ} (x : Fin (2 ^ n)) (slot : ℕ) (hslot : slot < 64) :
    x.val + 2 ^ n * slot < 2 ^ (n + 6) :=
  (cubeIndex (k := n) (m := 6) x ⟨slot, hslot⟩).isLt

/-- Word `x` of slot `slot < 64` of the Keccak region is cell `x + slot · 2 ^ τ` of `QKECCAK`. -/
theorem word_eq_column (slot : ℕ) (hslot : slot < 64) (x : Fin (2 ^ s.τ 5)) :
    (keccakRegion prog s).word
        ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s) q) slot x =
      ((leanIsaInstance prog s).column q keccakCol).values.get
        ⟨x.val + 2 ^ s.τ 5 * slot, slot_lt x slot hslot⟩ := by
  have hlt : x.val + 2 ^ s.τ 5 * slot < 2 ^ (s.τ 5 + 6) := slot_lt x slot hslot
  show ((leanIsaInstance prog s).column q keccakCol).values.toArray.getD
    (x.val + 2 ^ s.τ 5 * slot) 0 = _
  rw [Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (by rw [Vector.size_toArray]; exact hlt), Option.getD_some]
  rfl

/-- Word `x` of slot `slot < 64` of the Keccak region is the stack's cell `x + slot · 2 ^ τ`
past `QKECCAK`'s offset. -/
theorem word_keccakColumn (slot : ℕ) (hslot : slot < 64) (x : Fin (2 ^ s.τ 5)) :
    (keccakRegion prog s).word
        ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s) q) slot x =
      q.values[x.val + 2 ^ s.τ 5 * slot + (blocks prog s).offset (keccakBlock prog s)]'(by
        have := (blocks prog s).offset_add_pow_le_total (keccakBlock prog s)
        have := blocks_fits prog s
        have h1 := (cubeIndex (k := s.τ 5) (m := 6) x ⟨slot, hslot⟩).isLt
        have h2 : 2 ^ (s.τ 5 + 6) = 2 ^ (blocks prog s).size (keccakBlock prog s) := by
          rw [size_keccakBlock]
        simp only [cubeIndex] at h1
        omega) := by
  have hlt : x.val + 2 ^ s.τ 5 * slot < 2 ^ (s.τ 5 + 6) := slot_lt x slot hslot
  exact (word_eq_column prog s q slot hslot x).trans
    (column_committed prog s q keccakCol not_isVirtual_keccakCol ⟨_, hlt⟩)

/-- The region's column is `QKECCAK` read off the stack. -/
theorem keccakColumn_eq :
    (leanIsaInstance prog s).keccakColumn (keccakRegion prog s) q =
      ((layout prog s).read q keccakCol : Column (s.τ 5 + 6)) := by
  unfold M3Instance.keccakColumn
  rw [column_of_not_isVirtual prog s q (c := (keccakRegion prog s).col) not_isVirtual_keccakCol]
  rfl

/-- A virtual column's cells are `derivedColumn`'s. -/
private theorem column_derived (c : Col) (h : IsVirtual c) (x : Fin (2 ^ kappa prog s c)) :
    ((leanIsaInstance prog s).column q c).values.get x =
      (derivedColumn prog s q c h).values.get x := by
  have hd : (leanIsaInstance prog s).derived c = some fun q ↦ derivedColumn prog s q c h := by
    show derived prog s c = _
    unfold derived
    rw [dite_eq_left h]
  unfold M3Instance.column
  rw [hd]
  rfl

/-- The middle state at step `x` is the region's slots `25 … 49`. -/
theorem midState_eq (x : Fin (2 ^ s.τ 5)) :
    midState prog s q x = (keccakRegion prog s).state
      ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s) q) 25 x := by
  rw [midState, keccakColumn_eq]

/-- A slot's word at step `x` is the region's. -/
theorem slotWord_eq (slot : ℕ) (x : Fin (2 ^ s.τ 5)) :
    slotWord prog s q slot x = (keccakRegion prog s).word
      ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s) q) slot x := by
  rw [slotWord, keccakColumn_eq]

/-- **The output words are the second segment of the committed middle state**: cell `x` of
output word `w` is word `w` of the last twelve rounds of Keccak-f[1600] of the state the region's
slots `25 … 49` hold at step `x`. -/
theorem column_outCol (w : Fin lit% keccakOutputWords) (x : Fin (2 ^ s.τ 5)) :
    ((leanIsaInstance prog s).column q (outCol w)).values.get x =
      outputWordK (keccakSegment 1 ((keccakRegion prog s).state
        ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s) q) 25 x)) w := by
  refine (column_derived prog s q (outCol w) ⟨rfl, by simp only [outCol]; omega⟩ x).trans ?_
  refine (Vector.get_ofFn _ _).trans ?_
  rw [ite_eq_left (show (outCol w).2.val < _ from w.isLt), outputWord, midState_eq]
  rfl

/-- **The input words are words of the region's slots**: cell `x` of a virtual column past the output
words is its windows' word over the slots at step `x`. -/
theorem column_input (c : Col) (h : IsVirtual c) (hc : lit% keccakOutputWords ≤ c.2.val)
    (x : Fin (2 ^ s.τ 5)) :
    ((leanIsaInstance prog s).column q c).values.get
        (Fin.cast (congrArg (2 ^ ·) (kappa_of_isVirtual prog s h).symm) x) =
      K.ofLane (Verifier.wordOf (Verifier.inputWordWindows (c.2.val - lit% keccakOutputWords))
        fun slot ↦ ((keccakRegion prog s).word
          ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s) q) slot x).lane) := by
  refine (column_derived prog s q c h _).trans ?_
  refine (Vector.get_ofFn _ _).trans ?_
  rw [ite_eq_right (Nat.not_lt.mpr hc), inputWord]
  simp only [slotWord_eq]
  rfl

/-- A word of windows reads only its windows' slots. -/
theorem wordOf_congr {f g : ℕ → UInt64} (ws : List Verifier.Window)
    (h : ∀ w ∈ ws, f w.slot = g w.slot) : Verifier.wordOf ws f = Verifier.wordOf ws g :=
  List.foldl_ext _ _ _ fun acc w hw ↦ by simp only [h w hw]

/-- The run words read the input lanes and the flag word's slot only. -/
private theorem inputWindows_slots : ∀ v < lit% keccakRunWords, ∀ win ∈ Verifier.inputWordWindows v,
    win.slot < 25 ∨ win.slot = Verifier.flagSlot := by
  decide +kernel

/-- **The run words are words of the input slots and `F`**: cell `x` of run word `v` is word `v` of
the state the region's slots `0 … 24` hold at step `x` and of its slot `flagSlot`. -/
theorem column_inwCol (v : Fin lit% keccakRunWords) (x : Fin (2 ^ s.τ 5)) :
    ((leanIsaInstance prog s).column q (inwCol v)).values.get x =
      runWordK ((keccakRegion prog s).state
          ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s) q) 0 x)
        ((keccakRegion prog s).word
          ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s) q) Verifier.flagSlot x) v := by
  refine (column_input prog s q (inwCol v) ⟨rfl, by simp only [inwCol]; omega⟩
    (by simp only [inwCol]; omega) x).trans ?_
  rw [runWordK_eq _ _ (show v.val < Verifier.keccakRunWords from v.isLt),
    show (inwCol v).2.val - lit% keccakOutputWords = v.val by simp only [inwCol]; omega]
  refine congrArg K.ofLane (wordOf_congr _ fun win hwin ↦ ?_)
  rcases inputWindows_slots v.val v.isLt win hwin with hl | hf
  · have hne : win.slot ≠ Verifier.flagSlot := by rw [flagSlot_eq]; omega
    simp only [hne, ↓reduceIte, KeccakRegion.state, laneState, lane_ofFn _ hl, Nat.zero_add]
  · simp only [hf, ↓reduceIte]

/-- A column of the head or an input lane is its slot whole. -/
private theorem inputWordWindows_whole : ∀ i < lit% Verifier.keccakCnt, lit% keccakIn ≤ i →
    Verifier.inputWordWindows (i - lit% keccakOutputWords) = [⟨wholeSlot i, 0, 64, 0⟩] := by
  decide +kernel

/-- **A whole-slot input word is its slot**: cell `x` of a virtual column past the run words
(`keccakIn ≤ c`) is word `x` of its slot (`wholeSlot`) of the Keccak region. -/
theorem column_wholeSlot (c : Col) (h : IsVirtual c) (hc : lit% keccakIn ≤ c.2.val)
    (x : Fin (2 ^ s.τ 5)) :
    ((leanIsaInstance prog s).column q c).values.get
        (Fin.cast (congrArg (2 ^ ·) (kappa_of_isVirtual prog s h).symm) x) =
      (keccakRegion prog s).word ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s) q)
        (wholeSlot c.2) x := by
  refine (column_input prog s q c h (by omega) x).trans ?_
  rw [inputWordWindows_whole _ h.2 hc]
  simp [Verifier.wordOf]

/-- **The input lanes are the region's input slots**: cell `x` of input lane `l` is word `x`
of slot `l` of the Keccak region. -/
theorem column_inCol (l : Fin 25) (x : Fin (2 ^ s.τ 5)) :
    ((leanIsaInstance prog s).column q (inCol l)).values.get x =
      (keccakRegion prog s).word
        ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s) q) l x := by
  have hw : wholeSlot (inCol l).2 = l := by
    have hl : lit% keccakIn + l.val < lit% keccakHeadAt := by omega
    simp only [inCol, wholeSlot, hl, ↓reduceIte]
    omega
  rw [← hw]
  exact column_wholeSlot prog s q (inCol l) ⟨rfl, by simp only [inCol]; omega⟩
    (by simp only [inCol]; omega) x

/-- **With the Keccak predicate, the output words are those of the permutation of the input
slots**: cell `x` of output word `w` is word `w` of Keccak-f[1600] of the state the region's
slots `0 … 24` hold at step `x`. -/
theorem column_outCol_of_aux (h : (leanIsaInstance prog s).aux q) (w : Fin lit% keccakOutputWords)
    (x : Fin (2 ^ s.τ 5)) :
    ((leanIsaInstance prog s).column q (outCol w)).values.get x =
      outputWordK (keccakF1600 ((keccakRegion prog s).state
        ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s) q) 0 x)) w := by
  rw [column_outCol, h (keccakRegion prog s) rfl x, keccakF_eq_segments]

end

end LeanVM.Protocol.LeanIsa
