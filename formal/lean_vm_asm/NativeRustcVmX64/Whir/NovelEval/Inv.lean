module

public import NativeRustcVmX64.Whir.NovelEval.Exec
public import NativeRustcVmX64.Whir.SubspaceAtTable.Leaf
public import NativeRustcVm.Whir.MathNovel

namespace NativeRustcVmX64.Whir.NovelEval

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVmX64.Ring NativeRustcVmX64.Program
open NativeRustcVm (Region WordAt WordsAt wordOf)

@[expose] public section

/-- The frame's base. -/
def fbOf (m0 : MachineData) : BitVec 64 := stackBelow m0 F
/-- The coefficients' count. -/
def cnt (m0 : MachineData) : Nat := (reg m0 .rdx).toNat
/-- The `What`s' count. -/
def wn (m0 : MachineData) : Nat := (reg m0 .r8).toNat
/-- The `What`s. -/
def whatOf (m0 : MachineData) : Array UInt64 := wordSlice m0 (reg m0 .rcx) (wn m0)
/-- The coefficients. -/
def csOf (m0 : MachineData) : Array EW := slice m0 (reg m0 .rsi) (reg m0 .rdx)
/-- The basis after `j` values. -/
def basisOf (m0 : MachineData) (j : Nat) : Array UInt64 := novelPre (whatOf m0) (cnt m0) j
/-- The products' count. -/
def lenOf (m0 : MachineData) : Nat := min (basisOf m0 (wn m0)).size (cnt m0)
/-- The sum after `t` products. -/
def accOf (m0 : MachineData) (t : Nat) : EW := novelAcc (csOf m0) (basisOf m0 (wn m0)) t

/-- The body's frame: no output written yet. -/
abbrev NFrame (m0 st : MachineData) : Prop := Frame m0 F novelEvalStack slots [] st


/-- Values in a template are entry arguments, the completed basis's words, or the input `What`s. -/
def vals (m0 : MachineData) (i : Nat) : BitVec 64 :=
  if i < 6 then reg m0 ((slots.getD i (0, .rax)).2) else
  if i = 6 then reg m0 .rdx else if i = 7 then reg m0 .r8 else
  if i = 8 then reg m0 .rsi else if i = 9 then reg m0 .rcx else
  if i = 10 then reg m0 .rdi else
  if i < 64 then ((basisOf m0 (wn m0)).getD (i - 32) 0).toBitVec else
    ((whatOf m0).getD (i - 64) 0).toBitVec

def whatPtr (m0 : MachineData) (j : Nat) := reg m0 .rcx + BitVec.ofNat 64 (8 * j)
def whatWin (m0 : MachineData) (j : Nat) : List (BitVec 64 × Nat) := [(whatPtr m0 j, 8)]

end

public section

theorem whatOf_size (m0 : MachineData) : (whatOf m0).size = wn m0 := by
  simp [whatOf, wordSlice, wn]

theorem csOf_size (m0 : MachineData) : (csOf m0).size = cnt m0 := by simp [csOf, slice, cnt]

theorem whatOf_getD (m0 : MachineData) {j : Nat} (hj : j < wn m0) :
    (whatOf m0).getD j 0 = NativeRustcVm.wordOf m0.dmem (reg m0 .rcx + BitVec.ofNat 64 (8 * j)) := by
  unfold whatOf wordSlice
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_eq_getElem (by simp; exact hj), Option.getD_some,
    NativeRustcVm.getElem_wordsOf]

theorem csOf_get (m0 : MachineData) {t : Nat} (ht : t < (csOf m0).size) :
    (csOf m0)[t] = NativeRustcVm.ewOf m0.dmem (reg m0 .rsi + BitVec.ofNat 64 (24 * t)) := by
  simp [csOf, slice]

theorem basis_pos (m0 : MachineData) (j : Nat) : 0 < (basisOf m0 j).size :=
  novelPre_size_pos _ _ _

/-- The basis after a value it doubles. -/
theorem basisOf_succ (m0 : MachineData) {j : Nat} (hj : j < wn m0)
    (hlt : (basisOf m0 j).size < cnt m0) :
    basisOf m0 (j + 1) = basisOf m0 j ++ (basisOf m0 j).map (kmul · ((whatOf m0).getD j 0)) := by
  have h : ¬cnt m0 ≤ (novelPre (whatOf m0) (cnt m0) j).size := by unfold basisOf at hlt; omega
  rw [basisOf, novelPre_succ _ _ (by rw [whatOf_size]; exact hj), novelStep]
  simp [h, basisOf, hj, whatOf_size]

/-- Once long enough, the basis is the final one. -/
theorem basisOf_final (m0 : MachineData) {j : Nat} (hj : j ≤ wn m0)
    (hc : cnt m0 ≤ (basisOf m0 j).size) : basisOf m0 (wn m0) = basisOf m0 j :=
  novelPre_stable (whatOf m0) hc (wn m0) hj

theorem accOf_succ (m0 : MachineData) {t : Nat} (ht : t < lenOf m0) :
    accOf m0 (t + 1) = accOf m0 t +
      EW.scale ((basisOf m0 (wn m0))[t]'(by unfold lenOf at ht; omega))
        ((csOf m0)[t]'(by rw [csOf_size]; unfold lenOf at ht; omega)) :=
  novelAcc_succ _ _ (by rw [csOf_size]; unfold lenOf at ht; omega)
    (by unfold lenOf at ht; omega)

/-- **The result**: the sum of all products. -/
theorem novelEval_eq' (m0 : MachineData) :
    novelEval (slice m0 (reg m0 .rsi) (reg m0 .rdx)) (wordSlice m0 (reg m0 .rcx) (reg m0 .r8).toNat) =
      accOf m0 (lenOf m0) := by
  rw [novelEval_eq]
  show novelAcc (csOf m0) (novelPre (whatOf m0) (csOf m0).size (whatOf m0).size)
    (min (novelPre (whatOf m0) (csOf m0).size (whatOf m0).size).size (csOf m0).size) = _
  rw [csOf_size, whatOf_size]
  rfl


/-- Each pinned doubling appends products and leaves the old prefix untouched. -/
theorem basisOf_succ' (m0 : MachineData) (j : Nat) :
    basisOf m0 (j + 1) = basisOf m0 j ∨
    ∃ a : Array UInt64, basisOf m0 (j + 1) = basisOf m0 j ++ a := by
  by_cases hw : j < wn m0
  · by_cases hc : (basisOf m0 j).size < cnt m0
    · exact .inr ⟨_, basisOf_succ m0 hw hc⟩
    · left
      rw [basisOf, novelPre_succ _ _ (by rw [whatOf_size]; exact hw), novelStep]
      exact ite_eq_left (Nat.le_of_not_gt hc)
  · have h := show (whatOf m0).size ≤ j by rw [whatOf_size]; omega
    left
    simp only [basisOf, novelPre_of_ge _ _ h, novelPre_of_ge _ _ (Nat.le_succ_of_le h)]

theorem basisOf_size_mono (m0 : MachineData) {j n : Nat} (hjn : j ≤ n) :
    (basisOf m0 j).size ≤ (basisOf m0 n).size := by
  induction n, hjn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rcases basisOf_succ' m0 n with h | ⟨a, h⟩
    · rwa [h]
    · rw [h, Array.size_append]; omega

theorem basisOf_getD_mono (m0 : MachineData) {j n i : Nat} (hjn : j ≤ n)
    (hi : i < (basisOf m0 j).size) :
    (basisOf m0 n).getD i 0 = (basisOf m0 j).getD i 0 := by
  induction n, hjn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rcases basisOf_succ' m0 n with h | ⟨a, h⟩
    · rwa [h]
    · have hin := Nat.lt_of_lt_of_le hi (basisOf_size_mono m0 hn)
      rwa [h, Array.getD_eq_getD_getElem?, Array.getElem?_append_left hin,
        ← Array.getD_eq_getD_getElem?]

theorem vals_one (m0 : MachineData) : vals m0 32 = 1 := by
  have h := basisOf_getD_mono m0 (Nat.zero_le (wn m0)) (i := 0) (by simp [basisOf, novelPre_zero])
  simpa [vals, basisOf, novelPre_zero, Array.getD_eq_getD_getElem?, Array.getElem?_singleton] using
    congrArg UInt64.toBitVec h

theorem vals_product (m0 : MachineData) {j i : Nat} (hj : j < wn m0)
    (hs : (basisOf m0 j).size = 2 ^ j) (hlt : 2 ^ j < cnt m0)
    (hi : i < 2 ^ j) (hb : 2 ^ j + i < 32) :
    (kmul (.ofBitVec (vals m0 (32 + i))) (.ofBitVec (vals m0 (64 + j)))).toBitVec =
      vals m0 (32 + 2 ^ j + i) := by
  have h := basisOf_succ m0 hj (by omega)
  have hi' : 2 ^ j + i < (basisOf m0 (j + 1)).size := by rw [h]; simpa [hs] using hi
  have hb' : (basisOf m0 (j + 1)).getD (2 ^ j + i) 0 =
      kmul ((basisOf m0 j).getD i 0) ((whatOf m0).getD j 0) := by
    rw [h, Array.getD_eq_getD_getElem?, Array.getElem?_append_right (by rw [hs]; omega), hs]
    simp [Array.getD_eq_getD_getElem?, hs, hi]
  simp only [vals, show ¬32 + i < 6 by omega, show 32 + i ≠ 6 by omega,
    show 32 + i ≠ 7 by omega, show 32 + i ≠ 8 by omega, show 32 + i ≠ 9 by omega,
    show 32 + i ≠ 10 by omega, show 32 + i < 64 by omega,
    show ¬64 + j < 6 by omega, show 64 + j ≠ 6 by omega, show 64 + j ≠ 7 by omega,
    show 64 + j ≠ 8 by omega, show 64 + j ≠ 9 by omega, show 64 + j ≠ 10 by omega,
    show ¬64 + j < 64 by omega, show ¬32 + 2 ^ j + i < 6 by omega,
    show 32 + 2 ^ j + i ≠ 6 by omega, show 32 + 2 ^ j + i ≠ 7 by omega,
    show 32 + 2 ^ j + i ≠ 8 by omega, show 32 + 2 ^ j + i ≠ 9 by omega,
    show 32 + 2 ^ j + i ≠ 10 by omega, show 32 + 2 ^ j + i < 64 by omega, ite_false, ite_true,
    show 32 + i - 32 = i by omega, show 64 + j - 64 = j by omega,
    show 32 + 2 ^ j + i - 32 = 2 ^ j + i by omega, UInt64.ofBitVec_toBitVec,
    basisOf_getD_mono m0 (Nat.le_of_lt hj) (by omega : i < (basisOf m0 j).size),
    basisOf_getD_mono m0 hj hi', hb']

end

end NativeRustcVmX64.Whir.NovelEval
