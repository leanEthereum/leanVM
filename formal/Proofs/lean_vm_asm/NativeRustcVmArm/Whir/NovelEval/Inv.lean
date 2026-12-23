module

public import NativeRustcVmArm.Whir.NovelEval.Exec
public import NativeRustcVm.Whir.MathNovel
public meta import NativeRustcVmArm.Whir.NovelEval.Exec

/-! Frame, final basis and the cubic dot-product invariant. -/

namespace NativeRustcVmArm.Whir.NovelEval

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir

@[expose] public section

/-- The frame's base (the basis). -/
def fbOf (m0 : MachineData) : BitVec 64 := m0.regs.SP.toBitVec - BitVec.ofNat 64 432
/-- The coefficients' count. -/
def cnt (m0 : MachineData) : Nat := m0.regs.X2.toNat
/-- The `What`s' count. -/
def wn (m0 : MachineData) : Nat := m0.regs.X4.toNat
/-- The `What`s. -/
def whatOf (m0 : MachineData) : Array UInt64 := wordSlice m0 m0.regs.X3.toBitVec (wn m0)
/-- The coefficients. -/
def csOf (m0 : MachineData) : Array EW := slice m0 m0.regs.X1 m0.regs.X2
/-- The basis after `j` values. -/
def basisOf (m0 : MachineData) (j : Nat) : Array UInt64 := novelPre (whatOf m0) (cnt m0) j

/-- The body's frame: no output written yet. -/
abbrev NFrame (m0 st : MachineData) : Prop := Frame m0 432 novelEvalStack slots [] st

/-- The argument registers kept. -/
structure Regs (m0 st : MachineData) : Prop where
  x19 : st.regs.X19 = m0.regs.X0
  x20 : st.regs.X20 = m0.regs.X1
  x21 : st.regs.X21 = m0.regs.X2

/-- The full model basis, in the slot range beginning at SP + 80. -/
abbrev BasisAt (m0 st : MachineData) : Prop :=
  NativeRustcVm.WordsAt st.dmem (fbOf m0 + BitVec.ofNat 64 80) (basisOf m0 (wn m0)).toList

structure Mid (m0 st : MachineData) : Prop where
  fr : NFrame m0 st
  rg : Regs m0 st
  basis : BasisAt m0 st

/-- The basis-building branches meet at either the minimum or the size-one case. -/
def BasisExit [Host] (k : Nat) (m0 : MachineData) (s : MachineState) : Prop :=
  Mid m0 s.data ∧
    ((s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.NovelEval.b8Offset) ∧
        s.data.regs.X8.toNat = (basisOf m0 (wn m0)).size ∧ 0 < cnt m0) ∨
     (s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.NovelEval.b10Offset) ∧
        (basisOf m0 (wn m0)).size = 1))

/-- The products' count. -/
def lenOf (m0 : MachineData) : Nat := min (basisOf m0 (wn m0)).size (cnt m0)

/-- The sum's head after `t` products. -/
structure SInv (m0 : MachineData) (t : Nat) (st : MachineData) : Prop where
  fr : NFrame m0 st
  x19 : st.regs.X19 = m0.regs.X0
  x26 : st.regs.X26.toNat = lenOf m0 - t
  x28 : st.regs.X28.toBitVec = m0.regs.X1.toBitVec + BitVec.ofNat 64 (24 * t + 16)
  x29 : st.regs.X29.toBitVec = fbOf m0 + BitVec.ofNat 64 (80 + 8 * t)
  x24 : st.regs.X24 = (novelAcc (csOf m0) (basisOf m0 (wn m0)) t).c0
  x27 : st.regs.X27 = (novelAcc (csOf m0) (basisOf m0 (wn m0)) t).c1
  x25 : st.regs.X25 = (novelAcc (csOf m0) (basisOf m0 (wn m0)) t).c2
  basis : BasisAt m0 st

structure Done (m0 : MachineData) (st : MachineData) : Prop where
  fr : NFrame m0 st
  x19 : st.regs.X19 = m0.regs.X0
  x24 : st.regs.X24 = (novelAcc (csOf m0) (basisOf m0 (wn m0)) (lenOf m0)).c0
  x27 : st.regs.X27 = (novelAcc (csOf m0) (basisOf m0 (wn m0)) (lenOf m0)).c1
  x25 : st.regs.X25 = (novelAcc (csOf m0) (basisOf m0 (wn m0)) (lenOf m0)).c2

end

public section

theorem stack_eq : novelEvalStack = 544 := rfl

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 432 := by native_decide

theorem slots_ge : ∀ p ∈ slots, 336 ≤ p.1 := by native_decide

theorem x30_mem : XReg.X30 ∈ slots.map (·.2) :=
  List.mem_map.mpr ⟨(344, .X30), by simp [slots], rfl⟩

theorem whatOf_size (m0 : MachineData) : (whatOf m0).size = wn m0 := by simp [whatOf, wordSlice]

theorem csOf_size (m0 : MachineData) : (csOf m0).size = cnt m0 := by simp [csOf, slice, cnt]

theorem whatOf_getD (m0 : MachineData) {j : Nat} (hj : j < wn m0) :
    (whatOf m0).getD j 0 = NativeRustcVm.wordOf m0.dmem
      (m0.regs.X3.toBitVec + BitVec.ofNat 64 (8 * j)) := by
  simp [whatOf, wordSlice, hj]

theorem csOf_get (m0 : MachineData) {t : Nat} (ht : t < (csOf m0).size) :
    (csOf m0)[t] = NativeRustcVm.ewOf m0.dmem (m0.regs.X1.toBitVec + BitVec.ofNat 64 (24 * t)) := by
  simp [csOf, slice]

/-- A doubled basis fits the 64 words: at most 32 long. -/
theorem basis_le_32 (m0 : MachineData) (j : Nat) (hc : cnt m0 ≤ 64)
    (hlt : (basisOf m0 j).size < cnt m0) : (basisOf m0 j).size ≤ 32 := by
  obtain ⟨e, he⟩ := novelPre_pow (whatOf m0) (cnt m0) j
  exact size_le_32 he (by unfold basisOf at hlt ⊢; omega)

/-- The basis after a value it doubles. -/
theorem basisOf_succ (m0 : MachineData) {j : Nat} (hj : j < wn m0)
    (hlt : (basisOf m0 j).size < cnt m0) :
    basisOf m0 (j + 1) = basisOf m0 j ++ (basisOf m0 j).map (kmul · ((whatOf m0).getD j 0)) := by
  have h : ¬cnt m0 ≤ (novelPre (whatOf m0) (cnt m0) j).size := by unfold basisOf at hlt; omega
  rw [basisOf, novelPre_succ _ _ (by rw [whatOf_size]; exact hj), novelStep]
  simp [h, basisOf, hj, whatOf_size]


/-- With at most 32 coefficients, no stage doubles a basis of size 32. -/
theorem basis_size_le (what : Array UInt64) {count : Nat} (hc : count ≤ 32) :
    ∀ j, (novelPre what count j).size ≤ 32
  | 0 => by simp [novelPre_zero]
  | j + 1 => by
    have ih := basis_size_le what hc j
    by_cases hw : j < what.size
    · rw [novelPre_succ _ _ hw, novelStep]
      split
      · exact ih
      · obtain ⟨e, he⟩ := novelPre_pow what count j
        have he4 : e ≤ 4 := by
          by_contra hn
          have := Nat.pow_le_pow_right (show 0 < 2 by native_decide) (show 5 ≤ e by omega)
          omega
        have := Nat.pow_le_pow_right (show 0 < 2 by native_decide) he4
        simp only [Array.size_append, Array.size_map]
        omega
    · rw [novelPre_of_ge _ _ (by omega)]
      rwa [novelPre_of_ge _ _ (by omega)] at ih

end

end NativeRustcVmArm.Whir.NovelEval
