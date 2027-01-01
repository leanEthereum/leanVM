module

public import NativeRustcVmArm.Bus.BusLayout.Sizes

/-!
# `bus_layout`: the frame's words across blocks, the placements' loop invariant

- `frame_out`, `word_keep`: a frame word outside what a callee changes.
- `keep_out`, `slot_keep`, `slot_new`: a frame word after a block writing a range of the frame
  (slot stores, `ite (x = k) V old`).
- `frm_block`: the frame through a block writing below the slots.
- `OffsAt`, `PInv`, `PEnd`: the placements' loop (`.LBusLayout_12`) and its exit.
- `b13_*`, `b17_*`, `b19_*`: the writes of the blocks building the layout, by `decide`.
-/

namespace NativeRustcVmArm.Bus.BusLayout

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.BusLayout
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (wordOf wordsOf WordAt WordsAt)
open NativeRustcVm.Transcript (off)
open LeanVM.Protocol.Verifier (Placement)

@[expose] public section

/-! ## Frame words -/

section
variable {m0 : MachineData}

/-- A frame byte outside the `n` frame bytes at `lo`. -/
theorem frame_out (hF : 1904 ≤ m0.regs.SP.toNat) {lo n p i : Nat} (hlo : lo + n ≤ 1904)
    (hpi : p + i < 1904) (hd : p + i < lo ∨ lo + n ≤ p + i) :
    ¬InRange (fa m0 lo) n (fa m0 p + BitVec.ofNat 64 i) := by
  have hb : (fb m0).toNat = m0.regs.SP.toNat - 1904 := base_toNat hF
  have hlt := m0.regs.SP.toNat_lt
  have ha : (fa m0 lo).toNat = (fb m0).toNat + lo := NativeRustcVm.toNat_add_ofNat (by omega)
  have hnw : NoWrap (fa m0 lo) n := by unfold NoWrap; rw [ha]; omega
  rw [NativeRustcVm.addr_add_add, Sym.inRange_iff hnw, ha,
    NativeRustcVm.toNat_add_ofNat (by omega)]
  omega

/-- A frame word that a change does not touch. -/
theorem word_keep {d d' : Mem 64} {W : BitVec 64 → Prop} {o : Nat} {w : UInt64}
    (hs : SameOutside d d' W) (hW : ∀ i < 8, ¬W (fa m0 o + BitVec.ofNat 64 i))
    (h : WordAt d (fa m0 o) w) : WordAt d' (fa m0 o) w :=
  NativeRustcVm.BytesAt.of_sameOutside h hs fun i hi ↦
    hW i (by rwa [NativeRustcVm.length_wordBytes] at hi)

variable [Labels] {env : Env} {S : SState} {st : MachineData}

/-- A frame word outside the range `[lo, hi)` a block wrote. -/
theorem keep_out (hm : Match env S st) (hwf : env.WF)
    (hb : env.regions[0]? = some (fb m0, 1904)) (hF : 1904 ≤ m0.regs.SP.toNat) {lo hi : Nat}
    (hlh : lo < hi) (hhi : hi ≤ 1904)
    (hall : (S.mem.all fun w ↦ w.r == 0 && decide (lo ≤ w.off) && decide (w.off + w.n ≤ hi)) =
      true)
    {o : Nat} {w : UInt64} (ho : o + 8 ≤ 1904) (hd : o + 8 ≤ lo ∨ hi ≤ o)
    (h : WordAt env.mem0 (fa m0 o) w) : WordAt st.dmem (fa m0 o) w := by
  have hfb : (fb m0).toNat + 1904 ≤ 2 ^ 64 := by
    rw [base_toNat hF]; have := m0.regs.SP.toNat_lt; omega
  exact wordAt_keep_out hfb (same_of_writes_in hm hwf hb hfb hlh hhi hall) hlh hhi ho hd h

/-- A frame word of a slot store, at another index: the old word. -/
theorem slot_keep (hm : Match env S st) (hb : env.regions[0]? = some (fb m0, 1904)) {o : Nat}
    (hle : o + 8 ≤ 1904) {x V : Sym} {kk : Nat}
    (hw : ∀ i < 8, findWrite 0 (o + i) S.mem =
      some (.ite (.cmp .eq .W64 x (.lit kk)) V (.load 0 o 8), i))
    (hx : x.eval env ≠ BitVec.ofNat 64 kk) {w : UInt64} (h : WordAt env.mem0 (fa m0 o) w) :
    WordAt st.dmem (fa m0 o) w := by
  have h' := slot_word hm hb hle hw
  rw [ite_eq_right_of_eq_false _ _ (eq_false hx),
    load_word (by rw [Env.base_eq hb]; exact h)] at h'
  exact h'

/-- A frame word of a slot store, at its index: the stored value. -/
theorem slot_new (hm : Match env S st) (hb : env.regions[0]? = some (fb m0, 1904)) {o : Nat}
    (hle : o + 8 ≤ 1904) {x V : Sym} {kk : Nat}
    (hw : ∀ i < 8, findWrite 0 (o + i) S.mem =
      some (.ite (.cmp .eq .W64 x (.lit kk)) V (.load 0 o 8), i))
    (hx : x.eval env = BitVec.ofNat 64 kk) :
    WordAt st.dmem (fa m0 o) (UInt64.ofBitVec (V.eval env)) := by
  have h' := slot_word hm hb hle hw
  rwa [ite_eq_left_of_eq_true _ _ (eq_true hx)] at h'

end

/-- **The frame through a block** writing `[lo, hi)` of the frame, below the slots. -/
theorem frm_block [Labels] {m0 st st' : MachineData} {S S' : SState}
    (hN : busLayoutStack ≤ m0.regs.SP.toNat) (hfr : Frm m0 st)
    (hm : Match (Env.ofMachine st [(fb m0, 1904)]) S st)
    (hm' : Match (Env.ofMachine st [(fb m0, 1904)]) S' st')
    (hwf : (Env.ofMachine st [(fb m0, 1904)]).WF) (hsp : S'.sp = S.sp)
    (hkeep : ∀ r ∈ keep, ∃ v, S.reg r = some v ∧ S'.reg r = some v) {lo hi : Nat}
    (hhi : hi ≤ 1824)
    (hall : (S'.mem.all fun w ↦ w.r == 0 && decide (lo ≤ w.off) && decide (w.off + w.n ≤ hi)) =
      true) : Frm m0 st' := by
  have hsl : ∀ p ∈ slots, 1824 ≤ p.1 := by decide
  refine Fr.ofBlockW hfr hm hm' hwf rfl hsp hkeep rfl (by decide) hN slots_le fun w hw ↦ ?_
  have := List.all_eq_true.mp hall w hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact .inl ⟨this.1.1, by omega, fun p hp ↦ .inl (by have := hsl p hp; omega)⟩

/-! ## Placements in the frame -/

theorem off_fa (m0 : MachineData) (o : Nat) : off (fa m0 o) 8 = fa m0 (o + 8) := by
  simp only [off, fa, NativeRustcVm.addr_add_add]

theorem pa_mk {d : Mem 64} {m0 : MachineData} {o : Nat} {p : Placement}
    (h1 : p.variableCount < 2 ^ 64) (h2 : p.index < 2 ^ 64)
    (h3 : WordAt d (fa m0 o) p.variableCount.toUInt64)
    (h4 : WordAt d (fa m0 (o + 8)) p.index.toUInt64) : PlacementAt d (fa m0 o) p :=
  ⟨h1, h2, h3, by rw [off_fa]; exact h4⟩

/-- A placement in the frame, its two words moved. -/
theorem pa_move {d d' : Mem 64} {m0 : MachineData} {o : Nat} {p : Placement}
    (h : PlacementAt d (fa m0 o) p)
    (k1 : WordAt d (fa m0 o) p.variableCount.toUInt64 →
      WordAt d' (fa m0 o) p.variableCount.toUInt64)
    (k2 : WordAt d (fa m0 (o + 8)) p.index.toUInt64 → WordAt d' (fa m0 (o + 8)) p.index.toUInt64) :
    PlacementAt d' (fa m0 o) p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [off_fa] at h4
  exact pa_mk h1 h2 (k1 h3) (k2 h4)

/-! ## The placements' loop -/

/-- The offsets in the frame at `456`. -/
def OffsAt (d : Mem 64) (L : LayoutW) (bl : List NativeRustcVm.Data.Block) (m0 : MachineData) :
    Prop :=
  ∀ j < nf m0 + bl.length, WordAt d (fa m0 (456 + 8 * j)) ((O L bl m0).1.getD j 0).toUInt64

/-- **The placements' loop head** `.LBusLayout_12`, `j` placements pushed. -/
structure PInv (L : LayoutW) (bl : List NativeRustcVm.Data.Block) (m0 : MachineData) (j : Nat)
    (st : MachineData) : Prop where
  fr : Frm m0 st
  lt : j < nf m0 + bl.length
  sizes : SizesAt st.dmem L bl m0 (nf m0 + bl.length)
  offs : OffsAt st.dmem L bl m0
  part : Part st.dmem L bl m0 j
  x19 : st.regs.getXReg .X19 = m0.regs.X0
  x8 : (st.regs.getXReg .X8).toNat = j
  x9 : (st.regs.getXReg .X9).toNat = min j (nf m0)
  x10 : (st.regs.getXReg .X10).toBitVec = fa m0 920
  x11 : (st.regs.getXReg .X11).toBitVec = fa m0 992
  x20 : (st.regs.getXReg .X20).toNat = nf m0
  x21 : (st.regs.getXReg .X21).toNat = nf m0 + bl.length
  x22 : (st.regs.getXReg .X22).toBitVec = fa m0 456
  x23 : (st.regs.getXReg .X23).toBitVec = fa m0 8

/-- **Every placement pushed** (`.LBusLayout_18`). -/
structure PEnd (L : LayoutW) (bl : List NativeRustcVm.Data.Block) (m0 : MachineData)
    (st : MachineData) : Prop where
  fr : Frm m0 st
  part : Part st.dmem L bl m0 (nf m0 + bl.length)
  x19 : st.regs.getXReg .X19 = m0.regs.X0
  x9 : (st.regs.getXReg .X9).toNat = nf m0

/-! ## The blocks' writes -/

theorem b13_depth : ∀ t < 8, findWrite 0 (904 + t) (Bus.after b13 sF).mem = some (.reg .X1, t) := by
  rw [Bus.after_eq run_b13]; decide +kernel

theorem b13_count : ∀ t < 8, findWrite 0 (984 + t) (Bus.after b13 sF).mem = some (.lit 0, t) := by
  rw [Bus.after_eq run_b13]; decide +kernel

theorem b13_mem : ((Bus.after b13 sF).mem.all fun w ↦
    w.r == 0 && decide (904 ≤ w.off) && decide (w.off + w.n ≤ 1824)) = true := by
  rw [Bus.after_eq run_b13]; decide +kernel

theorem b17_lo : ∀ j < 4, ∀ t < 8, findWrite 0 (920 + 16 * j + t) (Bus.after b17 sF16).mem =
    some (.ite (.cmp .eq .W64 (.reg .X9) (.lit j)) (.reg .X13) (.load 0 (920 + 16 * j) 8), t) := by
  rw [Bus.after_eq run_b17]; decide +kernel

theorem b17_hi : ∀ j < 4, ∀ t < 8, findWrite 0 (920 + 16 * j + 8 + t) (Bus.after b17 sF16).mem =
    some (.ite (.cmp .eq .W64 (.reg .X9) (.lit j)) (.reg .X12) (.load 0 (920 + 16 * j + 8) 8),
      t) := by
  rw [Bus.after_eq run_b17]; decide +kernel

theorem b17_mem : ((Bus.after b17 sF16).mem.all fun w ↦
    w.r == 0 && decide (920 ≤ w.off) && decide (w.off + w.n ≤ 984)) = true := by
  rw [Bus.after_eq run_b17]; decide +kernel

theorem b19_lo : ∀ j < lit% maxBlocks, ∀ t < 8, findWrite 0 (992 + 16 * j + t) (Bus.after b19 sT).mem =
    some (.ite (.cmp .eq .W64 (.reg .X14) (.lit j)) (.reg .X13) (.load 0 (992 + 16 * j) 8), t) := by
  rw [Bus.after_eq run_b19]; decide +kernel

theorem b19_hi : ∀ j < lit% maxBlocks, ∀ t < 8, findWrite 0 (992 + 16 * j + 8 + t) (Bus.after b19 sT).mem =
    some (.ite (.cmp .eq .W64 (.reg .X14) (.lit j)) (.reg .X12) (.load 0 (992 + 16 * j + 8) 8),
      t) := by
  rw [Bus.after_eq run_b19]; decide +kernel

theorem b19_count : ∀ t < 8, findWrite 0 (984 + t) (Bus.after b19 sT).mem =
    some (.bin .add .W64 (.reg .X14) (.lit 1), t) := by
  rw [Bus.after_eq run_b19]; decide +kernel

theorem b19_mem : ((Bus.after b19 sT).mem.all fun w ↦
    w.r == 0 && decide (984 ≤ w.off) && decide (w.off + w.n ≤ 1824)) = true := by
  rw [Bus.after_eq run_b19]; decide +kernel

end

end NativeRustcVmArm.Bus.BusLayout
