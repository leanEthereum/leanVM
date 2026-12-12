module

public import NativeRustcVmArm.Whir.EachRowOfFinalLevel.Start
public import NativeRustcVmArm.Whir.RowsMove

/-!
# `each_row` with `final_level`'s closure: inside an iteration

`Mid j m`: in iteration `j`, the invariant's frame, locals, queries checked and loop registers,
X23 past query `j`, X28 query `j`. Kept by a callee that changes memory in `HitF` only and keeps
the callee-saved registers (`Mid.call`), and by a block run from `frameS` that writes nothing and
keeps the loop's registers (`Mid.block`). The inputs read back in a body (`input_same'`,
`rowsAt_of_fr`).
-/

namespace NativeRustcVmArm.Whir.EachRowOfFinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.EachRowOfFinalLevel
open NativeRustcVmArm.Ring (Fr base)
open NativeRustcVm (WordAt WordsAt EWAt EWsAt BufWordsAt Region)

@[expose] public section

/-- **Inside iteration `j`.** -/
structure Mid (rows : RowsW) (m0 : MachineData) (j : Nat) (m : MachineData) : Prop where
  fr : FR m0 m
  low : Low m0 m.dmem
  hj : j < (qsOf m0).size
  ok : ∀ i (h : i < (qsOf m0).size), i < j → okOf rows m0 (qsOf m0)[i] = true
  x26 : m.regs.getXReg .X26 = (8 * ((qsOf m0).size - j)).toUInt64
  x23 : (m.regs.getXReg .X23).toBitVec = m0.regs.X1.toBitVec + BitVec.ofNat 64 (8 * (j + 1))
  x27 : m.regs.getXReg .X27 = (tableOf m0).size.toUInt64
  x19 : m.regs.getXReg .X19 = m0.regs.X7
  x20 : m.regs.getXReg .X20 = m0.regs.X6
  x21 : m.regs.getXReg .X21 = m0.regs.X5
  x22 : m.regs.getXReg .X22 = m0.regs.X3
  x24 : m.regs.getXReg .X24 = m0.regs.X0
  x28 : m.regs.getXReg .X28 = (qsOf m0)[j]'hj

end

public section

variable {a : Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData} {j : Nat}

/-- The registers the loop keeps. -/
@[expose] def loopRegs : List XReg := [.X19, .X20, .X21, .X22, .X23, .X24, .X26, .X27, .X28]

/-- **A call** changing memory in `HitF` only. -/
theorem Mid.call (hpre : EachRowFinalPre a q rows m0) {m m' : MachineData} (h : Mid rows m0 j m)
    (hs : SameOutside m.dmem m'.dmem (HitF m0)) (hsv : Saved m m') : Mid rows m0 j m' := by
  have hl := lay hpre
  have hr : ∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r := hsv.1
  exact ⟨EachRow.fr_hit hl h.fr hsv.2.1 hsv.2.2 hs slots_ok, h.low.keep hl hs, h.hj, h.ok,
    (hr .X26 rfl).trans h.x26, by rw [hr .X23 rfl]; exact h.x23, (hr .X27 rfl).trans h.x27,
    (hr .X19 rfl).trans h.x19, (hr .X20 rfl).trans h.x20, (hr .X21 rfl).trans h.x21,
    (hr .X22 rfl).trans h.x22, (hr .X24 rfl).trans h.x24, (hr .X28 rfl).trans h.x28⟩

/-- **A block** run from the frame alone, without writes, keeping SP and the loop's registers. -/
theorem Mid.block [Labels] {m m' : MachineData} {S' : SState} (h : Mid rows m0 j m)
    (hm : Match (Env.ofMachine m [(fb m0, 2448)]) frameS m)
    (hm' : Match (Env.ofMachine m [(fb m0, 2448)]) S' m')
    (hwf : (Env.ofMachine m [(fb m0, 2448)]).WF)
    (hmem : S'.mem = []) (hsp : S'.sp = .ptr 0 0)
    (hk : ∀ r ∈ loopRegs, S'.reg r = some (.reg r)) : Mid rows m0 j m' := by
  have hd : m'.dmem = m.dmem := hm'.dmem_eq hwf hmem
  have hr : ∀ r ∈ loopRegs, m'.regs.getXReg r = m.regs.getXReg r := fun r hr' ↦
    (rv hm' (hk r hr')).trans rfl
  refine ⟨Ring.Fr.ofBlock h.fr hm hm' hwf rfl hmem hsp (by simp), hd ▸ h.low, h.hj, h.ok,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr .X26 (by simp [loopRegs]), h.x26]
  · rw [hr .X23 (by simp [loopRegs]), h.x23]
  · rw [hr .X27 (by simp [loopRegs]), h.x27]
  · rw [hr .X19 (by simp [loopRegs]), h.x19]
  · rw [hr .X20 (by simp [loopRegs]), h.x20]
  · rw [hr .X21 (by simp [loopRegs]), h.x21]
  · rw [hr .X22 (by simp [loopRegs]), h.x22]
  · rw [hr .X24 (by simp [loopRegs]), h.x24]
  · rw [hr .X28 (by simp [loopRegs]), h.x28]

/-- **An input** of the entry, unchanged in a body. -/
theorem input_same' (hpre : EachRowFinalPre a q rows m0) {m : MachineData} (hfr : FR m0 m)
    {x : BitVec 64} {n : Nat} (h : WhirIn m0 x n eachRowFinalStack) :
    ∀ i < n, m.dmem.get? (x + BitVec.ofNat 64 i) = m0.dmem.get? (x + BitVec.ofNat 64 i) :=
  EachRow.input_same hfr hpre.1.1.2.1 h.1.2 h.2 fun _ _ h ↦ h

/-- **The rows**, unchanged in a body. -/
theorem rowsAt_of_fr (hpre : EachRowFinalPre a q rows m0) {m : MachineData} (hfr : FR m0 m) :
    RowsAt m.dmem m0.regs.X3.toBitVec a q rows := by
  have hr := input_same' hpre hfr (pre_rin hpre)
  have ha := input_same' hpre hfr (pre_ain hpre)
  have hq := input_same' hpre hfr (pre_qin hpre)
  refine Levels.rowsAt_move (pre_rows hpre) (fun i hi u hu ↦ ?_) ha
    hq
  refine NativeRustcVm.Transcript.bytesAt_congr hu fun t ht ↦ ?_
  rw [NativeRustcVm.length_wordBytes] at ht
  rw [off, NativeRustcVm.addr_add_add]
  exact (hr _ (by have : rowsBytes = 48 := rfl; omega))

/-- The frame alone, as an environment. -/
theorem frame_env [Labels] (hpre : EachRowFinalPre a q rows m0) {m : MachineData} (hfr : FR m0 m) :
    (Env.ofMachine m [(fb m0, 2448)]).WF ∧ Match (Env.ofMachine m [(fb m0, 2448)]) frameS m := by
  have hstk := hpre.1.1
  have hS : 3680 ≤ m0.regs.SP.toNat := hstk.2.1
  exact ⟨Env.wf_of ⟨⟨fun i hi ↦ hfr.kept _ (Ring.frame_mapped hstk (by decide) i hi),
      Ring.base_noWrap (by omega)⟩, trivial⟩ (List.pairwise_singleton _ _),
    match_ofMachine ⟨rfl, fun _ ↦ Ring.frame_aligned hstk (by decide) rfl, trivial⟩
      (by rw [hfr.sp]; simp [Sym.eval]) trivial trivial trivial trivial⟩

/-- **The frame's bytes `[o, o + c)`** are apart from an input. -/
theorem frame_apart (hpre : EachRowFinalPre a q rows m0) {x : BitVec 64} {n : Nat}
    (hin : WhirIn m0 x n eachRowFinalStack) {o c : Nat} (hoc : o + c ≤ 2448) (ho : o < 2448) :
    Apart (fb m0 + BitVec.ofNat 64 o) c x n := by
  have hl := lay hpre
  have hstk := hpre.1.1
  have := Ring.apart_frame (F := 2448) hstk.2.1 (by decide) hin.2
  unfold Apart at this ⊢
  have hbt : (base m0 2448).toNat = m0.regs.SP.toNat - 2448 := hl.base_F
  rw [hbt] at this
  rw [hl.frame_toNat ho]
  omega

end

end NativeRustcVmArm.Whir.EachRowOfFinalLevel
