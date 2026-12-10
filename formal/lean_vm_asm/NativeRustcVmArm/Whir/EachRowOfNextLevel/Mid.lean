module

public import NativeRustcVmArm.Whir.EachRowOfNextLevel.Start

/-!
# `each_row` with `next_level`'s closure: inside an iteration

`Mid j m`: in iteration `j`, the invariant's frame, locals, leaves found, batched value and loop
registers, X28 query `j`. Kept by a callee changing memory in `HitN` only and keeping the
callee-saved registers (`Mid.call`), and by a block run from `frameS` that writes nothing and keeps
the loop's registers (`Mid.block`).
-/

namespace NativeRustcVmArm.Whir.EachRowOfNextLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.EachRowOfNextLevel
open NativeRustcVmArm.Ring (Fr base)
open NativeRustcVm (WordAt WordsAt EWAt EWsAt BufWordsAt Region)

@[expose] public section

/-- **Inside iteration `j`.** -/
structure Mid (rows : RowsW) (m0 : MachineData) (j : Nat) (m : MachineData) : Prop where
  fr : FR m0 m
  low : Low m0 m.dmem
  hj : j < (qsOf m0).size
  ok : ∀ i (h : i < (qsOf m0).size), i < j → (rows.leaf (qsOf m0)[i]).isSome
  bat : EWAt m.dmem (bOf m0) (parOf rows m0 j)
  x19 : m.regs.getXReg .X19 = j.toUInt64
  x20 : m.regs.getXReg .X20 = (8 * ((qsOf m0).size - j)).toUInt64
  x21 : m.regs.getXReg .X21 = m0.regs.X3
  x22 : m.regs.getXReg .X22 = m0.regs.X1
  x23 : (m.regs.getXReg .X23).toBitVec = (nextEnv m0 4).toBitVec + BitVec.ofNat 64 (8 + 16 * j)
  x27 : (m.regs.getXReg .X27).toBitVec = bOf m0
  x28 : m.regs.getXReg .X28 = (qsOf m0)[j]'hj

/-- The registers the loop keeps. -/
def loopRegs : List XReg := [.X19, .X20, .X21, .X22, .X23, .X27, .X28]

end

public section

variable {a : Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData} {j : Nat}

/-- **A call** changing memory in `HitN` only. -/
theorem Mid.call (hpre : EachRowNextPre a q rows m0) {m m' : MachineData} (h : Mid rows m0 j m)
    (hs : SameOutside m.dmem m'.dmem (HitN m0)) (hsv : Saved m m') : Mid rows m0 j m' := by
  have hl := lay hpre
  have hr : ∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r := hsv.1
  exact ⟨EachRow.fr_hit hl h.fr hsv.2.1 hsv.2.2 hs slots_ok, h.low.keep hl hs, h.hj, h.ok,
    bat_keep hpre h.bat hs fun q h ↦ hl.hit_stack h,
    (hr .X19 rfl).trans h.x19, (hr .X20 rfl).trans h.x20, (hr .X21 rfl).trans h.x21,
    (hr .X22 rfl).trans h.x22, (hr .X23 rfl) ▸ h.x23, (hr .X27 rfl) ▸ h.x27,
    (hr .X28 rfl).trans h.x28⟩

/-- **A block** run from the frame alone, without writes, keeping SP and the loop's registers. -/
theorem Mid.block [Labels] {m m' : MachineData} {S' : SState} (h : Mid rows m0 j m)
    (hm : Match (Env.ofMachine m [(fb m0, 2512)]) frameS m)
    (hm' : Match (Env.ofMachine m [(fb m0, 2512)]) S' m')
    (hwf : (Env.ofMachine m [(fb m0, 2512)]).WF)
    (hmem : S'.mem = []) (hsp : S'.sp = .ptr 0 0)
    (hk : ∀ r ∈ loopRegs, S'.reg r = some (.reg r)) : Mid rows m0 j m' := by
  have hd : m'.dmem = m.dmem := hm'.dmem_eq hwf hmem
  have hr : ∀ r ∈ loopRegs, m'.regs.getXReg r = m.regs.getXReg r := fun r hr' ↦
    (rv hm' (hk r hr')).trans rfl
  refine ⟨Ring.Fr.ofBlock h.fr hm hm' hwf rfl hmem hsp (by simp), hd ▸ h.low, h.hj, h.ok,
    hd ▸ h.bat, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr .X19 (by simp [loopRegs]), h.x19]
  · rw [hr .X20 (by simp [loopRegs]), h.x20]
  · rw [hr .X21 (by simp [loopRegs]), h.x21]
  · rw [hr .X22 (by simp [loopRegs]), h.x22]
  · rw [hr .X23 (by simp [loopRegs]), h.x23]
  · rw [hr .X27 (by simp [loopRegs]), h.x27]
  · rw [hr .X28 (by simp [loopRegs]), h.x28]

/-- An input of the entry, in a body, for a callee using `N'` bytes of stack. -/
theorem whirIn_input (hpre : EachRowNextPre a q rows m0) {m : MachineData} (hfr : FR m0 m)
    {x : BitVec 64} {n N' : Nat} (h : WhirIn m0 x n eachRowNextStack)
    (hle : 2512 + N' ≤ eachRowNextStack) : WhirIn m x n N' :=
  ⟨⟨fun i hi ↦ hfr.kept _ (h.1.1 i hi), h.1.2⟩, hfr.apart (ctx hpre).stk.2.1 h.2 hle⟩

end

end NativeRustcVmArm.Whir.EachRowOfNextLevel
