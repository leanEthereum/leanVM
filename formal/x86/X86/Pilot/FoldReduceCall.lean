module

public import X86.Pilot.FoldReduceEntry

/-!
# `fold_reduce`: the closure, `dispatch`, and the loop's first head

From `__rust_alloc`'s return (`At17`): `wB` writes the closure and calls `dispatch` (`AtCall`; the null trap is
excluded), whose contract over `famG` fills the slots (`slots`); `wC` sets up the combine loop (`Head` at slot 0).
-/

namespace X86.Pilot.FoldReduce

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldReduceWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN ofNatT)
open X86.Code.F.Stable_parallel_fold_reduce_e8bfc546
open X86.End (stackWin)

@[expose] public section

/-- The first `j` slots combined. -/
noncomputable def accE (m : MachineData) (j : Nat) : Option Nat := blocksFirst (predB m) (blockAt (nE m) (nb m)) j

section
variable [AllocModel] [XHostV]

/-- **At the combine loop's head** (36), slot `j` next: the slots `0..j` combined in `(R15, R12)`. -/
structure Head (D k : Nat) (m : MachineData) (p : BitVec 64) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 36)
  lt : j < nb m
  rsp : rspOf st.data = B0 m + BitVec.ofNat 64 8
  rax : reg st.data .rax = p + BitVec.ofNat 64 (16 * j)
  rbx : reg st.data .rbx = p + BitVec.ofNat 64 (16 * nb m)
  r14 : reg st.data .r14 = p
  acc : Enc (accE m j) (reg st.data .r15) (reg st.data .r12)
  sl : ∀ b, b < nb m → Res m p b st.data.dmem
  cf : CallFrame m (B0 m) (wsA m) st.data
  p0 : p ≠ 0
  own : Fresh m.dmem st.data.dmem p (16 * nb m)
  lvp : live st.data.dmem p = some (16 * nb m)
  lv : ∀ q, q ≠ p → live st.data.dmem q = live m.dmem q
  f : SameOutside m.dmem st.data.dmem (Fr D m)
  cs : reg st.data .rbp = reg m .rbp ∧ reg st.data .r13 = reg m .r13

/-- What `dispatch` writes: the buffer, or its window below `B0`. -/
theorem dXo {D : Nat} {m d : MachineData} {p : BitVec 64} (h : Pre D m) (hA : AtCall D m p d) {q : BitVec 64}
    (hq : famG.out d 0 (nOf d) q) : InRange p (16 * nb m) q := by
  obtain ⟨-, hq⟩ := hq
  rw [slotR_eq h hA, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, (vals h hA).n] at hq
  exact hq

theorem dXw {D : Nat} {m d : MachineData} {p : BitVec 64} (h : Pre D m) (hA : AtCall D m p d) {q : BitVec 64}
    (hq : Win D famG d q) : (rspOf m).toNat - 112 - (D + 2928) ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 112 := by
  have hN := nums h
  have zR := hN.zR
  have r8 := hN.r8
  have bN := hN.bN
  unfold Z at zR
  change InRange (stackWin (D + 2928) d) (D + 2928) q at hq
  have hrsp : (rspOf d).toNat = (rspOf m).toNat - 112 := by rw [hA.rsp, bN]
  have hW : (stackWin (D + 2928) d).toNat = (rspOf m).toNat - 112 - (D + 2928) := by
    unfold stackWin
    rw [toNat_below (by rw [hrsp]; lia), hrsp]
  have := inN (by rw [hW]; lia) hq
  rw [hW] at this
  lia

theorem dX {D : Nat} {m d : MachineData} {p : BitVec 64} (h : Pre D m) (hA : AtCall D m p d) {q : BitVec 64}
    (hq : famG.out d 0 (nOf d) q ∨ Win D famG d q) : InRange p (16 * nb m) q ∨ InRange (K D m) (Z D) q := by
  rcases hq with hq | hq
  · exact .inl (dXo h hA hq)
  · have hN := nums h
    have zR := hN.zR
    have kN := hN.kN
    have r8 := hN.r8
    unfold Z at zR kN
    have := dXw h hA hq
    refine .inr ((inRange_iff (x := K D m) (n := Z D) (by rw [kN]; unfold Z; lia)).mpr ?_)
    rw [kN]
    unfold Z
    lia

end

end

end X86.Pilot.FoldReduce
