module

public import X86.Pilot.FoldReduceJoin
public import X86.Pilot.FoldReduceWalksR

/-!
# `fold_reduce`: the entry to `__rust_alloc`'s return

`wA` pushes, stores `n`, the captures' pointer and `blocks`, and calls `__rust_alloc(16 blocks, 8)`; its contract (a
nonnull block) gives the buffer (`At17`).
-/

namespace X86.Pilot.FoldReduce

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldReduceWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN ofNatT)
open X86.Code.F.Stable_parallel_fold_reduce_e8bfc546

@[expose] public section

theorem keepR [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {qs : List Reg64}
    (h : keeps S qs = true) {q : Reg64} (hq : q ∈ qs) : d.regs.get64 q = E.regs q :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

/-- `min(n, 128)`, as `cmovb` computes it. -/
theorem blS_eval [Labels] (E : Env) : blS.eval E = BitVec.ofNat 64 (min (E.regs .rdi).toNat 128) := by
  have hx := (E.regs .rdi).isLt
  have e : blS.eval E =
      if (E.regs .rdi).ult (BitVec.ofNat 64 128) = true then E.regs .rdi else BitVec.ofNat 64 128 := by
    simp only [blS, Sym.eval, SBool.eval, CmpOp.apply, low_W64]
  have hc : (E.regs .rdi).ult (BitVec.ofNat 64 128) = decide ((E.regs .rdi).toNat < 128) := rfl
  rw [e, hc]
  by_cases h : (E.regs .rdi).toNat < 128
  · simp only [h, decide_true, ↓reduceIte]
    rw [Nat.min_eq_left (by omega)]
    exact ofNatT _
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.min_eq_right (by omega)]

theorem sz_tab : ∀ v : Fin 129, BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 v.val))
    (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * v.val) := by decide +kernel

/-- `16 blocks`, in 32 bits. -/
theorem szS_eval [Labels] (E : Env) : szS.eval E = BitVec.ofNat 64 (16 * min (E.regs .rdi).toNat 128) := by
  have e : szS.eval E = BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (blS.eval E)) (BitVec.ofNat 64 4) := by
    simp only [szS, Sym.eval]
  rw [e, blS_eval]
  exact sz_tab ⟨_, by omega⟩

section
variable [AllocModel] [XHostV]

/-- After `__rust_alloc` (17): the buffer at RAX, fresh and live; `blocks` in R15, `16 blocks` in RBX. -/
structure At17 (D k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 17)
  rsp : rspOf st.data = B0 m + BitVec.ofNat 64 8
  rax : reg st.data .rax ≠ 0
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nb m)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (16 * nb m)
  cf : CallFrame m (B0 m) (wsA m) st.data
  own : Fresh m.dmem st.data.dmem (reg st.data .rax) (16 * nb m)
  lvp : live st.data.dmem (reg st.data .rax) = some (16 * nb m)
  lv : ∀ q, q ≠ reg st.data .rax → live st.data.dmem q = live m.dmem q
  f : SameOutside m.dmem st.data.dmem (Fr D m)
  cs : reg st.data .rbp = reg m .rbp ∧ reg st.data .r13 = reg m .r13

omit [AllocModel] [XHostV] in
theorem wsA_le {m : MachineData} : ∀ w ∈ wsA m, 16 ≤ w.1 ∧ w.1 + 8 ≤ 120 := by
  have h : (wsA m).all (fun w ↦ decide (16 ≤ w.1 ∧ w.1 + 8 ≤ 120)) = true := rfl
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp h w hw)

end

end

end X86.Pilot.FoldReduce
