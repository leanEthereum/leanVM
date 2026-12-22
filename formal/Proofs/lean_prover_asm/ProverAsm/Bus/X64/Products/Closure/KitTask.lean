module

public import ProverAsm.Bus.X64.Products.Defs
public import ProverAsm.Commit.X64.Mem
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Bus.X64.Products.Facts

/-!
# The closures' kit: a task's entry state

What every closure's proof takes from `TaskPre S inp P outs m0` with a frame of `48` bytes (six
registers pushed): the stack (`stack`, `rsp_sub_toNat`), the outer memory (`Out`, for `At2`: the
stack below the frame), and the bytes the task reads, apart from the stack and from what it writes
(`within_off`).
-/

namespace ProverAsm.Bus.X64.Products.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Bus.X64.Products

@[expose] public section

/-- The stack below the frame: `At2`'s outer memory. -/
def Out (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 48) a

section
variable [Host] {S : Nat} {inp : BitVec 64 → Prop} {P : DataMem → Prop} {outs : List (BitVec 64 × Nat)}
  {m0 : MachineData}

theorem TaskPre.stack (h : TaskPre S inp P outs m0) : S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨h.2.1.1, h.2.1.2.1⟩

theorem TaskPre.rsp_sub_toNat (h : TaskPre S inp P outs m0) {n : Nat} (hn : n ≤ S) :
    (rspOf m0 - BitVec.ofNat 64 n).toNat = (rspOf m0).toNat - n :=
  ProverAsm.Commit.X64.toNat_sub_ofNat (by have := (TaskPre.stack h).1; omega)

theorem TaskPre.Out_iff (h : TaskPre S inp P outs m0) (hS : 48 ≤ S) {a : BitVec 64} :
    Out S m0 a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 48 := by
  have := (TaskPre.stack h)
  unfold Out
  rw [inRange_iff (by rw [(TaskPre.rsp_sub_toNat h) le_rfl]; omega), (TaskPre.rsp_sub_toNat h) le_rfl]
  omega

theorem TaskPre.scratchRet_iff (h : TaskPre S inp P outs m0) {a : BitVec 64} :
    scratchRet m0 S a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  have := (TaskPre.stack h)
  unfold scratchRet
  rw [inRange_iff (by rw [(TaskPre.rsp_sub_toNat h) le_rfl]; omega), (TaskPre.rsp_sub_toNat h) le_rfl]
  omega

/-- **A range of the stack below the frame**: data memory (at any later state that kept the
entry's), not wrapping, outer memory, apart from what the task writes and from every range apart
from the stack. -/
theorem TaskPre.stack_part (h : TaskPre S inp P outs m0) (hS : 48 ≤ S) {d : DataMem}
    (hk : Kept m0.dmem d) {b : BitVec 64} {n : Nat} (h1 : (rspOf m0).toNat - S ≤ b.toNat)
    (h2 : b.toNat + n ≤ (rspOf m0).toNat - 48) :
    Mapped d b n ∧ NoWrap b n ∧ (∀ i < n, Out S m0 (b + BitVec.ofNat 64 i)) ∧
      (∀ q ∈ outs, Apart b n q.1 q.2) ∧
      ∀ c m, Apart c m (rspOf m0 - BitVec.ofNat 64 S) (S + 8) → Apart b n c m := by
  have hsf := TaskPre.stack h
  have hS0 := TaskPre.rsp_sub_toNat h (le_refl S)
  refine ⟨fun i hi => hk _ ?_, by unfold NoWrap; omega, fun i hi => ?_, fun q hq => ?_,
    fun c m hc => ?_⟩
  · have e : b + BitVec.ofNat 64 i = rspOf m0 - BitVec.ofNat 64 S +
        BitVec.ofNat 64 (b.toNat - ((rspOf m0).toNat - S) + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by rw [hS0]; omega), hS0]
      omega
    rw [e]
    exact h.2.1.2.2 _ (by omega)
  · rw [TaskPre.Out_iff h hS, toNat_add_ofNat _ _ (by omega)]; omega
  · have := (h.2.2.2.2.2.2.1 q hq).2.2
    unfold Apart at this ⊢
    rw [hS0] at this
    omega
  · unfold Apart at hc ⊢
    rw [hS0] at hc
    omega

/-- The environment, read at the entry. -/
theorem TaskPre.env (h : TaskPre S inp P outs m0) : P m0.dmem := h.2.2.2.2.2.1 _ fun _ _ => rfl

/-- A byte the task reads: not on the stack (its frame included), not outer memory, in no region
the task writes. -/
theorem TaskPre.inp_off (h : TaskPre S inp P outs m0) (hS : 48 ≤ S) {p : BitVec 64} (hp : inp p) :
    ¬scratchRet m0 S p ∧ ¬Out S m0 p ∧ ¬InRegions outs p := by
  obtain ⟨h1, h2⟩ := h.2.2.2.2.2.2.2.2 p hp
  refine ⟨h1, fun ho => h1 ?_, h2⟩
  rw [(TaskPre.Out_iff h) hS] at ho
  rw [(TaskPre.scratchRet_iff h)]
  omega

/-- **An object within the bytes the task reads**: apart from the stack (the frame and the
callees' stack included) and from each region the task writes, not outer memory. -/
theorem TaskPre.within_off (h : TaskPre S inp P outs m0) (hS : 48 ≤ S) {a : BitVec 64} {n : Nat}
    (hw : Within inp a n) (hnw : NoWrap a n) (hn : 0 < n) :
    Apart a n (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      (∀ q ∈ outs, NoWrap q.1 q.2 → 0 < q.2 → Apart a n q.1 q.2) ∧
      ∀ j < n, ¬Out S m0 (a + BitVec.ofNat 64 j) := by
  have hsf := (TaskPre.stack h)
  unfold NoWrap at hnw
  have hj : ∀ j < n, (a + BitVec.ofNat 64 j).toNat = a.toNat + j := fun j hj =>
    toNat_add_ofNat _ _ (by omega)
  refine ⟨?_, fun q hq hqn hq0 => ?_, fun j hj' => ((TaskPre.inp_off h) hS (hw j hj')).2.1⟩
  · by_contra hc
    obtain ⟨x, hx1, hx2⟩ := common_of_not_apart hn (by omega) hc
    rw [(TaskPre.rsp_sub_toNat h) le_rfl] at hx2
    have := ((TaskPre.inp_off h) hS (hw (x.toNat - a.toNat) (by omega))).1
    rw [(TaskPre.scratchRet_iff h), hj _ (by omega)] at this
    omega
  · by_contra hc
    unfold NoWrap at hqn
    obtain ⟨x, hx1, hx2⟩ := common_of_not_apart hn hq0 hc
    have := ((TaskPre.inp_off h) hS (hw (x.toNat - a.toNat) (by omega))).2.2
    refine this ⟨q, hq, (inRange_iff hqn).mpr ?_⟩
    rw [hj _ (by omega)]
    omega

end

/-- Consecutive `usize`s are data memory. -/
theorem mapped_words {d : DataMem} {a : BitVec 64} {k : Nat} (h : ∀ w < k, ∃ n, UsizeAt d (off a (8 * w)) n) :
    Mapped d a (8 * k) := fun j hj => by
  obtain ⟨n, hn⟩ := h (j / 8) (by omega)
  have := ProverAsm.Bus.X64.Products.UsizeAt.mapped hn (j % 8) (by omega)
  rwa [off, addr_add, show 8 * (j / 8) + j % 8 = j by omega] at this

end

end ProverAsm.Bus.X64.Products.Closure
