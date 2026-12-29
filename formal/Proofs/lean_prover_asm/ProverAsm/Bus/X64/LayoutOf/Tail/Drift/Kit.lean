module

public import ProverAsm.Bus.X64.LayoutOf.Fn.Contract
import ProverAsm.Heavy

/-!
# A register known at a cut, and objects that a function only reads

- `AtO.learnReg`: a register's value, known at the cut;
- `ObjOk.kept`, `ObjOk.word`: a function that writes no range of its caller leaves the objects at its argument
  registers.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Drift

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Body (Blk inRegions_nil scratchRet_of_scratch)

public section

variable [Host] {z : Pm} {k nb : Nat} {wr : List Nat} {A : Cut2} {bl : (Nat → BitVec 64) → List Blk}
  {P : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
/-- The registers of a cut's state. -/
theorem cut_reg (A : Cut2) (r : Reg64) : A.S.reg r = some ((A.regs.lookup r).getD (.reg r)) := by
  cases r <;> rfl

omit [Host] in
theorem reg_beq (q r : Reg64) : (q == r) = decide (q = r) := by
  cases q <;> cases r <;> rfl

/-- **A register's value, known at the cut.** -/
theorem AtO.learnReg (hA : AtO z k nb wr A bl P g st) {r : Reg64} {v : Sym}
    (h : reg st.data r = v.eval (A.envAt k g st.data)) :
    AtO z k nb wr { A with regs := (r, v) :: A.regs } bl P g st :=
  ⟨hA.pc, hA.fixed, hA.wf, { hA.m with
    regs := fun q w hq ↦ by
      rw [cut_reg] at hq
      simp only [List.lookup_cons, reg_beq] at hq
      by_cases e : q = r
      · subst e
        simp only [decide_true, Option.getD_some, Option.some.injEq] at hq
        subst hq
        exact h
      · refine hA.m.regs q w ?_
        rw [cut_reg]
        simpa only [decide_eq_false e] using hq },
    hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩

section
variable {objs : List (Reg64 × Nat)} {bl0 op : List Blk} {Q : DataMem → Prop} {σ : RtState} {d : MachineData}

/-- A byte of an object keeps its value. -/
theorem ObjOk.kept (ho : ObjOk z objs wr) (hwl : z.wl = []) (H : HeldO z bl0 op Q σ d) {b : Blk}
    (hb : b ∈ objAt z.m0 objs) {a : BitVec 64} (ha : InRange b.1 b.2 a) : d.dmem.get? a = z.m0.dmem.get? a := by
  obtain ⟨-, h2, h3, -⟩ := (ho.each b hb).2.2 a ha
  refine H.same h2 fun h ↦ h.elim (fun h ↦ h3 (scratchRet_of_scratch h)) fun h ↦ ?_
  rw [hwl] at h
  exact inRegions_nil h

/-- A word of an object keeps its value. -/
theorem ObjOk.word (ho : ObjOk z objs wr) (hwl : z.wl = []) (H : HeldO z bl0 op Q σ d) {b : Blk}
    (hb : b ∈ objAt z.m0 objs) {o v : Nat} (hn : o + 8 ≤ b.2) (h : UsizeAt z.m0.dmem (off b.1 o) v) :
    UsizeAt d.dmem (off b.1 o) v :=
  ProverAsm.Bus.X64.LayoutTables.UsizeAt.move h fun i hi ↦ ObjOk.kept ho hwl H hb (by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_base (by omega))

end

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Drift
