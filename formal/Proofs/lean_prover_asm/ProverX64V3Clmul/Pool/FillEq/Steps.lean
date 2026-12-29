module

public import ProverX64V3Clmul.Pool.FillEq.Place
public import ProverX64V3Clmul.Pool.GPowers.Fill

/-!
# The scalar steps of the rows' loops (x86-64)

- `rowStart_spec`: `L18`'s `lea`, `3 j` to R14 (`b20`, before its vector loads);
- `rowMid_spec`: after them, the block count to R14 and `0` to R15, then `L19`;
- `groupEnd_spec`: after a block's products, R15 plus `96`, R14 minus `1`, then `L19` or the row's
  end (`b22`);
- `rowEnd_spec`: the next row (RBX plus `1`, R10 plus R11), then `L18` or `b23`;
- `rowsDone_spec`: `b23`'s jump to `L21`.

Each runs in any `Host`, the trampoline's blocks placed by `ScalarAt`, in the environment of no
region.
-/

namespace ProverX64V3Clmul.Pool.FillEq

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure02
open ProverX64V3Clmul.Pool.GPowers (noneS keepsAll reg_of_keepsAll noneS_reg run_noneAcc)

public section

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

theorem add_eval (st : MachineState) (r : Reg64) (c : Nat) :
    (Sym.bin .add .W64 (.reg r) (.lit c)).eval (Env.ofMachine st.data []) =
      reg st.data r + BitVec.ofNat 64 c := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]

/-- **`L18`'s `lea`**: `3 j` to R14. -/
theorem rowStart_spec (hS : ScalarAt k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b20Offset)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b20Offset + 2) ∧
      reg st'.data .r14 = reg st.data .rbx + reg st.data .rbx * 2#64 ∧
      (∀ r, r ≠ .r14 → reg st'.data r = reg st.data r) ∧ st'.data.dmem = st.data.dmem) st :=
  run_noneAcc hS.b20a g20a.run (fun _ h ↦ by rw [g20a_out.1] at h; cases h) g20a_out.2.2.2 hpc
    fun st' hr hd hp ↦ .done _ ⟨by rw [g20a_out.1] at hp; exact hp,
      by
        rw [hr _ _ g20a_out.2.1]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs],
      fun r h ↦ reg_of_keepsAll hr g20a_out.2.2.1 (by cases r <;> simp_all), hd⟩

/-- **After a row's loads**: the block count to R14 and `0` to R15, then `L19`. -/
theorem rowMid_spec (hS : ScalarAt k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b20Offset + 11)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b21Offset) ∧
      reg st'.data .r14 = reg st.data .rdx ∧ reg st'.data .r15 = 0#64 ∧
      (∀ r, r ≠ .r14 → r ≠ .r15 → reg st'.data r = reg st.data r) ∧
      st'.data.dmem = st.data.dmem) st :=
  run_noneAcc hS.b20b g20b.run (fun _ h ↦ by rw [g20b_out.1] at h; cases h) g20b_out.2.2.2.2 hpc
    fun st' hr hd hp ↦ .done _ ⟨by
        rw [g20b_out.1] at hp
        simp only [PcOk] at hp
        rw [hp, Nat.add_assoc, Nat.add_assoc, show 11 + (slice b20 11 3).length = b20.length by
          decide, b20_next],
      hr _ _ g20b_out.2.1, by rw [hr _ _ g20b_out.2.2.1]; rfl,
      fun r h1 h2 ↦ reg_of_keepsAll hr g20b_out.2.2.2.1 (by cases r <;> simp_all), hd⟩

/-- **After a block's products**: R15 plus `96`, R14 minus `1`, then the next block (`L19`) or the
row's end (`b22`). -/
theorem groupEnd_spec (hS : ScalarAt k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b21Offset + 87)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦
      st'.pc = (if reg st.data .r14 - 1#64 = 0#64 then Host.addrOf (k + b22Offset)
        else Host.addrOf (k + b21Offset)) ∧
      reg st'.data .r14 = reg st.data .r14 - 1#64 ∧ reg st'.data .r15 = reg st.data .r15 + 96#64 ∧
      (∀ r, r ≠ .r14 → r ≠ .r15 → reg st'.data r = reg st.data r) ∧
      st'.data.dmem = st.data.dmem) st := by
  refine run_noneAcc hS.b21t g21.run (fun _ h ↦ by rw [g21_out.1] at h; cases h) g21_out.2.2.2.2 hpc
    fun st' hr hd hp ↦ ?_
  obtain ⟨hx, hr14, hr15, hkeep, -⟩ := g21_out
  rw [hx] at hp
  have hsub : (Sym.bin .sub .W64 (.reg .r14) (.lit 1)).eval (Env.ofMachine st.data []) =
      reg st.data .r14 - 1#64 := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
  refine .done _ ⟨?_, (hr _ _ hr14).trans hsub, ?_,
    fun r h1 h2 ↦ reg_of_keepsAll hr hkeep (by cases r <;> simp_all), hd⟩
  · simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, hsub, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hp
    rw [hp, hS.l19]
    by_cases h : reg st.data .r14 - 1#64 = 0#64
    · rw [ite_eq_right (by simpa [Sym.eval] using h), ite_eq_left h, Nat.add_assoc, Nat.add_assoc,
        show 87 + (slice b21 87 3).length = b21.length by decide, b21_next]
    · rw [ite_eq_left (by simpa [Sym.eval] using h), ite_eq_right h]
  · rw [hr _ _ hr15]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    exact BitVec.add_comm _ _

/-- **A row's end**: RBX plus `1`, R10 plus R11, then the next row (`L18`) or `b23`. -/
theorem rowEnd_spec (hS : ScalarAt k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b22Offset)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦
      st'.pc = (if BitVec.ult (reg st.data .rbx + 1#64) (reg st.data .rax) then
        Host.addrOf (k + b20Offset) else Host.addrOf (k + b23Offset)) ∧
      reg st'.data .rbx = reg st.data .rbx + 1#64 ∧
      reg st'.data .r10 = reg st.data .r10 + reg st.data .r11 ∧
      (∀ r, r ≠ .rbx → r ≠ .r10 → reg st'.data r = reg st.data r) ∧
      st'.data.dmem = st.data.dmem) st := by
  refine run_noneAcc hS.b22 g22.run (fun _ h ↦ by rw [g22_out.1] at h; cases h) g22_out.2.2.2.2 hpc
    fun st' hr hd hp ↦ ?_
  obtain ⟨hx, hrbx, hr10, hkeep, -⟩ := g22_out
  rw [hx] at hp
  have hadd : (Sym.bin .add .W64 (.reg .rbx) (.lit 1)).eval (Env.ofMachine st.data []) =
      reg st.data .rbx + 1#64 := add_eval st .rbx 1
  refine .done _ ⟨?_, (hr _ _ hrbx).trans hadd, ?_,
    fun r h1 h2 ↦ reg_of_keepsAll hr hkeep (by cases r <;> simp_all), hd⟩
  · simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, hadd] at hp
    rw [hp, hS.l18]
    by_cases h : BitVec.ult (reg st.data .rbx + 1#64) (reg st.data .rax)
    · rw [ite_eq_left (by simpa [Sym.eval] using h), ite_eq_left h]
    · rw [ite_eq_right (by simpa [Sym.eval] using h), ite_eq_right h, Nat.add_assoc, b22_next]
  · rw [hr _ _ hr10]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    exact BitVec.add_comm _ _

/-- **`b23`'s jump** to `L21`. -/
theorem rowsDone_spec (hS : ScalarAt k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b23Offset)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b3Offset) ∧
      (∀ r, reg st'.data r = reg st.data r) ∧ st'.data.dmem = st.data.dmem) st :=
  run_noneAcc hS.b23 g23.run (fun _ h ↦ by rw [g23_out.1] at h; cases h) (by rw [g23_out.2]; rfl) hpc
    fun st' hr hd hp ↦ .done _ ⟨by rw [g23_out.1] at hp; exact hp.trans hS.l21,
      fun r ↦ hr r (.reg r) (by rw [g23_out.2]; exact noneS_reg r), hd⟩

end

end ProverX64V3Clmul.Pool.FillEq
