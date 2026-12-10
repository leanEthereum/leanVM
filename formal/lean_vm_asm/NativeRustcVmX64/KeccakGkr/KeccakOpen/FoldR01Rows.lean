module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.FoldRow
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.FoldAddress
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.ExecL
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.ExecS
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.ExecR01

/-! # `keccak_open`: rounds 0 and 1's rows -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm.Transcript (off)

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW}
  {m0 : MachineData} {cx : Cx} {rows : Array (Array EW)}

theorem row0 (hp : Placed code k) (h : PreOk a s c m0)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hA : cx.a = a) (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {i : Nat} (hi : i < 32) {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b6Offset))
    (hh : Row cx m0 rows 0 i (varsOf m0 cx.sl 0 i) kR [] st.data) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = (if i + 1 < 32 then Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b6Offset)
        else Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b12Offset)) ∧
      Row cx m0 rows 0 (i + 1) (varsOf m0 cx.sl 0 (i + 1)) kR [] st'.data) st := by
  refine (row_run (t := 0) (i := i) (vars := varsOf m0 cx.sl 0 i) (dst := 1024 * i)
    (ks0 := kR) (ks1 := kA) (ks2 := kA) (ks := kI)
    (ws0 := []) (ws1 := []) (ws2 := []) (ws := [])
    (ib := .r13) (sc := .r14) (lo0 := .rbx) (lo1 := .rbp) (dr := .r15) (s0 := 8) (so := 8)
    hp hcpy hmul h hA hrsz hrow (by decide) hi (varsOf_ok cx (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    b6_in_code b7_in_code b8_in_code b9_in_code b10_in_code
    (by simp [b6]) (by simp [b7]) (by simp [b8]) (by simp [b9]) (by simp [b10])
    NativeRustcVmX64.Vm.KeccakOpen.b6_next NativeRustcVmX64.Vm.KeccakOpen.b7_next NativeRustcVmX64.Vm.KeccakOpen.b8_next NativeRustcVmX64.Vm.KeccakOpen.b9_next
    (label_of_infix hp b9_in_code rfl) x6 x7 x8 x9 x10
    f6 f7 f8 f9 f10 (eval_srcA (by omega)) (eval_srcB0 (by omega))
    (by decide) (by decide) rfl (.tail _ (.tail _ (.head _)))
    (fun _ hk ↦ (hk.get (r := .r15) (v := P3) (.tail _ (.head _))).trans eval_P3)
    hpc hh).bind fun st1 ⟨hpc1, hh1⟩ ↦ ?_
  have hpc1' : st1.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b11Offset) := hpc1.trans (by
    rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b10_next)
  refine blk_run hp h hA (varsOf_ok cx (by decide)) (by decide) (by decide)
    b11_in_code (by simp [b11]) x11 f11 (ret := 0) nofun hpc1'
    hh1.mid hh1.known hh1.words fun st2 hpc2 _ hm2 hk2 _ hso2 ↦ ?_
  have htest := row_test (m0 := m0) (d := st1.data) (sl := cx.sl) (t := 0) (ret := 0) hi
    (by decide)
  have hpc2' : st2.pc = (if i + 1 < 32 then Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b6Offset)
      else Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b12Offset)) := by
    simpa only [PcOk, htest, decide_eq_true_eq, Nat.add_assoc, NativeRustcVmX64.Vm.KeccakOpen.b11_next,
      label_of_infix hp b6_in_code rfl] using hpc2
  exact .done _ ⟨hpc2', hm2, next_kR hk2, trivial, low64_rows h hh1.rows hso2,
    sc_keep h hh1.sc hso2 fun q hq ↦ touch64_safe h hq⟩

theorem row1 (hp : Placed code k) (h : PreOk a s c m0)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hA : cx.a = a) (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {i : Nat} (hi : i < 16) {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b14Offset))
    (hh : Row cx m0 rows 1 i (varsOf m0 cx.sl 1 i) kR [] st.data) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = (if i + 1 < 16 then Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b14Offset)
        else Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b20Offset)) ∧
      Row cx m0 rows 1 (i + 1) (varsOf m0 cx.sl 1 (i + 1)) kR [] st'.data) st := by
  refine (row_run (t := 1) (i := i) (vars := varsOf m0 cx.sl 1 i) (dst := 1024 * i)
    (ks0 := kR) (ks1 := kB) (ks2 := kB) (ks := kI)
    (ws0 := []) (ws1 := []) (ws2 := []) (ws := [])
    (ib := .r13) (sc := .r14) (lo0 := .rbp) (lo1 := .rbx) (dr := .r15) (s0 := 8) (so := 8)
    hp hcpy hmul h hA hrsz hrow (by decide) hi (varsOf_ok cx (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    b14_in_code b15_in_code b16_in_code b17_in_code b18_in_code
    (by simp [b14]) (by simp [b15]) (by simp [b16]) (by simp [b17]) (by simp [b18])
    NativeRustcVmX64.Vm.KeccakOpen.b14_next NativeRustcVmX64.Vm.KeccakOpen.b15_next NativeRustcVmX64.Vm.KeccakOpen.b16_next NativeRustcVmX64.Vm.KeccakOpen.b17_next
    (label_of_infix hp b17_in_code rfl) x14 x15 x16 x17 x18
    f14 f15 f16 f17 f18 (eval_srcA (by omega)) (eval_srcB1 (by omega))
    (by decide) (by decide) rfl (.tail _ (.tail _ (.head _)))
    (fun _ hk ↦ (hk.get (r := .r15) (v := P3) (.tail _ (.head _))).trans eval_P3)
    hpc hh).bind fun st1 ⟨hpc1, hh1⟩ ↦ ?_
  have hpc1' : st1.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b19Offset) := hpc1.trans (by
    rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b18_next)
  refine blk_run hp h hA (varsOf_ok cx (by decide)) (by decide) (by decide)
    b19_in_code (by simp [b19]) x19 f19 (ret := 0) nofun hpc1'
    hh1.mid hh1.known hh1.words fun st2 hpc2 _ hm2 hk2 _ hso2 ↦ ?_
  have htest := row_test (m0 := m0) (d := st1.data) (sl := cx.sl) (t := 1) (ret := 0) hi
    (by decide)
  have hpc2' : st2.pc = (if i + 1 < 16 then Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b14Offset)
      else Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b20Offset)) := by
    simpa only [PcOk, htest, decide_eq_true_eq, Nat.add_assoc, NativeRustcVmX64.Vm.KeccakOpen.b19_next,
      label_of_infix hp b14_in_code rfl] using hpc2
  exact .done _ ⟨hpc2', hm2, next_kR hk2, trivial, low64_rows h hh1.rows hso2,
    sc_keep h hh1.sc hso2 fun q hq ↦ touch64_safe h hq⟩

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
