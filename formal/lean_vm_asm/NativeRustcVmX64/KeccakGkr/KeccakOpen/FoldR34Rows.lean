module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.FoldRow
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.FoldAddress
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.ExecL
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.ExecS
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.ExecR35

/-! # `keccak_open`: rounds 3 and 4's rows -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm.Transcript (off)

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW}
  {m0 : MachineData} {cx : Cx} {rows : Array (Array EW)}

theorem row3_0 (hp : Placed code k) (h : PreOk a s c m0)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hA : cx.a = a) (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b62Offset))
    (hh : Row cx m0 rows 3 0 (varsOf m0 cx.sl 3 0) K2 W4 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b67Offset) ∧
      Row cx m0 rows 3 1 (varsOf m0 cx.sl 3 0) K2 W4 st'.data) st := by
  refine (row_run (t := 3) (i := 0) (vars := varsOf m0 cx.sl 3 0) (dst := 0)
    (ks0 := K2) (ks1 := (kCopy K2)) (ks2 := (kCopy K2)) (ks := K2)
    (ws0 := W4) (ws1 := W4) (ws2 := W4) (ws := W4)
    (ib := .r15) (sc := .r14) (lo0 := .rbx) (lo1 := .r12) (dr := .rbp) (s0 := 8) (so := 8)
    hp hcpy hmul h hA hrsz hrow (by decide) (by decide) (varsOf_ok cx (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    b62_in_code b63_in_code b64_in_code b65_in_code b66_in_code
    (by simp [b62]) (by simp [b63]) (by simp [b64]) (by simp [b65]) (by simp [b66])
    NativeRustcVmX64.Vm.KeccakOpen.b62_next NativeRustcVmX64.Vm.KeccakOpen.b63_next NativeRustcVmX64.Vm.KeccakOpen.b64_next NativeRustcVmX64.Vm.KeccakOpen.b65_next
    (label_of_infix hp b65_in_code rfl) x62 x63 x64 x65 x66
    f62 f63 f64 f65 f66 rfl rfl (by decide) (by decide) (by decide)
    (.tail _ (.head _)) (fun _ hk ↦ hk.get (r := .rbp) (v := P) (.head _)) hpc hh).mono
    fun st' ⟨hp', hh'⟩ ↦ ⟨hp'.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b66_next), hh'⟩

theorem row3_1 (hp : Placed code k) (h : PreOk a s c m0)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hA : cx.a = a) (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b67Offset))
    (hh : Row cx m0 rows 3 1 (varsOf m0 cx.sl 3 0) K2 W4 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b72Offset) ∧
      Row cx m0 rows 3 2 (varsOf m0 cx.sl 3 0) K2 W4 st'.data) st := by
  refine (row_run (t := 3) (i := 1) (vars := varsOf m0 cx.sl 3 0) (dst := 0)
    (ks0 := K2) (ks1 := (kCopy K2)) (ks2 := (kCopy K2)) (ks := K2)
    (ws0 := W4) (ws1 := W4) (ws2 := W4) (ws := W4)
    (ib := .r15) (sc := .r14) (lo0 := .rbx) (lo1 := .r12) (dr := .rbp) (s0 := 1032) (so := 8)
    hp hcpy hmul h hA hrsz hrow (by decide) (by decide) (varsOf_ok cx (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    b67_in_code b68_in_code b69_in_code b70_in_code b71_in_code
    (by simp [b67]) (by simp [b68]) (by simp [b69]) (by simp [b70]) (by simp [b71])
    NativeRustcVmX64.Vm.KeccakOpen.b67_next NativeRustcVmX64.Vm.KeccakOpen.b68_next NativeRustcVmX64.Vm.KeccakOpen.b69_next NativeRustcVmX64.Vm.KeccakOpen.b70_next
    (label_of_infix hp b70_in_code rfl) x67 x68 x69 x70 x71
    f67 f68 f69 f70 f71 rfl rfl (by decide) (by decide) (by decide)
    (.tail _ (.head _)) (fun _ hk ↦ hk.get (r := .rbp) (v := P) (.head _)) hpc hh).mono
    fun st' ⟨hp', hh'⟩ ↦ ⟨hp'.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b71_next), hh'⟩

theorem row3_2 (hp : Placed code k) (h : PreOk a s c m0)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hA : cx.a = a) (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b72Offset))
    (hh : Row cx m0 rows 3 2 (varsOf m0 cx.sl 3 0) K2 W4 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b77Offset) ∧
      Row cx m0 rows 3 3 (varsOf m0 cx.sl 3 0) K2 W4 st'.data) st := by
  refine (row_run (t := 3) (i := 2) (vars := varsOf m0 cx.sl 3 0) (dst := 0)
    (ks0 := K2) (ks1 := (kCopy K2)) (ks2 := (kCopy K2)) (ks := K2)
    (ws0 := W4) (ws1 := W4) (ws2 := W4) (ws := W4)
    (ib := .r15) (sc := .r14) (lo0 := .rbx) (lo1 := .r12) (dr := .rbp) (s0 := 2048) (so := 0)
    hp hcpy hmul h hA hrsz hrow (by decide) (by decide) (varsOf_ok cx (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    b72_in_code b73_in_code b74_in_code b75_in_code b76_in_code
    (by simp [b72]) (by simp [b73]) (by simp [b74]) (by simp [b75]) (by simp [b76])
    NativeRustcVmX64.Vm.KeccakOpen.b72_next NativeRustcVmX64.Vm.KeccakOpen.b73_next NativeRustcVmX64.Vm.KeccakOpen.b74_next NativeRustcVmX64.Vm.KeccakOpen.b75_next
    (label_of_infix hp b75_in_code rfl) x72 x73 x74 x75 x76
    f72 f73 f74 f75 f76 rfl rfl (by decide) (by decide) (by decide)
    (.tail _ (.head _)) (fun _ hk ↦ hk.get (r := .rbp) (v := P) (.head _)) hpc hh).mono
    fun st' ⟨hp', hh'⟩ ↦ ⟨hp'.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b76_next), hh'⟩

theorem row3_3 (hp : Placed code k) (h : PreOk a s c m0)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hA : cx.a = a) (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b77Offset))
    (hh : Row cx m0 rows 3 3 (varsOf m0 cx.sl 3 0) K2 W4 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b82Offset) ∧
      Row cx m0 rows 3 4 (varsOf m0 cx.sl 3 0) K2 W4 st'.data) st := by
  refine (row_run (t := 3) (i := 3) (vars := varsOf m0 cx.sl 3 0) (dst := 0)
    (ks0 := K2) (ks1 := (kCopy K2)) (ks2 := (kCopy K2)) (ks := K2)
    (ws0 := W4) (ws1 := W4) (ws2 := W4) (ws := W4)
    (ib := .r15) (sc := .r14) (lo0 := .rbx) (lo1 := .r12) (dr := .rbp) (s0 := 3072) (so := 0)
    hp hcpy hmul h hA hrsz hrow (by decide) (by decide) (varsOf_ok cx (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    b77_in_code b78_in_code b79_in_code b80_in_code b81_in_code
    (by simp [b77]) (by simp [b78]) (by simp [b79]) (by simp [b80]) (by simp [b81])
    NativeRustcVmX64.Vm.KeccakOpen.b77_next NativeRustcVmX64.Vm.KeccakOpen.b78_next NativeRustcVmX64.Vm.KeccakOpen.b79_next NativeRustcVmX64.Vm.KeccakOpen.b80_next
    (label_of_infix hp b80_in_code rfl) x77 x78 x79 x80 x81
    f77 f78 f79 f80 f81 rfl rfl (by decide) (by decide) (by decide)
    (.tail _ (.head _)) (fun _ hk ↦ hk.get (r := .rbp) (v := P) (.head _)) hpc hh).mono
    fun st' ⟨hp', hh'⟩ ↦ ⟨hp'.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b81_next), hh'⟩

theorem row4_0 (hp : Placed code k) (h : PreOk a s c m0)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hA : cx.a = a) (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b83Offset))
    (hh : Row cx m0 rows 4 0 (varsOf m0 cx.sl 4 0) K2 W4 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b88Offset) ∧
      Row cx m0 rows 4 1 (varsOf m0 cx.sl 4 0) K2 W4 st'.data) st := by
  refine (row_run (t := 4) (i := 0) (vars := varsOf m0 cx.sl 4 0) (dst := 0)
    (ks0 := K2) (ks1 := (kCopy K2)) (ks2 := (kCopy K2)) (ks := K2)
    (ws0 := W4) (ws1 := W4) (ws2 := W4) (ws := W4)
    (ib := .r15) (sc := .r14) (lo0 := .rbx) (lo1 := .r12) (dr := .rbp) (s0 := 8) (so := 8)
    hp hcpy hmul h hA hrsz hrow (by decide) (by decide) (varsOf_ok cx (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    b83_in_code b84_in_code b85_in_code b86_in_code b87_in_code
    (by simp [b83]) (by simp [b84]) (by simp [b85]) (by simp [b86]) (by simp [b87])
    NativeRustcVmX64.Vm.KeccakOpen.b83_next NativeRustcVmX64.Vm.KeccakOpen.b84_next NativeRustcVmX64.Vm.KeccakOpen.b85_next NativeRustcVmX64.Vm.KeccakOpen.b86_next
    (label_of_infix hp b86_in_code rfl) x83 x84 x85 x86 x87
    f83 f84 f85 f86 f87 rfl rfl (by decide) (by decide) (by decide)
    (.tail _ (.head _)) (fun _ hk ↦ hk.get (r := .rbp) (v := P) (.head _)) hpc hh).mono
    fun st' ⟨hp', hh'⟩ ↦ ⟨hp'.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b87_next), hh'⟩

theorem row4_1 (hp : Placed code k) (h : PreOk a s c m0)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hA : cx.a = a) (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b88Offset))
    (hh : Row cx m0 rows 4 1 (varsOf m0 cx.sl 4 0) K2 W4 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b93Offset) ∧
      Row cx m0 rows 4 2 (varsOf m0 cx.sl 4 0) K2 W4 st'.data) st := by
  refine (row_run (t := 4) (i := 1) (vars := varsOf m0 cx.sl 4 0) (dst := 0)
    (ks0 := K2) (ks1 := (kCopy K2)) (ks2 := (kCopy K2)) (ks := K2)
    (ws0 := W4) (ws1 := W4) (ws2 := W4) (ws := W4)
    (ib := .r15) (sc := .r14) (lo0 := .rbx) (lo1 := .r12) (dr := .rbp) (s0 := 1032) (so := 8)
    hp hcpy hmul h hA hrsz hrow (by decide) (by decide) (varsOf_ok cx (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    b88_in_code b89_in_code b90_in_code b91_in_code b92_in_code
    (by simp [b88]) (by simp [b89]) (by simp [b90]) (by simp [b91]) (by simp [b92])
    NativeRustcVmX64.Vm.KeccakOpen.b88_next NativeRustcVmX64.Vm.KeccakOpen.b89_next NativeRustcVmX64.Vm.KeccakOpen.b90_next NativeRustcVmX64.Vm.KeccakOpen.b91_next
    (label_of_infix hp b91_in_code rfl) x88 x89 x90 x91 x92
    f88 f89 f90 f91 f92 rfl rfl (by decide) (by decide) (by decide)
    (.tail _ (.head _)) (fun _ hk ↦ hk.get (r := .rbp) (v := P) (.head _)) hpc hh).mono
    fun st' ⟨hp', hh'⟩ ↦ ⟨hp'.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b92_next), hh'⟩

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
