module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.FoldR2Rows

/-! # `keccak_open`: round 2's last five rows -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm.Transcript (off)

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW}
  {m0 : MachineData} {cx : Cx} {rows : Array (Array EW)}

theorem row2_3 (hp : Placed code k) (h : PreOk a s c m0)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hA : cx.a = a) (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b36Offset))
    (hh : Row cx m0 rows 2 3 (varsOf m0 cx.sl 2 0) K2 W4 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b41Offset) ∧
      Row cx m0 rows 2 4 (varsOf m0 cx.sl 2 0) K2 W4 st'.data) st := by
  refine (row_run (t := 2) (i := 3) (vars := varsOf m0 cx.sl 2 0) (dst := 0)
    (ks0 := K2) (ks1 := (kCopy K2)) (ks2 := (kCopy K2)) (ks := K2)
    (ws0 := W4) (ws1 := W4) (ws2 := W4) (ws := W4)
    (ib := .r15) (sc := .r14) (lo0 := .rbx) (lo1 := .r12) (dr := .rbp) (s0 := 3072) (so := 0)
    hp hcpy hmul h hA hrsz hrow (by decide) (by decide) (varsOf_ok cx (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    b36_in_code b37_in_code b38_in_code b39_in_code b40_in_code
    (by simp [b36]) (by simp [b37]) (by simp [b38]) (by simp [b39]) (by simp [b40])
    NativeRustcVmX64.Vm.KeccakOpen.b36_next NativeRustcVmX64.Vm.KeccakOpen.b37_next NativeRustcVmX64.Vm.KeccakOpen.b38_next NativeRustcVmX64.Vm.KeccakOpen.b39_next
    (label_of_infix hp b39_in_code rfl) x36 x37 x38 x39 x40
    f36 f37 f38 f39 f40 rfl rfl (by decide) (by decide) (by decide)
    (.tail _ (.head _)) (fun _ hk ↦ hk.get (r := .rbp) (v := P) (.head _)) hpc hh).mono
    fun st' ⟨hp', hh'⟩ ↦ ⟨hp'.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b40_next), hh'⟩

theorem row2_4 (hp : Placed code k) (h : PreOk a s c m0)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hA : cx.a = a) (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b41Offset))
    (hh : Row cx m0 rows 2 4 (varsOf m0 cx.sl 2 0) K2 W4 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b46Offset) ∧
      Row cx m0 rows 2 5 (varsOf m0 cx.sl 2 0) K2 W4 st'.data) st := by
  refine (row_run (t := 2) (i := 4) (vars := varsOf m0 cx.sl 2 0) (dst := 0)
    (ks0 := K2) (ks1 := (kCopy K2)) (ks2 := (kCopy K2)) (ks := K2)
    (ws0 := W4) (ws1 := W4) (ws2 := W4) (ws := W4)
    (ib := .r15) (sc := .r14) (lo0 := .rbx) (lo1 := .r12) (dr := .rbp) (s0 := 4096) (so := 0)
    hp hcpy hmul h hA hrsz hrow (by decide) (by decide) (varsOf_ok cx (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    b41_in_code b42_in_code b43_in_code b44_in_code b45_in_code
    (by simp [b41]) (by simp [b42]) (by simp [b43]) (by simp [b44]) (by simp [b45])
    NativeRustcVmX64.Vm.KeccakOpen.b41_next NativeRustcVmX64.Vm.KeccakOpen.b42_next NativeRustcVmX64.Vm.KeccakOpen.b43_next NativeRustcVmX64.Vm.KeccakOpen.b44_next
    (label_of_infix hp b44_in_code rfl) x41 x42 x43 x44 x45
    f41 f42 f43 f44 f45 rfl rfl (by decide) (by decide) (by decide)
    (.tail _ (.head _)) (fun _ hk ↦ hk.get (r := .rbp) (v := P) (.head _)) hpc hh).mono
    fun st' ⟨hp', hh'⟩ ↦ ⟨hp'.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b45_next), hh'⟩

theorem row2_5 (hp : Placed code k) (h : PreOk a s c m0)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hA : cx.a = a) (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b46Offset))
    (hh : Row cx m0 rows 2 5 (varsOf m0 cx.sl 2 0) K2 W4 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b51Offset) ∧
      Row cx m0 rows 2 6 (varsOf m0 cx.sl 2 0) K2 W4 st'.data) st := by
  refine (row_run (t := 2) (i := 5) (vars := varsOf m0 cx.sl 2 0) (dst := 0)
    (ks0 := K2) (ks1 := (kCopy K2)) (ks2 := (kCopy K2)) (ks := K2)
    (ws0 := W4) (ws1 := W4) (ws2 := W4) (ws := W4)
    (ib := .r15) (sc := .r14) (lo0 := .rbx) (lo1 := .r12) (dr := .rbp) (s0 := 5128) (so := 8)
    hp hcpy hmul h hA hrsz hrow (by decide) (by decide) (varsOf_ok cx (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    b46_in_code b47_in_code b48_in_code b49_in_code b50_in_code
    (by simp [b46]) (by simp [b47]) (by simp [b48]) (by simp [b49]) (by simp [b50])
    NativeRustcVmX64.Vm.KeccakOpen.b46_next NativeRustcVmX64.Vm.KeccakOpen.b47_next NativeRustcVmX64.Vm.KeccakOpen.b48_next NativeRustcVmX64.Vm.KeccakOpen.b49_next
    (label_of_infix hp b49_in_code rfl) x46 x47 x48 x49 x50
    f46 f47 f48 f49 f50 rfl rfl (by decide) (by decide) (by decide)
    (.tail _ (.head _)) (fun _ hk ↦ hk.get (r := .rbp) (v := P) (.head _)) hpc hh).mono
    fun st' ⟨hp', hh'⟩ ↦ ⟨hp'.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b50_next), hh'⟩

theorem row2_6 (hp : Placed code k) (h : PreOk a s c m0)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hA : cx.a = a) (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b51Offset))
    (hh : Row cx m0 rows 2 6 (varsOf m0 cx.sl 2 0) K2 W4 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b56Offset) ∧
      Row cx m0 rows 2 7 (varsOf m0 cx.sl 2 0) K2 W4 st'.data) st := by
  refine (row_run (t := 2) (i := 6) (vars := varsOf m0 cx.sl 2 0) (dst := 0)
    (ks0 := K2) (ks1 := (kCopy K2)) (ks2 := (kCopy K2)) (ks := K2)
    (ws0 := W4) (ws1 := W4) (ws2 := W4) (ws := W4)
    (ib := .r15) (sc := .r14) (lo0 := .rbx) (lo1 := .r12) (dr := .rbp) (s0 := 6152) (so := 8)
    hp hcpy hmul h hA hrsz hrow (by decide) (by decide) (varsOf_ok cx (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    b51_in_code b52_in_code b53_in_code b54_in_code b55_in_code
    (by simp [b51]) (by simp [b52]) (by simp [b53]) (by simp [b54]) (by simp [b55])
    NativeRustcVmX64.Vm.KeccakOpen.b51_next NativeRustcVmX64.Vm.KeccakOpen.b52_next NativeRustcVmX64.Vm.KeccakOpen.b53_next NativeRustcVmX64.Vm.KeccakOpen.b54_next
    (label_of_infix hp b54_in_code rfl) x51 x52 x53 x54 x55
    f51 f52 f53 f54 f55 rfl rfl (by decide) (by decide) (by decide)
    (.tail _ (.head _)) (fun _ hk ↦ hk.get (r := .rbp) (v := P) (.head _)) hpc hh).mono
    fun st' ⟨hp', hh'⟩ ↦ ⟨hp'.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b55_next), hh'⟩

theorem row2_7 (hp : Placed code k) (h : PreOk a s c m0)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hA : cx.a = a) (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b56Offset))
    (hh : Row cx m0 rows 2 7 (varsOf m0 cx.sl 2 0) K2 W4 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b61Offset) ∧
      Row cx m0 rows 2 8 (varsOf m0 cx.sl 2 0) K2 W4 st'.data) st := by
  refine (row_run (t := 2) (i := 7) (vars := varsOf m0 cx.sl 2 0) (dst := 0)
    (ks0 := K2) (ks1 := (kCopy K2)) (ks2 := (kCopy K2)) (ks := K2)
    (ws0 := W4) (ws1 := W4) (ws2 := W4) (ws := W4)
    (ib := .r15) (sc := .r14) (lo0 := .rbx) (lo1 := .r12) (dr := .rbp) (s0 := 7168) (so := 0)
    hp hcpy hmul h hA hrsz hrow (by decide) (by decide) (varsOf_ok cx (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    b56_in_code b57_in_code b58_in_code b59_in_code b60_in_code
    (by simp [b56]) (by simp [b57]) (by simp [b58]) (by simp [b59]) (by simp [b60])
    NativeRustcVmX64.Vm.KeccakOpen.b56_next NativeRustcVmX64.Vm.KeccakOpen.b57_next NativeRustcVmX64.Vm.KeccakOpen.b58_next NativeRustcVmX64.Vm.KeccakOpen.b59_next
    (label_of_infix hp b59_in_code rfl) x56 x57 x58 x59 x60
    f56 f57 f58 f59 f60 rfl rfl (by decide) (by decide) (by decide)
    (.tail _ (.head _)) (fun _ hk ↦ hk.get (r := .rbp) (v := P) (.head _)) hpc hh).mono
    fun st' ⟨hp', hh'⟩ ↦ ⟨hp'.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b60_next), hh'⟩

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
