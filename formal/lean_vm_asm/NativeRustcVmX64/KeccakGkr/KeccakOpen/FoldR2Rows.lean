module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.FoldRow
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.FoldAddress
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.ExecL
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.ExecS
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.ExecR2

/-! # `keccak_open`: round 2's first three rows -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm.Transcript (off)

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW}
  {m0 : MachineData} {cx : Cx} {rows : Array (Array EW)}

theorem row2_0 (hp : Placed code k) (h : PreOk a s c m0)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hA : cx.a = a) (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b21Offset))
    (hh : Row cx m0 rows 2 0 (varsOf m0 cx.sl 2 0) kS [] st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b26Offset) ∧
      Row cx m0 rows 2 1 (varsOf m0 cx.sl 2 0) K2 [] st'.data) st := by
  refine (row_run (t := 2) (i := 0) (vars := varsOf m0 cx.sl 2 0) (dst := 0)
    (ks0 := kS) (ks1 := (kCopy kS)) (ks2 := (kCopy K2)) (ks := K2)
    (ws0 := []) (ws1 := []) (ws2 := []) (ws := [])
    (ib := .r15) (sc := .r14) (lo0 := .rbx) (lo1 := .r12) (dr := .rbp) (s0 := 8) (so := 8)
    hp hcpy hmul h hA hrsz hrow (by decide) (by decide) (varsOf_ok cx (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    b21_in_code b22_in_code b23_in_code b24_in_code b25_in_code
    (by simp [b21]) (by simp [b22]) (by simp [b23]) (by simp [b24]) (by simp [b25])
    NativeRustcVmX64.Vm.KeccakOpen.b21_next NativeRustcVmX64.Vm.KeccakOpen.b22_next NativeRustcVmX64.Vm.KeccakOpen.b23_next NativeRustcVmX64.Vm.KeccakOpen.b24_next
    (label_of_infix hp b24_in_code rfl) x21 x22 x23 x24 x25
    f21 f22 f23 f24 f25 rfl rfl (by decide) (by decide) (by decide)
    (.tail _ (.head _)) (fun _ hk ↦ hk.get (r := .rbp) (v := P) (.head _)) hpc hh).mono
    fun st' ⟨hp', hh'⟩ ↦ ⟨hp'.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b25_next), hh'⟩

theorem row2_1 (hp : Placed code k) (h : PreOk a s c m0)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hA : cx.a = a) (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b26Offset))
    (hh : Row cx m0 rows 2 1 (varsOf m0 cx.sl 2 0) K2 [] st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b31Offset) ∧
      Row cx m0 rows 2 2 (varsOf m0 cx.sl 2 0) K2 w27 st'.data) st := by
  refine (row_run (t := 2) (i := 1) (vars := varsOf m0 cx.sl 2 0) (dst := 0)
    (ks0 := K2) (ks1 := (kCopy K2)) (ks2 := (kCopy K2)) (ks := K2)
    (ws0 := []) (ws1 := w26) (ws2 := w27) (ws := w27)
    (ib := .r15) (sc := .r14) (lo0 := .rbx) (lo1 := .r12) (dr := .rbp) (s0 := 1032) (so := 8)
    hp hcpy hmul h hA hrsz hrow (by decide) (by decide) (varsOf_ok cx (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    b26_in_code b27_in_code b28_in_code b29_in_code b30_in_code
    (by simp [b26]) (by simp [b27]) (by simp [b28]) (by simp [b29]) (by simp [b30])
    NativeRustcVmX64.Vm.KeccakOpen.b26_next NativeRustcVmX64.Vm.KeccakOpen.b27_next NativeRustcVmX64.Vm.KeccakOpen.b28_next NativeRustcVmX64.Vm.KeccakOpen.b29_next
    (label_of_infix hp b29_in_code rfl) x26 x27 x28 x29 x30
    f26 f27 f28 f29 f30 rfl rfl (by decide) (by decide) (by decide)
    (.tail _ (.head _)) (fun _ hk ↦ hk.get (r := .rbp) (v := P) (.head _)) hpc hh).mono
    fun st' ⟨hp', hh'⟩ ↦ ⟨hp'.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b30_next), hh'⟩

theorem row2_2 (hp : Placed code k) (h : PreOk a s c m0)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hA : cx.a = a) (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b31Offset))
    (hh : Row cx m0 rows 2 2 (varsOf m0 cx.sl 2 0) K2 w27 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b36Offset) ∧
      Row cx m0 rows 2 3 (varsOf m0 cx.sl 2 0) K2 W4 st'.data) st := by
  refine (row_run (t := 2) (i := 2) (vars := varsOf m0 cx.sl 2 0) (dst := 0)
    (ks0 := K2) (ks1 := (kCopy K2)) (ks2 := (kCopy K2)) (ks := K2)
    (ws0 := w27) (ws1 := w31) (ws2 := W4) (ws := W4)
    (ib := .r15) (sc := .r14) (lo0 := .rbx) (lo1 := .r12) (dr := .rbp) (s0 := 2048) (so := 0)
    hp hcpy hmul h hA hrsz hrow (by decide) (by decide) (varsOf_ok cx (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    b31_in_code b32_in_code b33_in_code b34_in_code b35_in_code
    (by simp [b31]) (by simp [b32]) (by simp [b33]) (by simp [b34]) (by simp [b35])
    NativeRustcVmX64.Vm.KeccakOpen.b31_next NativeRustcVmX64.Vm.KeccakOpen.b32_next NativeRustcVmX64.Vm.KeccakOpen.b33_next NativeRustcVmX64.Vm.KeccakOpen.b34_next
    (label_of_infix hp b34_in_code rfl) x31 x32 x33 x34 x35
    f31 f32 f33 f34 f35 rfl rfl (by decide) (by decide) (by decide)
    (.tail _ (.head _)) (fun _ hk ↦ hk.get (r := .rbp) (v := P) (.head _)) hpc hh).mono
    fun st' ⟨hp', hh'⟩ ↦ ⟨hp'.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b35_next), hh'⟩

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
