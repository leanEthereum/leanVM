module

public import NativeRustcVmX64.Field.Parts
public meta import NativeRustcVmX64.Field.Parts
public import NativeRustcVmX64.Field.RustSym
public import NativeRustcVmX64.Field.Frame
public meta import NativeRustcVmX64.Field.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.Clmul
public meta import Bridge.NativeRustcVmX64.Code.Vm.Clmul
public meta import NativeRustcVmX64.Field.RustSym

namespace NativeRustcVmX64.Field.Clmul

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Field NativeRustcVmX64.Vm.Clmul

set_option Elab.async false

-- Name the two reversed arguments and their low product to keep the symbolic trees small.
sym_part reverseLeft := exec (slice b0 0 98) (frameS 56)
sym_part reverseRight := exec (slice b0 98 17) (reverseLeft.out.setReg .r12 (some (.var 0)))
sym_part multiply := exec (slice b0 115 67) (reverseRight.out.setReg .rcx (some (.var 1)))
sym_part finish := exec (slice b0 182 30) (multiply.out.setReg .rsi (some (.var 2)))

public theorem left_reverse : (reverseLeft.out.reg .r12).map
    (fun v ↦ Lin.checkRev 64 v (.reg .rdi)) = some true := by native_decide

public theorem right_reverse : (reverseRight.out.reg .rcx).map
    (fun v ↦ Lin.checkRev 64 v (.reg .rsi)) = some true := by native_decide

public theorem reversed_product : (multiply.out.reg .rsi).map
    (fun v ↦ Lin.check 64 v (clmulLowS (.var 0) (.var 1))) = some true := by native_decide

public theorem low_word : (finish.out.reg .rax).map
    (fun v ↦ Lin.check 64 v (clmulLowS (.reg .rdi) (.reg .rsi))) = some true := by native_decide

public theorem high_word : (finish.out.reg .rdx).map
    (fun v ↦ Lin.check 64 v (shrS (revS (.var 2)) 1)) = some true := by native_decide

public theorem exits : reverseLeft.exit = .fall ∧ reverseRight.exit = .fall ∧
    multiply.exit = .fall ∧ finish.exit = .ret (.load 0 56 8) := by native_decide

public theorem lengths : (slice b0 0 98).length = 98 ∧ (slice b0 98 17).length = 17 ∧
    (slice b0 115 67).length = 67 ∧ 182 ≤ b0.length := by native_decide

public theorem finish_rsp : finish.out.reg .rsp = some (.ptr 0 64) := by native_decide
public theorem finish_keeps : keeps (frameS 56) finish.out = true := by native_decide
public theorem finish_mem : ∀ w ∈ finish.out.mem, w.r = 0 ∧ w.off + w.n ≤ 56 := by native_decide

end NativeRustcVmX64.Field.Clmul
