module

public import ProverAsm.Commit.X64.StandardTablesExec
public meta import ProverAsm.Commit.X64.StandardTablesExec

/-!
# `standard`'s tables' loop, part 0 (`b62` to `b80`), run by the symbolic executor
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_part u62 := exec b62 (slotS .r9 440)
sym_part u63 := exec b63 frameV
sym_part u64 := exec b64 frameV
sym_part u66 := exec b66 frameV
sym_part u67 := exec b67 (vin .mm0 frameV)
sym_part u73 := exec b73 lanesS
sym_part u74 := exec b74 (wideS wide0 (-8))
sym_part u75 := exec b75 redS
sym_part u76 := exec b76 frameV
sym_part u78 := exec b78 frameV
sym_part u79 := exec b79 frameV
sym_part u80 := exec b80 (wordS .rdx)

public section

theorem u62_exit : u62.exit = .cond (.cmp .eq .W64 (.bin .add .W64 (.lit 8) (.reg .r9)) (.lit 2048)) label_66 := by decide +kernel
theorem u62_regs : u62.out.reg .rcx = some (.bin .add .W64 (.reg .rcx) (.lit 1)) ∧ u62.out.reg .rdx = some (.load 0 40 8) ∧ u62.out.reg .rsp = some (.ptr 0 8) ∧ u62.out.reg .r9 = some (.bin .add .W64 (.lit 8) (.reg .r9)) ∧ ∀ r ∈ [.rax, .rbx, .rsi, .rdi, .rbp, .r8, .r10, .r11, .r12, .r13, .r14, .r15], u62.out.reg r = some (.reg r) := by decide +kernel
theorem u62_mem : u62.out.mem = [⟨1, 0, 8, (.reg .r12)⟩] := by decide +kernel
theorem u62_vk : ∀ r ∈ [RegMm.mm11, .mm12], u62.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u63_exit : u63.exit = .cond (.not (.cmp .ult .W64 (.reg .rdx) (.lit 3))) label_54 := by decide +kernel
theorem u63_regs : u63.out.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u63.out.reg r = some (.reg r) := by decide +kernel
theorem u63_mem : u63.out.mem = [] := by decide +kernel
theorem u63_vk : ∀ r ∈ [RegMm.mm11, .mm12], u63.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u64_exit : u64.exit = .jump label_64 := by decide +kernel
theorem u64_regs : u64.out.reg .rax = some (.lit 0) ∧ u64.out.reg .rdx = some (.bin .add .W64 (.reg .r15) (.lit 8)) ∧ u64.out.reg .rsp = some (.ptr 0 8) ∧ u64.out.reg .r12 = some (.lit 0) ∧ ∀ r ∈ [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15], u64.out.reg r = some (.reg r) := by decide +kernel
theorem u64_mem : u64.out.mem = [] := by decide +kernel
theorem u64_vk : ∀ r ∈ [RegMm.mm11, .mm12], u64.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u66_exit : u66.exit = .cond (.not (.cmp .ult .W64 (.reg .rdx) (.lit 15))) label_56 := by decide +kernel
theorem u66_regs : u66.out.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u66.out.reg r = some (.reg r) := by decide +kernel
theorem u66_mem : u66.out.mem = [] := by decide +kernel
theorem u66_vregs : u66.out.vreg .mm0 = some [(.reg .rcx)] := by decide +kernel
theorem u66_vk : ∀ r ∈ [RegMm.mm11, .mm12], u66.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u67_exit : u67.exit = .jump label_60 := by decide +kernel
theorem u67_regs : u67.out.reg .rsp = some (.ptr 0 8) ∧ u67.out.reg .r12 = some (.lit 0) ∧ u67.out.reg .r13 = some (.lit 0) ∧ ∀ r ∈ [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15], u67.out.reg r = some (.reg r) := by decide +kernel
theorem u67_mem : u67.out.mem = [] := by decide +kernel
theorem u67_vk : ∀ r ∈ [RegMm.mm11, .mm12], u67.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u73_exit : u73.exit = .fall := by decide +kernel
theorem u73_regs : u73.out.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u73.out.reg r = some (.reg r) := by decide +kernel
theorem u73_mem : u73.out.mem = [] := by decide +kernel
theorem u73_vregs : u73.out.vreg .mm2 = some [(.reg .r13), (.bin .or .W64 (.reg .r13) (.lit 1)), (.bin .or .W64 (.reg .r13) (.lit 2)), (.bin .or .W64 (.reg .r13) (.lit 3))] ∧ u73.out.vreg .mm0 = some [(.vreg .mm0 0), (.vreg .mm0 0), (.vreg .mm0 0), (.vreg .mm0 0)] ∧ u73.out.vreg .mm1 = some [(.reg .r12)] := by decide +kernel
theorem u73_vk : ∀ r ∈ [RegMm.mm11, .mm12], u73.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u74_exit : u74.exit = .cond (.not (.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 4) (.reg .r13)))) label_61 := by decide +kernel
theorem u74_regs : u74.out.reg .r13 = some (.bin .add .W64 (.lit 4) (.reg .r13)) ∧ ∀ r ∈ [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15], u74.out.reg r = some (.reg r) := by decide +kernel
theorem u74_mem : u74.out.mem = [] := by decide +kernel
theorem u75_exit : u75.exit = .cond (.not (.cmp .eq .W64 (.load 0 32 8) (.load 0 88 8))) label_64 := by decide +kernel
theorem u75_regs : u75.out.reg .rax = some (.load 0 88 8) ∧ u75.out.reg .rdx = some (.load 0 80 8) ∧ u75.out.reg .rsp = some (.ptr 0 8) ∧ u75.out.reg .r12 = some red4 ∧ u75.out.reg .r14 = some (.load 0 88 8) ∧ ∀ r ∈ [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15], u75.out.reg r = some (.reg r) := by decide +kernel
theorem u75_mem : u75.out.mem = [] := by decide +kernel
theorem u75_vk : ∀ r ∈ [RegMm.mm11, .mm12], u75.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u76_exit : u76.exit = .jump label_51 := by decide +kernel
theorem u76_regs : u76.out.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u76.out.reg r = some (.reg r) := by decide +kernel
theorem u76_mem : u76.out.mem = [] := by decide +kernel
theorem u76_vk : ∀ r ∈ [RegMm.mm11, .mm12], u76.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u78_exit : u78.exit = .cond (.cmp .eq .W64 (.bin .add .W64 (.lit 8) (.reg .rdx)) (.reg .r8)) label_51 := by decide +kernel
theorem u78_regs : u78.out.reg .rax = some (.bin .add .W64 (.reg .rax) (.lit 1)) ∧ u78.out.reg .rdx = some (.bin .add .W64 (.lit 8) (.reg .rdx)) ∧ u78.out.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u78.out.reg r = some (.reg r) := by decide +kernel
theorem u78_mem : u78.out.mem = [] := by decide +kernel
theorem u78_vk : ∀ r ∈ [RegMm.mm11, .mm12], u78.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u79_exit : u79.exit = .cond (.not (.cmp .bit .W64 (.reg .rcx) (.reg .rax))) label_63 := by decide +kernel
theorem u79_regs : u79.out.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u79.out.reg r = some (.reg r) := by decide +kernel
theorem u79_mem : u79.out.mem = [] := by decide +kernel
theorem u79_vk : ∀ r ∈ [RegMm.mm11, .mm12], u79.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u80_exit : u80.exit = .jump label_63 := by decide +kernel
theorem u80_regs : u80.out.reg .rdx = some (.ptr 0 0) ∧ u80.out.reg .r12 = some (.bin .xor .W64 (.reg .r12) (.load 0 0 8)) ∧ ∀ r ∈ [.rax, .rbx, .rcx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15], u80.out.reg r = some (.reg r) := by decide +kernel
theorem u80_mem : u80.out.mem = [] := by decide +kernel
theorem u80_vk : ∀ r ∈ [RegMm.mm11, .mm12], u80.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u67_mm0 : u67.out.vreg .mm0 = some (mkLanes 8 (Sym.vreg .mm0)) := by decide +kernel
theorem u74_vregs : u74.out.vreg .mm1 = some ((List.range 4).map acc4) ∧
    u74.out.vreg .mm2 = some ((List.range 4).map fun j => .bin .add .W64 (.vreg .mm12 j) (.vreg .mm2 j)) ∧
    ∀ r ∈ [RegMm.mm0, .mm11, .mm12], u74.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel

end

end ProverAsm.Commit.X64.Standard
