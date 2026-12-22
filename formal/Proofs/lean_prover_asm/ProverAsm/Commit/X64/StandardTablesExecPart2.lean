module

public import ProverAsm.Commit.X64.StandardTablesExec
public meta import ProverAsm.Commit.X64.StandardTablesExec

/-!
# `standard`'s tables' loop, part 2 (`b108` to `b126`), run by the symbolic executor
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_part u108 := exec b108 (slotS .rbp 4536)
sym_part u109 := exec b109 frameV
sym_part u110 := exec b110 frameV
sym_part u112 := exec b112 frameV
sym_part u113 := exec b113 (vin .mm0 frameV)
sym_part u119 := exec b119 lanesS
sym_part u120 := exec b120 (wideS wide2 0)
sym_part u121 := exec b121 redS
sym_part u122 := exec b122 frameV
sym_part u124 := exec b124 frameV
sym_part u125 := exec b125 frameV
sym_part u126 := exec b126 (wordS .rbx)

public section

theorem u108_exit : u108.exit = .cond (.cmp .eq .W64 (.bin .add .W64 (.lit 8) (.reg .rbp)) (.lit 2048)) label_47 := by decide +kernel
theorem u108_regs : u108.out.reg .rcx = some (.bin .add .W64 (.reg .rcx) (.lit 1)) ∧ u108.out.reg .rsp = some (.ptr 0 8) ∧ u108.out.reg .rbp = some (.bin .add .W64 (.lit 8) (.reg .rbp)) ∧ ∀ r ∈ [.rax, .rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u108.out.reg r = some (.reg r) := by decide +kernel
theorem u108_mem : u108.out.mem = [⟨1, 0, 8, (.reg .rax)⟩] := by decide +kernel
theorem u108_vk : ∀ r ∈ [RegMm.mm11, .mm12], u108.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u109_exit : u109.exit = .cond (.not (.cmp .ult .W64 (.load 0 120 8) (.lit 24))) label_88 := by decide +kernel
theorem u109_regs : u109.out.reg .rax = some (.load 0 120 8) ∧ u109.out.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u109.out.reg r = some (.reg r) := by decide +kernel
theorem u109_mem : u109.out.mem = [] := by decide +kernel
theorem u109_vk : ∀ r ∈ [RegMm.mm11, .mm12], u109.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u110_exit : u110.exit = .jump label_98 := by decide +kernel
theorem u110_regs : u110.out.reg .rax = some (.lit 0) ∧ u110.out.reg .rbx = some (.reg .rdi) ∧ u110.out.reg .rdx = some (.lit 0) ∧ u110.out.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ [.rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u110.out.reg r = some (.reg r) := by decide +kernel
theorem u110_mem : u110.out.mem = [] := by decide +kernel
theorem u110_vk : ∀ r ∈ [RegMm.mm11, .mm12], u110.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u112_exit : u112.exit = .cond (.not (.cmp .ult .W64 (.reg .rax) (.lit 120))) label_90 := by decide +kernel
theorem u112_regs : u112.out.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u112.out.reg r = some (.reg r) := by decide +kernel
theorem u112_mem : u112.out.mem = [] := by decide +kernel
theorem u112_vregs : u112.out.vreg .mm0 = some [(.reg .rcx)] := by decide +kernel
theorem u112_vk : ∀ r ∈ [RegMm.mm11, .mm12], u112.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u113_exit : u113.exit = .jump label_94 := by decide +kernel
theorem u113_regs : u113.out.reg .rax = some (.lit 0) ∧ u113.out.reg .rsp = some (.ptr 0 8) ∧ u113.out.reg .r14 = some (.lit 0) ∧ ∀ r ∈ [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15], u113.out.reg r = some (.reg r) := by decide +kernel
theorem u113_mem : u113.out.mem = [] := by decide +kernel
theorem u113_vk : ∀ r ∈ [RegMm.mm11, .mm12], u113.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u119_exit : u119.exit = .fall := by decide +kernel
theorem u119_regs : u119.out.reg .rax = some (.load 0 104 8) ∧ u119.out.reg .rdx = some (.load 0 272 8) ∧ u119.out.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u119.out.reg r = some (.reg r) := by decide +kernel
theorem u119_mem : u119.out.mem = [] := by decide +kernel
theorem u119_vregs : u119.out.vreg .mm2 = some [(.reg .r14), (.bin .or .W64 (.reg .r14) (.lit 1)), (.bin .or .W64 (.reg .r14) (.lit 2)), (.bin .or .W64 (.reg .r14) (.lit 3))] ∧ u119.out.vreg .mm0 = some [(.vreg .mm0 0), (.vreg .mm0 0), (.vreg .mm0 0), (.vreg .mm0 0)] ∧ u119.out.vreg .mm1 = some [(.reg .rax)] := by decide +kernel
theorem u119_vk : ∀ r ∈ [RegMm.mm11, .mm12], u119.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u120_exit : u120.exit = .cond (.not (.cmp .eq .W64 (.reg .rdx) (.bin .add .W64 (.lit 4) (.reg .r14)))) label_95 := by decide +kernel
theorem u120_regs : u120.out.reg .r14 = some (.bin .add .W64 (.lit 4) (.reg .r14)) ∧ ∀ r ∈ [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15], u120.out.reg r = some (.reg r) := by decide +kernel
theorem u120_mem : u120.out.mem = [] := by decide +kernel
theorem u121_exit : u121.exit = .cond (.not (.cmp .eq .W64 (.load 0 56 8) (.reg .r10))) label_98 := by decide +kernel
theorem u121_regs : u121.out.reg .rax = some red4 ∧ u121.out.reg .rbx = some (.load 0 40 8) ∧ u121.out.reg .rdx = some (.reg .r10) ∧ u121.out.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ [.rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u121.out.reg r = some (.reg r) := by decide +kernel
theorem u121_mem : u121.out.mem = [] := by decide +kernel
theorem u121_vk : ∀ r ∈ [RegMm.mm11, .mm12], u121.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u122_exit : u122.exit = .jump label_85 := by decide +kernel
theorem u122_regs : u122.out.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u122.out.reg r = some (.reg r) := by decide +kernel
theorem u122_mem : u122.out.mem = [] := by decide +kernel
theorem u122_vk : ∀ r ∈ [RegMm.mm11, .mm12], u122.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u124_exit : u124.exit = .cond (.cmp .eq .W64 (.bin .add .W64 (.lit 8) (.reg .rbx)) (.reg .r13)) label_85 := by decide +kernel
theorem u124_regs : u124.out.reg .rbx = some (.bin .add .W64 (.lit 8) (.reg .rbx)) ∧ u124.out.reg .rdx = some (.bin .add .W64 (.reg .rdx) (.lit 1)) ∧ u124.out.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ [.rax, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u124.out.reg r = some (.reg r) := by decide +kernel
theorem u124_mem : u124.out.mem = [] := by decide +kernel
theorem u124_vk : ∀ r ∈ [RegMm.mm11, .mm12], u124.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u125_exit : u125.exit = .cond (.not (.cmp .bit .W64 (.reg .rcx) (.reg .rdx))) label_97 := by decide +kernel
theorem u125_regs : u125.out.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u125.out.reg r = some (.reg r) := by decide +kernel
theorem u125_mem : u125.out.mem = [] := by decide +kernel
theorem u125_vk : ∀ r ∈ [RegMm.mm11, .mm12], u125.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u126_exit : u126.exit = .jump label_97 := by decide +kernel
theorem u126_regs : u126.out.reg .rax = some (.bin .xor .W64 (.reg .rax) (.load 0 0 8)) ∧ u126.out.reg .rbx = some (.ptr 0 0) ∧ ∀ r ∈ [.rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u126.out.reg r = some (.reg r) := by decide +kernel
theorem u126_mem : u126.out.mem = [] := by decide +kernel
theorem u126_vk : ∀ r ∈ [RegMm.mm11, .mm12], u126.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u113_mm0 : u113.out.vreg .mm0 = some (mkLanes 8 (Sym.vreg .mm0)) := by decide +kernel
theorem u120_vregs : u120.out.vreg .mm1 = some ((List.range 4).map acc4) ∧
    u120.out.vreg .mm2 = some ((List.range 4).map fun j => .bin .add .W64 (.vreg .mm12 j) (.vreg .mm2 j)) ∧
    ∀ r ∈ [RegMm.mm0, .mm11, .mm12], u120.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel

end

end ProverAsm.Commit.X64.Standard
