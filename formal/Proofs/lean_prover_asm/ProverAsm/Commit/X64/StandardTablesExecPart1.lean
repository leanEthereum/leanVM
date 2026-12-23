module

public import ProverAsm.Commit.X64.StandardTablesExec
public meta import ProverAsm.Commit.X64.StandardTablesExec

/-!
# `standard`'s tables' loop, part 1 (`b85` to `b103`), run by the symbolic executor
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_part u85 := exec b85 (slotS .rdi 2488)
sym_part u86 := exec b86 frameV
sym_part u87 := exec b87 frameV
sym_part u89 := exec b89 frameV
sym_part u90 := exec b90 (vin .mm0 frameV)
sym_part u96 := exec b96 lanesS
sym_part u97 := exec b97 (wideS wide1 0)
sym_part u98 := exec b98 redS
sym_part u99 := exec b99 frameV
sym_part u101 := exec b101 frameV
sym_part u102 := exec b102 frameV
sym_part u103 := exec b103 (wordS .r12)

public section

theorem u85_exit : u85.exit = .cond (.cmp .eq .W64 (.bin .add .W64 (.lit 8) (.reg .rdi)) (.lit 2048)) label_83 := by decide +kernel
theorem u85_regs : u85.out.reg .rcx = some (.bin .add .W64 (.reg .rcx) (.lit 1)) ∧ u85.out.reg .rdx = some (.load 0 24 8) ∧ u85.out.reg .rdi = some (.bin .add .W64 (.lit 8) (.reg .rdi)) ∧ u85.out.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ [.rax, .rbx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u85.out.reg r = some (.reg r) := by decide +kernel
theorem u85_mem : u85.out.mem = [⟨1, 0, 8, (.reg .rax)⟩] := by decide +kernel
theorem u85_vk : ∀ r ∈ [RegMm.mm11, .mm12], u85.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u86_exit : u86.exit = .cond (.not (.cmp .ult .W64 (.load 0 184 8) (.lit 24))) label_71 := by decide +kernel
theorem u86_regs : u86.out.reg .rax = some (.load 0 184 8) ∧ u86.out.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u86.out.reg r = some (.reg r) := by decide +kernel
theorem u86_mem : u86.out.mem = [] := by decide +kernel
theorem u86_vk : ∀ r ∈ [RegMm.mm11, .mm12], u86.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u87_exit : u87.exit = .jump label_81 := by decide +kernel
theorem u87_regs : u87.out.reg .rax = some (.lit 0) ∧ u87.out.reg .rdx = some (.lit 0) ∧ u87.out.reg .rsp = some (.ptr 0 8) ∧ u87.out.reg .r12 = some (.reg .r9) ∧ ∀ r ∈ [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15], u87.out.reg r = some (.reg r) := by decide +kernel
theorem u87_mem : u87.out.mem = [] := by decide +kernel
theorem u87_vk : ∀ r ∈ [RegMm.mm11, .mm12], u87.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u89_exit : u89.exit = .cond (.not (.cmp .ult .W64 (.reg .rax) (.lit 120))) label_73 := by decide +kernel
theorem u89_regs : u89.out.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u89.out.reg r = some (.reg r) := by decide +kernel
theorem u89_mem : u89.out.mem = [] := by decide +kernel
theorem u89_vregs : u89.out.vreg .mm0 = some [(.reg .rcx)] := by decide +kernel
theorem u89_vk : ∀ r ∈ [RegMm.mm11, .mm12], u89.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u90_exit : u90.exit = .jump label_77 := by decide +kernel
theorem u90_regs : u90.out.reg .rax = some (.lit 0) ∧ u90.out.reg .rsp = some (.ptr 0 8) ∧ u90.out.reg .r8 = some (.lit 0) ∧ ∀ r ∈ [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u90.out.reg r = some (.reg r) := by decide +kernel
theorem u90_mem : u90.out.mem = [] := by decide +kernel
theorem u90_vk : ∀ r ∈ [RegMm.mm11, .mm12], u90.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u96_exit : u96.exit = .fall := by decide +kernel
theorem u96_regs : u96.out.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u96.out.reg r = some (.reg r) := by decide +kernel
theorem u96_mem : u96.out.mem = [] := by decide +kernel
theorem u96_vregs : u96.out.vreg .mm2 = some [(.reg .r8), (.bin .or .W64 (.reg .r8) (.lit 1)), (.bin .or .W64 (.reg .r8) (.lit 2)), (.bin .or .W64 (.reg .r8) (.lit 3))] ∧ u96.out.vreg .mm0 = some [(.vreg .mm0 0), (.vreg .mm0 0), (.vreg .mm0 0), (.vreg .mm0 0)] ∧ u96.out.vreg .mm1 = some [(.reg .rax)] := by decide +kernel
theorem u96_vk : ∀ r ∈ [RegMm.mm11, .mm12], u96.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u97_exit : u97.exit = .cond (.not (.cmp .eq .W64 (.reg .rbp) (.bin .add .W64 (.lit 4) (.reg .r8)))) label_78 := by decide +kernel
theorem u97_regs : u97.out.reg .r8 = some (.bin .add .W64 (.lit 4) (.reg .r8)) ∧ ∀ r ∈ [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u97.out.reg r = some (.reg r) := by decide +kernel
theorem u97_mem : u97.out.mem = [] := by decide +kernel
theorem u98_exit : u98.exit = .cond (.not (.cmp .eq .W64 (.load 0 24 8) (.load 0 40 8))) label_81 := by decide +kernel
theorem u98_regs : u98.out.reg .rax = some red4 ∧ u98.out.reg .rdx = some (.load 0 40 8) ∧ u98.out.reg .rsp = some (.ptr 0 8) ∧ u98.out.reg .r8 = some (.load 0 40 8) ∧ u98.out.reg .r12 = some (.load 0 32 8) ∧ ∀ r ∈ [.rbx, .rcx, .rsi, .rdi, .rbp, .r9, .r10, .r11, .r13, .r14, .r15], u98.out.reg r = some (.reg r) := by decide +kernel
theorem u98_mem : u98.out.mem = [] := by decide +kernel
theorem u98_vk : ∀ r ∈ [RegMm.mm11, .mm12], u98.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u99_exit : u99.exit = .jump label_68 := by decide +kernel
theorem u99_regs : u99.out.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u99.out.reg r = some (.reg r) := by decide +kernel
theorem u99_mem : u99.out.mem = [] := by decide +kernel
theorem u99_vk : ∀ r ∈ [RegMm.mm11, .mm12], u99.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u101_exit : u101.exit = .cond (.cmp .eq .W64 (.bin .add .W64 (.lit 8) (.reg .r12)) (.reg .rbx)) label_68 := by decide +kernel
theorem u101_regs : u101.out.reg .rdx = some (.bin .add .W64 (.reg .rdx) (.lit 1)) ∧ u101.out.reg .rsp = some (.ptr 0 8) ∧ u101.out.reg .r12 = some (.bin .add .W64 (.lit 8) (.reg .r12)) ∧ ∀ r ∈ [.rax, .rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15], u101.out.reg r = some (.reg r) := by decide +kernel
theorem u101_mem : u101.out.mem = [] := by decide +kernel
theorem u101_vk : ∀ r ∈ [RegMm.mm11, .mm12], u101.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u102_exit : u102.exit = .cond (.not (.cmp .bit .W64 (.reg .rcx) (.reg .rdx))) label_80 := by decide +kernel
theorem u102_regs : u102.out.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], u102.out.reg r = some (.reg r) := by decide +kernel
theorem u102_mem : u102.out.mem = [] := by decide +kernel
theorem u102_vk : ∀ r ∈ [RegMm.mm11, .mm12], u102.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u103_exit : u103.exit = .jump label_80 := by decide +kernel
theorem u103_regs : u103.out.reg .rax = some (.bin .xor .W64 (.reg .rax) (.load 0 0 8)) ∧ u103.out.reg .r12 = some (.ptr 0 0) ∧ ∀ r ∈ [.rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15], u103.out.reg r = some (.reg r) := by decide +kernel
theorem u103_mem : u103.out.mem = [] := by decide +kernel
theorem u103_vk : ∀ r ∈ [RegMm.mm11, .mm12], u103.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel
theorem u90_mm0 : u90.out.vreg .mm0 = some (mkLanes 8 (Sym.vreg .mm0)) := by decide +kernel
theorem u97_vregs : u97.out.vreg .mm1 = some ((List.range 4).map acc4) ∧
    u97.out.vreg .mm2 = some ((List.range 4).map fun j => .bin .add .W64 (.vreg .mm12 j) (.vreg .mm2 j)) ∧
    ∀ r ∈ [RegMm.mm0, .mm11, .mm12], u97.out.vreg r = some (mkLanes 8 (Sym.vreg r)) := by decide +kernel

end

end ProverAsm.Commit.X64.Standard
