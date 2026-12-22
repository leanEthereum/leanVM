module

public import ProverAsm.Commit.X64.StandardFrame
public meta import ProverAsm.Commit.X64.StandardFrame

/-!
# `standard`'s basis, run by the symbolic executor

From the basis's `malloc` to `.LBB615_17` (`b18`): `b3` stores the block at `8(%rsp)` and checks it is not null;
`b4` to `b7` pick the path by `dim`; `b8` to `b10` store the powers `2^0` to `2^47` from the constant pools
sixteen at a time (`dim & 48` of them); `b11` and `b12` pick the rest's path; `b13` sets up the 4-wide loop
(`b14`, `1 << j` for four `j` with `vpsllvq`) up to `dim & 60`; `b15`, `b16` the scalar loop (`b17`, `shlx`)
up to `dim`.

Each piece runs from a state of its own, a fresh environment of the machine state it starts from: region 0 the
frame from 8 below RSP (6648 bytes, the entry's return address its last 8); `b8` to `b10` the 128 bytes of the
block they write (region 1) and the four pools they read (regions 2 to 5, read-only, their words known); `b13`
the three pools it reads; the loops' iterations the 32 or 8 bytes they write.
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard

@[expose] public section

/-- Vector register `r` its atoms. -/
def vin (r : RegMm) (S : SState) : SState := S.setVReg r (mkLanes 8 (Sym.vreg r))

/-- The known words `ws` of region `r`. -/
def kw (r : Nat) (ws : List Nat) (S : SState) : SState :=
  ws.zipIdx.foldl (fun S (w, j) => S.withKnownBytes r (8 * j) 8 (.lit w)) S

/-- The pools `b8 + q` reads, literal so that the kernel need not print numbers. -/
def unrollLabels : Nat → List Label
  | 0 => [".LCPI615_0", ".LCPI615_1", ".LCPI615_2", ".LCPI615_3"]
  | 1 => [".LCPI615_4", ".LCPI615_5", ".LCPI615_6", ".LCPI615_7"]
  | _ => [".LCPI615_8", ".LCPI615_9", ".LCPI615_10", ".LCPI615_11"]

/-- The powers `2^(4j) .. 2^(4j+3)`. -/
def pow4 (j : Nat) : List Nat := (List.range 4).map fun t => 2 ^ (4 * j + t)

/-- Where `b8 + q` finds the block: the word at `8(%rsp)`, and from `b9` on RCX. -/
def unrollAliases (q : Nat) : List (Sym × Nat × Int) :=
  (if q = 0 then [] else [(.reg .rcx, 1, -(128 * q : Int))]) ++ [(.load 0 16 8, 1, -(128 * q : Int))]

/-- At `b8 + q` (`q < 3`): the frame, 128 bytes of the block from `128 q` (`unrollAliases`), the four pools
`.LCPI615_(4q) ..`, read-only, 32-byte aligned. -/
def unrollS (q : Nat) : SState :=
  (initRo [2, 3, 4, 5] [6648, 128, 32, 32, 32, 32] [(.rsp, .ptr 0 8)]
      (((unrollLabels q).zip [2, 3, 4, 5]))
      ((List.range 4).map fun t => alignFact (2 + t) 32) (unrollAliases q))
    |> kw 2 (pow4 (4 * q)) |> kw 3 (pow4 (4 * q + 1)) |> kw 4 (pow4 (4 * q + 2)) |> kw 5 (pow4 (4 * q + 3))

/-- At `b13`: the frame, the pools `.LCPI615_12` (the lane indices), `.LCPI615_13` (`1`), `.LCPI615_14` (`4`). -/
def setup4S : SState :=
  (initRo [1, 2, 3] [6648, 32, 8, 8] [(.rsp, .ptr 0 8)] [(".LCPI615_12", 1), (".LCPI615_13", 2), (".LCPI615_14", 3)]
      [alignFact 1 32])
    |> kw 1 [0, 1, 2, 3] |> kw 2 [1] |> kw 3 [4]

/-- The 4-wide loop's word, `RDX + 8 RCX`. -/
def x14 : Sym := .bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rcx) (.lit 8))

/-- An iteration of the 4-wide loop: region 0 the 32 bytes it writes. -/
def loop4S : SState := init [32] [] [] [] [(x14, 0, 0)] |> vin .mm0 |> vin .mm1 |> vin .mm2

/-- The scalar loop's word, `RDI + 8 RAX`. -/
def x17 : Sym := .bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .rax) (.lit 8))

/-- An iteration of the scalar loop: region 0 the 8 bytes it writes. -/
def loop1S : SState := init [8] [] [] [] [(x17, 0, 0)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_part f3 := exec b3 frameS
sym_part f4 := exec b4 (after b3 frameS)
sym_part f5 := exec b5 (after b4 (after b3 frameS))
sym_part f6 := exec b6 (after b4 (after b3 frameS))
sym_part f7 := exec b7 (after b6 (after b4 (after b3 frameS)))
sym_part f8 := exec b8 (unrollS 0)
sym_part f9 := exec b9 (unrollS 1)
sym_part f10 := exec b10 (unrollS 2)
sym_part f11 := exec b11 frameS
sym_part f12 := exec b12 (after b11 frameS)
sym_part f13 := exec b13 setup4S
sym_part l14 := exec b14 loop4S
sym_part f15 := exec b15 frameS
sym_part f16 := exec b16 frameS
sym_part l17 := exec b17 loop1S
sym_part stop1 := exec b139 frameS

public section

theorem f3_after : after b3 frameS = f3.out := by rw [after, f3.run]
theorem f4_after : after b4 (after b3 frameS) = f4.out := by rw [after, f4.run]
theorem f6_after : after b6 (after b4 (after b3 frameS)) = f6.out := by rw [after, f6.run]
theorem f11_after : after b11 frameS = f11.out := by rw [after, f11.run]

theorem f3_exit : f3.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)) label_109 := by
  decide +kernel
theorem f3_mem : f3.out.mem = [⟨0, 16, 8, .reg .rax⟩] := by decide +kernel
theorem f4_exit : f4.exit = .cond (.not (.cmp .ult .W64 (.load 0 8 8) (.lit 4))) label_5 := by decide +kernel
theorem f5_exit : f5.exit = .jump label_15 := by decide +kernel
theorem f6_exit : f6.exit = .cond (.not (.cmp .ult .W64 (.load 0 8 8) (.lit 16))) label_7 := by decide +kernel
theorem f7_exit : f7.exit = .jump label_12 := by decide +kernel
theorem f5_out : f5.out.reg .rax = some (.lit 0) ∧ f5.out.mem = [⟨0, 16, 8, .reg .rax⟩] ∧
    ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], f5.out.reg r = some (.reg r) := by decide +kernel
theorem f7_out : f7.out.reg .rax = some (.lit 0) ∧ f7.out.mem = [⟨0, 16, 8, .reg .rax⟩] ∧
    ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], f7.out.reg r = some (.reg r) := by decide +kernel
theorem f6_out : f6.out.reg .rax = some (.load 0 8 8) ∧ f6.out.mem = [⟨0, 16, 8, .reg .rax⟩] ∧
    ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], f6.out.reg r = some (.reg r) := by decide +kernel

theorem f8_exit : f8.exit = .cond (.cmp .eq .W64 (.bin .and .W32 (.reg .rax) (.lit 48)) (.lit 16)) label_10 := by
  decide +kernel
theorem f8_out : f8.out.reg .rax = some (.bin .and .W32 (.reg .rax) (.lit 48)) ∧
    f8.out.reg .rcx = some (.load 0 16 8) ∧
    (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], f8.out.reg r = some (.reg r)) ∧
    f8.out.mem.all (fun w => w.r == 1 && w.n == 8 && w.off % 8 == 0 && w.off < 128) = true := by decide +kernel
theorem f9_exit : f9.exit = .cond (.cmp .eq .W32 (.reg .rax) (.lit 32)) label_10 := by decide +kernel
theorem f9_out : (∀ r ∈ [Reg64.rax, .rcx, .rbx, .rbp, .r12, .r13, .r14, .r15], f9.out.reg r = some (.reg r)) ∧
    f9.out.mem.all (fun w => w.r == 1 && w.n == 8 && w.off % 8 == 0 && w.off < 128) = true := by decide +kernel
theorem f10_exit : f10.exit = .fall := by decide +kernel
theorem f10_out : (∀ r ∈ [Reg64.rax, .rcx, .rbx, .rbp, .r12, .r13, .r14, .r15], f10.out.reg r = some (.reg r)) ∧
    f10.out.mem.all (fun w => w.r == 1 && w.n == 8 && w.off % 8 == 0 && w.off < 128) = true := by decide +kernel

/-- `b8 + q` writes word `j < 16` of its 128 bytes: `2^(16 q + j)`. -/
theorem unroll_words : ∀ j < 16, (∀ i < 8, findWrite 1 (8 * j + i) f8.out.mem = some (.lit (2 ^ j), i)) ∧
    (∀ i < 8, findWrite 1 (8 * j + i) f9.out.mem = some (.lit (2 ^ (16 + j)), i)) ∧
    (∀ i < 8, findWrite 1 (8 * j + i) f10.out.mem = some (.lit (2 ^ (32 + j)), i)) := by decide +kernel

theorem f11_exit : f11.exit = .cond (.cmp .eq .W64 (.load 0 8 8) (.reg .rax)) label_17 := by decide +kernel
theorem f12_exit : f12.exit = .cond (.cmp .eq .W8 (.bin .and .W8 (.load 0 8 8) (.lit 12)) (.lit 0)) label_15 := by
  decide +kernel
theorem f12_out : (∀ r ∈ [Reg64.rax, .rbx, .rbp, .r12, .r13, .r14, .r15], f12.out.reg r = some (.reg r)) ∧
    f12.out.mem = [] := by decide +kernel
theorem f11_out : (∀ r ∈ [Reg64.rax, .rbx, .rbp, .r12, .r13, .r14, .r15], f11.out.reg r = some (.reg r)) ∧
    f11.out.mem = [] := by decide +kernel

theorem f13_exit : f13.exit = .fall := by decide +kernel
theorem f13_out : f13.out.reg .rax = some (.bin .and .W32 (.load 0 8 8) (.lit 60)) ∧
    f13.out.reg .rcx = some (.reg .rax) ∧ f13.out.reg .rdx = some (.load 0 16 8) ∧
    (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], f13.out.reg r = some (.reg r)) ∧
    f13.out.vreg .mm0 = some [.reg .rax, .bin .or .W64 (.reg .rax) (.lit 1), .bin .or .W64 (.reg .rax) (.lit 2),
      .bin .or .W64 (.reg .rax) (.lit 3)] ∧
    f13.out.vreg .mm1 = some [.lit 1, .lit 1, .lit 1, .lit 1] ∧ f13.out.vreg .mm2 = some [.lit 4, .lit 4, .lit 4, .lit 4] ∧
    f13.out.mem = [] := by decide +kernel

/-- The 4-wide loop's lane `j`: `mm1_j << mm0_j`, `0` from `64`. -/
@[expose] def shl4 (j : Nat) : Sym :=
  .ite (.cmp .ult .W64 (.vreg .mm0 j) (.lit 64)) (.bin .shl .W64 (.vreg .mm1 j) (.vreg .mm0 j)) (.lit 0)

theorem l14_exit : l14.exit = .cond (.not (.cmp .eq .W64 (.reg .rax) (.bin .add .W64 (.lit 4) (.reg .rcx)))) label_13 := by
  decide +kernel
theorem l14_out : l14.out.reg .rcx = some (.bin .add .W64 (.lit 4) (.reg .rcx)) ∧
    (∀ r ∈ [Reg64.rax, .rdx, .rsp, .rbx, .rbp, .r12, .r13, .r14, .r15], l14.out.reg r = some (.reg r)) ∧
    l14.out.vreg .mm0 = some ((List.range 4).map fun j => .bin .add .W64 (.vreg .mm0 j) (.vreg .mm2 j)) ∧
    l14.out.vreg .mm1 = some (mkLanes 8 (Sym.vreg .mm1)) ∧ l14.out.vreg .mm2 = some (mkLanes 8 (Sym.vreg .mm2)) ∧
    l14.out.mem = [⟨0, 24, 8, shl4 3⟩, ⟨0, 16, 8, shl4 2⟩, ⟨0, 8, 8, shl4 1⟩, ⟨0, 0, 8, shl4 0⟩] := by decide +kernel

theorem f15_exit : f15.exit = .cond (.cmp .eq .W64 (.load 0 8 8) (.reg .rax)) label_17 := by decide +kernel
theorem f15_out : (∀ r ∈ [Reg64.rax, .rbx, .rbp, .r12, .r13, .r14, .r15], f15.out.reg r = some (.reg r)) ∧
    f15.out.mem = [] := by decide +kernel
theorem f16_exit : f16.exit = .fall := by decide +kernel
theorem f16_out : f16.out.reg .rcx = some (.lit 1) ∧ f16.out.reg .rsi = some (.load 0 8 8) ∧
    f16.out.reg .rdi = some (.load 0 16 8) ∧
    (∀ r ∈ [Reg64.rax, .rbx, .rbp, .r12, .r13, .r14, .r15], f16.out.reg r = some (.reg r)) ∧
    f16.out.mem = [] := by decide +kernel

theorem l17_exit : l17.exit = .cond (.not (.cmp .eq .W64 (.reg .rsi) (.bin .add .W64 (.reg .rax) (.lit 1)))) label_16 := by
  decide +kernel
theorem l17_out : l17.out.reg .rax = some (.bin .add .W64 (.reg .rax) (.lit 1)) ∧
    (∀ r ∈ [Reg64.rcx, .rsi, .rdi, .rsp, .rbx, .rbp, .r12, .r13, .r14, .r15], l17.out.reg r = some (.reg r)) ∧
    l17.out.mem = [⟨0, 0, 8, .bin .shl .W64 (.reg .rcx) (.reg .rax)⟩] := by decide +kernel

/-- The frame blocks keep RSP. -/
theorem frame_rsp : f3.out.reg .rsp = some (.ptr 0 8) ∧ f4.out.reg .rsp = some (.ptr 0 8) ∧
    f5.out.reg .rsp = some (.ptr 0 8) ∧ f6.out.reg .rsp = some (.ptr 0 8) ∧ f7.out.reg .rsp = some (.ptr 0 8) ∧
    f8.out.reg .rsp = some (.ptr 0 8) ∧ f9.out.reg .rsp = some (.ptr 0 8) ∧ f10.out.reg .rsp = some (.ptr 0 8) ∧
    f11.out.reg .rsp = some (.ptr 0 8) ∧ f12.out.reg .rsp = some (.ptr 0 8) ∧ f13.out.reg .rsp = some (.ptr 0 8) ∧
    f15.out.reg .rsp = some (.ptr 0 8) ∧ f16.out.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem l17_word : ∀ i < 8, findWrite 0 (0 + i) l17.out.mem = some (.bin .shl .W64 (.reg .rcx) (.reg .rax), i) := by
  decide +kernel

theorem l14_words : ∀ t < 4, ∀ i < 8, findWrite 0 (8 * t + i) l14.out.mem = some (shl4 t, i) := by
  decide +kernel

theorem stop1_exit : stop1.exit = .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" := by decide +kernel

end

end ProverAsm.Commit.X64.Standard
