module

public import ProverX64V3Clmul.Shim.Drop.Run
public meta import ProverX64V3Clmul.Shim.Drop.Run
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintHashMap
public meta import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintHashMap

/-!
# The hint map's drop: its blocks, run by the symbolic executor (x86-64)

`core::ptr::drop_glue::<HashMap<u32, Vec<RHint>>>`, ingested as
`ProverX64V3Clmul.Isa.IsaRHintHashMap`. Its frame (`hF`): six pushes and 40 bytes of locals: the
map's address at RSP, the bucket's `Vec`'s buffer at `8`, the mask at `16`, the bucket's end at
`24`, the full buckets left at `32`. The blocks:

- `b0`, `b1`: the prologue, the mask and the items; an empty singleton returns (`b22`), no item
  frees the table (`b20`);
- `b2`: group `0`'s mask of full buckets (`VPMOVMSKB`, then `not`), the jump table's address;
- `b5`: a full bucket left in the group (`b8`), else the next groups (`b7`, a loop);
- `b8`: the lowest full bucket's end and its `Vec`; `b9`: the first `RHint`;
- `b13`: the jump on the `RHint`'s tag through `.LJTI11_0`, to `b10` (`Print`), `b14` (`AllocArm`,
  `WitnessStack`, `WitnessHeap`) or `b12` (the next `RHint`); `b11` frees the `String` or `Vec`;
- `b17`, `b18`: the `Vec`'s buffer; `b4`: the bucket's bit cleared, the next (`b5`) or the end;
- `b20`, `b21`: the table's block freed by a tail call; `b22`: the return.

The states each block starts in, and the facts of each run, checked by the kernel.
-/

namespace ProverX64V3Clmul.Shim.Drop.Hints

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Isa.IsaRHintHashMap

@[expose] public section

/-- The drop's frame: six pushes and 40 bytes of locals. -/
abbrev hF : Fr := ⟨88, 40, [(.rbx, 48), (.r12, 56), (.r13, 64), (.r14, 72), (.r15, 80), (.rbp, 88)]⟩

/-- The entry: region 0 the frame, region 1 the map's 32 bytes. -/
def eS : SState := init [104, 32] [(.rsp, .ptr 0 96), (.rdi, .ptr 1 0)]

/-- Group `0`: region 1 the map, region 2 the first 16 control bytes, aligned. -/
def gS0 : SState :=
  init [104, 32, 16] [(.rsp, .ptr 0 8)] [] [alignFact 2 16] [(.load 0 8 8, 1, 0), (.load 1 0 8, 2, 0)]

/-- No region but the frame. -/
def nS : SState := init [104] [(.rsp, .ptr 0 8)]

/-- The next group: region 1 its 16 control bytes, aligned, at RBP. -/
def g7S : SState := init [104, 16] [(.rsp, .ptr 0 8), (.rbp, .ptr 1 0)] [] [alignFact 1 16]

/-- A bucket: region 1 its 32 bytes, RCX its end. -/
def bkS : SState := init [104, 32] [(.rsp, .ptr 0 8), (.rcx, .ptr 1 32)]

/-- An `RHint`: region 1 its 40 bytes, R14 sixteen bytes into it, region 2 the jump table, at R15,
the tag below 16; region 3 `free`'s GOT slot. -/
def rhS : SState :=
  (init [104, 40, 64, 8] [(.rsp, .ptr 0 8), (.r14, .ptr 1 16), (.r15, .ptr 2 0)] [(".LJTI11_0", 2)]
    [(.load 1 0 4, 16)] [(.label "free@GOTPCREL", 3, 0)]).withKnownBytes 3 0 8 (.label "free")

/-- After a bucket's `RHint`s: region 1 the bucket, its end at RSP + 24. -/
def kS : SState := init [104, 32] [(.rsp, .ptr 0 8)] [] [] [(.load 0 32 8, 1, 32)]

/-- `free`'s GOT slot, region 1. -/
def fS : SState :=
  (init [104, 8] [(.rsp, .ptr 0 8)] [] [] [(.label "free@GOTPCREL", 1, 0)]).withKnownBytes 1 0 8
    (.label "free")

/-- The end: region 1 the map, its address at RSP, region 2 `free`'s GOT slot. -/
def tS : SState :=
  (init [104, 32, 8] [(.rsp, .ptr 0 8)] [] [] [(.load 0 8 8, 1, 0), (.label "free@GOTPCREL", 2, 0)]).withKnownBytes
    2 0 8 (.label "free")

/-- A group's mask of top bits, its control bytes region `r`. -/
abbrev grpMsk (r : Nat) : Sym := movmskB 16 [.load r 0 8, .load r 8 8]

end

set_option Elab.async false

sym_part q0 := exec b0 eS
sym_part q1 := exec b1 q0.out
sym_part q2 := exec b2 gS0
sym_part q4 := exec b4 nS
sym_part q5 := exec b5 nS
sym_part q6 := exec b6 nS
sym_part q7 := exec b7 g7S
sym_part q8a := exec (b8.take 5) nS
sym_part q8b := exec (b8.drop 5) bkS
sym_part q9 := exec b9 nS
sym_part q10 := exec b10 rhS
sym_part q11a := exec b11 q10.out
sym_part q12 := exec b12 nS
sym_part q13 := exec b13.dropLast rhS
sym_part q14 := exec b14 rhS
sym_part q11b := exec b11 q14.out
sym_part q15 := exec b15 nS
sym_part q16 := exec b16 nS
sym_part q17 := exec b17 kS
sym_part q18 := exec b18 fS
sym_part q19 := exec b19 nS
sym_part q20 := exec b20 tS
sym_part q21 := exec b21 q20.out
sym_part q22 := exec b22 nS

public section

theorem q0_exit : q0.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 1 8 8) (.load 1 8 8)) (.lit 0))
    label_16 := by decide +kernel
theorem q0_rsp : q0.out.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem q1_exit : q1.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 1 24 8) (.load 1 24 8)) (.lit 0))
    label_15 := by decide +kernel
theorem q1_find : ∀ x ∈ hF.saved, ∀ j < 8, findWrite 0 (x.2 + j) q1.out.mem = some (.reg x.1, j) := by
  decide +kernel
theorem q0_find : ∀ x ∈ hF.saved, ∀ j < 8, findWrite 0 (x.2 + j) q0.out.mem = some (.reg x.1, j) := by
  decide +kernel
theorem q1_find8 : ∀ j < 8, findWrite 0 (8 + j) q1.out.mem = some (.ptr 1 0, j) := by decide +kernel
theorem q1_find24 : ∀ j < 8, findWrite 0 (24 + j) q1.out.mem = some (.load 1 8 8, j) := by decide +kernel
theorem q0_written : ∀ w ∈ q0.out.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ hF.P + 8 := by decide +kernel
theorem q1_written : ∀ w ∈ q1.out.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ hF.P + 8 := by decide +kernel
theorem q1_regs : q1.out.reg .rsp = some (.ptr 0 8) ∧ q1.out.reg .rcx = some (.load 1 24 8) := by
  decide +kernel

theorem q2_exit : q2.exit = .jump label_3 := by decide +kernel
theorem q2_mem : q2.out.mem = [] := by decide +kernel
theorem q2_regs : q2.out.reg .rsp = some (.ptr 0 8) ∧ q2.out.reg .r13 = some (.load 1 0 8) ∧
    q2.out.reg .rbp = some (.bin .add .W64 (.load 1 0 8) (.lit 16)) ∧
    q2.out.reg .r15 = some (.label ".LJTI11_0") ∧ q2.out.reg .rcx = some (.reg .rcx) ∧
    q2.out.reg .rbx = some (.un .not .W32 (grpMsk 2)) := by decide +kernel

theorem q4_exit : q4.exit = .cond (.cmp .eq .W64 (.bin .sub .W64 (.load 0 40 8) (.lit 1)) (.lit 0)) label_15 := by
  decide +kernel
theorem q4_mem : q4.out.mem = [] := by decide +kernel
theorem q4_regs : q4.out.reg .rsp = some (.ptr 0 8) ∧
    q4.out.reg .rbx = some (.bin .and .W32 (.un .trunc .W32 (.bin .add .W64 (.reg .rbx) (.lit 18446744073709551615)))
      (.reg .rbx)) ∧
    q4.out.reg .rcx = some (.bin .sub .W64 (.load 0 40 8) (.lit 1)) ∧
    ∀ r ∈ [Reg64.r13, .r15, .rbp], q4.out.reg r = some (.reg r) := by decide +kernel


theorem q5_exit : q5.exit = .cond (.not (.cmp .eq .W16 (.bin .and .W16 (.reg .rbx) (.reg .rbx)) (.lit 0)))
    label_5 := by decide +kernel
theorem q5_mem : q5.out.mem = [⟨0, 40, 8, .reg .rcx⟩] := by decide +kernel
theorem q5_regs : ∀ r ∈ [Reg64.rsp, .rbx, .rcx, .r13, .r15, .rbp], q5.out.reg r = nS.reg r := by
  decide +kernel

theorem q6_exit : q6.exit = .fall := by decide +kernel
theorem q6_mem : q6.out.mem = [] := by decide +kernel
theorem q6_regs : ∀ r ∈ [Reg64.rsp, .rbx, .r13, .r15, .rbp], q6.out.reg r = nS.reg r := by
  decide +kernel

theorem q7_exit : q7.exit = .cond (.cmp .eq .W16 (.bin .xor .W16 (grpMsk 1) (.lit 18446744073709551615)) (.lit 0))
    label_4 := by decide +kernel
theorem q7_mem : q7.out.mem = [] := by decide +kernel
theorem q7_regs : q7.out.reg .rsp = some (.ptr 0 8) ∧ q7.out.reg .rbp = some (.ptr 1 16) ∧
    q7.out.reg .r13 = some (.bin .add .W64 (.lit 18446744073709551104) (.reg .r13)) ∧
    q7.out.reg .rbx = some (.bin .merge .W16 (grpMsk 1) (.bin .xor .W16 (grpMsk 1) (.lit 18446744073709551615))) ∧
    q7.out.reg .r15 = some (.reg .r15) := by decide +kernel

theorem q8a_exit : q8a.exit = .fall := by decide +kernel
theorem q8a_mem : q8a.out.mem = [] := by decide +kernel
theorem q8a_regs : q8a.out.reg .rsp = some (.ptr 0 8) ∧
    q8a.out.reg .rcx = some (.bin .sub .W64 (.reg .r13) (.bin .shl .W32 (.un .ctz .W32 (.reg .rbx)) (.lit 5))) ∧
    ∀ r ∈ [Reg64.rbx, .r13, .r15, .rbp], q8a.out.reg r = some (.reg r) := by decide +kernel

theorem q8b_exit : q8b.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 1 24 8) (.load 1 24 8)) (.lit 0))
    label_12 := by decide +kernel
theorem q8b_mem : q8b.out.mem = [⟨0, 32, 8, .ptr 1 32⟩, ⟨0, 16, 8, .load 1 16 8⟩] := by decide +kernel
theorem q8b_regs : q8b.out.reg .rsp = some (.ptr 0 8) ∧ q8b.out.reg .r12 = some (.load 1 24 8) ∧
    ∀ r ∈ [Reg64.rbx, .r13, .r15, .rbp], q8b.out.reg r = some (.reg r) := by decide +kernel

theorem q9_exit : q9.exit = .jump label_7 := by decide +kernel
theorem q9_mem : q9.out.mem = [] := by decide +kernel
theorem q9_regs : q9.out.reg .rsp = some (.ptr 0 8) ∧
    q9.out.reg .r14 = some (.bin .add .W64 (.load 0 16 8) (.lit 16)) ∧
    ∀ r ∈ [Reg64.rbx, .r12, .r13, .r15, .rbp], q9.out.reg r = some (.reg r) := by decide +kernel

theorem q10_exit : q10.exit = .cond (.cmp .eq .W64 (.load 1 8 8) (.lit 0)) label_11 := by decide +kernel
theorem q10_mem : q10.out.mem = [] := by decide +kernel
theorem q11a_exit : q11a.exit = .call "free" := by decide +kernel
theorem q11a_mem : q11a.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q11a_regs : q11a.out.reg .rsp = some (.ptr 0 0) ∧ q11a.out.reg .rdi = some (.load 1 16 8) := by
  decide +kernel
theorem q11a_keeps : keeps q10.out q11a.out = true := by decide +kernel

theorem q12_exit : q12.exit = .cond (.cmp .eq .W64 (.bin .sub .W64 (.reg .r12) (.lit 1)) (.lit 0)) label_12 := by
  decide +kernel
theorem q12_mem : q12.out.mem = [] := by decide +kernel
theorem q12_regs : q12.out.reg .rsp = some (.ptr 0 8) ∧
    q12.out.reg .r12 = some (.bin .sub .W64 (.reg .r12) (.lit 1)) ∧
    q12.out.reg .r14 = some (.bin .add .W64 (.lit 40) (.reg .r14)) ∧
    ∀ r ∈ [Reg64.rbx, .r13, .r15, .rbp], q12.out.reg r = some (.reg r) := by decide +kernel

/-- The jump's target: the table's address plus its entry at the tag. -/
abbrev jtTarget : Sym := .bin .add .W64 (.ptr 2 0) (.un (.sext .W32) .W64 (.loadx 2 0 (.bin .mul .W64 (.load 1 0 4) (.lit 4)) 4))

theorem q13_exit : q13.exit = .fall := by decide +kernel
theorem q13_mem : q13.out.mem = [] := by decide +kernel
theorem q13_regs : q13.out.reg .rax = some jtTarget ∧ q13.out.reg .rsp = some (.ptr 0 8) ∧
    ∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15, .rbp], q13.out.reg r = rhS.reg r := by decide +kernel
theorem b13_split : b13 = b13.dropLast ++ [⸨dir| jmp *%rax⸩] := by decide +kernel
theorem q13_jmp : stepJmpVal ⸨dir| jmp *%rax⸩ q13.out = some jtTarget := by decide +kernel
theorem b13_ne : b13.dropLast ≠ [] := by decide +kernel
theorem b13_last : b13.drop b13.dropLast.length = [⸨dir| jmp *%rax⸩] := by decide +kernel

theorem q14_exit : q14.exit = .cond (.not (.cmp .eq .W64 (.load 1 16 8) (.lit 0))) label_10 := by decide +kernel
theorem q14_mem : q14.out.mem = [] := by decide +kernel
theorem q11b_exit : q11b.exit = .call "free" := by decide +kernel
theorem q11b_mem : q11b.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q11b_regs : q11b.out.reg .rsp = some (.ptr 0 0) ∧ q11b.out.reg .rdi = some (.load 1 24 8) := by
  decide +kernel
theorem q11b_keeps : keeps q14.out q11b.out = true := by decide +kernel
theorem q10_14_regs : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp],
    q10.out.reg r = rhS.reg r ∧ q14.out.reg r = rhS.reg r := by decide +kernel

theorem q15_exit : q15.exit = .jump label_11 := by decide +kernel
theorem q15_mem : q15.out.mem = [] := by decide +kernel
theorem q16_exit : q16.exit = .fall := by decide +kernel
theorem q16_mem : q16.out.mem = [] := by decide +kernel
theorem q15_16_regs : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp],
    q15.out.reg r = nS.reg r ∧ q16.out.reg r = nS.reg r := by decide +kernel

theorem q17_exit : q17.exit = .cond (.cmp .eq .W64 (.load 1 8 8) (.lit 0)) label_14 := by decide +kernel
theorem q17_mem : q17.out.mem = [] := by decide +kernel
theorem q17_regs : ∀ r ∈ [Reg64.rsp, .rbx, .r13, .r15, .rbp], q17.out.reg r = kS.reg r := by decide +kernel

theorem q18_exit : q18.exit = .call "free" := by decide +kernel
theorem q18_mem : q18.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q18_regs : q18.out.reg .rsp = some (.ptr 0 0) ∧ q18.out.reg .rdi = some (.load 0 16 8) := by
  decide +kernel
theorem q18_keeps : keeps fS q18.out = true := by decide +kernel

theorem q19_exit : q19.exit = .jump label_14 := by decide +kernel
theorem q19_mem : q19.out.mem = [] := by decide +kernel
theorem q19_regs : ∀ r ∈ [Reg64.rsp, .rbx, .r13, .r15, .rbp], q19.out.reg r = nS.reg r := by decide +kernel

theorem q20_exit : q20.exit = .cond (.cmp .eq .W64 (.bin .add .W64 (.bin .shl .W64 (.load 0 24 8) (.lit 5))
    (.load 0 24 8)) (.lit 18446744073709551567)) label_16 := by decide +kernel
theorem q20_mem : q20.out.mem = [] := by decide +kernel
theorem q21_exit : q21.exit = .jump "free" := by decide +kernel
theorem q21_mem : q21.out.mem = [] := by decide +kernel
theorem q21_regs : q21.out.reg .rsp = some (.ptr 0 ((hF.P + 8 + 0 : Nat) : Int)) ∧
    q21.out.reg .rdi = some (.bin .add .W64 (.lit 18446744073709551584)
      (.bin .sub .W64 (.load 1 0 8) (.bin .shl .W64 (.load 0 24 8) (.lit 5)))) ∧
    ∀ x ∈ hF.saved, q21.out.reg x.1 = some (.load 0 x.2 8) := by decide +kernel
theorem q20_rsp : q20.out.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem q22_exit : q22.exit = .ret (.load 0 (hF.P + 8) 8) := by decide +kernel
theorem q22_mem : q22.out.mem = [] := by decide +kernel
theorem q22_regs : q22.out.reg .rsp = some (.ptr 0 ((hF.P + 8 + 8 : Nat) : Int)) ∧
    ∀ x ∈ hF.saved, q22.out.reg x.1 = some (.load 0 x.2 8) := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_3_eq : label_3Offset = b5Offset := by decide +kernel
theorem label_4_eq : label_4Offset = b7Offset := by decide +kernel
theorem label_5_eq : label_5Offset = b8Offset := by decide +kernel
theorem label_7_eq : label_7Offset = b13Offset := by decide +kernel
theorem label_8_eq : label_8Offset = b10Offset := by decide +kernel
theorem label_9_eq : label_9Offset = b14Offset := by decide +kernel
theorem label_10_eq : label_10Offset = b11Offset := by decide +kernel
theorem label_11_eq : label_11Offset = b12Offset := by decide +kernel
theorem label_12_eq : label_12Offset = b17Offset := by decide +kernel
theorem label_14_eq : label_14Offset = b4Offset := by decide +kernel
theorem label_15_eq : label_15Offset = b20Offset := by decide +kernel
theorem label_16_eq : label_16Offset = b22Offset := by decide +kernel

end

end ProverX64V3Clmul.Shim.Drop.Hints
