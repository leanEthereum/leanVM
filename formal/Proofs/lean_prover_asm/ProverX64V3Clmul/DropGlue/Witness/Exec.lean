module

public import ProverX64V3Clmul.DropGlue.RowSet.Exec
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessWitnessWitness

/-!
# `drop_glue::<Witness>`'s blocks, run by the symbolic executor (x86-64)

`core::ptr::drop_glue::<keccak_gkr::witness::Witness>`, ingested as `KeccakGkr.WitnessWitnessWitness`.
It pushes RBX and R12 to R15 (`RowSet.tF`, the frame of `drop_glue::<RowSet>`), keeps the `Witness` in
RBX, and drops:

- the prologue (`0` to `11`): R14 the extents' buffer, R15 their count, the end of the loop if none;
- the setup (`11`): R12 eight bytes into the first extent, R13 `free`;
- per extent, the test of its `words`' capacity (`19`), the call of `free` on its buffer (`22`) and
  the jump on (`24`); the move to the next (`15`), the end after the last;
- the extents' `Vec` (`25`): the test of its capacity, the call of `free` on its buffer (`28`);
- `padding` (`30`): the signed test of its `words`' capacity (`jle`, `None` the niche `2 ^ 63`), then
  a tail call of `free` on its buffer (`33`) or the return (`40`).

The layout, from the assembly of `.Lfunc_begin347`: the extents' `Vec` is `(cap, ptr, len)` at `0`
(`movq 8(%rdi), %r14`, `movq 16(%rdi), %r15`, `cmpq $0, (%rbx)`); each extent 40 bytes
(`addq $40, %r12`), its `words`' capacity at `0` and buffer at `8` (`leaq 8(%r14), %r12`,
`cmpq $0, -8(%r12)`, `movq (%r12), %rdi`); `padding`'s capacity at `24` and buffer at `32`
(`cmpq $0, 24(%rbx)`, `movq 32(%rbx), %rdi`). The drop reads the `Witness`'s first 40 bytes, as
`WitnessDropSpec` reads it.

`blocks` checks what each block's run does, by the kernel.
-/

namespace ProverX64V3Clmul.DropGlue.Witness

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Shim.Drop
open ProverX64V3Clmul.DropGlue.RowSet (tF lS nS Runs Same tz cz lRegs)
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessWitness (entryLabel label_2 label_4 label_5 label_7 label_8)

@[expose] public section

/-- The function's code. -/
abbrev wCode : List Directive := ProverX64V3Clmul.KeccakGkr.WitnessWitnessWitness.code

/-- The `n` directives of the code from `a`. -/
def sl (a n : Nat) : List Directive := (wCode.drop a).take n

/-- The entry: region 0 the frame, region 1 the `Witness`, at RDI. -/
def eS : SState := init [56, 40] [(.rsp, .ptr 0 ((tF.P + 8 : Nat) : Int)), (.rdi, .ptr 1 0)]

/-- The `Witness`'s blocks: region 1 the `Witness`, at RBX, region 2 `free`'s GOT slot. -/
def tS : SState :=
  (init [56, 40, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] [] [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes
    2 0 8 (.label "free")

/-- The test of `jle` after `cmpq $0` on the 8 bytes at `24` of region 1: the top bit set (no
overflow), or zero. -/
abbrev le24 : SBool :=
  (((SBool.msb .W64 (.load 1 24 8)).beq (.cmp .subV .W64 (.load 1 24 8) (.lit 0))).not.or
    (.cmp .eq .W64 (.load 1 24 8) (.lit 0)))

/-- **The blocks**, each's exit, writes and registers. -/
abbrev Chk : Prop :=
  wCode.length = 47 ∧ wCode[0]? = some (.label entryLabel) ∧ wCode[15]? = some (.label label_4) ∧
  wCode[19]? = some (.label label_2) ∧ wCode[25]? = some (.label label_5) ∧
  wCode[30]? = some (.label label_7) ∧ wCode[40]? = some (.label label_8) ∧
  Runs (sl 0 11) eS (fun S' x ↦ x = .cond (tz 16) label_5 ∧
    (∀ x ∈ tF.saved, ∀ j < 8, findWrite 0 (x.2 + j) S'.mem = some (.reg x.1, j)) ∧
    (∀ w ∈ S'.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ tF.P + 8) ∧ S'.reg .rsp = some (.ptr 0 8) ∧
    S'.reg .rbx = some (.ptr 1 0) ∧ S'.reg .rbp = some (.reg .rbp) ∧ S'.reg .r14 = some (.load 1 8 8) ∧
    S'.reg .r15 = some (.load 1 16 8)) ∧
  Runs (sl 11 3) tS (fun S' x ↦ x = .jump label_2 ∧ S'.mem = [] ∧
    Same [.rsp, .rbx, .rbp, .r14, .r15] tS S' ∧ S'.reg .r12 = some (.bin .add .W64 (.reg .r14) (.lit 8)) ∧
    S'.reg .r13 = some (.label "free")) ∧
  Runs (sl 19 3) lS (fun S' x ↦ x = .cond (cz 0) label_4 ∧ S'.mem = [] ∧ Same lRegs lS S') ∧
  Runs (sl 22 2) lS (fun S' x ↦ x = .call "free" ∧ S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ keeps lS S' = true ∧ S'.reg .rdi = some (.load 1 8 8)) ∧
  Runs (sl 24 1) nS (fun S' x ↦ x = .jump label_4 ∧ S'.mem = [] ∧ Same lRegs nS S') ∧
  Runs (sl 15 4) nS (fun S' x ↦
    x = .cond (.cmp .eq .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 0)) label_5 ∧
    S'.mem = [] ∧ Same [.rsp, .rbx, .rbp, .r13, .r14] nS S' ∧
    S'.reg .r15 = some (.bin .sub .W64 (.reg .r15) (.lit 1)) ∧
    S'.reg .r12 = some (.bin .add .W64 (.lit 40) (.reg .r12))) ∧
  Runs (sl 25 3) tS (fun S' x ↦ x = .cond (cz 0) label_7 ∧ S'.mem = [] ∧ Same [.rsp, .rbx, .rbp, .r14] tS S') ∧
  Runs (sl 28 2) tS (fun S' x ↦ x = .call "free" ∧ S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ keeps tS S' = true ∧ S'.reg .rdi = some (.reg .r14)) ∧
  Runs (sl 30 3) tS (fun S' x ↦ x = .cond le24 label_8 ∧ S'.mem = [] ∧ Same [.rsp, .rbx, .rbp] tS S') ∧
  Runs (sl 33 7) tS (fun S' x ↦ x = .jump "free" ∧ S'.mem = [] ∧
    S'.reg .rsp = some (.ptr 0 ((tF.P + 8 + 0 : Nat) : Int)) ∧
    (∀ x ∈ tF.saved, S'.reg x.1 = some (.load 0 x.2 8)) ∧ S'.reg .rbp = some (.reg .rbp) ∧
    S'.reg .rdi = some (.load 1 32 8)) ∧
  Runs (sl 40 7) tS (fun S' x ↦ x = .ret (.load 0 (tF.P + 8) 8) ∧ S'.mem = [] ∧
    S'.reg .rsp = some (.ptr 0 ((tF.P + 8 + 8 : Nat) : Int)) ∧
    (∀ x ∈ tF.saved, S'.reg x.1 = some (.load 0 x.2 8)) ∧ S'.reg .rbp = some (.reg .rbp))

end

public section

theorem blocks : Chk := by and_intros <;> decide +kernel

end

end ProverX64V3Clmul.DropGlue.Witness
