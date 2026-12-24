module

public import Elf.X64.Sym.Cfg.Rt
public import ProverX64V3Clmul.Runtime.Common
public import ProverX64V3Clmul.Pool.GPowers.Exec
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessLayer
public meta import Elf.X64.Sym.Cfg.Rt
public meta import ProverX64V3Clmul.Pool.GPowers.Exec
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessLayer

/-!
# `Witness::layer`'s walks (x86-64)

`Witness::layer(&self, round, g) -> &[u64]` (`keccak_gkr/src/witness.rs:497`), ingested as
`ProverX64V3Clmul.KeccakGkr.WitnessLayer`, 69 directives. Region 0 of every walk is the 16 bytes
below the entry's RSP and the return address (`pushq %rax` writes the first 8). The witness's words
it reads: the extents' buffer at `8` and count at `16`, the padding extent at `24` (its data's
capacity, `-1` for `None`, at `24`, buffer at `32`, length at `40`, `first` at `48`, `count` at
`56`), `written` at `80`. An extent is 40 bytes: its data's capacity, buffer, length at `0`, `8`,
`16`, `first` at `24`, `count` at `32`.

- `wEntry` from the entry (0), region 1 the witness's 88 bytes: `g < written` goes to the search
  (10), RCX 40 bytes before the extents, RAX their 40-byte count; else to the padding (34).
- `wTest` from the search's head (10), no region but the stack: no extent left (RAX `0`) goes to
  the `expect` at 64, else to the extent's load (13).
- `wLoad` from 13, region 1 the next extent (at RCX + 40): `g < first + count` goes to the found
  extent (20), RCX on it, RDI its `first` and R8 its `count`; else on to the next (10).
- `wFound` from 20, region 1 the extent at RCX: the block's offset `(g + count·round − first)·12800`
  checked against the data's length (the slice panics at 49 and 54), then the return of its address.
- `wPad` from 34, region 1 the witness: `None` goes to the `expect` at 59; else the block of `round`
  at `count·round·12800` of the padding's data, checked as above, and its address returned.
- `wStop49` to `wStop64`: the calls of `slice_index_fail` and `expect_failed` (`Cfg.stop_call`).
-/

namespace ProverX64V3Clmul.KeccakGkr.WitLayer

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.WitnessLayer
open NativeRustcX64.Sym.Cfg (stopS)

@[expose] public section

/-- At the entry: region 0 the stack, RSP 8 into it; region 1 the witness, at RDI. -/
def entryS : SState := init [16, 88] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0)]

/-- At the search's head: region 0 the stack, RSP at its start. -/
def testS : SState := init [16] [(.rsp, .ptr 0 0)]

/-- At the extent's load: region 1 the next extent, 40 bytes after RCX. -/
def loadS : SState := init [16, 40] [(.rsp, .ptr 0 0)] [] [] [(.reg .rcx, 1, -40)]

/-- At the found extent: region 1 the extent, at RCX. -/
def foundS : SState := init [16, 40] [(.rsp, .ptr 0 0)] [] [] [(.reg .rcx, 1, 0)]

/-- At the padding: region 1 the witness, at RDI. -/
def padS : SState := init [16, 88] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)]

end

set_option Elab.async false

sym_walk wEntry := run code (jumpTable code) [10, 34] 0 entryS
sym_walk wTest := run code (jumpTable code) [13, 64] 10 testS
sym_walk wLoad := run code (jumpTable code) [10, 20] 13 loadS
sym_walk wFound := run code (jumpTable code) [49, 54] 20 foundS
sym_walk wPad := run code (jumpTable code) [49, 54, 59] 34 padS
sym_walk wStop49 := run code (jumpTable code) [] 49 stopS
sym_walk wStop54 := run code (jumpTable code) [] 54 stopS
sym_walk wStop59 := run code (jumpTable code) [] 59 stopS
sym_walk wStop64 := run code (jumpTable code) [] 64 stopS

@[expose] public section

open ProverX64V3Clmul.Pool.GPowers (keepsAll)

/-- The callee-saved registers. -/
abbrev savedRegs : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- The block's offset in words, `(g + count·round − first)·12800`, from the found extent's
`first` in RDI and `count` in R8. -/
def offS : Sym :=
  .bin .mul .W64 (.bin .sub .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .r8) (.reg .rsi)))
    (.reg .rdi)) (.lit 12800)

/-- The padding's block offset, `round·count·12800`. -/
def padOffS : Sym := .bin .mul .W64 (.bin .mul .W64 (.reg .rsi) (.load 1 56 8)) (.lit 12800)

/-- The data's length minus the offset compared with `12800`: `len − off ≤ 12799`. -/
def shortS (len off : Sym) : SBool :=
  (SBool.cmp .ult .W64 (.bin .sub .W64 len off) (.lit 12799)).or
    (SBool.cmp .eq .W64 (.bin .sub .W64 len off) (.lit 12799))

theorem entry_ok :
    wEntry.S0.reg .rsp = some (.ptr 0 0) ∧ wEntry.S0.mem = [⟨0, 0, 8, .reg .rax⟩] ∧
    wEntry.S0.reg .rdi = some (.ptr 1 0) ∧ keepsAll wEntry.S0 (.rsi :: .rdx :: savedRegs) = true ∧
    wEntry.S1.reg .rsp = some (.ptr 0 0) ∧ wEntry.S1.mem = [⟨0, 0, 8, .reg .rax⟩] ∧
    keepsAll wEntry.S1 (.rsi :: .rdx :: savedRegs) = true ∧
    wEntry.S1.reg .rcx = some (.bin .add .W64 (.lit 18446744073709551576) (.load 1 8 8)) ∧
    wEntry.S1.reg .rax = some (.bin .add .W64 (.bin .shl .W64 (.load 1 16 8) (.lit 3))
      (.bin .mul .W64 (.bin .shl .W64 (.load 1 16 8) (.lit 3)) (.lit 4))) := by heavy_decide

theorem test_ok : wTest.S0.reg .rsp = some (.ptr 0 0) ∧ wTest.S0.mem = [] ∧
    keepsAll wTest.S0 (.rax :: .rcx :: .rsi :: .rdx :: savedRegs) = true := by heavy_decide

theorem load_ok :
    wLoad.S0.reg .rsp = some (.ptr 0 0) ∧ wLoad.S0.mem = [] ∧
    keepsAll wLoad.S0 (.rsi :: .rdx :: savedRegs) = true ∧
    wLoad.S0.reg .rcx = some (.bin .add .W64 (.lit 40) (.reg .rcx)) ∧
    wLoad.S0.reg .rax = some (.bin .add .W64 (.lit 18446744073709551576) (.reg .rax)) ∧
    wLoad.S0.reg .rdi = some (.load 1 24 8) ∧ wLoad.S0.reg .r8 = some (.load 1 32 8) := by
  heavy_decide

theorem found_ok :
    wFound.S0.reg .rsp = some (.ptr 0 0) ∧ wFound.S0.mem = [] ∧
    wFound.S1.reg .rsp = some (.ptr 0 0) ∧ wFound.S1.mem = [] ∧
    wFound.S2.reg .rsp = some (.ptr 0 16) ∧ wFound.S2.mem = [] ∧
    wFound.S2.reg .rax = some (.bin .add .W64 (.load 1 8 8) (.bin .shl .W64 offS (.lit 3))) ∧
    keepsAll wFound.S2 savedRegs = true := by heavy_decide

theorem pad_ok :
    wPad.S0.reg .rsp = some (.ptr 0 0) ∧ wPad.S0.mem = [] ∧
    wPad.S1.reg .rsp = some (.ptr 0 0) ∧ wPad.S1.mem = [] ∧
    wPad.S2.reg .rsp = some (.ptr 0 0) ∧ wPad.S2.mem = [] ∧
    wPad.S3.reg .rsp = some (.ptr 0 16) ∧ wPad.S3.mem = [] ∧
    wPad.S3.reg .rax = some (.bin .add .W64 (.load 1 32 8) (.bin .shl .W64 padOffS (.lit 3))) ∧
    keepsAll wPad.S3 savedRegs = true := by heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.WitLayer
