module

public import NativeRustcVmX64.Sumcheck.Common
public import NativeRustcVmX64.Code.Vm.AccumulateSide
public import NativeRustcVmX64.Code.Vm.Names

/-!
# `accumulate_side`'s symbolic states (x86-64)

Region 0 is the 11760-byte frame below the entry's RSP and the return address (`F = 11760`: six
pushes at `11712` to `11752`, RSP at offset `8` in the body, a callee's return address at `0`);
the eleven stack arguments above it are region 1 where a block reads them (`argAliases`: frame
offset `11768 + 8 i` is region 1's `8 i`). No state has the arguments beside an array the
contract does not set apart from them: `b2`, `b19` and `b24` run in two parts (`b2a`, `b2b`, …).

- `entryS` (`b0`), `slS` (`b16`): the side layout (region 2) at the first stack argument;
- `fS`: the frame; `aS`: the frame and the arguments;
- `kAS` (`b2a`): framework placement `i` (region 2, R12 + RBP); `kBS` (`b2b`): fingerprint `i`
  (region 1, RCX + RBP);
- `oS` (`b8`): framework placement (region 1, R12);
- `zS` (`b13`, `b14`): the 176 bytes from RSP + RAX; a turn writes the packed term fields
  starting at offsets 128 and 152 (region 0);
- `pS` (`b18`): the side layout's 88 bytes from its table placement `j` (region 2, the side layout
  + R12; the placement at its offset `72`);
- `bS` (`b19a`, `b21`): block (region 1, the blocks + R12);
- `tS` (`b22`): `TABLES` (region 1 at its label), the owner times five below `26`;
- `hS` (`b24a`): the layout's first 120 bytes (region 1), the owner below `6`;
- `outS` (`b31`, `b32`): the output (region 1, the frame word at `80`).
-/

namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.AccumulateSide

@[expose] public section

/-- The frame's bytes. -/
abbrev F : Nat := 11760

/-- The frame's slots: the pushed registers. -/
def slots : Slots :=
  [(11752, .rbp), (11744, .r15), (11736, .r14), (11728, .r13), (11720, .r12), (11712, .rbx)]


/-- The stack arguments' aliases: frame offset `11768 + 8 i` is region 1's `8 i`. -/
def argAliases : List (Sym × Nat × Int) :=
  (List.range 11).map fun i ↦ (.ptr 0 ((11768 + 8 * i : Nat) : Int), 1, ((8 * i : Nat) : Int))

/-- The side layout's address (the first stack argument). -/
abbrev slA : Sym := .load 1 0 8

/-- `b2`'s first 15 directives (to the fingerprints' address) and the rest. -/
def b2a : List Directive := b2.take 15
def b2b : List Directive := b2.drop 15
/-- `b19`'s first 4 directives (to the block's tuple) and the rest. -/
def b19a : List Directive := b19.take 4
def b19b : List Directive := b19.drop 4
/-- `b24`'s first 22 directives (to the layout's words) and the rest. -/
def b24a : List Directive := b24.take 22
def b24b : List Directive := b24.drop 22

def entryS : SState :=
  init [11768, 88, 952] [(.rsp, .ptr 0 11760)] [] [] (argAliases ++ [(slA, 2, 0)])
def fS : SState := init [11768] [(.rsp, .ptr 0 8)]
/-- The frame and ordinary loader slot at the raw indirect copy call. -/
def copyS : SState :=
  (init [11768, 8] [(.rsp, .ptr 0 8)] [] [] [(.gotSlot "memcpy", 1, 0)]).withKnownBytes
    1 0 8 (.label "memcpy")
def aS : SState := init [11768, 88] [(.rsp, .ptr 0 8)] [] [] argAliases
def slS : SState := init [11768, 88, 952] [(.rsp, .ptr 0 8)] [] [] (argAliases ++ [(slA, 2, 0)])
def kAS : SState :=
  init [11768, 88, 16] [(.rsp, .ptr 0 8)] [] []
    (argAliases ++ [(.bin .add .W64 (.reg .r12) (.reg .rbp), 2, 0)])
def kBS : SState :=
  init [11768, 16] [(.rsp, .ptr 0 8)] [] [] [(.bin .add .W64 (.reg .rcx) (.reg .rbp), 1, 0)]
def oS : SState := init [11768, 16] [(.rsp, .ptr 0 8)] [] [] [(.reg .r12, 1, 0)]
def zS : SState := init [176] [] [] [] [(.bin .add .W64 (.reg .rsp) (.reg .rax), 0, 0)]
def pS : SState :=
  init [11768, 88, 88] [(.rsp, .ptr 0 8)] [] []
    (argAliases ++ [(.bin .add .W64 slA (.reg .r12), 2, 0)])
def bS : SState :=
  init [11768, 16] [(.rsp, .ptr 0 8)] [] [] [(.bin .add .W64 (.load 0 96 8) (.reg .r12), 1, 0)]
/-- The owner times five, as `leaq (%rsi,%rsi,4)` computes it. -/
def five : Sym := .bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rsi) (.lit 4))
def tS : SState := init [11768, 240] [(.rsp, .ptr 0 8)] [(NativeRustcVmX64.Vm.Symbols.rodata6Label, 1)] [(five, 26)]
def hS : SState :=
  init [11768, 128] [(.rsp, .ptr 0 8)] [] [(.load 0 48 8, 6)] [(.load 0 104 8, 1, 0)]
def outS : SState := init [11768, 24] [(.rsp, .ptr 0 8)] [] [] [(.load 0 80 8, 1, 0)]

end

end NativeRustcVmX64.Bus.AccumulateSide
