module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Field.BitFoldNew
public import ProverX64V3Clmul.BitFold.NibGen

/-!
# `BitFold::new`, x86v3clmul: the cuts

The function (`ProverX64V3Clmul.Field.BitFoldNew`) by its cuts (`Elf.X64.Sym.Cfg.Cut2`). Region 0 is
the frame: the 6560 bytes below the entry's RSP and the return address. A body offset `x` (from RSP
after the prologue) is frame offset `x + 8`; offset 0 is a callee's return address. Its words:

- 8 to 32: the scratch copy of a weight (`vmovaps %xmm0, (%rsp)`);
- 32, 40, 48: the nibble vector's capacity, buffer and length;
- 56: the weights' count, then the end of the weights; 64: the tables' block; 72: `n_chunks`;
  80: the result's address;
- 88 to 184: the nibble tables being built; 184 to 6400: the byte table being built;
- 6512 to 6552: the six pushed registers; 6560: the return address.

Region 1 is the result (RDI, 56 bytes), regions 2, 3, 4 the GOT slots of `malloc`, `memset`, `memcpy`
(read-only label regions). The cuts:

- `entry` (directive 0): the row length's checks, then `malloc(6216 n_chunks)`;
- `alloc1` (38, after `malloc`): the tables' block (ghost 21) or a null pointer;
- `zeroed` (55, after `memset`): the byte table of chunk `j` (ghost 23) zero, RBX the chunk's
  eight weights (ghost 24);
- `tab` (58, `.LBB744_9`): entry `v` (ghost 40) of the subset-sum loop; region 5 the chunk's
  weights, region 6 the chunk's table in the block;
- `copied` (78, after `memcpy`): table `j` in its block;
- `alloc2` (89, after the second `malloc`): the nibble block (ghost 26) or a null pointer;
- `nib` (126, `.LBB744_22`): output byte `o` (ghost 30) of chunk `j` (region 5); the entry
  `r13` (ghost 28) is region 6 (born), 64 bytes of the nibble block (`nibAlias`).
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame's size below the entry's RSP. -/
abbrev frameSize : Nat := 6560

/-- The GOT slots the function calls through. -/
def gotSyms : List Label := ["malloc", "memset", "memcpy"]

/-- The frame's words: the return address and the six pushed registers. -/
def frameWords : List Write :=
  [⟨0, 6560, 8, .var 16⟩, ⟨0, 6552, 8, .var Reg64.rbp.idx⟩, ⟨0, 6544, 8, .var Reg64.r15.idx⟩,
    ⟨0, 6536, 8, .var Reg64.r14.idx⟩, ⟨0, 6528, 8, .var Reg64.r13.idx⟩,
    ⟨0, 6520, 8, .var Reg64.r12.idx⟩, ⟨0, 6512, 8, .var Reg64.rbx.idx⟩]

/-- The GOT slots' words. -/
def gotWs : List Write := gotWords 1 gotSyms

/-- The GOT slots' label regions. -/
def gotLs : List (Label × Nat) := [(gotLabel "malloc", 2), (gotLabel "memset", 3), (gotLabel "memcpy", 4)]

/-- The regions every cut has: the frame, the result, the GOT slots. -/
def baseRs : List (Nat × Nat) := [(17, 6568), (5, 56), (18, 8), (19, 8), (20, 8)]

/-- RSP is 16-aligned in the body (`vmovaps` to the scratch copy). -/
def alignRsp : Sym × Nat := alignFactAt 0 8 16

/-- The entry: the frame, the result at RDI, the GOT slots. -/
def entry : Cut2 := Cut2.entryGot frameSize [(Reg64.rdi.idx, 56)] gotSyms 38

/-- The locals after the entry: the weights' count (RDX, ghost 3) and `n_chunks` (ghost 22). -/
def countWords : List Write := [⟨0, 56, 8, .var Reg64.rdx.idx⟩, ⟨0, 72, 8, .var 22⟩]

/-- After the first `malloc`: RAX the block (ghost 21), RBX the result, R14 the weights. -/
def alloc1 : Cut2 where
  i := 38
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rax, .var 21), (.rbx, .ptr 1 0), (.r14, .var Reg64.rsi.idx)]
  words := frameWords ++ gotWs ++ countWords
  labels := gotLs
  ro := [2, 3, 4]
  dirty := [(0, 0, 6560)]
  ret := 55

/-- The locals of the tables' loop: the count, the block (ghost 21), `n_chunks`, the result. -/
def tabWords : List Write :=
  [⟨0, 56, 8, .var Reg64.rdx.idx⟩, ⟨0, 64, 8, .var 21⟩, ⟨0, 72, 8, .var 22⟩, ⟨0, 80, 8, .ptr 1 0⟩]

/-- The registers of the tables' loop: R13 the stack table, RBP and R12 `memset` and `memcpy`, R14
the weights, R15 the chunk `j` (ghost 23). -/
def tabRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r13, .ptr 0 184), (.rbp, .label "memset"), (.r12, .label "memcpy"),
    (.r14, .var Reg64.rsi.idx), (.r15, .var 23)]

/-- After `memset`: the byte table of chunk `j` zero; RBX the chunk's weights (ghost 24). A call's
new region must be writable, so the weights become region 5 at the next edge. -/
def zeroed : Cut2 where
  i := 55
  rs := baseRs
  regs := (.rbx, .var 24) :: tabRegs
  words := frameWords ++ gotWs ++ tabWords
  bounds := [alignRsp]
  labels := gotLs
  ro := [2, 3, 4]
  dirty := [(0, 0, 6560)]
  ret := 78

/-- The stack table's entry `v` (ghost 40) at `.LBB744_9`: RCX is its last word's address. -/
def tabPtr : Sym := .bin .add .W64 (.ptr 0 200) (.bin .mul .W64 (.var 40) (.lit 24))

/-- `tzcnt v`, the weight entry `v` adds. -/
def tzSym : Sym := .un .ctz .W64 (.var 40)

/-- `blsr v`, the entry `v` adds to. -/
def lowSym : Sym := .bin .and .W64 (.var 40) (.bin .sub .W64 (.var 40) (.lit 1))

/-- `3 x`, as `leaq (%x,%x,2)` computes it: a weight's or an entry's index in words. -/
def x3 (x : Sym) : Sym := .bin .add .W64 x (.bin .mul .W64 x (.lit 2))

/-- `.LBB744_9`, entry `v` (ghost 40) of the subset-sum loop: RAX `v`, RCX `tabPtr`; region 6 the
chunk's table in the tables' block (born, base ghost 25), `memcpy`'s destination. -/
def tab : Cut2 where
  i := 58
  rs := baseRs ++ [(24, 192), (25, 6216)]
  regs := (.rax, .var 40) :: (.rcx, tabPtr) :: (.rbx, .ptr 5 0) :: tabRegs
  words := frameWords ++ gotWs ++ tabWords
  bounds := [alignRsp, (.var 40, 256), (x3 tzSym, 22), (x3 lowSym, 763)]
  labels := gotLs
  ro := [2, 3, 4, 5]
  born := [6]
  dirty := [(0, 0, 6560), (6, 0, 6216)]
  ret := 78

/-- After `memcpy`: table `j` in the tables' block. -/
def copied : Cut2 where
  i := 78
  rs := baseRs
  regs := tabRegs
  words := frameWords ++ gotWs ++ tabWords
  labels := gotLs
  ro := [2, 3, 4]
  dirty := [(0, 0, 6560)]
  ret := 55

/-- After the tables' loop (directive 81): the second `malloc` next. -/
def tabDone : Cut2 where
  i := 81
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.r14, .var Reg64.rsi.idx)]
  words := frameWords ++ gotWs ++ tabWords
  labels := gotLs
  ro := [2, 3, 4]
  dirty := [(0, 0, 6560)]
  ret := 89

/-- After the second `malloc`: RAX the nibble block (ghost 26), RBX the weights' count, R14 the
weights. -/
def alloc2 : Cut2 where
  i := 89
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rax, .var 26), (.rbx, .var Reg64.rdx.idx), (.r14, .var Reg64.rsi.idx)]
  words := frameWords ++ gotWs ++ tabWords
  labels := gotLs
  ro := [2, 3, 4]
  dirty := [(0, 0, 6560)]

/-- The nibble entry `r13` (ghost 28) of the block (ghost 26): region 6. -/
def nibAlias : Sym := mkAdd64 (.var 26) (mkBin .shl .W64 (.var 28) (.lit 6))

/-- The locals of the nibble loop: the vector's capacity (ghost 34), buffer, length, the weights'
end (ghost 35), the tables' block, `n_chunks`, the result. -/
def nibWords : List Write :=
  [⟨0, 32, 8, .var 34⟩, ⟨0, 40, 8, .var 26⟩, ⟨0, 48, 8, .var 28⟩, ⟨0, 56, 8, .var 35⟩,
    ⟨0, 64, 8, .var 21⟩, ⟨0, 72, 8, .var 22⟩, ⟨0, 80, 8, .ptr 1 0⟩]

/-- `.LBB744_22`: output byte `o` (ghost 30) of the chunk (region 5, R15), R14 the chunk's end
(ghost 32), R13 the entry (ghost 28), RAX the block; region 6 the entry's 64 bytes. -/
def nib : Cut2 where
  i := 126
  rs := baseRs ++ [(24, 192), (29, 64)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 30), (.r13, .var 28), (.r15, .ptr 5 0), (.r14, .var 32),
    (.rax, .var 26), (.rbx, .ptr 0 216), (.r12, .ptr 0 32)]
  words := frameWords ++ gotWs ++ nibWords
  bounds := [alignRsp, (limbIdx, 3)]
  aliases := [(nibAlias, 6, 0)]
  labels := gotLs
  ro := [2, 3, 4, 5]
  born := [6]
  dirty := [(0, 0, 6560), (6, 0, 64)]
  ret := 266

/-- The cuts of the walks: the cuts above, and the calls of stop entries whose return address is not
their walk's (`capacity_overflow` at 31, `panic_fmt` at `.LBB744_50`, `handle_error` at `.LBB744_52`
and `.LBB744_15`), each run on its own (`stop_call`). -/
def cuts : List Nat := [31, 38, 55, 58, 78, 81, 89, 126, 299, 307, 311]

end

end ProverX64V3Clmul.BitFold
