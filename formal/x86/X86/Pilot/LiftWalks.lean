module

public import X86.Spec.Kit
public import X86.Code.F.New_call_31
public meta import X86.Code.F.New_call_31
public meta import X86.Sym

/-!
# Pilot: `stack_open::basis::Terms::lift`'s pool task, its walks (New_call_31, in progress)

The task of `collect_chunks(1 << lane_vars, |h| ...)` (`map_collect` of `[F128; 64]` items,
`crates/stable_prover/pcs/src/stack_open/basis.rs`): for each block `h` of the range, `out` zeroed (`memset`), each
pattern's `g = sum a[c] gamma_c[h]` over its claims whose range holds `h` (`field::mul`), `out += pi * g` when
`g != 0` (eight `F128x8` turns: `mul_unreduced`, `Acc8::reduce`), each ring's `add_chunk` over its part of the block
(`field::mul` of `e_lo` by `e_hi`, then `fold_row`'s byte-table XOR), then the block copied to the output (two
`memcpy`).

Frame: `push rbp; mov rsp, rbp`, five pushes, `andq $-32`, `sub 2784`. Region 0 is the aligned frame from 32 below
the final RSP (2816 bytes, `withAlign 0 5`, RSP `.ptr 0 32`): frame offset = RSP offset + 32; the call slot at 24.
The pushes and return address: 56 bytes at RBP - 40 (`SE`, `SX`).

Frame words (region-0 offsets): 40 `h`, 48 `&terms`, 56 the patterns' end, 64 the pattern pointer, 72 `&rings`,
80 the rings' end, 88 `64 h`... (see the walks' writes), 96 the output base, 104 `e`, 128 `a.ptr`, 136 `a.len`;
`out` at 736..1760 (1024 bytes), the scratch at 1760 (`mul_unreduced`'s accumulator, the product bytes).

Closure (RDI, 40 bytes): +0 `&terms`, +8 `a.ptr`, +16 `a.len`, +24 `&rings` (a `Vec` of 88-byte `(RingFold, offset,
len)`), +32 the output base. `Terms`: claims at +8 (ptr) / +16 (len), patterns at +32 / +40. A pattern is 1048
bytes: claims `Vec` (ptr +8, len +16), `pi` at +24. A `ClaimBlocks` is 40 bytes: `gamma` (ptr +8, len +16), range
+24..+32. A ring entry: `eq_lo` (ptr +8, len +16), `eq_hi` (ptr +32, len +40), tables +56, rows +64, offset +72,
len +80.
-/

namespace X86.Pilot.LiftWalks

open X86.Sym X86.Code.F.New_call_31

@[expose] public section

def SE : SState := init [56] [(.rsp, .ptr 0 48)]
def SP : SState := (init [2816, 40] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]).withAlign 0 5
def SM : SState := (init [2816] [(.rsp, .ptr 0 32)]).withAlign 0 5
def SX : SState := init [56] [(.rbp, .ptr 0 40)]
/-- After `memset`: `Terms` (region 1, at frame word 48). -/
def SA : SState := ((init [2816, 72] [(.rsp, .ptr 0 32)]).withAlias (.load 0 48 8) 1 0).withAlign 0 5
/-- The pattern head: `Terms` (1), the pattern at RBX (2). -/
def SQ : SState := (((init [2816, 72, 1048] [(.rsp, .ptr 0 32)]).withAlias (.load 0 48 8) 1 0).withAlias (.reg .rbx) 2
  0).withAlign 0 5

/-- The claim index `pattern.claims[r14]`, the claim's `ClaimBlocks`, `a[c]`, `gamma_c[h]`. -/
def ciS : Sym := .bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .r14) (.lit 8))
def cS : Sym := .bin .add .W64 (.load 1 8 8) (.bin .mul .W64 (.bin .add .W64 (.load 2 0 8) (.bin .mul .W64 (.load 2 0 8)
  (.lit 4))) (.lit 8))
def aS : Sym := .bin .add .W64 (.load 0 128 8) (.bin .shl .W64 (.load 2 0 8) (.lit 4))
def gS : Sym := .bin .add .W64 (.load 3 8 8) (.bin .shl .W64 (.load 0 40 8) (.lit 4))
/-- The claim head: `Terms` (1), the index (2), the claim (3), `a[c]` (4), `gamma_c[h]` (5). -/
def SC : SState := (((((init [2816, 72, 8, 40, 16, 16] [(.rsp, .ptr 0 32)]).withAlias (.load 0 48 8) 1 0).withAlias ciS 2
  0).withAlias cS 3 0).withAlias aS 4 0).withAlias gS 5 0 |>.withAlign 0 5
/-- The `g` test: the pattern at RBX (1). -/
def SG : SState := ((init [2816, 1048] [(.rsp, .ptr 0 32)]).withAlias (.reg .rbx) 1 0).withAlign 0 5
/-- Vector turn `k`: R14 = `128 k`, the pattern at RBX (1). -/
def SV (k : Nat) : SState := ((init [2816, 1048] [(.rsp, .ptr 0 32), (.r14, .lit (128 * k)), (.r13, .ptr 0 1760),
  (.r15, .ptr 0 480), (.r12, .ptr 0 608)]).withAlias (.reg .rbx) 1 0).withAlign 0 5
def SV3 (k : Nat) : SState := (init [2816] [(.rsp, .ptr 0 32), (.r14, .lit (128 * k))]).withAlign 0 5
/-- The rings: their `Vec` (1, at frame word 72). -/
def SR0 : SState := ((init [2816, 24] [(.rsp, .ptr 0 32)]).withAlias (.load 0 72 8) 1 0).withAlign 0 5
/-- A ring entry at RDX (1). -/
def SR : SState := ((init [2816, 88] [(.rsp, .ptr 0 32)]).withAlias (.reg .rdx) 1 0).withAlign 0 5
/-- `eq_hi[q]` after the `DIV`. -/
def ehS : Sym := .bin .add .W64 (.load 0 144 8) (.bin .shl .W64 (.reg .rax) (.lit 4))
def SD2 : SState := ((init [2816, 16] [(.rsp, .ptr 0 32)]).withAlias ehS 1 0).withAlign 0 5
/-- `eq_lo[lo + j]`. -/
def elS : Sym := .bin .add .W64 (.load 0 192 8) (.bin .shl .W64 (.reg .rbx) (.lit 4))
def SI : SState := ((init [2816, 16] [(.rsp, .ptr 0 32)]).withAlias elS 1 0).withAlign 0 5

/-- The byte loop of `fold_row`: the product byte at frame 1760 + RSI (RSI below 16), the table entry at RDX plus 16
times that byte (region 1). -/
def byS : Sym := .bin .shl .W32 (.un (.zext .W8) .W32 (.loadx 0 1760 (.reg .rsi) 1)) (.lit 4)
def tbS : Sym := .bin .add .W64 (.reg .rdx) byS
def SB : SState := (((init [2816, 16] [(.rsp, .ptr 0 32)]).withBound (.reg .rsi) 16).withAlias tbS 1 0).withAlign 0 5
/-- The `out` update at offset `c0` of the block (`c0 < 64`): R14 the element at `c0`, R15 sixteen times the bounded
element index (var 0). -/
def SO (c0 : Nat) : SState := ((init [2816] [(.rsp, .ptr 0 32), (.r15, .bin .shl .W64 (.var 0) (.lit 4)),
  (.r14, .ptr 0 (736 + 16 * c0))]).withBound (.var 0) (64 - c0)).withAlign 0 5

sym_walk wE := run code jumps [10] 0 SE
sym_walk wP := run code jumps [24, 334] 10 SP
sym_walk wM := run code jumps [] 24 SM
sym_walk wA := run code jumps [39, 158] 30 SA
sym_walk wQ := run code jumps [52, 96] 39 SQ
sym_walk wC := run code jumps [52, 96] 52 SC
sym_walk wF := run code jumps [52, 96] 81 SM
sym_walk wG := run code jumps [109, 39, 158] 96 SG
def wV (k : Nat) : Option (List Leaf) := run code jumps [] 109 (SV k)
sym_walk wV2 := run code jumps [] 136 SM
def wV3 (k : Nat) : Option (List Leaf) := run code jumps [109, 39, 158] 139 (SV3 k)
sym_walk wR0 := run code jumps [174, 316] 158 SR0
sym_walk wR := run code jumps [228, 174, 316] 174 SR
sym_walk wD1 := run code jumps [233] 228 SM
sym_walk wD2 := run code jumps [266, 228, 174, 316] 234 SD2
sym_walk wI := run code jumps [] 266 SI
sym_walk wI2 := run code jumps [284, 297] 276 SM
sym_walk wF1 := run code jumps [] 316 SM
sym_walk wF2 := run code jumps [] 327 SM
sym_walk wF3 := run code jumps [24, 334] 331 SM
sym_walk wX := run code jumps [] 334 SX
sym_walk wB := run code jumps [284, 297] 284 SB
def wO (c0 : Nat) : Option (List Leaf) := run code jumps [266, 228, 174, 316] 297 (SO c0)

theorem wE_ok : (wE.S0.reg .rbp == some (.ptr 0 40) && loadSym wE.S0.mem 0 0 8 == .reg .rbx &&
    loadSym wE.S0.mem 0 8 8 == .reg .r12 && loadSym wE.S0.mem 0 16 8 == .reg .r13 &&
    loadSym wE.S0.mem 0 24 8 == .reg .r14 && loadSym wE.S0.mem 0 32 8 == .reg .r15 &&
    loadSym wE.S0.mem 0 40 8 == .reg .rbp && writesWithin wE.S0 [(0, 0, 48)]) = true := by decide +kernel

theorem wX_ok : (wX.S0.reg .rbx == some (.load 0 0 8) && wX.S0.reg .r12 == some (.load 0 8 8) &&
    wX.S0.reg .r13 == some (.load 0 16 8) && wX.S0.reg .r14 == some (.load 0 24 8) &&
    wX.S0.reg .r15 == some (.load 0 32 8) && wX.S0.reg .rbp == some (.load 0 40 8) &&
    wX.S0.reg .rsp == some (.ptr 0 56) && wX.S0.mem == []) = true := by decide +kernel

theorem wM_ok : (wM.S0.reg .rdx == some (.lit 1024) && wM.S0.reg .rsi == some (.lit 0) &&
    wM.S0.reg .rdi == some (.reg .r15) && wM.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym wM.S0.mem 0 40 8 == .reg .rsi && writesWithin wM.S0 [(0, 24, 32), (0, 40, 48)]) = true := by
  decide +kernel

theorem wB_ok : (wB.S0.reg .rax == some (.bin .xor .W64 (.reg .rax) (.load 1 0 8)) &&
    wB.S0.reg .rcx == some (.bin .xor .W64 (.reg .rcx) (.load 1 8 8)) &&
    wB.S0.reg .rdx == some (.bin .add .W64 (.lit 4096) (.reg .rdx)) &&
    wB.S0.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 1)) && wB.S0.mem == []) = true := by decide +kernel

end

end X86.Pilot.LiftWalks
