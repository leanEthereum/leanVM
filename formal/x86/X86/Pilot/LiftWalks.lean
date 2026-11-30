module

public import X86.Spec.Kit
public import X86.Code.F.New_call_31
public meta import X86.Code.F.New_call_31
public meta import X86.Sym

/-!
# Pilot: `stack_open::basis::Terms::lift`'s pool task, its walks and their checks (New_call_31)

The task of `collect_chunks(1 << lane_vars, |h| ...)` (`map_collect` of `[F128; 64]` items,
`crates/stable_prover/pcs/src/stack_open/basis.rs`): for each block `h` of the range, `out` zeroed (`memset`), each
pattern's `g = sum a[c] gamma_c[h]` over its claims whose range holds `h` (`field::mul`), `out += pi * g` when
`g != 0` (eight `F128x8` turns: `mul_unreduced`, `Acc8::reduce`), each ring's `add_chunk` over its part of the block
(`field::mul` of `e_lo` by `e_hi`, then `fold_row`'s byte-table XOR), then the block copied to the output (two
`memcpy`).

Frame: `push rbp; mov rsp, rbp`, five pushes, `andq $-32`, `sub 2784`. Region 0 is the aligned frame from 32 below
the final RSP (2816 bytes, `withAlign 0 5`, RSP `.ptr 0 32`): frame offset = RSP offset + 32; the call slot at 24.
The pushes and return address: 56 bytes at RBP - 40 (`SE`, `SX`).

Frame words (region-0 offsets): 40 `h`, 48 `&terms`, 56 the patterns' end (then a ring part's `start`), 64 the
pattern pointer (then `done` plus the run), 72 `&rings`, 80 `64 h`, 88 the ring pointer, 96 the output base, 104 `e`,
112 the rings' end, 120 `64 h + 64`, 128 `a.ptr`, 136 `a.len`. A ring part's: 144 `eq_hi.ptr`, 152 `eq_lo.ptr`, 160
the slice of `out`, 168 `eq_lo.len`, 176 the part's length, 184 `eq_hi.len`, 192 `&eq_lo[lo]` (in the claim loop the
pattern's claims), 224 the tables, 256 their count, 288 / 320 `e_hi`'s high / low word. A vector turn's: `out`'s chunk
copied at 192..224 and 256..352, the splat of `g` at 224..256, `reduce`'s result at 352..480, `pi`'s chunk at
480..608, four splats at 608..736. `out` at 736..1760 (1024 bytes), the scratch at 1760 (`mul_unreduced`'s
accumulator, the product's bytes, the copy-out).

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
def SC : SState := (((((init [2816, 72, 8, 40, 16, 16] [(.rsp, .ptr 0 32)]).withAlias (.load 0 48 8) 1 0).withAlias
  ciS 2 0).withAlias cS 3 0).withAlias aS 4 0).withAlias gS 5 0 |>.withAlign 0 5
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

/-! ## The leaves' checks

One theorem per leaf state the proof continues from; a trap leaf (`ud2`) has none, its condition refuted from the
precondition. `kp S qs`: the registers `qs` as the walk's start had them. -/

def kp (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def mulL : Label := "_RNvNtCskB3gjX9qNab_17stable_primitives5field3mul"
def mulUL : Label := "_RNvMs_NtNtNtCskB3gjX9qNab_17stable_primitives5field5lanes3x86NtB4_6F128x813mul_unreduced"
def redL : Label := "_RNvMs0_NtNtNtCskB3gjX9qNab_17stable_primitives5field5lanes3x86NtB5_4Acc86reduce"

theorem wM_kp : (loadSym wM.S0.mem 0 24 8 == .retAddr && kp wM.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    wM.S0.regions == [2816]) = true := by decide +kernel

theorem wB_kp : (wB.S0.reg .rsp == some (.ptr 0 32) && kp wB.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    wB.S0.regions == [2816, 16]) = true := by decide +kernel

/-- The prologue: to the exit (an empty range), or to the block head with the closure's words in the frame. -/
theorem wP_0 : (wP.S0.reg .rsp == some (.ptr 0 32) && kp wP.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    writesWithin wP.S0 [(0, 104, 112)] && wP.S0.regions == [2816, 40]) = true := by decide +kernel

theorem wP_1 : (wP.S1.reg .rsp == some (.ptr 0 32) && wP.S1.reg .r15 == some (.ptr 0 736) &&
    wP.S1.reg .rsi == some (.reg .rsi) && kp wP.S1 [.rbx, .rbp, .r12, .r13, .r14] &&
    loadSym wP.S1.mem 0 48 8 == .load 1 0 8 && loadSym wP.S1.mem 0 72 8 == .load 1 24 8 &&
    loadSym wP.S1.mem 0 96 8 == .load 1 32 8 && loadSym wP.S1.mem 0 104 8 == .reg .rdx &&
    loadSym wP.S1.mem 0 128 8 == .load 1 8 8 && loadSym wP.S1.mem 0 136 8 == .load 1 16 8 &&
    writesWithin wP.S1 [(0, 48, 56), (0, 72, 80), (0, 96, 112), (0, 128, 144)] &&
    wP.S1.regions == [2816, 40]) = true := by decide +kernel

/-- Past `memset`: no pattern (to the rings), or the first pattern in RBX and the patterns' end at 56. -/
def patEnd : Sym := .bin .add .W64 (.load 1 32 8) (.bin .mul .W64 (.load 1 40 8) (.lit 1048))

theorem wA_0 : (wA.S0.reg .rsp == some (.ptr 0 32) && kp wA.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    wA.S0.mem == [] && wA.S0.regions == [2816, 72]) = true := by decide +kernel

theorem wA_1 : (wA.S1.reg .rsp == some (.ptr 0 32) && wA.S1.reg .rbx == some (.load 1 32 8) &&
    kp wA.S1 [.rbp, .r12, .r13, .r14, .r15] && loadSym wA.S1.mem 0 56 8 == patEnd &&
    writesWithin wA.S1 [(0, 56, 64)] && wA.S1.regions == [2816, 72]) = true := by decide +kernel

/-- The pattern head: no claim (`g = 0`, to the test), or the claim loop's start. -/
theorem wQ_0 : (wQ.S0.reg .rsp == some (.ptr 0 32) && wQ.S0.reg .rsi == some (.load 0 40 8) &&
    wQ.S0.reg .r8 == some (.lit 0) && wQ.S0.reg .r10 == some (.lit 0) &&
    kp wQ.S0 [.rbx, .rbp, .r13, .r14, .r15] && wQ.S0.mem == [] && wQ.S0.regions == [2816, 72, 1048]) = true := by
  decide +kernel

theorem wQ_1 : (wQ.S1.reg .rsp == some (.ptr 0 32) && wQ.S1.reg .rsi == some (.load 0 40 8) &&
    wQ.S1.reg .rdi == some (.load 2 8 8) && wQ.S1.reg .r8 == some (.lit 0) && wQ.S1.reg .r10 == some (.lit 0) &&
    wQ.S1.reg .r12 == some (.load 2 16 8) && wQ.S1.reg .r14 == some (.lit 0) &&
    wQ.S1.reg .r15 == some (.load 1 16 8) && kp wQ.S1 [.rbx, .rbp, .r13] &&
    loadSym wQ.S1.mem 0 64 8 == .reg .rbx && loadSym wQ.S1.mem 0 192 8 == .load 2 8 8 &&
    writesWithin wQ.S1 [(0, 64, 72), (0, 192, 200)] && wQ.S1.regions == [2816, 72, 1048]) = true := by
  decide +kernel

/-- A claim whose range misses `h`: the next claim. -/
theorem wC_1 : (wC.S1.reg .rsp == some (.ptr 0 32) && wC.S1.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    kp wC.S1 [.rbx, .rbp, .r12, .r13, .r15, .rsi, .rdi, .r8, .r10] && wC.S1.mem == [] &&
    wC.S1.regions == [2816, 72, 8, 40, 16, 16]) = true := by decide +kernel

/-- A claim whose range holds `h`: `field::mul(a[c], gamma_c[h])`, the partial `g` saved in RBX:R13 (low in RBX). -/
theorem wC_4 : (wC.S4.reg .rsp == some (.ptr 0 24) && wC.S4.reg .rdi == some (.load 4 0 8) &&
    wC.S4.reg .rsi == some (.load 4 8 8) && wC.S4.reg .rdx == some (.load 5 0 8) &&
    wC.S4.reg .rcx == some (.load 5 8 8) && wC.S4.reg .rbx == some (.reg .r10) &&
    wC.S4.reg .r13 == some (.reg .r8) && kp wC.S4 [.rbp, .r12, .r14, .r15] &&
    loadSym wC.S4.mem 0 24 8 == .retAddr && writesWithin wC.S4 [(0, 24, 32)] &&
    wC.S4.regions == [2816, 72, 8, 40, 16, 16]) = true := by decide +kernel

/-- Back from `field::mul`: the product XORed into `g` (R8 high, R10 low), the next claim. -/
theorem wF_0 : (wF.S0.reg .rsp == some (.ptr 0 32) && wF.S0.reg .rbx == some (.load 0 64 8) &&
    wF.S0.reg .rsi == some (.load 0 40 8) && wF.S0.reg .rdi == some (.load 0 192 8) &&
    wF.S0.reg .r8 == some (.bin .xor .W64 (.reg .r13) (.reg .rdx)) &&
    wF.S0.reg .r10 == some (.bin .xor .W64 (.reg .rbx) (.reg .rax)) &&
    wF.S0.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && kp wF.S0 [.rbp, .r12, .r13, .r15] &&
    wF.S0.mem == [] && wF.S0.regions == [2816]) = true := by decide +kernel

/-- `g = 0`: the next pattern, or the rings. -/
theorem wG_0 : (wG.S0.reg .rsp == some (.ptr 0 32) && wG.S0.reg .rbx == some (.bin .add .W64 (.lit 1048) (.reg .rbx)) &&
    wG.S0.reg .r12 == some (.ptr 0 608) && wG.S0.reg .r13 == some (.ptr 0 1760) &&
    wG.S0.reg .r15 == some (.ptr 0 480) && kp wG.S0 [.rbp, .r14] && wG.S0.mem == [] &&
    wG.S0.regions == [2816, 1048]) = true := by decide +kernel

/-- `g` as an XMM (R10 low, R8 high) and its broadcast, word `j` of the splat at frame `224 + 8 j`. -/
def gX : VSym := .bin (.unpack 64 false) .W128 (.lanes4 (.reg .r10) (.lit 0) (.lit 0) (.lit 0))
  (.lanes4 (.reg .r8) (.lit 0) (.lit 0) (.lit 0))
def spW (j : Nat) : Sym := .vlane (.un .low .W256 (.bin (.insert128 1) .W256 gX gX)) j

/-- `g != 0`: the splat stored, the vector loop's start. -/
theorem wG_1 : (wG.S1.reg .rsp == some (.ptr 0 32) && wG.S1.reg .r14 == some (.lit 0) &&
    wG.S1.reg .r12 == some (.ptr 0 608) && wG.S1.reg .r13 == some (.ptr 0 1760) &&
    wG.S1.reg .r15 == some (.ptr 0 480) && kp wG.S1 [.rbx, .rbp] &&
    loadSym wG.S1.mem 0 224 8 == spW 0 && loadSym wG.S1.mem 0 232 8 == spW 1 &&
    loadSym wG.S1.mem 0 240 8 == spW 2 && loadSym wG.S1.mem 0 248 8 == spW 3 &&
    writesWithin wG.S1 [(0, 224, 256)] && wG.S1.regions == [2816, 1048]) = true := by decide +kernel

/-- Where word `w < 16` of `out`'s chunk sits in the copy the vector turn makes: 192 (`w < 4`), 320, 288, 256. -/
def cpO (w : Nat) : Nat := [192, 320, 288, 256].getD (w / 4) 0 + 8 * (w % 4)

/-- The `mul_unreduced` call of turn `k`: `out`'s chunk `k` copied (`cpO`), `pi`'s chunk at 480, four splats at 608,
the accumulator at 1760. -/
def vOk (k : Nat) : Bool :=
  match wV k with
  | some [lf] =>
    lf.stop == .call mulUL 136 && lf.S.reg .rsp == some (.ptr 0 24) && lf.S.reg .rdi == some (.ptr 0 1760) &&
      lf.S.reg .rsi == some (.ptr 0 480) && lf.S.reg .rdx == some (.ptr 0 608) &&
      lf.S.reg .r14 == some (.lit (128 * k)) && lf.S.reg .r12 == some (.ptr 0 608) &&
      lf.S.reg .r13 == some (.ptr 0 1760) && lf.S.reg .r15 == some (.ptr 0 480) && kp lf.S [.rbx, .rbp] &&
      loadSym lf.S.mem 0 24 8 == .retAddr &&
      (List.range 16).all (fun w => loadSym lf.S.mem 0 (cpO w) 8 == .load 0 (736 + 128 * k + 8 * w) 8) &&
      (List.range 16).all (fun w => loadSym lf.S.mem 0 (480 + 8 * w) 8 == .load 1 (24 + 128 * k + 8 * w) 8) &&
      (List.range 16).all (fun w => loadSym lf.S.mem 0 (608 + 8 * w) 8 == .load 0 (224 + 8 * (w % 4)) 8) &&
      writesWithin lf.S [(0, 24, 32), (0, 192, 352), (0, 480, 736)] && lf.S.regions == [2816, 1048]
  | _ => false

/-- The condition of the last vector turn's exit: another pattern. -/
def cPat : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit 1048) (.reg .rbx)) (.load 0 56 8))

/-- The add-in of turn `k`: `out`'s chunk `k` the copy XOR `reduce`'s result (frame 352); the next turn, or past the
last the next pattern or the rings. -/
def v3Ok (k : Nat) : Bool :=
  let wr (lf : Leaf) : Bool := lf.S.reg .rsp == some (.ptr 0 32) && kp lf.S [.rbp, .r12, .r13, .r15] &&
    (List.range 16).all (fun w => loadSym lf.S.mem 0 (736 + 128 * k + 8 * w) 8 ==
      .bin .xor .W64 (.load 0 (cpO w) 8) (.load 0 (352 + 8 * w) 8)) &&
    writesWithin lf.S [(0, 736 + 128 * k, 864 + 128 * k)] && lf.S.regions == [2816]
  match wV3 k with
  | some [lf] => decide (k < 7) && lf.stop == .at 109 && lf.S.reg .r14 == some (.lit (128 * (k + 1))) &&
    lf.S.reg .rbx == some (.reg .rbx) && lf.conds == [] && wr lf
  | some [l0, l1] => k == 7 && l0.stop == .at 39 && l1.stop == .at 158 && l0.conds == [(cPat, true)] &&
    l1.conds == [(cPat, false)] && [l0, l1].all (fun lf => lf.S.reg .r14 == some (.lit 1024) &&
      lf.S.reg .rbx == some (.bin .add .W64 (.lit 1048) (.reg .rbx)) && wr lf)
  | _ => false

/-- The vector turns: every `mul_unreduced` call and add-in. -/
theorem v_ok : ∀ k < 8, (vOk k && v3Ok k) = true := by decide +kernel

theorem wV2_0 : (wV2.S0.reg .rsp == some (.ptr 0 24) && wV2.S0.reg .rdi == some (.ptr 0 352) &&
    wV2.S0.reg .rsi == some (.reg .r13) && kp wV2.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    loadSym wV2.S0.mem 0 24 8 == .retAddr && writesWithin wV2.S0 [(0, 24, 32)] &&
    wV2.S0.regions == [2816]) = true := by decide +kernel

/-- The rings' head: none (to the copy-out), or the first ring in RDX, `64 h` at 80, the rings' end at 112,
`64 h + 64` at 120. -/
def ringEnd : Sym := .bin .add .W64 (.load 1 8 8) (.bin .mul .W64 (.load 1 16 8) (.lit 88))
def h64 : Sym := .bin .shl .W64 (.load 0 40 8) (.lit 6)

theorem wR0_0 : (wR0.S0.reg .rsp == some (.ptr 0 32) && wR0.S0.reg .r14 == some (.load 0 40 8) &&
    kp wR0.S0 [.rbx, .rbp, .r12, .r13, .r15] && wR0.S0.mem == [] && wR0.S0.regions == [2816, 24]) = true := by
  decide +kernel

theorem wR0_1 : (wR0.S1.reg .rsp == some (.ptr 0 32) && wR0.S1.reg .r14 == some (.load 0 40 8) &&
    wR0.S1.reg .rdx == some (.load 1 8 8) && kp wR0.S1 [.rbx, .rbp, .r12, .r13, .r15] &&
    loadSym wR0.S1.mem 0 80 8 == h64 && loadSym wR0.S1.mem 0 112 8 == ringEnd &&
    loadSym wR0.S1.mem 0 120 8 == .bin .add .W64 (.lit 64) h64 &&
    writesWithin wR0.S1 [(0, 80, 88), (0, 112, 128)] && wR0.S1.regions == [2816, 24]) = true := by decide +kernel

/-- A ring's part of the block: `lo = max(64 h, offset)`, `hi = min(64 h + 64, offset + len)`. -/
def loS : Sym := .ite (.and (.not (.cmp .ult .W64 (.load 0 80 8) (.load 1 72 8)))
  (.not (.cmp .eq .W64 (.load 0 80 8) (.load 1 72 8)))) (.load 0 80 8) (.load 1 72 8)
def hiS : Sym := .ite (.cmp .ult .W64 (.load 0 120 8) (.bin .add .W64 (.load 1 72 8) (.load 1 80 8))) (.load 0 120 8)
  (.bin .add .W64 (.load 1 72 8) (.load 1 80 8))
/-- `add_chunk`'s length `hi - lo` (as `(hi - 64 h) - (lo - 64 h)`), its start `lo - offset`, its `out` slice. -/
def lenS : Sym := .bin .sub .W64 (.bin .sub .W64 hiS (.load 0 80 8)) (.bin .sub .W64 loS (.load 0 80 8))
def startS : Sym := .bin .sub .W64 loS (.load 1 72 8)
def outS : Sym := .bin .add .W64 (.lit 704) (.bin .add .W64 (.ptr 0 32)
  (.bin .shl .W64 (.bin .sub .W64 loS (.load 0 80 8)) (.lit 4)))
/-- `min(rows, 16)`, the bytes `fold_row` folds. -/
def rowsS : Sym := .ite (.cmp .ult .W64 (.load 1 64 8) (.lit 16)) (.load 1 64 8) (.lit 16)

/-- An empty part: the next ring, or the copy-out. -/
theorem wR_0 : (wR.S0.reg .rsp == some (.ptr 0 32) && wR.S0.reg .rdx == some (.bin .add .W64 (.lit 88) (.reg .rdx)) &&
    kp wR.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && loadSym wR.S0.mem 0 88 8 == .reg .rdx &&
    writesWithin wR.S0 [(0, 88, 96)] && wR.S0.regions == [2816, 88]) = true := by decide +kernel

/-- A part: `add_chunk`'s words in the frame (the ring at 88, `start` at 56, `eq_hi` at 144 / 184, `eq_lo` at 152 /
168, the slice at 160, its length at 176, the tables at 224, their count at 256), `done = 0`. -/
theorem wR_5 : (wR.S5.reg .rsp == some (.ptr 0 32) && wR.S5.reg .rax == some (.lit 0) &&
    wR.S5.reg .r8 == some lenS && wR.S5.reg .r9 == some (.load 1 16 8) && wR.S5.reg .r12 == some rowsS &&
    kp wR.S5 [.rbx, .rbp, .r13, .r14, .r15] && loadSym wR.S5.mem 0 56 8 == startS &&
    loadSym wR.S5.mem 0 88 8 == .reg .rdx && loadSym wR.S5.mem 0 144 8 == .load 1 32 8 &&
    loadSym wR.S5.mem 0 152 8 == .load 1 8 8 && loadSym wR.S5.mem 0 160 8 == outS &&
    loadSym wR.S5.mem 0 168 8 == .load 1 16 8 && loadSym wR.S5.mem 0 176 8 == lenS &&
    loadSym wR.S5.mem 0 184 8 == .load 1 40 8 && loadSym wR.S5.mem 0 224 8 == .load 1 56 8 &&
    loadSym wR.S5.mem 0 256 8 == .load 1 64 8 &&
    writesWithin wR.S5 [(0, 56, 64), (0, 88, 96), (0, 144, 192), (0, 224, 232), (0, 256, 264)] &&
    wR.S5.regions == [2816, 88]) = true := by decide +kernel

/-- Up to the `DIV`: RAX `start + done`, RDX zero, R14 `done`. -/
theorem wD1_0 : (wD1.S0.reg .rsp == some (.ptr 0 32) &&
    wD1.S0.reg .rax == some (.bin .add .W64 (.reg .rax) (.load 0 56 8)) && wD1.S0.reg .rdx == some (.lit 0) &&
    wD1.S0.reg .r14 == some (.reg .rax) && kp wD1.S0 [.rbx, .rbp, .r12, .r13, .r15, .r8, .r9] && wD1.S0.mem == [] &&
    wD1.S0.regions == [2816]) = true := by decide +kernel

/-- Past the `DIV` (RAX `q`, RDX `lo`): the run's length `min(bl - lo, len - done)`, `done` plus it. -/
def r13S : Sym := .ite (.cmp .ult .W64 (.bin .sub .W64 (.reg .r9) (.reg .rdx)) (.bin .sub .W64 (.reg .r8) (.reg .r14)))
  (.bin .sub .W64 (.reg .r9) (.reg .rdx)) (.bin .sub .W64 (.reg .r8) (.reg .r14))
def dnS : Sym := .bin .add .W64 (.reg .r14) r13S

/-- An empty run: the next run, or the next ring. -/
theorem wD2_4 : (wD2.S4.reg .rsp == some (.ptr 0 32) && wD2.S4.reg .rax == some dnS &&
    wD2.S4.reg .r8 == some (.load 0 176 8) && wD2.S4.reg .r9 == some (.load 0 168 8) &&
    wD2.S4.reg .r14 == some (.load 0 40 8) && kp wD2.S4 [.rbx, .rbp, .r12, .r15] &&
    loadSym wD2.S4.mem 0 64 8 == dnS && writesWithin wD2.S4 [(0, 64, 72)] && wD2.S4.regions == [2816, 16]) = true := by
  decide +kernel

theorem wD2_5 : (wD2.S5.reg .rsp == some (.ptr 0 32) &&
    wD2.S5.reg .rdx == some (.bin .add .W64 (.lit 88) (.load 0 88 8)) &&
    wD2.S5.reg .r8 == some (.load 0 176 8) && wD2.S5.reg .r9 == some (.load 0 168 8) &&
    wD2.S5.reg .r14 == some (.load 0 40 8) && kp wD2.S5 [.rbx, .rbp, .r12, .r15] &&
    loadSym wD2.S5.mem 0 64 8 == dnS && writesWithin wD2.S5 [(0, 64, 72)] && wD2.S5.regions == [2816, 16]) = true := by
  decide +kernel

/-- A run: `e_hi = eq_hi[q]` at 320 (low) / 288 (high), `&eq_lo[lo]` at 192, the run's slice in R14, `j = 0`. -/
def elB : Sym := .bin .add .W64 (.load 0 152 8) (.bin .shl .W64 (.reg .rdx) (.lit 4))
def r14S : Sym := .bin .add .W64 (.load 0 160 8) (.bin .shl .W64 (.reg .r14) (.lit 4))

theorem wD2_6 : (wD2.S6.reg .rsp == some (.ptr 0 32) && wD2.S6.reg .rbx == some (.lit 0) &&
    wD2.S6.reg .r13 == some r13S && wD2.S6.reg .r14 == some r14S && kp wD2.S6 [.rbp, .r12, .r15] &&
    loadSym wD2.S6.mem 0 64 8 == dnS && loadSym wD2.S6.mem 0 192 8 == elB &&
    loadSym wD2.S6.mem 0 288 8 == .load 1 8 8 && loadSym wD2.S6.mem 0 320 8 == .load 1 0 8 &&
    writesWithin wD2.S6 [(0, 64, 72), (0, 192, 200), (0, 288, 296), (0, 320, 328)] &&
    wD2.S6.regions == [2816, 16]) = true := by decide +kernel

/-- `field::mul(eq_lo[lo + j], e_hi)`. -/
theorem wI_0 : (wI.S0.reg .rsp == some (.ptr 0 24) && wI.S0.reg .rdi == some (.load 1 0 8) &&
    wI.S0.reg .rsi == some (.load 1 8 8) && wI.S0.reg .rdx == some (.load 0 320 8) &&
    wI.S0.reg .rcx == some (.load 0 288 8) && wI.S0.reg .r15 == some (.bin .shl .W64 (.reg .rbx) (.lit 4)) &&
    kp wI.S0 [.rbx, .rbp, .r12, .r13, .r14] && loadSym wI.S0.mem 0 24 8 == .retAddr &&
    writesWithin wI.S0 [(0, 24, 32)] && wI.S0.regions == [2816, 16]) = true := by decide +kernel

/-- Back from `field::mul`: the product's bytes at 1760, then no table (zero) or the byte loop's start. -/
theorem wI2_0 : (wI2.S0.reg .rsp == some (.ptr 0 32) && wI2.S0.reg .rax == some (.lit 0) &&
    wI2.S0.reg .rcx == some (.lit 0) && kp wI2.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    loadSym wI2.S0.mem 0 1760 8 == .reg .rax && loadSym wI2.S0.mem 0 1768 8 == .reg .rdx &&
    writesWithin wI2.S0 [(0, 1760, 1776)] && wI2.S0.regions == [2816]) = true := by decide +kernel

theorem wI2_1 : (wI2.S1.reg .rsp == some (.ptr 0 32) && wI2.S1.reg .rax == some (.lit 0) &&
    wI2.S1.reg .rcx == some (.lit 0) && wI2.S1.reg .rsi == some (.lit 0) && wI2.S1.reg .rdx == some (.load 0 224 8) &&
    kp wI2.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    loadSym wI2.S1.mem 0 1760 8 == .reg .rax && loadSym wI2.S1.mem 0 1768 8 == .reg .rdx &&
    writesWithin wI2.S1 [(0, 1760, 1776)] && wI2.S1.regions == [2816]) = true := by decide +kernel

/-- The copy-out: `out` to the scratch at 1760, then to `output[h]`. -/
theorem wF1_0 : (wF1.S0.reg .rsp == some (.ptr 0 24) && wF1.S0.reg .rdi == some (.ptr 0 1760) &&
    wF1.S0.reg .rsi == some (.ptr 0 736) && wF1.S0.reg .rdx == some (.lit 1024) &&
    wF1.S0.reg .rbx == some (.bin .add .W64 (.reg .r14) (.lit 1)) && wF1.S0.reg .r12 == some (.ptr 0 1760) &&
    wF1.S0.reg .r14 == some (.bin .add .W64 (.load 0 96 8) (.bin .shl .W64 (.reg .r14) (.lit 10))) &&
    wF1.S0.reg .r15 == some (.ptr 0 736) && kp wF1.S0 [.rbp, .r13] && loadSym wF1.S0.mem 0 24 8 == .retAddr &&
    writesWithin wF1.S0 [(0, 24, 32)] && wF1.S0.regions == [2816]) = true := by decide +kernel

theorem wF2_0 : (wF2.S0.reg .rsp == some (.ptr 0 24) && wF2.S0.reg .rdi == some (.reg .r14) &&
    wF2.S0.reg .rsi == some (.reg .r12) && wF2.S0.reg .rdx == some (.lit 1024) &&
    kp wF2.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && loadSym wF2.S0.mem 0 24 8 == .retAddr &&
    writesWithin wF2.S0 [(0, 24, 32)] && wF2.S0.regions == [2816]) = true := by decide +kernel

/-- The next block, or the exit. -/
theorem wF3_0 : (wF3.S0.reg .rsp == some (.ptr 0 32) && wF3.S0.reg .rsi == some (.reg .rbx) &&
    kp wF3.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && wF3.S0.mem == [] && wF3.S0.regions == [2816]) = true := by
  decide +kernel

end

end X86.Pilot.LiftWalks
