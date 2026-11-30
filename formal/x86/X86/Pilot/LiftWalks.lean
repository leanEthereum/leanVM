module

public import X86.Spec.Kit
public import X86.Code.F.New_call_95ffed1d
public meta import X86.Code.F.New_call_95ffed1d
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

open X86.Sym X86.Code.F.New_call_95ffed1d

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
def wO (c0 : Nat) : Option (List Leaf) := run code jumps [266, 228, 174, 316] 297 (SO c0)

theorem wE_ok : (wE.S0.reg .rbp == some (.ptr 0 40) && loadSym wE.S0.mem 0 0 8 == .reg .rbx &&
    loadSym wE.S0.mem 0 8 8 == .reg .r12 && loadSym wE.S0.mem 0 16 8 == .reg .r13 &&
    loadSym wE.S0.mem 0 24 8 == .reg .r14 && loadSym wE.S0.mem 0 32 8 == .reg .r15 &&
    loadSym wE.S0.mem 0 40 8 == .reg .rbp && writesWithin wE.S0 [(0, 0, 48)]) = true := by decide +kernel

/-! ## The leaves' checks

One theorem per leaf state the proof continues from; a trap leaf (`ud2`) has none, its condition refuted from the
precondition. `kp S qs`: the registers `qs` as the walk's start had them. -/

def kp (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def mulL : Label := "_RNvNtCsfbRHrTo4UN0_17stable_primitives5field3mul"
def mulUL : Label := "_RNvMs_NtNtNtCsfbRHrTo4UN0_17stable_primitives5field5lanes3x86NtB4_6F128x813mul_unreduced"
def redL : Label := "_RNvMs0_NtNtNtCsfbRHrTo4UN0_17stable_primitives5field5lanes3x86NtB5_4Acc86reduce"

theorem wM_kp : (loadSym wM.S0.mem 0 24 8 == .retAddr && kp wM.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    wM.S0.regions == [2816]) = true := by decide +kernel

/-- Past `memset`: no pattern (to the rings), or the first pattern in RBX and the patterns' end at 56. -/
def patEnd : Sym := .bin .add .W64 (.load 1 32 8) (.bin .mul .W64 (.load 1 40 8) (.lit 1048))

theorem wA_0 : (wA.S0.reg .rsp == some (.ptr 0 32) && kp wA.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    wA.S0.mem == [] && wA.S0.regions == [2816, 72]) = true := by decide +kernel

/-- `g` as an XMM (R10 low, R8 high) and its broadcast, word `j` of the splat at frame `224 + 8 j`. -/
def gX : VSym := .bin (.unpack 64 false) .W128 (.lanes4 (.reg .r10) (.lit 0) (.lit 0) (.lit 0))
  (.lanes4 (.reg .r8) (.lit 0) (.lit 0) (.lit 0))
def spW (j : Nat) : Sym := .vlane (.un .low .W256 (.bin (.insert128 1) .W256 gX gX)) j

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

/-- The rings' head: none (to the copy-out), or the first ring in RDX, `64 h` at 80, the rings' end at 112,
`64 h + 64` at 120. -/
def ringEnd : Sym := .bin .add .W64 (.load 1 8 8) (.bin .mul .W64 (.load 1 16 8) (.lit 88))
def h64 : Sym := .bin .shl .W64 (.load 0 40 8) (.lit 6)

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

/-- Past the `DIV` (RAX `q`, RDX `lo`): the run's length `min(bl - lo, len - done)`, `done` plus it. -/
def r13S : Sym := .ite (.cmp .ult .W64 (.bin .sub .W64 (.reg .r9) (.reg .rdx)) (.bin .sub .W64 (.reg .r8) (.reg .r14)))
  (.bin .sub .W64 (.reg .r9) (.reg .rdx)) (.bin .sub .W64 (.reg .r8) (.reg .r14))
def dnS : Sym := .bin .add .W64 (.reg .r14) r13S

/-- A run: `e_hi = eq_hi[q]` at 320 (low) / 288 (high), `&eq_lo[lo]` at 192, the run's slice in R14, `j = 0`. -/
def elB : Sym := .bin .add .W64 (.load 0 152 8) (.bin .shl .W64 (.reg .rdx) (.lit 4))
def r14S : Sym := .bin .add .W64 (.load 0 160 8) (.bin .shl .W64 (.reg .r14) (.lit 4))

end

end X86.Pilot.LiftWalks
