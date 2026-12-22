module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `Witness::prove`'s cuts (x86-64)

The cuts of `WitnessProve.code` before its first dispatch. The regions: `0` the frame (ghost `17`,
`2016` bytes: `16` below RSP, where a call pushes its return address, the `1992` bytes of the
frame, the return address), so that a code offset `o` of RSP is region `0`'s `o + 16` and the
region's base is `16`-aligned; `1` the opening
(RDI, `48` bytes); `2` the witness (RSI, `88`); `3` the transcript (RDX, `288`); `4` the output
claim (R9, `96`); `5`, `6`, `7` the GOT slots of `malloc`, `memcpy` and `free`.

The ghosts: `0` to `17` the entry's; `30` `depth`, `31` `n_log`; `32`, `34` AX after the first two
divisions, `33` the block's length; `35` to `37` the segment's `Vec`; `38` the point's buffer, `39`
its capacity, `40` its length; `41` `output.instance`'s pointer; `43` the weights' clone, `44`,
`45` the weights' length and pointer.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

def gotS : List Label := ["malloc", "memcpy", "free"]

/-- The calls of stop entries in `prove`'s code. -/
def stopSites : List Nat :=
  [79, 646, 716, 872, 896, 1141, 1296, 1808, 2086, 2093, 2100, 2106, 2135, 2168, 2185, 2191, 2222,
    2229, 2252, 2289, 2304, 2352, 2360, 2383, 2390, 2424, 2479, 2487, 2510, 2533, 2543, 2559, 2563,
    2568, 2580, 2601, 2609, 2614, 2619, 2633, 2742]

/-- The entry: the frame (the `1992` bytes, the `16` below RSP, the return address), the opening (RDI, 48), the witness
(RSI, 88), the transcript (RDX, 288), the output claim (R9, 96), the GOT slots. -/
def entryC : Cut2 :=
  Cut2.entryGot 2008 [(Reg64.rdi.idx, 48), (Reg64.rsi.idx, 88), (Reg64.rdx.idx, 288),
    (Reg64.r9.idx, 96)] gotS 64

/-- The regions from the entry on. -/
def rs0 : List (Nat × Nat) := entryC.rs

/-- The pushed registers and the return address. -/
def savedWords : List Write :=
  [⟨0, 2008, 8, .var 16⟩, ⟨0, 1960, 8, .var 1⟩, ⟨0, 1968, 8, .var 12⟩, ⟨0, 1976, 8, .var 13⟩,
    ⟨0, 1984, 8, .var 14⟩, ⟨0, 1992, 8, .var 15⟩, ⟨0, 2000, 8, .var 7⟩]

def gotWords0 : List Write := gotWords 4 gotS

/-- The frame's words from the entry's checks on: `committed`'s length (code offset `1032`), `&output` (`416`),
`depth` (`568`, ghost `30`), `n_log` (`560`, ghost `31`), `&self` (`544`); a code offset `o` of RSP is
region `0`'s `o + 16`. -/
def argWords : List Write :=
  [⟨0, 1048, 8, .var 8⟩, ⟨0, 432, 8, .ptr 4 0⟩, ⟨0, 584, 8, .var 30⟩, ⟨0, 576, 8, .var 31⟩,
    ⟨0, 560, 8, .ptr 2 0⟩]

/-- The cuts' common fields. -/
def base (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) : Cut2 where
  i := i
  rs := rs0
  regs := (.rsp, .ptr 0 16) :: regs
  words := savedWords ++ gotWords0 ++ words
  bounds := [alignFact 0 16]
  dirty := [(0, 0, 2008), (3, 0, 288)]
  labels := entryC.labels
  ro := [2, 4] ++ entryC.ro
  ret := ret

/-- The registers through the shape's checks: `committed`'s length and address, `ps`, `out`,
`n_log`, `depth`. -/
def shapeRegs : List (Reg64 × Sym) :=
  [(.rbx, .var 8), (.r15, .var 2), (.rbp, .ptr 3 0), (.r12, .ptr 1 0), (.r13, .var 31),
    (.r14, .var 30)]

/-- **Before the first division** (`24 / depth`, directive `32`): RAX `24` zero-extended from AL
(ghost `57`). -/
def c32 : Cut2 := base 32 ((.rax, .var 57) :: shapeRegs) argWords

/-- After it: AX the remainder and the quotient (ghost `32`). -/
def c33 : Cut2 := base 33 ((.rax, .var 32) :: shapeRegs) argWords

/-- **Before the second division** (directive `54`): RAX as before the first (ghost `58`). -/
def c54 : Cut2 := base 54 ((.rax, .var 58) :: shapeRegs) argWords

/-- After it: AX (ghost `34`). -/
def c55 : Cut2 := base 55 ((.rax, .var 34) :: shapeRegs) argWords 64

/-- The segment's `Vec` (code offset `472`: ghosts `35`, `36`, `37`). -/
def segWords : List Write := [⟨0, 488, 8, .var 35⟩, ⟨0, 496, 8, .var 36⟩, ⟨0, 504, 8, .var 37⟩]

/-- **After `sample_vec`** (directive `64`): the segment's `Vec` at code offset `472` (ghosts
`35`, `36`, `37`: capacity, pointer, length). -/
def c64 : Cut2 :=
  base 64 [(.rbx, .var 8), (.rbp, .ptr 3 0), (.r12, .ptr 1 0), (.r13, .var 31), (.r14, .var 30),
    (.r15, .var 2)] (argWords ++ segWords) 94

/-- `24 x`, as the code computes it: `8 x + 2 (8 x)`. -/
def times24 (x : Sym) : Sym :=
  .bin .add .W64 (.bin .mul .W64 x (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 x (.lit 8)) (.lit 2))

/-- The concatenated point's length, `n_log - 4 + seg_len` (ghost `40`). -/
def lenS : Sym := .bin .add .W64 (.lit 18446744073709551612) (.bin .add .W64 (.var 37) (.var 31))

/-- The words from the concatenation on: `output.instance`'s pointer (code `0`, ghost `41`), `ps`
(`232`), `committed`'s pointer (`464`) and length (`312`), `depth` (`160`), `out` (`536`). -/
def catWords : List Write :=
  argWords ++ segWords ++ [⟨0, 16, 8, .var 41⟩, ⟨0, 248, 8, .ptr 3 0⟩, ⟨0, 480, 8, .var 2⟩,
    ⟨0, 328, 8, .var 8⟩, ⟨0, 176, 8, .var 30⟩, ⟨0, 552, 8, .ptr 1 0⟩]

/-- The registers of the concatenation. -/
def catRegs : List (Reg64 × Sym) :=
  [(.rbx, .var 8), (.rbp, .var 36), (.r13, .var 31), (.r14, .var 37)]

/-- **After the point's `malloc`** (directive `94`): RAX the buffer (ghost `38`), R12 and R15 the
length and the bytes. -/
def c94 : Cut2 :=
  base 94 ([(.rax, .var 38), (.r12, .var 40), (.r15, times24 (.var 40))] ++ catRegs) catWords

/-- **The point's buffer** (directive `104`): R12 the buffer (ghost `38`), RCX its capacity
(`39`). -/
def c104 : Cut2 := base 104 ([(.r12, .var 38), (.rcx, .var 39)] ++ catRegs) catWords 124

/-- `n_log - 4`. -/
def nl4 : Sym := .bin .add .W64 (.var 31) (.lit 18446744073709551612)

/-- The point's `Vec` (code offset `576`) and its capacity (`64`). -/
def pointWords : List Write := [⟨0, 80, 8, .var 39⟩, ⟨0, 592, 8, .var 39⟩, ⟨0, 600, 8, .var 38⟩]

/-- The registers while the point is written: its buffer, `n_log - 4`. -/
def ptRegs : List (Reg64 × Sym) :=
  [(.rbp, .var 36), (.r12, .var 38), (.r13, .var 31), (.r14, .var 37), (.r15, nl4)]

/-- **After the instance's part's `memcpy`** (directive `124`). -/
def c124 : Cut2 := base 124 ((.rbx, .lit 0) :: ptRegs) (catWords ++ pointWords)

/-- **The instance's part written** (directive `125`): RDI the elements so far, `0`. -/
def c125 : Cut2 := base 125 ((.rdi, .lit 0) :: ptRegs) (catWords ++ pointWords) 143

/-- The point's words once the instance's part is written: its length (code `592`), `n_log`
(`216`). -/
def pt2Words : List Write :=
  catWords ++ pointWords ++ [⟨0, 608, 8, nl4⟩, ⟨0, 232, 8, .var 31⟩]

/-- **After the segment's `memcpy`** (directive `143`): RBX the elements before it. -/
def c143 : Cut2 := base 143 ((.rbx, nl4) :: ptRegs) pt2Words

/-- **The point written** (directive `144`): RDI the elements before the segment. -/
def c144 : Cut2 := base 144 ((.rdi, nl4) :: ptRegs) pt2Words 156

/-- The weights' clone's registers: RBX the point's elements before the segment, RBP its bytes,
R12 the weights' pointer (ghost `45`), R13 their length (`44`). -/
def wtRegs : List (Reg64 × Sym) :=
  [(.rbx, nl4), (.rbp, times24 (.var 44)), (.r12, .var 45), (.r13, .var 44),
    (.r14, .var 37), (.r15, nl4)]

/-- The point's words and its pointer at code `8`. -/
def pt3Words : List Write := pt2Words ++ [⟨0, 24, 8, .var 38⟩]

/-- **After the weights' `malloc`** (directive `156`): RAX the clone (ghost `43`). -/
def c156 : Cut2 := base 156 ((.rax, .var 43) :: wtRegs) pt3Words 163

/-- **After the weights' `memcpy`** (directive `163`). -/
def c163 : Cut2 := base 163 wtRegs (pt3Words ++ [⟨0, 168, 8, .var 43⟩])

/-- **The weights cloned** (directive `170`): RDI the point's elements before the segment, the
clone at code `152` (ghost `43`). -/
def c170 : Cut2 :=
  base 170 [(.rdi, nl4), (.rbp, .ptr 4 0), (.r12, .var 38), (.r13, .var 44), (.r14, .var 37),
    (.r15, nl4)] (pt3Words ++ [⟨0, 168, 8, .var 43⟩]) 199

/-- The point's length `L` (ghost `40`, the segment's length plus `n_log - 4`), at code `1032`. -/
def ptLenS : Sym := .bin .add .W64 (.var 37) nl4

/-- The words but those at region `0`'s offsets `offs`, which the code reuses. -/
def dropW (offs : List Nat) (ws : List Write) : List Write :=
  ws.filter fun w ↦ !(w.r == 0 && offs.contains w.off)

/-- The words from the weights' clone on: the point's temporary `Vec` (code `576` to `592`) dead,
`L` at code `1032`. -/
def wcWords : List Write :=
  dropW [592, 600, 608, 1048] pt3Words ++ [⟨0, 168, 8, .var 43⟩, ⟨0, 1048, 8, ptLenS⟩]

/-- The registers around the third division (`24 / depth`). -/
def d3Regs : List (Reg64 × Sym) :=
  [(.rcx, .var 30), (.rdi, ptLenS), (.rbp, .ptr 4 0), (.r12, .var 38), (.r13, .var 44),
    (.r14, .var 37), (.r15, nl4)]

/-- **Before the third division** (directive `181`): RAX as before the first (ghost `59`). -/
def c181 : Cut2 := base 181 ((.rax, .var 59) :: d3Regs) wcWords

/-- After it: AX (ghost `46`). -/
def c182 : Cut2 := base 182 ((.rax, .var 46) :: d3Regs) wcWords 199

/-- The words from the first claim's checks on: `L` at code `224`. -/
def fcWords : List Write := wcWords ++ [⟨0, 240, 8, ptLenS⟩]

/-- A cut while the `mu` table (region `8`, ghost `47`, `384` bytes: sixteen `F192`s) is
live. -/
def muCut (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) : Cut2 :=
  let c := base i regs words ret
  { c with rs := rs0 ++ [(47, 384)], born := [8], dirty := c.dirty ++ [(8, 0, 384)] }

/-- **After the `mu` table's `malloc`** (directive `199`): RAX the table (ghost `47`), RBX
`output.instance`'s pointer. -/
def c199 : Cut2 :=
  muCut 199 [(.rax, .ptr 8 0), (.rbx, .var 41), (.rbp, .ptr 4 0), (.r12, .var 38)] fcWords 207

/-- **After `fill_eq_doubling`** (directive `207`): R15 the table. -/
def c207 : Cut2 := muCut 207 [(.rbp, .ptr 4 0), (.r15, .ptr 8 0)] fcWords 218

/-- `mu[0]`'s limbs (ghosts `49`, `50` at code `128`, `136`; `48` in R14). -/
def mu0Words : List Write := fcWords ++ [⟨0, 144, 8, .var 49⟩, ⟨0, 152, 8, .var 50⟩]

/-- The registers after the first `memcpy` of `mu[1..]`: RBX `memcpy`, R12 its copy at code
`576`. -/
def muRegs : List (Reg64 × Sym) :=
  [(.rbx, .label "memcpy"), (.rbp, .ptr 4 0), (.r12, .ptr 0 592), (.r13, .var 31), (.r14, .var 48)]

/-- **After the copy of `mu[1..]`** (directive `218`). -/
def c218 : Cut2 := muCut 218 ((.r15, .ptr 8 0) :: muRegs) mu0Words 220

/-- **After the `mu` table's `free`** (directive `220`). -/
def c220 : Cut2 := base 220 muRegs mu0Words 227

/-- The first claim (code `1488`): the point's `Vec` (`L`, the buffer, `L`), the weights' (`1600`,
the clone, `1600`), `mu[0]` at `1560`. -/
def claimWords : List Write :=
  dropW [144, 152] mu0Words ++ [⟨0, 1576, 8, .var 49⟩, ⟨0, 1584, 8, .var 50⟩, ⟨0, 1592, 8, .var 48⟩]

/-- **After the second copy of `mu[1..]`** (directive `227`), into the first claim. -/
def c227 : Cut2 := base 227 [(.rbp, .ptr 4 0), (.r13, .var 31)] claimWords 244

/-- The first claim's words once it is whole, and `eq`'s `Vec` (code `496`: ghosts `51` to
`53`). -/
def claim2Words : List Write :=
  claimWords ++ [⟨0, 1504, 8, .var 39⟩, ⟨0, 1512, 8, .var 38⟩, ⟨0, 1520, 8, ptLenS⟩,
    ⟨0, 1528, 8, .lit 1600⟩, ⟨0, 1536, 8, .var 43⟩, ⟨0, 1544, 8, .lit 1600⟩,
    ⟨0, 1552, 8, .lit 0⟩, ⟨0, 1560, 8, .lit 0⟩, ⟨0, 1568, 8, .lit 0⟩,
    ⟨0, 512, 8, .var 51⟩, ⟨0, 520, 8, .var 52⟩, ⟨0, 528, 8, .var 53⟩]

/-- **After `eq_table`** (directive `244`). -/
def c244 : Cut2 := base 244 [(.rbp, .ptr 4 0), (.r13, .var 31)] claim2Words 267

/-- The words from the output's `block_weights` on (code `128`: its pointer, ghost `54`; RBP its
length, `55`). -/
def bwWords : List Write := claim2Words ++ [⟨0, 144, 8, .var 54⟩]

/-- **Before the fourth division** (`24 / depth`, `divl`, directive `252`). -/
def c252 : Cut2 :=
  base 252 [(.rax, .lit 24), (.rdx, .lit 0), (.r9, .var 30), (.rbp, .var 55), (.r13, .var 31)]
    bwWords

/-- After it: RAX the quotient (ghost `56`). -/
def c253 : Cut2 :=
  base 253 [(.rax, .var 56), (.r9, .var 30), (.rbp, .var 55), (.r13, .var 31)] bwWords 267

/-- **After `slot_weights`** (directive `267`): the committed outputs' weights' `Vec` at code
`192` (ghosts `60` to `62`). -/
def c267 : Cut2 :=
  base 267 [(.rbp, .var 55), (.r13, .var 31)]
    (bwWords ++ [⟨0, 208, 8, .var 60⟩, ⟨0, 216, 8, .var 61⟩, ⟨0, 224, 8, .var 62⟩])
end

end ProverX64V3Clmul.KeccakGkr.Prove
