module

public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenAtInstanceClosure1
public import Elf.X64.Sym.Cfg.At2

/-!
# `AtInstance::value`'s trampoline: its cuts (x86-64)

The cut proof of `drain_into_slots`' closure for `AtInstance::value`
(`OpenAtInstanceClosure1.code`, the pinned assembly's `.Lfunc_begin270`) runs on these cuts. The
frame (region `0`, ghost `17`) is the `80` bytes below the entry's RSP and the return address: the
six pushes at `32` to `72`, the locals at `8` (the accumulator's value, `&slot.1`), `16` (`stop`),
`24` (`24 · chunk`), the callee's return address at `0`.

Every cut has the regions the claim reads from the entry on (their bases ghosts the claim's
addresses, `restRs`): `1` the environment (ghost `5`, RDI), `2` the view (`18`), `3` `run` (`20`),
`4` `&fold` (`21`), `5` `fold` (`22`), `6` `&chunk` (`23`), `7` the `AtInstance` (`24`), `8`
`WORKER_ID` (`19`) and `9` the worker's accumulator (`25`, the view's buffer plus `WORKER_ID · 128`,
the alias `slotA`). The cuts:

- `entry`; `c12` (directive `12`, before `__tls_get_addr`); `c14` (after it: RAX the module's block,
  ghost `26`, so `WORKER_ID` is RAX plus `@DTPOFF`, the alias `cellA`);
- `c60` (`.LBB270_6`, a task's start), `c76` (`.LBB270_8`, a step's start), `c82` (a step past its
  bound checks: `10` `eq[s]` (`47`), `11` `sums[s]`'s first element (`48`)), `c125` (`.LBB270_12`,
  the epilogue). The panics' calls are walk leaves.

Ghosts: `27` the view's buffer, `28` its length `T`, `29` the worker, `30`, `31` `eq`'s pointer and
length, `32` the chunk, `33`, `34` `sums`' pointer and length, `46`, `35`, `36`–`39` the
accumulator's six qwords, `40` R14 (the task at `c60`, the next one from `c76` on), `41` R11
(`24 · chunk · t`), `42` the accumulator's tag word, `43` the step `s`, `44` the steps left, `45` R15
(`24 · s`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.VTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `WORKER_ID@DTPOFF`. -/
def dtpLabel : Label :=
  "_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"

/-- `WORKER_ID`'s `tls_index` (`@TLSLD`), the closure's `leaq`. -/
def tlsLabel : Label :=
  "_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL@TLSLD"

/-- The regions past the frame, in their order: the environment (RDI), the view, `run`, `&fold`,
`fold`, `&chunk`, the `AtInstance`, `WORKER_ID`'s cell, the worker's accumulator. -/
def restRs : List (Nat × Nat) :=
  [(5, 16), (18, 24), (20, 24), (21, 8), (22, 32), (23, 8), (24, 24), (19, 8), (25, 56)]

/-- The regions of every cut but `c82`: the frame (`80` bytes and the return address) and
`restRs`. -/
def rs10 : List (Nat × Nat) := (17, 88) :: restRs
def rs12 : List (Nat × Nat) := rs10 ++ [(47, 24), (48, 24)]

/-- The read-only regions: all but the frame and the accumulator. -/
def ro9 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8]
def ro12 : List Nat := ro9 ++ [10, 11]

/-- The pushed registers and the return address, in the frame; `stop` at `16`. -/
def savedWords : List Write :=
  [⟨0, 80, 8, .var 16⟩, ⟨0, 72, 8, .var 7⟩, ⟨0, 64, 8, .var 15⟩, ⟨0, 56, 8, .var 14⟩,
    ⟨0, 48, 8, .var 13⟩, ⟨0, 40, 8, .var 12⟩, ⟨0, 32, 8, .var 1⟩, ⟨0, 16, 8, .var 3⟩]

/-- The environment's words: the view's and `run`'s addresses. -/
def envWords : List Write := [⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩]

/-- The view (`[buf, 1, T]`) and `run`'s third word. -/
def viewWords : List Write :=
  [⟨2, 0, 8, .var 27⟩, ⟨2, 8, 8, .lit 1⟩, ⟨2, 16, 8, .var 28⟩, ⟨3, 16, 8, .ptr 4 0⟩]

/-- `&fold` and `fold` (`[&chunk, eq.ptr, eq.len, &at_instance]`). -/
def foldWords : List Write :=
  [⟨4, 0, 8, .ptr 5 0⟩, ⟨5, 0, 8, .ptr 6 0⟩, ⟨5, 8, 8, .var 30⟩, ⟨5, 16, 8, .var 31⟩,
    ⟨5, 24, 8, .ptr 7 0⟩]

/-- The chunk and `sums`' pointer and length. -/
def chunkWords : List Write := [⟨6, 0, 8, .var 32⟩, ⟨7, 8, 8, .var 33⟩, ⟨7, 16, 8, .var 34⟩]

/-- `WORKER_ID`. -/
def cellWords : List Write := [⟨8, 0, 8, .var 29⟩]

/-- The accumulator's tag and its value's six qwords. -/
def accWords : List Write :=
  [⟨9, 0, 8, .var 42⟩, ⟨9, 8, 8, .var 46⟩, ⟨9, 16, 8, .var 35⟩, ⟨9, 24, 8, .var 36⟩,
    ⟨9, 32, 8, .var 37⟩, ⟨9, 40, 8, .var 38⟩, ⟨9, 48, 8, .var 39⟩]

/-- The pointer chain's words, `WORKER_ID` and the accumulator. -/
def readWords : List Write :=
  envWords ++ viewWords ++ foldWords ++ chunkWords ++ cellWords ++ accWords

/-- `WORKER_ID`'s address. -/
def cellA : Sym := .bin .add .W64 (.var 26) (.label dtpLabel)

/-- The accumulator's address. -/
def slotA : Sym := .bin .add .W64 (.var 27) (.bin .shl .W64 (.var 29) (.lit 7))

/-- **The entry**: every region of the pointer chain (their base ghosts the claim's addresses), the
words it reads, the accumulator's. -/
def entry : Cut2 := { Cut2.entry 80 restRs [] readWords 0 ro9 with aliases := [(slotA, 9, 0)] }

/-- The registers before `__tls_get_addr`: RBX the view, R14 `start`, R15 the environment. -/
def preRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .ptr 2 0), (.r14, .var 4), (.r15, .ptr 1 0)]

/-- The words from the prologue on. -/
def chainWords : List Write := savedWords ++ readWords

/-- **Before `__tls_get_addr`** (directive `12`). -/
def c12 : Cut2 where
  i := 12
  ret := 14
  rs := rs10
  regs := preRegs
  words := chainWords
  aliases := [(slotA, 9, 0)]
  dirty := [(0, 0, 80)]
  ro := ro9

def loopAl : List (Sym × Nat × Int) := [(cellA, 8, 0), (slotA, 9, 0)]

/-- **After `__tls_get_addr`** (directive `14`): RAX the module's block (ghost `26`). -/
def c14 : Cut2 where
  i := 14
  ret := 149
  rs := rs10
  regs := preRegs ++ [(.rax, .var 26)]
  words := chainWords
  aliases := loopAl
  dirty := [(0, 0, 80)]
  ro := ro9

/-- `24 · chunk`, as the code computes it (`leaq (,%rdx,8)`, `leaq (%rax,%rax,2)`). -/
def chunk24 : Sym :=
  .bin .add .W64 (.bin .mul .W64 (.var 32) (.lit 8))
    (.bin .mul .W64 (.bin .mul .W64 (.var 32) (.lit 8)) (.lit 2))

/-- The frame's locals (the accumulator's address as the code computes it): `&slot.1` at `8`, `24 · chunk` at `24`. -/
def localWords : List Write := [⟨0, 8, 8, .bin .add .W64 slotA (.lit 8)⟩, ⟨0, 24, 8, chunk24⟩]

/-- The words from a task's start on. -/
def loopWords : List Write := chainWords ++ localWords

/-- The registers the loops keep: RCX the accumulator, RDX the chunk, R8 `fold`, R10 its second
qword, R14, R11 (the accumulator's address as the code computes it). -/
def loopRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rcx, slotA), (.rdx, .var 32), (.r8, .ptr 5 0), (.r10, .var 35),
    (.r14, .var 40), (.r11, .var 41)]

/-- YMM0: the accumulator's last four qwords. -/
def loopV : List (RegMm × List Sym) := [(.mm0, [.var 36, .var 37, .var 38, .var 39])]

/-- **A task's start** (`.LBB270_6`): R14 the task. -/
def c60 : Cut2 where
  i := 60
  rs := rs10
  regs := loopRegs
  vregs := loopV
  words := loopWords
  aliases := loopAl
  dirty := [(0, 0, 80), (9, 0, 56)]
  ro := ro9

/-- The registers of a step: RDI the step, R9 the steps left, R15 `24 · s`, R12 the first qword,
R13 `eq`'s pointer, RSI its length, RBP the `AtInstance`. -/
def stepRegs : List (Reg64 × Sym) :=
  loopRegs ++ [(.rdi, .var 43), (.r9, .var 44), (.r15, .var 45), (.r12, .var 46), (.r13, .var 30),
    (.rsi, .var 31), (.rbp, .ptr 7 0)]

/-- **A step's start** (`.LBB270_8`): R14 the next task. Its walk calls `panic_bounds_check` for
`eq`'s bound, back at `139`. -/
def c76 : Cut2 := { c60 with i := 76, ret := 139, regs := stepRegs }

/-- `eq[s]`'s and `sums[s]`'s addresses. -/
def eqA : Sym := .bin .add .W64 (.var 30) (.var 45)
def sumsA : Sym := .bin .add .W64 (.var 33) (.bin .mul .W64 (.var 45) (.lit 2))

/-- **A step past its bound checks** (directive `82`): `eq[s]` (region `10`), `sums[s]`'s first
element (`11`). -/
def c82 : Cut2 :=
  { c76 with
    i := 82
    rs := rs12
    regs := stepRegs ++ [(.rax, .var 34)]
    aliases := loopAl ++ [(eqA, 10, 0), (sumsA, 11, 0)]
    ro := ro12 }

/-- **The epilogue** (`.LBB270_12`). -/
def c125 : Cut2 where
  i := 125
  rs := rs10
  regs := [(.rsp, .ptr 0 8)]
  words := chainWords
  aliases := loopAl
  dirty := [(0, 0, 80), (9, 0, 56)]
  ro := ro9

/-- **`sums`' bound's panic** (directive `143`, its `callq`). -/
def c143 : Cut2 where
  i := 143
  ret := 144
  rs := rs10
  regs := [(.rsp, .ptr 0 8)]
  words := []
  dirty := [(0, 0, 80), (9, 0, 56)]
  ro := ro9

/-- The cuts the walks stop at. -/
def cuts : List Nat := [12, 14, 60, 76, 82, 125, 143]

/-! ## A step's product, as the walk from a step's cut leaves it

Stated over the regions that hold `eq[s]` (`a`) and `sums[s][0]` (`b`) and the accumulator's
ghosts (`ix`), so that the inline path of `AtInstance::value` (the same instructions in
`Witness::prove`) uses them too. -/

/-- Limb `j` of the `F192` at region `r`, loaded. -/
def limb (r j : Nat) : Sym := .load r (8 * j) 8

/-- A carry-less product's low (`.clmul`) or high (`.clmulhi`) qword, and `xor`. -/
def cl (op : BinOp) (a b : Sym) : Sym := .bin op .W64 a b
def xr (a b : Sym) : Sym := .bin .xor .W64 a b

/-- Karatsuba's `p12`, `eq[s]` at region `a`, `sums[s][0]` at region `b`. -/
def p12T (a b : Nat) (op : BinOp) : Sym :=
  cl op (xr (limb a 1) (limb a 2)) (xr (limb b 2) (limb b 1))

/-- `d0`'s qword (`op`) XORed into `v` (`vpxor`'s operand order). -/
def d0T (a b : Nat) (op : BinOp) (v : Sym) : Sym :=
  xr v (xr (cl op (limb a 2) (limb b 2)) (xr (cl op (limb a 1) (limb b 1))
    (xr (cl op (limb a 0) (limb b 0)) (p12T a b op))))

/-- `d1`'s qword XORed into `v`. -/
def d1T (a b : Nat) (op : BinOp) (v : Sym) : Sym :=
  xr (xr (cl op (xr (limb a 0) (limb a 1)) (xr (limb b 1) (limb b 0)))
    (xr (cl op (limb a 0) (limb b 0)) (p12T a b op))) v

/-- `d2`'s qword XORed into `v`. -/
def d2T (a b : Nat) (op : BinOp) (v : Sym) : Sym :=
  xr (xr (xr (cl op (limb a 0) (limb b 0)) (cl op (limb a 1) (limb b 1)))
    (cl op (xr (limb a 0) (limb a 2)) (xr (limb b 2) (limb b 0)))) v

/-- The accumulator's six qwords after a step, ghosts `ix` (in order) XORed with the product's. -/
def σBodyOf (a b : Nat) (ix : List Nat) : List (Nat × Sym) :=
  [(ix.getD 0 0, d0T a b .clmul (.var (ix.getD 0 0))),
    (ix.getD 1 0, d0T a b .clmulhi (.var (ix.getD 1 0))),
    (ix.getD 2 0, d1T a b .clmul (.var (ix.getD 2 0))),
    (ix.getD 3 0, d1T a b .clmulhi (.var (ix.getD 3 0))),
    (ix.getD 4 0, d2T a b .clmul (.var (ix.getD 4 0))),
    (ix.getD 5 0, d2T a b .clmulhi (.var (ix.getD 5 0)))]

/-- The trampoline's accumulator's ghosts: `46`, `35`, `36`–`39`, its qwords in order. -/
def accIx : List Nat := [46, 35, 36, 37, 38, 39]

/-- The trampoline's step: `eq[s]` at region `10`, `sums[s][0]` at `11`. -/
def σBody : List (Nat × Sym) := σBodyOf 10 11 accIx

/-! ## The edges' ghosts -/

/-- R11 at a task's start, `24 · chunk · start`. -/
def r11S : Sym := .bin .mul .W64 chunk24 (.var 4)

/-- From the head to the first task, the accumulator full. -/
def σFull : List (Nat × Sym) := [(40, .var 4), (41, r11S)]

/-- From the head to the first task, the accumulator cleared: tag `1`, value zero. -/
def σClear : List (Nat × Sym) :=
  σFull ++ [(42, .lit 1), (46, .lit 0), (35, .lit 0), (36, .lit 0), (37, .lit 0), (38, .lit 0),
    (39, .lit 0)]

/-- The next task. -/
def i1S : Sym := .bin .add .W64 (.var 40) (.lit 1)

/-- R11 at the next task. -/
def r11N : Sym := .bin .add .W64 chunk24 (.var 41)

/-- From a task with no step to the next. -/
def σSkip : List (Nat × Sym) := [(40, i1S), (41, r11N)]

/-- From a task's start to its first step. -/
def σInner : List (Nat × Sym) :=
  [(40, i1S), (43, .bin .mul .W64 (.var 40) (.var 32)), (44, .var 32), (45, .var 41)]

/-- From a step's start past its bound checks: `eq[s]` and `sums[s]`. -/
def σElem : List (Nat × Sym) := [(47, eqA), (48, sumsA)]

/-- From a step to the next. -/
def σStep : List (Nat × Sym) :=
  [(43, .bin .add .W64 (.var 43) (.lit 1)), (44, .bin .sub .W64 (.var 44) (.lit 1)),
    (45, .bin .add .W64 (.lit 24) (.var 45))] ++ σBody

/-- From a task's last step to the next task. -/
def σNext : List (Nat × Sym) := (41, r11N) :: σBody

end

end ProverX64V3Clmul.KeccakGkr.Prove.VTramp
