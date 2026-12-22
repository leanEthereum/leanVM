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

The regions join as the pointer chain is read (each cut can only load from regions it has):

- `c12` (directive `12`, before `__tls_get_addr`): `1` the environment (ghost `5`, RDI), `2` the
  view (`18`), `3` `run` (`20`);
- `c12b`, `c12c`, `c12d`, the same directive: `4` `&fold` (`21`), `5` `fold` (`22`), `6` `&chunk`
  (`23`) and `7` the `AtInstance` (`24`);
- `c14` (after the call): RAX the thread's block (ghost `26`); `c14b`: `8` `WORKER_ID` (`19`, at
  RAX plus `@DTPOFF`); `c14c`: `9` the worker's accumulator (`25`, the view's buffer plus
  `WORKER_ID · 128`);
- `c60` (`.LBB270_6`, a task's start), `c76` (`.LBB270_8`, a step's start), `c82` (a step past its
  bound checks: `10` `eq[s]` (`47`), `11` `sums[s]` (`48`)), `c125` (`.LBB270_12`, the epilogue).

Ghosts: `27` the view's buffer, `28` its length `T`, `29` the worker, `30`, `31` `eq`'s pointer and
length, `32` the chunk, `33`, `34` `sums`' pointer and length, `46`, `35`, `36`–`39` the
accumulator's six qwords, `40` RBX (the task at `c60`, the next one at `c76`), `41` R11
(`24 · chunk · t`), `42` the accumulator's tag, `43` the step `s`, `44` the steps left, `45` R15
(`24 · s`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.VTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `WORKER_ID@DTPOFF`. -/
def dtpLabel : Label :=
  "_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"

/-- The entry: the frame (`80` bytes and the return address), the environment's two words (RDI). -/
def entry : Cut2 := Cut2.entry 80 [(5, 16)] [] []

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

/-- The regions of the chain, in the order they join. -/
def rs4 : List (Nat × Nat) := [(17, 88), (5, 16), (18, 24), (20, 24)]
def rs5 : List (Nat × Nat) := rs4 ++ [(21, 8)]
def rs6 : List (Nat × Nat) := rs5 ++ [(22, 32)]
def rs8 : List (Nat × Nat) := rs6 ++ [(23, 8), (24, 24)]
def rs9 : List (Nat × Nat) := rs8 ++ [(19, 8)]
def rs10 : List (Nat × Nat) := rs9 ++ [(25, 56)]
def rs12 : List (Nat × Nat) := rs10 ++ [(47, 24), (48, 24)]

/-- The read-only regions: all but the frame and the accumulator. -/
def ro8 : List Nat := [1, 2, 3, 4, 5, 6, 7]
def ro9 : List Nat := ro8 ++ [8]
def ro12 : List Nat := ro9 ++ [10, 11]

/-- The registers before `__tls_get_addr`: RBX the view, R14 `start`, R15 the environment. -/
def preRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .ptr 2 0), (.r14, .var 4), (.r15, .ptr 1 0)]

/-- A cut before the call, at directive `12`. -/
def pre (rs : List (Nat × Nat)) (ro : List Nat) (ws : List Write) : Cut2 where
  i := 12
  ret := 14
  rs := rs
  regs := preRegs
  words := savedWords ++ envWords ++ ws
  dirty := [(0, 0, 80)]
  ro := ro

def c12 : Cut2 := pre rs4 [1, 2, 3] []
def c12b : Cut2 := pre rs5 [1, 2, 3, 4] viewWords
def c12c : Cut2 := pre rs6 [1, 2, 3, 4, 5] (viewWords ++ [⟨4, 0, 8, .ptr 5 0⟩])
def c12d : Cut2 := pre rs8 ro8 (viewWords ++ foldWords)

/-- The words from the call on. -/
def chainWords : List Write := savedWords ++ envWords ++ viewWords ++ foldWords ++ chunkWords

/-- A cut after the call, at directive `14`: RAX the thread's block. -/
def post (rs : List (Nat × Nat)) (ro : List Nat) (ws : List Write)
    (al : List (Sym × Nat × Int)) : Cut2 where
  i := 14
  rs := rs
  regs := preRegs ++ [(.rax, .var 26)]
  words := chainWords ++ ws
  aliases := al
  dirty := [(0, 0, 80)]
  ro := ro

/-- `WORKER_ID`'s address. -/
def cellA : Sym := .bin .add .W64 (.var 26) (.label dtpLabel)

/-- The accumulator's address. -/
def slotA : Sym := .bin .add .W64 (.var 27) (.bin .shl .W64 (.var 29) (.lit 7))

def c14 : Cut2 := post rs8 ro8 [] []
def c14b : Cut2 := post rs9 ro9 [] [(cellA, 8, 0)]
def c14c : Cut2 := post rs10 ro9 cellWords [(cellA, 8, 0), (slotA, 9, 0)]

/-- `24 · chunk`, as the code computes it (`leaq (,%rdx,8)`, `leaq (%rax,%rax,2)`). -/
def chunk24 : Sym :=
  .bin .add .W64 (.bin .mul .W64 (.var 32) (.lit 8))
    (.bin .mul .W64 (.bin .mul .W64 (.var 32) (.lit 8)) (.lit 2))

/-- The accumulator's tag and value, and the frame's locals. -/
def slotWords : List Write :=
  [⟨9, 0, 8, .var 42⟩, ⟨9, 8, 8, .var 46⟩, ⟨9, 16, 8, .var 35⟩, ⟨9, 24, 8, .var 36⟩,
    ⟨9, 32, 8, .var 37⟩, ⟨9, 40, 8, .var 38⟩, ⟨9, 48, 8, .var 39⟩, ⟨0, 8, 8, .ptr 9 8⟩,
    ⟨0, 24, 8, chunk24⟩]

/-- The words from a task's start on. -/
def loopWords : List Write := chainWords ++ cellWords ++ slotWords

def loopAl : List (Sym × Nat × Int) := [(cellA, 8, 0), (slotA, 9, 0)]

/-- The registers the loops keep: RCX the accumulator, RDX the chunk, R8 `fold`, R10 its second
qword, R14, R11. -/
def loopRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rcx, .ptr 9 0), (.rdx, .var 32), (.r8, .ptr 5 0), (.r10, .var 35),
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

/-- **A step's start** (`.LBB270_8`): R14 the next task. -/
def c76 : Cut2 := { c60 with i := 76, regs := stepRegs }

/-- `eq[s]`'s and `sums[s]`'s addresses. -/
def eqA : Sym := .bin .add .W64 (.var 30) (.var 45)
def sumsA : Sym := .bin .add .W64 (.var 33) (.bin .mul .W64 (.var 45) (.lit 2))

/-- `eq[s]`'s limbs (ghosts `50`–`52`) and `sums[s][0]`'s (`53`–`55`). -/
def elemWords : List Write :=
  [⟨10, 0, 8, .var 50⟩, ⟨10, 8, 8, .var 51⟩, ⟨10, 16, 8, .var 52⟩, ⟨11, 0, 8, .var 53⟩,
    ⟨11, 8, 8, .var 54⟩, ⟨11, 16, 8, .var 55⟩]

/-- **A step past its bound checks** (directive `82`): `eq[s]` (region `10`), `sums[s]` (`11`). -/
def c82 : Cut2 :=
  { c76 with
    i := 82
    rs := rs12
    regs := stepRegs ++ [(.rax, .var 34)]
    words := loopWords ++ elemWords
    aliases := loopAl ++ [(eqA, 10, 0), (sumsA, 11, 0)]
    ro := ro12 }

/-- **The epilogue** (`.LBB270_12`). -/
def c125 : Cut2 where
  i := 125
  rs := rs10
  regs := [(.rsp, .ptr 0 8)]
  words := chainWords ++ cellWords ++ [⟨9, 0, 8, .var 42⟩, ⟨9, 8, 8, .var 46⟩, ⟨9, 16, 8, .var 35⟩,
    ⟨9, 24, 8, .var 36⟩, ⟨9, 32, 8, .var 37⟩, ⟨9, 40, 8, .var 38⟩, ⟨9, 48, 8, .var 39⟩]
  aliases := loopAl
  dirty := [(0, 0, 80), (9, 0, 56)]
  ro := ro9

/-- The cuts the walks stop at; `138`, `143` and `148` are the panics' calls. -/
def cuts : List Nat := [12, 14, 60, 76, 82, 125, 138, 143, 148]

end

end ProverX64V3Clmul.KeccakGkr.Prove.VTramp
