module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RunClosure1Closure0

/-!
# `run`'s trampoline: its cuts

The cut proof of `witness::run`'s trampoline (`RunClosure1Closure0.code`, `runCode`) runs on these
cuts (`Cut2`), each a template at a directive. The regions, common to all from the head on:

- `0`, the entry frame (ghost `17`, 56 bytes): the five pushed callee-saved registers, the pushed
  RBP and the return address;
- `1`, the job's data word (ghost `5`, RDI at the entry), which holds the closure's address;
- `2`, `3`, the GOT slots of `calloc` and `free` (ghosts `18`, `19`);
- `4`, the frame (ghost `20`, 1320 bytes): the 1312 bytes from the 32-aligned RSP and the 8 bytes
  below them, where a call pushes its return address; frame offset `o` of the code is region
  offset `o + 8`;
- `5`, the closure (ghost `21`, 56 bytes), its address also ghost `26` (RSI at the head);
- `6`, `7`, `8`: `written`, `depth`, `slots`' capacity word (ghosts `22`, `23`, `24`), the
  closure's words `0`, `24` and `32` point to.

The other ghosts: `25` the task, `28` the claim's end, `29`, `30`, `31` the task's frame words
`4096·t + 63`, `-4096·t`, `102400·t`; `32` the state, `38` `u` (the two allocations); `33` the
block's instances; `34` the inputs; `35` `depth`; `37` `&column`; `39` the round, `42` the last
round, `43` the state plus `32`; `40`, `41` the round's quotient and remainder by `depth`.
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0

@[expose] public section

/-- The cuts the walks stop at; `896`, `900`, `919` and `924` are the failed checks' and
allocations' calls of stop entries (`ProverAsm.Witness.X64.Tramp.Run.Stops`). -/
def cuts : List Nat := [10, 44, 69, 98, 507, 514, 586, 718, 749, 26, 34, 846, 896, 900, 919, 924]

/-- The entry: the pushes' 48 bytes and the return address (region 0), the data word (region 1,
RDI), the GOT slots of `calloc` and `free`. -/
def entry : Cut2 := Cut2.entryGot 48 [(5, 8)] ["calloc", "free"] 0

/-- The pushed registers and the return address, in the entry frame. -/
def savedWords : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 0, 8, .var 1⟩, ⟨0, 8, 8, .var 12⟩, ⟨0, 16, 8, .var 13⟩,
    ⟨0, 24, 8, .var 14⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 40, 8, .var 7⟩]

/-- The GOT slots' words. -/
def gotWords2 : List Write := [⟨2, 0, 8, .label "calloc"⟩, ⟨3, 0, 8, .label "free"⟩]

/-- The GOT slots' labels. -/
def labs : List (Label × Nat) := [("calloc@GOTPCREL", 2), ("free@GOTPCREL", 3)]

/-- The regions from directive `10` on. -/
def rs6 : List (Nat × Nat) := [(17, 56), (5, 8), (18, 8), (19, 8), (20, 1320), (21, 56)]

/-- The regions from the head on. -/
def rs9 : List (Nat × Nat) := rs6 ++ [(22, 8), (23, 8), (24, 8)]

/-- The frame is 32-aligned at its offset `8`. -/
def frameAlign : Sym × Nat := alignFactAt 4 8 32

/-- After the frame's alignment (directive `10`). -/
def c10 : Cut2 where
  i := 10
  rs := rs6
  regs := [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.rdi, .ptr 1 0), (.rsi, .var 4), (.rdx, .var 3)]
  words := savedWords ++ gotWords2
  bounds := [frameAlign]
  dirty := [(0, 0, 48)]
  labels := labs
  ro := [1, 2, 3, 5]

/-- The edge to `c10`: the frame from the aligned RSP. -/
def σ10 : List (Nat × Sym) :=
  [(20, .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 1320)),
   (21, .load 1 0 8)]

/-- The closure's address and the words it points to. -/
def headAliases : List (Sym × Nat × Int) :=
  [(.var 26, 5, 0), (.load 5 0 8, 6, 0), (.load 5 24 8, 7, 0), (.load 5 32 8, 8, 0)]

/-- The capacity word of no extent: `-1`. -/
def noCap : Nat := 2 ^ 64 - 1

/-- The closure's words `0`, `24`, `32` (pointers to `written`, `depth` and the capacity word), and
the capacity word `-1`: no extent. -/
def envWords : List Write :=
  [⟨5, 0, 8, .var 22⟩, ⟨5, 24, 8, .var 23⟩, ⟨5, 32, 8, .var 24⟩, ⟨8, 0, 8, .lit noCap⟩]

/-- The closure's address and its pointers, as ghosts: each its region's base. -/
def baseAliases : List (Sym × Nat × Int) :=
  [(.var 26, 5, 0), (.var 22, 6, 0), (.var 23, 7, 0), (.var 24, 8, 0)]

/-- The frame's words the task loop keeps (region offsets: the code's plus 8). -/
def loopWords : List Write :=
  [⟨4, 160, 8, .var 28⟩, ⟨4, 152, 8, .var 26⟩, ⟨4, 96, 8, .var 29⟩, ⟨4, 104, 8, .var 30⟩,
    ⟨4, 112, 8, .var 31⟩]

/-- The common fields of the cuts from the head on. -/
def base (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) : Cut2 where
  i := i
  rs := rs9
  regs := [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40)] ++ regs
  words := savedWords ++ gotWords2 ++ envWords ++ loopWords ++ words
  bounds := [frameAlign]
  aliases := baseAliases
  dirty := [(0, 0, 48), (4, 0, 1320)]
  labels := labs
  ro := [1, 2, 3, 5, 6, 7, 8]
  ret := ret

/-- **The task loop's head** (directive `44`): RCX the task, RSI the closure. -/
def head : Cut2 := base 44 [(.rcx, .var 25), (.rsi, .var 26)] [] 88

/-- **The head, first reached** from `c10`: the closure's words not yet known, its pointers
reached by the aliases of the loads. `head` adds the words (`At2.addWords`). -/
def head0 : Cut2 :=
  { head with words := savedWords ++ gotWords2 ++ loopWords, aliases := headAliases }

/-- The edge to the head from `c10`. -/
def σH : List (Nat × Sym) :=
  [(22, .load 5 0 8), (23, .load 5 24 8), (24, .load 5 32 8), (25, .var 4), (26, .load 1 0 8),
   (28, .var 3), (29, .bin .add .W64 (.bin .shl .W64 (.var 4) (.lit 12)) (.lit 63)),
   (30, .un .neg .W64 (.bin .shl .W64 (.var 4) (.lit 12))),
   (31, .bin .mul .W64 (.var 4) (.lit 102400))]

/-- The task's frame words before the allocations. -/
def taskWords : List Write :=
  [⟨4, 144, 8, .var 25⟩, ⟨4, 120, 8, .var 25⟩, ⟨4, 32, 8, .var 35⟩, ⟨4, 48, 8, .lit noCap⟩,
    ⟨4, 128, 8, .var 37⟩]

/-- After the first allocation (directive `88`): RAX its result, RBX the block's instances, R14 the
inputs, R15 `calloc`. -/
def c88 : Cut2 :=
  base 88 [(.rax, .var 32), (.rbx, .var 33), (.r14, .var 34), (.r15, .label "calloc")] taskWords 94

/-- After the second allocation (directive `94`): RAX `u`, R13 the state. -/
def c94 : Cut2 :=
  base 94 [(.rax, .var 38), (.rbx, .var 33), (.r13, .var 32), (.r14, .var 34),
    (.r15, .label "calloc")] taskWords

/-- The block's frame words: the state and `u`. -/
def blockWords : List Write := taskWords ++ [⟨4, 8, 8, .var 32⟩, ⟨4, 16, 8, .var 38⟩]

/-- **Before `block`'s first loop** (directive `98`, `SliceSpec`'s start): R13 the state, R14 the
inputs, RBX the block's instances. -/
def c98 : Cut2 :=
  base 98 [(.rbx, .var 33), (.r13, .var 32), (.r14, .var 34)] blockWords

/-- **After the first loop** (directive `507`, `SliceSpec`'s end): R13 the state. -/
def c507 : Cut2 := base 507 [(.r13, .var 32)] blockWords 557

/-- After the first `lanes` (directive `557`). -/
def c557 : Cut2 := base 557 [(.r13, .var 32)] (blockWords ++ [⟨4, 40, 8, .var 42⟩])

/-- The round loop's frame words: the last round, the state plus `32`. -/
def roundWords : List Write := blockWords ++ [⟨4, 40, 8, .var 42⟩, ⟨4, 72, 8, .var 43⟩]

/-- **A round's start** (directive `586`, `RoundSpec`'s start): RBX the round, R12 `u` plus `32`,
R14 zero. -/
def c586 : Cut2 :=
  base 586 [(.rbx, .var 39), (.r12, .bin .add .W64 (.var 38) (.lit 32)), (.r14, .lit 0)] roundWords

/-- **A round's end** (directive `718`, `RoundSpec`'s end): R13 the round, RBX the next. -/
def c718 : Cut2 :=
  base 718 [(.rbx, .bin .add .W64 (.var 39) (.lit 1)), (.r12, .bin .add .W64 (.var 38) (.lit 32)),
    (.r13, .var 39), (.r14, .lit 0)] roundWords 747

/-- After a round's `lanes` (directive `747`). -/
def c747 : Cut2 :=
  base 747 [(.rbx, .bin .add .W64 (.var 39) (.lit 1)), (.r12, .bin .add .W64 (.var 38) (.lit 32)),
    (.r13, .var 39), (.r14, .lit 0)] roundWords

/-- **The frees** (directive `26`). -/
def c26 : Cut2 := base 26 [] blockWords 32

/-- After the first `free` (directive `32`): RBX `free`. -/
def c32 : Cut2 := base 32 [(.rbx, .label "free")] blockWords 34

/-- **A task's end** (directive `34`). -/
def c34 : Cut2 := base 34 [] [⟨4, 120, 8, .var 25⟩]

/-- **A task past the inputs** (directive `749`, `PadSpec`'s start): RSI the closure. -/
def c749 : Cut2 := base 749 [(.rsi, .var 26)] [⟨4, 120, 8, .var 25⟩, ⟨4, 144, 8, .var 25⟩]

/-- **The epilogue** (directive `846`). -/
def c846 : Cut2 := base 846 [] []

/-- The edge from a task's end: the next task and its frame words. -/
def σ34 : List (Nat × Sym) :=
  [(25, .bin .add .W64 (.var 25) (.lit 1)), (29, .bin .add .W64 (.lit 4096) (.var 29)),
   (30, .bin .add .W64 (.lit 18446744073709547520) (.var 30)),
   (31, .bin .add .W64 (.lit 102400) (.var 31))]

/-- The block's instances: what is left of the inputs from the block's first, at most `512`. -/
def σ33 : Sym :=
  .bin .sub .W64
    (.ite (.cmp .ult .W64 (.load 5 16 8) (.bin .add .W64 (.bin .shl .W64 (.var 25) (.lit 9)) (.lit 512)))
      (.load 5 16 8) (.bin .add .W64 (.bin .shl .W64 (.var 25) (.lit 9)) (.lit 512)))
    (.bin .shl .W64 (.var 25) (.lit 9))

/-- The edge from the head to the first allocation's return. -/
def σ88 : List (Nat × Sym) :=
  [(33, σ33), (34, .load 5 8 8), (35, .load 7 0 8), (37, .load 5 40 8)]

/-- The edge to the first `lanes`' return: the last round, `24 − depth` (no extent). -/
def σ507 : List (Nat × Sym) := [(42, .bin .sub .W64 (.lit 24) (.var 35))]

/-- The edge into the round loop: round `1`, the state plus `32` in the frame. -/
def σ586 : List (Nat × Sym) := [(39, .lit 1), (43, .bin .add .W64 (.lit 32) (.var 32))]

/-- The edge to the next round. -/
def σNext : List (Nat × Sym) := [(39, .bin .add .W64 (.var 39) (.lit 1))]

end

end ProverAsm.Witness.X64.Tramp.Run
