module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessWitnessClosure0

/-!
# `from_committed`'s trampoline: its cuts

The cut proof of `Witness::from_committed`'s trampoline (`WitnessWitnessClosure0.code`, `fcCode`)
runs on these cuts (`Cut2`), each a template at a directive. The regions, common to all from the
head on:

- `0`, the entry frame (ghost `17`, 56 bytes): the five pushed callee-saved registers, the pushed
  RBP and the return address;
- `1`, the job's data word (ghost `5`, RDI at the entry), which holds the closure's address;
- `2`, `3`, the GOT slots of `calloc` and `free` (ghosts `18`, `19`);
- `4`, the frame (ghost `20`, 1416 bytes): the 1408 bytes from the 32-aligned RSP and the 8 bytes
  below them, where a call pushes its return address; frame offset `o` of the code is region
  offset `o + 8`;
- `5`, the closure (ghost `21`, 40 bytes): the committed column's address and length, `&n`,
  `&depth`, `&slots`;
- `6`, `7`: `n` and `depth` (ghosts `22`, `23`), the closure's words `16` and `24` point to;
- `8`, the slots' `Vec` (ghost `24`, 24 bytes: capacity, array, length), the closure's word `32`
  points to;
- `9`, from the gather to the slot's read only, the task's slot in the array (ghost `39`, 16
  bytes: the block's first round's address and the stride in words).

The other ghosts: `25` the task, `26` the closure's address, `28` the claim's end, `29` the frame word `4096·t + 24`; `30` the
slots' array; `32` the inputs, `33` the state, `34` `u` (the three allocations); `35` the slot's
base, `36` its stride, `37` `depth`; `38` the round, `40` to `46` the round loop's frame words
(`roundWords`, `chiWords`).
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The panic location the trampoline keeps at the frame's offset `56` (`.Lanon….122`). -/
def panicLoc : Label := ".Lanon.1c3fde9392cb6b7d548c96c127253740.122"

/-- The calls of stop entries, at which the walks stop (`stopSites`). -/
def stopCuts : List Nat := [909, 915, 921, 937, 944, 949, 957, 962]

/-- The cuts the walks stop at. -/
def cuts : List Nat :=
  [10, 44, 49, 52, 120, 141, 147, 150, 653, 654, 694, 696, 725, 730, 774, 853, 879, 27, 35, 37,
    39, 880] ++ stopCuts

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
def rs6 : List (Nat × Nat) := [(17, 56), (5, 8), (18, 8), (19, 8), (20, 1416), (21, 40)]

/-- The regions from the head on. -/
def rs9 : List (Nat × Nat) := rs6 ++ [(22, 8), (23, 8), (24, 24)]

/-- The regions from the gather to the slot's read: the task's slot. -/
def rs10 : List (Nat × Nat) := rs9 ++ [(39, 16)]

/-- The frame is 32-aligned at its offset `8`. -/
def frameAlign : Sym × Nat := alignFactAt 4 8 32

/-- The swap loops' frame pointers (`SwapRegs`). -/
def swapRegs : List (Reg64 × Sym) := [(.r15, .ptr 4 1000), (.r12, .ptr 4 936), (.r13, .ptr 4 904)]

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

/-- The edge to `c10`: the frame from the aligned RSP, the closure. -/
def σ10 : List (Nat × Sym) :=
  [(20, .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 1416)),
   (21, .load 1 0 8)]

/-- The closure's address and its pointers, as ghosts: each its region's base. -/
def baseAliases : List (Sym × Nat × Int) :=
  [(.var 26, 5, 0), (.var 22, 6, 0), (.var 23, 7, 0), (.var 24, 8, 0)]

/-- The closure's words `16`, `24`, `32` (`&n`, `&depth`, `&slots`). -/
def envWords : List Write := [⟨5, 16, 8, .var 22⟩, ⟨5, 24, 8, .var 23⟩, ⟨5, 32, 8, .var 24⟩]

/-- The frame's words the task loop keeps (region offsets: the code's plus 8): the claim's end,
the closure, `4096·t + 24`, the panic location. -/
def loopWords : List Write :=
  [⟨4, 168, 8, .var 28⟩, ⟨4, 80, 8, .var 26⟩, ⟨4, 72, 8, .var 29⟩, ⟨4, 64, 8, .label panicLoc⟩]

/-- The common fields of the cuts from the head on. -/
def base (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0)
    (rs : List (Nat × Nat) := rs9) (aliases : List (Sym × Nat × Int) := [])
    (ro : List Nat := [1, 2, 3, 5, 6, 7, 8]) : Cut2 where
  i := i
  rs := rs
  regs := [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40)] ++ regs
  words := savedWords ++ gotWords2 ++ envWords ++ loopWords ++ words
  bounds := [frameAlign]
  aliases := baseAliases ++ aliases
  dirty := [(0, 0, 48), (4, 0, 1416)]
  labels := labs
  ro := ro
  ret := ret

/-- **The task loop's head** (directive `44`): RSI the task, RAX `calloc`, the swap loops' frame
pointers. -/
def head : Cut2 := base 44 ([(.rsi, .var 25), (.rax, .label "calloc")] ++ swapRegs) [] 49

/-- The closure's address and the words it points to, as the loads that reach them. -/
def headAliases : List (Sym × Nat × Int) :=
  [(.var 26, 5, 0), (.load 5 16 8, 6, 0), (.load 5 24 8, 7, 0), (.load 5 32 8, 8, 0)]

/-- **The head, first reached** from `c10`: the closure's words not yet known, its pointers
reached by the aliases of the loads. `head` adds the words (`At2.reshape`). -/
def head0 : Cut2 :=
  { head with words := savedWords ++ gotWords2 ++ loopWords, aliases := headAliases }

/-- The edge to the head from `c10`. -/
def σH : List (Nat × Sym) :=
  [(22, .load 5 16 8), (23, .load 5 24 8), (24, .load 5 32 8), (25, .var 4), (26, .load 1 0 8),
   (28, .var 3), (29, .bin .or .W64 (.bin .shl .W64 (.var 4) (.lit 12)) (.lit 24))]

/-- **After the inputs' allocation** (directive `49`): RAX the inputs, RBX the task. -/
def c49 : Cut2 := base 49 ([(.rax, .var 32), (.rbx, .var 25)] ++ swapRegs) []

/-- The task's slot: the slots' array plus `16·t`. -/
def slotAddr : Sym := .bin .add .W64 (.var 30) (.bin .shl .W64 (.var 25) (.lit 4))

/-- The slots' array, the slot's base and stride: the words of the slots' `Vec` and of the slot. -/
def slotWords : List Write := [⟨8, 8, 8, .var 30⟩]

/-- **The gather's start** (directive `52`, `gather_spec`'s): RBX the task, the inputs at the
frame's offset `32`, the task's slot a region (the slots' array the ghost `30`). -/
def c52 : Cut2 :=
  base 52 ((.rbx, .var 25) :: swapRegs) [⟨4, 40, 8, .var 32⟩] 0 rs10
    [(slotAddr, 9, 0)] [1, 2, 3, 5, 6, 7, 8, 9]

/-- The edge to `c52`: the slots' array, the task's slot. -/
def σ52 : List (Nat × Sym) :=
  [(30, .load 8 8 8), (39, .bin .add .W64 (.load 8 8 8) (.bin .shl .W64 (.var 25) (.lit 4)))]

/-- **The gather's end** (directive `120`): as at its start. -/
def c120 : Cut2 :=
  base 120 ((.rbx, .var 25) :: swapRegs) (⟨4, 40, 8, .var 32⟩ :: slotWords) 141 rs10
    [(slotAddr, 9, 0)] [1, 2, 3, 5, 6, 7, 8, 9]

/-- The task's frame words after the slot's read: the inputs, `depth`, the slot's base and
stride. -/
def taskWords : List Write :=
  [⟨4, 40, 8, .var 32⟩, ⟨4, 96, 8, .var 37⟩, ⟨4, 56, 8, .var 35⟩, ⟨4, 88, 8, .var 36⟩]

/-- **After the state's allocation** (directive `141`): RAX the state, R14 `calloc`. -/
def c141 : Cut2 :=
  base 141 ([(.rax, .var 33), (.rbx, .var 25), (.r14, .label "calloc")] ++ swapRegs) taskWords 147

/-- **After `u`'s allocation** (directive `147`): RAX `u`. -/
def c147 : Cut2 :=
  base 147 ([(.rax, .var 34), (.rbx, .var 25), (.r14, .label "calloc")] ++ swapRegs)
    (taskWords ++ [⟨4, 48, 8, .var 33⟩])

/-- The block's frame words: the task's, the state and `u`. -/
def blockWords : List Write := taskWords ++ [⟨4, 48, 8, .var 33⟩, ⟨4, 32, 8, .var 34⟩]

/-- **Before the slice** (directive `150`, `FcSliceSpec`'s start): RBX the task. -/
def c150 : Cut2 := base 150 ((.rbx, .var 25) :: swapRegs) blockWords

/-- **After the slice** (directive `653`, `FcSliceSpec`'s end): RBX the state, R10 the task plus
one. -/
def c653 : Cut2 :=
  base 653 [(.rbx, .var 33), (.r10, .bin .add .W64 (.var 25) (.lit 1))] blockWords

/-- The block's frame words from round `0`'s copy on: and the task plus one. -/
def copyWords : List Write := blockWords ++ [⟨4, 176, 8, .bin .add .W64 (.var 25) (.lit 1)⟩]

/-- **Round `0`'s copy** (directive `654`): RBX the state. -/
def c654 : Cut2 := base 654 [(.rbx, .var 33)] copyWords

/-- **After round `0`'s copy** (directive `694`): RBX the state, R15 the slot's base. -/
def c694 : Cut2 := base 694 [(.rbx, .var 33), (.r15, .var 35)] copyWords 696

/-- After the first `lanes` (directive `696`). -/
def c696 : Cut2 := base 696 [(.rbx, .var 33), (.r15, .var 35)] copyWords

/-- The round loop's frame words, round `r = 38`: the slot's round's address plus `63` (ghost
`40`), `u` minus it (`41`), `±8·stride` (`42`, `43`), `u + 32` (`44`), the state plus `32` (`45`). -/
def roundWords : List Write :=
  copyWords ++ [⟨4, 104, 8, .var 40⟩, ⟨4, 200, 8, .var 41⟩, ⟨4, 192, 8, .var 42⟩,
    ⟨4, 184, 8, .var 43⟩, ⟨4, 136, 8, .var 44⟩, ⟨4, 232, 8, .var 45⟩]

/-- **A round's start** (directive `725`, `FcLinearSpec`'s start): RBX the state, R14 the round. -/
def c725 : Cut2 := base 725 [(.rbx, .var 33), (.r14, .var 38)] roundWords

/-- **After `linear`** (directive `730`, the round's copy's start). -/
def c730 : Cut2 := base 730 [(.rbx, .var 33), (.r14, .var 38)] roundWords

/-- The frame words from the round's copy on: and the next round (ghost `46`). -/
def chiWords : List Write := roundWords ++ [⟨4, 264, 8, .var 46⟩]

/-- **After the round's copy** (directive `774`, `FcChiSpec`'s start). -/
def c774 : Cut2 := base 774 [(.r14, .var 38)] chiWords

/-- **After ι** (directive `853`, `FcChiSpec`'s end): RBX the state, R14 the round. -/
def c853 : Cut2 := base 853 ([(.rbx, .var 33), (.r14, .var 38)] ++ swapRegs) chiWords 879

/-- After a round's `lanes` (directive `879`). -/
def c879 : Cut2 := base 879 ([(.rbx, .var 33), (.r14, .var 38)] ++ swapRegs) chiWords

/-- **The frees** (directive `27`): RBX the state. -/
def c27 : Cut2 := base 27 ((.rbx, .var 33) :: swapRegs) copyWords 35

/-- After `u`'s `free` (directive `35`): RBX `free`, R14 the state. -/
def c35 : Cut2 :=
  base 35 ([(.rbx, .label "free"), (.r14, .var 33)] ++ swapRegs) copyWords 37

/-- After the state's `free` (directive `37`). -/
def c37 : Cut2 := base 37 ((.rbx, .label "free") :: swapRegs) copyWords 39

/-- **A task's end** (directive `39`), after the inputs' `free`. -/
def c39 : Cut2 := base 39 ((.rbx, .label "free") :: swapRegs) copyWords

/-- **The epilogue** (directive `880`). -/
def c880 : Cut2 := base 880 [] []

end

end ProverAsm.Witness.X64.Tramp.Fc
