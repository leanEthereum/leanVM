module

public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenStepSumsClosure04
public import Elf.X64.Sym.Cfg.At2
public import ProverAsm.Model.KeccakGkr.Open.Model
public import ProverX64V3Clmul.KeccakGkr.Prove.Contract

/-!
# `step_sums`' sums trampoline: its cuts (x86-64)

The cut proof of `for_each_chunks_mut`'s closure for `step_sums`' sums (`OpenStepSumsClosure04.code`,
the pinned assembly's `.Lfunc_begin226`) runs on these cuts. The frame (region `0`, ghost `17`) is
the `1720` bytes below the entry's RSP and the return address: the six pushes at `1672` to `1712`,
the locals (code offsets: `24` `committed`'s pointer, `32` its length, `40` the group's slots, `48`
the chunk's first step `512 t`, `56` the chunk's first entry, `64` the task, `72` the group's table,
`80` `pr`, `88` `stop`, `96` the folds' buffer, `104` the groups' buffer, `112` the groups' count,
`120` the next group, `128` the chunk's end), `out`'s `64` `F192`s at `136`, and the callees' stack
arguments at `0` and `8`.

Every cut has the regions the claim reads (`restRs`, read-only, their words `readWords`): `1` the
environment (RDI), `2` `pr`, `3` the chunks' view, `4` `fr`, `5` `step_sums`' closure, `6`
`groups`' `Vec`, `7` `folds`' `Vec`, `8` `n`'s word; and two label regions: `9` `memset`'s GOT slot,
`10` the permutation table `.Lanon…67` (`stepOf q` at `8 q`). The cuts:

- `entry`; `c22` (`.LBB226_2`, a task's start: the chunk, then `memset` of `out`); `c262` (the
  division by zero's panic); `c70` (`memset` returned); `c16` (`.LBB226_26`, the next task);
- `c99` (`.LBB226_13`, a group's start: its entry, region `11`); `c202` (a table above `1`, never
  reached);
- `c116` (`.LBB226_15`, a block's start); `c128`, `c136`, `c145`, `c156` (`fold_group` for `4`, `2`,
  `1` and `8` slots; `c145` reads the one slot, region `12`); `c134`, `c143`, `c154`, `c165` (the
  calls' returns);
- `c171` (the block's entries from its table's, region `13`: the `64` XORs, unrolled);
- `c193` (`.LBB226_27`, the epilogue).

Ghosts: `18`, `19` the label regions' bases; `20`–`26` the regions' bases; `30` the buffer, `31` the
chunks' width `w`, `32` `n`, `33`, `34` `committed`'s pointer and length, `35`, `36` `groups`'
buffer and length, `37`, `38` `folds`'; `50` the task, `51` the chunk's blocks, `52` its first
entry's address, `53` the groups' count, `54` the chunk's end, `55` `512 t`; `40` the group's entry,
`44` its table, `45` the group, `46` its slots, `47` their count, `48` the next group, `49` the
group's `BitFold`; `56` the block, `57` its first entry's address, `58` region `13`'s base, `59`
the block's first step.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.STramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame below the return address: six pushes and `1672` bytes of locals. -/
abbrev fsz : Nat := 1728

/-- `memset`'s GOT slot. -/
def msGot : Label := gotLabel "memset"

/-- The regions past the frame: the environment (RDI), `pr`, the view, `fr`, the closure, `groups`'
and `folds`' `Vec`s, `n`'s word. -/
def restRs : List (Nat × Nat) :=
  [(5, 8), (20, 16), (21, 24), (22, 8), (23, 40), (24, 24), (25, 24), (26, 8)]

/-- The label regions: `memset`'s GOT slot (region `9`), the permutation table (`10`). -/
def labs : List (Label × Nat) := [(msGot, 8), (permLabel, 512)]

/-- Every cut's regions: the frame, `restRs`, the label regions. -/
def rsB : List (Nat × Nat) := (17, fsz + 8) :: restRs ++ [(18, 8), (19, 512)]

/-- The read-only regions: all but the frame. -/
def roB : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

/-- Every cut's labels. -/
def labsB : List (Label × Nat) := [(msGot, 9), (permLabel, 10)]

/-- The pushed registers and the return address; `stop` (`88`) and `pr` (`80`). -/
def savedWords : List Write :=
  [⟨0, 1728, 8, .var 16⟩, ⟨0, 1720, 8, .var 7⟩, ⟨0, 1712, 8, .var 15⟩, ⟨0, 1704, 8, .var 14⟩,
    ⟨0, 1696, 8, .var 13⟩, ⟨0, 1688, 8, .var 12⟩, ⟨0, 1680, 8, .var 1⟩]

/-- The environment's chain: `e → pr → (fr, view)`, `fr → f`, `f`'s words, `groups`' and `folds`'
`Vec`s, `n`. -/
def chainWords : List Write :=
  [⟨1, 0, 8, .ptr 2 0⟩, ⟨2, 0, 8, .ptr 4 0⟩, ⟨2, 8, 8, .ptr 3 0⟩, ⟨3, 0, 8, .var 30⟩,
    ⟨3, 8, 8, .var 31⟩, ⟨3, 16, 8, .var 32⟩, ⟨4, 0, 8, .ptr 5 0⟩, ⟨5, 0, 8, .ptr 6 0⟩,
    ⟨5, 8, 8, .ptr 7 0⟩, ⟨5, 16, 8, .var 33⟩, ⟨5, 24, 8, .var 34⟩, ⟨5, 32, 8, .ptr 8 0⟩,
    ⟨6, 8, 8, .var 35⟩, ⟨6, 16, 8, .var 36⟩, ⟨7, 8, 8, .var 37⟩, ⟨7, 16, 8, .var 38⟩,
    ⟨8, 0, 8, .var 32⟩]

/-- The permutation table's words. -/
def permWords : List Write :=
  (List.range 64).map fun q ↦ ⟨10, 8 * q, 8, .lit (ProverAsm.Model.KeccakGkr.stepOf q)⟩

/-- The label regions' words: `memset`'s address, the table. -/
def labWords : List Write := ⟨9, 0, 8, .label "memset"⟩ :: permWords

/-- The words every cut knows. -/
def readWords : List Write := chainWords ++ labWords

/-- The words from the prologue on: the saves, `stop`, `pr`. -/
def baseWords : List Write := savedWords ++ [⟨0, 96, 8, .var 3⟩, ⟨0, 88, 8, .ptr 2 0⟩] ++ readWords

/-- The frame's dirty range: the locals and the saves. -/
def dirtyF : List (Nat × Nat × Nat) := [(0, 0, 1728)]

/-- A cut over the base regions. -/
def mk (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) : Cut2 :=
  { i, rs := rsB, regs, words, ret, ro := roB, labels := labsB, dirty := dirtyF }

/-- **The entry**. -/
def entry : Cut2 := { Cut2.entry fsz restRs labs readWords 0 roB with ro := roB }

/-- RSP the frame's bottom, RBP the permutation table. -/
def regsB : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .label permLabel)]

/-- **A task's start** (`.LBB226_2`, directive `21`): RAX `pr`, RSI the task. -/
def c21 : Cut2 := mk 21 (regsB ++ [(.rax, .ptr 2 0), (.rsi, .var 50)]) baseWords

/-- The division's registers: RDI the width, RBX `n`, RCX `fr`, R8 the view, RSI the task. -/
def divRegs : List (Reg64 × Sym) :=
  regsB ++ [(.rdi, .var 31), (.rbx, .var 32), (.rcx, .ptr 4 0), (.r8, .ptr 3 0), (.rsi, .var 50)]

/-- **`divq %rdi`** (directive `34`): RAX `n`, RDX `0`. -/
def c34 : Cut2 := mk 34 (divRegs ++ [(.rax, .var 32), (.rdx, .lit 0)]) baseWords

/-- **`divl %edi`** (directive `40`, `n` and the width below `2 ^ 32`): RAX `n`'s low half, RDX `0`. -/
def c40 : Cut2 := mk 40 (divRegs ++ [(.rax, .un .trunc .W32 (.var 32)), (.rdx, .lit 0)]) baseWords

/-- **After the division** (directive `35` after `divq`; `.LBB226_6`, `41`, after `divl`): RAX the
quotient (ghost `60`), RDX the remainder (`61`). -/
def cQuot (i : Nat) (ret : Nat := 0) : Cut2 :=
  mk i (divRegs ++ [(.rax, .var 60), (.rdx, .var 61)]) baseWords ret

def c35 : Cut2 := cQuot 35
def c41 : Cut2 := cQuot 41 69

/-- **The division by zero's panic** (`.LBB226_8`, directive `261`), back at `264`. -/
def c261 : Cut2 := mk 261 regsB baseWords 264

/-- The task's words: its chunk's first entry (`56`), the task (`64`). -/
def taskWords : List Write := baseWords ++ [⟨0, 64, 8, .var 52⟩, ⟨0, 72, 8, .var 50⟩]

/-- **`memset` returned** (directive `69`): RBX the chunk's blocks, R14 the closure. -/
def c69 : Cut2 := mk 69 (regsB ++ [(.rbx, .var 51), (.r14, .ptr 5 0)]) taskWords

/-- **The next task** (`.LBB226_26`, directive `15`). -/
def c15 : Cut2 := mk 15 regsB taskWords

/-- The group loop's words: `committed` (`24`, `32`), `512 t` (`48`), the folds' (`96`) and groups'
(`104`) buffers, the groups' count (`112`), the chunk's end (`128`). -/
def groupWords : List Write :=
  taskWords ++ [⟨0, 32, 8, .var 33⟩, ⟨0, 40, 8, .var 34⟩, ⟨0, 56, 8, .var 55⟩, ⟨0, 104, 8, .var 37⟩,
    ⟨0, 112, 8, .var 35⟩, ⟨0, 120, 8, .var 53⟩, ⟨0, 136, 8, .var 54⟩]

/-- Group `g`'s entry's address, as the code computes it: `groups + 8 · 3 g`. -/
def entryA : Sym :=
  .bin .add .W64 (.var 35) (.bin .mul .W64 (.bin .add .W64 (.var 45) (.bin .mul .W64 (.var 45) (.lit 2)))
    (.lit 8))

/-- **A group's start** (`.LBB226_13`, directive `98`): RDI the group, R12 `n`'s word; its entry,
region `11`. -/
def c98 : Cut2 :=
  { mk 98 (regsB ++ [(.rdi, .var 45), (.r12, .ptr 8 0)]) groupWords with
    rs := rsB ++ [(40, 24)], ro := roB ++ [11], aliases := [(entryA, 11, 0)] }

/-- The block loop's words: the group's slots (`40`), its table (`72`), the next group (`120`). -/
def blockWords : List Write :=
  groupWords ++ [⟨0, 48, 8, .var 46⟩, ⟨0, 80, 8, .var 44⟩, ⟨0, 128, 8, .var 48⟩]

/-- The block loop's registers: RBX the group's `BitFold`, R12 `n`'s word, R13 the slots' count,
R14 the block, R15 its first entry's address. -/
def blockRegs : List (Reg64 × Sym) :=
  regsB ++ [(.rbx, .var 49), (.r12, .ptr 8 0), (.r13, .var 47), (.r14, .var 56), (.r15, .var 57)]

/-- **A block's start** (`.LBB226_15`, directive `115`). -/
def c115 : Cut2 := mk 115 blockRegs blockWords

/-- A call's registers: RCX `n`, R9 the block's first step. -/
def callRegs : List (Reg64 × Sym) := blockRegs ++ [(.rcx, .var 32), (.r9, .var 59)]

/-- **`fold_group::<32>`'s call** (directive `127`), back at `133`. -/
def c127 : Cut2 := mk 127 (callRegs ++ [(.rax, .ptr 0 144)]) blockWords 133

/-- **`fold_group::<16>`'s call** (`.LBB226_19`, directive `135`), back at `142`. -/
def c135 : Cut2 := mk 135 (callRegs ++ [(.rax, .ptr 0 144)]) blockWords 142

/-- **`fold_group::<8>`'s call** (`.LBB226_20`, directive `144`), back at `153`: the one slot,
region `11`. -/
def c144 : Cut2 :=
  { mk 144 callRegs blockWords 153 with
    rs := rsB ++ [(46, 8)], ro := roB ++ [11], aliases := [(.var 46, 11, 0)] }

/-- **`fold_group::<64>`'s call** (`.LBB226_21`, directive `155`), back at `164`. -/
def c155 : Cut2 := mk 155 (callRegs ++ [(.rax, .ptr 0 144)]) blockWords 164

/-- The registers after a call: the callee-saved ones. -/
def retRegs : List (Reg64 × Sym) :=
  regsB ++ [(.rbx, .var 49), (.r12, .ptr 8 0), (.r13, .var 47), (.r14, .var 56), (.r15, .var 57)]

/-- **A call's return** (directives `133`, `142`, `153`; `.LBB226_22`, `164`). -/
def cRet (i : Nat) : Cut2 := mk i retRegs blockWords

def c133 : Cut2 := cRet 133
def c142 : Cut2 := cRet 142
def c153 : Cut2 := cRet 153
def c164 : Cut2 := cRet 164

/-- **The block's XORs** (directive `170`): RAX region `11` (the block's entries of the group's
table, from its first, `3048` bytes), R14 the next block, R15 its first entry's address. -/
def c170 : Cut2 :=
  { mk 170 (regsB ++ [(.rax, .ptr 11 0), (.rbx, .var 49), (.r12, .ptr 8 0), (.r13, .var 47),
      (.r14, .var 56), (.r15, .var 57)]) blockWords with
    rs := rsB ++ [(58, 3048)] }

/-- **The epilogue** (`.LBB226_27`, directive `192`). -/
def c192 : Cut2 := mk 192 [(.rsp, .ptr 0 8)] (savedWords ++ readWords)

/-! ## The edges' ghosts -/

/-- From the entry to the first task: the task `start` (RSI). -/
def σE : List (Nat × Sym) := [(50, .var 4)]

/-- To the next task. -/
def σNextT : List (Nat × Sym) := [(50, .bin .add .W64 (.var 50) (.lit 1))]

/-- `w · t`, as the code computes it (`imulq %rsi, %rax`). -/
def wtS : Sym := .bin .mul .W64 (.var 31) (.var 50)

/-- The chunk's first entry, `buf + 48 · w · t` (`leaq (%rax,%rax,2)`, `shlq $4`). -/
def chunkS : Sym :=
  .bin .add .W64 (.var 30) (.bin .shl .W64 (.bin .add .W64 wtS (.bin .mul .W64 wtS (.lit 2))) (.lit 4))

/-- The chunk's blocks, `min (n - w t) w / 64` (`cmovaeq`, `shrq $6`). -/
def blocksS : Sym :=
  .bin .shr .W64 (.ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.var 32) wtS) (.var 31))) (.var 31)
    (.bin .sub .W64 (.var 32) wtS)) (.lit 6)

/-- Past the chunks (`t ≥ ⌈n / w⌉`): no block, the dangling `8`. -/
def σEmpty : List (Nat × Sym) := [(51, .lit 0), (52, .lit 8)]

/-- A chunk: its blocks and first entry. -/
def σChunk : List (Nat × Sym) := [(51, blocksS), (52, chunkS)]

/-- The groups' count, `min (groups.len, folds.len)` (`cmovbq`). -/
def groupsS : Sym := .ite (.cmp .ult .W64 (.var 38) (.var 36)) (.var 38) (.var 36)

/-- The chunk's end, its first entry plus `3072` a block. -/
def endS : Sym :=
  .bin .add .W64 (.var 52) (.bin .shl .W64 (.bin .add .W64 (.var 51) (.bin .mul .W64 (.var 51) (.lit 2)))
    (.lit 10))

/-- From `memset`'s return to the first group: group `0` (its entry the groups' buffer), the
groups' count, the chunk's end, `512 t`. -/
def σGroups : List (Nat × Sym) :=
  [(40, .var 35), (45, .lit 0), (53, groupsS), (54, endS), (55, .bin .shl .W64 (.var 50) (.lit 9))]

/-- From a group's start to its first block: its table, slots and count from its entry (region
`11`), the next group, its `BitFold`, block `0` at the chunk's first entry. -/
def σGroup : List (Nat × Sym) :=
  [(44, .load 11 0 8), (46, .load 11 8 8), (47, .load 11 16 8), (48, .bin .add .W64 (.var 45) (.lit 1)),
    (49, .bin .add .W64 (.var 37) (.bin .mul .W64 (.var 45) (.lit 56))), (56, .lit 0), (57, .var 52)]

/-- From a block's start to `fold_group`'s call: the block's first step `512 t + 64 b`. -/
def σCall : List (Nat × Sym) :=
  [(59, .bin .add .W64 (.var 55) (.bin .shl .W64 (.var 56) (.lit 6)))]

/-- From the calls' join to the XORs: the next block, its first entry, region `11` the block's
entries of the group's table (`r15 + 24 · table`). -/
def σXor : List (Nat × Sym) :=
  [(56, .bin .add .W64 (.var 56) (.lit 1)), (57, .bin .add .W64 (.lit 3072) (.var 57)),
    (58, .bin .add .W64 (.var 57) (.bin .mul .W64 (.bin .add .W64 (.var 44) (.bin .mul .W64 (.var 44)
      (.lit 2))) (.lit 8)))]

/-- From the XORs to the next group (its entry). -/
def σNextG : List (Nat × Sym) :=
  [(40, .bin .add .W64 (.var 35) (.bin .mul .W64 (.bin .add .W64 (.var 48) (.bin .mul .W64 (.var 48)
    (.lit 2))) (.lit 8))), (45, .var 48)]

/-- The writes from the entry: the pushes and the locals. -/
def limE : List (Nat × Nat × Nat) := [(0, 0, 1728)]

/-- The writes from a cut over the base regions: the locals. -/
def limF : List (Nat × Nat × Nat) := [(0, 0, 1680)]

/-- The writes from the XORs: the locals and region `11`. -/
def limX : List (Nat × Nat × Nat) := [(0, 0, 1680), (11, 0, 3048)]

/-- The cuts the walks stop at; `201` (`.LBB226_28`, a table above `1`) is never reached. -/
def cuts : List Nat :=
  [15, 21, 34, 35, 40, 41, 69, 98, 115, 127, 133, 135, 142, 144, 153, 155, 164, 170, 192, 201, 261]

end

end ProverX64V3Clmul.KeccakGkr.Prove.STramp
