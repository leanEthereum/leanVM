module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Seams

/-!
# `Witness::prove`'s slot scans and groups (`c267` → `c702`): the cuts (x86-64)

`step_sums`' first part (`open.rs`): table `k`'s weighted slots, a `Vec<usize>` each (table `0`
`committed_weights`, ghosts `61`, `62`; table `1` the output's `block_weights`, `54`, `55`), then the
groups `Vec<(usize, &[usize])>` at code `88`. The compiler peels the first push of each scan, so a
table runs two scans: before its first weighted slot (phase `a`, no `Vec` yet) and after it (phase
`b`, the `Vec` growing by `realloc`).

The regions past the entry's (`rs0`, `0` to `7`):

- `8`: `realloc`'s GOT slot (ghost `76`, the label's address, an alias of `realloc@GOTPCREL`), read
  only; the call loads its target from it (`callq *realloc@GOTPCREL(%rip)`, `397`, `563`);
- `9`: the slot being scanned (ghost `65`, `1536` bytes: its `64` weights, read only; born for table
  `0`, whose weights are a block of the run), the `32`-byte block `malloc` gave for a scan's first
  slot (ghost `69`, `319`, `491`), or the pushed entry (ghost `75`, `8` bytes, `337`, `414`, `585`);
- at the groups' cuts, `8`: the pushed group (ghost `74`, `24` bytes, `608`–`611`, `676`–`679`).

The ghosts: `64` the slot (or table `1`'s scan's R14 at `457`); `66` the byte offset in the slot
of the inner loops (`48` per step, two weights: `.LBB220_43`, `_54`, `_72`, `_84`); `67`, `70`
table `0`'s and table `1`'s count of weighted slots; `103`, `104` table `0`'s `Vec`'s buffer and
capacity, `105`, `106` table `1`'s; `77` `realloc`'s result, `78` the new capacity; `100` to `102`
the groups' `Vec` (capacity, buffer, length); `71` the slots left to group, `72` where they start,
`73` the group's size.

Code offset `o` of RSP is region `0`'s `o + 16`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-! ## Words and registers -/

/-- The groups' `Vec` while the slots are scanned: empty (capacity `0`, the dangling `8`). -/
def gvw0 : List Write := [⟨0, 104, 8, .lit 0⟩, ⟨0, 112, 8, .lit 8⟩, ⟨0, 120, 8, .lit 0⟩]

/-- The groups' `Vec` (ghosts `100` to `102`, code `88`). -/
def gvw : List Write := [⟨0, 104, 8, .var 100⟩, ⟨0, 112, 8, .var 101⟩, ⟨0, 120, 8, .var 102⟩]

/-- The frame's words every scan's cut keeps. -/
def sW : List Write := seamWords ++ scanWords

/-- Table `0`'s slots' `Vec` once scanned (code `16` buffer, `24` capacity). -/
def t0w : List Write := [⟨0, 32, 8, .var 103⟩, ⟨0, 40, 8, .var 104⟩]

/-- Table `1`'s (code `0` buffer, `40` capacity). -/
def t1w : List Write := [⟨0, 16, 8, .var 105⟩, ⟨0, 56, 8, .var 106⟩]

/-- `realloc`'s GOT slot, region `8`. -/
def reAlias : Sym × Nat × Int := (.label (gotLabel "realloc"), 8, 0)

/-- A scan's cut: the entry's regions, `realloc`'s GOT slot (region `8`), then `extra`. -/
def scanCut (i : Nat) (extra : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write)
    (bnds : List (Sym × Nat) := []) (als : List (Sym × Nat × Int) := [])
    (brn ros : List Nat := []) (drt : List (Nat × Nat × Nat) := []) (rt : Nat := 0) : Cut2 where
  i := i
  rs := rs0 ++ ((76, 8) :: extra)
  regs := (.rsp, .ptr 0 16) :: regs
  words := savedWords ++ gotWords0 ++ sW ++ words
  bounds := alignFact 0 16 :: bnds
  aliases := reAlias :: als
  ret := rt
  ro := entryC.ro ++ (8 :: ros)
  dirty := [(0, 0, 2008), (3, 0, 288)] ++ drt
  born := brn
  labels := entryC.labels

/-- `x >> 6`: a table's slots. -/
def shr6 (x : Sym) : Sym := .bin .shr .W64 x (.lit 6)

/-- `x + 64`. -/
def add64 (x : Sym) : Sym := .bin .add .W64 x (.lit 64)

/-- `x + 1`. -/
def inc (x : Sym) : Sym := .bin .add .W64 x (.lit 1)

/-- `x + 40`: a table's weights from their second limb's word on (the scans' base pointer). -/
def add40 (x : Sym) : Sym := .bin .add .W64 x (.lit 40)

/-- `isize::MAX / 8`, the growth's bound (`movabsq`, `322`, `494`). -/
def r9c : Sym := .lit 1152921504606846975

/-- A growth's new capacity from the capacity `x` (`RawVec::grow_amortized` for `usize`s, `400`–`408`):
`max (2 x) 4`, `1` for `x = 0`. -/
def growCap (x : Sym) : Sym :=
  let d : Sym := .ite (.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)) (.lit 1) (.bin .add .W64 x x)
  .ite (.not (.cmp .ult .W64 d (.lit 5))) d (.lit 4)

/-- Phase `b`'s pointer into slot `s + 1` of the weights at `w` (ghost `ws`, slot `s` ghost `j`), as the
code computes it: `40 + w + ((s + 1) + 2 (s + 1)) << 9` (`leaq`, `shlq $9`). -/
def slotRcx (ws j : Nat) : Sym :=
  .bin .add .W64 (.bin .add .W64 (.lit 40) (.var ws))
    (.bin .shl .W64 (.bin .add .W64 (.bin .add .W64 (.var j) (.lit 1))
      (.bin .mul .W64 (.bin .add .W64 (.var j) (.lit 1)) (.lit 2))) (.lit 9))

/-- Entry `n` of the `usize`s at `p`: `p + 8 n` (`(%r8,%r13,8)`, `(%r8,%r15,8)`). -/
def pushAt (p n : Nat) : Sym := .bin .add .W64 (.var p) (.bin .mul .W64 (.var n) (.lit 8))

/-- The groups' next entry: `101 + 8 (102 + 2 · 102)` (`(%rax,%rcx,8)`, RCX `3 len`). -/
def grpAt : Sym :=
  .bin .add .W64 (.var 101)
    (.bin .mul .W64 (.bin .add .W64 (.var 102) (.bin .mul .W64 (.var 102) (.lit 2))) (.lit 8))

/-! ## Table `0`: `committed_weights` -/

/-- Phase `a`'s registers: RBX the slots, RCX and R8 the bound check's, RDX into slot `64`
(region `9`), R12 the slot, R13 no weighted slot yet, R14 and R15 the weights' length and buffer. -/
def a0Regs : List (Reg64 × Sym) :=
  [(.rbx, shr6 (.var 62)), (.rcx, shr6 (add64 (.var 62))), (.rdx, .ptr 9 40),
    (.r8, add64 (.var 62)), (.r12, .var 64), (.r13, .lit 0), (.r14, .var 62), (.r15, .var 61)]

/-- **Table `0`, phase `a`, slot `64`** (`.LBB220_41`, `289`). -/
def c289 : Cut2 := scanCut 289 [(65, 1536)] a0Regs gvw0 (brn := [9]) (ros := [9])

/-- **Its inner loop**, past the bound test (`298`): RSI the offset `66` in the slot. -/
def c298 : Cut2 :=
  scanCut 298 [(65, 1536)] ((.rsi, .var 66) :: (.rbp, inc (.var 64)) :: a0Regs) gvw0
    (bnds := [(.var 66, 1489)]) (brn := [9]) (ros := [9]) (rt := 317)

/-- **After the first slot's `malloc(32)`** (`317`): RAX the block or null (ghost `69`). -/
def c317 : Cut2 :=
  scanCut 317 [] [(.rax, .var 69), (.rbx, shr6 (.var 62)), (.rbp, inc (.var 64)), (.r12, .var 64),
    (.r13, .lit 0), (.r14, .var 62), (.r15, .var 61)] gvw0

/-- **The block** (`319`, region `9`), not null: the first slot's push next. -/
def c319 : Cut2 :=
  scanCut 319 [(69, 32)] [(.rax, .ptr 9 0), (.rbx, shr6 (.var 62)), (.rbp, inc (.var 64)),
    (.r12, .var 64), (.r14, .var 62), (.r15, .var 61)] gvw0 (brn := [9]) (drt := [(9, 0, 32)])

/-- Phase `b`'s registers: R8 the `Vec`'s buffer (`103`), R9 and R10 the growth's constants, R12
the slot, R13 the count (`67`), R15 the weights from `40`. -/
def b0Regs : List (Reg64 × Sym) :=
  [(.rbx, shr6 (.var 62)), (.r8, .var 103), (.r9, r9c), (.r10, .lit 1), (.r12, .var 64),
    (.r13, .var 67), (.r14, .var 62), (.r15, add40 (.var 61))]

/-- Phase `b`'s words: the `Vec`'s capacity (code `0`) and buffer (`32`). -/
def b0W : List Write := gvw0 ++ [⟨0, 16, 8, .var 104⟩, ⟨0, 48, 8, .var 103⟩]

/-- **Table `0`, phase `b`, slot `64`** (`.LBB220_51`, `347`). -/
def c347 : Cut2 :=
  scanCut 347 [(65, 1536)] ((.rcx, .ptr 9 40) :: (.rbp, .var 64) :: b0Regs) b0W
    (brn := [9]) (ros := [9])

/-- **Its inner loop** past the bound test (`361`): RDX the offset `66`. -/
def c361 : Cut2 :=
  scanCut 361 [(65, 1536)] ((.rcx, .ptr 9 40) :: (.rdx, .var 66) :: (.rbp, inc (.var 64)) :: b0Regs)
    b0W (bnds := [(.var 66, 1489)]) (brn := [9]) (ros := [9]) (rt := 398)

/-- **A push of table `0`'s slot** at `i` (`337` without growth, `414` after it): entry `67` of
the buffer `103` (region `9`); the `Vec` also at code `16` and `24`. -/
def push0 (i : Nat) : Cut2 :=
  scanCut i [(75, 8)] ((.rbp, inc (.var 64)) :: b0Regs) (b0W ++ t0w)
    (als := [(pushAt 103 67, 9, 0)]) (brn := [9]) (drt := [(9, 0, 8)])

def c337 : Cut2 := push0 337
def c414 : Cut2 := push0 414

/-- **After `realloc`** (`398`): RAX the new buffer or null (`77`), the new capacity at code `24`
(`78`). -/
def c398 : Cut2 :=
  scanCut 398 [] [(.rax, .var 77), (.rbx, shr6 (.var 62)), (.rbp, inc (.var 64)), (.r12, .var 64),
    (.r13, .var 67), (.r14, .var 62), (.r15, add40 (.var 61))] (b0W ++ [⟨0, 40, 8, .var 78⟩])

/-! ## Table `1`: `block_weights` -/

/-- Table `1`'s phase `a` registers: RAX the dangling buffer `8`, RBP the weights' length, R13
table `0`'s count, R14 the slot, R15 none yet. -/
def a1Regs : List (Reg64 × Sym) :=
  [(.rax, .lit 8), (.rbx, shr6 (.var 55)), (.rcx, shr6 (add64 (.var 55))), (.rdx, .ptr 9 40),
    (.r8, add64 (.var 55)), (.rbp, .var 55), (.r13, .var 67), (.r14, .var 64), (.r15, .lit 0)]

/-- **Table `1`, phase `a`, slot `64`** (`.LBB220_70`, `457`). -/
def c457 : Cut2 := scanCut 457 [(65, 1536)] a1Regs (gvw0 ++ t0w) (ros := [9])

/-- **Its inner loop** (`466`): RSI the offset. -/
def c466 : Cut2 :=
  scanCut 466 [(65, 1536)] ((.rsi, .var 66) :: (.r12, inc (.var 64)) :: a1Regs) (gvw0 ++ t0w)
    (bnds := [(.var 66, 1489)]) (ros := [9]) (rt := 489)

/-- **After the first slot's `malloc(32)`** (`489`). -/
def c489 : Cut2 :=
  scanCut 489 [] [(.rax, .var 69), (.rbx, shr6 (.var 55)), (.rbp, .var 55), (.r12, inc (.var 64)),
    (.r13, .var 67), (.r14, .var 64)] (gvw0 ++ t0w)

/-- **The block** (`491`, region `9`). -/
def c491 : Cut2 :=
  scanCut 491 [(69, 32)] [(.rax, .ptr 9 0), (.rbx, shr6 (.var 55)), (.rbp, .var 55),
    (.r12, inc (.var 64)), (.r13, .var 67), (.r14, .var 64)] (gvw0 ++ t0w) (brn := [9])
    (drt := [(9, 0, 32)])

/-- Table `1`'s phase `b` registers: R8 the buffer (`105`), R10 the weights from `40`, R15 the
count (`70`). -/
def b1Regs : List (Reg64 × Sym) :=
  [(.rbx, shr6 (.var 55)), (.rbp, .var 55), (.r8, .var 105), (.r9, r9c),
    (.r10, add40 (.var 54)), (.r13, .var 67), (.r14, .var 64), (.r15, .var 70)]

/-- Table `1`'s phase `b` words: the capacity (code `0`) and the buffer (`32`). -/
def b1W : List Write := gvw0 ++ t0w ++ [⟨0, 16, 8, .var 106⟩, ⟨0, 48, 8, .var 105⟩]

/-- **Table `1`, phase `b`, slot `64`** (`.LBB220_81`, `507`). -/
def c507 : Cut2 :=
  scanCut 507 [(65, 1536)] ((.rcx, .ptr 9 40) :: (.r12, .var 64) :: b1Regs) b1W (ros := [9])

/-- **Its inner loop** (`523`): RDX the offset. -/
def c523 : Cut2 :=
  scanCut 523 [(65, 1536)] ((.rcx, .ptr 9 40) :: (.rdx, .var 66) :: (.r12, inc (.var 64)) :: b1Regs)
    b1W (bnds := [(.var 66, 1489)]) (ros := [9]) (rt := 564)

/-- **A push of table `1`'s slot** (`.LBB220_95`, `584`): entry `70` of the buffer `105` (region
`9`); RAX the buffer, the capacity also at code `40`. -/
def c584 : Cut2 :=
  scanCut 584 [(75, 8)] ((.rax, .var 105) :: (.r12, inc (.var 64)) :: b1Regs)
    (b1W ++ [⟨0, 56, 8, .var 106⟩]) (als := [(pushAt 105 70, 9, 0)]) (brn := [9])
    (drt := [(9, 0, 8)])

/-- **After `realloc`** (`564`): the new capacity at code `40` (`78`), R10's spill at `72`. -/
def c564 : Cut2 :=
  scanCut 564 [] [(.rax, .var 77), (.rbx, shr6 (.var 55)), (.rbp, .var 55), (.r12, inc (.var 64)),
    (.r13, .var 67), (.r14, .var 64), (.r15, .var 70)]
    (b1W ++ [⟨0, 56, 8, .var 78⟩, ⟨0, 88, 8, add40 (.var 54)⟩])

/-! ## The groups -/

/-- The groups' cuts' words. -/
def gW : List Write := sW ++ t0w ++ t1w ++ gvw

/-- **Table `0`'s groups' loop** (`.LBB220_106`, `616`): R13 the slots left (`71`), R14 where they
start (`72`), R15 table `1`'s count. -/
def c616 : Cut2 :=
  base 616 [(.rbx, .ptr 0 104), (.r13, .var 71), (.r14, .var 72), (.r15, .var 70)] gW 632

/-- **After `grow_one`** (`632`): RBP the group's size (`73`), R12 the length. -/
def c632 : Cut2 :=
  base 632 [(.rbx, .ptr 0 104), (.rbp, .var 73), (.r12, .var 102), (.r13, .var 71),
    (.r14, .var 72), (.r15, .var 70)] gW

/-- A group's push: the next entry (region `8`, ghost `74`). -/
def grpCut (i : Nat) (regs : List (Reg64 × Sym)) : Cut2 where
  i := i
  rs := rs0 ++ [(74, 24)]
  regs := (.rsp, .ptr 0 16) :: regs
  words := savedWords ++ gotWords0 ++ gW
  bounds := [alignFact 0 16]
  aliases := [(grpAt, 8, 0)]
  ro := entryC.ro
  dirty := [(0, 0, 2008), (3, 0, 288), (8, 0, 24)]
  born := [8]
  labels := entryC.labels

/-- **Table `0`'s group pushed** (`.LBB220_105`, `605`). -/
def c605 : Cut2 :=
  grpCut 605 [(.rbx, .ptr 0 104), (.rbp, .var 73), (.r12, .var 102), (.r13, .var 71),
    (.r14, .var 72), (.r15, .var 70)]

/-- **Table `1`'s groups' loop** (`.LBB220_115`, `684`): R13 where the slots left start, R15 how
many. -/
def c684 : Cut2 := base 684 [(.rbx, .ptr 0 104), (.r13, .var 72), (.r15, .var 71)] gW 699

/-- **After `grow_one`** (`699`). -/
def c699 : Cut2 :=
  base 699 [(.rbx, .ptr 0 104), (.rbp, .var 73), (.r13, .var 72), (.r14, .var 102),
    (.r15, .var 71)] gW

/-- **Table `1`'s group pushed** (`.LBB220_114`, `673`). -/
def c673 : Cut2 :=
  grpCut 673 [(.rbx, .ptr 0 104), (.rbp, .var 73), (.r13, .var 72), (.r14, .var 102),
    (.r15, .var 71)]

/-! ## The edges' ghosts

Each in the terms of the walk's source cut, from the leaf `S` where a value is the leaf's register. -/

/-- A slot region's base from the register into it, `40` bytes in (`leaq 40(%r15), %rdx`, `addq
$1536, %rdx`). -/
def slotSub (x : Sym) : Sym := .bin .sub .W64 x (.lit 40)

/-- `realloc`'s GOT slot's address. -/
def gotRe : Sym := .label (gotLabel "realloc")

/-- Phase `b`'s pointer into slot `s + 1` after a push, from R15 (`40 + w`): `(w + 40) +
((s + 1) + 2 (s + 1)) << 9`. -/
def slotRcxB (ws j : Nat) : Sym :=
  .bin .add .W64 (.bin .add .W64 (.var ws) (.lit 40))
    (.bin .shl .W64 (.bin .add .W64 (.bin .add .W64 (.var j) (.lit 1))
      (.bin .mul .W64 (.bin .add .W64 (.var j) (.lit 1)) (.lit 2))) (.lit 9))

/-- Into table `0`'s first slot from `c267`. -/
def σ289a (S : SState) : List (Nat × Sym) := [(64, .lit 0), (65, slotSub (regOf S .rdx)), (76, gotRe)]

/-- Into table `1`'s first slot from `c267`: table `0` empty. -/
def σ457a (S : SState) : List (Nat × Sym) :=
  [(64, .lit 0), (65, slotSub (regOf S .rdx)), (67, .lit 0), (76, gotRe), (103, .lit 8), (104, .lit 0)]

/-- Into table `1`'s first slot, table `0`'s count and `Vec` given. -/
def σ457b (S : SState) (n buf cap : Sym) : List (Nat × Sym) :=
  [(64, .lit 0), (65, slotSub (regOf S .rdx)), (67, n), (103, buf), (104, cap)]

/-- Into table `1`'s first slot, table `0`'s `Vec` kept. -/
def σ457c (S : SState) : List (Nat × Sym) := [(64, .lit 0), (65, slotSub (regOf S .rdx))]

/-- To the groups built, both tables empty. -/
def σ702a : List (Nat × Sym) :=
  [(100, .lit 0), (101, .lit 8), (102, .lit 0), (103, .lit 8), (104, .lit 0), (105, .lit 8),
    (106, .lit 0)]

/-- To the groups built, table `1` empty. -/
def σ702b : List (Nat × Sym) :=
  [(100, .lit 0), (101, .lit 8), (102, .lit 0), (105, .lit 8), (106, .lit 0)]

/-- To table `0`'s next slot in phase `a`: R12 the slot, `r` into it. -/
def σnext (S : SState) (r : Reg64) : List (Nat × Sym) :=
  [(64, regOf S .r12), (65, slotSub (regOf S r))]

/-- To table `1`'s next slot in phase `a`: R14 the slot. -/
def σnext1 (S : SState) : List (Nat × Sym) := [(64, regOf S .r14), (65, slotSub (regOf S .rdx))]

/-- To a table's next slot in phase `b`: R12 the slot, RCX into it. -/
def σslot0 (S : SState) : List (Nat × Sym) := [(64, regOf S .r12), (65, slotSub (regOf S .rcx))]

/-- The inner loop's next offset, in `r`. -/
def σj (S : SState) (r : Reg64) : List (Nat × Sym) := [(66, regOf S r)]

/-- To table `0`'s groups from the first slot's block (`c319`): one slot, capacity `4`. -/
def σ616a : List (Nat × Sym) :=
  [(67, .lit 1), (70, .lit 0), (71, .lit 1), (72, .ptr 9 0), (100, .lit 0), (101, .lit 8),
    (102, .lit 0), (103, .ptr 9 0), (104, .lit 4), (105, .lit 8), (106, .lit 0)]

/-- To table `0`'s groups, table `1` empty: R13 the count, R14 the buffer. -/
def σ616b (S : SState) : List (Nat × Sym) :=
  [(70, .lit 0), (71, regOf S .r13), (72, regOf S .r14), (100, .lit 0), (101, .lit 8),
    (102, .lit 0), (105, .lit 8), (106, .lit 0)]

/-- To table `0`'s groups from table `1`'s first slot's block (`c491`). -/
def σ616c (S : SState) : List (Nat × Sym) :=
  [(70, .lit 1), (71, regOf S .r13), (72, regOf S .r14), (100, .lit 0), (101, .lit 8),
    (102, .lit 0), (105, .ptr 9 0), (106, .lit 4)]

/-- To table `0`'s groups from table `1`'s phase `b`. -/
def σ616d (S : SState) : List (Nat × Sym) :=
  [(71, regOf S .r13), (72, regOf S .r14), (100, .lit 0), (101, .lit 8), (102, .lit 0)]

/-- To table `1`'s groups from its first slot's block (`c491`), table `0` empty. -/
def σ684a : List (Nat × Sym) :=
  [(70, .lit 1), (71, .lit 1), (72, .ptr 9 0), (100, .lit 0), (101, .lit 8), (102, .lit 0), (105, .ptr 9 0),
    (106, .lit 4)]

/-- To table `1`'s groups from its phase `b`, table `0` empty: R15 the count, R13 the buffer. -/
def σ684b (S : SState) : List (Nat × Sym) :=
  [(71, regOf S .r15), (72, regOf S .r13), (100, .lit 0), (101, .lit 8), (102, .lit 0)]

/-- A push of table `0`'s slot. -/
def σpush0 : List (Nat × Sym) := [(75, pushAt 103 67)]

/-- A push of table `1`'s slot. -/
def σpush1 : List (Nat × Sym) := [(75, pushAt 105 70)]

/-- `realloc`'s new capacity, RCX. -/
def σcap (S : SState) : List (Nat × Sym) := [(78, regOf S .rcx)]

/-- A push of table `0`'s slot after `realloc`. -/
def σ414 : List (Nat × Sym) := [(75, pushAt 77 67), (103, .var 77), (104, .var 78)]

/-- A push of table `1`'s slot after `realloc`. -/
def σ584 : List (Nat × Sym) := [(75, pushAt 77 70), (105, .var 77), (106, .var 78)]

/-- A group's push: the slots left in `r`, the size in RBP, the entry. -/
def σgrp (S : SState) (r : Reg64) : List (Nat × Sym) :=
  [(71, regOf S r), (73, regOf S .rbp), (74, grpAt)]

/-- `grow_one`'s call: the slots left in `r`, the size in RBP. -/
def σgrow (S : SState) (r : Reg64) : List (Nat × Sym) := [(71, regOf S r), (73, regOf S .rbp)]

/-- The scans' cuts, where their walks stop: with `401` and `572`, the `malloc` of a growth from
capacity `0`, which phase `b` never reaches. -/
def scanIs : List Nat :=
  [289, 298, 319, 337, 347, 361, 401, 414, 457, 466, 491, 507, 523, 572, 584, 605, 616, 673, 684,
    702]

end

end ProverX64V3Clmul.KeccakGkr.Prove
