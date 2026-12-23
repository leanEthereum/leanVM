module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Div
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderAbsorb

/-!
# `MerkleBuilder::absorb`'s cuts

`absorb` (`ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code`) divides the rows' bytes by the row's
(`.LMerkleBuilderAbsorb_4`), checks the block's shape against the cut (`_8`), claims the block
(`Progress::claim`: the flags initialized through `OnceLock::initialize` the first time, `_13`, then the
block's flag swapped to `1` by `xchgb`), and hashes it: an uncut tree hashes the rows into the tree's level
`0` (`LeafHasher::hash`) and completes them; a cut tree hashes each chunk of `min(n, 256)` rows into a stack
scratch (`_30`), climbs it to the cut (`_36`, `hash_many_from_state_uninit` per level), copies the tops into
the tree (`_38`, `memcpy` through its GOT slot) and completes the tops. Each run ends with the tail of
`complete` and the epilogue (`_34`).

The frame (region 0) is the six pushes, the 16472 bytes below them (four probed pages and 88 bytes) and the
callee's return slot: 16528 bytes below the return address, RSP 8 above the frame's base after the
prologue. A local at `k(%rsp)` is at offset `8 + k` of region 0. Region 1 is the builder's 328 bytes at RDI
(ghost 5), region 2 `memcpy`'s GOT slot (ghost 18). `absorb` only reads the builder; `OnceLock::initialize`, its
callee at `c8`, writes the builder's `OnceLock` (bytes `288` to `312`), so the builder is writable up to `c8` and
read-only from `cO` and `c13` on.

The divisions (`div`, which the executor does not follow) stop a walk (`stuck`); the walk goes on from the
state `step_div` leaves (`afterDiv 40 41`), RAX and RDX the ghosts `40` and `41`.

- `entry` (0);
- `c4` (35): RBP the rows' count `n` (ghost 20), RCX their bytes (21), R8 the row's bytes (22);
- `c8` (61): and R10 the chunk `min(n, 256)` (23);
- `cO` (295), after `OnceLock::initialize`, and `c13` (83): the claim, the blocks' count (24), `log2 n` (25);
- `cX` (96): the swap of the block's flag, a region of a byte (3, ghost 29) at the flags' buffer (26) plus
  the block's index (27);
- `cXs` (97): right after the swap, the boundary after the claim's atomic access: RCX the old flag merged
  into CL (ghost 48), the flag's region dropped;
- `cS` (100): the flag swapped, found clear;
- `cU` (136): after the uncut tree's `LeafHasher::hash`;
- `c28` (156): after the cut tree's division of the rows' bytes by the chunk's (31);
- `cH` (215), `cL` (224), `cI` (232), `cK` (246), `cM` (208): the chunks' loop (`Loop`);
- `cC` (266): after `complete`, the epilogue.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame: the six pushes, 16472 bytes and the callee's return slot. -/
abbrev fsz : Nat := 16528

/-- The entry: the frame, the builder (RDI, 328 bytes), `memcpy`'s GOT slot. -/
def entry : Cut2 := Cut2.entryGot fsz [(5, 328)] ["memcpy"]

/-- The pushed callee-saved registers and the return address. -/
def pushW : List Write :=
  [⟨0, 16528, 8, .var 16⟩, ⟨0, 16520, 8, .var 7⟩, ⟨0, 16512, 8, .var 15⟩, ⟨0, 16504, 8, .var 14⟩,
    ⟨0, 16496, 8, .var 13⟩, ⟨0, 16488, 8, .var 12⟩, ⟨0, 16480, 8, .var 1⟩]

/-- `memcpy`'s GOT slot (region 2) and its word. -/
def gotW : List Write := [⟨2, 0, 8, .label "memcpy"⟩]

/-- The regions of the cuts before the claim: the frame, the builder, `memcpy`'s slot. -/
def rs3 : List (Nat × Nat) := [(17, fsz + 8), (5, 328), (18, 8)]

/-- The callee-saved registers the prologue keeps. -/
def keptRegs : List (Reg64 × Sym) :=
  [(.rbx, .var 1), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)]

/-- After the rows' count. -/
def c4 : Cut2 where
  i := 35
  rs := rs3
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rsi, .var 4), (.rcx, .var 21), (.r8, .var 22),
    (.r9, .var 3), (.rbp, .var 20)] ++ keptRegs
  words := pushW ++ gotW
  dirty := [(0, 0, fsz)]
  labels := [(gotLabel "memcpy", 2)]
  ro := [2]

/-- The locals of the claim: the chunk at `40(%rsp)`, `first_leaf` at `8(%rsp)`, the blocks' count at
`16(%rsp)`. -/
def claimW : List Write := [⟨0, 48, 8, .var 23⟩, ⟨0, 16, 8, .var 4⟩, ⟨0, 24, 8, .var 24⟩]

/-- The registers of the claim: the builder (R15), the blocks' count (RBX, ghost 24), `log2 n` (R14, 25),
the rows (R13), their bytes (R12), `n` (RBP). -/
def claimRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r15, .ptr 1 0), (.rbx, .var 24), (.r14, .var 25), (.r13, .var 3), (.r12, .var 21),
    (.rbp, .var 20)]

/-- After the shape checks' divisions: and the chunk; `OnceLock::initialize` returns to 295. -/
def c8 : Cut2 where
  i := 61
  rs := rs3
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rsi, .var 4), (.rcx, .var 21), (.r8, .var 22),
    (.r9, .var 3), (.rbp, .var 20), (.r10, .var 23)] ++ keptRegs
  words := pushW ++ gotW
  dirty := [(0, 0, fsz)]
  labels := [(gotLabel "memcpy", 2)]
  ro := [2]
  ret := 295

/-- The dirty ranges from the claim on: the frame and the builder's `OnceLock` (bytes `288` to `312`), which
`OnceLock::initialize` writes the first time. -/
def dirtyO : List (Nat × Nat × Nat) := [(0, 0, fsz), (1, 288, 312)]

/-- After `OnceLock::initialize`. -/
def cO : Cut2 where
  i := 295
  rs := rs3
  regs := claimRegs
  words := pushW ++ gotW ++ claimW
  dirty := dirtyO
  labels := [(gotLabel "memcpy", 2)]
  ro := [1, 2]

/-- The claim, the flags initialized. -/
def c13 : Cut2 := { cO with i := 83 }

/-- The swap of the block's flag (region 3, ghost 29, at RAX + RDI: the flags' buffer, ghost 26, and the
block's index, 27); CL `1` (ghost 28). The flag is born: a byte of the builder's flags' buffer, outer memory,
or of the one `OnceLock::initialize` allocated. -/
def cX : Cut2 where
  i := 96
  rs := rs3 ++ [(29, 1)]
  born := [3]
  regs := [(.rsp, .ptr 0 8), (.r9, .ptr 1 0), (.rax, .var 26), (.rdi, .var 27), (.rcx, .var 28),
    (.r8, .var 4), (.rbx, .var 24), (.r14, .var 25), (.r13, .var 3), (.r12, .var 21), (.rbp, .var 20)]
  words := pushW ++ gotW ++ claimW ++ [⟨0, 32, 8, .ptr 1 0⟩]
  dirty := dirtyO
  labels := [(gotLabel "memcpy", 2)]
  ro := [1, 2]
  aliases := [(.bin .add .W64 (.var 26) (.var 27), 3, 0)]
  ret := 136

/-- Right after the swap of the block's flag: RCX the old flag merged into CL (ghost 48), the rest as at `cX`
but the flag's region, which it drops. -/
def cXs : Cut2 where
  i := 97
  rs := rs3
  regs := [(.rsp, .ptr 0 8), (.r9, .ptr 1 0), (.rax, .var 26), (.rdi, .var 27), (.rcx, .var 48),
    (.r8, .var 4), (.rbx, .var 24), (.r14, .var 25), (.r13, .var 3), (.r12, .var 21), (.rbp, .var 20)]
  words := pushW ++ gotW ++ claimW ++ [⟨0, 32, 8, .ptr 1 0⟩]
  dirty := dirtyO
  labels := [(gotLabel "memcpy", 2)]
  ro := [1, 2]
  ret := 136

/-- The block's flag swapped and found clear: the builder (R9), `first_leaf` (R8), the rows (R13) and
their bytes (R12), `n` (RBP), the chunk (R15); an uncut tree's `LeafHasher::hash` returns to 136. -/
def cS : Cut2 where
  i := 100
  rs := rs3
  regs := [(.rsp, .ptr 0 8), (.r9, .ptr 1 0), (.r8, .var 4), (.r13, .var 3), (.r12, .var 21), (.rbp, .var 20),
    (.r15, .var 23), (.rbx, .var 24), (.r14, .var 25)]
  words := pushW ++ gotW ++ claimW ++ [⟨0, 32, 8, .ptr 1 0⟩]
  dirty := dirtyO
  labels := [(gotLabel "memcpy", 2)]
  ro := [1, 2]
  ret := 136

/-- After the uncut tree's `LeafHasher::hash`: the builder (RBX), `first_leaf` (R14), `n` (RBP);
`complete` returns to 266. -/
def cU : Cut2 where
  i := 136
  rs := rs3
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 4), (.rbp, .var 20)]
  words := pushW ++ gotW
  dirty := dirtyO
  labels := [(gotLabel "memcpy", 2)]
  ro := [1, 2]
  ret := 266

/-- After the cut tree's division: the cut (RSI, ghost 32; RDI its low six bits, 30), the remainder (RDX,
41), the chunk's bytes (R13, 31) and the chunk (R15); `complete` returns to 266. -/
def c28 : Cut2 where
  i := 156
  rs := rs3
  regs := [(.rsp, .ptr 0 8), (.r9, .ptr 1 0), (.rsi, .var 32), (.rdi, .var 30), (.rdx, .var 41),
    (.r13, .var 31), (.r15, .var 23), (.r14, .var 3), (.r12, .var 21), (.r8, .var 4), (.rbp, .var 20)]
  words := pushW ++ gotW ++ claimW ++ [⟨0, 32, 8, .ptr 1 0⟩]
  dirty := dirtyO
  labels := [(gotLabel "memcpy", 2)]
  ro := [1, 2]
  ret := 266

/-- The locals of the chunks' loop: the bytes left at `56(%rsp)` (ghost 35), the tops at `64(%rsp)` (36),
the chunk's digests' bytes at `72(%rsp)` (37), the chunk's rows' bytes at `80(%rsp)`. -/
def loopW : List Write :=
  pushW ++ gotW ++ claimW ++
    [⟨0, 32, 8, .ptr 1 0⟩, ⟨0, 64, 8, .var 35⟩, ⟨0, 72, 8, .var 36⟩, ⟨0, 80, 8, .var 37⟩, ⟨0, 88, 8, .var 31⟩]

/-- The chunks' loop head: the chunk's index (RBX, ghost 33), its rows (R14, 34), the scratch's first half
(R12), `ZERO_STATE` (RBP); `LeafHasher::hash` returns to 224. -/
def cH : Cut2 where
  i := 215
  rs := rs3
  regs := [(.rsp, .ptr 0 8), (.r9, .ptr 1 0), (.rbx, .var 33), (.r14, .var 34), (.r13, .var 31),
    (.r12, .ptr 0 96), (.r15, .var 23), (.rbp, .label ".Lanon.8452a034753561ef8dfe2924a1481160.226")]
  words := loopW
  dirty := dirtyO
  labels := [(gotLabel "memcpy", 2)]
  ro := [1, 2]
  ret := 224

/-- After a chunk's `LeafHasher::hash`: the builder (RBX), the chunk's index at `48(%rsp)`; an uncut tree's
`memcpy` (which a cut tree's chunk never reaches) returns to 208. -/
def cL : Cut2 where
  i := 224
  rs := rs3
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 34), (.r12, .ptr 0 96), (.r15, .var 23),
    (.rbp, .label ".Lanon.8452a034753561ef8dfe2924a1481160.226")]
  words := loopW ++ [⟨0, 56, 8, .var 33⟩]
  dirty := dirtyO
  labels := [(gotLabel "memcpy", 2)]
  ro := [1, 2]
  ret := 208

/-- The climb's loop head: the level's nodes (RAX, ghost 38) and the next level's (R14, 39), the nodes'
count (R12, 42), the levels left (RBX, 43); `hash_many_from_state_uninit` returns to 246. -/
def cI : Cut2 where
  i := 232
  rs := rs3
  regs := [(.rsp, .ptr 0 8), (.rax, .var 38), (.r14, .var 39), (.r12, .var 42), (.rbx, .var 43),
    (.rbp, .label ".Lanon.8452a034753561ef8dfe2924a1481160.226")]
  words := loopW ++ [⟨0, 56, 8, .var 33⟩, ⟨0, 40, 8, .var 34⟩]
  dirty := dirtyO
  labels := [(gotLabel "memcpy", 2)]
  ro := [1, 2]
  ret := 246

/-- After a level's `hash_many_from_state_uninit`: the level written (R15) and the one read (R14), the
written level's count (R12) and bytes (R13), the levels left (RBX). -/
def cK : Cut2 where
  i := 246
  rs := rs3
  regs := [(.rsp, .ptr 0 8), (.r15, .var 39), (.r14, .var 38), (.r12, .var 42), (.r13, .var 44),
    (.rbx, .var 43), (.rbp, .label ".Lanon.8452a034753561ef8dfe2924a1481160.226")]
  words := loopW ++ [⟨0, 56, 8, .var 33⟩, ⟨0, 40, 8, .var 34⟩]
  dirty := dirtyO
  labels := [(gotLabel "memcpy", 2)]
  ro := [1, 2]
  ret := 208

/-- After a chunk's `memcpy` of its tops: the builder (R15), the tops' bytes (R13), the bytes left (R14),
the next chunk's index (RBX); `complete` returns to 266. -/
def cM : Cut2 where
  i := 208
  rs := rs3
  regs := [(.rsp, .ptr 0 8), (.r15, .ptr 1 0), (.r13, .var 31), (.r14, .var 45), (.rbx, .var 46),
    (.rbp, .label ".Lanon.8452a034753561ef8dfe2924a1481160.226")]
  words := loopW ++ [⟨0, 56, 8, .var 33⟩, ⟨0, 40, 8, .var 47⟩]
  dirty := dirtyO
  labels := [(gotLabel "memcpy", 2)]
  ro := [1, 2]
  ret := 266

/-- After `complete`: the epilogue. -/
def cC : Cut2 where
  i := 266
  rs := rs3
  regs := [(.rsp, .ptr 0 8)]
  words := pushW ++ gotW
  dirty := dirtyO
  labels := [(gotLabel "memcpy", 2)]
  ro := [1, 2]

/-- The panic blocks' starts (`.L_23`, `.L_41`, `.L_40`, `.L_42`, `.L_43`, `.L_45`, `.L_7`, `.L_46`, `.L_39`,
`.L_44`), each walked on its own (`panic_walk`). -/
def panics : List Nat := [147, 274, 279, 286, 296, 303, 308, 313, 318, 321]

/-- The cuts' directives and the panic blocks'. -/
def cuts : List Nat := [35, 61, 83, 96, 97, 100, 136, 156, 208, 215, 224, 232, 246, 266, 295] ++ panics

/-- A walk's writes: the frame below the return address. -/
def limF : List (Nat × Nat × Nat) := [(0, 0, fsz)]


end

end ProverAsm.Commit.X64.Absorb
