module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Cut2
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessBlockLanesInto

/-!
# `block_lanes_into`'s body: its cuts

The cut proof of `witness::block_lanes_into` (`WitnessBlockLanesInto.code`) runs on these cuts
(`Cut2`), each a template at a directive. The regions:

- `0`, the entry frame (ghost `17`, 56 bytes): the five pushed callee-saved registers, the pushed
  RBP and the return address;
- `1`, the result (ghost `5`, RDI at the entry, 24 bytes), which the epilogue writes;
- `2`, the slot (ghost `3`, RDX at the entry, 24 bytes, read only): its tag word, `0` for `None` and
  `1` for `Some`, its base and its stride; the cuts take `t`, whether there is a slot;
- `3`, `4`, `5`, the GOT slots of `malloc`, `calloc` and `free` (ghosts `18`, `19`, `20`);
- `6`, from directive `10` on, the frame (ghost `21`, 1256 bytes): the 1248 bytes from the
  32-aligned RSP and the 8 bytes below them, where a call pushes its return address; frame offset `o`
  of the code is region offset `o + 8`.

The other ghosts: `22` the buffer (`malloc`'s block), `23` the state, `24` `u` (the two
`calloc`s); `25` and `26` the quotient and remainder of `24` by `depth`; `27` the buffer's length in
words; `28` and `29` the slot's base and stride words; `39` the round; `40`, `41` the round's quotient
and remainder by `depth`; `42` to `45` the addresses of the round's copy into the slot (`w460`).

The frame's words (offsets from the aligned RSP): `0` `depth`, `8` the state, `16` `u`, `24` the
buffer, `32` and `48` the slot's base and stride, `40` the buffer's length, `56` the last round
(`24 - depth`, or `24` with a slot), `64` the slot's tag, `72` the result, `104`, `112`, `128` and `160`
the slot's round, `120` the state plus `32`.
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The jump table of `code`, written out (`jumpTable code`): each direct jump's index with the
index of its target's first label. A walk takes it as a hint and checks each target. -/
def jt : List (Nat × Nat) := [
  (11, 675), (16, 26), (24, 32), (25, 39), (31, 39), (38, 689), (51, 678), (59, 683),
  (101, 106), (108, 127), (110, 103), (112, 642), (114, 640), (125, 103), (130, 135), (137, 157),
  (139, 132), (141, 647), (143, 645), (155, 132), (160, 177), (179, 188), (181, 174), (183, 655),
  (185, 162), (186, 653), (191, 208), (210, 217), (212, 205), (214, 193), (215, 650), (364, 353),
  (368, 80), (371, 75), (381, 421), (410, 400), (430, 618), (450, 460), (459, 618), (467, 511),
  (499, 489), (557, 546), (562, 517), (564, 662), (570, 590), (576, 568), (578, 669), (588, 568),
  (594, 602), (599, 608), (600, 452), (607, 452), (610, 452), (617, 452), (644, 655), (649, 655),
  (652, 655), (661, 687), (668, 687), (674, 687), (682, 687), (697, 714), (701, 717), (703, 705),
  (708, 711), (719, 722)]

/-- The GOT slots the body calls through. -/
def syms : List Label := ["malloc", "calloc", "free"]

/-- The failed allocations' calls of `handle_error`: `malloc`'s, the state's and `u`'s. -/
def stopSites : List Nat := [692, 681, 686]

/-- The cuts the walks stop at: the cuts below, the call of the division by zero's panic (`677`),
the failed allocations' calls (`stopSites`). -/
def cuts : List Nat :=
  [10, 19, 26, 36, 39, 49, 56, 62, 372, 382, 420, 429, 452, 460, 590, 605, 617, 618, 624, 626, 677, 692, 681, 686]

/-- The slot's tag word: `0` for `None`, `1` for `Some`. -/
def tagS : Bool → Sym
  | false => .lit 0
  | true => .lit 1

/-- The entry: the pushes' 48 bytes and the return address (region 0), the result (region 1, RDI),
the slot (region 2, RDX, read only, its tag word by `t`, its base and stride as loads, which the edge to `c10`
names), the GOT slots. -/
def entry (t : Bool) : Cut2 :=
  Cut2.entry 48 [(5, 24), (3, 24)] (gotLabs syms) (gotWords 2 syms ++
    [⟨2, 0, 8, tagS t⟩, ⟨2, 8, 8, .load 2 8 8⟩, ⟨2, 16, 8, .load 2 16 8⟩]) 0
    (2 :: gotRo 2 syms.length)

/-- The pushed registers and the return address, in the entry frame. -/
def savedWords : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 0, 8, .var 1⟩, ⟨0, 8, 8, .var 12⟩, ⟨0, 16, 8, .var 13⟩,
    ⟨0, 24, 8, .var 14⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 40, 8, .var 7⟩]

/-- The GOT slots' words and the slot's: its tag, its base (ghost `28`) and its stride (ghost `29`). -/
def fixedWords (t : Bool) : List Write :=
  [⟨3, 0, 8, .label "malloc"⟩, ⟨4, 0, 8, .label "calloc"⟩, ⟨5, 0, 8, .label "free"⟩,
    ⟨2, 0, 8, tagS t⟩, ⟨2, 8, 8, .var 28⟩, ⟨2, 16, 8, .var 29⟩]

/-- The GOT slots' labels. -/
def labs : List (Label × Nat) :=
  [("malloc@GOTPCREL", 3), ("calloc@GOTPCREL", 4), ("free@GOTPCREL", 5)]

/-- The regions from directive `10` on. -/
def rs : List (Nat × Nat) := [(17, 56), (5, 24), (3, 24), (18, 8), (19, 8), (20, 8), (21, 1256)]

/-- The frame is 32-aligned at its offset `8`. -/
def frameAlign : Sym × Nat := alignFactAt 6 8 32

/-- A frame word: offset `o` of the code, region offset `o + 8`. -/
def fw (o : Nat) (v : Sym) : Write := ⟨6, o + 8, 8, v⟩

/-- The common fields of the cuts from directive `10` on. -/
def base (t : Bool) (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) : Cut2 where
  i := i
  rs := rs
  regs := [(.rsp, .ptr 6 8), (.rbp, .ptr 0 40)] ++ regs
  words := savedWords ++ fixedWords t ++ words
  bounds := [frameAlign]
  dirty := [(0, 0, 48), (6, 0, 1256)]
  labels := labs
  ro := [2, 3, 4, 5]
  ret := ret

/-- After the frame's alignment (directive `10`): RSI `depth`, RDI the result, RDX the slot. -/
def c10 (t : Bool) : Cut2 :=
  { base t 10 [(.rdi, .ptr 1 0), (.rsi, .var 4), (.rdx, .ptr 2 0)] [] with dirty := [(0, 0, 48)] }

/-- The edge to `c10`: the frame from the aligned RSP. -/
def σ10 : List (Nat × Sym) :=
  [(21, .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 1256)),
    (28, .load 2 8 8), (29, .load 2 16 8)]

/-- The words from directive `19` on: the result. -/
def w19 : List Write := [fw 72 (.ptr 1 0)]

/-- **Before the division of `24` by `depth`** (directive `19`). -/
def c19 (t : Bool) : Cut2 :=
  base t 19 [(.rax, .lit 24), (.rdx, .lit 0), (.r12, .var 4), (.r15, .ptr 2 0)] w19 36

/-- The edge to `malloc`'s return: the quotient, as the code truncates it to 32 bits. -/
def σ36 : List (Nat × Sym) := [(25, .un .trunc .W32 (.var 25))]

/-- After `malloc` (directive `36`): RAX the buffer, R12 `depth`, R14 the quotient, R15 the slot. -/
def c36 (t : Bool) : Cut2 :=
  base t 36 [(.rax, .var 22), (.r12, .var 4), (.r14, .var 25), (.r15, .ptr 2 0)] w19

/-- The buffer allocated (directive `39`, `.LBB207_5`). -/
def c39 (t : Bool) : Cut2 :=
  base t 39 [(.r12, .var 4), (.r14, .var 25), (.r15, .ptr 2 0)] (w19 ++ [fw 24 (.var 22)]) 49

/-- The words from directive `49` on: the buffer, the slot's tag, base and stride. -/
def w49 (t : Bool) : List Write :=
  w19 ++ [fw 24 (.var 22), fw 64 (tagS t), fw 32 (.var 28), fw 48 (.var 29)]

/-- After the first `calloc` (directive `49`): RAX the state. -/
def c49 (t : Bool) : Cut2 := base t 49 [(.rax, .var 23), (.r12, .var 4), (.r14, .var 25)] (w49 t) 56

/-- After the second `calloc` (directive `56`): RAX `u`, RBX the state. -/
def c56 (t : Bool) : Cut2 := base t 56 [(.rax, .var 24), (.rbx, .var 23), (.r14, .var 25)] (w49 t ++ [fw 0 (.var 4)])

/-- The words from the slice on. -/
def w62 (t : Bool) : List Write :=
  w49 t ++ [fw 0 (.var 4), fw 8 (.var 23), fw 16 (.var 24), fw 40 (.var 27)]

/-- The edge to the slice: the buffer's length. -/
def σ62 : List (Nat × Sym) := [(27, .bin .mul .W64 (.var 25) (.lit 12800))]

/-- **Before the slice** (directive `62`): RBX the state. -/
def c62 (t : Bool) : Cut2 := base t 62 [(.rbx, .var 23)] (w62 t)

/-- **After the slice** (directive `372`). -/
def c372 (t : Bool) : Cut2 := base t 372 [] (w62 t) 429

/-- The last round: `24 - depth` without a slot, `24` with one. -/
def lastS : Bool → Sym
  | false => .bin .sub .W64 (.lit 24) (.var 4)
  | true => .lit 24

/-- The words from the first `lanes` call on: the last round. -/
def w429 (t : Bool) : List Write := w62 t ++ [fw 56 (lastS t)]

/-- Before the copy into the slot's round `0` (directive `382`, `Some` only). -/
def c382 (t : Bool) : Cut2 := base t 382 [] (w429 t)

/-- After the copy (directive `420`, `Some` only). -/
def c420 (t : Bool) : Cut2 := base t 420 [] (w429 t) 429

/-- After the first `lanes` call (directive `429`): R13 the state, RBX `depth`. -/
def c429 (t : Bool) : Cut2 := base t 429 [(.rbx, .var 4), (.r13, .var 23)] (w429 t)

/-- The words of the rounds: the state plus `32`; for the slot's round `D` of the round, `D + 63`
(ghost `42`) and `u - D` (ghost `43`), and what the latch adds to them, `8 · stride` (ghost `44`) and
`-8 · stride` (ghost `45`). -/
def w460 (t : Bool) : List Write :=
  w429 t ++ [fw 120 (.bin .add .W64 (.lit 32) (.var 23)), fw 128 (.var 42), fw 160 (.var 43),
    fw 112 (.var 44), fw 104 (.var 45)]

/-- **A round's start** (directive `460`): R12 the round, R13 the state, RBX `depth`, R15 `u` plus
`32`. -/
def c460 (t : Bool) : Cut2 :=
  base t 460 [(.rbx, .var 4), (.r12, .var 39), (.r13, .var 23),
    (.r15, .bin .add .W64 (.var 24) (.lit 32))] (w460 t)

/-- **A round's end** (directive `590`): R14 the round, R12 the next. -/
def c590 (t : Bool) : Cut2 :=
  base t 590 [(.rbx, .var 4), (.r12, .bin .add .W64 (.var 39) (.lit 1)), (.r13, .var 23),
    (.r14, .var 39), (.r15, .bin .add .W64 (.var 24) (.lit 32))] (w460 t) 617

/-- After a round's `lanes` call (directive `617`). -/
def c617 (t : Bool) : Cut2 :=
  base t 617 [(.rbx, .var 4), (.r12, .bin .add .W64 (.var 39) (.lit 1)), (.r13, .var 23),
    (.r14, .var 39), (.r15, .bin .add .W64 (.var 24) (.lit 32))] (w460 t)

/-- **The loop's latch** (directive `452`). -/
def c452 (t : Bool) : Cut2 :=
  base t 452 [(.rbx, .var 4), (.r12, .bin .add .W64 (.var 39) (.lit 1)), (.r13, .var 23),
    (.r14, .var 39), (.r15, .bin .add .W64 (.var 24) (.lit 32))] (w460 t)

/-- **The frees** (directive `618`): R13 the state. -/
def c618 (t : Bool) : Cut2 := base t 618 [(.r13, .var 23)] (w429 t) 624

/-- After the first `free` (directive `624`): RBX `free`. -/
def c624 (t : Bool) : Cut2 := base t 624 [(.rbx, .label "free"), (.r13, .var 23)] (w429 t) 626

/-- After the second `free` (directive `626`). -/
def c626 (t : Bool) : Cut2 := base t 626 [] (w429 t)

/-- Eight times the slot's stride: a round's bytes. -/
def strideS : Sym := .bin .mul .W64 (.var 29) (.lit 8)

/-- The slot's round `1`. -/
def round1S : Sym := .bin .add .W64 (.var 28) strideS

/-- The edge into the round loop: round `1`. -/
def σ460 : List (Nat × Sym) :=
  [(39, .lit 1), (42, .bin .add .W64 (.lit 63) round1S), (43, .bin .sub .W64 (.var 24) round1S),
    (44, strideS), (45, .un .neg .W64 strideS)]

/-- The edge to the next round. -/
def σNext : List (Nat × Sym) :=
  [(39, .bin .add .W64 (.var 39) (.lit 1)), (42, .bin .add .W64 (.var 44) (.var 42)),
    (43, .bin .add .W64 (.var 45) (.var 43))]

end

end ProverAsm.Witness.X64.BlockLanes.Into
