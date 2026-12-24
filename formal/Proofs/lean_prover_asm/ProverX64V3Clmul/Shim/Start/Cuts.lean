module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverPinStart
public import ProverX64V3Clmul.Shim.Start.Statics

/-!
# `start`'s cuts: the frame, the regions, the ghosts and the phases' boundaries

`leanvm_prover_pin::start(res, input, output)` (`ProverX64V3Clmul.Prove.LeanvmProverPinStart.code`,
829 directives, `.Lfunc_begin19` of the pinned assembly; every `.LBB19_k` label is a directive, a
call at directive `i` returns to `i + 1`). Every walk of the function states its cuts over the layout
below; the boundary cuts between the phases are here, a phase's inner cuts in its own module.

**The frame** (region `0`, base ghost `17`): the six pushes and `subq $920`, then the return slot of
the calls: `fsz = 976` bytes below the return address, RSP `8` above the base past the prologue, so
the frame's offset of `X(%rsp)` is `X + 8` (`slot`).

**The regions** of every cut (`baseRs`):

| region | base ghost | bytes | what |
| --- | --- | --- | --- |
| 0 | 17 | 984 | the frame and the return address |
| 1 | 5 (RDI) | 296 | `res`, the `Result<Started, u32>` slot |
| 2 | 4 (RSI) | 192 | the input's 24 words (read-only) |
| 3 | 3 (RDX) | 32 | the output's struct (its words `2`, `3` written) |
| 4 | 18 | 8 | `free`'s GOT slot (read-only) |
| 5 | 19 | 32 | the empty hash table `HashMap::new` copies (read-only) |

A phase's own regions follow, from `6`.

**The ghosts**: `0` to `16` the entry's registers and return address, `17` the frame's base, `18`,
`19` the label regions' bases; `29` the status of a failure; from `30`, the function's values:

| ghost | value | frame slot or register |
| --- | --- | --- |
| 30, 31, 32 | the names' `Vec<&str>`: capacity, buffer, length | `96`, `104`, `112` (and `88`) |
| 33, 34, 35 | the instructions' `Vec<Op>`: capacity, buffer, length | `144`, `152`, `160` |
| 36, 37 | the stream records' pointer, their count | `120`, `128` |
| 38, 39 | the value counts' pointer, the count left | `176`, `312` |
| 40, 41 | the values' pointer, the count left | `168`, `320` |
| 42, 43 | the arm sizes' slice: pointer, count left | `384`, `392` (and R14 at `group`) |
| 44 … 47 | the hint map's table: control bytes, mask, growth left, items | `608` … `632` |
| 48, 49 | `RandomState`'s keys | `640`, `648` |
| 50, 51 | the hint records' count, their pointer | RBX, R12 at `group` |
| 52, 53, 54 | the witness's `Vec`: capacity, buffer, length | `240`, `248`, `256` |

Ghosts `60` to `99` are phases F and G's (`Shim/Start/Groups*`, `Streams*`), from `100` the
other phases'.

**The phases' boundary cuts** (directive, label):

- A to E (`Entry`, `Names`, `Ops`, `Pcs`, `Hash`): `entry` (0) to `group` or a failure;
- F and G: `group` (337, `.LBB19_81`) to `tail`, `errMap` or `errWit`;
- H: `tail` (543, `.LBB19_121`) to the return;
- the failures: `errWit` (645, `.LBB19_97`) drops the witness, then `errMap` (570, `.LBB19_69`)
  the hint map, `errOps` (574, `.LBB19_61`) frees the instructions' buffer, `errNames` (193,
  `.LBB19_50`) the names', then the status and the return.
-/

namespace ProverX64V3Clmul.Shim.Start

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-! ## The jump table -/

/-- `start`'s jump table, as a literal (`jumpTable code`'s pairs, rule 19): a hint to the walks,
which check each target. -/
def jt : List (Nat × Nat) :=
  [(13, 41), (19, 41), (26, 201), (28, 44), (35, 201), (39, 50), (40, 201), (43, 203), (49, 201),
    (52, 61), (59, 63), (60, 201), (67, 201), (69, 78), (76, 80), (77, 201), (84, 201), (87, 91),
    (90, 201), (95, 201), (97, 108), (105, 201), (107, 112), (116, 201), (119, 129), (126, 201),
    (128, 132), (136, 201), (138, 148), (146, 151), (147, 201), (155, 201), (161, 174), (169, 201),
    (173, 180), (184, 313), (192, 215), (195, 199), (222, 193), (230, 283), (234, 256), (255, 283),
    (264, 310), (278, 235), (282, 235), (285, 325), (290, 574), (293, 327), (299, 574), (301, 574),
    (308, 296), (309, 327), (312, 574), (322, 581), (324, 199), (336, 751), (339, 418), (352, 358),
    (356, 350), (360, 744), (368, 570), (380, 406), (393, 566), (405, 383), (416, 341), (421, 570),
    (429, 570), (437, 543), (447, 726), (459, 729), (463, 732), (472, 639), (481, 517), (488, 634),
    (495, 636), (516, 484), (542, 443), (547, 645), (554, 649), (558, 561), (565, 193), (576, 193),
    (580, 193), (594, 611), (610, 189), (618, 193), (624, 193), (630, 595), (633, 595), (641, 645),
    (648, 570), (665, 669), (671, 199), (696, 737), (725, 205), (728, 645), (731, 645), (735, 642),
    (736, 645), (743, 205), (760, 570), (761, 337), (769, 771), (773, 790), (776, 783), (780, 783),
    (787, 790), (793, 813), (796, 816), (798, 811), (801, 821), (804, 816), (809, 813), (818, 821),
    (823, 826)]

/-! ## The frame and the regions -/

/-- The frame: the six pushes, 920 bytes of locals and the calls' return slot. -/
abbrev fsz : Nat := 976

/-- The frame's offset of the local at `X(%rsp)`, past the prologue. -/
abbrev slot (X : Nat) : Nat := X + 8

/-- The C functions `start` calls through their GOT slots. -/
def gotSyms : List Label := ["free"]

/-- The label regions: `free`'s GOT slot, the empty table (literal labels: a label built by `++`
need not reduce in the kernel). -/
def labs : List (Label × Nat) := [("free@GOTPCREL", 8), (emptyTableLabel, 32)]

/-- The label regions' indices. -/
def labsIdx : List (Label × Nat) := [("free@GOTPCREL", 4), (emptyTableLabel, 5)]

/-- The empty table's words: the static group's address, then zeros (mask, growth, items). -/
def tableW : List Write :=
  [⟨5, 0, 8, .label emptyGroupLabel⟩, ⟨5, 8, 8, .lit 0⟩, ⟨5, 16, 8, .lit 0⟩, ⟨5, 24, 8, .lit 0⟩]

/-- The read-only regions: the input, the GOT slot, the empty table. -/
def roBase : List Nat := [2, 4, 5]

/-- **The entry**: the frame, `res` (RDI), the input (RSI), the output (RDX), the label regions;
`finish_grow` (the names' `Vec`) returns to directive `321`. -/
def entry : Cut2 :=
  Cut2.entry fsz [(Reg64.rdi.idx, 296), (Reg64.rsi.idx, 192), (Reg64.rdx.idx, 32)] labs
    (gotWords 3 gotSyms ++ tableW) 321 roBase

/-- The regions of every cut past the entry. -/
def baseRs : List (Nat × Nat) :=
  [(17, fsz + 8), (Reg64.rdi.idx, 296), (Reg64.rsi.idx, 192), (Reg64.rdx.idx, 32), (18, 8), (19, 32)]

/-- The pushed callee-saved registers and the return address. -/
def pushW : List Write :=
  [⟨0, 976, 8, .var 16⟩, ⟨0, 968, 8, .var Reg64.rbp.idx⟩, ⟨0, 960, 8, .var Reg64.r15.idx⟩,
    ⟨0, 952, 8, .var Reg64.r14.idx⟩, ⟨0, 944, 8, .var Reg64.r13.idx⟩, ⟨0, 936, 8, .var Reg64.r12.idx⟩,
    ⟨0, 928, 8, .var Reg64.rbx.idx⟩]

/-- The output's words `2`, `3` (`length`, `fault_pc`), zeroed at the entry. -/
def outW : List Write := [⟨3, 16, 8, .lit 0⟩, ⟨3, 24, 8, .lit 0⟩]

/-- A word of the frame: the local at `X(%rsp)` holding `v`. -/
def slotW (X : Nat) (v : Sym) : Write := ⟨0, slot X, 8, v⟩

/-- `res`, the input and the output, kept at `136(%rsp)`, `192(%rsp)` and `304(%rsp)`. -/
def argsW : List Write := [slotW 136 (.ptr 1 0), slotW 192 (.ptr 2 0), slotW 304 (.ptr 3 0)]

/-- The words of every cut past phase A: the pushes, the GOT slot, the empty table, the output's
zeroed words, the arguments. -/
def baseW : List Write := pushW ++ gotWords 3 gotSyms ++ tableW ++ outW ++ argsW

/-- What every cut past the entry may have written: the frame, `res`, the output's words. -/
def dirty0 : List (Nat × Nat × Nat) := [(0, 0, fsz), (1, 0, 296), (3, 16, 32)]

/-- A cut past phase A at directive `i`: the base regions and the cut's own `extra` (from region
`6`), the base words and `words`. -/
def mk (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (extra : List (Nat × Nat) := [])
    (aliases : List (Sym × Nat × Int) := []) (bounds : List (Sym × Nat) := []) (ro : List Nat := [])
    (born : List Nat := []) (ret : Nat := 0) : Cut2 where
  i := i
  ret := ret
  rs := baseRs ++ extra
  regs := (.rsp, .ptr 0 8) :: regs
  words := baseW ++ words
  aliases := aliases
  bounds := bounds
  dirty := dirty0
  born := born
  labels := labsIdx
  ro := roBase ++ ro

/-! ## The values' words -/

/-- The names' `Vec<&str>` (ghosts `30` to `32`), its length also at `88(%rsp)`. -/
def namesW : List Write :=
  [slotW 88 (.var 32), slotW 96 (.var 30), slotW 104 (.var 31), slotW 112 (.var 32)]

/-- The instructions' `Vec<Op>` (ghosts `33` to `35`). -/
def opsW : List Write := [slotW 144 (.var 33), slotW 152 (.var 34), slotW 160 (.var 35)]

/-- The stream records', value counts' and values' pointers and counts left (ghosts `36` to
`41`). -/
def streamsW : List Write :=
  [slotW 120 (.var 36), slotW 128 (.var 37), slotW 176 (.var 38), slotW 312 (.var 39),
    slotW 168 (.var 40), slotW 320 (.var 41)]

/-- The arm sizes' slice (ghosts `42`, `43`). -/
def armsW : List Write := [slotW 384 (.var 42), slotW 392 (.var 43)]

/-- The hint map: its table's four words and `RandomState`'s keys (ghosts `44` to `49`). -/
def mapW : List Write :=
  [slotW 608 (.var 44), slotW 616 (.var 45), slotW 624 (.var 46), slotW 632 (.var 47),
    slotW 640 (.var 48), slotW 648 (.var 49)]

/-- The witness's `Vec<(String, Vec<Vec<F192>>)>` (ghosts `52` to `54`). -/
def witW : List Write := [slotW 240 (.var 52), slotW 248 (.var 53), slotW 256 (.var 54)]

/-! ## The boundary cuts -/

/-- **Phase F's start** (`.LBB19_81`, directive `337`): RBX the hint records' count, R12 their
pointer, R14 the arm sizes' count; the names, the instructions, the streams' words, the arm sizes'
slice, the hint map reserved. -/
def group : Cut2 :=
  mk 337 [(.rbx, .var 50), (.r12, .var 51), (.r14, .var 43)]
    (namesW ++ opsW ++ streamsW ++ armsW ++ mapW)

/-- **Phase H's start** (`.LBB19_121`, directive `543`): the names, the instructions, the entries'
and values' counts left, the hint map, the witness; the hint map's drop (the frame `bad`) returns
to directive `557`. -/
def tail : Cut2 :=
  mk 543 [] (namesW ++ opsW ++ [slotW 312 (.var 39), slotW 320 (.var 41)] ++ mapW ++ witW)
    (ret := 557)

/-- **A failure with the hint map** (`.LBB19_69`, directive `570`): R15 the status (ghost `29`);
the names, the instructions, the hint map; its drop returns to directive `574`. -/
def errMap : Cut2 := mk 570 [(.r15, .var 29)] (namesW ++ opsW ++ mapW) (ret := 574)

/-- **A failure with the witness** (`.LBB19_97`, directive `645`): as `errMap`, and the witness;
its drop returns to directive `648`. -/
def errWit : Cut2 := mk 645 [(.r15, .var 29)] (namesW ++ opsW ++ mapW ++ witW) (ret := 648)

/-- **A failure with the instructions' buffer** (`.LBB19_61`, directive `574`): R15 the status;
the names' and the instructions' `Vec`s' capacities and buffers; `free` returns to directive `580`. -/
def errOps : Cut2 :=
  mk 574 [(.r15, .var 29)]
    [slotW 96 (.var 30), slotW 104 (.var 31), slotW 144 (.var 33), slotW 152 (.var 34)] (ret := 580)

/-- **A failure with the names' buffer** (`.LBB19_50`, directive `193`): R15 the status; the
names' `Vec`'s capacity and buffer; `free` returns to directive `199`. -/
def errNames : Cut2 := mk 193 [(.r15, .var 29)] [slotW 96 (.var 30), slotW 104 (.var 31)] (ret := 199)

end

end ProverX64V3Clmul.Shim.Start
