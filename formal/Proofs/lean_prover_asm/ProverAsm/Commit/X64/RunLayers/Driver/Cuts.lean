module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64RunLayers
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64RunLayers

/-!
# `run_layers`' driver: its cuts

`AdditiveNttF64::run_layers` (`AdditiveNttF64RunLayers.code`) copies `src` into the buffer when no layer
runs, then sweeps layer by layer: one closure call per block of the sweep's first layer (`s0` radix 8,
`s1` radix 4, `s2` a lone layer), over every block or over the blocks of the live rows.

The regions:

- `0`, the frame (ghost `17`, 232 bytes): the 224 bytes below the return address, RSP at its offset `8`
  (frame offset `o` is region offset `o + 8`; a call pushes its return address at offset `0`), the six
  pushes and the return address;
- `1`, `memcpy`'s GOT slot (label, ghost `18`);
- `2`, the stack arguments (ghost `19`, 48 bytes above the return address, read-only): `num_ntts`,
  `first_layer`, `outer_log`, `sub_idx`, the live rows' address and length;
- `3`, in a live loop: the live row the loop reads (ghost `40`, 8 bytes, read-only).
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers

set_option Elab.async false

@[expose] public section

/-- The label regions: `memcpy`'s GOT slot. -/
def labs : List (Label × Nat) := [(gotLabel "memcpy", 8)]

def labR : List (Label × Nat) := [(gotLabel "memcpy", 1)]

def gotW : List Write := [⟨1, 0, 8, .label "memcpy"⟩]

/-- The entry: the frame, `memcpy`'s GOT slot; `memcpy` returns to `.LBB633_3` (27). -/
abbrev entry : Cut2 := Cut2.entry 224 [] labs gotW 27 [1]

/-- The pushes: RBP, R15, R14, R13, R12, RBX and the return address. -/
def pushW : List Write :=
  [⟨0, 224, 8, .var 16⟩, ⟨0, 216, 8, .var 7⟩, ⟨0, 208, 8, .var 15⟩, ⟨0, 200, 8, .var 14⟩,
    ⟨0, 192, 8, .var 13⟩, ⟨0, 184, 8, .var 12⟩, ⟨0, 176, 8, .var 1⟩]

def rs2 : List (Nat × Nat) := [(17, 232), (18, 8), (19, 48)]

/-- The stack arguments' words, each at the return address plus `8 (j + 1)`: region `2`'s. -/
def argAl : List (Sym × Nat × Int) :=
  [(.ptr 0 232, 2, 0), (.ptr 0 240, 2, 8), (.ptr 0 248, 2, 16), (.ptr 0 256, 2, 24), (.ptr 0 264, 2, 32),
    (.ptr 0 272, 2, 40)]

/-- After the prologue: the arguments in their registers, the stack arguments (region `2`). -/
def c8 : Cut2 where
  i := 8
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.rdi, .var 5), (.rsi, .var 4), (.rdx, .var 3), (.rcx, .var 2),
    (.r8, .var 8), (.r9, .var 9)]
  words := pushW ++ gotW
  dirty := [(0, 0, 224)]
  labels := labR
  ro := [1, 2]
  aliases := argAl
  ret := 27

/-- The frame words from `.LBB633_3` on: the buffer (`24(%rsp)`), `self` (`32(%rsp)`), the source's
length (`128(%rsp)`). -/
def fixW : List Write := pushW ++ gotW ++ [⟨0, 32, 8, .var 4⟩, ⟨0, 40, 8, .var 5⟩, ⟨0, 136, 8, .var 8⟩]

/-- `.LBB633_3`: `first_layer` (ghost `20`) in RBP, `N` in R14, the buffer's length in RBX, the source
at `120(%rsp)`. -/
def c27 : Cut2 where
  i := 27
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 3), (.r14, .var 9), (.rbp, .var 20)]
  words := fixW ++ [⟨0, 128, 8, .var 2⟩]
  dirty := [(0, 0, 224)]
  labels := labR
  ro := [1, 2]
  aliases := argAl

/-- The layers' loop head (`.LBB633_5`): `layer` (ghost `20`) in RBP and at `8(%rsp)`, the source or
`0` (ghost `21`) at `120(%rsp)`, the buffer's length at `152(%rsp)` and in RBX, R13 the closures'
captures (`48(%rsp)`). -/
def c44 : Cut2 where
  i := 44
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 3), (.r14, .var 9), (.rbp, .var 20), (.r13, .ptr 0 56)]
  words := fixW ++ [⟨0, 128, 8, .var 21⟩, ⟨0, 16, 8, .var 20⟩, ⟨0, 160, 8, .var 3⟩]
  dirty := [(0, 0, 224)]
  labels := labR
  ro := [1, 2]
  aliases := argAl

/-! ## A sweep

From `.LBB633_5` to the sweep's loop the code computes, in ghosts: `num_blocks` (`22`, R12 and
`160(%rsp)`), the slab's rows `block_size >> radix` (`23`, `16(%rsp)`), `block_elems` (`24`, `40(%rsp)`),
the shift `log_d - layer` (`25`, EBP), and lays out the closure's captures at `48(%rsp)` (R13). -/

/-- The frame words of a sweep, the captures `caps` (region offsets 56 to 120) aside. -/
def swW : List Write :=
  fixW ++ [⟨0, 128, 8, .var 21⟩, ⟨0, 16, 8, .var 20⟩, ⟨0, 160, 8, .var 3⟩, ⟨0, 24, 8, .var 23⟩,
    ⟨0, 48, 8, .var 24⟩, ⟨0, 144, 8, .ptr 0 256⟩, ⟨0, 152, 8, .ptr 0 168⟩, ⟨0, 168, 8, .var 22⟩]

/-- The radix-8 closure's captures: `self`, `&layer`, `&global`, `&block_elems`, the buffer, its
length, `&src`, `&eighth`, `&num_ntts`. -/
def capsO : List Write :=
  [⟨0, 56, 8, .var 5⟩, ⟨0, 64, 8, .ptr 0 16⟩, ⟨0, 72, 8, .ptr 0 144⟩, ⟨0, 80, 8, .ptr 0 48⟩,
    ⟨0, 88, 8, .var 4⟩, ⟨0, 96, 8, .var 3⟩, ⟨0, 104, 8, .ptr 0 128⟩, ⟨0, 112, 8, .ptr 0 24⟩,
    ⟨0, 120, 8, .ptr 0 232⟩]

/-- The radix-4 closure's: `&global`, `self`, `&layer`, `&block_elems`, the buffer, its length, `&src`,
`&quarter`, `&num_ntts`. -/
def capsQ : List Write :=
  [⟨0, 56, 8, .ptr 0 144⟩, ⟨0, 64, 8, .var 5⟩, ⟨0, 72, 8, .ptr 0 16⟩, ⟨0, 80, 8, .ptr 0 48⟩,
    ⟨0, 88, 8, .var 4⟩, ⟨0, 96, 8, .var 3⟩, ⟨0, 104, 8, .ptr 0 128⟩, ⟨0, 112, 8, .ptr 0 24⟩,
    ⟨0, 120, 8, .ptr 0 232⟩]

/-- The lone-layer closure's: `self`, `&layer`, `&global`, `&block_elems`, `&src`, the buffer, its
length, `&half`, `&num_ntts`. -/
def capsL : List Write :=
  [⟨0, 56, 8, .var 5⟩, ⟨0, 64, 8, .ptr 0 16⟩, ⟨0, 72, 8, .ptr 0 144⟩, ⟨0, 80, 8, .ptr 0 48⟩,
    ⟨0, 88, 8, .ptr 0 128⟩, ⟨0, 96, 8, .var 4⟩, ⟨0, 104, 8, .var 3⟩, ⟨0, 112, 8, .ptr 0 24⟩,
    ⟨0, 120, 8, .ptr 0 232⟩]

/-- The registers every sweep cut has: RSP, R13 the captures, R14 `N`, RBP the shift. -/
def swR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r13, .ptr 0 56), (.r14, .var 9), (.rbp, .var 25)]

/-- A sweep cut at `i`: the captures `caps`, the registers `rs` besides `swR`. -/
def swCut (i : Nat) (caps : List Write) (rs : List (Reg64 × Sym)) (ret : Nat := 0) : Cut2 where
  i := i
  rs := rs2
  regs := swR ++ rs
  words := swW ++ caps
  dirty := [(0, 0, 224)]
  labels := labR
  ro := [1, 2]
  aliases := argAl
  ret := ret

/-- A live loop's cut with the row it reads, region `3` (ghost `32`) at `a`. -/
def lvCut (i : Nat) (caps : List Write) (rs : List (Reg64 × Sym)) (a : Sym) (ret : Nat) : Cut2 where
  i := i
  rs := rs2 ++ [(32, 8)]
  regs := swR ++ rs
  words := swW ++ caps
  dirty := [(0, 0, 224)]
  labels := labR
  ro := [1, 2, 3]
  aliases := argAl ++ [(a, 3, 0)]
  ret := ret

/-- The `j`-th row a live loop reads: `ptr + 8 j`. -/
def rowAt (p j : Sym) : Sym := .bin .add .W64 p (.bin .mul .W64 j (.lit 8))

/-! ### Every block: the head (block `j`, ghost `26`, in RSI) and the call's return (`j + 1` in RBX) -/

def c250 : Cut2 := swCut 250 capsO [(.rsi, .var 26), (.r12, .var 22)] 254
def c254 : Cut2 := swCut 254 capsO [(.rbx, .var 26), (.r12, .var 22)]
def c261 : Cut2 := swCut 261 capsQ [(.rsi, .var 26), (.r12, .var 22)] 265
def c265 : Cut2 := swCut 265 capsQ [(.rbx, .var 26), (.r12, .var 22)]
def c275 : Cut2 := swCut 275 capsL [(.rsi, .var 26), (.r12, .var 22)] 279
def c279 : Cut2 := swCut 279 capsL [(.rbx, .var 26), (.r12, .var 22)]

/-! ### The live rows' blocks: the next run's first row (ghost `27`, the address) and the rows left
(`28`); within a run its length so far (`29`), the last row read (`30`), the run's first (`31`); after the
call, the next run's address, the rows left before the run and the run's length. -/

/-- Radix 8: R15 the address, RBX the rows left, R12 the run's length. -/
def c117 : Cut2 := lvCut 117 capsO [(.r15, .var 27), (.rbx, .var 28)] (.var 27) 115
def c124 : Cut2 :=
  lvCut 124 capsO [(.r15, .var 27), (.rbx, .var 28), (.r12, .var 29), (.rcx, .var 30), (.rax, .var 31)]
    (rowAt (.var 27) (.var 29)) 115
def c115 : Cut2 := swCut 115 capsO [(.r15, .var 27), (.rbx, .var 28), (.r12, .var 29)]

/-- Radix 4: R12 the address, R15 the rows left, RBX the run's length. -/
def c173 : Cut2 := lvCut 173 capsQ [(.r12, .var 27), (.r15, .var 28)] (.var 27) 171
def c180 : Cut2 :=
  lvCut 180 capsQ [(.r12, .var 27), (.r15, .var 28), (.rbx, .var 29), (.rcx, .var 30), (.rax, .var 31)]
    (rowAt (.var 27) (.var 29)) 171
def c171 : Cut2 := swCut 171 capsQ [(.r12, .var 27), (.r15, .var 28), (.rbx, .var 29)]

/-- A lone layer: R15 the address, R12 the rows left, RBX the run's length. -/
def c229 : Cut2 := lvCut 229 capsL [(.r15, .var 27), (.r12, .var 28)] (.var 27) 227
def c236 : Cut2 :=
  lvCut 236 capsL [(.r15, .var 27), (.r12, .var 28), (.rbx, .var 29), (.rcx, .var 30), (.rax, .var 31)]
    (rowAt (.var 27) (.var 29)) 227
def c227 : Cut2 := swCut 227 capsL [(.r15, .var 27), (.r12, .var 28), (.rbx, .var 29)]

/-- The panic blocks' labels: `panic_fmt` (`.LBB633_49`, 295) and `len_mismatch_fail`
(`.LBB633_48`, 300). -/
def panics : List Nat := [295, 300]

/-- The code's jumps (`jumpTable code`, literal). -/
def jt : List (Nat × Nat) :=
  [(20, 27), (22, 300), (30, 286), (33, 44), (43, 286), (77, 135), (79, 191), (100, 247), (102, 35), (105, 117),
    (109, 295), (116, 35), (121, 110), (129, 107), (132, 124), (134, 110), (156, 258), (158, 268), (161, 173),
    (165, 295), (172, 268), (177, 166), (185, 163), (188, 180), (190, 166), (212, 272), (214, 282), (217, 229),
    (221, 295), (228, 282), (233, 222), (241, 219), (244, 236), (246, 222), (256, 250), (257, 35), (267, 261),
    (271, 38), (281, 275), (285, 38)]

/-- The cuts the walks stop at. -/
def cuts : List Nat :=
  [8, 27, 44, 115, 117, 124, 171, 173, 180, 227, 229, 236, 250, 254, 261, 265, 275, 279] ++ panics

/-! ## The edges' ghosts -/

/-- The shift `log_d - layer` (EBP), as the code computes it. -/
def shS : Sym := .bin .and .W32 (.un .trunc .W32 (.bin .sub .W64 (.var 9) (.var 20))) (.lit 63)

/-- `num_blocks = 1 << (layer - outer_log)`. -/
def nbS : Sym := .bin .shl .W64 (.lit 1) (.bin .sub .W32 (.un .trunc .W32 (.var 20)) (.load 2 16 8))

/-- `block_elems = num_ntts << (log_d - layer)`. -/
def beS : Sym := .bin .shl .W64 (.load 2 0 8) shS

/-- The slab's rows, `block_size >> k`. -/
def chS (k : Nat) : Sym := .bin .shr .W64 (.bin .shl .W64 (.lit 1) shS) (.lit k)

/-- From `.LBB633_5` to a sweep of radix `2^k`: its ghosts. -/
def σSw (k : Nat) : List (Nat × Sym) := [(22, nbS), (23, chS k), (24, beS), (25, shS)]

/-- To every block's loop: block `0` first. -/
def σAll (k : Nat) : List (Nat × Sym) := σSw k ++ [(26, .lit 0)]

/-- To the live rows' loop: the live rows' address and length, the first row's region. -/
def σLive (k : Nat) : List (Nat × Sym) :=
  σSw k ++ [(27, .load 2 32 8), (28, .load 2 40 8), (32, .load 2 32 8)]

/-- Back to `.LBB633_5`, `r` layers on (the code adds `r` before `layer` for radix 4 and 8, after for a
lone layer), the source cleared. -/
def σNext (r : Nat) : List (Nat × Sym) :=
  [(20, if r = 1 then .bin .add .W64 (.var 20) (.lit 1) else .bin .add .W64 (.lit r) (.var 20)), (21, .lit 0)]

end

end ProverAsm.Commit.X64.RunLayers.Driver
