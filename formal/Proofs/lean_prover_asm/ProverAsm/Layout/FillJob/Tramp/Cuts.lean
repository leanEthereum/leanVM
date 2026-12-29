module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Witness.X64.Lanes.Tpl

/-!
# The fills' trampolines (`Arith`, `SET`, `DEREF`, `JUMP`): their cuts

The four `FillCtx::runs` trampolines whose frame is not realigned are one code up to their frame's offsets, their
column count, the directives' indices and three registers (`JUMP` keeps the task in RAX, `32 t` in R14 and the
windows' array in RBX across the block). `Offs` is what differs. The cuts (`Cut2`), the edges' substitutions and the
checks of the walks' leaves are functions of it, so that one proof serves the four: each trampoline's module runs its
walks and checks their leaves by the kernel (`WalksOk`).

The regions, common to every cut from a task's head on:

- `0`, the frame (ghost `17`, `fsz + 8` bytes): from 8 below RSP (the slot a call pushes its return address to)
  to the entry's return address; the code's frame offset `o` is region offset `o + 8`;
- `1`, the environment's 40 bytes (ghost `5`, RDI at the entry);
- `2`, `memcpy`'s GOT slot (ghost `18`);
- `3`, `4`, the height's and the rows' count's words (ghosts `20`, `22`);
- `5`, the padding block, `256` bytes a column (ghost `21`);
- `6`, the windows' array, 16 bytes a column (ghost `24`);
- `7`, in the column loop, the column's entry of the windows' array (ghost `36`).

The other ghosts: `23` the closure; `25` the task, `26` the claim's stop; `27` to `31` the task's frame words `32 t`,
`-32 t`, `256 t + 63`, `-256 t`, `256 t`; `32` the height, `33` the block's row count `L`, `34` the trace rows'
count; `35` the column, `37` its source in the buffer plus `32`; `38`, `39` `8 L` (two slots); `40` the window, `41`
the column's destination, `42` its head's length, `43` the rest's; `44` the column's source. The streaming loop's
template (`tLoop`): `70` its destination, `71` the offset, `72` its source plus `32`, `61` the bound.
-/

namespace ProverAsm.Contract.Layout.FillTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Witness.X64.Lanes (Tpl)

@[expose] public section

/-- **What differs between the four trampolines**: the frame (`fsz` the entry RSP's offset in region `0`: the frame,
the 48 bytes of pushes and the 8 below the frame), the column count, the frame's slots (offsets from RSP after the
prologue), the directives (indices into `code`, 0-based) and the registers. -/
structure Offs where
  fsz : Nat
  nCols : Nat
  /-- The claim's stop, the environment's five words. -/
  stop : Nat
  hp : Nat
  pad : Nat
  np : Nat
  clo : Nat
  wo : Nat
  /-- The task's words: `32 t`, `-32 t`, `256 t + 63`, `-256 t`, `256 t`. -/
  s32 : Nat
  n32 : Nat
  p63 : Nat
  n256 : Nat
  p256 : Nat
  /-- The task, the height then `8 L`, `L` then `8 L`, `32 t` after the padding's copy, the column's source. -/
  t : Nat
  h : Nat
  L : Nat
  b32 : Nat
  src : Nat
  /-- The block's buffer. -/
  buf : Nat
  /-- The directives: a task's head, the padding's copy's return, the block's piece (its start and end), a column's
  head, the head's copy's return, the streaming loop, the tail, the tail's copy's return, the epilogue. -/
  i47 : Nat
  i63 : Nat
  hd : Nat
  tl : Nat
  i761 : Nat
  i786 : Nat
  i802 : Nat
  i745 : Nat
  i755 : Nat
  i814 : Nat
  /-- The task's register at a task's head (RSI; `JUMP` RAX), `32 t`'s after the padding's copy (RBX; `JUMP` R14),
  the windows' array's at a column's head (RCX; `JUMP` RBX), the trace rows' count's at the piece (RAX, RDX; `JUMP`
  RCX, RDX). -/
  rT : Reg64
  r32 : Reg64
  rWo : Reg64
  rRows : List Reg64
  /-- `JUMP`: RBX holds the windows' array from the entry through the block. -/
  woRbx : Bool
  /-- Frame words the entry writes and the piece reads (`JUMP`'s reduction constant), and the offsets of region `0`
  that the entry's aligned stores need 16-aligned. -/
  extra : List (Nat × Nat)
  entryAl : List Nat

variable (O : Offs)

/-- A frame word at the code's frame offset `o`. -/
def fw (o : Nat) (v : Sym) : Write := ⟨0, o + 8, 8, v⟩

/-- The return address and the six pushed registers, at the top of the frame. -/
def savedWords : List Write :=
  [⟨0, O.fsz, 8, .var 16⟩, ⟨0, O.fsz - 48, 8, .var 1⟩, ⟨0, O.fsz - 40, 8, .var 12⟩, ⟨0, O.fsz - 32, 8, .var 13⟩,
    ⟨0, O.fsz - 24, 8, .var 14⟩, ⟨0, O.fsz - 16, 8, .var 15⟩, ⟨0, O.fsz - 8, 8, .var 7⟩]

/-- `memcpy`'s GOT slot's word and label. -/
def gotW : Write := ⟨2, 0, 8, .label "memcpy"⟩
def labs : List (Label × Nat) := [("memcpy@GOTPCREL", 2)]

/-- The regions from a task's head on. -/
def rsT : List (Nat × Nat) :=
  [(17, O.fsz + 8), (5, 40), (18, 8), (20, 8), (22, 8), (21, 256 * O.nCols), (24, 16 * O.nCols)]

/-- The column loop's regions: and the column's entry of the windows' array. -/
def rsC : List (Nat × Nat) := rsT O ++ [(36, 16)]

/-- The environment's words in the frame, the claim's stop, the extra words. -/
def envWords : List Write :=
  [fw O.stop (.var 26), fw O.hp (.var 20), fw O.pad (.var 21), fw O.np (.var 22), fw O.clo (.var 23),
    fw O.wo (.var 24)] ++ O.extra.map fun e ↦ fw e.1 (.lit e.2)

/-- The environment's pointers, the bases of their regions. -/
def envAliases : List (Sym × Nat × Int) := [(.var 20, 3, 0), (.var 22, 4, 0), (.var 21, 5, 0), (.var 24, 6, 0)]

/-- The task's frame words. -/
def taskWords : List Write :=
  [fw O.s32 (.var 27), fw O.n32 (.var 28), fw O.p63 (.var 29), fw O.n256 (.var 30), fw O.p256 (.var 31)]

/-- `32 t`. -/
def t32 : Sym := .bin .shl .W64 (.var 25) (.lit 5)

/-- RBX, the windows' array, for `JUMP`. -/
def woRegs : List (Reg64 × Sym) := if O.woRbx then [(.rbx, .var 24)] else []

/-- The read-only regions. -/
def roT : List Nat := [1, 2, 3, 4, 5, 6]
def roC : List Nat := [1, 2, 3, 4, 5, 6, 7]

/-- The common fields of the cuts from a task's head on. -/
def base (i : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0)
    (al : List (Sym × Nat × Int) := []) (ro : List Nat := roT) : Cut2 where
  i := i
  rs := rs
  regs := (.rsp, .ptr 0 8) :: regs
  words := savedWords O ++ [gotW] ++ envWords O ++ taskWords O ++ words
  aliases := envAliases ++ al
  dirty := [(0, 0, O.fsz)]
  labels := labs
  ro := ro
  ret := ret

/-- The entry: the frame (RSP at `fsz`), the environment (RDI), `memcpy`'s GOT slot. -/
abbrev entry : Cut2 :=
  Cut2.entry O.fsz [(5, 40)] (gotLabs ["memcpy"]) (gotWords 1 ["memcpy"]) 0 (1 :: gotRo 1 1)
    (O.entryAl.map fun o ↦ alignFactAt 0 o 16)

/-- **A task's head**: the task in `rT`. -/
def c47 : Cut2 := base O O.i47 (rsT O) ((O.rT, .var 25) :: woRegs O) [] O.i63

/-- The frame's words of the task from the padding's copy on. -/
def blockWords : List Write := [fw O.t (.var 25), fw O.h (.var 32), fw O.L (.var 33)]

/-- After the padding's copy: `32 t` in `r32`. -/
def c63 : Cut2 := base O O.i63 (rsT O) ((O.r32, t32) :: woRegs O) (blockWords O)

/-- **The block's piece's start**: the trace rows' count in `rRows`, `32 t` in `r32` and the frame. -/
def c67 : Cut2 :=
  base O O.hd (rsT O) ((O.r32, t32) :: (O.rRows.map fun r ↦ (r, .var 34)) ++ woRegs O)
    (blockWords O ++ [fw O.b32 t32])

/-- **The block's piece's end**: the frame's live slots. -/
def c730 : Cut2 := base O O.tl (rsT O) (woRegs O) (blockWords O ++ [fw O.b32 t32])

/-- The column's entry of the windows' array: ghost `36`, and both ways the code adds it. -/
def colAliases : List (Sym × Nat × Int) :=
  [(.var 36, 7, 0), (.bin .add .W64 (.var 24) (.bin .shl .W64 (.var 35) (.lit 4)), 7, 0),
    (.bin .add .W64 (.bin .shl .W64 (.var 35) (.lit 4)) (.var 24), 7, 0)]

/-- The frame's words in the column loop: the next task, `8 L` twice, `32 t`. -/
def colWords : List Write :=
  [fw O.t (.bin .add .W64 (.var 25) (.lit 1)), fw O.h (.var 38), fw O.L (.var 39), fw O.b32 t32]

/-- The registers of the column loop: the column, its source plus `32`. -/
def colRegs : List (Reg64 × Sym) := [(.r15, .var 35), (.r14, .var 37)]

/-- **A column's head**: the windows' array in `rWo`. -/
def c761 : Cut2 := base O O.i761 (rsC O) (colRegs ++ [(O.rWo, .var 24)]) (colWords O) O.i786 colAliases roC

/-- The column's copy's registers: the window, the destination, the head's and the rest's lengths. -/
def copyRegs : List (Reg64 × Sym) := colRegs ++ [(.rbx, .var 40), (.r13, .var 41), (.r12, .var 42), (.rbp, .var 43)]

/-- The frame's words of the column's copy: and its source. -/
def copyWords : List Write := colWords O ++ [fw O.src (.var 44)]

/-- **After the head's copy.** -/
def c786 : Cut2 := base O O.i786 (rsC O) copyRegs (copyWords O) 0 colAliases roC

/-- The streaming loop's bound: the rest's length rounded down to `64`. -/
def m64 : Nat := 18446744073709551552
def bndS : Sym := .bin .and .W64 (.var 43) (.lit m64)

/-- **The tail**: the bound in RAX. -/
def c745 : Cut2 :=
  base O O.i745 (rsC O) (colRegs ++ [(.r13, .var 41), (.r12, .var 42), (.rbp, .var 43), (.rax, bndS)])
    (copyWords O) O.i755 colAliases roC

/-- **After the tail's copy.** -/
def c755 : Cut2 := base O O.i755 (rsC O) colRegs (colWords O) 0 colAliases roC

/-- **The epilogue**: the saved registers and `memcpy`'s GOT slot. -/
def c814 : Cut2 where
  i := O.i814
  rs := rsT O
  regs := [(.rsp, .ptr 0 8)]
  words := savedWords O ++ [gotW]
  dirty := [(0, 0, O.fsz)]
  labels := labs
  ro := roT

/-- The walks' cuts. -/
def cuts : List Nat := [O.i47, O.hd, O.i745, O.i761, O.i802, O.i814]

/-! ## The edges -/

/-- The frame's writes. -/
def limF : List (Nat × Nat × Nat) := [(0, 0, O.fsz)]

/-- The writes from a block's piece on: below the buffer. -/
def limB : List (Nat × Nat × Nat) := [(0, 0, O.buf + 8)]

/-- The entry's condition: `start ≥ stop`. -/
def cE : SBool := .not (.cmp .ult .W64 (.var 4) (.var 3))

/-- The edge from the entry to the first task: the environment's words, the task's frame words. -/
def σE : List (Nat × Sym) :=
  [(20, .load 1 0 8), (21, .load 1 8 8), (22, .load 1 16 8), (23, .load 1 24 8), (24, .load 1 32 8), (25, .var 4),
    (26, .var 3), (27, .bin .shl .W64 (.var 4) (.lit 5)), (28, .un .neg .W64 (.bin .shl .W64 (.var 4) (.lit 5))),
    (29, .bin .add .W64 (.lit 63) (.bin .shl .W64 (.var 4) (.lit 8))),
    (30, .un .neg .W64 (.bin .shl .W64 (.var 4) (.lit 8))), (31, .bin .shl .W64 (.var 4) (.lit 8))]

/-- `height - 32 t`. -/
def remS : Sym := .bin .sub .W64 (.load 3 0 8) t32

/-- The edge from the padding's copy: the height, the block's row count. -/
def σ63 : List (Nat × Sym) :=
  [(32, .load 3 0 8), (33, .ite (.not (.cmp .ult .W64 remS (.lit 32))) (.lit 32) remS)]

/-- The edge to the piece: the trace rows' count. -/
def σ67 : List (Nat × Sym) := [(34, .load 4 0 8)]

/-- `height - 32 t`, from the frame words. -/
def remS' : Sym := .bin .add .W64 (.var 28) (.var 32)

/-- The edge from the piece to the first column. -/
def σC0 : List (Nat × Sym) :=
  [(35, .lit 0), (36, .var 24), (37, .ptr 0 (O.buf + 40)),
    (38, .bin .shl .W32 (.ite (.not (.cmp .ult .W64 remS' (.lit 32))) (.lit 32) remS') (.lit 3)),
    (39, .bin .shl .W64 (.var 33) (.lit 3))]

/-- The column loop's conditions: the task the claim's last, the column the last, the window empty. -/
def cT : SBool := .cmp .eq .W64 (.bin .add .W64 (.var 25) (.lit 1)) (.var 26)
def cC : SBool := .cmp .eq .W64 (.bin .add .W64 (.var 35) (.lit 1)) (.lit O.nCols)
def cW : SBool := .cmp .eq .W8 (.load 7 0 1) (.lit 0)

/-- The edge to the next task. -/
def σN : List (Nat × Sym) :=
  [(25, .bin .add .W64 (.var 25) (.lit 1)), (27, .bin .add .W64 (.lit 32) (.var 27)),
    (28, .bin .add .W64 (.lit 18446744073709551584) (.var 28)), (29, .bin .add .W64 (.lit 256) (.var 29)),
    (30, .bin .add .W64 (.lit 18446744073709551360) (.var 30)), (31, .bin .add .W64 (.lit 256) (.var 31))]

/-- The edge to the next column. -/
def σC : List (Nat × Sym) :=
  [(35, .bin .add .W64 (.var 35) (.lit 1)),
    (36, .bin .add .W64 (.var 24) (.bin .shl .W64 (.bin .add .W64 (.var 35) (.lit 1)) (.lit 4))),
    (37, .bin .add .W64 (.lit 256) (.var 37))]

/-- The column's destination, the head's end rounded up to `64`, the head's length, the rest's. -/
def dstS : Sym := .bin .add .W64 (.load 7 8 8) (.bin .mul .W64 t32 (.lit 8))
def alS : Sym := .bin .and .W64 (.bin .add .W64 (.lit 63) dstS) (.lit m64)
def headS : Sym := .ite (.cmp .ult .W64 (.var 39) (.bin .sub .W64 alS dstS)) (.var 39) (.bin .sub .W64 alS dstS)
def restS : Sym := .bin .sub .W64 (.var 39) headS
def srcS : Sym := .bin .add .W64 (.lit O.buf) (.bin .add .W64 (.ptr 0 8) (.bin .shl .W64 (.var 35) (.lit 8)))

/-- The edge to the head's copy's return. -/
def σH : List (Nat × Sym) := [(40, .load 7 8 8), (41, dstS), (42, headS), (43, restS), (44, srcS O)]


/-- The streaming loop's condition at its entry: no 64 bytes left. -/
def cB : SBool := .cmp .eq .W64 bndS (.lit 0)

/-- The streaming loop's entry: its offset in the rest, its destination and its source plus `32`. -/
def offS : Sym :=
  .ite (.cmp .ult .W64 (.var 38) (.bin .sub .W64 (.bin .add .W64 (.var 30)
    (.bin .and .W64 (.bin .add .W64 (.var 29) (.var 40)) (.lit m64))) (.var 40))) (.var 38)
    (.bin .sub .W64 (.bin .add .W64 (.var 30) (.bin .and .W64 (.bin .add .W64 (.var 29) (.var 40)) (.lit m64)))
      (.var 40))
def loopDst : Sym := .bin .add .W64 offS (.bin .add .W64 (.var 31) (.var 40))
def loopSrc : Sym := .bin .add .W64 (.var 37) offS

/-- The tail's `memcpy`: its destination, source and length. -/
def tailOff : Sym := .bin .or .W64 bndS (.var 42)

/-- The padding's copy writes the buffer, in the frame. -/
def climP : List (Nat × Nat × Nat) := [(0, O.buf + 8, O.buf + 8 + 256 * O.nCols)]

/-! ## The streaming loop -/

/-- The loop's destination at its offset, `A + c` (ghosts `70`, `71`). -/
def ntDst : Sym := .bin .add .W64 (.var 70) (.var 71)

/-- **The streaming loop's head**: the destination's and the source's 64 bytes (`A + c`, and `Sv + c`, RCX `Sv + 32`
ghost `72`), RBX `A`, RDX `c`, RAX the bound (ghost `61`); the destination 32-aligned. -/
def tLoop : Tpl where
  sizes := [64, 64]
  ro := [1]
  regs := [(.rbx, .var 70), (.rdx, .var 71), (.rcx, .var 72), (.rax, .var 61)]
  bounds := [alignFact 0 32]
  aliases := [(ntDst, 0, 0), (.bin .add .W64 (.lit 32) ntDst, 0, 32), (.bin .add .W64 ntDst (.lit 32), 0, 32),
    (.bin .add .W64 (.var 72) (.var 71), 1, 32)]

/-- The loop's condition: back while the next offset is below the bound. -/
def cL : SBool := .cmp .ult .W64 (.bin .add .W64 (.lit 64) (.var 71)) (.var 61)

/-! ## The walks' checks -/

/-- The padding's copy's call: the buffer, the padding block, the bytes; the edge to its return. -/
def chk47 (S : SState) : Bool :=
  S.reg .rdi == some (.ptr 0 (O.buf + 8)) && S.reg .rsi == some (.var 21) &&
    S.reg .rdx == some (.lit (256 * O.nCols)) && S.reg .rsp == some (.ptr 0 0) &&
    callOk2 (σ63) [] [] (c47 O) (c63 O) 7 S (limF O) (climP O) []

/-- The head's copy's call: the destination, the source, the head's length; the edge to its return. -/
def chk761 (S : SState) : Bool :=
  S.reg .rdi == some dstS && S.reg .rsi == some (srcS O) && S.reg .rdx == some headS &&
    S.reg .rsp == some (.ptr 0 0) && callOk2 (σH O) [] [] (c761 O) (c786 O) 8 S (limB O) [] []

/-- The streaming loop's entry: its destination, source and offset, the bound; nothing written, the other
registers kept. -/
def chk802 (S : SState) : Bool :=
  S.reg .rbx == some loopDst && S.reg .rcx == some loopSrc && S.reg .rdx == some (.lit 0) &&
    S.reg .rax == some bndS && S.mem.isEmpty &&
    [Reg64.rsp, .rbp, .r12, .r13, .r14, .r15].all fun r ↦ S.reg r == (c786 O).S.reg r

/-- The tail's call: the destination, the source, the length; the edge to its return. -/
def chk745 (S : SState) : Bool :=
  S.reg .rdi == some (.bin .add .W64 tailOff (.var 41)) && S.reg .rsi == some (.bin .add .W64 tailOff (.var 44)) &&
    S.reg .rdx == some (.bin .and .W32 (.var 43) (.lit 63)) && S.reg .rsp == some (.ptr 0 0) &&
    callOk2 [] [] [] (c745 O) (c755 O) 8 S (limB O) [] []

/-- An iteration of the streaming loop: its bytes the source's, RDX the next offset, the other registers but RSI
kept, its writes in the destination. -/
def chkLoop (S : SState) : Bool :=
  (List.range 64).all (fun i ↦ findWrite 0 i S.mem == some (.load 1 (8 * (i / 8)) 8, i % 8)) &&
    S.reg .rdx == some (.bin .add .W64 (.lit 64) (.var 71)) &&
    allRegs.all (fun r ↦ r == .rdx || r == .rsi || S.reg r == tLoop.S.reg r) && writesWithin S [(0, 0, 64)]

/-- **The walks of a trampoline and their leaves' checks.** -/
structure WalksOk (code : List Directive) (jt : List (Nat × Nat)) : Prop where
  wE : ∃ S0 S1, run code jt (cuts O) 0 (entry O).S =
      some [⟨[(cE, true)], S0, .at O.i814⟩, ⟨[(cE, false)], S1, .at O.i47⟩] ∧
    edgeOk2 σE (entry O) (c47 O) 3 S1 (limF O) = true
  w47 : ∃ S, run code jt (cuts O) O.i47 (c47 O).S = some [⟨[], S, .call "memcpy" O.i63⟩] ∧ chk47 O S = true
  w63 : ∃ S, run code jt (cuts O) O.i63 (c63 O).S = some [⟨[], S, .at O.hd⟩] ∧
    edgeOk2 σ67 (c63 O) (c67 O) 7 S (limB O) = true
  w730 : ∃ S, run code jt (cuts O) O.tl (c730 O).S = some [⟨[], S, .at O.i761⟩] ∧
    edgeOk2 (σC0 O) (c730 O) (c761 O) 7 S (limB O) = true
  w761 : ∃ S0 S1 S2, run code jt (cuts O) O.i761 (c761 O).S =
      some [⟨[(cT, true), (cC O, true), (cW, true)], S0, .at O.i814⟩,
        ⟨[(cT, false), (cC O, true), (cW, true)], S0, .at O.i47⟩,
        ⟨[(cC O, false), (cW, true)], S1, .at O.i761⟩, ⟨[(cW, false)], S2, .call "memcpy" O.i786⟩] ∧
    edgeOk2 [] (c761 O) (c814 O) 7 S0 (limB O) = true ∧ edgeOk2 σN (c761 O) (c47 O) 7 S0 (limB O) = true ∧
    edgeOk2 σC (c761 O) (c761 O) 7 S1 (limB O) = true ∧ chk761 O S2 = true
  w786 : ∃ S0 S1, run code jt (cuts O) O.i786 (c786 O).S =
      some [⟨[(cB, true)], S0, .at O.i745⟩, ⟨[(cB, false)], S1, .at O.i802⟩] ∧
    edgeOk2 [] (c786 O) (c745 O) 8 S0 (limB O) = true ∧ chk802 O S1 = true
  wLoop : ∃ S, run code jt [O.i802, O.i745] O.i802 tLoop.S =
      some [⟨[(cL, true)], S, .at O.i802⟩, ⟨[(cL, false)], S, .at O.i745⟩] ∧ chkLoop S = true
  w745 : ∃ S, run code jt (cuts O) O.i745 (c745 O).S = some [⟨[], S, .call "memcpy" O.i755⟩] ∧ chk745 O S = true
  w755 : ∃ S0 S1, run code jt (cuts O) O.i755 (c755 O).S =
      some [⟨[(cT, true), (cC O, true)], S0, .at O.i814⟩, ⟨[(cT, false), (cC O, true)], S0, .at O.i47⟩,
        ⟨[(cC O, false)], S1, .at O.i761⟩] ∧
    edgeOk2 [] (c755 O) (c814 O) 7 S0 (limB O) = true ∧ edgeOk2 σN (c755 O) (c47 O) 7 S0 (limB O) = true ∧
    edgeOk2 σC (c755 O) (c761 O) 7 S1 (limB O) = true
  w814 : ∃ S, run code jt (cuts O) O.i814 (c814 O).S = some [⟨[], S, .ret (.var 16)⟩] ∧
    exitOk O.fsz (c814 O).toCut S (.var 16) [] = true

end

end ProverAsm.Contract.Layout.FillTramp
