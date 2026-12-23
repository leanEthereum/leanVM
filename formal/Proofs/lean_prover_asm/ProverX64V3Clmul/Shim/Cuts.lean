module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverProve
public import ProverX64V3Clmul.Shim.Contracts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverProve

/-!
# `leanvm_prover_prove`'s cuts

The cuts of the entry's walk (`Shim/Main.lean` describes the proof). Region `0` is the frame
(`frameSize + 8` bytes from ghost `17`: the 856-byte frame, the six pushes and the return address;
the frame's offset `o` is `rsp + o - 8` past the pushes, RSP `8` above the base past them), `1` the
input's 192 bytes (RDI at the entry), `2` the output's 32 (RSI), `3` and `4` the GOT slots of `free`
and `memcpy`, `5` the jump table's 20 bytes. In the witness's drop loops, region `6` is the element
being dropped (48 bytes, ghost `41`) and region `7` the column (24 bytes, ghost `46`); both are born
(the allocator's).

The ghosts past the entry's: `21` the witness's buffer, `22` the output's address, `23` the rate,
`24` the witness's length, `25` its capacity, `27` and `28` the proof's capacity and buffer, `29`
the status, `100` to `126` the program's 27 words, `66` and `67` the output's `length` and
`fault_pc`, `60` to `65` the public input's 6, `40` the
element's index, `43` the columns' buffer, `44` the columns left, `45` the column's buffer field.
-/

namespace ProverX64V3Clmul.Shim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.LeanvmProverProve (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The pushed callee-saved registers and the return address. -/
def keepWords : List Write :=
  [⟨0, 864, 8, .var Reg64.rbx.idx⟩, ⟨0, 872, 8, .var Reg64.r12.idx⟩,
    ⟨0, 880, 8, .var Reg64.r13.idx⟩, ⟨0, 888, 8, .var Reg64.r14.idx⟩,
    ⟨0, 896, 8, .var Reg64.r15.idx⟩, ⟨0, 904, 8, .var Reg64.rbp.idx⟩, ⟨0, 912, 8, .var 16⟩]

/-- The GOT slots' words. -/
def gotW : List Write := [⟨3, 0, 8, .label "free"⟩, ⟨4, 0, 8, .label "memcpy"⟩]

/-- The output's `length` and `fault_pc` (ghosts 66, 67), past `start`. -/
def outW : List Write := [⟨2, 16, 8, .var 66⟩, ⟨2, 24, 8, .var 67⟩]

/-- The label regions: the GOT slots of `free` and `memcpy` and the jump table. -/
def labs : List (Label × Nat) := [("free@GOTPCREL", 8), ("memcpy@GOTPCREL", 8), (".LJTI32_0", 20)]

/-- The entry: the frame, the input at RDI, the output at RSI, the label regions; the call of
`start` returns to directive 13. -/
def entry : Cut2 :=
  Cut2.entry frameSize [(Reg64.rdi.idx, 192), (Reg64.rsi.idx, 32)] labs gotW 13 [3, 4, 5]

/-- The regions past the entry. -/
def baseRs : List (Nat × Nat) :=
  [(17, frameSize + 8), (Reg64.rdi.idx, 192), (Reg64.rsi.idx, 32), (18, 8), (19, 8), (20, 20)]

/-- The label regions' indices. -/
def labsIdx : List (Label × Nat) :=
  [("free@GOTPCREL", 3), ("memcpy@GOTPCREL", 4), (".LJTI32_0", 5)]

/-- What every cut past `start` writes: the frame and the output's `length` and `fault_pc`. -/
def dirty0 : List (Nat × Nat × Nat) := [(0, 0, frameSize), (2, 16, 32)]

/-- A cut past `start`: the regions, labels and dirty ranges of all. -/
def mk (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write)
    (aliases : List (Sym × Nat × Int) := []) (extra : List (Nat × Nat) := [])
    (bounds : List (Sym × Nat) := []) (ret : Nat := 0) : Cut2 where
  i := i
  ret := ret
  rs := baseRs ++ extra
  regs := regs
  words := keepWords ++ gotW ++ outW ++ words
  aliases := aliases
  bounds := bounds
  dirty := dirty0
  born := (List.range extra.length).map (6 + ·)
  labels := labsIdx
  ro := [3, 4, 5]

/-- RSP, past the pushes and the frame. -/
def rspR : Reg64 × Sym := (.rsp, .ptr 0 8)

/-- After `start`: the input at R15, the slot `start`'s result (its failure or `Started`). -/
def started : Cut2 := mk 13 [rspR, (.r15, .ptr 1 0)] [] (bounds := [alignFactAt 0 344 16])

/-- Past the test of `start`'s result, its `Started`: the output's address in the slot (its
alias). -/
def startOk : Cut2 := mk 15 [rspR, (.r15, .ptr 1 0)] [] [(.load 0 288 8, 2, 0)]
  (bounds := [alignFactAt 0 344 16])

/-- The witness's `Vec` past `start`: its buffer, length and capacity at `8(%rsp)`, `16(%rsp)` and
`32(%rsp)`. -/
def whdr : List Write := [⟨0, 16, 8, .var 21⟩, ⟨0, 24, 8, .var 24⟩, ⟨0, 40, 8, .var 25⟩]

/-- `n` words of ghosts `g0, g0 + 1, …` from the frame's offset `off`. -/
def wordsOf (off g0 n : Nat) : List Write :=
  (List.range n).map fun j => ⟨0, off + 8 * j, 8, .var (g0 + j)⟩

/-- The program's copy at `416(%rsp)`, the one `cpu::prove` reads and the drop glue drops. -/
def progW : List Write := wordsOf 424 100 27

/-- The words of every cut of the drop loops. -/
def loopW : List Write := whdr ++ progW

/-- The output's address (R13), its region's base. -/
def outA : Sym × Nat × Int := (.var 22, 2, 0)

/-- Before `cpu::prove`: R13 the output, R9 the rate; the witness's `Vec`, the program's copy and
the public input's at `368(%rsp)`. -/
def callProve : Cut2 :=
  mk 67 [rspR, (.r13, .var 22), (.r9, .var 23)] (whdr ++ progW ++ wordsOf 376 60 6) [outA] (ret := 75)

/-- `cpu::prove`'s result's first 13 words at `40(%rsp)` (ghosts `70` to `82`). -/
def resW : List Write := wordsOf 48 70 13

/-- The words of the cuts past `cpu::prove`, before the drop loops. -/
def resW' : List Write := loopW ++ resW

/-- After `cpu::prove`. -/
def afterProve : Cut2 := mk 75 [rspR, (.r13, .var 22)] resW' [outA]

/-- The status at `28(%rsp)`, in the second drop loop. -/
def statusW : List Write := [⟨0, 36, 4, .un .trunc .W32 (.var 29)⟩]

/-- After `free` of the proof's buffer when it is longer than the capacity: the status `3`. -/
def afterFree105 : Cut2 := mk 105 [rspR, (.rbp, .lit 3)] resW'

/-- `.LBB32_27`, the proof's bytes: the length written, the buffer's capacity checked; the call of
`free` (a proof longer than the capacity) returns to directive 105. -/
def okPath : Cut2 := mk 93 [rspR, (.r13, .var 22)] resW' [outA] (ret := 105)

/-- `.LBB32_28`, the proof fits: RBX, R15 and RDX the proof's capacity, buffer and length (the
result's words 1 to 3); the call of `memcpy` returns to directive 110. -/
def fits : Cut2 :=
  mk 106 [rspR, (.r13, .var 22), (.rbx, .var 71), (.r15, .var 72), (.rdx, .var 73)] resW' [outA]
    (ret := 110)

/-- After `memcpy`: RBX and R15 the proof's capacity and buffer; the call of `free` returns to
directive 114. -/
def afterMemcpy : Cut2 := mk 110 [rspR, (.rbx, .var 71), (.r15, .var 72)] resW' (ret := 114)

/-! ## The drop loops -/

/-- The directives of a drop loop's cuts. -/
structure LoopIdx where
  entry : Nat
  head : Nat
  name : Nat
  inner : Nat
  col : Nat
  cols : Nat
  colsFreed : Nat
  done : Nat
  wfreed : Nat
  dropped : Nat

/-- The first drop loop (the proof's bytes copied). -/
def L1 : LoopIdx := ⟨114, 124, 133, 145, 150, 152, 157, 158, 163, 166⟩

/-- The second (a status). -/
def L2 : LoopIdx := ⟨203, 215, 225, 237, 243, 245, 251, 252, 258, 262⟩

/-- The element `i` (ghost 40) of the witness's buffer (ghost 21), as the code computes it. -/
def elemA : Sym :=
  .bin .add .W64 (.var 21)
    (.bin .shl .W64 (.bin .add .W64 (.var 40) (.bin .mul .W64 (.var 40) (.lit 2))) (.lit 4))

/-- The loop's words: the second loop's carry the status. -/
def lw (st : Bool) : List Write := if st then loopW ++ statusW else loopW

/-- A drop loop's entry (`.LBB32_30`, `.LBB32_11`). -/
def lEntry (L : LoopIdx) (st : Bool) : Cut2 :=
  mk L.entry (if st then [rspR, (.rbp, .var 29)] else [rspR]) loopW (ret := L.name)

/-- The loop's head: element `i` (R12, ghost 40) in region 6, R13 `free`. -/
def lHead (L : LoopIdx) (st : Bool) : Cut2 :=
  mk L.head [rspR, (.r12, .var 40), (.r13, .label "free")] (lw st) [(elemA, 6, 0)] [(41, 48)]
    (ret := L.name)

/-- After the name's `free`: RBP the element. -/
def lName (L : LoopIdx) (st : Bool) : Cut2 :=
  mk L.name [rspR, (.r12, .var 40), (.r13, .label "free"), (.rbp, elemA)] (lw st) [(elemA, 6, 0)]
    [(41, 48)]

/-- The columns' loop: R15 the columns' buffer (ghost 43), R14 the columns left (44), RBX the
column's buffer field (45), the column in region 7. -/
def lInner (i ret : Nat) (st : Bool) : Cut2 :=
  mk i [rspR, (.r12, .var 40), (.r13, .label "free"), (.rbp, elemA), (.r15, .var 43),
    (.r14, .var 44), (.rbx, .var 45)] (lw st) [(elemA, 6, 0), (.var 45, 7, 8)] [(41, 48), (46, 24)]
    (ret := ret)

/-- After the columns: R15 the columns' buffer. -/
def lCols (i ret : Nat) (st : Bool) : Cut2 :=
  mk i [rspR, (.r12, .var 40), (.r13, .label "free"), (.rbp, elemA), (.r15, .var 43)] (lw st)
    [(elemA, 6, 0)] [(41, 48)] (ret := ret)

/-- After the elements. -/
def lAfter (i ret : Nat) (st : Bool) : Cut2 := mk i [rspR] (lw st) (ret := ret)

/-- The loop's cuts. -/
def lDone (L : LoopIdx) (st : Bool) : Cut2 := lAfter L.done L.wfreed st
def lWfreed (L : LoopIdx) (st : Bool) : Cut2 := lAfter L.wfreed L.dropped st
def lDropped (L : LoopIdx) (st : Bool) : Cut2 := lAfter L.dropped 0 st
def lInnerHead (L : LoopIdx) (st : Bool) : Cut2 := lInner L.inner L.col st
def lInnerCol (L : LoopIdx) (st : Bool) : Cut2 := lInner L.col 0 st
def lColsHead (L : LoopIdx) (st : Bool) : Cut2 := lCols L.cols L.colsFreed st
def lColsFreed (L : LoopIdx) (st : Bool) : Cut2 := lCols L.colsFreed 0 st

/-! ## The dispatch on `cpu::prove`'s error -/

/-- At the jump: RAX the variant (ghost 47, below 5), R12 the result's first word (70), R15 it
`xor` `2^63` (48). -/
def dispatch : Cut2 :=
  mk 83 [rspR, (.r13, .var 22), (.rax, .var 47), (.r12, .var 70), (.r15, .var 48)] resW' [outA]
    (bounds := [(.var 47, 5)])

/-- A variant's block. -/
def target (i : Nat) : Cut2 :=
  mk i [rspR, (.r13, .var 22), (.r12, .var 70), (.r15, .var 48)] resW' [outA] (ret := 188)

/-- `.LBB32_53`, past `Execution`'s site: RBP the fault's variant (49), RBX and RCX the `Witness`
fault's string's capacity and buffer (the result's words 4 and 5); the call of `free` returns to
directive 197. -/
def faultStr : Cut2 :=
  mk 189 [rspR, (.rbp, .var 49), (.rbx, .var 74), (.rcx, .var 75), (.r12, .var 70)] resW'
    (ret := 197)

/-- `.LBB32_58`, an error with a heap: RBP the status (29); the call of `free` (a variant the
result never holds) returns to directive 279. -/
def errHeap : Cut2 := mk 272 [rspR, (.rbp, .var 29), (.r15, .var 48)] resW' (ret := 279)

/-- `.LBB32_10`, the unconstrained reads; the call of `free` returns to directive 292. -/
def reads : Cut2 := mk 285 [rspR, (.rbp, .var 29)] resW' (ret := 292)

/-- After `free` of `Execution`'s site: R13 the `Witness` fault's string's buffer. -/
def afterSite : Cut2 :=
  mk 188 [rspR, (.rbp, .var 49), (.rbx, .var 74), (.r13, .var 75), (.r12, .var 70)] resW'

/-- After `free` of the `Witness` fault's string: the status 37. -/
def afterWit : Cut2 := mk 197 [rspR, (.rbp, .lit 37), (.r12, .var 70)] resW'

/-- After `free` of the unconstrained reads: the status 17. -/
def afterReads : Cut2 := mk 292 [rspR, (.rbp, .var 29)] resW'

def lvs (c : Cut2) (cuts : List Nat) := run code (jumpTable code) cuts c.i c.S

/-- The cuts of the walks. -/
def cuts : List Nat :=
  [15, 67, 75, 83, 93, 105, 106, 110, 114, 124, 133, 145, 150, 152, 157, 158, 163, 166,
    203, 215, 225, 237, 243, 245, 251, 252, 258, 262, 87, 168, 171, 174, 177, 188, 189, 197, 272, 285,
    292]

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wStarted := run code (jumpTable code) cuts started.i started.S

sym_walk wStartOk := run code (jumpTable code) cuts startOk.i startOk.S

sym_walk wCallProve := run code (jumpTable code) cuts callProve.i callProve.S

sym_walk wAfterProve := run code (jumpTable code) cuts afterProve.i afterProve.S

sym_walk wOkPath := run code (jumpTable code) cuts okPath.i okPath.S

sym_walk wFits := run code (jumpTable code) cuts fits.i fits.S

sym_walk wAfterFree105 := run code (jumpTable code) cuts afterFree105.i afterFree105.S

sym_walk wAfterMemcpy := run code (jumpTable code) cuts afterMemcpy.i afterMemcpy.S

sym_walk wDispatch := run code (jumpTable code) cuts dispatch.i dispatch.S

sym_walk wT87 := run code (jumpTable code) cuts (target 87).i (target 87).S

sym_walk wT168 := run code (jumpTable code) cuts (target 168).i (target 168).S

sym_walk wT171 := run code (jumpTable code) cuts (target 171).i (target 171).S

sym_walk wT174 := run code (jumpTable code) cuts (target 174).i (target 174).S

sym_walk wT177 := run code (jumpTable code) cuts (target 177).i (target 177).S

sym_walk wErrHeap := run code (jumpTable code) cuts errHeap.i errHeap.S

sym_walk wReads := run code (jumpTable code) cuts reads.i reads.S

sym_walk wAfterSite := run code (jumpTable code) cuts afterSite.i afterSite.S

sym_walk wFaultStr := run code (jumpTable code) cuts faultStr.i faultStr.S

sym_walk wAfterWit := run code (jumpTable code) cuts afterWit.i afterWit.S

sym_walk wAfterReads := run code (jumpTable code) cuts afterReads.i afterReads.S

sym_walk wEntry1 := run code (jumpTable code) cuts (lEntry L1 false).i (lEntry L1 false).S

sym_walk wHead1 := run code (jumpTable code) cuts (lHead L1 false).i (lHead L1 false).S

sym_walk wName1 := run code (jumpTable code) cuts (lName L1 false).i (lName L1 false).S

sym_walk wInner1 := run code (jumpTable code) cuts (lInnerHead L1 false).i (lInnerHead L1 false).S

sym_walk wCol1 := run code (jumpTable code) cuts (lInnerCol L1 false).i (lInnerCol L1 false).S

sym_walk wCols1 := run code (jumpTable code) cuts (lColsHead L1 false).i (lColsHead L1 false).S

sym_walk wColsFreed1 := run code (jumpTable code) cuts (lColsFreed L1 false).i (lColsFreed L1 false).S

sym_walk wDone1 := run code (jumpTable code) cuts (lDone L1 false).i (lDone L1 false).S

sym_walk wWfreed1 := run code (jumpTable code) cuts (lWfreed L1 false).i (lWfreed L1 false).S

sym_walk wDropped1 := run code (jumpTable code) cuts (lDropped L1 false).i (lDropped L1 false).S

sym_walk wEntry2 := run code (jumpTable code) cuts (lEntry L2 true).i (lEntry L2 true).S

sym_walk wHead2 := run code (jumpTable code) cuts (lHead L2 true).i (lHead L2 true).S

sym_walk wName2 := run code (jumpTable code) cuts (lName L2 true).i (lName L2 true).S

sym_walk wInner2 := run code (jumpTable code) cuts (lInnerHead L2 true).i (lInnerHead L2 true).S

sym_walk wCol2 := run code (jumpTable code) cuts (lInnerCol L2 true).i (lInnerCol L2 true).S

sym_walk wCols2 := run code (jumpTable code) cuts (lColsHead L2 true).i (lColsHead L2 true).S

sym_walk wColsFreed2 := run code (jumpTable code) cuts (lColsFreed L2 true).i (lColsFreed L2 true).S

sym_walk wDone2 := run code (jumpTable code) cuts (lDone L2 true).i (lDone L2 true).S

sym_walk wWfreed2 := run code (jumpTable code) cuts (lWfreed L2 true).i (lWfreed L2 true).S

sym_walk wDropped2 := run code (jumpTable code) cuts (lDropped L2 true).i (lDropped L2 true).S

end

end ProverX64V3Clmul.Shim
