module

public import ProverAsm.Bus.X64.Balance.Decompose.Block

/-!
# `prove_bytecode_share` and the return: the cuts

After the three sides (5321): the push block with a `Public` coordinate (the scans at 5328 and 5337), the slots
(`malloc(384)`, the loop at 5448, `mle_eval_par` per `Public` slot), the weights' copy (`__rust_alloc(384)`,
`memcpy`), the share `Σ w·p` (5493), `observe` and `send`, the four rounds (5576: the three sums over the pairs at
5589, 5646, 5713, `add_scalar` twice, the challenge, the halves folded by `from_iter`, the old buffers freed), the
last slot sent, the `BusProof` moved to the result (5935) and the drops, the return (5980).

The cuts keep `cD 3`'s regions and words but the slots this part changes (`56`, `208`, `728`); the side's
literals are `224 = 192` and `1088 = 3`. Region 7 is `.LCPI332_6` (as in the blocks loop) where a product is
reduced; the elements a loop reads are regions from 7 or 8 on. Ghosts from 150.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `ws` without the words of the frame slots `os`. -/
def dropSlots (os : List Nat) (ws : List Write) : List Write :=
  ws.filter fun w => !(w.r == 0 && os.contains (w.off - 8))

/-- The frame slots this part changes. -/
def shareSlots : List Nat := [56, 208, 728, 16, 32, 64]

/-- A cut of this part at directive `i`: `cD 3`'s regions and words but `shareSlots`', and `extra` regions (from 7
on), registers (with RSP), words, read-only regions, aliases, born regions, labels and bounds. -/
def zCut (i : Nat) (extra : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write)
    (ro : List Nat := []) (al : List (Sym × Nat × Int) := []) (born : List Nat := [])
    (labels : List (Label × Nat) := []) (bd : List (Sym × Nat) := []) (vregs : List (RegMm × List Sym) := []) :
    Cut2 :=
  { cD 3 with
    i := i
    rs := (cD 3).rs ++ extra
    regs := (.rsp, .ptr 0 8) :: regs
    words := dropSlots shareSlots (cD 3).words ++ words
    ro := (cD 3).ro ++ ro
    aliases := al
    born := born
    labels := (cD 3).labels ++ labels
    bounds := (cD 3).bounds ++ bd
    vregs := vregs }

/-- `.LCPI332_6` as region 7. -/
def nibL : List (Label × Nat) := [(".LCPI332_6", 7)]

/-- The push side's block's words, region `r`: its coordinates' buffer and count, `κ`. -/
def pBlkW (r : Nat) : List Write := [⟨r, 8, 8, .var 152⟩, ⟨r, 16, 8, .var 153⟩, ⟨r, 24, 8, .var 154⟩]

/-! ## The bytecode's block -/

/-- **A push block** (5328): region 7 the block (40 bytes, read-only) at `208`; RBX `ζ`'s buffer, RDX `μ`; `728`
the blocks' end (ghost 151). -/
def zB : Cut2 :=
  zCut 5328 [(150, 40)] [(.rbx, .var 55), (.rdx, .var 56)]
    ([slotW 56 (.var 31), slotW 208 (.ptr 7 0), slotW 728 (.var 151)] ++ pBlkW 7) [7]

/-- The coordinates' scan's registers: RAX the block, R14 its coordinates, R13 their count, RCX their bytes, RSI
the offset (ghost 155). -/
def zKR : List (Reg64 × Sym) :=
  [(.rbx, .var 55), (.rdx, .var 56), (.rax, .ptr 7 0), (.r14, .var 152), (.r13, .var 153),
    (.rcx, .bin .shl .W64 (.var 153) (.lit 5)), (.rsi, .var 155)]

/-- The scan's words: the next block (`208`, ghost 157), the end. -/
def zKW : List Write := [slotW 56 (.var 31), slotW 208 (.var 157), slotW 728 (.var 151)] ++ pBlkW 7

/-- **The coordinates' scan, its head** (5337). -/
def zKh : Cut2 := zCut 5337 [(150, 40)] zKR zKW [7]

/-- **A coordinate of the scan** (5340): region 8 the coordinate (32 bytes, read-only) at R14 + RSI. -/
def zK : Cut2 := zCut 5340 [(150, 40), (156, 32)] zKR zKW [7, 8] [(addS (.var 152) (.var 155), 8, 0)]

/-! ## The slots -/

/-- **After `malloc(384)`** of the slots (5442): RAX the buffer (ghost 158), R15 `κ`, R14 the coordinates, R13
their count. -/
def zM : Cut2 :=
  zCut 5442 [] [(.rbx, .var 55), (.rax, .var 158), (.r15, .var 154), (.r14, .var 152), (.r13, .var 153)] []

/-- The slots loop's registers: R12 the slot (ghost 159), R13 the coordinates' count, R14 the coordinate past its
tag (160), RBP the slot's address (161), R15 `κ`. -/
def zSR : List (Reg64 × Sym) :=
  [(.rbx, .var 55), (.r12, .var 159), (.r13, .var 153), (.r14, .var 160), (.rbp, .var 161), (.r15, .var 154)]

/-- The slots' buffer at `56`. -/
def zSW : List Write := [slotW 56 (.var 158)]

/-- **The slots loop's head** (5448). -/
def zSh : Cut2 := zCut 5448 [] zSR zSW

/-- **A slot with a coordinate** (5451): region 7 the coordinate (32 bytes, read-only), R14 past its tag. -/
def zSk : Cut2 := zCut 5451 [(163, 32)] zSR zSW [7] [(.var 160, 7, 8)]

/-- **A `Public` slot** (5456): region 7 the coordinate (32 bytes, read-only), its column `s` (ghost 162) in RDI,
8 `public[s]` (16 bytes, read-only). -/
def zSp : Cut2 :=
  zCut 5456 [(163, 32), (164, 16)] (zSR ++ [(.rdi, .var 162)]) (zSW ++ [⟨7, 8, 8, .var 162⟩]) [7, 8]
    [(.var 160, 7, 8), (addS (.var 38) (.bin .shl .W64 (.var 162) (.lit 4)), 8, 0)]

/-- The slot's value at `272` (ghosts 165 to 167). -/
def zVW : List Write := [slotW 272 (.var 165), slotW 280 (.var 166), slotW 288 (.var 167)]

/-- **After `mle_eval_par`** of a `Public` slot (5464). -/
def zSm : Cut2 := zCut 5464 [] zSR (zSW ++ zVW)

/-- **A slot's store** (5469): region 7 the slot (24 bytes, born) at RBP. -/
def zSs : Cut2 := zCut 5469 [(161, 24)] (zSR.map fun p => if p.1 == .rbp then (.rbp, .ptr 7 0) else p)
  (zSW ++ zVW) [] [] [7]

/-! ## The share -/

/-- **After `__rust_alloc(384)`** of the weights' copy (5482): RAX the buffer (ghost 168). -/
def zW : Cut2 := zCut 5482 [] [(.rax, .var 168)] zSW

/-- **After `memcpy`** of `w` into the copy (5489): R13 the copy. -/
def zWc : Cut2 := zCut 5489 [] [(.r13, .var 168)] zSW

/-- **A term of the share** (5493): region 7 `.LCPI332_6`, 8 the weight, 9 the slot (24 bytes each, read-only) at
R13 + RAX − 16 and the slots' + RAX − 16; RAX the offset (ghost 169); the sum so far at `208` and in RBX (ghosts 170
to 172). -/
def zT : Cut2 :=
  zCut 5493 [(140, 16), (173, 24), (174, 24)] [(.r13, .var 168), (.rax, .var 169), (.rbx, .var 172)]
    (nibW ++ zSW ++ [slotW 208 (.var 170), slotW 216 (.var 171)]) [7, 8, 9]
    [(addS (.var 168) (.var 169), 8, 16), (addS (.var 158) (.var 169), 9, 16)] [] nibL [alignFact 7 16]

/-- The share at `208` and in RBX. -/
def zSumW : List Write := [slotW 208 (.var 170), slotW 216 (.var 171)]

/-- **After `observe`** of the share (5561). -/
def zO : Cut2 := zCut 5561 [] [(.r13, .var 168), (.rbx, .var 172)] (zSW ++ zSumW)

/-- **After `send`** of the share (5568). -/
def zSd : Cut2 := zCut 5568 [] [(.r13, .var 168), (.rbx, .var 172)] (zSW ++ zSumW)

/-! ## The rounds -/

/-- The rounds' words: the round (`64`, ghost 175), the slots' and weights' capacities (`16`, `208`: ghosts 176,
177). -/
def zRW : List Write := [slotW 64 (.var 175), slotW 16 (.var 176), slotW 208 (.var 177)]

/-- The rounds' registers: R15 the weights (ghost 178), RBX the slots (179), R12 and RBP their lengths (180,
181). -/
def zRR : List (Reg64 × Sym) := [(.r15, .var 178), (.rbx, .var 179), (.r12, .var 180), (.rbp, .var 181)]

/-- **A round's head** (5576). -/
def zR : Cut2 := zCut 5576 [] zRR zRW

/-- A round's words past its head: the halves' lengths (`32`, `56`: ghosts 182, 183). -/
def zHW : List Write := zRW ++ [slotW 32 (.var 182), slotW 56 (.var 183)]

/-- A pair loop's registers: the pairs' count R12 (ghost 184). -/
def zPR : List (Reg64 × Sym) := [(.r15, .var 178), (.rbx, .var 179), (.r12, .var 184)]

/-- **A pair of the first sum** (5589): regions 8, 9 the weights' and the slots' pairs (48 bytes each, read-only)
at R15 + RDX − 16 and RBX + RDX − 16; RDX the offset (ghost 185), RSI the pairs left (186); the sum in XMM0 and RAX
(187 to 189). -/
def zP0 : Cut2 :=
  zCut 5589 [(140, 16), (190, 48), (191, 48)]
    (zPR ++ [(.rdx, .var 185), (.rsi, .var 186), (.rax, .var 189)]) (nibW ++ zHW) [7, 8, 9]
    [(addS (.var 178) (.var 185), 8, 16), (addS (.var 179) (.var 185), 9, 16)] [] nibL [alignFact 7 16]
    [(.mm0, [.var 187, .var 188])]

/-- **A pair of the second sum** (5646): the pairs at R15 + R8 − 40 and RBX + R8 − 40; R8 the offset (ghost
185), R9 the pairs left (186); the sums so far in XMM0 and RAX, RDX, RSI, RDI (187 to 189, 192 to 194). -/
def zP1 : Cut2 :=
  zCut 5646 [(140, 16), (190, 48), (191, 48)]
    (zPR ++ [(.r8, .var 185), (.r9, .var 186), (.rax, .var 189), (.rdx, .var 192), (.rsi, .var 193),
      (.rdi, .var 194)]) (nibW ++ zHW) [7, 8, 9]
    [(addS (.var 178) (.var 185), 8, 40), (addS (.var 179) (.var 185), 9, 40)] [] nibL [alignFact 7 16]
    [(.mm0, [.var 187, .var 188])]

/-- **A pair of the third sum** (5713): the pairs at R15 + R9 − 40 and RBX + R9 − 40; R9 the offset (ghost 185),
R12 the pairs left (186); the sums so far in XMM0, XMM1 and RAX, RDX, RSI, RDI, R8 (187 to 189, 192 to 197). -/
def zP2 : Cut2 :=
  zCut 5713 [(140, 16), (190, 48), (191, 48)]
    ([(.r15, .var 178), (.rbx, .var 179), (.r9, .var 185), (.r12, .var 186), (.rax, .var 189),
      (.rdx, .var 192), (.rsi, .var 193), (.rdi, .var 194), (.r8, .var 197)]) (nibW ++ zHW) [7, 8, 9]
    [(addS (.var 178) (.var 185), 8, 40), (addS (.var 179) (.var 185), 9, 40)] [] nibL [alignFact 7 16]
    [(.mm0, [.var 187, .var 188]), (.mm1, [.var 195, .var 196])]

/-- The round's coefficients at `272` to `336` (ghosts 198 to 205). -/
def zCW : List Write := (List.range 8).map fun j => slotW (272 + 8 * j) (.var (198 + j))

/-- **After the first `add_scalar`** (5838). -/
def zA0 : Cut2 := zCut 5838 [] [(.r15, .var 178), (.rbx, .var 179)] (zHW ++ zCW)

/-- **After the second `add_scalar`** (5841): region 7 the `ProverState`'s first 32 bytes, its challenge's tag
first, at the eighth stack argument (ghost 30). -/
def zA1 : Cut2 :=
  zCut 5841 [(30, 32)] [(.r15, .var 178), (.rbx, .var 179)] zHW [] [(.var 30, 7, 0), (.var 41, 7, 8)]

/-- **After `duplex`** (5856), or the challenge taken: it at `896` (ghosts 206 to 208). -/
def zX : Cut2 :=
  zCut 5856 [] [(.r15, .var 178), (.rbx, .var 179)]
    (zHW ++ [slotW 896 (.var 206), slotW 904 (.var 207), slotW 912 (.var 208)])

/-- The challenge's words. -/
def zXW : List Write := [slotW 896 (.var 206), slotW 904 (.var 207), slotW 912 (.var 208)]

/-- **After the weights' fold** (5868): the new weights at `736` (capacity, buffer, length: ghosts 209 to 211). -/
def zF0 : Cut2 :=
  zCut 5868 [] [(.r15, .var 178), (.rbx, .var 179)]
    (zHW ++ zXW ++ [slotW 736 (.var 209), slotW 744 (.var 210), slotW 752 (.var 211)])

/-- The new halves' registers: R13 and R12 the weights' buffer and length, R14 the slots' capacity, RBP their
length; `32` the weights' capacity, `56` the slots' buffer (ghosts 209 to 214). -/
def zNR : List (Reg64 × Sym) :=
  [(.r15, .var 178), (.rbx, .var 179), (.r13, .var 210), (.r12, .var 211), (.r14, .var 212), (.rbp, .var 214)]

/-- The round's words after the folds. -/
def zNW : List Write :=
  [slotW 64 (.var 175), slotW 16 (.var 176), slotW 208 (.var 177), slotW 32 (.var 209), slotW 56 (.var 213)]

/-- **After the slots' fold** (5879): the new slots at `976` (ghosts 212 to 214). -/
def zF1 : Cut2 :=
  zCut 5879 [] [(.r15, .var 178), (.rbx, .var 179)]
    (zHW ++ zXW ++ [slotW 736 (.var 209), slotW 744 (.var 210), slotW 752 (.var 211), slotW 976 (.var 212),
      slotW 984 (.var 213), slotW 992 (.var 214)])

/-- **After `free`** of the old weights (5891). -/
def zD0 : Cut2 := zCut 5891 [] zNR zNW

/-- **After `free`** of the old slots (5896). -/
def zD1 : Cut2 := zCut 5896 [] zNR zNW

/-! ## The last slot and the drops -/

/-- The halves after the rounds: R13 the weights' buffer, R14 the slots' capacity; `32` the weights' capacity,
`56` the slots' buffer. -/
def zLR : List (Reg64 × Sym) := [(.r13, .var 210), (.r14, .var 212)]

/-- The words after the rounds. -/
def zLW : List Write := [slotW 32 (.var 209), slotW 56 (.var 213)]

/-- The last slot's words at `272` (ghosts 215 to 217). -/
def zLsW : List Write := [slotW 272 (.var 215), slotW 280 (.var 216), slotW 288 (.var 217)]

/-- **The last slot** (5909): region 7 the slots' first (24 bytes, read-only). -/
def zL : Cut2 := zCut 5909 [(213, 24)] (zLR ++ [(.rbp, .var 214)]) zLW [7] [(.var 213, 7, 0)]

/-- **After `observe`** of the last slot (5919): RBX, R15, R12 its words. -/
def zLo : Cut2 :=
  zCut 5919 [] (zLR ++ [(.rbx, .var 215), (.r15, .var 216), (.r12, .var 217)]) zLW

/-- **After `send`** of the last slot (5925). -/
def zLs : Cut2 := zCut 5925 [] zLR zLW

/-- **After `free`** of the weights (5929). -/
def zL0 : Cut2 := zCut 5929 [] zLR zLW

/-- **After `free`** of the slots (5934). -/
def zL1 : Cut2 := zCut 5934 [] [] []

/-- The drops' registers: RBX `free`'s GOT slot's word. -/
def zFR : List (Reg64 × Sym) := [(.rbx, .label "free")]

/-- **After the leaves' columns' `free`** (5954). -/
def zE0 : Cut2 := zCut 5954 [] zFR []

/-- **After `w`'s `free`** (5956). -/
def zE1 : Cut2 := zCut 5956 [] zFR []

/-- **After the layouts' offsets' `free`s** (5960, 5965, 5970). -/
def zE2 (i : Nat) : Cut2 := zCut i [] [] []

/-- **After `public`'s `free`** (5973): the epilogue. -/
def zE3 : Cut2 := zCut 5973 [] [] []

/-- The cuts of this part's walks. -/
def cutsZ : List Nat := cuts ++ [5340, 5451, 5456, 5469, 5909]

end

end ProverAsm.Bus.X64.Balance
