module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.ColLoop

/-!
# `fold_group`'s transposes and stores, run by the symbolic executor (x86-64)

After the column loop of half `h` of limb `k`, the code transposes the eight accumulators YMM8
down to YMM1 (`accReg`) by the unpacks of bytes, words and dwords (`ProverAsm.Mle.transposeReg`),
and stores the 32 rows' words of the half at `wordsOff + 256 h(%rsp,%limbR)` (`vinserti128` and
`vperm2i128` pair the registers' 128-bit halves). The block then sets up the next half (first
half: the accumulators cleared, RAX zero, RCX the columns' upper half) or the next limb (second
half: `limbR` and `nibR` advanced by 512, back to the limb loop's head unless the limbs are done).

`trS0`: region 0 the half's 256 bytes of words, writable; the accumulators their atoms. `trSym`:
the transpose's register of flags `b1 b2 b3`, on the atoms; `trLane rr` the word stored at row `rr`.
`trOk` checks a run of the block.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Mle

@[expose] public section

/-- The unpack's lanes, as a ymm write gives them. -/
def unpk (high : Bool) (n : Width) (a b : List Sym) : List Sym := v4 ((unpackLanes high n 4 a b).getD [])

/-- The transpose's register of flags `b1` (bytes), `b2` (words), `b3` (dwords), on the
accumulators' atoms. -/
def trSym (b1 b2 b3 : Bool) : List Sym :=
  let a := fun i ↦ atomsL (accReg i)
  let bw := fun x y ↦ unpk b1 .W8 (a x) (a y)
  unpk b3 .W32 (unpk b2 .W16 (bw 0 1) (bw 2 3)) (unpk b2 .W16 (bw 4 5) (bw 6 7))

/-- The transposed register stored at row `rr < 32` of the half (`storeStep`): register
`t = rr % 16 / 2` of flags its three bits, its lane `rr % 2` (rows below 16) or `2 + rr % 2`. -/
def trLane (rr : Nat) : Sym :=
  let t := rr % 16 / 2
  vlaneAt (trSym (t / 4 % 2 == 1) (t / 2 % 2 == 1) (t % 2 == 1)) (rr % 2 + 2 * (rr / 16))

/-- The words' address of the half but its displacement: `RSP + limbR`. -/
def trAlias (limbR : Reg64) : Sym := .bin .add .W64 (.reg .rsp) (.reg limbR)

/-- **The block's start**: region 0 the 256 bytes of the half's words, `wordsOff + 256 h` above
`RSP + limbR`; the accumulators their atoms. -/
def trS0 (h wordsOff : Nat) (limbR : Reg64) : SState :=
  withAtoms ((initRo [] [256]).withAlias (trAlias limbR) 0 (-((wordsOff + 256 * h : Nat) : Int)))
    (.mm0 :: (List.range 8).map accReg)

/-- The limb loop's condition: `limbR + 512` not `1536`. -/
def limbCond (limbR : Reg64) : SBool :=
  .not (.cmp .eq .W64 (.bin .add .W64 (.lit 512) (.reg limbR)) (.lit 1536))

/-- A cleared ymm register's lanes (`vpxor %xmm, %xmm, %xmm`). -/
def zeroL : List Sym := [.lit 0, .lit 0]

/-- The checks of the block's end: the words stored (each write of 8 bytes, row `rr`'s word
`trLane rr`), YMM0 kept; first half: it falls through, RCX `halfR`, RAX zero, the accumulators cleared, the other
registers kept; second half: it branches to `lbl` on `limbCond`, `limbR` and `nibR` advanced by 512,
the other registers kept. -/
def trEndOk (h : Nat) (limbR halfR nibR : Reg64) (lbl : Label) : Option (SState × Exit) → Bool
  | some (S, x) =>
    (if h = 0 then
      x == .fall && S.reg .rcx == some (.reg halfR) && S.reg .rax == some (.lit 0) &&
      allRegs.all (fun r ↦ r == .rcx || r == .rax || S.reg r == some (.reg r)) &&
      (List.range 8).all fun i ↦ S.vreg (accReg i) == some zeroL
    else
      x == .cond (limbCond limbR) lbl &&
      S.reg limbR == some (.bin .add .W64 (.lit 512) (.reg limbR)) &&
      S.reg nibR == some (.bin .add .W64 (.lit 512) (.reg nibR)) &&
      allRegs.all (fun r ↦ r == limbR || r == nibR || S.reg r == some (.reg r))) &&
    S.vreg .mm0 == some (atomsL .mm0) &&
    S.mem.all (fun w ↦ w.r == 0 && w.n == 8 && w.off % 8 == 0 && decide (w.off + 8 ≤ 256)) &&
    (List.range 32).all fun rr ↦ findWrite 0 (8 * rr) S.mem == some (trLane rr, 0)
  | none => false

/-- **The check of the transpose block** `blk` of half `h`. -/
def trOk (blk : List Directive) (h wordsOff : Nat) (limbR halfR nibR : Reg64) (lbl : Label) : Bool :=
  trEndOk h limbR halfR nibR lbl (exec blk (trS0 h wordsOff limbR))

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
