module

public import ProverAsm.Layout.X64.Build.D1Cuts

/-!
# `g_powers`' inline path (D1): its cuts

With fewer than `4097` words or fewer than two threads the dispatch runs `g_powers`' closure inline, for each task
`t < ⌈n / 4096⌉` (363 to 525), four nested loops:

- the tasks' loop (`.LBB325_57`, 377, `c377`): the chunk view's width `4096` and length `n`, the task count by a
  64- or 32-bit `div` (389, 453, `Elf.X64.Sym.Cfg.Div`), the chunk's pointer and length;
- the seed's loop (`.LBB325_63`, 436, `c436`): `g^(4096 t)` by square-and-multiply on the exponent, the product's
  reduction a `vpshufb` lookup by a byte the executor cannot read (444, `c444`, walked once for each of its `16`
  values);
- the fill's remainder loop (`.LBB325_71`, 479, `c479`), one word a turn, then its unrolled loop (`.LBB325_75`,
  501, `c501`), four words a turn.

`g_powers`' buffer has a runtime length `8 n`, so it is no region: the words a fill's turn writes are (the
`CfgSlice` technique), region `rD` at RDX or R9, born each turn (the buffer is a heap block, outer memory). Ghosts
from 93: the task `t` (93), the `div`'s quotient and remainder (94, 95), the seed (96), the square (97), the
exponent's halves (98, 99), the chunk's pointer and length (100, 101), the turn's words (103), the remainder's
count (104), the fill's `8 len - 8` (105), the chunk's end (106).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `pdep`'s mask, `0x5555…`: the even bits. -/
def pdepMask : Nat := 6148914691236517205

/-- The seed's constants: XMM0 `27`, XMM1 `.LCPI325_0`'s two words. -/
def vregsI : List (RegMm × List Sym) :=
  [(.mm0, [.lit 27]), (.mm1, [.lit 0x415a776c2d361b00, .lit 0x9982afb4f5eec3d8])]

/-- The tasks' loop's registers: RBX the task count, RBP `2^61 - 1`, RSI the job's pair (`2192(%rsp)` + 8), RDI
the task, R8 `pdep`'s mask, R13 and R15 the buffer, R14 the execution. -/
def regsI : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, tasksS), (.rbp, .lit 2305843009213693951), (.rsi, .ptr 0 2200), (.rdi, .var 93),
    (.r8, .lit pdepMask), (.r13, .var 22), (.r14, .ptr 1 0), (.r15, .var 22)]

/-- The inline path's words: `split_stack`'s start's. -/
def wI : List Write := wFr ++ wStatics ++ wPool

/-- **The tasks' loop's head** (`.LBB325_57`, 377): task `t` (ghost 93). -/
def c377 : Cut2 where
  i := 377
  rs := rsD
  regs := regsI
  vregs := vregsI
  words := wI
  bounds := boundsD
  aliases := aliasD
  dirty := dirtyD
  born := [rPool]
  labels := labs1
  ro := roD

/-- The seed's loop's registers: RAX the seed, R11 the square, R9 and R10 the exponent's halves, RDX and RCX the
chunk's pointer and length. -/
def regsS : List (Reg64 × Sym) :=
  regsI ++ [(.rax, .var 96), (.r11, .var 97), (.r9, .var 98), (.r10, .var 99), (.rdx, .var 100), (.rcx, .var 101)]

/-- **The seed's loop's head** (`.LBB325_63`, 436). -/
def c436 : Cut2 := { c377 with i := 436, regs := regsS }

/-- **The product's lookup** (`vpshufb`, 444): XMM2 the product's low half, XMM3 the high word's product by `27`
(their lanes ghosts 107 to 110), XMM4's lanes the lookup's index (ghost 111, below `16`). -/
def c444 : Cut2 :=
  { c377 with
    i := 444
    regs := regsS
    vregs := vregsI ++ [(.mm2, [.var 107, .var 108]), (.mm3, [.var 109, .var 110]), (.mm4, [.var 111, .var 111])]
    bounds := boundsD ++ [(.var 111, 16)] }

/-- **The fill's start** (`.LBB325_68`, 466): RAX the seed, RDX and RCX the chunk's pointer and length. -/
def c466 : Cut2 :=
  { c377 with i := 466, regs := regsI ++ [(.rax, .var 96), (.rdx, .var 100), (.rcx, .var 101)] }

/-- The fill's regions: the dispatch's, and the turn's words (region `rD`, ghost 103), born. -/
def rsF (n : Nat) : List (Nat × Nat) := rsD ++ [(103, n)]

/-- **The fill's remainder loop** (`.LBB325_71`, 479): R9 the turn's word (region `rD`), R11 the words left times
`8` (ghost 104), R10 `8 len - 8` (ghost 105); R14 is scratch. -/
def c479 : Cut2 :=
  { c377 with
    i := 479
    rs := rsF 8
    regs := (regsI.filter fun q => q.1 != .r14) ++
      [(.rax, .var 96), (.rdx, .var 100), (.rcx, .var 101), (.r9, .ptr rD 0), (.r11, .var 104), (.r10, .var 105)]
    born := [rPool, rD] }

/-- **The fill's unrolled loop** (`.LBB325_75`, 501): R9 the turn's four words (region `rD`), RCX the chunk's end
(ghost 106). -/
def c501 : Cut2 :=
  { c377 with
    i := 501
    rs := rsF 32
    regs := regsI ++ [(.rax, .var 96), (.r9, .ptr rD 0), (.rcx, .var 106)]
    born := [rPool, rD] }

/-- **An edge's ghosts from its leaf `S`**: each of `B`'s ghosts from 93 on that a register or a vector register's
lane holds, or a region's base a register points to, is the leaf's value there. -/
def σOf (B : Cut2) (S : SState) : List (Nat × Sym) :=
  let fromReg := B.regs.filterMap fun q => match q.2 with
    | .var j => if 93 ≤ j then (S.reg q.1).bind fun v => if v == .var j then none else some (j, v) else none
    | .ptr r 0 => match B.rs[r]? with
      | some (j, _) => if 93 ≤ j then (S.reg q.1).map fun v => (j, v) else none
      | none => none
    | _ => none
  let fromV := B.vregs.flatMap fun q => match S.vreg q.1 with
    | some ls => (q.2.zip ls).filterMap fun p => match p.1 with
      | .var j => if 93 ≤ j then some (j, p.2) else none
      | _ => none
    | none => []
  fromReg ++ (fromV.filter fun p => !(fromReg.any fun q => q.1 == p.1))

/-- The inline path's cuts' directives. -/
def cutsI : List Nat := [339, 377, 436, 444, 466, 479, 501] ++ stopSites

/-- The inline path's cut at directive `i`. -/
def cutI : Nat → Option Cut2
  | 339 => some c339 | 377 => some c377 | 436 => some c436 | 444 => some c444 | 466 => some c466
  | 479 => some c479 | 501 => some c501 | _ => none

/-- A walk's writes from `A`: D1's dirty ranges, and the turn's words where `A` has them (region `rD`). -/
def limI (A : Cut2) : List (Nat × Nat × Nat) :=
  dirtyD ++ if rD < A.rs.length then [(rD, 0, sizeAt A.toCut rD)] else []

/-- **A leaf of a walk from `A` is an edge** to the inline path's cut at its directive, its ghosts `σOf`, the
regions from `rD` on new; `A`'s dirty ranges and the walk's writes but the turn's words (heap bytes, `g_powers`'
buffer) in the target's. -/
def leafOkI (A : Cut2) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i => match cutI i with
    | some B => edgeOk2 (σOf B lf.S) A B rD lf.S (limI A) &&
        (A.dirty ++ dirtyD).all (covered (σOf B lf.S) [] A B)
    | none => false
  | _ => false

end

end ProverAsm.Layout.X64.Build
