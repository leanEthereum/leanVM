module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Witness.SplitStackClosure1Closure05

/-!
# `quicksort<(usize, Placement)>`'s cuts

`quicksort(v, len, ancestor_pivot, limit)` for `split_stack`'s `order.sort_unstable_by_key(|(_, p)| p.index)`, as the
ingested code `ProverX64V3Clmul.Witness.SplitStackClosure1Closure05.code`: 24-byte elements, the key the word at `16`.
Six pushes and 40 bytes: the frame (region 0) is the 96 bytes below the return address, a callee's return slot at `0`,
RSP at `8`; the 24-byte copy a swap or the partition keeps at `8` (`vmovaps`: 16-aligned, `bd0`), the ancestor pivot
across the recursion at `40`.

The loop over the slice's suffix `v` (R14, ghost 20) of `n` elements (RBX, ghost 21), the limit in EBP (ghost 22), the
ancestor pivot in R13 (ghost 23):

- `lp` (50): the limit spent: `heapsort` (tail call); from `64` elements `median3_rec`, returning to `m3` (86); below,
  the median of `v[0]`, `v[4 (n / 8)]`, `v[7 (n / 8)]` (regions 1 to 3);
- `an` (90): the pivot at offset RAX (ghost 24; region 1) against the ancestor pivot (region 2): outside the slice
  the function was called on (`an`), or a pivot it placed (`anB`);
- `pl` (94), `pe` (193): the pivot to `v[0]`, `v[1]` to the copy; the partition by `is_less(x, pivot)` or by
  `!is_less(pivot, x)`. `v[0..2)` is region 1; the pivot region 2 (`plA`, `peA`) or at `0` or `24` in region 1;
- `ml` (124), `me` (223): a turn of the cyclic partition: the left count `k` (ghost 30), the gap and the next element
  (region 1, ghost 31; the next element's address ghost 44), the element at the count (region 2, ghost 36, or the gap:
  `mlS`, `meS`), the end (ghost 32), the pivot's key (33), the turns' counters (34, 35);
- `tl` (148), `te` (247): the last turn, on the copy (RDI, ghost 37, at `8` in the frame); the counters (38, 39).
  From `ml` and `me` on the copy's words are ghosts 45 to 47 (`copyW`);
- `fs` (163), `fe` (29): the pivot back to the count, `v[0]` region 1 and the element at the count region 2 (ghost 40)
  or region 1 (`fs0`, `fe0`); `fs` calls `quicksort` on the left part, returning to `rq` (188) with the pivot's
  address, the right part and its length (ghosts 41 to 43).

The small sort is a tail call from the entry, `rq` and `fe`. The slice's regions are born (`born`): the function's outer
memory holds the slice, which its recursive call writes.
-/

namespace ProverAsm.Bus.X64.Sort.QsP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame's base is 16-aligned (RSP 8 past a multiple of 16 at the entry, 88 bytes below): the copy's
`vmovaps`. -/
def bd0 : List (Sym × Nat) := [alignFactAt 0 8 16]

/-- The entry: the frame's 88 bytes below the return address. -/
def entry : Cut2 := Cut2.entry 96 [] [] [] 0 [] bd0

/-- The return address and the pushed callee-saved registers. -/
def pushW : List Write :=
  [⟨0, 96, 8, .var 16⟩, ⟨0, 88, 8, .var 7⟩, ⟨0, 80, 8, .var 15⟩, ⟨0, 72, 8, .var 14⟩, ⟨0, 64, 8, .var 13⟩,
    ⟨0, 56, 8, .var 12⟩, ⟨0, 48, 8, .var 1⟩]

/-- With the ancestor pivot saved at `32(%rsp)`. -/
def ancW : List Write := pushW ++ [⟨0, 40, 8, .var 23⟩]

/-- The partition's copy of `v[1]` at `8`, its three words (ghosts 45 to 47). -/
def copyW : List Write := [⟨0, 8, 8, .var 45⟩, ⟨0, 16, 8, .var 46⟩, ⟨0, 24, 8, .var 47⟩]

/-- The frame. -/
def rs0 : List (Nat × Nat) := [(17, 104)]

/-- The frame's dirty bytes. -/
def frD : List (Nat × Nat × Nat) := [(0, 0, 96)]

/-- The loop's registers: RSP and R12 the frame's base, `v`, `n`, the limit. -/
def loopR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r12, .ptr 0 8), (.r14, .var 20), (.rbx, .var 21), (.rbp, .var 22)]

/-- `n / 8`. -/
def q8 : Sym := .bin .shr .W64 (.var 21) (.lit 3)

/-- `3 x`, as `lea (x, x, 2)` computes it. -/
def x3 (x : Sym) : Sym := .bin .add .W64 x (.bin .mul .W64 x (.lit 2))

/-- `v[4 (n / 8)]`'s address. -/
def vB : Sym := .bin .add .W64 (.var 20) (.bin .shl .W64 (x3 q8) (.lit 5))

/-- `v[7 (n / 8)]`'s address. -/
def vC : Sym := .bin .add .W64 (.var 20) (.bin .mul .W64 q8 (.lit 168))

/-- The loop's head: the median's candidates `v[0]`, `v[4 (n / 8)]`, `v[7 (n / 8)]` (regions 1 to 3, read only). -/
def lp : Cut2 where
  i := 50
  rs := rs0 ++ [(20, 24), (25, 24), (26, 24)]
  regs := loopR ++ [(.r13, .var 23)]
  words := pushW
  dirty := frD
  born := [1, 2, 3]
  bounds := bd0
  ro := [1, 2, 3]
  aliases := [(.var 20, 1, 0), (vB, 2, 0), (vC, 3, 0)]
  ret := 86

/-- After `median3_rec`: RAX the pivot's address (ghost 28). -/
def m3 : Cut2 where
  i := 86
  rs := rs0
  regs := loopR ++ [(.r13, .var 23), (.rax, .var 28)]
  words := pushW
  dirty := frD
  bounds := bd0

/-- The pivot's address as `an` and `pl` index it. -/
def pvA : Sym := .bin .add .W64 (.var 20) (.var 24)

/-- The ancestor pivot (region 2, R13) against the pivot (region 1). -/
def anC (ancBorn : Bool) : Cut2 where
  i := 90
  rs := rs0 ++ [(29, 24), (23, 24)]
  regs := loopR ++ [(.r13, .var 23), (.rax, .var 24)]
  words := pushW
  dirty := frD
  born := if ancBorn then [1, 2] else [1]
  bounds := bd0
  ro := [1, 2]
  aliases := [(pvA, 1, 0), (.var 23, 2, 0)]

/-- The ancestor pivot outside the slice the function was called on. -/
def an : Cut2 := anC false

/-- The ancestor pivot a pivot of the function's own, in its slice. -/
def anB : Cut2 := anC true

/-- The partition's start: `v[0..2)` region 1; the pivot region 2, or at `0` or `24` in region 1. -/
def pl (r : Nat) (o : Int) : Cut2 where
  i := 94
  rs := rs0 ++ [(20, 48)] ++ (if r = 2 then [(29, 24)] else [])
  regs := loopR ++ [(.r13, .var 23), (.rax, .var 24)]
  words := pushW
  dirty := frD
  born := if r = 2 then [1, 2] else [1]
  bounds := bd0
  aliases := [(.var 20, 1, 0), (pvA, r, o)]

def pl0 : Cut2 := pl 1 0
def pl1 : Cut2 := pl 1 24
def plA : Cut2 := pl 2 0

/-- The equal partition's start. -/
def pe (r : Nat) (o : Int) : Cut2 where
  i := 193
  rs := rs0 ++ [(20, 48)] ++ (if r = 2 then [(29, 24)] else [])
  regs := loopR ++ [(.r13, .var 23), (.rax, .var 24)]
  words := pushW
  dirty := frD
  born := if r = 2 then [1, 2] else [1]
  bounds := bd0
  aliases := [(.var 20, 1, 0), (pvA, r, o)]

def pe0 : Cut2 := pe 1 0
def pe1 : Cut2 := pe 1 24
def peA : Cut2 := pe 2 0

/-- `v + 24`, the partitioned slice's start. -/
def vb : Sym := .bin .add .W64 (.var 20) (.lit 24)

/-- The element at the left count `k` (ghost 30), as the turn indexes it. -/
def leftA : Sym := .bin .add .W64 vb (.bin .mul .W64 (x3 (.var 30)) (.lit 8))

/-- A turn's regions: the gap and the next element (region 1); the element at the count region 2, or the gap. -/
def turnRs (same : Bool) : List (Nat × Nat) := rs0 ++ [(31, 48)] ++ (if same then [] else [(36, 24)])

def turnAl (same : Bool) : List (Sym × Nat × Int) := [(.var 44, 1, 24), (leftA, if same then 1 else 2, 0)]

/-- The partition's turn, by `is_less(x, pivot)`. -/
def ml (same : Bool) : Cut2 where
  i := 124
  rs := turnRs same
  regs := loopR ++ [(.rax, vb), (.rsi, .var 30), (.rcx, .var 44), (.rdi, .var 32), (.rdx, .var 33),
    (.r11, .var 34), (.r10, .var 35)]
  words := ancW ++ copyW
  dirty := frD
  born := if same then [1] else [1, 2]
  bounds := bd0
  aliases := turnAl same

def mlS : Cut2 := ml true
def mlA : Cut2 := ml false

/-- The equal partition's turn. -/
def me (same : Bool) : Cut2 where
  i := 223
  rs := turnRs same
  regs := loopR ++ [(.rcx, vb), (.rax, .var 30), (.rdx, .var 44), (.rdi, .var 32), (.rsi, .var 33),
    (.r11, .var 34), (.r10, .var 35)]
  words := pushW ++ copyW
  dirty := frD
  born := if same then [1] else [1, 2]
  bounds := bd0
  aliases := turnAl same

def meS : Cut2 := me true
def meA : Cut2 := me false

/-- The last turn's regions: the gap (region 1); the element at the count region 2, or the gap. -/
def lastRs (same : Bool) : List (Nat × Nat) := rs0 ++ [(31, 24)] ++ (if same then [] else [(36, 24)])

/-- The last turn, on the copy, by `is_less(x, pivot)`. -/
def tl (same : Bool) : Cut2 where
  i := 148
  rs := lastRs same
  regs := loopR ++ [(.rax, vb), (.rsi, .var 30), (.rcx, .var 44), (.rdi, .var 37), (.rdx, .var 33),
    (.r8, .var 38), (.r9, .var 39)]
  words := ancW ++ copyW
  dirty := frD
  born := if same then [1] else [1, 2]
  bounds := bd0
  aliases := turnAl same ++ [(.var 37, 0, 8)]

def tlS : Cut2 := tl true
def tlA : Cut2 := tl false

/-- The equal partition's last turn. -/
def te (same : Bool) : Cut2 where
  i := 247
  rs := lastRs same
  regs := loopR ++ [(.rcx, vb), (.rax, .var 30), (.rdx, .var 44), (.rdi, .var 37), (.rsi, .var 33),
    (.r8, .var 38), (.r9, .var 39)]
  words := pushW ++ copyW
  dirty := frD
  born := if same then [1] else [1, 2]
  bounds := bd0
  aliases := turnAl same ++ [(.var 37, 0, 8)]

def teS : Cut2 := te true
def teA : Cut2 := te false

/-- The element at the count `k` (ghost 30), as the pivot's swap back indexes it. -/
def cntA : Sym := .bin .add .W64 (.var 20) (.bin .mul .W64 (x3 (.var 30)) (.lit 8))

/-- The pivot back to the count, then the call on the left part (returning to `rq`). -/
def fs (zero : Bool) : Cut2 where
  i := 163
  rs := rs0 ++ [(20, 24)] ++ (if zero then [] else [(40, 24)])
  regs := loopR ++ [(.rsi, .var 30)]
  words := ancW
  dirty := frD
  born := if zero then [1] else [1, 2]
  bounds := bd0
  aliases := [(.var 20, 1, 0), (cntA, if zero then 1 else 2, 0)]
  ret := 188

def fs0 : Cut2 := fs true
def fsA : Cut2 := fs false

/-- After the call on the left part: R13 the pivot (ghost 41), R15 the right part (42), RBX its length (43). -/
def rq : Cut2 where
  i := 188
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.r12, .ptr 0 8), (.rbp, .var 22), (.r13, .var 41), (.r15, .var 42), (.rbx, .var 43)]
  words := ancW
  dirty := frD
  bounds := bd0

/-- The equal partition's pivot back to the count, RAX (ghost 30). -/
def fe (zero : Bool) : Cut2 where
  i := 29
  rs := rs0 ++ [(20, 24)] ++ (if zero then [] else [(40, 24)])
  regs := loopR ++ [(.rax, .var 30)]
  words := pushW
  dirty := frD
  born := if zero then [1] else [1, 2]
  bounds := bd0
  aliases := [(.var 20, 1, 0), (cntA, if zero then 1 else 2, 0)]

def fe0 : Cut2 := fe true
def feA : Cut2 := fe false

/-- The cuts' directives. -/
def cuts : List Nat := [lp.i, m3.i, an.i, pl0.i, mlS.i, tlS.i, fs0.i, rq.i, pe0.i, meS.i, teS.i, fe0.i]

end

end ProverAsm.Bus.X64.Sort.QsP
