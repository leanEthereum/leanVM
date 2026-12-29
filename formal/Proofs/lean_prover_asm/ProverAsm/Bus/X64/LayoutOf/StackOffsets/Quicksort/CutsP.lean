module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Cuts

/-!
# `quicksort`'s partition loop: its cuts

The loop from directive 25 (`lp`), above `32` words, `v` at ghost 22 and `n` at ghost 23:

- the limit `0`: eager `drift::sort` (`dc`, its call; `d0`, then the return);
- the pivot: below `64` words the median of three words, after their bounds checks (`md`); from `64`
  `median3_rec` (`m3r`); then `pk`, its word at ghost 26; an ancestor pivot is read (`an`, `an1`);
- the first partition (`pivot_goes_left` false): the unrolled loop's head and first bounds check
  (`a0`, `a1`), its four stores (`q1` to `q4`), the single-word loop (`b0`, `b1`, `q5`), the pivot's
  turn (`pv`); `memcpy` of the left part (`cp1`) and the reversed copy of the right part by sixteen,
  four and one words (`w16`, `w4`, `w1`); the recursion on the right part (`rq`);
- the equal partition (`pivot_goes_left` true, `eq0`): the same (`e0`, `e1`, `r1` to `r4`, `f0` to
  `f2`, `ep`, `cp2`, `x16`, `x4`, `x1`), then the loop on the right part.

A store's address is the scratch or the reversed output, chosen by the comparison, plus the left
count: the cut before it takes the address as a ghost (54) and the slot as a region (ghost 57). A
value the code loads and keeps is a ghost the edge sets. The edges' ghosts (`σ...`) are the leaves'
values.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The loop's frame words: `v` (ghost 22), the ancestor pivot's address (ghost 24), `v + 96`. -/
def wordsL : List Write := words0 ++ [⟨0, 16, 8, .var 22⟩, ⟨0, 32, 8, .var 24⟩, ⟨0, 64, 8, add64 (.var 22) (.lit 96)⟩]

/-- `n / 8`. -/
def nq : Sym := .bin .shr .W64 (.var 23) (.lit 3)

/-- `v`'s word `4 (n / 8)`, the median's second candidate. -/
def vBS : Sym := add64 (.var 22) (.bin .shl .W64 nq (.lit 5))

/-- `v`'s word `7 (n / 8)`, the third. -/
def vCS : Sym := add64 (.var 22) (.bin .mul .W64 nq (.lit 56))

/-- The loop's registers: RBX the scratch, R14 `n` (ghost 23), RBP the limit (ghost 25). -/
def lpRegs : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbx, .var 3), (.r14, .var 23), (.rbp, .var 25)]

/-- The partition loop's head (directive 25): `v`'s candidate pivots `v[0]`, `v[4 (n / 8)]`, `v[7 (n / 8)]` (regions 5 to 7). -/
def lp : Cut2 where
  i := 25
  rs := rs0 ++ [(22, 8), (45, 8), (46, 8)]
  regs := lpRegs
  words := wordsL
  dirty := [(0, 0, 128)]
  born := [5, 6, 7]
  labels := labels0
  ro := ro0
  aliases := clos2 ++ [(.var 22, 5, 0), (vBS, 6, 0), (vCS, 7, 0)]
  ret := 82

/-- The address of `sizes[x]`, `sizes`' pointer read from `c`. -/
def szL (x : Sym) : Sym := add64 (.load 4 0 8) (mul8 x)

/-- After the candidates' bounds checks (below `64` words): their sizes' words (regions 8 to 10); RCX, RDI the first two (ghosts 50, 51). -/
def md : Cut2 where
  i := 47
  rs := lp.rs ++ [(47, 8), (48, 8), (49, 8)]
  regs := lpRegs ++ [(.rax, vBS), (.rdx, vCS), (.rcx, .var 50), (.rdi, .var 51), (.rsi, szLen), (.r9, cAddr)]
  words := wordsL
  dirty := [(0, 0, 128)]
  born := [5, 6, 7]
  labels := labels0
  ro := ro0 ++ [8, 9, 10]
  aliases := lp.aliases ++ [(szL (.var 50), 8, 0), (szL (.var 51), 9, 0), (szL (.load 7 0 8), 10, 0)]
  ret := 82

/-- After `median3_rec` (from `64` words): RAX the pivot's address (ghost 26), R15 `e` (ghost 53). -/
def m3r : Cut2 where
  i := 82
  rs := rs0
  regs := lpRegs ++ [(.r15, .var 53), (.rax, .var 26)]
  words := wordsL
  dirty := [(0, 0, 128)]
  labels := labels0
  ro := ro0
  aliases := clos2 ++ [(.var 53, 3, 0)]

/-- At the limit `0` (directive 606): eager `drift::sort`'s call. -/
def dc : Cut2 where
  i := 606
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 3), (.r14, .var 23)]
  words := wordsL
  dirty := [(0, 0, 128)]
  labels := labels0
  ro := ro0
  aliases := clos2
  ret := 615

/-- After eager `drift::sort` (the limit `0`): the frame. -/
def d0 : Cut2 where
  i := 615
  rs := [(17, 136)]
  regs := [(.rsp, .ptr 0 8)]
  words := pushW
  dirty := [(0, 0, 128)]

/-- The pivot chosen (directive 97): its word at ghost 26 (region 5). -/
def pk : Cut2 where
  i := 97
  rs := rs0 ++ [(26, 8)]
  regs := lpRegs ++ [(.r11, .var 22), (.rax, .var 26), (.r9, cAddr)]
  words := wordsL
  dirty := [(0, 0, 128)]
  born := [5]
  labels := labels0
  ro := ro0
  aliases := clos2 ++ [(.var 26, 5, 0)]
  ret := 270

/-- The limit less one, as the code keeps it in 32 bits. -/
def lim1S : Sym := .bin .sub .W32 (.var 25) (.lit 1)

/-- The pivot's offset in `v`, `8 pp`. -/
def pp8S : Sym := .bin .sub .W64 (.var 26) (.var 22)

/-- The pivot's index `pp`. -/
def ppS : Sym := .bin .shr .W64 pp8S (.lit 3)

/-- The partition's frame words: the limit less one, `8 pp`, the pivot (ghost 28). -/
def wordsP : List Write := wordsL ++ [⟨0, 48, 4, lim1S⟩, ⟨0, 56, 8, pp8S⟩, ⟨0, 72, 8, .var 28⟩]

/-- `wordsP`, and `pp` (`stable_partition`'s `pivot_pos`). -/
def wordsPl : List Write := wordsP ++ [⟨0, 24, 8, ppS⟩]

/-- The first partition's registers: RDX the scan (ghost 30), RCX the reversed output (31), R13 the left count (32), R10 the unrolled or the whole loop's end (33), R8 the scan's end `pp` or `n` (34), RDI the pivot (28), R11 and RSI `sizes`' pointer and length, R9 `c`. -/
def scanR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 3), (.r14, .var 23), (.rdx, .var 30), (.rcx, .var 31), (.r13, .var 32),
    (.r10, .var 33), (.r8, .var 34), (.rdi, .var 28), (.rsi, szLen), (.r11, szPtr), (.r9, cAddr)]

/-- A cut of the first partition (`pivot_goes_left` false). -/
def scanCut (i : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (born ro : List Nat)
    (al : List (Sym × Nat × Int)) : Cut2 where
  i := i
  rs := rs0 ++ rs
  regs := regs
  words := wordsPl
  dirty := [(0, 0, 128)]
  born := born
  labels := labels0
  ro := ro0 ++ ro
  aliases := clos2 ++ al
  ret := 270

/-- The unrolled loop's head (directive 149): the scan's next four words (region 5). -/
def a0 : Cut2 := scanCut 149 [(30, 32)] scanR [5] [] [(.var 30, 5, 0)]

/-- The sizes' words of the four words and of the pivot (regions 6 to 10). -/
def szAl : List (Sym × Nat × Int) :=
  [(sizeAt (.var 35), 6, 0), (sizeAt (.load 5 8 8), 7, 0), (sizeAt (.load 5 16 8), 8, 0),
    (sizeAt (.load 5 24 8), 9, 0), (sizeAt (.var 28), 10, 0)]

/-- The same at a store, the first word's size from region 5: ghost 35 is the stored word, which is
not the first after the first store. -/
def szAlS : List (Sym × Nat × Int) :=
  [(sizeAt (.load 5 0 8), 6, 0), (sizeAt (.load 5 8 8), 7, 0), (sizeAt (.load 5 16 8), 8, 0),
    (sizeAt (.load 5 24 8), 9, 0), (sizeAt (.var 28), 10, 0)]

/-- After the first word's bounds check: RAX the word (ghost 35); the five sizes' words. -/
def a1 : Cut2 := scanCut 153 [(30, 32), (36, 8), (37, 8), (38, 8), (39, 8), (40, 8)]
  (scanR ++ [(.rax, .var 35)]) [5] [6, 7, 8, 9, 10] ((.var 30, 5, 0) :: szAl)

/-- The alias of a store's address `b + 8 i`. -/
def dAl (b i : Sym) (r : Nat) (o : Int) : Sym × Nat × Int := (add64 b (mul8 i), r, o)

/-- A store's registers: the base (ghost 54, the scratch or the reversed output), the index (32), the word's side (55), R15 the pivot's size (56). -/
def sR (base idx bit : Reg64) : List (Reg64 × Sym) :=
  (scanR.filter fun q => q.1 != .r13) ++ [(.rax, .var 35), (base, .var 54), (idx, .var 32), (bit, .var 55)] ++
    (if base == .r15 then [] else [(.r15, .var 56)])

/-- A store of the unrolled loop: the word's slot in the scratch (region 11, ghost 57). -/
def sCut (i : Nat) (base idx bit : Reg64) : Cut2 :=
  scanCut i [(30, 32), (36, 8), (37, 8), (38, 8), (39, 8), (40, 8), (57, 8)]
    (sR base idx bit) [5, 11] [6, 7, 8, 9, 10]
    ((.var 30, 5, 0) :: szAlS ++ [dAl (.var 54) (.var 32) 11 0])

/-- The unrolled loop's four stores (directives 164, 180, 196, 214). -/
def q1 : Cut2 := sCut 164 .r12 .r13 .rbp

def q2 : Cut2 := sCut 180 .r12 .r13 .rbp

def q3 : Cut2 := sCut 196 .r12 .r13 .rbp

def q4 : Cut2 := sCut 214 .r15 .rbp .r12

/-- The single-word loop's head (directive 230): the scan's word (region 5). -/
def b0 : Cut2 := scanCut 230 [(30, 8)] scanR [5] [] [(.var 30, 5, 0)]

/-- After its bounds check: RAX the word (ghost 35), its size's word and the pivot's (regions 6, 7). -/
def b1 : Cut2 := scanCut 234 [(30, 8), (36, 8), (40, 8)] (scanR ++ [(.rax, .var 35)]) [5] [6, 7]
  [(.var 30, 5, 0), (sizeAt (.var 35), 6, 0), (sizeAt (.var 28), 7, 0)]

/-- The single-word loop's store (directive 246): the slot (region 8). -/
def q5 : Cut2 := scanCut 246 [(30, 8), (36, 8), (40, 8), (57, 8)]
  ((scanR.filter fun q => q.1 != .r13) ++ [(.rax, .var 35), (.r15, .var 54), (.r13, .var 32), (.r12, .var 55)]) [5, 8] [6, 7]
  [(.var 30, 5, 0), (sizeAt (.var 35), 6, 0), (sizeAt (.var 28), 7, 0), dAl (.var 54) (.var 32) 8 0]

/-- A call of `memcpy` from `v`'s word at `rdi` from the scratch (ghost 3), `rdx` bytes; RSP the
frame's base. -/
def CpyArgs (S : SState) (rdi rdx : Sym) : Prop :=
  S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some rdi ∧ S.reg .rsi = some (.var 3) ∧
    S.reg .rdx = some rdx

instance (S : SState) (rdi rdx : Sym) : Decidable (CpyArgs S rdi rdx) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The pivot's turn (directive 255): its word (region 5), its slot below the reversed output (region 6). -/
def pv : Cut2 := scanCut 255 [(30, 8), (57, 8)] (scanR.filter fun q => q.1 != .rsi && q.1 != .r11) [5, 6] [] [(.var 30, 5, 0), dAl (.var 31) (.var 32) 6 8]

/-- The registers after the pivot's choice: R11 `v`, RAX the pivot's address, RCX `8 pp`, RDI the pivot, R10 `pp`. -/
def pvR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbx, .var 3), (.r14, .var 23), (.rbp, lim1S), (.r11, .var 22),
  (.rax, .var 26), (.rcx, pp8S), (.rdi, .var 28), (.r9, cAddr), (.r10, ppS)]

/-- An ancestor pivot (directive 109): its word (region 5, read only). -/
def an : Cut2 where
  i := 109
  rs := rs0 ++ [(24, 8)]
  regs := pvR
  words := wordsP
  dirty := [(0, 0, 128)]
  labels := labels0
  ro := ro0 ++ [5]
  aliases := clos2 ++ [(.var 24, 5, 0)]
  ret := 270

/-- After its bounds checks: RAX the ancestor (ghost 58); its size's word and the pivot's (regions 6, 7). -/
def an1 : Cut2 where
  i := 116
  rs := rs0 ++ [(24, 8), (59, 8), (40, 8)]
  regs := (pvR.filter fun q => q.1 != .rax) ++ [(.rax, .var 58), (.rsi, szLen)]
  words := wordsP
  dirty := [(0, 0, 128)]
  labels := labels0
  ro := ro0 ++ [5, 6, 7]
  aliases := clos2 ++ [(.var 24, 5, 0), (szL (.var 58), 6, 0), (szL (.var 28), 7, 0)]
  ret := 270

/-- The equal partition's frame words: `c` in place of `pp`. -/
def wordsPe : List Write := wordsL ++ [⟨0, 48, 4, lim1S⟩, ⟨0, 56, 8, pp8S⟩, ⟨0, 24, 8, cAddr⟩]

/-- The pivot's word, as the second partition reads it again from `v` and `8 pp`. -/
def pvAl : List (Sym × Nat × Int) := [(.var 26, 5, 0), (add64 (.var 22) pp8S, 5, 0)]

/-- The equal partition (directive 365): the pivot's word (region 5). -/
def eq0 : Cut2 where
  i := 365
  rs := rs0 ++ [(26, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 3), (.r14, .var 23), (.r11, .var 22), (.r10, ppS)]
  words := wordsP
  dirty := [(0, 0, 128)]
  born := [5]
  labels := labels0
  ro := ro0
  aliases := clos2 ++ pvAl
  ret := 524

/-- The second partition's registers: R8 the scan (ghost 30), RCX the reversed output (31), R9 the left count (32), R10 the loop's end (33), RDX the scan's end (34), RDI the pivot (28). -/
def scanE : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 3), (.r14, .var 23), (.r8, .var 30), (.rcx, .var 31), (.r9, .var 32),
    (.r10, .var 33), (.rdx, .var 34), (.rdi, .var 28), (.rsi, szLen), (.r11, szPtr)]

/-- A cut of the second partition (`pivot_goes_left` true): the pivot's word (region 5). -/
def eCut (i : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (born ro : List Nat)
    (al : List (Sym × Nat × Int)) : Cut2 where
  i := i
  rs := rs0 ++ [(26, 8)] ++ rs
  regs := regs
  words := wordsPe
  dirty := [(0, 0, 128)]
  born := 5 :: born
  labels := labels0
  ro := ro0 ++ ro
  aliases := clos2 ++ pvAl ++ al
  ret := 524

/-- Its unrolled loop's head (directive 392): the four words (region 6). -/
def e0 : Cut2 := eCut 392 [(30, 32)] scanE [6] [] [(.var 30, 6, 0)]

/-- The sizes' words of the four words and of the pivot (regions 7 to 11). -/
def szAlE : List (Sym × Nat × Int) :=
  [(sizeAt (.var 35), 7, 0), (sizeAt (.load 6 8 8), 8, 0), (sizeAt (.load 6 16 8), 9, 0),
    (sizeAt (.load 6 24 8), 10, 0), (sizeAt (.var 28), 11, 0)]

/-- The same at a store, as `szAlS`. -/
def szAlR : List (Sym × Nat × Int) :=
  [(sizeAt (.load 6 0 8), 7, 0), (sizeAt (.load 6 8 8), 8, 0), (sizeAt (.load 6 16 8), 9, 0),
    (sizeAt (.load 6 24 8), 10, 0), (sizeAt (.var 28), 11, 0)]

/-- After the first bounds check. -/
def e1 : Cut2 := eCut 396 [(30, 32), (36, 8), (37, 8), (38, 8), (39, 8), (40, 8)]
  (scanE ++ [(.rax, .var 35)]) [6] [7, 8, 9, 10, 11] ((.var 30, 6, 0) :: szAlE)

/-- A store's registers, as `sR`. -/
def rR (base idx bit : Reg64) : List (Reg64 × Sym) :=
  (scanE.filter fun q => q.1 != .r9) ++ [(.rax, .var 35), (base, .var 54), (idx, .var 32), (bit, .var 55)] ++
    (if base == .r9 then [] else [(.r15, .var 56)])

/-- A store of the unrolled loop: the slot (region 12). -/
def rCut (i : Nat) (base idx bit : Reg64) : Cut2 :=
  eCut i [(30, 32), (36, 8), (37, 8), (38, 8), (39, 8), (40, 8), (57, 8)]
    (rR base idx bit) [6, 12] [7, 8, 9, 10, 11]
    ((.var 30, 6, 0) :: szAlR ++ [dAl (.var 54) (.var 32) 12 0])

/-- The four stores (directives 407, 423, 439, 457). -/
def r1 : Cut2 := rCut 407 .r12 .r9 .rbp

def r2 : Cut2 := rCut 423 .r12 .r9 .rbp

def r3 : Cut2 := rCut 439 .r12 .r9 .rbp

def r4 : Cut2 := rCut 457 .r9 .r13 .rbp

/-- The single-word loop's head (directive 484). -/
def f0 : Cut2 := eCut 484 [(30, 8)] scanE [6] [] [(.var 30, 6, 0)]

/-- After its bounds check. -/
def f1 : Cut2 := eCut 488 [(30, 8), (36, 8), (40, 8)] (scanE ++ [(.rax, .var 35)]) [6] [7, 8]
  [(.var 30, 6, 0), (sizeAt (.var 35), 7, 0), (sizeAt (.var 28), 8, 0)]

/-- Its store (directive 477). -/
def f2 : Cut2 := eCut 477 [(30, 8), (36, 8), (40, 8), (57, 8)]
  ((scanE.filter fun q => q.1 != .r9) ++ [(.rax, .var 35), (.r15, .var 54), (.r9, .var 32), (.rbp, .var 55)]) [6, 9] [7, 8]
  [(.var 30, 6, 0), (sizeAt (.var 35), 7, 0), (sizeAt (.var 28), 8, 0), dAl (.var 54) (.var 32) 9 0]

/-- The pivot's turn (directive 507): its slot at the left count (region 6). -/
def ep : Cut2 := eCut 507 [(57, 8)] ((scanE.filter fun q => q.1 != .r9 && q.1 != .rdi && q.1 != .rsi && q.1 != .r11) ++ [(.r15, .var 32)]) [6] []
  [(.var 30, 5, 0), dAl (.var 3) (.var 32) 6 0]

/-- `v + 96`. -/
def v96 : Sym := add64 (.var 22) (.lit 96)

/-- A cut of the copies back into `v`. -/
def cpCut (i : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (born : List Nat)
    (al : List (Sym × Nat × Int)) (w : List Write := wordsPl) (ret : Nat := 360) : Cut2 where
  i := i
  rs := rs0 ++ rs
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 3), (.r14, .var 23)] ++ regs
  words := w
  dirty := [(0, 0, 128)]
  born := born
  labels := labels0
  ro := ro0
  aliases := clos2 ++ al
  ret := ret

/-- After `memcpy` of the left part (directive 270). -/
def cp1 : Cut2 := cpCut 270 [] [(.r13, .var 32), (.r15, .var 22)] [] []

/-- The copies' registers: R13 the left count, R11 `v`, RSI the right part's length (ghost 66), R10 `pp`. -/
def cpR : List (Reg64 × Sym) := [(.r13, .var 32), (.r11, .var 22), (.rsi, .var 66), (.r10, ppS)]

/-- The reversed copy by sixteen words (directive 296): 128 bytes of the scratch (region 5) to 128 of `v` (region 6). -/
def w16 : Cut2 := cpCut 296 [(67, 128), (68, 128)]
  (cpR ++ [(.rax, .var 65), (.rcx, .var 64), (.rdx, .var 63), (.rdi, .var 61), (.r8, .var 62)]) [5, 6]
  [(add64 (.var 61) (mul8 (.var 62)), 5, 96), (.var 63, 6, 96)]

/-- By four words (directive 323). -/
def w4 : Cut2 := cpCut 323 [(67, 32), (68, 32)]
  (cpR ++ [(.rax, .var 65), (.rcx, .var 62), (.rdx, .var 63), (.rdi, .var 61)]) [5, 6]
  [(.var 61, 5, 0), (add64 (.var 63) (mul8 (.var 62)), 6, 0)]

/-- By one word (directive 338). -/
def w1 : Cut2 := cpCut 338 [(67, 8), (68, 8)]
  (cpR ++ [(.rcx, .var 62), (.rdx, .var 61)]) [5, 6]
  [(.var 61, 5, 0), (add64 (.var 22) (mul8 (.var 62)), 6, 0)]

/-- After the recursion on the right part (directive 360). -/
def rq : Cut2 := cpCut 360 [] [(.r13, .var 32), (.rbp, lim1S)] [] [] wordsP

/-- After `memcpy` of the equal partition's left part (directive 524). -/
def cp2 : Cut2 := cpCut 524 [] [(.r12, .var 22), (.r15, .var 32)] [] [] wordsPe 524

/-- Its copies' registers: R12 `v`, R15 the left count, R13 the right part's length (ghost 66), RBP its start (69). -/
def cpR2 : List (Reg64 × Sym) := [(.r12, .var 22), (.r15, .var 32), (.r13, .var 66), (.rbp, .var 69)]

/-- Its reversed copy by sixteen words (directive 548). -/
def x16 : Cut2 := cpCut 548 [(67, 128), (68, 128)]
  (cpR2 ++ [(.rax, .var 65), (.rcx, .var 64), (.rdx, .var 63), (.rsi, .var 61), (.rdi, .var 62)]) [5, 6]
  [(add64 (.var 61) (mul8 (.var 62)), 5, 96), (.var 63, 6, 96)] wordsPe 524

/-- By four words (directive 574). -/
def x4 : Cut2 := cpCut 574 [(67, 32), (68, 32)]
  (cpR2 ++ [(.rax, .var 65), (.rcx, .var 62), (.rdx, .var 61)]) [5, 6]
  [(.var 61, 5, 0), (add64 (.var 69) (mul8 (.var 62)), 6, 0)] wordsPe 524

/-- By one word (directive 590). -/
def x1 : Cut2 := cpCut 590 [(67, 8), (68, 8)]
  (cpR2 ++ [(.rcx, .var 62), (.rax, .var 61)]) [5, 6]
  [(.var 61, 5, 0), (add64 (.var 22) (mul8 (.var 62)), 6, 0)] wordsPe 524

/-! ## The edges' ghosts -/

def σC2Lp : List (Nat × Sym) := [(22, (.var 5)), (23, (.var 4)), (24, (.var 9)), (25,
    (.un (NativeRustcX64.UnOp.trunc) .W32 (.var 8))), (45, (.bin .add .W64 (.var 5) (.bin .shl .W64 (.bin .shr .W64
    (.var 4) (.lit 3)) (.lit 5)))), (46, (.bin .add .W64 (.var 5) (.bin .mul .W64 (.bin .shr .W64 (.var 4) (.lit 3))
    (.lit 56))))]

def σLpM3 : List (Nat × Sym) := [(53, (.load 2 0 8))]

def σLpMd : List (Nat × Sym) := [(42, (.load 3 0 8)), (44, (.load 4 8 8)), (47, (.bin .add .W64 (.load 4 0 8) (.bin .mul .W64 (.load 5 0 8) (.lit 8)))), (48, (.bin .add .W64 (.load 4 0 8) (.bin .mul .W64 (.load 6 0 8) (.lit 8)))), (49, (.bin .add .W64 (.load 4 0 8) (.bin .mul .W64 (.load 7 0 8) (.lit 8)))), (50, (.load 5 0 8)), (51, (.load 6 0 8))]

def σMdPk1 : List (Nat × Sym) := [(26, (.ite (.not (.cmp .eq .W8 (.bin .xor .W8 (.ite (.not (.cmp .eq .W64 (.load 9 0 8) (.load 8 0 8))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 9 0 8) (.load 8 0 8)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 50) (.var 51)) (.lit 1) (.lit 0))))) (.ite (.cmp .eq .W64 (.load 10 0 8) (.load 9 0 8)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 51) (.load 7 0 8)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 10 0 8) (.load 9 0 8)) (.lit 1) (.lit 0)))))) (.lit 0))) (.bin .add .W64 (.var 22) (.bin .mul .W64 (.bin .shr .W64 (.var 23) (.lit 3)) (.lit 56))) (.bin .add .W64 (.var 22) (.bin .shl .W64 (.bin .shr .W64 (.var 23) (.lit 3)) (.lit 5))))), (25, (.un (NativeRustcX64.UnOp.trunc) .W32 (.var 25)))]

def σMdPk2 : List (Nat × Sym) := [(26, (.var 22)), (25, (.un (NativeRustcX64.UnOp.trunc) .W32 (.var 25)))]

def σM3Pk : List (Nat × Sym) := [(42, (.load 3 0 8))]

def σPkAn : List (Nat × Sym) := [(28, (.load 5 0 8))]

def σPkA0 : List (Nat × Sym) := [(28, (.load 5 0 8)), (43, (.load 4 0 8)), (44, (.load 4 8 8)), (30, (.var 22)), (31, (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 23) (.lit 8)))), (32, (.lit 0)), (33, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.ite (.not (.cmp .ult .W64 (.bin .shr .W64 (.bin .sub .W64 (.var 26) (.var 22)) (.lit 3)) (.lit 3))) (.bin .sub .W64 (.bin .shr .W64 (.bin .sub .W64 (.var 26) (.var 22)) (.lit 3)) (.lit 3)) (.lit 0)) (.lit 8)))), (34, (.bin .shr .W64 (.bin .sub .W64 (.var 26) (.var 22)) (.lit 3)))]

def σPkB0 : List (Nat × Sym) := [(28, (.load 5 0 8)), (43, (.load 4 0 8)), (44, (.load 4 8 8)), (30, (.var 22)), (31, (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 23) (.lit 8)))), (32, (.lit 0)), (33, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.bin .shr .W64 (.bin .sub .W64 (.var 26) (.var 22)) (.lit 3)) (.lit 8)))), (34, (.bin .shr .W64 (.bin .sub .W64 (.var 26) (.var 22)) (.lit 3)))]

def σPkPv : List (Nat × Sym) := [(28, (.load 5 0 8)), (43, (.load 4 0 8)), (44, (.load 4 8 8)), (57,
    (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 23) (.lit 8))) (.bin .mul .W64
    (.lit 0) (.lit 8))) (.lit 18446744073709551608))), (30, (.var 22)), (31,
    (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 23) (.lit 8)))), (32, (.lit 0)), (33,
    (.bin .add .W64 (.var 22) (.bin .mul .W64 (.bin .shr .W64 (.bin .sub .W64 (.var 26) (.var 22)) (.lit 3))
    (.lit 8)))), (34, (.bin .shr .W64 (.bin .sub .W64 (.var 26) (.var 22)) (.lit 3)))]

def σAnAn1 : List (Nat × Sym) := [(58, (.load 5 0 8)), (43, (.load 4 0 8)), (44, (.load 4 8 8)), (59,
    (.bin .add .W64 (.load 4 0 8) (.bin .mul .W64 (.load 5 0 8) (.lit 8)))), (40,
    (.bin .add .W64 (.load 4 0 8) (.bin .mul .W64 (.var 28) (.lit 8))))]

def σAn1A0 : List (Nat × Sym) := [(43, (.load 4 0 8)), (44, (.load 4 8 8)), (30, (.var 22)), (31, (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 23) (.lit 8)))), (32, (.lit 0)), (33, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.ite (.not (.cmp .ult .W64 (.bin .shr .W64 (.bin .sub .W64 (.var 26) (.var 22)) (.lit 3)) (.lit 3))) (.bin .sub .W64 (.bin .shr .W64 (.bin .sub .W64 (.var 26) (.var 22)) (.lit 3)) (.lit 3)) (.lit 0)) (.lit 8)))), (34, (.bin .shr .W64 (.bin .sub .W64 (.var 26) (.var 22)) (.lit 3)))]

def σAn1B0 : List (Nat × Sym) := [(43, (.load 4 0 8)), (44, (.load 4 8 8)), (30, (.var 22)), (31, (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 23) (.lit 8)))), (32, (.lit 0)), (33, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.bin .shr .W64 (.bin .sub .W64 (.var 26) (.var 22)) (.lit 3)) (.lit 8)))), (34, (.bin .shr .W64 (.bin .sub .W64 (.var 26) (.var 22)) (.lit 3)))]

def σAn1Pv : List (Nat × Sym) := [(43, (.load 4 0 8)), (44, (.load 4 8 8)), (57,
    (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 23) (.lit 8))) (.bin .mul .W64
    (.lit 0) (.lit 8))) (.lit 18446744073709551608))), (30, (.var 22)), (31,
    (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 23) (.lit 8)))), (32, (.lit 0)), (33,
    (.bin .add .W64 (.var 22) (.bin .mul .W64 (.bin .shr .W64 (.bin .sub .W64 (.var 26) (.var 22)) (.lit 3))
    (.lit 8)))), (34, (.bin .shr .W64 (.bin .sub .W64 (.var 26) (.var 22)) (.lit 3)))]

def σA0A1 : List (Nat × Sym) := [(35, (.load 5 0 8)), (36, (.bin .add .W64 (.var 43) (.bin .mul .W64 (.load 5 0 8) (.lit 8)))), (37, (.bin .add .W64 (.var 43) (.bin .mul .W64 (.load 5 8 8) (.lit 8)))), (38, (.bin .add .W64 (.var 43) (.bin .mul .W64 (.load 5 16 8) (.lit 8)))), (39, (.bin .add .W64 (.var 43) (.bin .mul .W64 (.load 5 24 8) (.lit 8)))), (40, (.bin .add .W64 (.var 43) (.bin .mul .W64 (.var 28) (.lit 8))))]

def σA1Q1 : List (Nat × Sym) := [(56, (.load 10 0 8)), (35, (.var 35)), (54, (.ite (.not (.cmp .eq .W8 (.bin .and .W8 (.ite (.cmp .eq .W64 (.load 10 0 8) (.load 6 0 8)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 35) (.var 28)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 10 0 8) (.load 6 0 8)) (.lit 1) (.lit 0))))) (.ite (.cmp .eq .W64 (.load 10 0 8) (.load 6 0 8)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 35) (.var 28)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 10 0 8) (.load 6 0 8)) (.lit 1) (.lit 0)))))) (.lit 0))) (.var 3) (.bin .add .W64 (.var 31) (.lit 18446744073709551608)))), (55, (.ite (.cmp .eq .W64 (.load 10 0 8) (.load 6 0 8)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 35) (.var 28)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 10 0 8) (.load 6 0 8)) (.lit 1) (.lit 0)))))), (32, (.var 32)), (31, (.var 31)), (57, (.bin .add .W64 (.ite (.not (.cmp .eq .W8 (.bin .and .W8 (.ite (.cmp .eq .W64 (.load 10 0 8) (.load 6 0 8)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 35) (.var 28)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 10 0 8) (.load 6 0 8)) (.lit 1) (.lit 0))))) (.ite (.cmp .eq .W64 (.load 10 0 8) (.load 6 0 8)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 35) (.var 28)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 10 0 8) (.load 6 0 8)) (.lit 1) (.lit 0)))))) (.lit 0))) (.var 3) (.bin .add .W64 (.var 31) (.lit 18446744073709551608))) (.bin .mul .W64 (.var 32) (.lit 8))))]

def σQ1Q2 : List (Nat × Sym) := [(35, (.load 5 8 8)), (54, (.ite (.not (.cmp .eq .W8 (.bin .and .W8 (.ite (.not (.cmp .eq .W64 (.var 56) (.load 7 0 8))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 56) (.load 7 0 8)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 5 8 8) (.var 28)) (.lit 1) (.lit 0))))) (.ite (.not (.cmp .eq .W64 (.var 56) (.load 7 0 8))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 56) (.load 7 0 8)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 5 8 8) (.var 28)) (.lit 1) (.lit 0)))))) (.lit 0))) (.var 3) (.bin .add .W64 (.var 31) (.lit 18446744073709551600)))), (55, (.ite (.not (.cmp .eq .W64 (.var 56) (.load 7 0 8))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 56) (.load 7 0 8)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 5 8 8) (.var 28)) (.lit 1) (.lit 0)))))), (32, (.bin .add .W64 (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55)) (.var 32))), (31, (.var 31)), (57, (.bin .add .W64 (.ite (.not (.cmp .eq .W8 (.bin .and .W8 (.ite (.not (.cmp .eq .W64 (.var 56) (.load 7 0 8))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 56) (.load 7 0 8)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 5 8 8) (.var 28)) (.lit 1) (.lit 0))))) (.ite (.not (.cmp .eq .W64 (.var 56) (.load 7 0 8))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 56) (.load 7 0 8)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 5 8 8) (.var 28)) (.lit 1) (.lit 0)))))) (.lit 0))) (.var 3) (.bin .add .W64 (.var 31) (.lit 18446744073709551600))) (.bin .mul .W64 (.bin .add .W64 (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55)) (.var 32)) (.lit 8))))]

def σQ2Q3 : List (Nat × Sym) := [(35, (.load 5 16 8)), (54, (.ite (.not (.cmp .eq .W8 (.bin .and .W8 (.ite (.not (.cmp .eq .W64 (.var 56) (.load 8 0 8))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 56) (.load 8 0 8)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 5 16 8) (.var 28)) (.lit 1) (.lit 0))))) (.ite (.not (.cmp .eq .W64 (.var 56) (.load 8 0 8))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 56) (.load 8 0 8)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 5 16 8) (.var 28)) (.lit 1) (.lit 0)))))) (.lit 0))) (.var 3) (.bin .add .W64 (.var 31) (.lit 18446744073709551592)))), (55, (.ite (.not (.cmp .eq .W64 (.var 56) (.load 8 0 8))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 56) (.load 8 0 8)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 5 16 8) (.var 28)) (.lit 1) (.lit 0)))))), (32, (.bin .add .W64 (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55)) (.var 32))), (31, (.var 31)), (57, (.bin .add .W64 (.ite (.not (.cmp .eq .W8 (.bin .and .W8 (.ite (.not (.cmp .eq .W64 (.var 56) (.load 8 0 8))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 56) (.load 8 0 8)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 5 16 8) (.var 28)) (.lit 1) (.lit 0))))) (.ite (.not (.cmp .eq .W64 (.var 56) (.load 8 0 8))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 56) (.load 8 0 8)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 5 16 8) (.var 28)) (.lit 1) (.lit 0)))))) (.lit 0))) (.var 3) (.bin .add .W64 (.var 31) (.lit 18446744073709551592))) (.bin .mul .W64 (.bin .add .W64 (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55)) (.var 32)) (.lit 8))))]

def σQ3Q4 : List (Nat × Sym) := [(35, (.load 5 24 8)), (54, (.ite (.not (.cmp .eq .W8 (.bin .and .W8 (.ite (.not (.cmp .eq .W64 (.var 56) (.load 9 0 8))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 56) (.load 9 0 8)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 5 24 8) (.var 28)) (.lit 1) (.lit 0))))) (.ite (.not (.cmp .eq .W64 (.var 56) (.load 9 0 8))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 56) (.load 9 0 8)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 5 24 8) (.var 28)) (.lit 1) (.lit 0)))))) (.lit 0))) (.var 3) (.bin .add .W64 (.lit 18446744073709551584) (.var 31)))), (55, (.ite (.not (.cmp .eq .W64 (.var 56) (.load 9 0 8))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 56) (.load 9 0 8)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 5 24 8) (.var 28)) (.lit 1) (.lit 0)))))), (32, (.bin .add .W64 (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55)) (.var 32))), (31, (.bin .add .W64 (.lit 18446744073709551584) (.var 31))), (57, (.bin .add .W64 (.ite (.not (.cmp .eq .W8 (.bin .and .W8 (.ite (.not (.cmp .eq .W64 (.var 56) (.load 9 0 8))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 56) (.load 9 0 8)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 5 24 8) (.var 28)) (.lit 1) (.lit 0))))) (.ite (.not (.cmp .eq .W64 (.var 56) (.load 9 0 8))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 56) (.load 9 0 8)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 5 24 8) (.var 28)) (.lit 1) (.lit 0)))))) (.lit 0))) (.var 3) (.bin .add .W64 (.lit 18446744073709551584) (.var 31))) (.bin .mul .W64 (.bin .add .W64 (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55)) (.var 32)) (.lit 8))))]

def σQ4A0 : List (Nat × Sym) := [(30, (.bin .add .W64 (.lit 32) (.var 30))), (32, (.bin .add .W64 (.var 32) (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55)))), (31, (.var 31))]

def σQ4Cp1 : List (Nat × Sym) := [(32, (.bin .add .W64 (.var 32) (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55))))]

def σQ4Pv : List (Nat × Sym) := [(57, (.bin .add .W64 (.bin .add .W64 (.var 31) (.bin .mul .W64 (.bin .add .W64 (.var 32) (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55))) (.lit 8))) (.lit 18446744073709551608))), (30, (.bin .add .W64 (.lit 32) (.var 30))), (32, (.bin .add .W64 (.var 32) (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55)))), (31, (.var 31)), (33, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 34) (.lit 8))))]

def σQ4B0 : List (Nat × Sym) := [(43, (.load 4 0 8)), (44, (.load 4 8 8)), (30, (.bin .add .W64 (.lit 32) (.var 30))), (32, (.bin .add .W64 (.var 32) (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55)))), (31, (.var 31)), (33, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 34) (.lit 8))))]

def σB0B1 : List (Nat × Sym) := [(35, (.load 5 0 8)), (36, (.bin .add .W64 (.var 43) (.bin .mul .W64 (.load 5 0 8) (.lit 8)))), (40, (.bin .add .W64 (.var 43) (.bin .mul .W64 (.var 28) (.lit 8))))]

def σB1Q5 : List (Nat × Sym) := [(54, (.ite (.not (.cmp .eq .W8 (.bin .and .W8 (.ite (.cmp .eq .W64 (.load 7 0 8) (.load 6 0 8)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 35) (.var 28)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 7 0 8) (.load 6 0 8)) (.lit 1) (.lit 0))))) (.ite (.cmp .eq .W64 (.load 7 0 8) (.load 6 0 8)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 35) (.var 28)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 7 0 8) (.load 6 0 8)) (.lit 1) (.lit 0)))))) (.lit 0))) (.var 3) (.bin .add .W64 (.lit 18446744073709551608) (.var 31)))), (55, (.ite (.cmp .eq .W64 (.load 7 0 8) (.load 6 0 8)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 35) (.var 28)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 7 0 8) (.load 6 0 8)) (.lit 1) (.lit 0)))))), (31, (.bin .add .W64 (.lit 18446744073709551608) (.var 31))), (57, (.bin .add .W64 (.ite (.not (.cmp .eq .W8 (.bin .and .W8 (.ite (.cmp .eq .W64 (.load 7 0 8) (.load 6 0 8)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 35) (.var 28)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 7 0 8) (.load 6 0 8)) (.lit 1) (.lit 0))))) (.ite (.cmp .eq .W64 (.load 7 0 8) (.load 6 0 8)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 35) (.var 28)) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 7 0 8) (.load 6 0 8)) (.lit 1) (.lit 0)))))) (.lit 0))) (.var 3) (.bin .add .W64 (.lit 18446744073709551608) (.var 31))) (.bin .mul .W64 (.var 32) (.lit 8))))]

def σQ5B0 : List (Nat × Sym) := [(30, (.bin .add .W64 (.lit 8) (.var 30))), (32, (.bin .add .W64 (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55)) (.var 32))), (31, (.var 31))]

def σQ5Cp1 : List (Nat × Sym) := [(32, (.bin .add .W64 (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55)) (.var 32)))]

def σQ5Pv : List (Nat × Sym) := [(57, (.bin .add .W64 (.bin .add .W64 (.var 31) (.bin .mul .W64 (.bin .add .W64 (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55)) (.var 32)) (.lit 8))) (.lit 18446744073709551608))), (30, (.bin .add .W64 (.lit 8) (.var 30))), (32, (.bin .add .W64 (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55)) (.var 32))), (31, (.var 31))]

def σPvPv : List (Nat × Sym) := [(57, (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 18446744073709551608) (.var 31)) (.bin .mul .W64 (.var 32) (.lit 8))) (.lit 18446744073709551608))), (30, (.bin .add .W64 (.lit 8) (.var 30))), (31, (.bin .add .W64 (.lit 18446744073709551608) (.var 31))), (33, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 23) (.lit 8)))), (34, (.var 23))]

def σPvB0 : List (Nat × Sym) := [(43, (.load 4 0 8)), (44, (.load 4 8 8)), (30, (.bin .add .W64 (.lit 8) (.var 30))), (31, (.bin .add .W64 (.lit 18446744073709551608) (.var 31))), (33, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 23) (.lit 8)))), (34, (.var 23))]

def σPvA0 : List (Nat × Sym) := [(43, (.load 4 0 8)), (44, (.load 4 8 8)), (30, (.bin .add .W64 (.lit 8) (.var 30))), (31, (.bin .add .W64 (.lit 18446744073709551608) (.var 31))), (33, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.ite (.not (.cmp .ult .W64 (.var 23) (.lit 3))) (.bin .sub .W64 (.var 23) (.lit 3)) (.lit 0)) (.lit 8)))), (34, (.var 23))]

def σEq0E0 : List (Nat × Sym) := [(42, (.load 3 0 8)), (30, (.var 22)), (31, (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 23) (.lit 8)))), (32, (.lit 0)), (33, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.ite (.not (.cmp .ult .W64 (.bin .shr .W64 (.bin .sub .W64 (.var 26) (.var 22)) (.lit 3)) (.lit 3))) (.bin .sub .W64 (.bin .shr .W64 (.bin .sub .W64 (.var 26) (.var 22)) (.lit 3)) (.lit 3)) (.lit 0)) (.lit 8)))), (34, (.bin .shr .W64 (.bin .sub .W64 (.var 26) (.var 22)) (.lit 3))), (28, (.load 5 0 8)), (43, (.load 4 0 8)), (44, (.load 4 8 8))]

def σEq0F0 : List (Nat × Sym) := [(42, (.load 3 0 8)), (30, (.var 22)), (31, (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 23) (.lit 8)))), (32, (.lit 0)), (33, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.bin .shr .W64 (.bin .sub .W64 (.var 26) (.var 22)) (.lit 3)) (.lit 8)))), (34, (.bin .shr .W64 (.bin .sub .W64 (.var 26) (.var 22)) (.lit 3))), (28, (.load 5 0 8)), (43, (.load 4 0 8)), (44, (.load 4 8 8))]

def σEq0Ep : List (Nat × Sym) := [(42, (.load 3 0 8)), (57, (.bin .add .W64 (.var 3) (.bin .mul .W64 (.lit 0) (.lit 8)))), (30, (.var 22)), (31, (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 23) (.lit 8)))), (32, (.lit 0)), (33, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.bin .shr .W64 (.bin .sub .W64 (.var 26) (.var 22)) (.lit 3)) (.lit 8)))), (34, (.bin .shr .W64 (.bin .sub .W64 (.var 26) (.var 22)) (.lit 3)))]

def σE0E1 : List (Nat × Sym) := [(35, (.load 6 0 8)), (36, (.bin .add .W64 (.var 43) (.bin .mul .W64 (.load 6 0 8) (.lit 8)))), (37, (.bin .add .W64 (.var 43) (.bin .mul .W64 (.load 6 8 8) (.lit 8)))), (38, (.bin .add .W64 (.var 43) (.bin .mul .W64 (.load 6 16 8) (.lit 8)))), (39, (.bin .add .W64 (.var 43) (.bin .mul .W64 (.load 6 24 8) (.lit 8)))), (40, (.bin .add .W64 (.var 43) (.bin .mul .W64 (.var 28) (.lit 8))))]

def σE1R1 : List (Nat × Sym) := [(56, (.load 11 0 8)), (35, (.var 35)), (54, (.ite (.not (.cmp .eq .W8 (.bin .and .W8 (.ite (.not (.cmp .eq .W64 (.load 7 0 8) (.load 11 0 8))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 7 0 8) (.load 11 0 8))) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.var 28) (.var 35))) (.lit 1) (.lit 0))))) (.ite (.not (.cmp .eq .W64 (.load 7 0 8) (.load 11 0 8))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 7 0 8) (.load 11 0 8))) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.var 28) (.var 35))) (.lit 1) (.lit 0)))))) (.lit 0))) (.var 3) (.bin .add .W64 (.var 31) (.lit 18446744073709551608)))), (55, (.ite (.not (.cmp .eq .W64 (.load 7 0 8) (.load 11 0 8))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 7 0 8) (.load 11 0 8))) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.var 28) (.var 35))) (.lit 1) (.lit 0)))))), (32, (.var 32)), (31, (.var 31)), (57, (.bin .add .W64 (.ite (.not (.cmp .eq .W8 (.bin .and .W8 (.ite (.not (.cmp .eq .W64 (.load 7 0 8) (.load 11 0 8))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 7 0 8) (.load 11 0 8))) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.var 28) (.var 35))) (.lit 1) (.lit 0))))) (.ite (.not (.cmp .eq .W64 (.load 7 0 8) (.load 11 0 8))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 7 0 8) (.load 11 0 8))) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.var 28) (.var 35))) (.lit 1) (.lit 0)))))) (.lit 0))) (.var 3) (.bin .add .W64 (.var 31) (.lit 18446744073709551608))) (.bin .mul .W64 (.var 32) (.lit 8))))]

def σR1R2 : List (Nat × Sym) := [(35, (.load 6 8 8)), (54, (.ite (.not (.cmp .eq .W8 (.bin .and .W8 (.ite (.cmp .eq .W64 (.load 8 0 8) (.var 56)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.var 28) (.load 6 8 8))) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 8 0 8) (.var 56))) (.lit 1) (.lit 0))))) (.ite (.cmp .eq .W64 (.load 8 0 8) (.var 56)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.var 28) (.load 6 8 8))) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 8 0 8) (.var 56))) (.lit 1) (.lit 0)))))) (.lit 0))) (.var 3) (.bin .add .W64 (.var 31) (.lit 18446744073709551600)))), (55, (.ite (.cmp .eq .W64 (.load 8 0 8) (.var 56)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.var 28) (.load 6 8 8))) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 8 0 8) (.var 56))) (.lit 1) (.lit 0)))))), (32, (.bin .add .W64 (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55)) (.var 32))), (31, (.var 31)), (57, (.bin .add .W64 (.ite (.not (.cmp .eq .W8 (.bin .and .W8 (.ite (.cmp .eq .W64 (.load 8 0 8) (.var 56)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.var 28) (.load 6 8 8))) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 8 0 8) (.var 56))) (.lit 1) (.lit 0))))) (.ite (.cmp .eq .W64 (.load 8 0 8) (.var 56)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.var 28) (.load 6 8 8))) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 8 0 8) (.var 56))) (.lit 1) (.lit 0)))))) (.lit 0))) (.var 3) (.bin .add .W64 (.var 31) (.lit 18446744073709551600))) (.bin .mul .W64 (.bin .add .W64 (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55)) (.var 32)) (.lit 8))))]

def σR2R3 : List (Nat × Sym) := [(35, (.load 6 16 8)), (54, (.ite (.not (.cmp .eq .W8 (.bin .and .W8 (.ite (.cmp .eq .W64 (.load 9 0 8) (.var 56)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.var 28) (.load 6 16 8))) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 9 0 8) (.var 56))) (.lit 1) (.lit 0))))) (.ite (.cmp .eq .W64 (.load 9 0 8) (.var 56)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.var 28) (.load 6 16 8))) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 9 0 8) (.var 56))) (.lit 1) (.lit 0)))))) (.lit 0))) (.var 3) (.bin .add .W64 (.var 31) (.lit 18446744073709551592)))), (55, (.ite (.cmp .eq .W64 (.load 9 0 8) (.var 56)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.var 28) (.load 6 16 8))) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 9 0 8) (.var 56))) (.lit 1) (.lit 0)))))), (32, (.bin .add .W64 (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55)) (.var 32))), (31, (.var 31)), (57, (.bin .add .W64 (.ite (.not (.cmp .eq .W8 (.bin .and .W8 (.ite (.cmp .eq .W64 (.load 9 0 8) (.var 56)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.var 28) (.load 6 16 8))) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 9 0 8) (.var 56))) (.lit 1) (.lit 0))))) (.ite (.cmp .eq .W64 (.load 9 0 8) (.var 56)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.var 28) (.load 6 16 8))) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 9 0 8) (.var 56))) (.lit 1) (.lit 0)))))) (.lit 0))) (.var 3) (.bin .add .W64 (.var 31) (.lit 18446744073709551592))) (.bin .mul .W64 (.bin .add .W64 (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55)) (.var 32)) (.lit 8))))]

def σR3R4 : List (Nat × Sym) := [(35, (.load 6 24 8)), (54, (.ite (.not (.cmp .eq .W8 (.bin .and .W8 (.ite (.cmp .eq .W64 (.load 10 0 8) (.var 56)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.var 28) (.load 6 24 8))) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 10 0 8) (.var 56))) (.lit 1) (.lit 0))))) (.ite (.cmp .eq .W64 (.load 10 0 8) (.var 56)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.var 28) (.load 6 24 8))) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 10 0 8) (.var 56))) (.lit 1) (.lit 0)))))) (.lit 0))) (.var 3) (.bin .add .W64 (.lit 18446744073709551584) (.var 31)))), (55, (.ite (.cmp .eq .W64 (.load 10 0 8) (.var 56)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.var 28) (.load 6 24 8))) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 10 0 8) (.var 56))) (.lit 1) (.lit 0)))))), (32, (.bin .add .W64 (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55)) (.var 32))), (31, (.bin .add .W64 (.lit 18446744073709551584) (.var 31))), (57, (.bin .add .W64 (.ite (.not (.cmp .eq .W8 (.bin .and .W8 (.ite (.cmp .eq .W64 (.load 10 0 8) (.var 56)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.var 28) (.load 6 24 8))) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 10 0 8) (.var 56))) (.lit 1) (.lit 0))))) (.ite (.cmp .eq .W64 (.load 10 0 8) (.var 56)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.var 28) (.load 6 24 8))) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 10 0 8) (.var 56))) (.lit 1) (.lit 0)))))) (.lit 0))) (.var 3) (.bin .add .W64 (.lit 18446744073709551584) (.var 31))) (.bin .mul .W64 (.bin .add .W64 (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55)) (.var 32)) (.lit 8))))]

def σR4E0 : List (Nat × Sym) := [(30, (.bin .add .W64 (.lit 32) (.var 30))), (31, (.var 31)), (32, (.bin .add .W64 (.var 32) (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55)))), (33, (.var 33)), (34, (.var 34))]

def σR4Cp2 : List (Nat × Sym) := [(32, (.bin .add .W64 (.var 32) (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55))))]

def σR4Ep : List (Nat × Sym) := [(57, (.bin .add .W64 (.var 3) (.bin .mul .W64 (.bin .add .W64 (.var 32) (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55))) (.lit 8)))), (30, (.bin .add .W64 (.lit 32) (.var 30))), (31, (.var 31)), (32, (.bin .add .W64 (.var 32) (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55)))), (33, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 34) (.lit 8)))), (34, (.var 34))]

def σR4F0 : List (Nat × Sym) := [(30, (.bin .add .W64 (.lit 32) (.var 30))), (31, (.var 31)), (32, (.bin .add .W64 (.var 32) (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55)))), (33, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 34) (.lit 8)))), (34, (.var 34)), (28, (.load 5 0 8)), (43, (.load 4 0 8)), (44, (.load 4 8 8))]

def σF0F1 : List (Nat × Sym) := [(35, (.load 6 0 8)), (36, (.bin .add .W64 (.var 43) (.bin .mul .W64 (.load 6 0 8) (.lit 8)))), (40, (.bin .add .W64 (.var 43) (.bin .mul .W64 (.var 28) (.lit 8))))]

def σF1F20 : List (Nat × Sym) := [(54, (.var 3)), (55, (.ite (.cmp .eq .W64 (.load 7 0 8) (.load 8 0 8)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.var 28) (.var 35))) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 7 0 8) (.load 8 0 8))) (.lit 1) (.lit 0)))))), (31, (.bin .add .W64 (.lit 18446744073709551608) (.var 31))), (57, (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 32) (.lit 8))))]

def σF1F21 : List (Nat × Sym) := [(54, (.bin .add .W64 (.lit 18446744073709551608) (.var 31))), (55, (.ite (.cmp .eq .W64 (.load 7 0 8) (.load 8 0 8)) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.var 28) (.var 35))) (.lit 1) (.lit 0)))) (.un (NativeRustcX64.UnOp.trunc) .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.load 7 0 8) (.load 8 0 8))) (.lit 1) (.lit 0)))))), (31, (.bin .add .W64 (.lit 18446744073709551608) (.var 31))), (57, (.bin .add .W64 (.bin .add .W64 (.lit 18446744073709551608) (.var 31)) (.bin .mul .W64 (.var 32) (.lit 8))))]

def σF2Cp2 : List (Nat × Sym) := [(32, (.bin .add .W64 (.var 32) (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55))))]

def σF2Ep : List (Nat × Sym) := [(57, (.bin .add .W64 (.var 3) (.bin .mul .W64 (.bin .add .W64 (.var 32) (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55))) (.lit 8)))), (30, (.bin .add .W64 (.lit 8) (.var 30))), (32, (.bin .add .W64 (.var 32) (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55)))), (33, (.var 33))]

def σF2F0 : List (Nat × Sym) := [(30, (.bin .add .W64 (.lit 8) (.var 30))), (32, (.bin .add .W64 (.var 32) (.un (NativeRustcX64.UnOp.zext (Width.W8)) .W32 (.var 55))))]

def σEpCp2 : List (Nat × Sym) := [(32, (.bin .add .W64 (.var 32) (.lit 1)))]

def σEpEp : List (Nat × Sym) := [(57, (.bin .add .W64 (.var 3) (.bin .mul .W64 (.bin .add .W64 (.var 32) (.lit 1)) (.lit 8)))), (30, (.bin .add .W64 (.lit 8) (.var 30))), (31, (.bin .add .W64 (.lit 18446744073709551608) (.var 31))), (32, (.bin .add .W64 (.var 32) (.lit 1))), (33, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 23) (.lit 8)))), (34, (.var 23))]

def σEpF0 : List (Nat × Sym) := [(30, (.bin .add .W64 (.lit 8) (.var 30))), (31, (.bin .add .W64 (.lit 18446744073709551608) (.var 31))), (32, (.bin .add .W64 (.var 32) (.lit 1))), (33, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 23) (.lit 8)))), (34, (.var 23)), (28, (.load 5 0 8)), (43, (.load 4 0 8)), (44, (.load 4 8 8))]

def σEpE0 : List (Nat × Sym) := [(30, (.bin .add .W64 (.lit 8) (.var 30))), (31, (.bin .add .W64 (.lit 18446744073709551608) (.var 31))), (32, (.bin .add .W64 (.var 32) (.lit 1))), (33, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.ite (.not (.cmp .ult .W64 (.var 23) (.lit 3))) (.bin .sub .W64 (.var 23) (.lit 3)) (.lit 0)) (.lit 8)))), (34, (.var 23)), (28, (.load 5 0 8)), (43, (.load 4 0 8)), (44, (.load 4 8 8))]

def σCp1W16 : List (Nat × Sym) := [(67, (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551584)) (.bin .mul .W64 (.var 23) (.lit 8))) (.bin .mul .W64 (.lit 0) (.lit 8))) (.lit 18446744073709551520))), (68, (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.var 22) (.lit 96)) (.bin .mul .W64 (.var 32) (.lit 8))) (.lit 18446744073709551520))), (66, (.bin .sub .W64 (.var 23) (.var 32))), (65, (.bin .and .W64 (.bin .sub .W64 (.var 23) (.var 32)) (.lit 18446744073709551600))), (64, (.un (NativeRustcX64.UnOp.neg) .W64 (.bin .and .W64 (.bin .sub .W64 (.var 23) (.var 32)) (.lit 18446744073709551600)))), (63, (.bin .add .W64 (.bin .add .W64 (.var 22) (.lit 96)) (.bin .mul .W64 (.var 32) (.lit 8)))), (61, (.bin .add .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551584)) (.bin .mul .W64 (.var 23) (.lit 8)))), (62, (.lit 0))]

def σCp1W4 : List (Nat × Sym) := [(67, (.bin .add .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551584)) (.bin .mul .W64 (.var 23) (.lit 8)))), (68, (.bin .add .W64 (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 32) (.lit 8))) (.bin .mul .W64 (.lit 0) (.lit 8)))), (66, (.bin .sub .W64 (.var 23) (.var 32))), (65, (.bin .and .W64 (.bin .sub .W64 (.var 23) (.var 32)) (.lit 18446744073709551612))), (62, (.lit 0)), (63, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 32) (.lit 8)))), (61, (.bin .add .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551584)) (.bin .mul .W64 (.var 23) (.lit 8))))]

def σCp1W1 : List (Nat × Sym) := [(67, (.bin .add .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551608)) (.bin .mul .W64 (.var 23) (.lit 8)))), (68, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 32) (.lit 8)))), (66, (.bin .sub .W64 (.var 23) (.var 32))), (62, (.var 32)), (61, (.bin .add .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551608)) (.bin .mul .W64 (.var 23) (.lit 8))))]

def σW16W16 : List (Nat × Sym) := [(67, (.bin .add .W64 (.bin .add .W64 (.var 61) (.bin .mul .W64 (.bin .add .W64 (.lit 18446744073709551600) (.var 62)) (.lit 8))) (.lit 18446744073709551520))), (68, (.bin .add .W64 (.bin .sub .W64 (.var 63) (.lit 18446744073709551488)) (.lit 18446744073709551520))), (63, (.bin .sub .W64 (.var 63) (.lit 18446744073709551488))), (62, (.bin .add .W64 (.lit 18446744073709551600) (.var 62)))]

def σW16W4 : List (Nat × Sym) := [(67, (.bin .sub .W64 (.bin .add .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551584)) (.bin .mul .W64 (.var 23) (.lit 8))) (.bin .mul .W64 (.var 65) (.lit 8)))), (68, (.bin .add .W64 (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 32) (.lit 8))) (.bin .mul .W64 (.var 65) (.lit 8)))), (65, (.bin .and .W64 (.var 66) (.lit 18446744073709551612))), (62, (.var 65)), (63, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 32) (.lit 8)))), (61, (.bin .sub .W64 (.bin .add .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551584)) (.bin .mul .W64 (.var 23) (.lit 8))) (.bin .mul .W64 (.var 65) (.lit 8))))]

def σW16W1 : List (Nat × Sym) := [(67, (.bin .sub .W64 (.bin .add .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551608)) (.bin .mul .W64 (.var 23) (.lit 8))) (.bin .shl .W64 (.var 65) (.lit 3)))), (68, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.bin .add .W64 (.var 65) (.var 32)) (.lit 8)))), (62, (.bin .add .W64 (.var 65) (.var 32))), (61, (.bin .sub .W64 (.bin .add .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551608)) (.bin .mul .W64 (.var 23) (.lit 8))) (.bin .shl .W64 (.var 65) (.lit 3))))]

def σW4W4 : List (Nat × Sym) := [(67, (.bin .add .W64 (.lit 18446744073709551584) (.var 61))), (68, (.bin .add .W64 (.var 63) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 62)) (.lit 8)))), (62, (.bin .add .W64 (.lit 4) (.var 62))), (61, (.bin .add .W64 (.lit 18446744073709551584) (.var 61)))]

def σW4W1 : List (Nat × Sym) := [(67, (.bin .sub .W64 (.bin .add .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551608)) (.bin .mul .W64 (.var 23) (.lit 8))) (.bin .shl .W64 (.var 65) (.lit 3)))), (68, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.bin .add .W64 (.var 65) (.var 32)) (.lit 8)))), (62, (.bin .add .W64 (.var 65) (.var 32))), (61, (.bin .sub .W64 (.bin .add .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551608)) (.bin .mul .W64 (.var 23) (.lit 8))) (.bin .shl .W64 (.var 65) (.lit 3))))]

def σW1W1 : List (Nat × Sym) := [(67, (.bin .add .W64 (.lit 18446744073709551608) (.var 61))), (68, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.bin .add .W64 (.var 62) (.lit 1)) (.lit 8)))), (62, (.bin .add .W64 (.var 62) (.lit 1))), (61, (.bin .add .W64 (.lit 18446744073709551608) (.var 61)))]

def σRqLp : List (Nat × Sym) := [(22, (.var 22)), (23, (.var 32)), (45, (.bin .add .W64 (.var 22) (.bin .shl .W64 (.bin .shr .W64 (.var 32) (.lit 3)) (.lit 5)))), (46, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.bin .shr .W64 (.var 32) (.lit 3)) (.lit 56)))), (25, (.bin .sub .W32 (.var 25) (.lit 1)))]

def σRqSs : List (Nat × Sym) := [(23, (.var 32))]

def σCp2X16 : List (Nat × Sym) := [(67, (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551584)) (.bin .mul .W64 (.var 23) (.lit 8))) (.bin .mul .W64 (.lit 0) (.lit 8))) (.lit 18446744073709551520))), (68, (.bin .add .W64 (.bin .add .W64 (.lit 96) (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 32) (.lit 8)))) (.lit 18446744073709551520))), (66, (.bin .sub .W64 (.var 23) (.var 32))), (69, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 32) (.lit 8)))), (65, (.bin .and .W64 (.bin .sub .W64 (.var 23) (.var 32)) (.lit 18446744073709551600))), (64, (.un (NativeRustcX64.UnOp.neg) .W64 (.bin .and .W64 (.bin .sub .W64 (.var 23) (.var 32)) (.lit 18446744073709551600)))), (63, (.bin .add .W64 (.lit 96) (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 32) (.lit 8))))), (61, (.bin .add .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551584)) (.bin .mul .W64 (.var 23) (.lit 8)))), (62, (.lit 0))]

def σCp2X4 : List (Nat × Sym) := [(67, (.bin .add .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551584)) (.bin .mul .W64 (.var 23) (.lit 8)))), (68, (.bin .add .W64 (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 32) (.lit 8))) (.bin .mul .W64 (.lit 0) (.lit 8)))), (66, (.bin .sub .W64 (.var 23) (.var 32))), (69, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 32) (.lit 8)))), (65, (.bin .and .W64 (.bin .sub .W64 (.var 23) (.var 32)) (.lit 18446744073709551612))), (62, (.lit 0)), (61, (.bin .add .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551584)) (.bin .mul .W64 (.var 23) (.lit 8))))]

def σCp2X1 : List (Nat × Sym) := [(67, (.bin .add .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551608)) (.bin .mul .W64 (.var 23) (.lit 8)))), (68, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 32) (.lit 8)))), (66, (.bin .sub .W64 (.var 23) (.var 32))), (69, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 32) (.lit 8)))), (62, (.var 32)), (61, (.bin .add .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551608)) (.bin .mul .W64 (.var 23) (.lit 8))))]

def σX16X16 : List (Nat × Sym) := [(67, (.bin .add .W64 (.bin .add .W64 (.var 61) (.bin .mul .W64 (.bin .add .W64 (.lit 18446744073709551600) (.var 62)) (.lit 8))) (.lit 18446744073709551520))), (68, (.bin .add .W64 (.bin .sub .W64 (.var 63) (.lit 18446744073709551488)) (.lit 18446744073709551520))), (63, (.bin .sub .W64 (.var 63) (.lit 18446744073709551488))), (62, (.bin .add .W64 (.lit 18446744073709551600) (.var 62)))]

def σX16Lp : List (Nat × Sym) := [(24, (.lit 0)), (22, (.var 69)), (23, (.var 66)), (45, (.bin .add .W64 (.var 69) (.bin .shl .W64 (.bin .shr .W64 (.var 66) (.lit 3)) (.lit 5)))), (46, (.bin .add .W64 (.var 69) (.bin .mul .W64 (.bin .shr .W64 (.var 66) (.lit 3)) (.lit 56)))), (25, (.bin .sub .W32 (.var 25) (.lit 1)))]

def σX16Ss : List (Nat × Sym) := [(22, (.var 69)), (23, (.var 66))]

def σX16X4 : List (Nat × Sym) := [(67, (.bin .add .W64 (.bin .sub .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551584)) (.bin .mul .W64 (.var 65) (.lit 8))) (.bin .mul .W64 (.var 23) (.lit 8)))), (68, (.bin .add .W64 (.var 69) (.bin .mul .W64 (.var 65) (.lit 8)))), (65, (.bin .and .W64 (.var 66) (.lit 18446744073709551612))), (62, (.var 65)), (61, (.bin .add .W64 (.bin .sub .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551584)) (.bin .mul .W64 (.var 65) (.lit 8))) (.bin .mul .W64 (.var 23) (.lit 8))))]

def σX16X1 : List (Nat × Sym) := [(67, (.bin .add .W64 (.bin .sub .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551608)) (.bin .shl .W64 (.var 65) (.lit 3))) (.bin .mul .W64 (.var 23) (.lit 8)))), (68, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.bin .add .W64 (.var 65) (.var 32)) (.lit 8)))), (62, (.bin .add .W64 (.var 65) (.var 32))), (61, (.bin .add .W64 (.bin .sub .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551608)) (.bin .shl .W64 (.var 65) (.lit 3))) (.bin .mul .W64 (.var 23) (.lit 8))))]

def σX4X4 : List (Nat × Sym) := [(67, (.bin .add .W64 (.lit 18446744073709551584) (.var 61))), (68, (.bin .add .W64 (.var 69) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 62)) (.lit 8)))), (62, (.bin .add .W64 (.lit 4) (.var 62))), (61, (.bin .add .W64 (.lit 18446744073709551584) (.var 61)))]

def σX4Lp : List (Nat × Sym) := [(24, (.lit 0)), (22, (.var 69)), (23, (.var 66)), (45, (.bin .add .W64 (.var 69) (.bin .shl .W64 (.bin .shr .W64 (.var 66) (.lit 3)) (.lit 5)))), (46, (.bin .add .W64 (.var 69) (.bin .mul .W64 (.bin .shr .W64 (.var 66) (.lit 3)) (.lit 56)))), (25, (.bin .sub .W32 (.var 25) (.lit 1)))]

def σX4Ss : List (Nat × Sym) := [(22, (.var 69)), (23, (.var 66))]

def σX4X1 : List (Nat × Sym) := [(67, (.bin .add .W64 (.bin .sub .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551608)) (.bin .shl .W64 (.var 65) (.lit 3))) (.bin .mul .W64 (.var 23) (.lit 8)))), (68, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.bin .add .W64 (.var 65) (.var 32)) (.lit 8)))), (62, (.bin .add .W64 (.var 65) (.var 32))), (61, (.bin .add .W64 (.bin .sub .W64 (.bin .add .W64 (.var 3) (.lit 18446744073709551608)) (.bin .shl .W64 (.var 65) (.lit 3))) (.bin .mul .W64 (.var 23) (.lit 8))))]

def σX1X1 : List (Nat × Sym) := [(67, (.bin .add .W64 (.lit 18446744073709551608) (.var 61))), (68, (.bin .add .W64 (.var 22) (.bin .mul .W64 (.bin .add .W64 (.var 62) (.lit 1)) (.lit 8)))), (62, (.bin .add .W64 (.var 62) (.lit 1))), (61, (.bin .add .W64 (.lit 18446744073709551608) (.var 61)))]

def σX1Lp : List (Nat × Sym) := [(24, (.lit 0)), (22, (.var 69)), (23, (.var 66)), (45, (.bin .add .W64 (.var 69) (.bin .shl .W64 (.bin .shr .W64 (.var 66) (.lit 3)) (.lit 5)))), (46, (.bin .add .W64 (.var 69) (.bin .mul .W64 (.bin .shr .W64 (.var 66) (.lit 3)) (.lit 56)))), (25, (.bin .sub .W32 (.var 25) (.lit 1)))]

def σX1Ss : List (Nat × Sym) := [(22, (.var 69)), (23, (.var 66))]

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
