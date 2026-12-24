module

public import ProverAsm.Bus.X64.Balance.Decompose.Head

/-!
# `decompose_prove`'s blocks loop: the cuts

Side `s`'s blocks, one per pass of the loop at 4871 (`.LLeafProveBalance_716`, the head that steps to the next
block). Ghosts from 81 (78 to 80 are the sides' forms), by meaning, the same at every cut of the loop:

| ghost | value | slot |
| --- | --- | --- |
| 85 | the block's address | `112` |
| 81 | its index | `672` |
| 82, 83, 84 | the jobs `Vec`'s buffer, length, capacity | `8` and `744`, `32` and `752`, `736` |
| 88, 89 | `owners[s]`' buffer and length | `184`, `136` |
| 90 | the block's owner entry, `owners[s][b]` (its tag's 8 bytes at a block, 24 at an owned one) | |

The loop's constants: `w`'s length (`104`), its buffer past two words (`1080`), the layout's offsets (`1280`, `720`),
`ζ`'s length (`48`, `896`), `forms[s]` (`1072`, `712`), the claims' length (`608`) and their bytes (`16`, `64`), the
blocks' end (`640`), `β` (`1872`) and its two products' factors (`2368`, `2384`). RBX is `ζ`'s buffer, R15 the
claims'.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `a + b`, `a · b` on words. -/
abbrev addS (a b : Sym) : Sym := .bin .add .W64 a b
abbrev mulS (a b : Sym) : Sym := .bin .mul .W64 a b
abbrev xorS (a b : Sym) : Sym := .bin .xor .W64 a b

/-- Side `s`'s ghost `g`, of the seven at `1680 + 64 s`. -/
def sv (s g : Nat) : Sym := .var (g + 7 * s)

/-- The blocks loop's constants for side `s`. -/
def blockConstW (s : Nat) : List Write :=
  [slotW 104 (sv s 60), slotW 1080 (addS (.lit 16) (sv s 59)), slotW 1280 (.var (43 + 4 * s)),
    slotW 720 (.var (44 + 4 * s)), slotW 48 (.var 56), slotW 896 (.var 56), slotW 1072 (.var (78 + s)),
    slotW 712 (.lit 6), slotW 608 (.var 36), slotW 16 (mulS (.var 36) (.lit 56)),
    slotW 64 (addS (.var 35) (mulS (.var 36) (.lit 56))),
    slotW 640 (addS (sv s 57) (mulS (addS (sv s 58) (mulS (sv s 58) (.lit 4))) (.lit 8))),
    slotW 1872 (sv s 61), slotW 1880 (sv s 62),
    slotW 2368 (xorS (sv s 63) (sv s 61)), slotW 2376 (xorS (sv s 63) (sv s 62)),
    slotW 2384 (sv s 63), slotW 2392 (xorS (sv s 62) (sv s 61)),
    slotW 184 (.var 88), slotW 136 (.var 89)]

/-- The blocks loop's variables: the block, its index, the jobs. -/
def blockVarW (blk : Sym) : List Write :=
  [slotW 112 blk, slotW 672 (.var 81), slotW 8 (.var 82), slotW 744 (.var 82), slotW 32 (.var 83),
    slotW 752 (.var 83), slotW 736 (.var 84)]

/-- RSP, `ζ`'s buffer (RBX), the claims' (R15). -/
def blockR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbx, .var 55), (.r15, .var 35)]

/-- `.LCPI332_6`, the field's reduction table (`reduceNibbles`), which the products' reduction reads by `vmovdqa`:
region 7, at its label. -/
def nibA : Sym × Nat × Int := (.label ".LCPI332_6", 7, 0)

/-- A cut of the blocks loop at directive `i`, side `s`: `cD s`'s regions and words, region 7 `.LCPI332_6`
(ghost 140, read-only, 16-aligned, its bytes the cut's facts'), the loop's words, the block's address `blk`, and
`extra` regions (from 8 on), registers, words, read-only regions and aliases. -/
def bCut (s i : Nat) (blk : Sym) (extra : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write)
    (ro : List Nat := []) (al : List (Sym × Nat × Int) := []) (born : List Nat := []) (ret : Nat := 0) : Cut2 :=
  { cD s with
    i := i
    rs := (cD s).rs ++ (140, 16) :: extra
    regs := blockR ++ regs
    words := (cD s).words ++ blockConstW s ++ blockVarW blk ++ words
    ro := (cD s).ro ++ 7 :: ro
    bounds := (cD s).bounds ++ [alignFact 7 16]
    aliases := nibA :: al
    born := born
    ret := ret }

/-- The block's words, region 7: its coordinates' buffer and count, `κ`. -/
def blkW : List Write := [⟨8, 8, 8, .var 91⟩, ⟨8, 16, 8, .var 92⟩, ⟨8, 24, 8, .var 93⟩]

/-- The address of the owner entry `owners[s][b]`. -/
def ownerAddr : Sym := addS (.var 88) (mulS (addS (.var 81) (mulS (.var 81) (.lit 2))) (.lit 8))

/-- **The blocks loop's head** (4871) at side `s`; its walk's call (`free` of the jobs' buffer) returns to the side's
end (5314). -/
def cH (s : Nat) : Cut2 := bCut s 4871 (.var 85) [] [] [] (ret := 5314)

/-- **A block** (4882), its index checked against `owners[s]`' length: region 8 the block (40 bytes), 9 its owner
entry's tag (8 bytes; a `None`'s other 16 bytes need not be memory), both read-only. -/
def cBk (s : Nat) : Cut2 :=
  bCut s 4882 (.ptr 8 0) [(85, 40), (90, 8)] [] blkW [8, 9] [(ownerAddr, 9, 0)]

/-- `cBk s` as the edges from the sides loop's head and the blocks loop's reach it: without the block's
words (regions 8 and 9 are new there, their bytes the facts'). -/
def cBk0 (s : Nat) : Cut2 := { cBk s with words := (cD s).words ++ blockConstW s ++ blockVarW (.ptr 8 0) }

/-- The address of the block's offset, `offsets[b]` of side `s`'s layout. -/
def offAddr (s : Nat) : Sym := addS (.var (43 + 4 * s)) (mulS (.var 81) (.lit 8))

/-- **An owned block** (4892), its index checked against the layout's offsets: region 9 the owner entry's table
(its 8 bytes past the tag, ghost 132; read-only, new at the edge from `cBk s`); RBP `κ`, RAX three times the
index. The entry's 24 bytes need not be one range that does not wrap (`OwnersAt` bounds the owners only), so each
of its words is a region of its own, at its own cut. -/
def cOw (s : Nat) : Cut2 :=
  bCut s 4892 (.ptr 8 0) [(85, 40), (132, 8)]
    [(.rbp, .var 93), (.rax, addS (.var 81) (mulS (.var 81) (.lit 2)))] blkW [8, 9] [(ownerAddr, 9, -8)]

/-- `μ - κ`, the selector's bit count. -/
def selN : Sym := .bin .sub .W64 (.var 56) (.var 93)

/-- The selector's bits' bytes, `24 (μ - κ)`. -/
def sel24 : Sym := addS (mulS selN (.lit 8)) (mulS (mulS selN (.lit 8)) (.lit 2))

/-- **The owner entry's first column** (4903), the bits' count checked: region 9 the entry's column (16 bytes past
its tag, ghost 133), 10 the block's offset (8 bytes, born: the layout's offsets are a block the code allocated),
both read-only and new at the edge from `cOw s`; RBP `κ`, R12 `μ - κ`, R13 the table (ghost 98), RAX the entry's
address; the bits' bytes at `192`. -/
def cOf (s : Nat) : Cut2 :=
  bCut s 4903 (.ptr 8 0) [(85, 40), (133, 8), (97, 8)]
    [(.rbp, .var 93), (.r12, selN), (.r13, .var 98), (.rax, ownerAddr)] (blkW ++ [slotW 192 sel24]) [8, 9, 10]
    [(ownerAddr, 9, -16), (offAddr s, 10, 0)] [10]

/-- The owned block's words from the selector on: the table's first column (`232`), the selector's bits' buffer
(`584`) and count (`704`). -/
def selW : List Write := [slotW 232 (.var 99), slotW 584 (.var 100), slotW 704 (.var 102)]

/-- The owned block's registers: R12 `μ - κ`, R13 the table, R14 the selector (`offsets[b] >> κ`), RBP `κ`. -/
def selR : List (Reg64 × Sym) := [(.r12, selN), (.r13, .var 98), (.r14, .var 101), (.rbp, .var 93)]

/-- **After `__rust_alloc`** of the selector's bits (4916): RAX the buffer (ghost 100). -/
def cA (s : Nat) : Cut2 :=
  bCut s 4916 (.var 85) [] ((.rax, .var 100) :: selR) [slotW 232 (.var 99)]

/-- **The selector's bits' buffer** (5026), allocated or dangling when empty. -/
def cSel (s : Nat) : Cut2 := bCut s 5026 (.var 85) [] selR selW

/-- **Two bits** (5052): region 8 the two slots (48 bytes, born), RAX the bit's index (ghost 104), RCX the bits'
even count, RDX the second slot's end. -/
def cP2 (s : Nat) : Cut2 :=
  bCut s 5052 (.var 85) [(103, 48)]
    (selR ++ [(.rax, .var 104), (.rcx, .bin .and .W64 selN (.lit 576460752303423486)), (.rdx, .ptr 8 32)]) selW
    [] [] [8]

/-- **The last bit** (5071): region 8 its slot (24 bytes, born), RAX its index (ghost 104). -/
def cS1 (s : Nat) : Cut2 :=
  bCut s 5071 (.var 85) [(103, 24)] (selR ++ [(.rax, .var 104)]) selW [] [(addS (.var 100) (mulS (addS (.var 104)
    (mulS (.var 104) (.lit 2))) (.lit 8)), 8, 0)] [8]

/-- `eq_eval`'s result at `976` (ghosts 105 to 107). -/
def eqW : List Write := [slotW 976 (.var 105), slotW 984 (.var 106), slotW 992 (.var 107)]

/-- **After `eq_eval`** (5091): R13 the table. -/
def cE (s : Nat) : Cut2 := bCut s 5091 (.var 85) [] [(.r13, .var 98)] (selW ++ eqW)

/-- The address of `forms[s][t]`. -/
def formAddr (s : Nat) : Sym := addS (.var (78 + s)) (mulS (addS (.var 98) (mulS (.var 98) (.lit 8))) (.lit 8))

/-- **The block's form** (5093), the table checked against `forms[s]`' length: region 8 the block, 9 the form
`forms[s][t]` (72 bytes); RAX nine times the table. -/
def cF (s : Nat) : Cut2 :=
  bCut s 5093 (.ptr 8 0) [(85, 40), (108, 72)]
    [(.r13, .var 98), (.rax, addS (.var 98) (mulS (.var 98) (.lit 8)))] (blkW ++ selW ++ eqW) [8]
    [(formAddr s, 9, 0)]

/-- The coefficient's factors `eq_hi`'s products need (`192`, `144`, `160`, ghosts 114 to 119) and the form's
address (`96`, ghost 120). -/
def coefW : List Write :=
  [slotW 192 (.var 114), slotW 200 (.var 115), slotW 144 (.var 116), slotW 152 (.var 117), slotW 160 (.var 118),
    slotW 168 (.var 119), slotW 96 (.var 120)]

/-- **A coordinate of an owned block** (5161): region 8 `w`'s entry (24 bytes, read-only), R12 past its first 16
bytes, R13 the coordinate's index less one (ghost 111), RBP the coordinate (112), R14 the bytes left (113). -/
def cC (s : Nat) : Cut2 :=
  bCut s 5161 (.var 85) [(110, 24)] [(.r12, .ptr 8 16), (.r13, .var 111), (.rbp, .var 112), (.r14, .var 113)]
    (selW ++ coefW) [8]

/-- **After `accumulate_form`** (5218). -/
def cAc (s : Nat) : Cut2 :=
  bCut s 5218 (.var 85) [] [(.r12, .var 121), (.r13, .var 111), (.rbp, .var 112), (.r14, .var 113)]
    (selW ++ coefW)

/-- **After `free`** of the selector's bits (5227). -/
def cFr (s : Nat) : Cut2 := bCut s 5227 (.var 85) [] [] []

/-- The coordinates loop's registers: R13 the coordinate's address, region 8's base, R12 the coordinates' end
(ghost 95), RBP `κ`. -/
def kR0 : List (Reg64 × Sym) := [(.r13, .ptr 8 0), (.r12, .var 95), (.rbp, .var 93)]

/-- **A framework block's coordinate** (4950): region 8 its tag's 8 bytes (read-only; an `.index`'s other 24
need not be memory). -/
def cK (s : Nat) : Cut2 := bCut s 4950 (.var 85) [(94, 8)] kR0 [] [8]

/-- **A column or scaled coordinate** (4955), its tag `1` or `2`: region 8 its tag and column (16 bytes,
read-only). -/
def cKv (s : Nat) : Cut2 := bCut s 4955 (.var 85) [(94, 16)] kR0 [] [8]

/-- The column the coordinate names, R14 (ghost 96). -/
def kR : List (Reg64 × Sym) := [(.r12, .var 95), (.r13, .var 94), (.rbp, .var 93), (.r14, .var 96)]

/-- **A claim at `κ = 0`** (4967): region 8 the claim (56 bytes, read-only, born: a block the code allocated) at R15 +
RAX (ghost 124). -/
def cQ0 (s : Nat) : Cut2 :=
  bCut s 4967 (.var 85) [(125, 56)] (kR ++ [(.rax, .var 124)]) [] [8] [(addS (.var 35) (.var 124), 8, 0)] [8]

/-- **A claim at `κ > 0`** (4977): region 8 the claim (56 bytes, read-only, born), RAX its address. -/
def cQ (s : Nat) : Cut2 :=
  bCut s 4977 (.var 85) [(125, 56)] (kR ++ [(.rax, .ptr 8 0)]) [] [8] [] [8]

/-- **A point's coordinate** (4985): region 8 the claim's (24 bytes), 9 `ζ`'s (24 bytes), both read-only and born, at
RCX + RDX − 16 and RBX + RDX − 16; RSI the coordinates left (ghost 130). -/
def cPt (s : Nat) : Cut2 :=
  bCut s 4985 (.var 85) [(128, 24), (129, 24)]
    (kR ++ [(.rax, .var 125), (.rcx, .var 126), (.rdx, .var 127), (.rsi, .var 130)]) [] [8, 9]
    [(addS (.var 126) (.var 127), 8, 16), (addS (.var 55) (.var 127), 9, 16)] [8, 9]

/-- **A job** (5006): region 8 the job (16 bytes, read-only, born) at RDX, RAX the bytes left (ghost 122). -/
def cJ (s : Nat) : Cut2 :=
  bCut s 5006 (.var 85) [(123, 16)] (kR ++ [(.rdx, .ptr 8 0), (.rax, .var 122)]) [] [8] [] [8]

/-- **A new job** (4936): region 8 its slot (16 bytes, born) at the jobs' end. -/
def cN (s : Nat) : Cut2 :=
  bCut s 4936 (.var 85) [(123, 16)] kR [] [] [(addS (.var 82) (.bin .shl .W64 (.var 83) (.lit 4)), 8, 0)] [8]

/-- The blocks loop's variables after `grow_one` of the jobs, until 4935 copies their new buffer to `8`:
`blockVarW` without that copy. -/
def growVarW : List Write :=
  [slotW 112 (.var 85), slotW 672 (.var 81), slotW 744 (.var 82), slotW 32 (.var 83), slotW 752 (.var 83),
    slotW 736 (.var 84)]

/-- A cut of the coordinates loop after `grow_one` of the jobs at directive `i`: `bCut`'s with `growVarW`. -/
def gCut (s i : Nat) : Cut2 := { bCut s i (.var 85) [] kR [] with words := (cD s).words ++ blockConstW s ++ growVarW }

/-- **After `grow_one`** of the jobs (5021). -/
def cG (s : Nat) : Cut2 := gCut s 5021

/-- **A framework block's coordinates checked against `ζ`** (5036): region 8 the coordinate (32 bytes, read-only)
at R13 + RAX (ghost 122). -/
def cKc (s : Nat) : Cut2 :=
  bCut s 5036 (.var 85) [(94, 32)] [(.r13, .var 91), (.r12, .var 131), (.rax, .var 122)] [] [8]
    [(addS (.var 91) (.var 122), 8, 0)]

/-- **The coordinates loop's step** (4946): R13 the coordinate's address. -/
def cKs (s : Nat) : Cut2 := bCut s 4946 (.var 85) [] [(.r13, .var 94), (.r12, .var 95), (.rbp, .var 93)] []

/-- **The claims' scan at `κ = 0`, its head** (4963): RAX the claim's offset. -/
def cQ0h (s : Nat) : Cut2 := bCut s 4963 (.var 85) [] (kR ++ [(.rax, .var 124)]) []

/-- **The claims' scan at `κ > 0`, its head** (4973): RAX the claim's address. -/
def cQh (s : Nat) : Cut2 := bCut s 4973 (.var 85) [] (kR ++ [(.rax, .var 125)]) []

/-- **The jobs' scan, its head** (5003): RAX the bytes left, RDX the job's address; its walk's call (`grow_one` on
the jobs) returns to 5021. -/
def cJh (s : Nat) : Cut2 :=
  bCut s 5003 (.var 85) [] (kR ++ [(.rax, .var 122), (.rdx, .var 123)]) [] (ret := 5021)

/-- **The jobs reloaded after `grow_one`** (4933). -/
def cGr (s : Nat) : Cut2 := gCut s 4933

/-! ## The jobs loop -/

/-- The jobs loop's words: the jobs' capacity (`8`), buffer (`16`) and end (`32`), `μ` (`48`). -/
def jobsW : List Write :=
  [slotW 8 (.var 84), slotW 16 (.var 82), slotW 32 (addS (.var 82) (.bin .shl .W64 (.var 83) (.lit 4))),
    slotW 48 (.var 56)]

/-- A cut of the jobs loop at directive `i`, side `s`: `cD s`'s regions and words, the jobs', and `extra` regions
(from 7 on), registers (with RSP and RBX `ζ`'s buffer), words, read-only regions, aliases, born regions, and the
return of its walk's call. -/
def jCut (s i : Nat) (extra : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write)
    (ro : List Nat := []) (al : List (Sym × Nat × Int) := []) (born : List Nat := []) (ret : Nat := 0) : Cut2 :=
  { cD s with
    i := i
    rs := (cD s).rs ++ extra
    regs := [(.rsp, .ptr 0 8), (.rbx, .var 55)] ++ regs
    words := (cD s).words ++ jobsW ++ words
    ro := (cD s).ro ++ ro
    aliases := al
    born := born
    ret := ret }

/-- **A job** (5257): region 7 the job (16 bytes, read-only, born) at R13. -/
def cJb (s : Nat) : Cut2 := jCut s 5257 [(143, 16)] [(.r13, .ptr 7 0)] [] [7] [] [7]

/-- The job's registers: R13 its address, RBP `κ` (ghost 141), R12 the column (142). -/
def jR : List (Reg64 × Sym) := [(.r13, .var 143), (.rbp, .var 141), (.r12, .var 142)]

/-- **A job's column** (5264), checked against `cols`' length: region 7 the job (born), 8 the column's slice (16
bytes), both read-only; its walk's call (`mle_eval_par`) returns to 5274. -/
def cJc (s : Nat) : Cut2 :=
  jCut s 5264 [(143, 16), (148, 16)] [(.r13, .ptr 7 0), (.rbp, .var 141), (.r12, .var 142)] [] [7, 8]
    [(addS (.var 24) (.bin .shl .W64 (.var 142) (.lit 4)), 8, 0)] [7] (ret := 5274)

/-- `mle_eval_par`'s value at `1248` (ghosts 144 to 146). -/
def valW : List Write := [slotW 1248 (.var 144), slotW 1256 (.var 145), slotW 1264 (.var 146)]

/-- **After `mle_eval_par`** (5274); its walk's call (`observe`) returns to 5277. -/
def cJm (s : Nat) : Cut2 := jCut s 5274 [] jR valW (ret := 5277)

/-- **After `observe`** (5277); its walk's call (`send`) returns to 5284. -/
def cJo (s : Nat) : Cut2 := jCut s 5277 [] jR valW (ret := 5284)

/-- **After `send`** (5284); its walk's call (`__rust_alloc`) returns to 5291. -/
def cJs (s : Nat) : Cut2 := jCut s 5284 [] jR valW (ret := 5291)

/-- **After `__rust_alloc`** of the point's copy (5291): RAX the buffer (ghost 147), R15 its bytes; its walk's call
(`memcpy`) returns to 5298. -/
def cJa (s : Nat) : Cut2 :=
  jCut s 5291 [] (jR ++ [(.rax, .var 147), (.r15, addS (mulS (.var 141) (.lit 8))
    (mulS (mulS (.var 141) (.lit 8)) (.lit 2)))]) valW (ret := 5298)

/-- **After `memcpy`** of the point (5298): R14 the copy. -/
def cJp (s : Nat) : Cut2 := jCut s 5298 [] (jR ++ [(.r14, .var 147)]) valW

/-- **The claims' room tested** (5301), the point's copy at R14 (ghost 147): the copy's, or dangling at `κ = 0`; its
walk's call (`grow_one` on the claims) returns to 5307. -/
def cJz (s : Nat) : Cut2 := jCut s 5301 [] (jR ++ [(.r14, .var 147)]) valW (ret := 5307)

/-- **After `grow_one`** of the claims (5307): R14 the point's copy, R15 the claims' length. -/
def cJg (s : Nat) : Cut2 := jCut s 5307 [] (jR ++ [(.r14, .var 147), (.r15, .var 36)]) valW

/-- **The claim's slot** (5241): region 7 the claim (56 bytes, born) at the claims' end. -/
def cJw (s : Nat) : Cut2 :=
  jCut s 5241 [(149, 56)] (jR ++ [(.r14, .var 147), (.r15, .var 36)]) valW [] [(addS (.var 35) (mulS (.var 36)
    (.lit 56)), 7, 0)] [7] (ret := 5314)

/-- **The side's end** (5314), the jobs freed. -/
def cS (s : Nat) : Cut2 := { cD s with i := 5314, regs := [(.rsp, .ptr 0 8)], ret := 0 }

/-- The writes of a leaf from `cO s`: the frame below the pushes. -/
def limO : List (Nat × Nat × Nat) := [(0, 0, 2416)]

/-- A leaf from `A` to `B` under `σ`, `B`'s new regions from `p` on, that writes nothing. -/
def quietChk (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) (S : SState) : Bool :=
  edgeOk2 σ A B p S [] && (A.dirty ++ []).all (covered σ [] A B) && S.mem.isEmpty

/-- The cuts of the blocks loop's walks. -/
def cutsB : List Nat :=
  cuts ++ [4806, 4882, 4892, 4903, 5026, 5071, 4950, 4955, 4967, 4977, 5006, 5093, 5257, 5264, 5301]

end

end ProverAsm.Bus.X64.Balance
