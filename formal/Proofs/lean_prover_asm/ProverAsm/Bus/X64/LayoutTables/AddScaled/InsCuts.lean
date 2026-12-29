module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Cuts

/-!
# `Form::add_scaled`'s insertion cuts (segments L, U, R)

The templates of `insertCuts`. A node a walk stores into at an index-dependent offset is not a region:
the cut has the slices it touches, each at a base ghost with an alias for the address the code computes
(a key's slot `K` of 288 bytes from the key, whose value is 264 bytes on; a length word of 2 bytes at a
node's offset 538; a parent word of 8 bytes at offset 0). A callee writes a node outside the cut's
regions (`Rc`): every node of `self`'s tree is outer memory or a block allocated here.

Ghosts from 56 on:

- the leaf (segment L): 56 the leaf's keys (`8` past it), 57 `24 · idx`, 58 a `memmove`'s size, 59 the
  key's slot, 50 three times the edge;
- the leaf's split: 62 the index in the half, 63 the middle index, 64 whether the key goes right, 65 the
  new node, 66 three times the middle, 67 the new node's length, 68 to 70 the middle key's capacity,
  pointer and length, 71 `24 · mid`, 72 a `memcpy`'s size, 73 the half, 74 the key's slot in the half,
  76 `24 · idx`, 77 a `memmove`'s size, 78 the half's length, 79 three times the index, 80 the half's
  length word, 84 the leaf's parent word;
- the climb (segment U): 100 the parent, 101 the split child, 102 the right half, 103 the height, 104
  to 106 the key going up (capacity, pointer, length), 107 to 109 its value, 110 the child's index, 111
  the parent's length, 112 three times the index, 113 the next child's index, 114 to 118 the fit's
  sizes, slot and words, 119 an edge, 120 to 122 the remainder's edges, step and steps, 123 and 126 a
  child, 124 four edges, 125 the end; the parent's split: 130 the new node, 131 whether the key goes
  right, 132 the index in the half, 133 the middle, 134 to 140 the middle key and the copies' sizes, 141
  and 142 the new node's length, 143 to 145 the middle's value, 146 to 149 the relinks' child, end,
  remainder and edges, 150 the index plus one, 151 the key's slot, 152 the half, 153 to 158 its
  `memmove`s' words, 159 to 161 the middle's value, 162 to 169 the half's slices and edges;
- the new root (segment R): 170 the height, 171 to 173 the key, 174 the right half, 175 the old root, 176
  the new root, 177 the height, 178 the height plus one.

The loops relinking children have a cut at their head (before an edge's load, the edge a region) and
after each load (the child a region): the next edge's address is valid only where the loop goes on.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A word at `o(%rsp)` (the frame's `o + 8`), the ghost `j`. -/
def fw (o j : Nat) (n : Nat := 8) : Write := ⟨0, o + 8, n, .var j⟩

/-- The clone's registers through the leaf: RBP its buffer (28), R15 its length (29), R12 the front's
leaf (23). -/
def cloneR : List (Reg64 × Sym) := [(.rbp, .var 28), (.r15, .var 29), (.r12, .var 23)]

/-- The leaf's registers: R13 the leaf (30), RBX the edge (49), R14 its length (40). -/
def leafR : List (Reg64 × Sym) := [(.r13, .var 30), (.rbx, .var 49), (.r14, .var 40)] ++ cloneR

/-- The frame's 16-byte slots a cut's walks move with `vmovaps`, aligned. -/
def alignB : List (Sym × Nat) := [aligned 112, aligned 176, aligned 208, aligned 256]

/-- `mk` with the aligned slots, for the cuts whose walks move them. -/
def mkA (i : Nat) (own : List Own) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0)
    (al : List (Sym × Nat × Int) := []) (bounds : List (Sym × Nat) := []) : Cut2 :=
  mk i own regs words ret al (bounds ++ alignB)

/-- `n + 8 · x` (an address `(%n,%x,8)`). -/
def at8 (n x : Sym) : Sym := mkAdd64 n (mkBin .mul .W64 x (.lit 8))

/-! ## The leaf with room -/

/-- After the first `memmove` (keys): `24 · idx` (57) at `24(%rsp)`, the size (58) at `16(%rsp)`, the
key's slot (59) at `8(%rsp)`; the second returns to 322. -/
def lf1 : Cut2 := mk 315 [] leafR (keyW ++ [fw 24 57, fw 16 58, fw 8 59]) 322

/-- After the second (values): the key's slot (59) at `8(%rsp)`. -/
def lf2 : Cut2 := mk 322 [] leafR (keyW ++ [fw 8 59])

/-- **The key's slot** (59, region 6, the value 264 bytes on) and the leaf's length word (region 7);
RAX three times the edge (50). -/
def lw : Cut2 :=
  mk 324 [mem 59 288, mem 60 2] ((.rcx, .ptr 6 0) :: (.rax, .var 50) :: leafR) keyW 0
    [(at8 (.var 30) (.var 50), 6, -8), (.var 30, 7, -538)]

/-! ## The leaf's split -/

/-- The split's registers: R13 the leaf (30), RBX the index in the half (62). -/
def splitR : List (Reg64 × Sym) := [(.r13, .var 30), (.rbx, .var 62)] ++ cloneR

/-- The split's words: the middle (63) at `8(%rsp)`, whether the key goes right (64) at `16(%rsp)`. -/
def splitW : List Write := keyW ++ [fw 8 63, fw 16 64 4]

/-- Before `malloc(544)` for the new leaf, which returns to 357. -/
def ls0 : Cut2 := mk 354 [] splitR splitW 357

/-- After it: RAX its result (65); `handle_alloc_error` returns to 995. -/
def ls1 : Cut2 := mk 357 [] ((.rax, .var 65) :: splitR) splitW 995

/-- Three times the middle (`leaq (%rdi,%rdi,2)` of the middle at `8(%rsp)`). -/
def mid3 (j : Nat) : Sym := mkAdd64 (.var j) (mkBin .mul .W64 (.var j) (.lit 2))

/-- The new leaf (65, region 6) and the leaf (30, region 7), both written. -/
def halves : List Own := [mem 65 544, mem 30 544]

/-- The halves' registers: R14 the new leaf, R13 the leaf. -/
def halvesR : List (Reg64 × Sym) := [(.r14, .ptr 6 0), (.r13, .ptr 7 0), (.rbx, .var 62)] ++ cloneR

/-- The new leaf (65, region 6); the middle key's words are read at three times the middle. -/
def ls2 : Cut2 :=
  mk 359 halves ((.rax, .ptr 6 0) :: (.r13, .ptr 7 0) :: (.rbx, .var 62) :: cloneR) splitW 990 [] [(mid3 63, 19)]

/-- The middle key's capacity (68) and pointer (69); RSI the new leaf's length (67), RAX three times the
middle (66). -/
def ls3 : Cut2 :=
  mk 375 halves ([(.rdx, .ptr 7 8), (.rax, .var 66), (.rsi, .var 67), (.rdi, .var 63)] ++ halvesR)
    (splitW ++ [fw 40 68, fw 32 69]) 389 [] [(.var 66, 19), (.var 67, 12)]

/-- The middle key's words, `24 · mid` (71), the `memcpy`'s size (72). -/
def midW : List Write := splitW ++ [fw 40 68, fw 32 69, fw 80 70]

/-- After the keys' `memcpy`; the values' returns to 395. -/
def ls4 : Cut2 := mk 389 halves halvesR (midW ++ [fw 24 71, fw 48 72]) 395

/-- After the values' `memcpy`: the middle's value is read at `24 · mid` (71). -/
def ls5 : Cut2 := mkA 395 halves halvesR (midW ++ [fw 24 71]) 428 [] [(.var 71, 145)]

/-- The middle's value (81, 82, 83) at `176(%rsp)`. -/
def midV : List Write := [fw 176 81, fw 184 82, fw 192 83]

/-- The insertion into the half (73, at `72(%rsp)`): the key's slot (74) at `8(%rsp)`, the half's
length (78) at `24(%rsp)`. -/
def halfW : List Write := keyW ++ [fw 40 68, fw 32 69, fw 80 70] ++ midV ++ [fw 72 73]

/-- The half's slot and length saved across the `memmove`s. -/
def halfMW : List Write := halfW ++ [fw 8 74, fw 24 78]

/-- The halves as values: R13 the leaf (30), R14 the new leaf (65). -/
def halvesV : List (Reg64 × Sym) := [(.r13, .var 30), (.r14, .var 65), (.rbx, .var 62)] ++ cloneR

/-- After the half's keys' `memmove`: `24 · idx` (76), its size (77); the values' returns to 437. -/
def ls6 : Cut2 := mk 428 [] halvesV (halfMW ++ [fw 16 76, fw 48 77]) 437

/-- After the values' `memmove`. -/
def ls7 : Cut2 := mk 437 [] halvesV halfMW

/-- **The key's slot in the half** (74, region 6), the half's length word (region 7), the leaf's
parent word (region 8, 30); RCX three times the index (79), R8 the half's length (78), RAX the half
(73). -/
def ls8 : Cut2 :=
  mkA 441 [mem 74 288, mem 80 2, memRo 84 8]
    ([(.rsi, .ptr 6 0), (.rcx, .var 79), (.r8, .var 78), (.rax, .var 73)] ++ halvesV) halfW 0
    [(at8 (.var 73) (.var 79), 6, -8), (.var 73, 7, -538), (.var 30, 8, 0)]

/-! ## The climb (segment U) -/

/-- The key and value going up: the half (73) at `72(%rsp)`, the key's capacity (104) at `88(%rsp)`,
its value (107, 108, 109) at `112(%rsp)`. -/
def upW : List Write := keyW ++ [fw 72 73, fw 112 107, fw 120 108, fw 128 109]

def insW : List Write := upW ++ [fw 88 104]

/-- The climb's registers kept: RBX the index in the half (62), R12 the front's leaf. -/
def keepR : List (Reg64 × Sym) := [(.rbx, .var 62), (.r12, .var 23)]

/-- **The climb**, after the parent's load: the parent (100, region 6), the split child (101, its index
word region 7 at 165); RDI the right half (102), R15 the height (103), RDX, RBP, R8 the key's capacity,
pointer and length (104, 105, 106). -/
def u : Cut2 :=
  mk 471 [mem 100 640, memRo 165 2]
    ([(.rax, .ptr 6 0), (.r13, .var 101), (.rdi, .var 102), (.r15, .var 103), (.rdx, .var 104),
      (.rbp, .var 105), (.r8, .var 106)] ++ keepR) insW 513 [(.var 101, 7, -536)]

/-- The parent's words: the right half (102) at `104(%rsp)`, the key's length (106) at `160(%rsp)`, the
parent's length (111) at `96(%rsp)`. -/
def parW : List Write := insW ++ [fw 104 102, fw 160 106, fw 96 111]

/-! ### The parent with room -/

/-- **The parent with room** (100), the child's index (110), its length (111). -/
def uf0 : Cut2 :=
  mk 831 [] ([(.r13, .var 100), (.r9, .var 110), (.r10, .var 111), (.rdi, .var 102), (.r8, .var 106),
    (.rbp, .var 105)] ++ keepR) parW 853

/-- The fit's registers kept: R13 the parent, R15 three times the index (112), R14 the index plus one
(113), RBP the key's pointer. -/
def fitR : List (Reg64 × Sym) :=
  [(.r13, .var 100), (.r15, .var 112), (.r14, .var 113), (.rbp, .var 105)] ++ keepR

/-- The fit's words: the key's slot (116) at `8(%rsp)`, the index (110) at `24(%rsp)`. -/
def fitW : List Write := parW ++ [fw 8 116, fw 24 110]

/-- After the keys' `memmove`: `24 · (idx + 1)` (114), the size (115); the values' returns to 860. -/
def uf1 : Cut2 := mk 853 [] fitR (fitW ++ [fw 16 114, fw 48 115]) 860

/-- After the values'. -/
def uf2 : Cut2 := mk 860 [] fitR fitW

/-- **The key's slot in the parent** (116, region 6). -/
def uf3 : Cut2 :=
  mkA 865 [mem 116 288]
    ([(.rsi, .ptr 6 0), (.r9, .var 110), (.r10, .var 111), (.r8, .var 106), (.rdi, .var 102)] ++ fitR)
    parW 886 [(at8 (.var 100) (.var 112), 6, -8)]

/-- After the edges' `memmove`: RBP the length (111), R15 the index (110). -/
def uf4 : Cut2 :=
  mk 886 [] ([(.r13, .var 100), (.r14, .var 113), (.rbp, .var 111), (.r15, .var 110)] ++ keepR)
    (insW ++ [fw 104 102])

/-- The fit's last registers: R13 the parent, R14 the next child's index (113). -/
def relR : List (Reg64 × Sym) := [(.r13, .var 100), (.r14, .var 113), (.rbp, .var 24)] ++ keepR

/-- **The new edge** (region 6, 117) and the parent's length word (region 7, 118). -/
def uf5 : Cut2 :=
  mk 889 [mem 117 8, mem 118 2]
    ([(.r9, .var 110), (.r10, .var 111), (.rdi, .var 102), (.r13, .var 100), (.r14, .var 113)] ++ keepR) upW 0
    [(at8 (.var 100) (.var 110), 6, -552), (.var 100, 7, -538)]

/-- The remainder's registers: RSI the edges from the new one (120), RDX the step (121), RCX the
steps (122), RAX the end (125). -/
def remR : List (Reg64 × Sym) :=
  [(.rsi, .var 120), (.rdx, .var 121), (.rcx, .var 122), (.rax, .var 125), (.r9, .var 110), (.r10, .var 111)] ++
    relR

/-- The remainder's loop head: the edge (region 6, 119). -/
def uh0 : Cut2 := mkA 906 [memRo 119 8] remR upW 0 [(at8 (.var 120) (.var 121), 6, 0)]

/-- After the edge's load: the child (123, region 6). -/
def uh1 : Cut2 := mkA 908 [mem 123 544] ((.rdi, .ptr 6 0) :: remR) upW

/-- The unrolled loop's registers: RAX the end (125). -/
def quadR : List (Reg64 × Sym) := (.rax, .var 125) :: relR

/-- The unrolled loop's head: the four edges (region 6, 124). -/
def uq0 : Cut2 := mkA 919 [memRo 124 32] quadR upW 0 [(at8 (.var 100) (.var 113), 6, -544)]

/-- After edge `j`'s load (`j < 3`): the four edges, the child (126, region 7). -/
def uq (j : Nat) : Cut2 :=
  mkA ([921, 924, 928][j]!) [memRo 124 32, mem 126 544] ((.rcx, .ptr 7 0) :: quadR) upW 0
    [(at8 (.var 100) (.var 113), 6, -544)]

/-- After the last edge's load: the child (126, region 6). -/
def uq4 : Cut2 := mkA 932 [mem 126 544] ((.rcx, .ptr 6 0) :: quadR) upW


/-! ### The parent's split -/

/-- The split's words: the index in the half (132) at `24(%rsp)`, the middle (133) at `16(%rsp)`. -/
def usW : List Write := parW ++ [fw 24 132, fw 16 133]

/-- After `malloc(640)` for the new node: RAX its result (130), R14 whether the key goes right (131);
`handle_alloc_error` returns to 974. -/
def us1 : Cut2 :=
  mk 513 [mem 100 640]
    ([(.rax, .var 130), (.r13, .ptr 6 0), (.r14, .var 131), (.r15, .var 103), (.rbp, .var 105)] ++ keepR)
    usW 974

/-- The parent (100, region 6) and the new node (130, region 7). -/
def pn : List Own := [mem 100 640, mem 130 640]

/-- The new node (130, region 7). -/
def us2 : Cut2 :=
  mk 515 pn ([(.rax, .ptr 7 0), (.r13, .ptr 6 0), (.r14, .var 131), (.r15, .var 103), (.rbp, .var 105)] ++ keepR)
    usW 962 [] [(mid3 133, 19)]

/-- The split's words from the middle key on: whether the key goes right (131) at `144(%rsp)`, the
height (103) at `168(%rsp)`, the middle key's capacity (137) at `40(%rsp)`. -/
def spW : List Write := usW ++ [fw 144 131 4, fw 168 103, fw 40 137]

/-- The parent's and the new node's registers. -/
def pnR : List (Reg64 × Sym) := [(.r13, .ptr 6 0), (.r14, .ptr 7 0), (.rbp, .var 105)] ++ keepR

/-- The middle key's pointer (134), three times the middle (135), the new node's length (136). -/
def us3 : Cut2 :=
  mk 532 pn ([(.r15, .var 134), (.rax, .var 135), (.rsi, .var 136), (.rdx, .var 133), (.r8, .ptr 7 0)] ++ pnR)
    spW 548 [] [(.var 135, 19), (.var 136, 12)]

/-- The middle key's pointer (134) at `32(%rsp)`, its length (140) at `80(%rsp)`. -/
def smW : List Write := spW ++ [fw 32 134, fw 80 140]

/-- After the keys' `memcpy`: `24 · mid` (138), the size (139); the values' returns to 555. -/
def us4 : Cut2 := mk 548 pn ((.r15, .ptr 7 0) :: pnR) (smW ++ [fw 48 138, fw 152 139]) 555

/-- After the values': the new node at `8(%rsp)`. -/
def us5 : Cut2 :=
  mkA 555 pn ((.r15, .ptr 7 0) :: pnR) (smW ++ [fw 48 138, ⟨0, 16, 8, .ptr 7 0⟩]) 969 [] [(.var 138, 145)]

/-- The middle's value (143, 144, 145) at `176(%rsp)`. -/
def svW : List Write := smW ++ [⟨0, 16, 8, .ptr 7 0⟩, fw 176 143, fw 184 144, fw 192 145]

/-- The new node's length (141) and plus one (142); a failed check panics, returning to 980. -/
def us6 : Cut2 :=
  mk 566 pn ([(.rcx, .var 133), (.r15, .var 141), (.r8, .var 142)] ++ pnR) svW 980 [] [(.var 142, 13)]

/-- Before the edges' `memcpy`, which returns to 576. -/
def us7 : Cut2 :=
  mk 570 pn ([(.rcx, .var 133), (.r15, .var 141), (.r8, .var 142)] ++ pnR) svW 576 [] [(.var 142, 13)]

/-- After it. -/
def us8 : Cut2 := mk 576 pn ((.r15, .var 141) :: pnR) svW

/-- The new node's relinks: the words, the new node at `8(%rsp)` a value. -/
def unW : List Write := smW ++ [fw 8 130, fw 176 143, fw 184 144, fw 192 145]

/-- The relinks' registers: R14 the new node (130), R13 the parent (100), RCX the child (146), R8 the
index in the half (132). -/
def unR : List (Reg64 × Sym) :=
  [(.r14, .var 130), (.r13, .var 100), (.rcx, .var 146), (.r8, .var 132), (.rbp, .var 105)] ++ keepR

/-- The lengths' words of the parent and the new node (regions `r`, `r + 1`). -/
def lensAl (r : Nat) : List (Sym × Nat × Int) := [(.var 100, r, -538), (.var 130, r + 1, -538)]

/-- The unrolled loop's head: the four edges (149, region 6), the lengths (regions 7, 8); R9 the end
(147), RAX the remainder (148). -/
def un0 : Cut2 :=
  mkA 591 [memRo 149 32, memRo 167 2, memRo 168 2] ([(.r9, .var 147), (.rax, .var 148)] ++ unR) unW 0
    ((at8 (.var 130) (.var 146), 6, -544) :: lensAl 7)

/-- ESI the child's index, set once the first child is relinked. -/
def siR : Reg64 × Sym := (.rsi, .un .trunc .W32 (.var 146))

/-- After edge `j`'s load (`j < 3`): the child (166, region 9); from `j = 1` ESI the index. -/
def un (j : Nat) : Cut2 :=
  mkA ([593, 597, 601][j]!) [memRo 149 32, memRo 167 2, memRo 168 2, mem 166 544]
    ([(.rdx, .ptr 9 0), (.r9, .var 147), (.rax, .var 148)] ++ (if j = 0 then [] else [siR]) ++ unR) unW 0
    ((at8 (.var 130) (.var 146), 6, -544) :: lensAl 7)

/-- After the last edge's load: the child (166, region 8). -/
def un4 : Cut2 :=
  mkA 605 [memRo 167 2, memRo 168 2, mem 166 544] ([(.rdx, .ptr 8 0), (.r9, .var 147), (.rax, .var 148), siR] ++ unR)
    unW 654 (lensAl 6)

/-- The remainder's head: the edge (149, region 6); R9 the new node, RAX the steps left (148). -/
def un5 : Cut2 :=
  mkA 615 [memRo 149 8, memRo 167 2, memRo 168 2] ([(.r9, .var 130), (.rax, .var 148)] ++ unR) unW 0
    ((at8 (.var 130) (.var 146), 6, -544) :: lensAl 7)

/-- After the edge's load: the child (166, region 8). -/
def un6 : Cut2 :=
  mkA 617 [memRo 167 2, memRo 168 2, mem 166 544] ([(.rdx, .ptr 8 0), (.r9, .var 130), (.rax, .var 148)] ++ unR)
    unW 654 (lensAl 6)

/-- The half's insertion: the words kept. -/
def hW : List Write :=
  upW ++ [fw 88 104, fw 104 102, fw 160 106, fw 168 103, fw 40 137, fw 32 134, fw 80 140, fw 208 159,
    fw 216 160, fw 224 161, fw 24 132]

/-- The half's registers: R13 the parent, R14 the new node, R15 the index plus one (150). -/
def hR : List (Reg64 × Sym) := [(.r13, .var 100), (.r14, .var 130), (.r15, .var 150)] ++ keepR

/-- After the half's keys' `memmove`: the key's slot (151, region 6, at `240(%rsp)`), the half (152) at
`8(%rsp)`, three times the index (153) at `16(%rsp)`; the values' returns to 670. -/
def ui0 : Cut2 :=
  mk 654 [mem 151 288] ((.rbp, .var 105) :: hR)
    (hW ++ [fw 240 151, fw 8 152, fw 16 153, fw 144 154, fw 248 155, fw 152 156, fw 48 157, fw 96 158]) 670
    [(.var 151, 6, 0)]

/-- RBP `memmove`'s slot's word. -/
def mmR : Reg64 × Sym := (.rbp, .label "memmove")

/-- After the values' `memmove`; the edges' returns to 685. -/
def ui1 : Cut2 :=
  mkA 670 [mem 151 288] (mmR :: hR) (hW ++ [fw 8 152, fw 16 153, fw 152 156, fw 48 157, fw 96 158]) 685
    [(at8 (.var 152) (.var 153), 6, -8)]

/-- After the edges'. -/
def ui2 : Cut2 := mk 685 [] (mmR :: hR) (hW ++ [fw 8 152, fw 48 157, fw 96 158])

/-- **The key's slot in the half** without `memmove`s (151, region 6). -/
def ui3 : Cut2 :=
  mkA 691 [mem 151 288]
    ([(.rsi, .ptr 6 0), (.rcx, .var 153), (.r9, .var 152), (.r8, .var 132), (.r11, .var 158),
      (.r10, .var 157), (.rbp, .var 105)] ++ hR) hW 0 [(at8 (.var 152) (.var 153), 6, -8)]

/-- The half's relinks' registers: R9 the half (152), R11 its old length (158), R10 the children past
the index (157). -/
def hjR : List (Reg64 × Sym) := [(.r9, .var 152), (.r11, .var 158), (.r10, .var 157)] ++ hR

/-- **The half's new edge** (region 6, 162), its length word (region 7, 163), the parent's parent word
(region 8, 164). -/
def ui4 : Cut2 :=
  mkA 701 [mem 162 8, mem 163 2, memRo 164 8] ((.r8, .var 132) :: hjR) hW 0
    [(at8 (.var 152) (.var 132), 6, -552), (.var 152, 7, -538), (.var 100, 8, 0)]

/-- The half's remainder: RDX its edges from the new one (169), RCX the step (121), R11 the steps
(122), RAX the end (125). -/
def hrR : List (Reg64 × Sym) := [(.rdx, .var 169), (.rcx, .var 121), (.rax, .var 125), (.rbp, .var 24)] ++ hjR

/-- The remainder's head: the edge (region 6, 119). -/
def uj0 : Cut2 :=
  mkA 718 [memRo 119 8] (hrR.map fun p => if p.1 = .r11 then (.r11, .var 122) else p) hW 0
    [(at8 (.var 169) (.var 121), 6, 0)]

/-- After the edge's load: the child (166, region 6), the parent's parent word (region 7). -/
def uj1 : Cut2 :=
  mkA 720 [mem 166 544, memRo 164 8]
    ((.rsi, .ptr 6 0) :: hrR.map fun p => if p.1 = .r11 then (.r11, .var 122) else p) hW 0
    [(.var 100, 7, 0)]

/-- The unrolled loop's head: the four edges (124, region 6). -/
def uk0 : Cut2 :=
  mkA 731 [memRo 124 32] ((.rax, .var 125) :: (.rbp, .var 24) :: hjR) hW 0 [(at8 (.var 152) (.var 150), 6, -544)]

/-- After edge `j`'s load (`j < 3`): the child (166, region 7). -/
def uk (j : Nat) : Cut2 :=
  mkA ([733, 736, 740][j]!) [memRo 124 32, mem 166 544]
      ((.rcx, .ptr 7 0) :: (.rax, .var 125) :: (.rbp, .var 24) :: hjR) hW 0
    [(at8 (.var 152) (.var 150), 6, -544)]

/-- After the last edge's load: the child (166, region 6), the parent's parent word (region 7). -/
def uk4 : Cut2 :=
  mkA 744 [mem 166 544, memRo 164 8] ((.rcx, .ptr 6 0) :: (.rax, .var 125) :: (.rbp, .var 24) :: hjR) hW 0
    [(.var 100, 7, 0)]

/-! ## The new root (segment R) -/

/-- The new root's registers: R15 the height (170), R14 the right half (174). -/
def rootR : List (Reg64 × Sym) := [(.r15, .var 170), (.r14, .var 174)] ++ keepR

/-- **The root's split**: RCX, RSI, RDX the key's pointer, length and capacity (171, 172, 173). -/
def rp0 : Cut2 :=
  mk 785 [] ([(.rcx, .var 171), (.rsi, .var 172), (.rdx, .var 173)] ++ rootR) upW 999

/-- The key's words in the frame. -/
def rootW : List Write := upW ++ [fw 168 170, fw 80 172, fw 40 173, fw 32 171]

/-- After the root's load (175); `malloc(640)` returns to 797. -/
def rp1 : Cut2 := mk 794 [] ([(.r13, .var 175), (.rax, .ptr 5 0)] ++ rootR) rootW 797

/-- After it: RAX its result (176), RBP the height (177); `handle_alloc_error` returns to 1004. -/
def rp2 : Cut2 := mk 797 [] ([(.rax, .var 176), (.r13, .var 175), (.rbp, .var 177)] ++ rootR) rootW 1004

/-- The new root (176, region 6). -/
def rp3 : Cut2 :=
  mk 799 [mem 176 640] ([(.rax, .ptr 6 0), (.r13, .var 175), (.rbp, .var 177)] ++ rootR) rootW 1008

/-- **The new root** (region 6), the old (175, region 7) and the right half (174, region 8). -/
def rp4 : Cut2 :=
  mkA 806 [mem 176 640, mem 175 544, mem 174 544]
    ([(.r15, .ptr 6 0), (.r13, .ptr 7 0), (.r14, .ptr 8 0), (.rax, .var 178), (.rbp, .var 177)] ++ keepR)
    rootW 1014

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
