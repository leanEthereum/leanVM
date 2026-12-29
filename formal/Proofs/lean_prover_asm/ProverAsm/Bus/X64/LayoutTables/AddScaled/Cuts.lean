module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`'s cuts

`<verifier::layout::Form>::add_scaled(&mut self, &other)` of the pinned assembly
(`ProverX64V3Clmul.Verifier.FormAddScaled.code`, 1085 directives). For each entry of `other`, in key
order (`BTreeMap`'s `Iter`, inlined), it clones the key, searches `self` for it and adds
`E::ONE * coefficient` into its value, inserting the key with `E::ZERO` first if it is missing, splitting
full nodes on the way up (`VacantEntry::insert`, inlined).

The frame (region 0) is the six pushes, 312 bytes of locals and the callee's return slot: 368 bytes below
the return address, so the body's RSP is the frame's offset 8 and a local at `n(%rsp)` is the frame's
`n + 8`. Regions 1 to 4 are the GOT slots of `malloc`, `memcpy`, `free` and `memmove` (read-only), region
5 `self`'s 24 bytes (RDI). `self` and its tree at the entry are outer memory
(`Frame.Out 368 ((reg m0 .rdi, 24) :: formBlocks tf)`, as `drop_glue::<[Form]>` has its trees), so every
region of them is born and dirty whole: the root, the height, the length and the nodes change. At the
entry region 1 is `other`'s 24 bytes (RSI) and the slots are 2 to 5, all read-only (the entry's walk does
not touch `self`). Regions from 6 on are the cut's own: a node of `other` (read-only), or memory of
`self`'s tree or a block allocated here (born).

A cut's walks reach at most one call (its `ret`): a cut follows each call and each null test of an
allocation. Where the code writes through an address it loaded (a child's `parent` when a split relinks
it, a node down an edge), the cut is just after the load, so that the loaded value is a region's base
(`σ` gives a new region's base any value).

The cuts, with their directives (`.LBB1163_n` is the code's `.LFormAddScaled_n`):

- the loop (`.LBB1163_5`, 45): `o0` the first entry (the lazy root), `o1` the others (the front's leaf);
- `other`'s front (segment I): `ld` (65) the lazy root's descent a step at a time, `lx j` (84 + j) by 8,
  at its `j`th load; `lt` (94) the first leaf; `ac` (103) the climb, after the parent's load; `ed` (120)
  the descent from the edge after an entry, a step at a time, `ex j` (132 + j) by 8; `kv` (152) the
  entry, after `3 · idx`;
- the key's clone (segment C): `kc1` (164) after `malloc(8 · len)`, `kc2` (166) before `memcpy`, `kc3`
  (171) after it; `k0` (178) an empty key; `er` (262) after `malloc(544)` for an empty `self`, `er2` (264)
  its leaf;
- the search (segment S): `sn` (187) a node, `sk i` (205) its key `i`, `sw i` (218) the key's words,
  `sd` (239) down an edge; `fd` (243) found, `ff` (248) after the clone's `free`;
- the value (segment V): `v` (28) before `E::ONE * coefficient`, `v2` (36) after, adding it in;
- the insertion (segments L, U, R): `vac` (281) the leaf edge where the key goes, and the cuts of
  `insertCuts`, whose templates their segments state.

Ghosts: 3, 4, 5 the entry's RDX, RSI (`other`), RDI (`self`); 16 the return address; 17 the frame; 18
to 21 the GOT slots; 22 the entries left (`200(%rsp)`); 23 the front's leaf (`o0`: `other`'s root), 24
its index (`o0`: the height; `56(%rsp)` from `kv` on); 25, 26, 27 the coefficient (`288(%rsp)`); 28 the
key's clone, 29 its length; 30 a node of `self`, 31 the search's height left; 32 a node of `other`, 33 the
entry's index, 34 three times it; 35, 36 a descent's counters and next node; 37 `8 · len`; 38 the key's
bytes in `other`; 39 `malloc`'s result; 40 a node's length, 41 its keys' end; 42 an edge's index; 43 key
`i`'s bytes, 44 a word's index, 45 the shorter length, 46 key `i`'s length, 47 and 48 the words compared;
49 the entry's index in `self`'s node, 50 three times it, 51 its value, 52 to 54 the product
(`176(%rsp)`), 55 the entries left after this one. Ghosts from 56 on are the insertion's.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-- The code's jump table (`jumpTable code`), as a literal. -/
def jt : List (Nat × Nat) :=
  [(17, 943), (22, 45), (44, 943), (47, 56), (50, 101), (54, 110), (58, 75), (62, 78), (69, 65), (73, 83),
    (74, 94), (77, 94), (81, 94), (93, 83), (99, 51), (104, 981), (109, 101), (112, 147), (117, 250), (125, 120),
    (129, 143), (142, 131), (145, 150), (159, 178), (165, 1016), (174, 256), (176, 184), (183, 259), (195, 205),
    (204, 227), (207, 235), (214, 196), (221, 198), (224, 218), (225, 196), (230, 243), (232, 239), (233, 281),
    (238, 281), (241, 187), (245, 24), (248, 24), (253, 131), (254, 143), (258, 278), (263, 952), (277, 26),
    (280, 28), (283, 292), (285, 297), (287, 334), (291, 354), (296, 26), (301, 324), (333, 776), (335, 344),
    (337, 348), (343, 354), (347, 354), (358, 991), (374, 985), (411, 441), (457, 774), (464, 781), (479, 831),
    (481, 488), (486, 510), (490, 498), (492, 503), (497, 510), (502, 510), (514, 970), (531, 957), (565, 963),
    (569, 975), (580, 586), (584, 615), (610, 591), (613, 622), (621, 615), (636, 691), (689, 701), (709, 750),
    (713, 727), (725, 718), (729, 750), (749, 731), (757, 938), (772, 471), (773, 785), (780, 28), (793, 996),
    (798, 1000), (805, 1005), (812, 1009), (830, 26), (837, 865), (875, 889), (896, 938), (901, 915), (913, 906),
    (918, 938), (937, 919), (942, 28), (956, 1014), (962, 1014), (969, 1014), (974, 1014), (980, 1014),
    (984, 1014), (990, 1014), (995, 1014), (999, 1014), (1004, 1014), (1008, 1014), (1021, 1029), (1033, 1079),
    (1034, 1082), (1037, 1076), (1041, 1044), (1047, 1076), (1052, 1069), (1056, 1063), (1057, 1066), (1062, 1066),
    (1071, 1079), (1072, 1082), (1078, 1082)]

/-- The insertion's cuts (segments L, U, R): the leaf's insertion with room (`lf1`, `lf2`, `lw`), its
split (`ls*`, `lsi`), the climb (`u`, the split of a full parent `us*`, its children's relinks, the
insertion into a parent with room `if*`, `ir`), the new root (`rp*`). -/
def insertCuts : List Nat :=
  [315, 322, 324, 354, 357, 359, 375, 389, 395, 428, 437, 441, 471, 513, 515, 532, 548, 555, 566, 570, 576,
    591, 593, 597, 601, 605, 615, 617, 654, 670, 685, 691, 701, 718, 720, 731, 733, 736, 740, 744, 785, 794,
    797, 799, 806, 831, 853, 860, 865, 886, 889, 906, 908, 919, 921, 924, 928, 932]

/-- The cuts' directives. -/
def cuts : List Nat :=
  [28, 36, 45, 65] ++ (List.range 8).map (84 + ·) ++ [94, 103, 120] ++ (List.range 8).map (132 + ·) ++
    [152, 164, 166, 171, 178, 187, 205, 218, 239, 243, 248, 262, 264, 281] ++ insertCuts

/-- The GOT slots. -/
def syms : List Label := ["malloc", "memcpy", "free", "memmove"]

/-- The entry: the frame, `other`'s 24 bytes (RSI), the GOT slots; `other` read-only too, as the
precondition does not set it apart from the GOT slots. -/
def entry : Cut2 := Cut2.entry 368 [(4, 24)] (gotLabs syms) (gotWords 1 syms) 0 [1, 2, 3, 4, 5]

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 368, 8, .var 16⟩, ⟨0, 360, 8, .var 7⟩, ⟨0, 352, 8, .var 15⟩, ⟨0, 344, 8, .var 14⟩,
    ⟨0, 336, 8, .var 13⟩, ⟨0, 328, 8, .var 12⟩, ⟨0, 320, 8, .var 1⟩]

/-- The GOT slots' words. -/
def gotW : List Write :=
  [⟨1, 0, 8, .label "malloc"⟩, ⟨2, 0, 8, .label "memcpy"⟩, ⟨3, 0, 8, .label "free"⟩,
    ⟨4, 0, 8, .label "memmove"⟩]

/-- `self` at `64(%rsp)`. -/
def selfW : Write := ⟨0, 72, 8, .ptr 5 0⟩

/-- The entries left at `200(%rsp)`. -/
def remW : Write := ⟨0, 208, 8, .var 22⟩

/-- The front's index at `56(%rsp)`. -/
def frontW : Write := ⟨0, 64, 8, .var 24⟩

/-- The coefficient at `288(%rsp)`. -/
def coefW : List Write := [⟨0, 296, 8, .var 25⟩, ⟨0, 304, 8, .var 26⟩, ⟨0, 312, 8, .var 27⟩]

/-- The words from the entry's on: the pushes, the slots, `self`, the entries left. -/
def baseW : List Write := pushW ++ gotW ++ [selfW, remW]

/-- From the entry's key on: the front's index and the coefficient too. -/
def keyW : List Write := baseW ++ frontW :: coefW

/-- The regions of every cut: the frame, the GOT slots, `self`. -/
def rs0 : List (Nat × Nat) := [(17, 376), (18, 8), (19, 8), (20, 8), (21, 8), (5, 24)]

/-- The GOT slots' labels. -/
def labs0 : List (Label × Nat) :=
  [(gotLabel "malloc", 1), (gotLabel "memcpy", 2), (gotLabel "free", 3), (gotLabel "memmove", 4)]

/-- The frame and `self` may differ from the entry's. -/
def dirty0 : List (Nat × Nat × Nat) := [(0, 0, 368), (5, 0, 24)]

/-- `RSP + o` (the frame's `o + 8`) is 16-byte aligned: the bound a `vmovaps` there asks. -/
def aligned (o : Nat) : Sym × Nat := alignFactAt 0 (o + 8) 16

/-- A region of the cut's own: its base ghost and size, whether it is `self`'s tree memory (born and
dirty whole) and whether the walks only read it. -/
structure Own where
  g : Nat
  size : Nat
  born : Bool
  ro : Bool

/-- A node of `other`, read-only. -/
def oth (g size : Nat) : Own := ⟨g, size, false, true⟩

/-- Memory of `self`'s tree or a block allocated here: born, dirty whole, written. -/
def mem (g size : Nat) : Own := ⟨g, size, true, false⟩

/-- Memory of `self`'s tree the walks only read. -/
def memRo (g size : Nat) : Own := ⟨g, size, true, true⟩

/-- A cut at `i`: the regions `rs0` then `own` (from index 6), the registers `regs` and RSP, the words
`words`, the aliases, the bounds, the directive after the call its walks reach. -/
def mk (i : Nat) (own : List Own) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0)
    (al : List (Sym × Nat × Int) := []) (bounds : List (Sym × Nat) := []) : Cut2 where
  i := i
  rs := rs0 ++ own.map fun o => (o.g, o.size)
  regs := (.rsp, .ptr 0 8) :: regs
  words := words
  bounds := bounds
  aliases := al
  dirty := dirty0 ++ (own.zipIdx.filter fun p => p.1.born && !p.1.ro).map fun p => (6 + p.2, 0, p.1.size)
  born := 5 :: (own.zipIdx.filter (·.1.born)).map (6 + ·.2)
  labels := labs0
  ro := [1, 2, 3, 4] ++ (own.zipIdx.filter (·.1.ro)).map (6 + ·.2)
  ret := ret

/-- `self` in R14 (the loop keeps it there until a key's clone). -/
def selfR : Reg64 × Sym := (.r14, .ptr 5 0)

/-- The front in R12 and RBP: the leaf (23) and the index (24). -/
def frontR : List (Reg64 × Sym) := [(.r12, .var 23), (.rbp, .var 24)]

/-! ## The loop -/

/-- The first entry: R12 `0` (the lazy root), RAX `other`'s root (23), RBP its height (24). -/
def o0 : Cut2 := mk 45 [] [(.r12, .lit 0), (.rax, .var 23), (.rbp, .var 24), selfR] baseW

/-- The next entries: the front's leaf (23, region 6, read-only) and index (24); RAX `0`. -/
def o1 : Cut2 := mk 45 [oth 23 544] [(.r12, .ptr 6 0), (.rbp, .var 24), (.rax, .lit 0), selfR] baseW

/-! ## `other`'s front -/

/-- The lazy root's descent a step at a time: the node (32, region 6), the steps done (35), the height's
low three bits (36), the height (24). -/
def ld : Cut2 :=
  mk 65 [oth 32 552] [(.r12, .ptr 6 0), (.rdx, .var 35), (.rcx, .var 36), (.rbp, .var 24), selfR] baseW

/-- By 8, at its `j`th load: the node (32, region 6), the steps left (35). -/
def lx (j : Nat) : Cut2 :=
  mk (84 + j) [oth 32 552] [(if j = 0 then .r12 else .rcx, .ptr 6 0), (.rax, .var 35), (.rbp, .var 24),
    selfR] baseW

/-- The first leaf (32, region 6). -/
def lt : Cut2 := mk 94 [oth 32 544] [(.r12, .ptr 6 0), selfR] baseW

/-- The climb, after the parent's load: the node (32, region 6) at height 35 and its parent (36, region
7); `unwrap_failed` (a climb past the root) returns to 984. -/
def ac : Cut2 :=
  mk 103 [oth 32 544, oth 36 544] [(.r12, .ptr 6 0), (.rcx, .ptr 7 0), (.rax, .var 35), selfR] baseW 984

/-- The entry's node (32) and index (33). -/
def kvR : List (Reg64 × Sym) := [(.rcx, .var 32), (.rdx, .var 33), selfR]

/-- The descent from the edge after the entry, a step at a time: the edge's word (36, region 6), the
steps done (35), the height's low three bits (34), the height (31). -/
def ed : Cut2 :=
  mk 120 [oth 36 8] (kvR ++ [(.rsi, .ptr 6 0), (.r8, .var 35), (.rdi, .var 34), (.rax, .var 31)]) baseW

/-- By 8, at its `j`th load: the edge's word (36, region 6) at the first, then the node; the steps left
(35). -/
def ex (j : Nat) : Cut2 :=
  mk (132 + j) [oth 36 (if j = 0 then 8 else 552)]
    (kvR ++ [(if j = 0 then .rsi else .rax, .ptr 6 0), (.rdi, .var 35)]) baseW

/-- **The entry** at index 33 of node 32 (region 6), RAX three times the index (34); the front after it
(R12, RBP). -/
def kv : Cut2 :=
  mk 152 [oth 32 544] ([(.rcx, .ptr 6 0), (.rdx, .var 33), (.rax, .var 34), selfR] ++ frontR) baseW 164 []
    [(.var 34, 31), aligned 288]

/-! ## The key's clone -/

/-- The key's registers: RBX `8 · len` (37), R14 its bytes in `other` (38), R15 its length (29). -/
def keyR : List (Reg64 × Sym) := [(.rbx, .var 37), (.r14, .var 38), (.r15, .var 29), (.r12, .var 23)]

/-- After `malloc(8 · len)`: RAX its result (39); `raw_vec::handle_error` returns to 1020. -/
def kc1 : Cut2 := mk 164 [] ((.rax, .var 39) :: keyR) keyW 1020

/-- Before the key's `memcpy`, which returns to 171. -/
def kc2 : Cut2 := mk 166 [] ((.rax, .var 39) :: keyR) keyW 171

/-- After it: R13 the clone (28); `malloc(544)` for an empty `self` returns to 262. -/
def kc3 : Cut2 := mk 171 [] [(.r13, .var 28), (.r15, .var 29), (.r12, .var 23)] keyW 262

/-- An empty key; `malloc(544)` for an empty `self` returns to 262. -/
def k0 : Cut2 := mk 178 [] [(.r15, .var 29), selfR, (.r12, .var 23)] keyW 262

/-- After `malloc(544)` for an empty `self`: RAX its result (39), R13 the clone (28); `handle_alloc_error`
returns to 956. -/
def er : Cut2 :=
  mk 262 [] [(.rax, .var 39), (.r13, .var 28), (.r15, .var 29), selfR, (.r12, .var 23)] keyW 956

/-- The new leaf (39, region 6). -/
def er2 : Cut2 :=
  mk 264 [mem 39 544] [(.rax, .ptr 6 0), (.r13, .var 28), (.r15, .var 29), selfR, (.r12, .var 23)] keyW

/-! ## The search -/

/-- The search's registers: RAX the height left (31), RBP the clone (28), R15 its length (29). -/
def searchR : List (Reg64 × Sym) := [(.rax, .var 31), (.rbp, .var 28), (.r15, .var 29), (.r12, .var 23)]

/-- A node of `self` (30, region 6) of `sz` bytes. -/
def sn (sz : Nat) : Cut2 := mk 187 [memRo 30 sz] ((.r13, .ptr 6 0) :: searchR) keyW

/-- The scan's registers at key `i`: R11 the keys, R14 the length (40), RCX the keys' end (41), RDX key
`i`, RDI `i`. -/
def scanR (i : Nat) : List (Reg64 × Sym) :=
  [(.r13, .ptr 6 0), (.r11, .ptr 6 8), (.r14, .var 40), (.rcx, .var 41), (.rdx, .ptr 6 (8 + 24 * i))]

/-- Key `i` of the node (30, region 6). -/
def sk (sz i : Nat) : Cut2 := mk 205 [memRo 30 sz] (scanR i ++ (.rdi, .lit i) :: searchR) keyW

/-- Key `i`'s words: R8 its bytes (43), R9 the word's index (44), RDI the shorter length (45), RSI key
`i`'s length (46); the two words compared (regions 7 and 8, at 43 and 28 plus `8 · j`). -/
def sw (sz i : Nat) : Cut2 :=
  mk 218 [memRo 30 sz, memRo 47 8, memRo 48 8]
    (scanR i ++ [(.rbx, .lit i), (.r8, .var 43), (.r9, .var 44), (.rdi, .var 45), (.rsi, .var 46)] ++ searchR)
    keyW 0
    [(mkAdd64 (.var 43) (mkBin .mul .W64 (.var 44) (.lit 8)), 7, 0),
      (mkAdd64 (.var 28) (mkBin .mul .W64 (.var 44) (.lit 8)), 8, 0)]

/-- Down edge 42 of the internal node (30, region 6). -/
def sd : Cut2 := mk 239 [memRo 30 640] ((.r13, .ptr 6 0) :: (.rbx, .var 42) :: searchR) keyW 0 [] [(.var 42, 12)]

/-- Found: key 49 of the node 30; the clone's `free` returns to 248. -/
def fd : Cut2 := mk 243 [] ([(.r13, .var 30), (.rbx, .var 49)] ++ searchR.drop 1) keyW 248

/-- After the clone's `free`. -/
def ff : Cut2 := mk 248 [] [(.r13, .var 30), (.rbx, .var 49), (.r12, .var 23)] keyW

/-! ## The value -/

/-- Before `E::ONE * coefficient`, which returns to 36: the entry's node (30) and index (49), the front
(R12, RBP). -/
def v : Cut2 := mk 28 [] ([(.r13, .var 30), (.rbx, .var 49), selfR] ++ frontR) keyW 36

/-- After it: the product (52, 53, 54) at `176(%rsp)`, RBX three times the index (50), R15 the entries
left after this one (55); the entry's value (51, region 6, an alias of its address). -/
def v2 : Cut2 :=
  mk 36 [mem 51 24] ([(.r13, .var 30), (.rbx, .var 50), (.r15, .var 55), selfR] ++ frontR)
    (keyW ++ [⟨0, 184, 8, .var 52⟩, ⟨0, 192, 8, .var 53⟩, ⟨0, 200, 8, .var 54⟩]) 0
    [(mkAdd64 (.var 30) (mkBin .mul .W64 (.var 50) (.lit 8)), 6, -272)] [aligned 176]

/-! ## The insertion's start -/

/-- The leaf edge where the key goes: the leaf (30), the edge (49), the leaf's length (40), its keys
(R11, 56); the first `memmove` of an insertion with room returns to 315. -/
def vac : Cut2 :=
  mk 281 [] [(.r13, .var 30), (.rbx, .var 49), (.r14, .var 40), (.r11, .var 56), (.rbp, .var 28),
    (.r15, .var 29), (.r12, .var 23)] keyW 315

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
