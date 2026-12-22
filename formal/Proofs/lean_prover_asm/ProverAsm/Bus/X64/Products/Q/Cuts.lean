module

public import ProverAsm.Bus.X64.Products.E.Cuts

/-!
# `gkr::prove_products_with`'s cuts: `Q`, the quaternary layer's setup

`Q` runs from the quaternary branch of the layers' loop (`.LBB384_242`, directive 2039, the layer
even) to the round loop's head (`RL`, directive 5159), over directives 2039 to 2688, 2773 to 2810
and 3098 to 5158 (the rest of 2689 to 3191 is `CH`'s, the children):

- the three `QuaternaryLayerState::new` (`gkr.rs:886`): each takes `layers[t][layer - 2]` and pads
  its values with ones to a multiple of four;
- the three `coarsen(ones, layer)` (`gkr.rs:889`), inlined, and `Vec::with_capacity(round_count)`;
- `SplitEq::new` and its `eq_table`s (`gkr.rs:899`), and the first message of each tree
  (`round_message`), through `vertical::message`'s or `round_message_scalar`'s dispatch.

Ghosts 200 to 279. R13 holds `2^59` throughout. At `qs`: 200 the point's length (RBX), 201 the layer
(R14). From `h0` on: 202
the current tree's layers' pointer (`2632`, `2656`, `2680(%rsp)`), 204, 205 the point's capacity and
pointer, 206 `3 (layer - 2)` (R15, the index of `layers[t][layer - 2]`'s header in words), 207 the
header's address, 227 `D` (`120(%rsp)`); in a tree's padding 208 its values' length, 209, 210 their
capacity and pointer, 211 the slots the fill writes (region 10, born), 212, 213 the fill loops'
counters, 214 the last slot's index, 215 the constant `F192::ONE` (a label region, read-only), 216
the padded length; 218 to 226 the three trees' values' capacity, pointer and length.

The local area's words (offsets of `(%rsp)`): the point's `Vec` at 488, the layer at 128,
`layer - 2` at 2584, `round_count` at 2288; the vector being padded at 1472 (and at 1216 after);
the trees' `QuaternaryLayerState`s at 672, 776 and 880 (104 bytes each: values, groups, spare,
ones, logical rows), copied to 1808 by `memcpy`.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- **The quaternary layer's start** (`.LBB384_242`, directive 2039), `Q`'s entry: RBX the point's
length (200), R14 the layer (201). -/
def qs : Cut2 := cut3 2039 [(.rbx, .var 200), (.r14, .var 201), (.r13, .lit 576460752303423488)] []

/-- The panics `Q` reaches: the layers' index out of bounds (`.LBB384_1121` to `_1123`), an
allocation's failure (`_1040`, `_1053`, `_1119`, `_1131`, `_1132`), the point's slice (`_1085`). -/
def qPanics : List Nat := [9125, 9128, 9131, 8686, 8724, 9114, 9179, 8918, 9185]

namespace Q

/-- A cut of `Q` (`cut3`): R13 the constant `2^59` throughout (`RL`'s head needs it). -/
def qcut (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) (ro born : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := []) (task : Sym := .lit 0) : Cut2 :=
  cut3 i ((.r13, .lit 576460752303423488) :: regs) words rs al ro born ret dirty task

/-- `layer - 2`. -/
def lm2 : Sym := .bin .add .W64 (.var 201) (.lit 18446744073709551614)

/-- `round_count = D - layer`. -/
def rc : Sym := .bin .sub .W64 (.var 227) (.var 201)

/-- The width, `1 << round_count`. -/
def width : Sym := .bin .shl .W64 (.lit 1) rc

/-- The words from `h0` on: the point's `Vec`, the layer, `layer - 2`, `D`. -/
def wQ : List Write :=
  [⟨8, 488, 8, .var 204⟩, ⟨8, 496, 8, .var 205⟩, ⟨8, 504, 8, .var 200⟩, ⟨8, 128, 8, .var 201⟩,
    ⟨8, 2584, 8, lm2⟩, ⟨8, 120, 8, .var 227⟩]

/-- Tree `t`'s `QuaternaryLayerState` (at `672 + 104 t`): its values (ghosts `218 + 3 t` to `220 + 3 t`,
the capacity, pointer and length), empty `groups` and `spare` (dangling `64`), empty `ones`
(dangling `8`), the width. -/
def wT (t : Nat) (b : Nat := 672) : List Write :=
  let o := b + 104 * t
  [⟨8, o, 8, .var (218 + 3 * t)⟩, ⟨8, o + 8, 8, .var (219 + 3 * t)⟩, ⟨8, o + 16, 8, .var (220 + 3 * t)⟩,
    ⟨8, o + 24, 8, .lit 0⟩, ⟨8, o + 32, 8, .lit 64⟩, ⟨8, o + 40, 8, .lit 0⟩, ⟨8, o + 48, 8, .lit 0⟩,
    ⟨8, o + 56, 8, .lit 64⟩, ⟨8, o + 64, 8, .lit 0⟩, ⟨8, o + 72, 8, .lit 0⟩, ⟨8, o + 80, 8, .lit 8⟩,
    ⟨8, o + 88, 8, .lit 0⟩, ⟨8, o + 96, 8, width⟩]

/-- The words before tree `t`'s state: `round_count` and the trees before it. -/
def wBefore (t : Nat) : List Write :=
  (if t = 0 then [] else [⟨8, 2288, 8, rc⟩]) ++ (List.range t).flatMap wT

/-- The header of `layers[t][layer - 2]`: at the layers' pointer (202) plus `8 · 3 (layer - 2)`. -/
def hdrAl (r : Nat) : Sym × Nat × Int :=
  (.bin .add .W64 (.var 202) (.bin .mul .W64 (.var 206) (.lit 8)), r, 0)

/-- The values' length rounded up to a multiple of four, at least four. -/
def rnd (x : Sym) : Sym :=
  .bin .and .W64 (.bin .add .W64 (.bin .add .W64 (.lit 3) x) (.ite (.cmp .ult .W64 x (.lit 1)) (.lit 1) (.lit 0)))
    (.lit 1152921504606846972)

/-- The values' length. -/
def len : Sym := .var 208

/-- The vector being padded, at 1472: its capacity, pointer, length. -/
def wV : List Write := [⟨8, 1472, 8, .var 209⟩, ⟨8, 1480, 8, .var 210⟩, ⟨8, 1488, 8, len⟩]

/-- `F192::ONE`'s 16 low bytes. -/
def one51 : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51"

/-- `c` with `F192::ONE` (ghost 215, 16 bytes, read-only) as its last region. -/
def withOne (c : Cut2) : Cut2 :=
  { c with
    rs := c.rs ++ [(215, 16)]
    labels := c.labels ++ [(one51, c.rs.length)]
    ro := c.ro ++ [c.rs.length] }

/-- One `QuaternaryLayerState::new` (`t` the tree): the header's cut (`h`, after the bounds check,
RAX the layers' pointer), the cut after `do_reserve_and_handle` (`rv`), the fill's start (`f`), its
four-slot body (`l4`), its one-slot body (`l1`), its last slot (`l0`), the join (`j`); `rR` and `rX`
the registers of the padded length and of the slots to add; `keep` the other live registers. -/
structure New where
  t : Nat
  h : Nat
  rv : Nat
  f : Nat
  l4 : Nat
  l1 : Nat
  l0 : Nat
  j : Nat
  rR : Reg64
  rX : Reg64
  keep : List (Reg64 × Sym)

/-- The registers through the padding. -/
def New.pad (n : New) : List (Reg64 × Sym) :=
  [(n.rR, rnd len), (n.rX, .bin .sub .W64 (rnd len) len)] ++ n.keep

/-- The header: region 10. -/
def New.hC (n : New) : Cut2 :=
  qcut n.h ((.rax, .var 202) :: (.r15, .var 206) :: n.keep.filter (·.1 != .r15)) (wQ ++ wBefore n.t) (rs := [(207, 24)]) (al := [hdrAl 10])

/-- After `do_reserve_and_handle` (`224(%rsp)` the tree, `160(%rsp)` the width from the second tree on). -/
def New.rvC (n : New) : Cut2 :=
  qcut n.rv ((.r12, len) :: n.pad.filter (·.1 != .rdi))
    (wQ ++ wBefore n.t ++ wV ++ if n.t = 0 then [] else [⟨8, 160, 8, width⟩])

/-- The fill's start: RAX the length. -/
def New.fC (n : New) : Cut2 :=
  qcut n.f ((.rax, len) :: (.r12, len) :: n.pad) (wQ ++ wBefore n.t ++ wV)

/-- The four-slot body: RCX the slots (region 10, 96 bytes, born), R12 and RDX the counters. -/
def New.l4C (n : New) : Cut2 := withOne <|
  qcut n.l4 ((.rax, len) :: (.rcx, .ptr 10 0) :: (.rdx, .var 213) :: (.r12, .var 212) :: n.pad)
    (wQ ++ wBefore n.t ++ wV) (rs := [(211, 96)]) (born := [10])

/-- The one-slot body: RCX the slot (region 10, 24 bytes, born), RDX the counter. -/
def New.l1C (n : New) : Cut2 := withOne <|
  qcut n.l1 ((.rax, len) :: (.rcx, .ptr 10 0) :: (.rdx, .var 213) :: n.pad) (wQ ++ wBefore n.t ++ wV)
    (rs := [(211, 24)]) (born := [10])

/-- The last slot: RCX it (region 10, 24 bytes, born), RAX its index (214). -/
def New.l0C (n : New) : Cut2 := withOne <|
  qcut n.l0 ((.rax, .var 214) :: (.rcx, .ptr 10 0) :: n.keep) (wQ ++ wBefore n.t ++ wV)
    (rs := [(211, 24)]) (born := [10])

/-- The join: `rR` the padded length (216). -/
def New.jC (n : New) : Cut2 :=
  qcut n.j ((n.rR, .var 216) :: n.keep) (wQ ++ wBefore n.t ++ wV)

/-- The first tree's. -/
def n0 : New := ⟨0, 2053, 8612, 2074, 2089, 2105, 2115, 2121, .rbx, .r14, [(.r15, .var 206)]⟩

/-- The second's: RDI the width. -/
def n1 : New := ⟨1, 2149, 8625, 2170, 2186, 2202, 2212, 2218, .rbx, .r14, [(.r15, .var 206), (.rdi, width)]⟩

/-- The third's: R15 the padded length, RBX the slots to add, R14 the layer. -/
def n2 : New := ⟨2, 2241, 8639, 2262, 2278, 2294, 2304, 2310, .r15, .rbx, [(.r14, .var 201), (.rdi, width)]⟩

/-- The trees' states copied to 1808 by `memcpy`. -/
def wTs : List Write := (List.range 3).flatMap fun t ↦ wT t ++ wT t 1808

/-! ### The three `coarsen(ones, layer)` -/

/-- The shift, `layer & 62` (`160(%rsp)`). -/
def shift : Sym := .bin .and .W32 (.un .trunc .W32 (.var 201)) (.lit 62)

/-- The mask of the bits below the shift, complemented (`224(%rsp)`). -/
def mask : Sym := .bin .shl .W64 (.lit 18446744073709551615) shift

/-- The words through the coarsenings, `k` of them done: the shift and mask, `round_count`, the
trees' states and their copies at 1808, the copies' `ones` of the first `k` trees the coarsened
runs (ghosts `230 + 3 t` to `232 + 3 t`, capacity, pointer, length). -/
def wC (k : Nat) : List Write :=
  wQ ++ [⟨8, 2288, 8, rc⟩, ⟨8, 160, 8, shift⟩, ⟨8, 224, 8, mask⟩] ++ (List.range 3).flatMap fun t ↦
    wT t ++ (wT t 1808).map fun w ↦
      if t < k ∧ 1808 + 104 * t + 72 ≤ w.off ∧ w.off < 1808 + 104 * t + 96 then
        { w with v := .var (230 + 3 * t + (w.off - (1808 + 104 * t + 72)) / 8) }
      else w

/-- One inlined `coarsen` (`k` the tree): the first loop's head (`a1`, RAX the bytes left (233),
RCX the run (234)) and body (`b1`, the run region 10, read-only); after `malloc` (`pm`, RAX the
block (235)); the block (`bk`, region 10, born, 64 bytes); the second loop's head (`a2`, `cur` the
run (238), RAX, R8 and `lenR` the `Vec`'s pointer, capacity and length (239, 240, 241)) and body
(`b2`); after the reallocation (`ra`, `rb`, RAX the new pointer (243), `capR` the new capacity
(244)); the store (`st`, the slot region 10, born, at the pointer plus `16 ·` the length); the join
(`jn`). `lo`, `hi` (R12) the coarsened run (236, 237), `nxt` the next run (238); `shR`, `mkR` the
shift's and mask's registers in the second loop; `keep` the second loop's other registers. -/
structure Co where
  k : Nat
  a1 : Nat
  pm : Nat
  a2 : Nat
  b2 : Nat
  ra : Nat
  rb : Nat
  st : Nat
  jn : Nat
  lo1 : Reg64
  nxt1 : Reg64
  cur : Reg64
  nxt : Reg64
  lenR : Reg64
  capR : Reg64
  shR : Reg64
  mkR : Reg64
  keep : List (Reg64 × Sym)
  words : List Write

/-- The `Vec` being built. -/
def Co.vec (c : Co) : List (Reg64 × Sym) := [(.rax, .var 239), (.r8, .var 240), (c.lenR, .var 241)]

def Co.a1C (c : Co) : Cut2 :=
  qcut c.a1 [(.rax, .var 233), (.rcx, .var 234), (.rsi, shift), (.rdi, mask)] (wC c.k ++ c.words)

def Co.b1C (c : Co) : Cut2 :=
  qcut (c.a1 + 3) [(.rax, .var 233), (.rcx, .ptr 10 0), (.rsi, shift), (.rdi, mask)] (wC c.k ++ c.words)
    (rs := [(234, 16)]) (ro := [10])

def Co.pmC (c : Co) : Cut2 :=
  qcut c.pm [(.rax, .var 235), (c.lo1, .var 236), (.r12, .var 237), (c.nxt1, .var 238)] (wC c.k ++ c.words)

def Co.bkC (c : Co) : Cut2 :=
  qcut (c.pm + 2) [(.rax, .ptr 10 0), (c.lo1, .var 236), (.r12, .var 237), (c.nxt1, .var 238)]
    (wC c.k ++ c.words) (rs := [(235, 64)]) (born := [10])

def Co.a2C (c : Co) : Cut2 :=
  qcut c.a2 (c.vec ++ [(c.cur, .var 238), (c.shR, shift), (c.mkR, mask)] ++ c.keep) (wC c.k ++ c.words)

def Co.b2C (c : Co) : Cut2 :=
  qcut c.b2 (c.vec ++ [(c.cur, .ptr 10 0), (c.shR, shift), (c.mkR, mask)] ++ c.keep) (wC c.k ++ c.words)
    (rs := [(238, 16)]) (ro := [10])

/-- The words the growth keeps: the old pointer, capacity and length, the new size. -/
def wG : List Write :=
  [⟨8, 48, 8, .var 239⟩, ⟨8, 96, 8, .var 240⟩, ⟨8, 56, 8, .var 241⟩,
    ⟨8, 40, 8, .bin .shl .W64 (.var 244) (.lit 4)⟩]

def Co.grow (c : Co) (i : Nat) : Cut2 :=
  qcut i [(.rax, .var 243), (c.capR, .var 244), (c.nxt, .var 238), (.rbx, .var 236), (.r12, .var 237)]
    (wC c.k ++ c.words ++ wG)

def Co.stC (c : Co) : Cut2 :=
  qcut c.st (c.vec ++ [(c.nxt, .var 238), (.rbx, .var 236), (.r12, .var 237), (c.shR, shift), (c.mkR, mask)] ++
      c.keep) (wC c.k ++ c.words) (rs := [(242, 16)]) (born := [10])
    (al := [(.bin .add .W64 (.var 239) (.bin .shl .W64 (.var 241) (.lit 4)), 10, 0)])

def Co.jnC (c : Co) : Cut2 :=
  qcut c.jn (c.vec ++ [(c.shR, shift), (c.mkR, mask)] ++ c.keep) (wC c.k ++ c.words)

/-- Its cuts. -/
def Co.cuts (c : Co) : List Cut2 :=
  [c.a1C, c.b1C, c.pmC, c.bkC, c.a2C, c.b2C, c.grow c.ra, c.grow c.rb, c.stC, c.jnC]

/-- The first tree's `ones` (`1720(%rsp)`, its end at 2928). -/
def c0 : Co := ⟨0, 2341, 2358, 2366, 2369, 2402, 2407, 2414, 2426, .r14, .r15, .r15, .r14, .r9, .r15,
  .rsi, .rdi, [], []⟩

/-- The second's (`480(%rsp)`, its end at 2600, in RCX through the second loop (245)). -/
def c1 : Co := ⟨1, 2446, 2463, 2473, 2476, 2511, 2516, 2524, 2536, .r15, .r14, .r14, .r15, .r9, .r14,
  .rsi, .rdi, [(.rcx, .var 245)], [⟨8, 2600, 8, .var 245⟩]⟩

/-- The third's (`632(%rsp)`, its end at 2920): the shift in RCX, the mask in RDX, the length in RDI,
RSI `1192(%rsp)` (246). -/
def c2 : Co := ⟨2, 2556, 2573, 2583, 2586, 2622, 2627, 2634, 2648, .r15, .r14, .r14, .r15, .rdi, .r14,
  .rcx, .rdx, [(.rsi, .var 246)], [⟨8, 1192, 8, .var 246⟩]⟩

/-- After `memcpy` copied the trees' states to 1808: R14 the layer. -/
def mc : Cut2 := qcut 2332 [(.r14, .var 201)] (wQ ++ [⟨8, 2288, 8, rc⟩] ++ wTs)

/-- After `malloc` for the round point (`Vec::with_capacity(round_count)`): RAX its block (247), R14
the layer. -/
def rp : Cut2 := qcut 2674 [(.rax, .var 247), (.r14, .var 201)] (wC 3)

/-! ### `SplitEq::new(&point[1..])` -/

/-- The round point's `Vec` (`with_capacity(round_count)`, its block 247, also at 1192). -/
def wR : List Write := [⟨8, 2184, 8, rc⟩, ⟨8, 2192, 8, .var 247⟩, ⟨8, 2200, 8, .lit 0⟩, ⟨8, 1192, 8, .var 247⟩]

/-- `SplitEq::new`'s start (`.LBB384_352`, directive 2773): the layer not the root-most. -/
def se : Cut2 := qcut 2773 [] (wC 3 ++ wR)

/-- The point's length less one, the variables'. -/
def nv : Sym := .bin .add .W64 (.var 200) (.lit 18446744073709551615)

/-- After the first `eq_table` (`lo`, over `point[1..1 + lo_bits]`): `lo_bits` (262), `lo` at 1472
(248 to 250, its capacity, pointer, length). -/
def wE1 : List Write :=
  [⟨8, 272, 8, .var 262⟩, ⟨8, 1472, 8, .var 248⟩, ⟨8, 1480, 8, .var 249⟩, ⟨8, 1488, 8, .var 250⟩]

/-- `lo`'s length over eight, `lo8`'s. -/
def n8 : Sym := .bin .shr .W64 (.var 250) (.lit 3)

/-- `lo`'s pointer and length kept, `lo8`'s length. -/
def wE2 : List Write := [⟨8, 280, 8, .var 249⟩, ⟨8, 288, 8, .var 250⟩, ⟨8, 128, 8, n8⟩]

/-- `ws` but the words in `[lo, hi)` and at `offs`. -/
def drop (ws : List Write) (lo hi : Nat) (offs : List Nat) : List Write :=
  ws.filter fun w ↦ ¬ (lo ≤ w.off ∧ w.off < hi) ∧ w.off ∉ offs

/-- The words of `SplitEq::new` after the first `eq_table`. -/
def wE : List Write := wC 3 ++ wR ++ wE1

/-- From `lo8`'s allocation on: the trees' states at 672 (now scratch), the layer (now `lo8`'s
length) and the shift dropped. -/
def wE' : List Write := drop wE 672 984 [128, 160] ++ wE2

/-- The registers through `SplitEq::new`: RBX the variables' count, R12 the point's pointer. -/
def rE : List (Reg64 × Sym) := [(.rbx, nv), (.r12, .var 205)]

/-- After the first `eq_table`. -/
def et1 : Cut2 := qcut 2792 rE wE

/-- After `posix_memalign` (`lo8`'s block, 64-aligned, at 672 (252)): EAX its status (251). -/
def pa : Cut2 :=
  qcut 2807 ((.rax, .var 251) :: (.r14, n8) :: rE)
    (wE' ++ [⟨8, 160, 8, .bin .mul .W64 n8 (.lit 192)⟩, ⟨8, 672, 8, .var 252⟩])

/-- `lo8`'s loop (`.LBB384_398`): eight entries of `lo` (region 10, 192 bytes, read-only, at `lo`'s
pointer plus RAX less 160) to one `F192x8` (region 11, born, at the block plus RAX less 160), RAX
the offset (253), RCX the turns left (254). -/
def l8 : Cut2 :=
  let c := qcut 3110 ([(.rax, .var 253), (.rcx, .var 254), (.rdx, .var 249), (.r15, .var 252)] ++ rE)
    wE' (rs := [(255, 192), (256, 192)])
    (al := [(.bin .add .W64 (.var 249) (.var 253), 10, 160), (.bin .add .W64 (.var 252) (.var 253), 11, 160)])
    (ro := [10]) (born := [11])
  { c with bounds := c.bounds ++ [(.bin .and .W64 (.ptr 11 0) (.lit 31), 1)] }

/-- After the second `eq_table` (`hi`, at 672: 263 to 265): R12 `lo`'s capacity, R14 `lo_bits`, R15
`lo8`'s block (252, `64` when empty). -/
def et2 : Cut2 :=
  qcut 3155 [(.r12, .var 248), (.r14, .var 262), (.r15, .var 252)]
    (wE' ++ [⟨8, 672, 8, .var 263⟩, ⟨8, 680, 8, .var 264⟩, ⟨8, 688, 8, .var 265⟩])

/-! ### The first messages: `trees.each_ref().map(|tree| tree.round_message(&eq))` -/

/-- The `SplitEq` at 1216 (80 bytes): `lo` (248 to 250), `hi` (263 to 265), `lo8` (its length `n8`,
block 252), `lo_bits` (262); `hi`'s pointer and length at 432 and 376, `lo_bits & 63` at 272 and the
mask `-1 << (lo_bits & 63)` at 456; the trees' states' addresses at 1344. -/
def wSE : List Write :=
  [⟨8, 1216, 8, .var 248⟩, ⟨8, 1224, 8, .var 249⟩, ⟨8, 1232, 8, .var 250⟩, ⟨8, 1240, 8, .var 263⟩,
    ⟨8, 1248, 8, .var 264⟩, ⟨8, 1256, 8, .var 265⟩, ⟨8, 1264, 8, n8⟩, ⟨8, 1272, 8, .var 252⟩,
    ⟨8, 1280, 8, n8⟩, ⟨8, 1288, 8, .var 262⟩, ⟨8, 432, 8, .var 264⟩, ⟨8, 376, 8, .var 265⟩,
    ⟨8, 272, 8, .bin .and .W32 (.var 262) (.lit 63)⟩,
    ⟨8, 456, 8, .bin .shl .W64 (.lit 18446744073709551615) (.bin .and .W32 (.var 262) (.lit 63))⟩,
    ⟨8, 1344, 8, .ptr 8 1808⟩, ⟨8, 1352, 8, .ptr 8 1912⟩, ⟨8, 1360, 8, .ptr 8 2016⟩]

/-- The words through the messages: the point, `D`, `layer - 2`, the round point, the trees' states'
copies at 1808, the `SplitEq`. -/
def wM : List Write :=
  drop wE' 0 1808 [] ++ wQ.filter (·.off ∉ [128]) ++ [⟨8, 2288, 8, rc⟩] ++ wR ++ wSE

/-- The trees' loop's head (`.LBB384_403`, directive 3207), at tree `k` (each tree its own cuts, so
that the tree's state is at a known offset): RDX `k`, RCX its state's address's slot. The messages
before it (`672 + 96 j`) are the invariant's, not words of the cut. -/
def tl (k : Nat) : Cut2 := qcut 3207 [(.rdx, .lit k), (.rcx, .ptr 8 (1344 + 8 * k))] wM

end Q

end

end ProverAsm.Bus.X64.Products
