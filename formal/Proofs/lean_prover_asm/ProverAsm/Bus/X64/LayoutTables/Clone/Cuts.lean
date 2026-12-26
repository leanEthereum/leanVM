module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.RtKeep
public import Bridge.ProverX64V3Clmul.Code.Verifier.FieldEGlobal

/-!
# `clone_subtree`'s cuts

`clone_subtree::<Vec<usize>, E, Global>` of the pinned assembly
(`ProverX64V3Clmul.Verifier.FieldEGlobal.code`, 331 directives). The frame (region 0) is the six
pushes, 136 bytes of locals and the callee's return slot: 192 bytes below the return address, so
the body's RSP is the frame's offset 8 and a local at `n(%rsp)` is the frame's `n + 8`. Region 1 is
the result's 24 bytes (RDI), regions 2 and 3 the GOT slots of `malloc` and `memcpy` (read-only).
From the source's first read on, region 4 is the source node (RSI): 544 bytes for a leaf, 640 for
an internal node (read-only). The node being built is region 5 (born, 544 or 640 bytes); in the
internal path a child's clone's root is a born region of 544 bytes while its links are written
(region 5 before the node, 6 after).

A cut's walks reach calls that return to one directive (`Cut.ret`), so a cut follows each null
test of a call's result. A loop's cuts are one per key index `i` (`i < 11`): the offsets of the
`i`th key, value and edge are then constants.

The cuts, with their directives:

- `entry` (0): `malloc(544)` returns to 145 (a leaf); a positive height goes to `ie`;
- the leaf: `lm` (145, `malloc`'s result 20), `lb` (147, the leaf, region 5), the loop `ll i`
  (163, key `i`), `lk i` (172, the key's buffer from `malloc`, 21), `lq i` (174, before its
  `memcpy`), `lc i` (179, after it);
- the internal node: `ie` (13, before the first child's clone), `ir` (19, its result: root 25,
  height 26, length 27), `ia` (22, its root region 5), `im` (25, `malloc`'s result 29), `ib` (27,
  the node, region 6); the loop `il i` (52, key `i`), `ik i` (60, the key's buffer 32), `iq i` (62),
  `ic i` (67, after `memcpy`), `iv i` (73, before child `i + 1`'s clone), `ir2 i` (84, its result:
  root 33, height 34, length 35), `iy i` (88, its root region 6).

A call to a stop entry (`handle_alloc_error`, `raw_vec::handle_error`, `unwrap_failed`, `panic`)
returns to the cut's `ret` too. The landing pads (287 on) are reached by no walk.

Ghosts: 3, 4, 5 the entry's RDX (the height), RSI (the source), RDI (the result); 17 the frame;
18, 19 the GOT slots; 22 a key's buffer in the source, 23 its length, 24 its bytes; 28 the height
minus one; 30 the length so far; 31 the height; 36, 37, 38 a value's words on the stack; the rest
as above.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FieldEGlobal

set_option Elab.async false

@[expose] public section

/-- The code's jump table (`jumpTable code`), as a literal. -/
def jt : List (Nat × Nat) :=
  [(12, 142), (21, 257), (26, 261), (33, 266), (39, 134), (55, 70), (61, 274), (68, 73), (87, 93),
    (90, 103), (91, 231), (97, 251), (102, 231), (107, 236), (131, 52), (141, 222), (146, 270),
    (154, 214), (166, 185), (173, 280), (182, 191), (183, 244), (190, 244), (212, 163), (213, 216),
    (235, 240), (243, 285), (250, 285), (256, 285), (260, 285), (265, 285), (269, 285), (279, 285),
    (289, 311), (293, 318), (302, 323), (304, 316), (308, 311), (314, 326), (320, 323)]

/-- The cuts' directives. -/
def cuts : List Nat := [13, 19, 22, 25, 27, 52, 60, 62, 67, 73, 84, 88, 145, 147, 163, 172, 174, 179]

/-- The GOT slots. -/
def syms : List Label := ["malloc", "memcpy"]

/-- The entry: the frame, the result (RDI, 24 bytes), the GOT slots; `malloc(544)` returns to 145. -/
def entry : Cut2 := Cut2.entryGot 192 [(5, 24)] syms 145

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 192, 8, .var 16⟩, ⟨0, 184, 8, .var 7⟩, ⟨0, 176, 8, .var 15⟩, ⟨0, 168, 8, .var 14⟩,
    ⟨0, 160, 8, .var 13⟩, ⟨0, 152, 8, .var 12⟩, ⟨0, 144, 8, .var 1⟩]

/-- The GOT slots' words. -/
def gotW : List Write := [⟨2, 0, 8, .label "malloc"⟩, ⟨3, 0, 8, .label "memcpy"⟩]

/-- The source, saved at `80(%rsp)`: a pointer into region 4 once the source is a region. -/
def srcW (src : List (Nat × Nat)) : Write := ⟨0, 88, 8, if src = [] then .var 4 else .ptr 4 0⟩

/-- The regions of every cut: the frame, the result, the GOT slots. -/
def rs0 : List (Nat × Nat) := [(17, 200), (5, 24), (18, 8), (19, 8)]

/-- The frame may differ from the entry's (the result is written only at the exits). -/
def dirty0 : List (Nat × Nat × Nat) := [(0, 0, 192)]

/-- A cut at `i`: the regions `rs0`, then `src` (the source, read-only) and the born regions `new`
(`(ghost, size)`, dirty whole, indices from `5`), the registers `regs` and RSP, the words `words`
past the pushes, the GOT slots' and the saved source. -/
def mk (i : Nat) (src : List (Nat × Nat)) (new : List (Nat × Nat)) (regs : List (Reg64 × Sym))
    (words : List Write) (ret : Nat := 0) (bounds : List (Sym × Nat) := []) : Cut2 where
  i := i
  rs := rs0 ++ src ++ new
  regs := (.rsp, .ptr 0 8) :: regs
  words := pushW ++ gotW ++ srcW src :: words
  bounds := bounds
  dirty := dirty0 ++ new.mapIdx fun j q => (4 + src.length + j, 0, q.2)
  born := new.mapIdx fun j _ => 4 + src.length + j
  labels := [(gotLabel "malloc", 2), (gotLabel "memcpy", 3)]
  ro := [2, 3] ++ src.map fun _ => 4
  ret := ret

/-- The source node, a leaf. -/
def srcL : List (Nat × Nat) := [(4, 544)]

/-- The source node, internal. -/
def srcI : List (Nat × Nat) := [(4, 640)]

/-! ## A leaf -/

/-- After `malloc(544)`: RAX its result (20), R14 the result, RBP the source; `handle_alloc_error`
returns to 274. -/
def lm : Cut2 := mk 145 [] [] [(.rax, .var 20), (.r14, .ptr 1 0), (.rbp, .var 4)] [] 274

/-- The leaf (region 5). -/
def lb : Cut2 := mk 147 srcL [(20, 544)] [(.rax, .ptr 5 0), (.r14, .ptr 1 0), (.rbp, .ptr 4 0)] []

/-- The leaf's words the loop keeps: the result at `32(%rsp)`, the leaf's keys and values at `48`
and `40`, the leaf and the height `0` at `56` and `64`; the leaf's length `i`. -/
def leafW (i : Nat) : List Write :=
  [⟨0, 40, 8, .ptr 1 0⟩, ⟨0, 56, 8, .ptr 5 8⟩, ⟨0, 48, 8, .ptr 5 272⟩, ⟨0, 64, 8, .ptr 5 0⟩,
    ⟨0, 72, 8, .lit 0⟩, ⟨5, 538, 2, .lit i⟩]

/-- The loop's registers at key `i`: RBP key `i`'s buffer pointer in the source, R14 `i`, R15 the
leaf. -/
def leafR (i : Nat) : List (Reg64 × Sym) :=
  [(.rbp, .ptr 4 (16 + 24 * i)), (.r14, .lit i), (.r15, .ptr 5 0)]

/-- The loop at key `i`; a nonempty key's `malloc` returns to 172. -/
def ll (i : Nat) : Cut2 := mk 163 srcL [(20, 544)] (leafR i) (leafW i) 172

/-- After the key's `malloc`: RAX its result (21), RBX the key's buffer (22), R12 its length (23),
R13 its bytes (24); `handle_error` returns to 285. -/
def lk (i : Nat) : Cut2 :=
  mk 172 srcL [(20, 544)]
    (leafR i ++ [(.rax, .var 21), (.rbx, .var 22), (.r12, .var 23), (.r13, .var 24)]) (leafW i) 285

/-- Before the key's `memcpy`, which returns to 179. -/
def lq (i : Nat) : Cut2 :=
  mk 174 srcL [(20, 544)]
    (leafR i ++ [(.rax, .var 21), (.rbx, .var 22), (.r12, .var 23), (.r13, .var 24)]) (leafW i) 179

/-- After the key's `memcpy`: its buffer (21) at `0(%rsp)`, R12 its length (23). -/
def lc (i : Nat) : Cut2 :=
  mk 179 srcL [(20, 544)] (leafR i ++ [(.r12, .var 23)]) (leafW i ++ [⟨0, 8, 8, .var 21⟩])

/-! ## An internal node -/

/-- Before the first child's clone, which returns to 19: R14 the result, RBP the source, RDX the
height. -/
def ie : Cut2 := mk 13 srcI [] [(.r14, .ptr 1 0), (.rbp, .ptr 4 0), (.rdx, .var 3)] [] 19

/-- The first child's clone at `8(%rsp)`: its root (25), height (26) and length (27). -/
def cloneW (root : Sym) : List Write :=
  [⟨0, 16, 8, root⟩, ⟨0, 24, 8, .var 26⟩, ⟨0, 32, 8, .var 27⟩]

/-- After the first child's clone: R15 the height minus one (28); `unwrap_failed` returns to 260. -/
def ir : Cut2 :=
  mk 19 srcI [] [(.r14, .ptr 1 0), (.rbp, .ptr 4 0), (.r15, .var 28)] (cloneW (.var 25)) 260

/-- The child's root (region 5); `malloc(640)` returns to 25. -/
def ia : Cut2 :=
  mk 22 srcI [(25, 544)] [(.r14, .ptr 1 0), (.rbp, .ptr 4 0), (.r15, .var 28), (.rbx, .ptr 5 0)]
    (cloneW (.ptr 5 0)) 25

/-- After `malloc(640)`: RAX its result (29), R13 the child's height; `handle_alloc_error` returns
to 265. -/
def im : Cut2 :=
  mk 25 srcI [(25, 544)] [(.r14, .ptr 1 0), (.rbp, .ptr 4 0), (.r15, .var 28), (.rbx, .ptr 5 0),
    (.rax, .var 29), (.r13, .var 26)] (cloneW (.ptr 5 0)) 265

/-- The node (region 6); `unwrap_failed` (the height's overflow) returns to 269. -/
def ib : Cut2 :=
  mk 27 srcI [(25, 544), (29, 640)] [(.r14, .ptr 1 0), (.rbp, .ptr 4 0), (.r15, .var 28),
    (.rbx, .ptr 5 0), (.rax, .ptr 6 0), (.r13, .var 26)] (cloneW (.ptr 5 0)) 269

/-- The node's words the loop keeps (the node region `n`): the node and the height (31) at `8` and
`16(%rsp)`, the result at `32`, the children's height (26, then 28) at `40` and `48`, the node's
keys, values and address at `96`, `88` and `104`; the node's length `i`. -/
def nodeW (n i : Nat) : List Write :=
  [⟨0, 16, 8, .ptr n 0⟩, ⟨0, 24, 8, .var 31⟩, ⟨0, 40, 8, .ptr 1 0⟩, ⟨0, 48, 8, .var 26⟩,
    ⟨0, 56, 8, .var 28⟩, ⟨0, 104, 8, .ptr n 8⟩, ⟨0, 96, 8, .ptr n 272⟩, ⟨0, 112, 8, .ptr n 0⟩,
    ⟨n, 538, 2, .lit i⟩]

/-- The loop's registers at key `i`: R12 `2 + 3 i`, R13 `i`, R15 the length so far (30). -/
def nodeR (i : Nat) : List (Reg64 × Sym) := [(.r12, .lit (2 + 3 * i)), (.r13, .lit i), (.r15, .var 30)]

/-- The loop at key `i`; a nonempty key's `malloc` returns to 60. -/
def il (i : Nat) : Cut2 :=
  mk 52 srcI [(29, 640)] ((.rbp, .ptr 4 0) :: nodeR i) (nodeW 5 i) 60

/-- The key's registers: RBP its buffer in the source (22), R14 its length (23), RBX its bytes (24),
RAX `malloc`'s result (32). -/
def keyR : List (Reg64 × Sym) := [(.rbp, .var 22), (.r14, .var 23), (.rbx, .var 24), (.rax, .var 32)]

/-- After the key's `malloc`; `handle_error` returns to 279. -/
def ik (i : Nat) : Cut2 := mk 60 srcI [(29, 640)] (nodeR i ++ keyR) (nodeW 5 i) 279

/-- Before the key's `memcpy`, which returns to 67. -/
def iq (i : Nat) : Cut2 := mk 62 srcI [(29, 640)] (nodeR i ++ keyR) (nodeW 5 i) 67

/-- After the key's `memcpy`: its buffer (32) at `0(%rsp)`, R14 its length. -/
def ic (i : Nat) : Cut2 :=
  mk 67 srcI [(29, 640)] (nodeR i ++ [(.r14, .var 23)]) (nodeW 5 i ++ [⟨0, 8, 8, .var 32⟩])

/-- `112(%rsp)` is 16-byte aligned (RSP is 8 past a multiple of 16 at the entry): the bound the
`vmovaps` of a value at `112(%rsp)` asks. -/
def valAligned : List (Sym × Nat) := [alignFactAt 0 120 16]

/-- Before child `i + 1`'s clone, which returns to 84: the key's buffer (32) at `0(%rsp)`, R14 its
length. -/
def iv (i : Nat) : Cut2 :=
  mk 73 srcI [(29, 640)] ((.rbp, .ptr 4 0) :: nodeR i ++ [(.r14, .var 23)])
    (nodeW 5 i ++ [⟨0, 8, 8, .var 32⟩]) 84 valAligned

/-- The value's words at `112(%rsp)`. -/
def valW : List Write := [⟨0, 120, 8, .var 36⟩, ⟨0, 128, 8, .var 37⟩, ⟨0, 136, 8, .var 38⟩]

/-- Child `i + 1`'s clone at `56(%rsp)`: its root (33), height (34) and length (35). -/
def clone2W (root : Sym) : List Write :=
  [⟨0, 64, 8, root⟩, ⟨0, 72, 8, .var 34⟩, ⟨0, 80, 8, .var 35⟩]

/-- After child `i + 1`'s clone; the `malloc(544)` of an empty clone returns to 96. -/
def ir2 (i : Nat) : Cut2 :=
  mk 84 srcI [(29, 640)] ((.rbp, .ptr 4 0) :: nodeR i ++ [(.r14, .var 23)])
    (nodeW 5 i ++ [⟨0, 8, 8, .var 32⟩] ++ valW ++ clone2W (.var 33)) 96 valAligned

/-- The child's root (region 6), RBX its length; `panic` (a height mismatch) returns to 243. -/
def iy (i : Nat) : Cut2 :=
  mk 88 srcI [(29, 640), (33, 544)]
    ((.rbp, .ptr 4 0) :: nodeR i ++ [(.r14, .var 23), (.rax, .ptr 6 0), (.rbx, .var 35)])
    (nodeW 5 i ++ [⟨0, 8, 8, .var 32⟩] ++ valW ++ clone2W (.ptr 6 0)) 243 valAligned

end

end ProverAsm.Bus.X64.LayoutTables.Clone
