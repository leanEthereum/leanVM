module

public import ProverAsm.Bus.X64.Products.E.Cuts

/-!
# `gkr::prove_products_with`'s cuts: `BL`, the three inlined `build_layers`

The loop over the three trees from `.LBB384_35` (directive 310), unrolled: every cut is a
function of the tree `t` (`0`, `1`, `2`), so that the tree's `Leaves` are region 1 at `96 t`,
and the layers' `Vec` of each tree is stored at a known `672 + 24 t`. Tree 0's head is `E`'s `bl`,
the heads of trees 1 and 2 are `hd 1`, `hd 2`; after tree 2 the walk reaches `R`'s `rt` (1207).
Per tree, `build_layers` (`gkr.rs:132`) inlined:

- the stash of the `Leaves`' words (`c339`, after `malloc` of `layers`' `24 (D + 1)` bytes, ghost
  44); the fill of the `D` empty headers: groups of sixteen (`c357`, `c375`, `c389`, each 384
  bytes), four a turn (`c460`, `c468`), one a turn (`c487`), the last (`c494`);
- `layers[0]` the values (`c505`), `layers[2]` the fours (`c548`, `D ≥ 2`), `layers[4]` the
  sixteens (`c582`, `D ≥ 4`), the others freed (`c528`; the sixteens' `free`, `c573`, then `c574`);
- the levels' loop (`c641`, level ghost 58, `224(%rsp)` the next level, ghost 72): `next`'s
  `malloc` (`c670`, ghost 60), `next_level` (`c678`): serially `products_into` (`c737`), else
  `for_each_chunks_mut` inlined (`c704`): inline (`c723`) or published on the pool (`c748`), the
  wake loop (`c1013`, `c1021`, `c1032`), `drain` (`c782`, after it `c787`), the wait (`c790`, `c801`), the locks'
  release (`c1094`), joined at `c853`; the tail's product (`c861`, `c867`, `c873` by the tail's length);
  `layers[level + 2]` (`c992`);
- the binary root (`c603`): one value copied (`c616`, `c618`) or two multiplied (`c1117`, `c1130`,
  `c1132`), to `layers[D]` (`c1183`); the `ones` freed (`c1196`, `c1206`); the layers' `Vec` stored (`c297`,
  `.LBB384_34`).

A cut's walk calls at most one function that returns (to its cut's `ret`). The walks also stop at
the calls that a cut's facts make infeasible (`infeasible`: the `free`s of a header just written
empty, the `OnceLock` setups, the futex's slow paths, the panic count's), at the calls of stop entries
(`stopSites`: the panics) and at directives 403 (a fourth group of sixteen, `D ≥ 64`) and 536 (a
capacity of `2^64 - 1`), which the cut's facts refute.

A cut's words and registers hold no load (`tsub`): the `Leaves`' words are ghosts 90 to 100
(`lv`). A cut's own regions start at `o0`, after the constants and statics (`Products.consts`).

Ghosts (`BL` owns 44 to 119): 44 `layers`' block; 47 a group's base; 48, 49 and 50, 51 the fill
loops' header and count; 52 `layers[D]`; 58 the level, 72 the next; 59 `layers[level]`; 60 `next`;
61, 62 `current`'s pointer and length; 63, 64 `layers[2]`, `layers[4]`; 69 the
pool; 70, 71 the workers and the wake loop's end; 73 to 80 the tail's and the root's regions and
the root's length; 81 to 83 the wake loop's offset, worker and parker; 84 the tail's flag; 85
`next`'s length; 86, 108 to 110 the wait's counts; 88 the fill's first header; 89 a worker's
thread; 102 to 107 the root's two values; 111 to 119 the layers' `Vec`s of the trees before `t`.
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.E

@[expose] public section

/-! ## The template -/

/-- A cut's first own region: after the base regions, the constants and `IN_TASK`'s byte (`cut3`). -/
abbrev o0 : Nat := own 0

/-- `E`'s words, the tree `t` at `128`. -/
def wBt (t : Nat) : List Write := (wB.filter (·.off != 128)) ++ [⟨8, 128, 8, .lit t⟩]

/-- The layers' `Vec`s of the trees before `t`, at `672 + 24 t'`: ghosts 111 on. -/
def vecsW (t : Nat) : List Write := (List.range (3 * t)).map fun k => ⟨8, 672 + 8 * k, 8, .var (111 + k)⟩

/-- The tree's `Leaves`' word at `o`: ghost `90 + o / 8`. -/
def lv (o : Nat) : Sym := .var (90 + o / 8)

/-- The words the head stashes: the next tree's offset, the `Leaves`' words, the tree's offset. -/
def wLv (t : Nat) : List Write :=
  [⟨8, 352, 8, .lit (96 * (t + 1))⟩, ⟨8, 224, 8, lv 0⟩, ⟨8, 96, 8, lv 8⟩, ⟨8, 160, 8, lv 24⟩,
    ⟨8, 40, 8, lv 32⟩, ⟨8, 48, 8, lv 56⟩, ⟨8, 56, 8, lv 64⟩, ⟨8, 512, 8, lv 72⟩, ⟨8, 296, 8, .lit (96 * t)⟩,
    ⟨8, 80, 8, lv 80⟩]

/-- Those the levels' loop keeps: the offsets, the `ones`' capacity and pointer. -/
def wLvK (t : Nat) : List Write :=
  [⟨8, 352, 8, .lit (96 * (t + 1))⟩, ⟨8, 512, 8, lv 72⟩, ⟨8, 296, 8, .lit (96 * t)⟩, ⟨8, 80, 8, lv 80⟩]

/-- A cut of `BL` for tree `t`: `E`'s regions and words, the earlier trees' `Vec`s, the stashed
words (`wLvK` unless `full`), the own regions `rs` from `o0`, `IN_TASK`'s byte `task`. -/
def cB (t i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) (ro born : List Nat := []) (vr : List (RegMm × List Sym) := [])
    (full : Bool := false) (ret : Nat := 0) (dirty : List (Nat × Nat × Nat) := []) (task : Sym := .lit 0) :
    Cut2 :=
  { cut3 i regs (wBt t ++ vecsW t ++ (if full then wLv t else wLvK t) ++ words) rs al ro born ret dirty task
    with vregs := vr }

def two59 : Sym := .lit 576460752303423488
def two63 : Sym := .lit 9223372036854775808
def x3 (x : Sym) : Sym := .bin .add .W64 x (.bin .mul .W64 x (.lit 2))
def d1 : Sym := .bin .add .W64 (.var 26) (.lit 1)

/-! ## The head and the fill -/

/-- **Tree `t`'s head** (`.LBB384_35`, directive 310) for `t = 1, 2`: RAX `96 t`, the earlier trees'
`Vec`s. Tree 0's is `E`'s `bl`. -/
def hd (t : Nat) : Cut2 := cut3 310 [(.rax, .lit (96 * t)), (.r15, two59)] (wBt t ++ vecsW t) (ret := 339)

/-- Tree `t`'s head: `bl` for tree 0, else `hd t`. -/
def head (t : Nat) : Cut2 := if t = 0 then bl else hd t

/-- `layers`' block (44) in its slot. -/
def bw : List Write := [⟨8, 464, 8, .var 44⟩]

def kp : List (Reg64 × Sym) := [(.rbx, two59), (.r13, lv 48), (.r14, lv 40), (.r15, lv 16)]

/-- After `malloc` of `layers` (44): the `Leaves`' words stashed. -/
def c339 (t : Nat) : Cut2 := cB t 339 ((.rax, .var 44) :: kp) [] (full := true)

/-- The empty header's words, `.LCPI384_0` and `_1`. -/
def v01 : List (RegMm × List Sym) := [(.mm0, [.lit 0, .lit 0, .lit 8, .lit 0]), (.mm1, [.lit 8, .lit 0, .lit 0, .lit 8])]
def d112 : Sym := .bin .and .W32 (.un .trunc .W32 (.var 26)) (.lit 112)

/-- `.LBB384_41`: the first sixteen headers, the block's first 384 bytes. -/
def c357 (t : Nat) : Cut2 :=
  cB t 357 ((.rax, .var 26) :: kp) bw (rs := [(44, 384)]) (al := [(.var 44, o0, 0)]) (born := [o0]) (vr := v01)
    (full := true)

/-- The next groups of sixteen, from `44 + 384 k` (47). -/
def grp (t i : Nat) (o : Int) : Cut2 :=
  cB t i ((.rax, .var 26) :: (.rcx, d112) :: (.rdx, .var 44) :: kp) bw (rs := [(47, 384)]) (al := [(.var 44, o0, o)])
    (born := [o0]) (vr := v01 ++ [(.mm2, [.lit 0, .lit 8])]) (full := true)
def c375 (t : Nat) : Cut2 := grp t 375 (-384)
def c389 (t : Nat) : Cut2 := grp t 389 (-768)

/-- `.LBB384_46`: past the groups of sixteen. -/
def c453 (t : Nat) : Cut2 := cB t 453 ((.rax, .var 26) :: (.rcx, d112) :: kp) bw (vr := v01) (full := true)

/-- `.LBB384_48`: the four-header loop from header RCX (88). -/
def c460 (t : Nat) : Cut2 := cB t 460 ((.rcx, .var 88) :: kp) bw (vr := v01) (full := true)

/-- `.LBB384_49`'s body: four headers a turn at RCX (48), RAX the count (49). -/
def c468 (t : Nat) : Cut2 :=
  cB t 468 ((.rcx, .ptr o0 0) :: (.rax, .var 49) :: kp) bw (rs := [(48, 96)]) (born := [o0])
    (vr := v01 ++ [(.mm2, [.lit 0, .lit 8, .lit 0, .lit 0])]) (full := true)

/-- `.LBB384_52`'s body: a header a turn at RAX - 16 (50), RCX the count (51). -/
def c487 (t : Nat) : Cut2 :=
  cB t 487 ((.rax, .ptr o0 16) :: (.rcx, .var 51) :: kp) bw (rs := [(50, 24)]) (born := [o0]) (full := true)

/-- `layers[D]`'s header. -/
def w576 : Sym := x3 (.var 26)
def aD : Sym × Nat × Int := (.bin .add .W64 (.var 44) (.bin .mul .W64 w576 (.lit 8)), o0, 0)

/-- `.LBB384_53`: the headers but the last written. -/
def c494 (t : Nat) : Cut2 := cB t 494 kp bw (rs := [(52, 24)]) (al := [aD]) (full := true)

/-! ## The leaves' levels -/

/-- `layers`' `Vec`. -/
def lw : List Write := [⟨8, 1472, 8, d1⟩, ⟨8, 1480, 8, .var 44⟩, ⟨8, 1488, 8, d1⟩]
def bwl : List Write := bw ++ lw

/-- `layers` built, its first header to take the values. -/
def c505 (t : Nat) : Cut2 :=
  cB t 505 [(.rbx, two59), (.r12, lv 48), (.r13, .var 44), (.r14, lv 40), (.r15, lv 16)] bwl (rs := [(44, 24)])
    (al := [(.var 44, o0, 0)]) (full := true) (ret := 528)

/-- After `free` of the fours (`D < 2`). -/
def c528 (t : Nat) : Cut2 :=
  cB t 528 [(.rbx, two59), (.r12, lv 48), (.r13, .var 44), (.r14, lv 40), (.r15, two59)] bwl (full := true)

/-- `.LBB384_63` (`D ≥ 2`): `layers[2]` to take the fours. -/
def c548 (t : Nat) : Cut2 :=
  cB t 548 [(.rax, .var 26), (.rcx, lv 24), (.r12, lv 48), (.r13, .var 44), (.r14, lv 40), (.r15, two59)] bwl
    (rs := [(63, 24)]) (al := [(.var 44, o0, -48)]) (full := true)

/-- The `free` of the sixteens (`D < 4`, directive 573): RDI their buffer, R14 the level (58). -/
def c573 (t : Nat) : Cut2 :=
  cB t 573 [(.rdi, lv 56), (.rbx, two63), (.r13, .var 44), (.r14, .var 58), (.r15, two59)] bwl (full := true)
    (ret := 574)

/-- After `free` of the sixteens (`D < 4`): R14 the level (58). -/
def c574 (t : Nat) : Cut2 := cB t 574 [(.rbx, two63), (.r13, .var 44), (.r14, .var 58), (.r15, two59)] bwl

/-- `.LBB384_70` (`D ≥ 4`): `layers[4]` to take the sixteens. -/
def c582 (t : Nat) : Cut2 :=
  cB t 582 [(.rax, .var 26), (.r12, lv 48), (.r13, .var 44), (.r15, two59)] bwl (rs := [(64, 24)])
    (al := [(.var 44, o0, -96)]) (full := true)

/-! ## The levels' loop -/

/-- The next level (72). -/
def lvW : List Write := [⟨8, 224, 8, .var 72⟩]
def aL : Sym × Nat × Int := (.bin .add .W64 (.var 44) (.bin .mul .W64 (x3 (.var 58)) (.lit 8)), o0, 0)

/-- `.LBB384_79`, the levels' loop: `layers[level]` (59). -/
def c641 (t : Nat) : Cut2 :=
  cB t 641 [(.rax, .var 26), (.rbx, two63), (.r14, .var 58), (.r15, two59)] (bwl ++ lvW) (rs := [(59, 24)]) (al := [aL])
    (ret := 670)

/-- `.LBB384_74`: the binary root, or the levels done. -/
def c603 (t : Nat) : Cut2 :=
  cB t 603 [(.rax, .var 26), (.rbx, two63), (.r14, .var 58), (.r15, two59)] (bwl ++ lvW) (rs := [(59, 24)]) (al := [aL])
    (ret := 616)

def nL : Sym := .var 62
def fullS : Sym := .bin .shr .W64 nL (.lit 2)
def remS : Sym := .bin .and .W64 nL (.lit 3)
/-- Whether the level has a tail (84, the code's `setne`). -/
def neS : Sym := .var 84
def mask : Sym := .lit 576460752303423484
def capS : Sym := .bin .and .W64 (.bin .add .W64 (.lit 3) (.bin .add .W64 fullS neS)) mask
/-- `next`'s length (85): `⌈n / 4⌉`, at most its capacity. -/
def nxS : Sym := .var 85

/-- A level's words: `current`'s pointer (61), its remainder and full rows, the mask, `next`'s
capacity. -/
def nxW : List Write := [⟨8, 40, 8, .var 61⟩, ⟨8, 56, 8, remS⟩, ⟨8, 48, 8, fullS⟩, ⟨8, 1440, 8, mask⟩, ⟨8, 96, 8, capS⟩]
def lvB : List Write := bwl ++ lvW ++ nxW
def lvN : List Write := lvB ++ [⟨8, 160, 8, .var 60⟩]

/-- After `malloc` of `next` (60). -/
def c670 (t : Nat) : Cut2 := cB t 670 [(.rax, .var 60), (.r12, neS), (.r13, nL), (.r14, .var 44)] lvB

/-- `.LBB384_83`: `next` in its slot. -/
def c678 (t : Nat) : Cut2 := cB t 678 [(.r12, neS), (.r13, nL), (.r14, .var 44)] lvN (ret := 737)

/-- After `products_into`. -/
def c737 (t : Nat) : Cut2 :=
  cB t 737 [(.rbx, fullS), (.r12, nxS), (.r13, nL), (.r14, .var 44), (.r15, .var 61)] lvN

/-- The tail's rows and `next[full]`. -/
def tailA : Sym := .bin .add .W64 (.var 61) (.bin .mul .W64 (x3 (.bin .and .W64 nL mask)) (.lit 8))
def outA : Sym := .bin .add .W64 (.var 60) (.bin .mul .W64 (x3 fullS) (.lit 8))

/-- The tail's rows' ghosts: 75, 73, 74. -/
def rowG : List Nat := [75, 73, 74]

/-- The tail's cuts: its first `n` rows (`rowG`, 24 bytes each, read-only: the first at `o0`, the
others after `next[full]`), `next[full]` (76, born, at `o0 + 1`). An edge to the next row's cut
inherits the rows read so far. A row after the first is read off `tailA` at its three words'
offsets, each an alias. -/
def tailC (t i n : Nat) (regs : List (Reg64 × Sym)) : Cut2 :=
  cB t i regs lvN (rs := [(75, 24), (76, 24)] ++ ((rowG.take n).drop 1).map (·, 24))
    (al := [(tailA, o0, 0), (outA, o0 + 1, 0)] ++
      ((List.range n).drop 1).flatMap fun k =>
        ([0, 8, 16] : List Nat).map fun j => (.bin .add .W64 tailA (.lit (24 * k + j)), o0 + 1 + k, Int.ofNat j))
    (ro := o0 :: ((List.range n).drop 1).map (o0 + 1 + ·)) (born := [o0 + 1])
def tR : List (Reg64 × Sym) := [(.rbx, fullS), (.r12, nxS), (.r14, .var 44), (.r15, .var 61)]
def andM : Sym := .bin .and .W64 nL mask

/-- `.LBB384_114`: the tail's product. -/
def c861 (t : Nat) : Cut2 := tailC t 861 1 ((.r10, remS) :: (.r13, nL) :: tR)
def c867 (t : Nat) : Cut2 := tailC t 867 2 ((.rax, x3 andM) :: (.r10, remS) :: tR)
def c873 (t : Nat) : Cut2 := tailC t 873 3 ((.rax, x3 andM) :: (.rdi, tailA) :: (.r10, remS) :: tR)

/-- `.LBB384_120`: `layers[level + 2]` (79) to take `next`. -/
def c992 (t : Nat) : Cut2 :=
  cB t 992 [(.r12, nxS), (.r14, .var 44)] lvN (rs := [(79, 24)])
    (al := [(.bin .add .W64 (.var 44) (.bin .mul .W64 (x3 (.var 72)) (.lit 8)), o0, 0)])

/-! ## The binary root and the tree's end -/

/-- After `malloc` of the root's copy (77), R14 the single value's address (78). -/
def c616 (t : Nat) : Cut2 := cB t 616 [(.rax, .var 77), (.r12, two59), (.r14, .var 78)] (bwl ++ lvW)

/-- The copy not null: its block (77, born). -/
def c618 (t : Nat) : Cut2 :=
  cB t 618 [(.rax, .var 77), (.r12, two59), (.r14, .ptr (o0 + 1) 0)] (bwl ++ lvW) (rs := [(77, 24), (78, 24)])
    (al := [(.var 77, o0, 0)]) (ro := [o0 + 1]) (born := [o0])

/-- `.LBB384_140`: the two values (78). -/
def c1117 (t : Nat) : Cut2 :=
  cB t 1117 [(.rax, .var 80), (.r14, .ptr o0 0), (.r15, two59)] (bwl ++ lvW) (rs := [(78, 48)]) (ro := [o0])
    (ret := 1130)

/-- The two values stashed (102 to 107). -/
def wRoot : List Write := bwl ++ lvW ++ [⟨8, 224, 8, .var 102⟩, ⟨8, 232, 8, .var 103⟩, ⟨8, 160, 8, .var 105⟩, ⟨8, 168, 8, .var 106⟩]

/-- After `malloc` of the root (77). -/
def c1130 (t : Nat) : Cut2 :=
  cB t 1130 [(.rax, .var 77), (.r12, two59), (.r14, .var 107), (.r15, .var 104)] wRoot (rs := [(78, 48)]) (ro := [o0])

/-- The root not null: its block (77, born). -/
def c1132 (t : Nat) : Cut2 :=
  cB t 1132 [(.rax, .var 77), (.r12, two59), (.r14, .var 107), (.r15, .var 104)] wRoot
    (rs := [(77, 24), (78, 48)]) (al := [(.var 77, o0, 0)]) (ro := [o0 + 1]) (born := [o0])

/-- `.LBB384_143`: the root (77) to `layers[D]`. -/
def c1183 (t : Nat) : Cut2 := cB t 1183 [(.rbx, .var 77), (.r12, two59)] bwl (rs := [(52, 24)]) (al := [aD])

/-- `.LBB384_146`: the tree's layers built. -/
def c1196 (t : Nat) : Cut2 := cB t 1196 [(.r15, two59)] bwl (ret := 1206)

/-- The layers' `Vec`, to store. -/
def hW : List Write := [⟨8, 1808, 8, d1⟩, ⟨8, 1816, 8, .var 44⟩, ⟨8, 1824, 8, d1⟩]

/-- After `free` of the `ones`. -/
def c1206 (t : Nat) : Cut2 := cB t 1206 [(.r15, two59)] (bwl ++ hW)

/-- `.LBB384_34`: the layers' `Vec` to store at `672 + 24 t`. -/
def c297 (t : Nat) : Cut2 := cB t 297 [(.r15, two59)] (bwl ++ hW)

/-! ## `next_level`'s dispatch -/

/-- The closure's environment: `992 → 2336`, `2336 → 2944`, `2344 → 1808` (the chunks' view:
`next`, 512, the full rows), `2944 → 1728` (`current`'s pointer and length). -/
def envW : List Write :=
  [⟨8, 992, 8, .ptr 8 2336⟩, ⟨8, 2344, 8, .ptr 8 1808⟩, ⟨8, 2336, 8, .ptr 8 2944⟩, ⟨8, 1824, 8, fullS⟩,
    ⟨8, 1816, 8, .lit 512⟩, ⟨8, 1808, 8, .var 60⟩, ⟨8, 2944, 8, .ptr 8 1728⟩, ⟨8, 1736, 8, nL⟩, ⟨8, 1728, 8, .var 61⟩]

/-- A dispatch's cut: `IN_TASK`'s byte `task` (set but at `c704`), with `pool` the pool (`o0`, 69,
born and dirty: the runtime's) and a worker's bytes `ex` (`o0 + 1`). -/
def dispC (t i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write) (pool : Bool := true)
    (ex : List (Nat × Nat) := []) (exA : List (Sym × Nat × Int) := []) (ret : Nat := 0)
    (task : Sym := .lit 1) : Cut2 :=
  cB t i regs (lvN ++ envW ++ ws) (rs := (if pool then [(69, 640)] else []) ++ ex)
    (al := (if pool then [(.var 69, o0, 0)] else []) ++ exA) (born := if pool then [o0] else [])
    (dirty := if pool then [(o0, 0, 640)] else []) (ret := ret) (task := task)

/-- The dispatch's frame words: the pool, its dispatch lock, the poison flag. -/
def dW : List Write := [⟨8, 336, 8, .var 69⟩, ⟨8, 384, 8, .bin .add .W64 (.var 69) (.lit 536)⟩, ⟨8, 304, 4, .lit 0⟩]
def kD : List (Reg64 × Sym) := [(.r12, nxS), (.r13, nL)]

/-- The dispatch (`c678`'s `≥ 8192` branch, directive 704): RAX `IN_TASK`'s address, its byte clear. -/
def c704 (t : Nat) : Cut2 :=
  dispC t 704 [(.rax, .ptr 24 0), (.r12, nxS), (.r13, nL), (.r14, .var 44)] [] (pool := false) (ret := 723)
    (task := .lit 0)

/-- After `POOL`'s word is read (`.LBB384_93`): RDX the pool (69). -/
def c748 (t : Nat) : Cut2 := dispC t 748 ([(.rdx, .var 69), (.r14, .var 44)] ++ kD) []

/-- After the inline `for_each`. -/
def c723 (t : Nat) : Cut2 := dispC t 723 ((.r14, .var 44) :: kD) [] (pool := false)

/-- The wake loop's head (`.LBB384_124`): RBX the workers (70), R14 the offset (81), R15 the end
(71), the worker `R14 / 24 + 1` (`o0 + 1`, 82). -/
def c1013 (t : Nat) : Cut2 :=
  dispC t 1013 ([(.rbx, .var 70), (.r14, .var 81), (.r15, .var 71)] ++ kD) dW
    (ex := [(82, 17)]) (exA := [(.bin .add .W64 (.var 70) (.var 81), o0 + 1, -24)])

/-- A parked, started worker: its thread (89), its parker word (`o0 + 1`, 83). -/
def c1021 (t : Nat) : Cut2 :=
  dispC t 1021 ([(.rbx, .var 70), (.r14, .var 81), (.r15, .var 71), (.rsi, .var 89)] ++ kD) dW
    (ex := [(83, 4)]) (exA := [(.var 89, o0 + 1, -40)]) (ret := 1032)

/-- After the futex wake. -/
def c1032 (t : Nat) : Cut2 := dispC t 1032 ([(.rbx, .var 70), (.r14, .var 81), (.r15, .var 71)] ++ kD) dW

/-- `.LBB384_98`: `drain` of the pool's jobs (its call at 786). -/
def c782 (t : Nat) : Cut2 := dispC t 782 kD dW (ret := 787)

/-- After `drain`. -/
def c787 (t : Nat) : Cut2 := dispC t 787 ((.r14, .var 69) :: kD) dW

/-- The pending count's loop (`.LBB384_100`): RAX its last value (108). -/
def c790 (t : Nat) : Cut2 :=
  dispC t 790 ([(.rax, .var 108), (.rdx, two63), (.r14, .var 69)] ++ kD) dW (ret := 1094)

/-- The wait for the workers (`.LBB384_102`): RAX the claims (86). -/
def c801 (t : Nat) : Cut2 := dispC t 801 ([(.rax, .var 86), (.r14, .var 69)] ++ kD) dW (ret := 1094)

/-- After a futex wake of the dispatch lock: the panic payload (109, 110). -/
def c1094 (t : Nat) : Cut2 :=
  dispC t 1094 ([(.rbx, .var 109), (.r14, .var 44), (.r15, .var 110)] ++ kD) dW

/-- `.LBB384_113`: the dispatch done. -/
def c853 (t : Nat) : Cut2 := dispC t 853 ((.r14, .var 44) :: kD) []

/-! ## The cuts -/

/-- Tree `t`'s cuts. -/
def cuts (t : Nat) : List Cut2 :=
  [c339, c357, c375, c389, c453, c460, c468, c487, c494, c505, c528, c548, c573, c574, c582, c641, c603, c670, c678,
    c737, c861, c867, c873, c992, c616, c618, c1117, c1130, c1132, c1183, c1196, c1206, c297, c704, c748, c723,
    c1013, c1021, c1032, c782, c787, c790, c801, c1094, c853].map (· t)

/-- The calls of stop entries the walks reach (the panics, `handle_error`, `resume_unwind`): each a
stop of its own, its return address not its cut's: `BL`'s of `panicSites` (`panic_leaf`). -/
def stopSites : List Nat := [8676, 8684, 8704, 8712, 8722, 8778, 8857, 8862, 8869, 8911, 8916, 8943]

/-- The calls a cut's facts make infeasible, each a stop: the `free`s of a header written empty (509,
554, 588, 1000, 1191), the `OnceLock` setups (1035, 1039), the futex's slow paths (1045, 1062) and the
panic count's (1052, 1068, 1100, 1109). -/
def infeasible : List Nat := [509, 554, 588, 1000, 1035, 1039, 1045, 1052, 1062, 1068, 1100, 1109, 1191]

/-- `BL`'s walks' stops: its cuts, the heads, `R`'s `rt` (1207), the refuted 403 and 536, the
infeasible calls and the calls of stop entries. -/
def stops : List Nat := (cuts 0).map (·.i) ++ [310, 1207, 403, 536] ++ infeasible ++ stopSites

end

end ProverAsm.Bus.X64.Products.BL
