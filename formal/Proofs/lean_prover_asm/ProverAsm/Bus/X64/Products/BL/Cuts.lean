module

public import ProverAsm.Bus.X64.Products.E.Cuts

/-!
# `gkr::prove_products_with`'s cuts: `BL`, the three inlined `build_layers`

From `bl` (`.LBB384_35`, directive 310, `E`'s exit) the loop over the three trees `t` (ghost 41,
`96 t` ghost 42, the tree's `Leaves` region 10 at `96 t` in region 1). Per tree, `build_layers`
(`gkr.rs:132`) inlined:

- the stash of the `Leaves`' words (`c339`, after `malloc` of `layers`' `24 (D + 1)` bytes, ghost
  44); the fill of the `D` empty headers: three groups of sixteen (`c357`, `c375`, `c389`, each
  384 bytes, region 11), four a turn (`c460`, `c468`), one a turn (`c487`), the last (`c494`);
- `layers[0]` the values (`c505`), `layers[2]` the fours (`c548`, `D ≥ 2`), `layers[4]` the
  sixteens (`c582`, `D ≥ 4`), the others freed (`c528`, `c574`);
- the levels' loop (`c641`, level ghost 58, `layers[level]` region 11): `next`'s `malloc` (`c670`,
  ghost 60), `next_level` (`c678`): serially `products_into` (`c737`), else `for_each_chunks_mut`
  inlined (`c704`): inline (`c723`) or published on the pool, the wake loop (`c1013`, `c1021`,
  `c1032`), `drain` (`c787`), the wait (`c790`, `c801`), the locks' release (`c1094`), joined at
  `c853`; the tail's product (`c861`, `c867`, `c873` by the tail's length); `layers[level + 2]`
  (`c992`);
- the binary root (`c603`): one value copied (`c616`) or two multiplied (`c1117`, `c1130`), to
  `layers[D]` (`c1183`); the `ones` freed (`c1196`, `c1206`); the layers' `Vec` stored at
  `672 + 24 t` (`c297`, `.LBB384_34`), then `bl` or, at `t = 3`, `R`'s `rt` (1207).

The walks also end at calls that a cut's facts make infeasible (the `free`s of a header just
written empty, the `OnceLock` setups, the futex's slow paths, the panics) and at directives 403
(a fourth group of sixteen, `D ≥ 64`) and 536 (a capacity of `2^64 - 1`), which the same facts
refute.

A cut's words and registers hold no load (`tsub`): the `Leaves`' words are ghosts 90 to 101
(`l10`).

The constants and statics are `cut2`'s last fourteen regions (`Products.consts`, `kr`).

Ghosts (`BL` owns 44 to 119): 44 `layers`' block; 47 a group's base; 48, 49 and 50, 51 the fill
loops' header and count; 52 `layers[D]`; 58 the level; 59 `layers[level]`; 60 `next`; 61, 62
`current`'s pointer and length; 63, 64 `layers[2]`, `layers[4]`; 65 `IN_TASK`, 69 the pool; 70, 71 the
workers and their count; 81 to 83 the wake loop's offset, worker and parker; 84 the tail's flag;
85 `next`'s length; 88 the fill's first header; 89 a worker's thread; 75 to 80 the tail's and the
root's regions and the root's length; 102 to 107 the root's two values; 108 to 110 and 86 the wait's
counts; 111 to 119 the layers' `Vec`s at 672 to 736 (`vecsW`).
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.E

@[expose] public section

/-- The tree's `Leaves`' word at `o`: ghost `90 + o / 8`. -/
def l10 (o : Nat) : Sym := .var (90 + o / 8)
def wLv : List Write :=
  [⟨8, 352, 8, .bin .add .W64 (.lit 96) (.var 42)⟩, ⟨8, 224, 8, l10 0⟩, ⟨8, 96, 8, l10 8⟩, ⟨8, 160, 8, l10 24⟩,
   ⟨8, 40, 8, l10 32⟩, ⟨8, 48, 8, l10 56⟩, ⟨8, 56, 8, l10 64⟩, ⟨8, 512, 8, l10 72⟩, ⟨8, 296, 8, .var 42⟩,
   ⟨8, 80, 8, l10 80⟩]
/-- The stashed words the levels' loop keeps: the next tree's offset, the `ones`' capacity, the
tree's offset, the `ones`' pointer. -/
def wLvK : List Write := [⟨8, 352, 8, .bin .add .W64 (.lit 96) (.var 42)⟩, ⟨8, 512, 8, l10 72⟩, ⟨8, 296, 8, .var 42⟩,
   ⟨8, 80, 8, l10 80⟩]
/-- The three trees' layers' `Vec`s at `672 + 24 t` (`E`'s clones' `Vec`s before): ghosts 111 to 119. -/
def vecsW : List Write := (List.range 9).map fun k => ⟨8, 672 + 8 * k, 8, .var (111 + k)⟩
/-- The constants' contents (`.LCPI384_0` to `_8`, `oneLabel`, `.Lanon.fa7b….153`) as words, from
region `r0`: cut-local until `cut2` holds them. -/
def constWBL (r0 : Nat) : List Write :=
  ((ProverAsm.Statement.Bus.productsRodata.take 11).mapIdx fun j t =>
    (List.range (t.2.length / 8)).map fun k =>
      (⟨r0 + j, 8 * k, 8, .lit (((t.2.drop (8 * k)).take 8).foldr (fun b a => b.toNat + 256 * a) 0)⟩ : Write)).flatten

/-- Constant `j`'s region in a cut of `BL` whose own regions from 11 are `rs`. -/
def kr (rs : List (Nat × Nat)) (j : Nat) : Nat := 11 + rs.length + j

/-- A cut of `BL`: `bl`'s regions and words, the tree's `Leaves` (region 10), the layers' `Vec`s, the
stashed fields `lv`, the regions `rs` from 11, then the constants (`kr rs`). -/
def cB (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) (ro born : List Nat := [])
    (vr : List (RegMm × List Sym) := []) (bd : List (Sym × Nat) := []) (lv : List Write := wLv) : Cut2 :=
  let c := cut2 i regs (wB ++ vecsW ++ lv ++ words ++ constWBL (kr rs 0)) ((43, 96) :: rs)
    ((.bin .add .W64 (.ptr 1 0) (.var 42), 10, 0) :: al) (10 :: ro) born
  { c with vregs := vr, bounds := c.bounds ++ bd }
def bw : List Write := [⟨8, 464, 8, .var 44⟩]
/-- After `malloc` of `layers` (44): the `Leaves`' words stashed. -/
def c339 : Cut2 :=
  cB 339 [(.rax, .var 44), (.rbx, .lit 576460752303423488), (.r13, l10 48), (.r14, l10 40), (.r15, l10 16)] []
def kp : List (Reg64 × Sym) := [(.rbx, .lit 576460752303423488), (.r13, l10 48), (.r14, l10 40), (.r15, l10 16)]
def v01 : List (RegMm × List Sym) := [(.mm0, [.lit 0, .lit 0, .lit 8, .lit 0]), (.mm1, [.lit 8, .lit 0, .lit 0, .lit 8])]
def d112 : Sym := .bin .and .W32 (.un .trunc .W32 (.var 26)) (.lit 112)
/-- `.LBB384_41`: the first 16 layers' headers, the block's first 384 bytes (region 11). -/
def c357 : Cut2 := cB 357 ((.rax, .var 26) :: kp) bw (rs := [(44, 384)]) (al := [(.var 44, 11, 0)]) (born := [11])
  (vr := v01)
def v2 : List (RegMm × List Sym) := v01 ++ [(.mm2, [.lit 0, .lit 8])]
/-- The next groups of 16 headers (`.LBB384_41`'s second and third blocks of stores). -/
def g41b (i : Nat) (o : Int) : Cut2 :=
  cB i ((.rax, .var 26) :: (.rcx, d112) :: (.rdx, .var 44) :: kp) bw (rs := [(47, 384)]) (al := [(.var 44, 11, o)])
    (born := [11]) (vr := v2)
def c375 : Cut2 := g41b 375 (-384)
def c389 : Cut2 := g41b 389 (-768)
/-- `.LBB384_46`: past the groups of 16. -/
def c453 : Cut2 := cB 453 ((.rax, .var 26) :: (.rcx, d112) :: kp) bw (vr := v01)
/-- `.LBB384_48`: the four-header loop's setup from header RCX (88). -/
def c460 : Cut2 := cB 460 ((.rcx, .var 88) :: kp) bw (vr := v01)
/-- `.LBB384_49`'s body: four headers a turn at RCX (region 11, ghost 48), RAX the count (49). -/
def c468 : Cut2 := cB 468 ((.rcx, .ptr 11 0) :: (.rax, .var 49) :: kp) bw (rs := [(48, 96)]) (born := [11])
  (vr := v01 ++ [(.mm2, [.lit 0, .lit 8, .lit 0, .lit 0])])
/-- `.LBB384_52`'s body: a header a turn at RAX - 16 (region 11, ghost 50), RCX the count (51). -/
def c487 : Cut2 := cB 487 ((.rax, .ptr 11 16) :: (.rcx, .var 51) :: kp) bw (rs := [(50, 24)]) (born := [11])
/-- `.LBB384_53`: the headers but the last written. -/
def w576 : Sym := .bin .add .W64 (.var 26) (.bin .mul .W64 (.var 26) (.lit 2))
def c494 : Cut2 := cB 494 kp bw (rs := [(52, 24)]) (al := [(.bin .add .W64 (.var 44) (.bin .mul .W64 w576 (.lit 8)), 11, 0)])
def d1 : Sym := .bin .add .W64 (.var 26) (.lit 1)
def lw : List Write := [⟨8, 1472, 8, d1⟩, ⟨8, 1480, 8, .var 44⟩, ⟨8, 1488, 8, d1⟩]
/-- `layers` built, its first header (region 11) to take the values. -/
def c505 : Cut2 := cB 505 [(.rbx, .lit 576460752303423488), (.r12, l10 48), (.r13, .ptr 11 0), (.r14, l10 40), (.r15, l10 16)]
  (bw ++ lw) (rs := [(44, 24)]) (al := [(.var 44, 11, 0)])
def two59 : Sym := .lit 576460752303423488
def two63 : Sym := .lit 9223372036854775808
def bwl : List Write := bw ++ lw
/-- After `free` of the fours (`D < 2`). -/
def c528 : Cut2 := cB 528 [(.rbx, two59), (.r12, l10 48), (.r13, .var 44), (.r14, l10 40), (.r15, two59)] bwl
/-- `.LBB384_63` (`D ≥ 2`): `layers[2]` (region 11) to take the fours. -/
def c548 : Cut2 := cB 548 [(.rax, .var 26), (.rcx, l10 24), (.r12, l10 48), (.r13, .var 44), (.r14, l10 40), (.r15, two59)] bwl
  (rs := [(63, 24)]) (al := [(.var 44, 11, -48)])
/-- After `free` of the sixteens (`D < 4`): R14 the level (58). -/
def c574 : Cut2 := cB 574 [(.rbx, two63), (.r13, .var 44), (.r14, .var 58), (.r15, two59)] bwl (lv := wLvK)
/-- `.LBB384_70` (`D ≥ 4`): `layers[4]` (region 11) to take the sixteens. -/
def c582 : Cut2 := cB 582 [(.rax, .var 26), (.r12, l10 48), (.r13, .var 44), (.r15, two59)] bwl
  (rs := [(64, 24)]) (al := [(.var 44, 11, -96)])
def lvW : List Write := [⟨8, 224, 8, .bin .add .W64 (.var 58) (.lit 2)⟩]
def x3 (x : Sym) : Sym := .bin .add .W64 x (.bin .mul .W64 x (.lit 2))
def lvA : Sym × Nat × Int := (.bin .add .W64 (.var 44) (.bin .mul .W64 (x3 (.var 58)) (.lit 8)), 11, 0)
/-- `.LBB384_79`, the levels' loop: `layers[level]` (region 11, ghost 59). -/
def c641 : Cut2 := cB 641 [(.rax, .var 26), (.rbx, two63), (.r14, .var 58), (.r15, two59)] (bwl ++ lvW)
  (rs := [(59, 24)]) (al := [lvA]) (lv := wLvK)
/-- `.LBB384_74`: the binary root, or the levels done. -/
def c603 : Cut2 := cB 603 [(.rax, .var 26), (.rbx, two63), (.r14, .var 58), (.r15, two59)] (bwl ++ lvW)
  (rs := [(59, 24)]) (al := [lvA]) (lv := wLvK)
def nL : Sym := .var 62
def fullS : Sym := .bin .shr .W64 nL (.lit 2)
def remS : Sym := .bin .and .W64 nL (.lit 3)
/-- Whether the level has a tail: ghost 84 (the code's `setne`). -/
def neS : Sym := .var 84
def mask : Sym := .lit 576460752303423484
def capS : Sym := .bin .and .W64 (.bin .add .W64 (.lit 3) (.bin .add .W64 fullS neS)) mask
/-- A level's words: `current`'s pointer (61), its rows' remainder and full rows, the mask, `next`'s
capacity. -/
def nxW : List Write := [⟨8, 40, 8, .var 61⟩, ⟨8, 56, 8, remS⟩, ⟨8, 48, 8, fullS⟩, ⟨8, 1440, 8, mask⟩, ⟨8, 96, 8, capS⟩]
def lvB : List Write := bwl ++ lvW ++ nxW
/-- After `malloc` of `next` (60). -/
def c670 : Cut2 := cB 670 [(.rax, .var 60), (.r12, neS), (.r13, nL), (.r14, .var 44)] lvB (lv := wLvK)
/-- `.LBB384_83`: `next` at 160. -/
def c678 : Cut2 := cB 678 [(.r12, neS), (.r13, nL), (.r14, .var 44)] (lvB ++ [⟨8, 160, 8, .var 60⟩]) (lv := wLvK)
/-- `next`'s length: `⌈n / 4⌉`, at most its capacity. -/
def nxS : Sym := .var 85
def lvN : List Write := lvB ++ [⟨8, 160, 8, .var 60⟩]
/-- After `products_into`. -/
def c737 : Cut2 := cB 737 [(.rbx, fullS), (.r12, nxS), (.r13, nL), (.r14, .var 44), (.r15, .var 61)] lvN (lv := wLvK)
def tailA : Sym := .bin .add .W64 (.var 61) (.bin .mul .W64 (x3 (.bin .and .W64 nL mask)) (.lit 8))
def outA : Sym := .bin .add .W64 (.var 60) (.bin .mul .W64 (x3 fullS) (.lit 8))
/-- The tail's cuts: its first `sz / 24` values (region 11), `next[full]` (region 12, born). -/
def tailC (i sz : Nat) (regs : List (Reg64 × Sym)) : Cut2 :=
  cB i regs lvN (lv := wLvK) (rs := [(75, sz), (76, 24)]) (al := [(tailA, 11, 0), (outA, 12, 0)])
    (ro := [11]) (born := [12])
def tR : List (Reg64 × Sym) := [(.rbx, fullS), (.r12, nxS), (.r14, .var 44), (.r15, .var 61)]
def c861 : Cut2 := tailC 861 24 ((.r10, remS) :: (.r13, nL) :: tR)
def andM : Sym := .bin .and .W64 nL mask
def c867 : Cut2 := tailC 867 48 ((.rax, x3 andM) :: (.r10, remS) :: tR)
def c873 : Cut2 := tailC 873 72 ((.rax, x3 andM) :: (.rdi, tailA) :: (.r10, remS) :: tR)
/-- `.LBB384_120`: `layers[level + 2]` (region 11, ghost 79) to take `next`. -/
def c992 : Cut2 := cB 992 [(.r12, nxS), (.r14, .var 44)] lvN (lv := wLvK) (rs := [(79, 24)])
  (al := [(.bin .add .W64 (.var 44) (.bin .mul .W64 (x3 (.bin .add .W64 (.var 58) (.lit 2))) (.lit 8)), 11, 0)])
/-- The root's single value (region 12, ghost 78) and its copy (region 11, ghost 77, born) after `malloc`. -/
def c616 : Cut2 := cB 616 [(.rax, .var 77), (.r12, two59), (.r14, .ptr 12 0)] (bwl ++ lvW) (lv := wLvK)
  (rs := [(77, 24), (78, 24)]) (al := [(.var 77, 11, 0)]) (ro := [12]) (born := [11])
/-- `.LBB384_140`: the root's two values (region 11, ghost 78). -/
def c1117 : Cut2 := cB 1117 [(.rax, .var 80), (.r14, .ptr 11 0), (.r15, two59)] (bwl ++ lvW) (lv := wLvK)
  (rs := [(78, 48)]) (ro := [11])
/-- After `malloc` of the root (region 11, ghost 77, born), the two values (region 12) stashed. -/
def c1130 : Cut2 := cB 1130 [(.rax, .var 77), (.r12, two59), (.r14, .var 107), (.r15, .var 104)]
  (bwl ++ lvW ++ [⟨8, 224, 8, .var 102⟩, ⟨8, 232, 8, .var 103⟩, ⟨8, 160, 8, .var 105⟩, ⟨8, 168, 8, .var 106⟩])
  (lv := wLvK) (rs := [(77, 24), (78, 48)]) (al := [(.var 77, 11, 0)]) (ro := [12]) (born := [11])
/-- `.LBB384_143`: the root (77) to `layers[D]` (region 11). -/
def c1183 : Cut2 := cB 1183 [(.rbx, .var 77), (.r12, two59)] bwl (lv := wLvK) (rs := [(52, 24)])
  (al := [(.bin .add .W64 (.var 44) (.bin .mul .W64 w576 (.lit 8)), 11, 0)])
/-- `.LBB384_146`: the tree's layers built. -/
def c1196 : Cut2 := cB 1196 [(.r15, two59)] bwl (lv := wLvK)
def hW : List Write := [⟨8, 1808, 8, d1⟩, ⟨8, 1816, 8, .var 44⟩, ⟨8, 1824, 8, d1⟩]
/-- After `free` of the `ones`. -/
def c1206 : Cut2 := cB 1206 [(.r15, two59)] (bwl ++ hW) (lv := wLvK)
/-- `.LBB384_34`: the tree's layers' `Vec` (1808) to store. -/
def c297 : Cut2 := cB 297 [(.r15, two59)] (bwl ++ hW) (lv := wLvK) (bd := [(x3 (.var 41), 7)])
def inT : Sym := .bin .add .W64 (.var 40) (.label dtp)
/-- The closure's environment: `992 → 2336`, `2336 → 2944`, `2344 → 1808` (the chunks' view: `next`, 512,
the full rows), `2944 → 1728` (`current`'s pointer and length). -/
def envW : List Write :=
  [⟨8, 992, 8, .ptr 8 2336⟩, ⟨8, 2344, 8, .ptr 8 1808⟩, ⟨8, 2336, 8, .ptr 8 2944⟩, ⟨8, 1824, 8, fullS⟩,
    ⟨8, 1816, 8, .lit 512⟩, ⟨8, 1808, 8, .var 60⟩, ⟨8, 2944, 8, .ptr 8 1728⟩, ⟨8, 1736, 8, nL⟩, ⟨8, 1728, 8, .var 61⟩]
/-- The dispatch's regions: `IN_TASK` (11, ghost 65), the pool (12, ghost 69, `POOL`'s word), a
worker's bytes `ex` (13); `POOL`'s static is constant 12. -/
def dispC (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write) (ex : List (Nat × Nat) := [])
    (exA : List (Sym × Nat × Int) := []) : Cut2 :=
  let rs := [(65, 1), (69, 640)] ++ ex
  cB i regs (lvN ++ envW ++ ws ++ [⟨kr rs 12, 0, 8, .var 69⟩]) (lv := wLvK) (rs := rs)
    (al := [(inT, 11, 0), (.var 69, 12, 0)] ++ exA)
def c704 : Cut2 := dispC 704 [(.rax, inT), (.r12, nxS), (.r13, nL), (.r14, .var 44)] []
/-- The pool's workers (70) and their count (71). -/
def poolW : List Write := [⟨12, 576, 8, .var 70⟩, ⟨12, 584, 8, .var 71⟩]
def inSet : List Write := [⟨11, 0, 1, .lit 1⟩]
/-- The wake loop's end: `24 (count - 1)`. -/
def wEnd : Sym := .bin .add .W64 (.lit 18446744073709551592) (x3 (.bin .shl .W64 (.var 71) (.lit 3)))
def dW : List Write := [⟨8, 336, 8, .var 69⟩, ⟨8, 384, 8, .bin .add .W64 (.var 69) (.lit 536)⟩, ⟨8, 304, 4, .lit 0⟩]
def kD : List (Reg64 × Sym) := [(.r12, nxS), (.r13, nL)]
/-- The wake loop's head (`.LBB384_124`): worker `R14 / 24 + 1` (region 13, ghost 82). -/
def c1013 : Cut2 := dispC 1013 ([(.rbx, .var 70), (.r14, .var 81), (.r15, wEnd)] ++ kD) (inSet ++ poolW ++ dW)
  [(82, 17)] [(.bin .add .W64 (.var 70) (.var 81), 13, -24)]
/-- A parked, started worker: its thread (89), its parker word (region 13, ghost 83). -/
def c1021 : Cut2 := dispC 1021 ([(.rbx, .var 70), (.r14, .var 81), (.r15, wEnd), (.rsi, .var 89)] ++ kD)
  (inSet ++ poolW ++ dW) [(83, 4)] [(.var 89, 13, -40)]
/-- After the futex wake. -/
def c1032 : Cut2 := dispC 1032 ([(.rbx, .var 70), (.r14, .var 81), (.r15, wEnd)] ++ kD) (inSet ++ poolW ++ dW)
/-- After `drain`. -/
def c787 : Cut2 := dispC 787 ([(.r14, .var 69)] ++ kD) (inSet ++ dW)
/-- After the inline `for_each`. -/
def c723 : Cut2 := dispC 723 ([(.r14, .var 44)] ++ kD) inSet
/-- The pending count's loop (`.LBB384_100`): RAX its last value (108). -/
def c790 : Cut2 := dispC 790 ([(.rax, .var 108), (.rdx, two63), (.r14, .var 69)] ++ kD) (inSet ++ dW)
/-- The wait for the workers (`.LBB384_102`): RAX the claims (86). -/
def c801 : Cut2 := dispC 801 ([(.rax, .var 86), (.r14, .var 69)] ++ kD) (inSet ++ dW)
/-- After a futex wake of the dispatch lock. -/
def c1094 : Cut2 := dispC 1094 ([(.rbx, .var 109), (.r14, .var 44), (.r15, .var 110)] ++ kD) (inSet ++ dW)
/-- `.LBB384_113`: the dispatch done. -/
def c853 : Cut2 := dispC 853 ([(.r14, .var 44)] ++ kD) inSet

/-- `BL`'s cuts. -/
def cuts : List Cut2 :=
  [c339, c357, c375, c389, c453, c460, c468, c487, c494, c505, c528, c548, c574, c582, c641, c603, c670, c678,
    c737, c861, c867, c873, c992, c616, c1117, c1130, c1183, c1196, c1206, c297, c704, c723, c1013, c1021, c1032,
    c787, c790, c801, c1094, c853]

/-- `BL`'s walks' stops: its cuts, `bl`, `R`'s `rt` (1207) and the refuted 403 and 536. -/
def stops : List Nat := cuts.map (·.i) ++ [310, 1207, 403, 536]

end

end ProverAsm.Bus.X64.Products.BL
