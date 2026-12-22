module

public import ProverAsm.Commit.X64.RunLayers.Oct.Cuts
public import ProverAsm.Commit.X64.RunLayers.Affine
public meta import ProverAsm.Commit.X64.RunLayers.Oct.Cuts

/-!
# The radix-8 closure: the cuts of a group's last lanes

From the tail's head `c367`, lane `c` next with `r = n - c < 8` lanes left, the code takes sixteen
half-rows of four lanes, row `j`'s half `h` its lanes `c + 4h …` (half-row `2j + h`): each loaded
whole (`vmovdqu`) when it has four lanes, else copied by `memcpy` into the frame's zeroed buffer at
`32(%rsp)` (region offset `40`) and loaded from there, else zero. With `r < 4` every first half goes
through `memcpy` and every second half is zero; with `r = 4` the first halves are loaded whole and
the second are zero; with `r > 4` the first halves are loaded whole and the second go through
`memcpy`. It then runs the radix-8 schedule on them and stores the half-rows back the same way.

The tail's ghosts: `r` (`110`, at `320(%rsp)`; in RBX without a source), `8 min(r, 4)` (`111`,
`288(%rsp)`, until half-row `14` takes the slot), `r - 4` cut at zero (`113`, `224(%rsp)`),
`8 min(r - 4, 4)` (`114`, `352(%rsp)`), `c + 4 + min(r - 4, 4)` (`115`, `256(%rsp)`), and with a source
`c + min(r, 4)` (`116`, `576(%rsp)`); `c + 4` sits at `664(%rsp)`. The half-rows' words: `gh 200 m j h t`
(`RunLayers/Lanes`), as in the inner loop.

The cuts:
- `cW s`: `r ≥ 4`, before the first whole load; the rows' first halves at lane `c` (the block's,
  regions `14` to `21`, and with a source the source's, `22` to `29`) are regions;
- `cL s k`: after the `memcpy` of half-row `k`, half-rows `0 … k - 1` in their frame slots;
- `c1982 s` (and `c2937 s`, after half-row `15`'s `memcpy`): the schedule's inputs;
- `c2102` … `c2454`: the schedule where the paths over the twiddles' tests merge, each half-row
  `(m, j, h)` in a YMM register or a frame slot as in the inner loop (`laneVR`, `laneW`), read off
  the walks' leaves; `c2454` holds every row's output.

Each walk's cut list is `cutsFor`: the tail's cuts and the `memcpy` calls but the walk's own, so
that the other calls' leaves, which only other lane counts reach, end at a cut.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

/-- `c + 4`. -/
def a4 : Sym := .bin .add .W64 (.var 76) (.lit 4)

/-- `r = n - c`, `min(r, 4)`, `r - 4` cut at zero, `min(r - 4, 4)`, as the code computes them. -/
def rS : Sym := .bin .sub .W64 nnS (.var 76)
def minR : Sym := .ite (.cmp .ult .W64 rS (.lit 4)) rS (.lit 4)
def r4S : Sym := .ite (.not (.cmp .ult .W64 nnS a4)) (.bin .sub .W64 nnS a4) (.lit 0)
def minR4 : Sym := .ite (.cmp .ult .W64 r4S (.lit 4)) r4S (.lit 4)

/-- The tail's frame words, with a source (`s`) or without. -/
def tailG (s : Bool) : List Write :=
  [⟨4, 328, 8, .var 110⟩, ⟨4, 296, 8, .var 111⟩, ⟨4, 672, 8, a4⟩, ⟨4, 232, 8, .var 113⟩,
    ⟨4, 360, 8, .var 114⟩, ⟨4, 264, 8, .var 115⟩] ++ if s then [⟨4, 584, 8, .var 116⟩] else []

/-- The frame words with `k` half-rows loaded: `288(%rsp)` holds half-row `14` from `k = 15` on,
and the schedule (`k = 16`) takes `576(%rsp)`. -/
def tailW (s : Bool) (k : Nat) : List Write :=
  lnW s ++ (tailG s).filter fun w =>
    !(decide (15 ≤ k) && w.off == 296 || decide (16 ≤ k) && w.off == 584)

/-- The frame slots of the half-rows as loaded; half-row `15` stays in YMM0. -/
def hslot : List Nat := [704, 64, 96, 192, 672, 608, 384, 512, 992, 928, 960, 768, 1088, 736, 288]

/-- Half-rows `0 … k - 1`, as loaded, in their slots. -/
def halfF (k : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range k).map fun m => (hslot.getD m 0, 0, m / 2, m % 2)

/-- The rows' first halves at lane `c`: the block's (regions `14` to `21`), the source's (`22` to
`29`). -/
def blkH : List (Nat × Nat) := (List.range 8).map fun j => (94 + j, 32)
def srcH : List (Nat × Nat) := (List.range 8).map fun j => (102 + j, 32)
def srcAlT : List (Sym × Nat × Int) :=
  [(a8 59, 22, 0)] ++ (List.range 7).map fun j => (a8 (79 + j), 23 + j, 0)

def tlX (s : Bool) : List (Nat × Nat) := blkH ++ if s then srcH else []
def tlAl (s : Bool) : List (Sym × Nat × Int) := blkAl ++ if s then srcAlT else []

def roL : List Nat := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13]
def tlRo (s : Bool) : List Nat := roL ++ if s then (List.range 8).map (22 + ·) else []

def frD : List (Nat × Nat × Nat) := [(0, 0, 48), (4, 0, 1384)]
def halfD : List (Nat × Nat × Nat) := frD ++ (List.range 8).map fun j => (14 + j, 0, 32)

/-- The registers `memcpy` keeps: RBX the source's row `0`, or `r` without a source. -/
def regsT (s : Bool) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.rbx, if s then .var 59 else .var 110), (.r12, .var 65),
    (.r14, nnS), (.r15, .var 30), (.r13, .var 76)]

/-- The registers between the `memcpy` calls: also the twiddles. -/
def regsL (s : Bool) : List (Reg64 × Sym) :=
  regsT s ++ [(.r8, .var 51), (.r9, .var 50), (.r10, .var 31), (.r11, .var 32)]

/-- The directive after the `memcpy` of half-row `k`. -/
def retL (s : Bool) (k : Nat) : Nat :=
  (if s then [1009, 1078, 1107, 1141, 1172, 1208, 1241, 1277, 1310, 1348, 1383, 1421, 1456, 1494,
      1529, 2927]
    else [1040, 1568, 1585, 1625, 1644, 1679, 1704, 1746, 1767, 1804, 1829, 1864, 1891, 1928, 1955,
      2927]).getD k 0

/-- **Before the first whole load** (`r ≥ 4`). -/
def cW (s : Bool) : Cut2 where
  i := if s then 406 else 998
  rs := rs14 ++ tlX s
  regs := regsL s ++ [(.rsi, .var 116)]
  words := tailW s 0
  bounds := bnds
  aliases := cellAl ++ tlAl s
  dirty := halfD
  labels := labR
  born := (List.range 8).map (14 + ·)
  ro := tlRo s
  ret := retL s 1

/-- **After the `memcpy` of half-row `k`**: `k` even with `r < 4`, odd with `r > 4`. -/
def cL (s : Bool) (k : Nat) : Cut2 where
  i := retL s k
  rs := if k % 2 = 1 then rs14 ++ tlX s else rs14
  regs := regsT s
  words := tailW s k ++ laneW (halfF k)
  bounds := bnds
  aliases := if k % 2 = 1 then cellAl ++ tlAl s else cellAl
  dirty := if k % 2 = 1 then halfD else frD
  labels := labR
  born := if k % 2 = 1 then (List.range 8).map (14 + ·) else []
  ro := if k % 2 = 1 then tlRo s else roL
  ret := if k + 2 < 16 then retL s (k + 2) else 0

/-- The schedule's inputs in YMM registers: half-rows `1`, `2`, `3`, `6`, `7`, `15`. -/
def yIn : List (Nat × Nat × Nat × Nat) :=
  [(10, 0, 0, 1), (7, 0, 1, 0), (6, 0, 1, 1), (12, 0, 3, 0), (13, 0, 3, 1), (0, 0, 7, 1)]

/-- **A cut of the schedule** at `i`: its YMM registers `Y`, its frame slots `F`. -/
def tlCut (i : Nat) (s : Bool) (Y F : List (Nat × Nat × Nat × Nat)) : Cut2 where
  i := i
  rs := rs14
  regs := regsL s
  vregs := laneVR Y
  words := tailW s 16 ++ laneW F
  bounds := bnds
  aliases := cellAl
  dirty := frD
  labels := labR
  ro := roL

/-- **The schedule's inputs**: every half-row loaded; at `1982`, or at `2937` after the `memcpy` of
half-row `15`, which then tests `t0` itself. -/
def c1982 (s : Bool) : Cut2 := tlCut 1982 s yIn (halfF 15)
def c2937 (s : Bool) : Cut2 := tlCut 2937 s yIn (halfF 15)

/-- After the butterflies of `t0` (`c2102`), the bottoms not yet made. -/
def y2102 : List (Nat × Nat × Nat × Nat) :=
  [(0, 3, 7, 1), (6, 5, 1, 1), (7, 5, 1, 0), (10, 4, 0, 1), (12, 5, 3, 0), (13, 5, 3, 1)]
def f2102 : List (Nat × Nat × Nat × Nat) :=
  [(288, 3, 7, 0), (608, 4, 2, 1), (672, 4, 2, 0), (704, 4, 0, 0), (736, 2, 6, 1), (768, 1, 5, 1),
    (928, 0, 4, 1), (960, 1, 5, 0), (992, 0, 4, 0), (1088, 2, 6, 0)]

def c2102 (s : Bool) : Cut2 := tlCut 2102 s y2102 f2102

/-- After the butterflies of `a` (`c2183`): row `3`'s bottoms made, row `2`'s not. -/
def y2183 : List (Nat × Nat × Nat × Nat) :=
  [(0, 3, 7, 1), (1, 9, 3, 1), (4, 5, 3, 0), (5, 5, 3, 1), (8, 8, 0, 0), (9, 4, 2, 1), (11, 8, 0, 1),
    (12, 5, 3, 0), (13, 8, 1, 1), (14, 8, 1, 0), (15, 4, 2, 0)]
def f2183 : List (Nat × Nat × Nat × Nat) :=
  [(96, 9, 3, 1), (192, 9, 3, 0), (288, 3, 7, 0), (608, 4, 2, 1), (672, 4, 2, 0), (736, 2, 6, 1),
    (768, 1, 5, 1), (928, 0, 4, 1), (960, 1, 5, 0), (992, 0, 4, 0), (1088, 2, 6, 0)]

def c2183 (s : Bool) : Cut2 := tlCut 2183 s y2183 f2183

/-- After the tests of `a + d`, `c` and `c + e0` (twiddles `2` to `4`): `c2238` with `c + e0` zero,
its pair `(2, 3)` skipped; `c2360` with `c + e0` nonzero, before that pair's multiply. -/
def y2238 : List (Nat × Nat × Nat × Nat) :=
  [(0, 7, 4, 0), (1, 7, 4, 1), (2, 9, 1, 1), (4, 8, 5, 1), (5, 8, 7, 1), (6, 8, 7, 0), (7, 8, 5, 0),
    (8, 5, 0, 0), (9, 9, 0, 0), (11, 5, 0, 1), (12, 3, 6, 0), (13, 10, 2, 1), (14, 10, 2, 0)]
def y2360 : List (Nat × Nat × Nat × Nat) :=
  [(0, 7, 4, 0), (1, 7, 4, 1), (2, 9, 1, 1), (4, 8, 5, 1), (5, 8, 7, 1), (6, 8, 7, 0), (7, 8, 5, 0),
    (8, 5, 0, 0), (9, 9, 0, 0), (11, 5, 0, 1), (12, 3, 6, 0), (13, 5, 2, 1), (14, 5, 2, 0)]
def f2238 : List (Nat × Nat × Nat × Nat) :=
  [(64, 3, 6, 1), (96, 6, 3, 1), (192, 6, 3, 0), (288, 9, 1, 0), (384, 0, 3, 0), (512, 9, 0, 1),
    (576, 9, 1, 1), (608, 3, 2, 1), (672, 3, 2, 0), (704, 1, 0, 0), (736, 0, 6, 1), (768, 0, 5, 1),
    (928, 0, 4, 1), (960, 0, 5, 0), (992, 0, 4, 0), (1088, 0, 6, 0)]

def c2238 (s : Bool) : Cut2 := tlCut 2238 s y2238 f2238
def c2360 (s : Bool) : Cut2 := tlCut 2360 s y2360 f2238

/-- After the test of `c + e1` (twiddle `5`). -/
def y2411 : List (Nat × Nat × Nat × Nat) :=
  [(0, 7, 4, 0), (1, 7, 4, 1), (2, 11, 5, 1), (4, 8, 5, 1), (5, 8, 7, 1), (6, 8, 7, 0), (9, 9, 0, 0),
    (12, 3, 6, 0), (13, 10, 2, 1), (14, 10, 2, 0)]
def f2411 : List (Nat × Nat × Nat × Nat) :=
  [(64, 3, 6, 1), (96, 6, 3, 1), (192, 6, 3, 0), (288, 9, 1, 0), (384, 11, 4, 0), (512, 9, 0, 1),
    (576, 9, 1, 1), (608, 10, 3, 0), (672, 3, 2, 0), (704, 11, 5, 0), (736, 11, 4, 1),
    (768, 10, 3, 1), (928, 10, 2, 1), (960, 0, 5, 0), (992, 11, 5, 1), (1088, 0, 6, 0)]

def c2411 (s : Bool) : Cut2 := tlCut 2411 s y2411 f2411

/-- **The outputs** (`c2454`), after the test of `c + e0 + e1` (twiddle `6`): every row's after its
last butterfly, rows `0`, `1` after the ninth, `2`, `3` the tenth, `4`, `5` the eleventh, `6`, `7` the
twelfth. -/
def y2454 : List (Nat × Nat × Nat × Nat) :=
  [(0, 12, 7, 1), (5, 8, 7, 1), (6, 8, 7, 0), (7, 12, 6, 1), (8, 12, 6, 0), (9, 9, 0, 0),
    (12, 3, 6, 0), (13, 10, 2, 1), (14, 10, 2, 0)]
def f2454 : List (Nat × Nat × Nat × Nat) :=
  [(64, 3, 6, 1), (96, 6, 3, 1), (192, 6, 3, 0), (288, 9, 1, 0), (384, 11, 4, 0), (512, 9, 0, 1),
    (576, 9, 1, 1), (608, 10, 3, 0), (672, 12, 7, 0), (704, 11, 5, 0), (736, 11, 4, 1),
    (768, 10, 3, 1), (928, 10, 2, 1), (960, 0, 5, 0), (992, 11, 5, 1), (1088, 0, 6, 0)]

def c2454 (s : Bool) : Cut2 := tlCut 2454 s y2454 f2454

/-- **The edges from the tail's head**: its ghosts. -/
def σ367 : List (Nat × Sym) :=
  [(110, rS), (111, .bin .shl .W32 minR (.lit 3)), (113, r4S),
    (114, .un .trunc .W32 (.bin .mul .W64 minR4 (.lit 8))),
    (115, .bin .add .W64 (.lit 4) (.bin .add .W64 (.var 76) minR4)),
    (116, .bin .add .W64 minR (.var 76))]

/-- **Into the first whole load**: also the rows' first halves at lane `c`. -/
def σW (s : Bool) : List (Nat × Sym) :=
  σ367 ++ (List.range 8).map (fun j => (94 + j, a8 (60 + j))) ++
    if s then (102, a8 59) :: (List.range 7).map fun j => (103 + j, a8 (79 + j)) else []

/-- The `memcpy` calls of the loads, with a source or without, and of the stores. -/
def ldSites (s : Bool) : List Nat := (List.range 16).map fun k => retL s k - 1

def stSites : List Nat :=
  [2488, 2533, 2550, 2594, 2610, 2654, 2670, 2714, 2730, 2773, 2788, 2829, 2844, 2881, 2896, 280]

/-- The tail's cuts. -/
def tlCuts : List Nat :=
  cuts ++ [406, 998, 1982, 2937, 2102, 2183, 2238, 2360, 2411, 2454] ++
    (ldSites true ++ ldSites false ++ stSites).map (· + 1)

/-- **A walk's cut list**: the tail's cuts, and the `memcpy` calls but the walk's own, back at
`live`. -/
def cutsFor (live : Nat) : List Nat :=
  tlCuts ++ (ldSites true ++ ldSites false ++ stSites).filter (· + 1 != live)

/-- **The readings at the tail's head** with `r` lanes left: `n` is `c + r`, the source's row zero
without a source. -/
def tB (s : Bool) (r : Nat) : Nat → Option Aff
  | 47 => some (true, r) | 76 => some (true, 0) | 59 => if s then none else some (false, 0)
  | _ => none

/-- **The tail's readings**: also its ghosts. -/
def tA (s : Bool) (r : Nat) : Nat → Option Aff
  | 110 => some (false, r) | 111 => some (false, 8 * min r 4) | 113 => some (false, r - 4)
  | 114 => some (false, 8 * min (r - 4) 4) | 115 => some (true, 4 + min (r - 4) 4)
  | 116 => some (true, min r 4)
  | j => tB s r j

/-- The ghosts known nonzero: the source's row, with a source. -/
def nzOf (s : Bool) : List Nat := if s then [59] else []

/-- **A leaf no lane count `r ∈ R` reaches.** -/
def Dead (s : Bool) (R : List Nat) (cs : List (SBool × Bool)) : Bool :=
  R.all fun r => Refutes (tA s r) (nzOf s) cs

/-- **A leaf of the tail's head no lane count `r ∈ R` reaches.** -/
def Dead0 (s : Bool) (R : List Nat) (cs : List (SBool × Bool)) : Bool :=
  R.all fun r => Refutes (tB s r) (nzOf s) cs

end

end ProverAsm.Commit.X64.RunLayers.Oct
