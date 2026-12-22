module

public import ProverAsm.Commit.X64.RunLayers.Quad.Cuts
public import ProverAsm.Commit.X64.RunLayers.Affine
public import ProverAsm.Commit.X64.RunLayers.Lanes
public meta import ProverAsm.Commit.X64.RunLayers.Quad.Cuts

/-!
# The radix-4 closure: the cuts of a group's last lanes

From the tail's head `c229`, lane `c` next with `r = n - c < 8` lanes left, the code takes eight
half-rows of four lanes, row `j`'s half `h` its lanes `c + 4h …`: each loaded whole (`vmovdqu`) when
it has four lanes, else copied by `memcpy` into the frame's zeroed buffer at `32(%rsp)` (region
offset `40`) and loaded from there, else zero. It then runs the radix-4 schedule on them and stores
the half-rows back the same way. With `r < 4` every first half goes through `memcpy` and every
second half is zero; with `r = 4` the first halves are loaded whole and the second are zero; with
`r > 4` the first halves are loaded whole and the second go through `memcpy`.

The tail's ghosts: `r` (`75`, at `24(%rsp)`), `8 min(r, 4)` (`76`, `352(%rsp)`), `r - 4` cut at
zero (`77`, `80(%rsp)`), `8 min(r - 4, 4)` (`78`, `72(%rsp)`), `c + 4 + min(r - 4, 4)` (`79`,
`88(%rsp)`), `c + min(r, 4)` (`112`, `320(%rsp)`, with a source), and in the stores `r` (`113`, R12),
`min(r, 4)` (`114`, RBX). The half-rows' words: `tg m j h t` (`RunLayers/Lanes`' ghosts from `120`),
lane `t` of half `h` of row `j` after the schedule's first `m` butterflies.

The cuts:
- `c269 s` (`c476` without a source): `r ≥ 4`, before the first whole load; the rows' first halves
  at lane `c` (the source's or the block's) are regions `13` to `16`;
- `cL s k`: after the `memcpy` of half-row `k` (row `k / 2`, half `k % 2`), half-rows `0 … k - 1`
  in the frame's slots;
- `c1043`, `c1098`, `c1145`, `c1181 s big`: the schedule's three stages, the inputs, then the
  outputs (`big`: `r ≥ 4`, the block's first halves at lane `c` regions `13` to `16`);
- `cS s k`: after the `memcpy` of output half-row `k` to the block.

Each walk's cut list is `cutsFor`: the tail's cuts and the `memcpy` calls but the walk's own, so
that the other calls' leaves, which only other lane counts reach, end at a cut.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure3

set_option Elab.async false

@[expose] public section

/-- Lane `t` of half `h` of row `j` after `m` butterflies. -/
abbrev tg (m j h t : Nat) : Nat := gh 120 m j h t

/-- Its word. -/
abbrev tgS (m j h t : Nat) : Sym := .var (tg m j h t)

/-- A half-row's four words, `(m, j, h)`, in a vector register. -/
def tgV (e : Nat × Nat × Nat) : List Sym := (List.range 4).map (tgS e.1 e.2.1 e.2.2)

/-- A half-row's four words in the frame at region offset `o`. -/
def tgW (o : Nat) (e : Nat × Nat × Nat) : List Write :=
  (List.range 4).map fun t => ⟨4, o + 8 * t, 8, tgS e.1 e.2.1 e.2.2 t⟩

/-- `c + 4`. -/
def a4 : Sym := .bin .add .W64 (.var 58) (.lit 4)

/-- The tail's frame words. -/
def tailG : List Write :=
  [⟨4, 24, 8, .var 42⟩, ⟨4, 32, 8, .var 75⟩, ⟨4, 360, 8, .var 76⟩, ⟨4, 88, 8, .var 77⟩,
    ⟨4, 80, 8, .var 78⟩, ⟨4, 96, 8, .var 79⟩, ⟨4, 472, 8, a4⟩]

/-- The frame words with `k` half-rows loaded: `352(%rsp)` holds half-row `6` from `k = 7` on, and
`320(%rsp)` half-row `5` from `k = 6` on. -/
def tailW (s : Bool) (k : Nat) : List Write :=
  w306 s ++ tailG.filter (fun w => !(decide (7 ≤ k) && w.off == 360)) ++
    (if s && decide (k < 6) then [⟨4, 328, 8, .var 112⟩] else [])

/-- The frame slots (region offsets) of the half-rows as loaded. -/
def slotI : List Nat := [264, 392, 424, 520, 488, 328, 360]

/-- Half-rows `0 … k - 1`, as loaded, in their slots. -/
def halfW (k : Nat) : List Write :=
  (List.range k).flatMap fun m => tgW (slotI.getD m 0) (0, m / 2, m % 2)

/-- The registers `memcpy` keeps. -/
def regsT : List (Reg64 × Sym) :=
  [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.r12, .var 29), (.r14, nS), (.r15, .var 44),
    (.rbx, .var 46), (.r13, .var 58)]

/-- The registers between the `memcpy` calls. -/
def regsL : List (Reg64 × Sym) :=
  regsT ++ [(.r9, .var 30), (.r10, .var 31), (.r11, .var 42), (.rdi, .var 75)]

/-- The block's rows' first halves at lane `c`, regions `13` to `16`. -/
def blkRs : List (Nat × Nat) := rs13 ++ [(64, 32), (65, 32), (66, 32), (67, 32)]

def blkAl : List (Sym × Nat × Int) :=
  cellAl ++ [(a8 42, 13, 0), (a8 43, 14, 0), (a8 44, 15, 0), (a8 45, 16, 0)]

def roB : List Nat := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]

def frD : List (Nat × Nat × Nat) := [(0, 0, 48), (4, 0, 680)]

def blkD : List (Nat × Nat × Nat) := frD ++ [(13, 0, 32), (14, 0, 32), (15, 0, 32), (16, 0, 32)]

/-- With `r ≥ 4`: the block's rows' first halves at lane `c` (regions `13` to `16`), and with a
source the source's (`17` to `20`, read-only). -/
def ldRs (s : Bool) : List (Nat × Nat) :=
  blkRs ++ (if s then [(68, 32), (69, 32), (70, 32), (71, 32)] else [])

def ldAl (s : Bool) : List (Sym × Nat × Int) :=
  blkAl ++ (if s then [(a8 46, 17, 0), (a8 61, 18, 0), (a8 62, 19, 0), (a8 63, 20, 0)] else [])

def ldRo (s : Bool) : List Nat := roB ++ (if s then [17, 18, 19, 20] else [])

/-- The directive after the `memcpy` of half-row `k`. -/
def retL (s : Bool) : Nat → Nat
  | 0 => if s then 486 else 520 | 1 => if s then 561 else 822 | 2 => if s then 595 else 844
  | 3 => if s then 634 else 888 | 4 => if s then 670 else 911 | 5 => if s then 711 else 949
  | 6 => if s then 755 else 984 | _ => if s then 797 else 1025

/-- The directive after the `memcpy` of output half-row `k`. -/
def retS : Nat → Nat
  | 0 => 1213 | 1 => 1261 | 2 => 1281 | 3 => 1328 | 4 => 1347 | 5 => 1387 | 6 => 1407 | _ => 173

/-- **Before the first whole load** (`r ≥ 4`). -/
def c269 (s : Bool) : Cut2 where
  i := if s then 269 else 476
  rs := ldRs s
  regs := regsL ++ (if s then [(.rsi, .var 112)] else [])
  vregs := vr306
  words := tailW s 0
  bounds := bnds
  aliases := ldAl s
  dirty := blkD
  labels := labR
  born := [13, 14, 15, 16]
  ro := ldRo s
  ret := retL s 1

/-- **After the `memcpy` of half-row `k`**: `k` even with `r < 4`, odd with `r > 4`. -/
def cL (s : Bool) (k : Nat) : Cut2 where
  i := retL s k
  rs := if k % 2 = 1 then ldRs s else rs13
  regs := regsT
  words := tailW s k ++ halfW k
  bounds := bnds
  aliases := if k % 2 = 1 then ldAl s else cellAl
  dirty := if k % 2 = 1 then blkD else frD
  labels := labR
  born := if k % 2 = 1 then [13, 14, 15, 16] else []
  ro := if k % 2 = 1 then ldRo s else roB
  ret := if k + 2 < 8 then retL s (k + 2) else 0

/-- The half-rows in vector registers. -/
def vrT (l : List (RegMm × (Nat × Nat × Nat))) : List (RegMm × List Sym) :=
  l.map fun p => (p.1, tgV p.2)

/-- **The inputs**: half-row `(j, h)` in YMM5 to YMM10, YMM15, YMM0. -/
def in1043 : List (RegMm × (Nat × Nat × Nat)) :=
  [(.mm5, (0, 0, 0)), (.mm6, (0, 0, 1)), (.mm7, (0, 1, 0)), (.mm8, (0, 1, 1)), (.mm9, (0, 2, 0)),
    (.mm10, (0, 2, 1)), (.mm15, (0, 3, 0)), (.mm0, (0, 3, 1))]

/-- **After the first stage**: rows `0` and `1` its tops, rows `2` and `3` the inputs. -/
def in1098 : List (RegMm × (Nat × Nat × Nat)) :=
  [(.mm5, (1, 0, 0)), (.mm6, (1, 0, 1)), (.mm7, (2, 1, 0)), (.mm8, (2, 1, 1)), (.mm9, (0, 2, 0)),
    (.mm10, (0, 2, 1)), (.mm15, (0, 3, 0)), (.mm0, (0, 3, 1))]

/-- **After the second stage**: rows `0` and `1` its outputs (row `0`'s first half in YMM1, the
others in the frame), rows `2` and `3` the first stage's bottoms. -/
def in1145 : List (RegMm × (Nat × Nat × Nat)) :=
  [(.mm1, (3, 0, 0)), (.mm7, (1, 2, 0)), (.mm6, (1, 2, 1)), (.mm2, (2, 3, 0)), (.mm0, (2, 3, 1))]

def fr1145 : List Write := tgW 520 (3, 0, 1) ++ tgW 360 (3, 1, 0) ++ tgW 488 (3, 1, 1)

/-- **The outputs.** -/
def in1181 : List (RegMm × (Nat × Nat × Nat)) :=
  [(.mm1, (3, 0, 0)), (.mm7, (4, 2, 0)), (.mm6, (4, 2, 1)), (.mm0, (4, 3, 1))]

def fr1181 : List Write := fr1145 ++ tgW 424 (4, 3, 0)

/-- A cut of the schedule's stages at `i`. -/
def cStage (s : Bool) (i : Nat) (vr : List (RegMm × (Nat × Nat × Nat))) (fr : List Write) : Cut2 where
  i := i
  rs := rs13
  regs := regsL
  vregs := vr306 ++ vrT vr
  words := tailW s 8 ++ fr
  bounds := bnds
  aliases := cellAl
  dirty := frD
  labels := labR
  ro := roB

def c1043 (s : Bool) : Cut2 := cStage s 1043 in1043 []
def c1098 (s : Bool) : Cut2 := cStage s 1098 in1098 []
def c1145 (s : Bool) : Cut2 := cStage s 1145 in1145 fr1145

/-- **The outputs, before the stores** (`big`: `r ≥ 4`, the block's first halves regions). -/
def c1181 (s big : Bool) : Cut2 where
  i := 1181
  rs := if big then blkRs else rs13
  regs := regsL
  vregs := vr306 ++ vrT in1181
  words := tailW s 8 ++ fr1181
  bounds := bnds
  aliases := if big then blkAl else cellAl
  dirty := if big then blkD else frD
  labels := labR
  born := if big then [13, 14, 15, 16] else []
  ro := roB
  ret := if big then retS 1 else retS 0

/-- The output half-rows in the frame, from `1181` on. -/
def outW : List Write :=
  fr1181 ++ tgW 392 (4, 2, 0) ++ tgW 264 (4, 2, 1) ++ tgW 328 (4, 3, 1)

/-- The registers `memcpy` keeps in the stores: `r` (R12) and `min(r, 4)` (RBX; `8 min(r, 4)`
after the last `memcpy` with `r < 4`); the last `memcpy` with `r > 4` is after R12's restore. -/
def regsS : List (Reg64 × Sym) :=
  [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.r12, .var 113), (.r14, nS), (.r15, .var 44),
    (.rbx, .var 114), (.r13, .var 58)]

/-- **After the `memcpy` of output half-row `k`**: `k` even with `r < 4`, odd with `r > 4`. -/
def cS (s : Bool) (k : Nat) : Cut2 where
  i := retS k
  rs := if k % 2 = 1 then blkRs else rs13
  regs := if k = 6 then regsS.filter (·.1 != .rbx)
    else if k = 7 then regsS.map fun q => if q.1 == .r12 then (.r12, .var 29) else q
    else regsS
  words := tailW s 8 ++ outW
  bounds := bnds
  aliases := if k % 2 = 1 then blkAl else cellAl
  dirty := if k % 2 = 1 then blkD else frD
  labels := labR
  born := if k % 2 = 1 then [13, 14, 15, 16] else []
  ro := roB
  ret := if k + 2 < 8 then retS (k + 2) else 0

/-- `r = n - c`, `min(r, 4)`, `r - 4` cut at zero, `min(r - 4, 4)`, as the code computes them. -/
def rS : Sym := .bin .sub .W64 (.var 56) (.var 58)
def minR : Sym := .ite (.cmp .ult .W64 rS (.lit 4)) rS (.lit 4)
def r4S : Sym := .ite (.not (.cmp .ult .W64 (.var 56) a4)) (.bin .sub .W64 (.var 56) a4) (.lit 0)
def minR4 : Sym := .ite (.cmp .ult .W64 r4S (.lit 4)) r4S (.lit 4)

/-- **The edges from the tail's head**: its ghosts, and the stores' `r` and `min(r, 4)` (`113`,
`114`), which no cut before the stores holds. -/
def σ229 : List (Nat × Sym) :=
  [(75, rS), (76, .bin .shl .W32 minR (.lit 3)), (77, r4S),
    (78, .un .trunc .W32 (.bin .mul .W64 minR4 (.lit 8))),
    (79, .bin .add .W64 (.lit 4) (.bin .add .W64 (.var 58) minR4)), (112, .bin .add .W64 minR (.var 58)),
    (113, rS), (114, minR)]

/-- **Into the first whole load**: also the rows' first halves at lane `c`. -/
def σ269 (s : Bool) : List (Nat × Sym) :=
  σ229 ++ [(64, a8 42), (65, a8 43), (66, a8 44), (67, a8 45)] ++
    (if s then [(68, a8 46), (69, a8 61), (70, a8 62), (71, a8 63)] else [])

/-- Half-row `k` loaded from the frame's buffer. -/
def σBuf (k : Nat) : List (Nat × Sym) :=
  (List.range 4).map fun t => (tg 0 (k / 2) (k % 2) t, .load 4 (40 + 8 * t) 8)

/-- Half-row `k` zero. -/
def σZero (k : Nat) : List (Nat × Sym) := (List.range 4).map fun t => (tg 0 (k / 2) (k % 2) t, .lit 0)

/-- Row `j`'s first half loaded whole: region `13 + j`, or `17 + j` with a source. -/
def σWhole (s : Bool) (j : Nat) : List (Nat × Sym) :=
  (List.range 4).map fun t => (tg 0 j 0 t, .load ((if s then 17 else 13) + j) (8 * t) 8)

/-- **After the `memcpy` of half-row `k`**, on to the next `memcpy`: `k` loaded, with `r < 4` the
next half zero, with `r > 4` the next row's first half loaded whole. -/
def σL (s : Bool) (k : Nat) : List (Nat × Sym) :=
  σBuf k ++ (if k % 2 = 0 then σZero (k + 1) else σWhole s (k / 2 + 1))

/-- **Into the schedule from the whole loads** (`r = 4`): the second halves zero. -/
def σ269_1043 (s : Bool) : List (Nat × Sym) :=
  (List.range 4).flatMap fun j => σWhole s j ++ σZero (2 * j + 1)

/-- `mulQ` with the operands of its xor of the fold and the top row swapped, as the tail's code
orders them. -/
def mulQr (T : Sym) (us vs : Nat → Sym) (t : Nat) : Sym :=
  match mulQ T us vs t with
  | .bin .xor w x (.bin .xor w' y z) => .bin .xor w x (.bin .xor w' z y)
  | x => x

/-- The first stage: rows `(0, 2)` and `(1, 3)`, multiplied (`mul`) or kept; their bottoms later. -/
def σ1 (mul : Bool) : List (Nat × Sym) :=
  (List.range 2).flatMap fun j => (List.range 2).flatMap fun h => (List.range 4).map fun t =>
    (tg (j + 1) j h t, if mul then mulQr (.var 29) (tgS 0 j h) (tgS 0 (j + 2) h) t else tgS 0 j h t)

/-- The second stage: rows `(0, 1)`, and the first stage's bottoms. -/
def σ2 (mul : Bool) : List (Nat × Sym) :=
  (List.range 4).flatMap fun t =>
    let top := fun h => if mul then mulQr (.var 30) (tgS 1 0 h) (tgS 2 1 h) t else tgS 1 0 h t
    [(tg 3 0 0 t, top 0), (tg 3 0 1 t, top 1),
      (tg 3 1 0 t, if mul then mkBin .xor .W64 (top 0) (tgS 2 1 0 t) else mkBin .xor .W64 (tgS 2 1 0 t) (tgS 1 0 0 t)),
      (tg 3 1 1 t, if mul then mkBin .xor .W64 (tgS 2 1 1 t) (top 1) else mkBin .xor .W64 (tgS 2 1 1 t) (tgS 1 0 1 t)),
      (tg 1 2 0 t, mkBin .xor .W64 (tgS 0 2 0 t) (tgS 1 0 0 t)), (tg 1 2 1 t, mkBin .xor .W64 (tgS 0 2 1 t) (tgS 1 0 1 t)),
      (tg 2 3 0 t, mkBin .xor .W64 (tgS 0 3 0 t) (tgS 2 1 0 t)), (tg 2 3 1 t, mkBin .xor .W64 (tgS 2 1 1 t) (tgS 0 3 1 t))]

/-- The third stage: rows `(2, 3)`. -/
def σ3 (mul : Bool) : List (Nat × Sym) :=
  (List.range 4).flatMap fun t =>
    let top := fun h => if mul then mulQr (.var 31) (tgS 1 2 h) (tgS 2 3 h) t else tgS 1 2 h t
    [(tg 4 2 0 t, top 0), (tg 4 2 1 t, top 1),
      (tg 4 3 0 t, if mul then mkBin .xor .W64 (top 0) (tgS 2 3 0 t) else mkBin .xor .W64 (tgS 2 3 0 t) (tgS 1 2 0 t)),
      (tg 4 3 1 t, if mul then mkBin .xor .W64 (top 1) (tgS 2 3 1 t) else mkBin .xor .W64 (tgS 2 3 1 t) (tgS 1 2 1 t))]

/-- **Into the stores**: `r` and `min(r, 4)` as the code computes them, in R12 and RBX (the same
values as `σ229`'s). -/
def rS' : Sym := .ite (.not (.cmp .ult .W64 (.var 56) (.var 58))) rS (.lit 0)
def σS : List (Nat × Sym) := [(113, rS'), (114, .ite (.cmp .ult .W64 rS' (.lit 4)) rS' (.lit 4))]

/-- **The next group's head**: its index, its rows in the block, its source's first row. -/
def σEnd : List (Nat × Sym) :=
  [(41, .bin .add .W64 (.var 41) (.lit 1)), (42, .bin .add .W64 nS8 (.var 42)),
    (43, .bin .add .W64 nS8 (.var 43)), (44, .bin .add .W64 nS8 (.var 44)),
    (45, .bin .add .W64 nS8 (.var 45)), (46, .var 47)]

/-- The leaves' writes: the frame. -/
def frL : List (Nat × Nat × Nat) := [(4, 0, 680)]

/-- The buffer `memcpy` writes. -/
def bufL : List (Nat × Nat × Nat) := [(4, 40, 72)]

/-- The `memcpy` calls of the loads, with a source or without, and of the stores. -/
def ldSites (s : Bool) : List Nat :=
  if s then [485, 560, 594, 633, 669, 710, 754, 796] else [519, 821, 843, 887, 910, 948, 983, 1024]

def stSites : List Nat := [1212, 1260, 1280, 1327, 1346, 1386, 1406, 172]

/-- The tail's cuts. -/
def tlCuts : List Nat :=
  cuts ++ [269, 476, 1043, 1098, 1145, 1181] ++
    ((List.range 8).flatMap fun k => [retL true k, retL false k, retS k])

/-- **A walk's cut list**: the tail's cuts, and the `memcpy` calls but the walk's own, back at
`live`. -/
def cutsFor (live : Nat) : List Nat :=
  tlCuts ++ (ldSites true ++ ldSites false ++ stSites).filter (· + 1 != live)

/-- **The readings at the tail's head** with `r` lanes left: `n` is `c + r`, the source's row zero
without a source. -/
def tB (s : Bool) (r : Nat) : Nat → Option Aff
  | 56 => some (true, r) | 58 => some (true, 0) | 46 => if s then none else some (false, 0)
  | _ => none

/-- **The tail's readings**: also its ghosts. -/
def tA (s : Bool) (r : Nat) : Nat → Option Aff
  | 75 => some (false, r) | 76 => some (false, 8 * min r 4) | 77 => some (false, r - 4)
  | 78 => some (false, 8 * min (r - 4) 4) | 79 => some (true, 4 + min (r - 4) 4)
  | 112 => some (true, min r 4) | 113 => some (false, r) | 114 => some (false, min r 4)
  | j => tB s r j

/-- The ghosts known nonzero: the source's row, with a source. -/
def nzOf (s : Bool) : List Nat := if s then [46] else []

/-- **A leaf no lane count `r ∈ R` reaches.** -/
def Dead (s : Bool) (R : List Nat) (cs : List (SBool × Bool)) : Bool :=
  R.all fun r => Refutes (tA s r) (nzOf s) cs

/-- **A leaf of the tail's head no lane count `r ∈ R` reaches.** -/
def Dead0 (s : Bool) (R : List Nat) (cs : List (SBool × Bool)) : Bool :=
  R.all fun r => Refutes (tB s r) (nzOf s) cs

end

end ProverAsm.Commit.X64.RunLayers.Quad
