module

public import ProverX64V3Clmul.BitFold.Entry

/-!
# `BitFold::new`, x86v3clmul: what each cut carries

The function as a table of cuts (`Cfg.spec2`): `node j` the cut, `fact c j` its facts, `μ c j` the
measure each edge lowers. The facts past the first `malloc`:

- `Pz`, after `memset`: chunk `j` (ghost 23) of `n_chunks`, tables `0` to `j - 1` in the tables'
  block (ghost 21), the stack table zero, region 5 the chunk's weights (base ghost 24);
- `Pt`, at the subset-sum loop's entry `v` (ghost 40): entries `k < v` of the stack table the subset
  sums of the chunk's weights, the others zero (`stabEntry`); region 6 table `j` in the block;
- `Pc`, after `memcpy`: tables `0` to `j` in the block;
- `Pd`, after the tables' loop: all `n_chunks` tables;
- `Pa2`, after the second `malloc`: the nibble block (ghost 26) or a null pointer;
- `Pn`, at the nibble loop's output byte `o` (ghost 30) of chunk `jj` (region 5): nibble entries
  `0` to `24 jj + o - 1` (ghost 28) in the nibble block.

`Goal c j g st`: from cut `j` the run returns as `NewPost` says, stops, or reaches a cut of lower
measure.
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Mle
open ProverAsm.Statement.Commit (off UsizeAt)
open LeanVM.Parameters

@[expose] public section

/-- Chunk `j`'s eight weights, as the model reads them. -/
def wj (c : Call) (j : Nat) : Nat → E := fun t ↦ c.ws.toArray.getD (8 * j + t) 0

/-- Entry `k` of the stack table after the subset-sum loop's entries `1` to `v - 1`. -/
def stabEntry (c : Call) (j v k : Nat) : E := if k < v then subsetSum (wj c j) k else 0

/-- The tables' block's bytes. -/
abbrev tabsLen (c : Call) : Nat := tableBytes * c.nc

/-- The nibble block's bytes. -/
abbrev nibsLen (c : Call) : Nat := entryBytes * (24 * c.nc)

variable [Kraken.Labels]

/-- After `memset`: chunk `j` (ghost 23), tables `0` to `j - 1` in the block (ghost 21), the stack
table zero, region 5 the chunk's weights. -/
structure Pz (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  rows : Rows c
  g22 : g 22 = BitVec.ofNat 64 c.nc
  df : d.df = false
  t0 : g 21 ≠ 0
  rt : ∃ σ', RtNow c σ' [(g 21, tabsLen c)] d
  jlt : (g 23).toNat < c.nc
  tabs : TabsAt c (g 21) (g 23).toNat d.dmem
  g24 : g 24 = c.w + BitVec.ofNat 64 (192 * (g 23).toNat)
  zero : ∀ i < tableBytes, d.dmem.get? (c.base + BitVec.ofNat 64 (184 + i)) = some 0

/-- At entry `v` (ghost 40) of the subset-sum loop of chunk `j`. -/
structure Pt (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  rows : Rows c
  g22 : g 22 = BitVec.ofNat 64 c.nc
  df : d.df = false
  t0 : g 21 ≠ 0
  rt : ∃ σ', RtNow c σ' [(g 21, tabsLen c)] d
  jlt : (g 23).toNat < c.nc
  tabs : TabsAt c (g 21) (g 23).toNat d.dmem
  g24 : g 24 = c.w + BitVec.ofNat 64 (192 * (g 23).toNat)
  g25 : g 25 = g 21 + BitVec.ofNat 64 (tableBytes * (g 23).toNat)
  vpos : 1 ≤ (g 40).toNat
  vlt : (g 40).toNat < 256
  stab : ∀ k < 259, BytesAt d.dmem (c.base + BitVec.ofNat 64 (184 + 24 * k))
    (E.toBytes (stabEntry c (g 23).toNat (g 40).toNat k))

/-- After `memcpy`: tables `0` to `j` in the block. -/
structure Pc (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  rows : Rows c
  g22 : g 22 = BitVec.ofNat 64 c.nc
  df : d.df = false
  t0 : g 21 ≠ 0
  rt : ∃ σ', RtNow c σ' [(g 21, tabsLen c)] d
  jlt : (g 23).toNat < c.nc
  tabs : TabsAt c (g 21) ((g 23).toNat + 1) d.dmem

/-- After the tables' loop: all the tables in the block. -/
structure Pd (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  rows : Rows c
  g22 : g 22 = BitVec.ofNat 64 c.nc
  df : d.df = false
  t0 : g 21 ≠ 0
  rt : ∃ σ', RtNow c σ' [(g 21, tabsLen c)] d
  tabs : TabsAt c (g 21) c.nc d.dmem

/-- After the second `malloc`: the nibble block (ghost 26) handed out, or a null pointer. -/
structure Pa2 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  rows : Rows c
  g22 : g 22 = BitVec.ofNat 64 c.nc
  df : d.df = false
  t0 : g 21 ≠ 0
  rt : ∃ σ', (g 26 = 0 ∧ RtNow c σ' [(g 21, tabsLen c)] d) ∨
    (g 26 ≠ 0 ∧ RtNow c σ' [(g 26, nibsLen c), (g 21, tabsLen c)] d)
  tabs : TabsAt c (g 21) c.nc d.dmem

/-- At output byte `o` (ghost 30) of chunk `jj` of the nibble loop: entry `e = 24 jj + o` (ghost 28)
next, the earlier ones in the nibble block (ghost 26); region 5 the chunk's weights, R14 its end (ghost
32), the weights' end ghost 35, the vector's capacity ghost 34. -/
structure Pn (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  rows : Rows c
  g22 : g 22 = BitVec.ofNat 64 c.nc
  df : d.df = false
  t0 : g 21 ≠ 0
  n0 : g 26 ≠ 0
  rt : ∃ σ', RtNow c σ' [(g 26, nibsLen c), (g 21, tabsLen c)] d
  tabs : TabsAt c (g 21) c.nc d.dmem
  jlt : (g 28).toNat / 24 < c.nc
  o_eq : (g 30).toNat = (g 28).toNat % 24
  g24 : g 24 = c.w + BitVec.ofNat 64 (192 * ((g 28).toNat / 24))
  g32 : g 32 = c.w + BitVec.ofNat 64 (192 * ((g 28).toNat / 24 + 1))
  g34 : g 34 = BitVec.ofNat 64 (24 * c.nc)
  g35 : g 35 = c.w + BitVec.ofNat 64 (192 * c.nc)
  g29 : g 29 = g 26 + BitVec.ofNat 64 (64 * (g 28).toNat)
  nibs : NibsAt c (g 26) (g 28).toNat d.dmem

/-! ## The table of cuts -/

/-- The cuts, by number. -/
def node : Nat → Cut2
  | 0 => entry
  | 1 => alloc1
  | 2 => zeroed
  | 3 => tab
  | 4 => copied
  | 5 => tabDone
  | 6 => alloc2
  | _ => nib

/-- Each cut's facts. -/
def fact (c : Call) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => Pe c
  | 1 => Pa1 c
  | 2 => Pz c
  | 3 => Pt c
  | 4 => Pc c
  | 5 => Pd c
  | 6 => Pa2 c
  | _ => Pn c

/-- The nibble block, the heap the nibble loop writes. -/
def Hn (c : Call) (g : Nat → BitVec 64) (a : BitVec 64) : Prop := InRange (g 26) (nibsLen c) a

/-- Each cut's heap part: the nibble block at the nibble loop, none before. -/
def heap (c : Call) : Nat → (Nat → BitVec 64) → BitVec 64 → Prop
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => NoH
  | _ => Hn c

/-- The measure: the phases in order, the chunks left, the steps left in a chunk. -/
def μ (_ : Call) : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, _, _ => 4000000
  | 1, _, _ => 3000000
  | 2, g, _ => 1000000 + 1000 * ((g 22).toNat - (g 23).toNat) + 900
  | 3, g, _ => 1000000 + 1000 * ((g 22).toNat - (g 23).toNat) + 800 - (g 40).toNat
  | 4, g, _ => 1000000 + 1000 * ((g 22).toNat - (g 23).toNat)
  | 5, _, _ => 900000
  | 6, _, _ => 800000
  | _, g, _ => 24 * (g 22).toNat - (g 28).toNat

/-- The return `NewSpec` asks for, or a stop. -/
def Q (c : Call) (st : MachineState) : Prop :=
  (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    NewPost c.rt c.S c.σ c.ws c.m0 st.data) ∨ AtStop st

end

@[expose] public section

variable [Host]

/-- From cut `j` at `st`: the return, a stop, or a cut of lower measure. -/
def Goal (k : Nat) (c : Call) (j : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun st' ↦ Q c st' ∨ ∃ j' g',
    At2 k c.m0 frameSize (Out c) (heap c j') (node j') (fact c j') g' st' (rtRel c.σ.own) ∧
      μ c j' g' st'.data < μ c j g st.data) st

end

end ProverX64V3Clmul.BitFold
