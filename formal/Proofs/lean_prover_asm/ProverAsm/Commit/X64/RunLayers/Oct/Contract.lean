module

public import ProverAsm.Commit.X64.RunLayers.Contract
public import ProverAsm.Model.Ntt.Fused

/-!
# The radix-8 closure's contract

The closure `s0` of `AdditiveNttF64::run_layers` (`RunLayersClosure2`): the block `b` of a radix-8
sweep, `self.radix8(layer, gb)` for the block's seven twiddles, then
`butterfly_interleaved_fused_3layer` on its groups of eight rows, from `src` when there is one.
`OctSpec` states it as `Model.Ntt.Fused`'s `runSchedule radix8Schedule` on each group with the
block's seven twiddles (`OctArgs.tws`), breadth-first, which `radix8_eq` proves `radix8`'s.
-/

namespace ProverAsm.Commit.X64.RunLayers

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 (twiddleLabel TwiddlePre TwiddlePost TwiddleSpec OffStack nttRegions twiddleStack twiddleTables
  layersShuffleBytes reduceShuffleBytes)
open ProverAsm.Statement (TableAt TablesAt tableAlign)
open ProverAsm.Model.Ntt

@[expose] public section

/-- The radix-8 closure's captures and argument (`s0`, `RunLayersClosure2`): the table of
`standard(N)` at `self`; the captures at `env`, which point to `layer`, `global` (whose words point to
`sub` and `num_blocks`), `block_elems`, `src`, `eighth` and `num_ntts` (at `pLayer` … `pN`), and hold
the buffer, `bufLen` words at `bufPtr`; the source, if any, its pointer and length; the block `b`. -/
structure OctArgs where
  N : Nat
  self : BitVec 64
  env : BitVec 64
  pLayer : BitVec 64
  pGlobal : BitVec 64
  pSub : BitVec 64
  pNb : BitVec 64
  pBe : BitVec 64
  pSrc : BitVec 64
  pE : BitVec 64
  pN : BitVec 64
  layer : Nat
  sub : Nat
  nb : Nat
  e : Nat
  n : Nat
  bufPtr : BitVec 64
  bufLen : Nat
  src : Option (BitVec 64 × Nat)
  b : Nat

namespace OctArgs

/-- `block_elems = 8 · eighth · num_ntts`. -/
def be (a : OctArgs) : Nat := 8 * a.e * a.n

/-- The block's first word in the buffer. -/
def start (a : OctArgs) : Nat := a.b * a.be

/-- The block's address. -/
def blk (a : OctArgs) : BitVec 64 := a.bufPtr + BitVec.ofNat 64 (8 * a.start)

/-- Where the closure reads the block: the source, else the buffer. -/
def inPtr (a : OctArgs) : BitVec 64 := (a.src.map (·.1)).getD a.bufPtr

/-- The block's index in the whole domain. -/
def gb (a : OctArgs) : Nat := a.sub * a.nb + a.b

/-- The block's seven twiddles, breadth-first: layer `layer` at `gb`, `layer + 1` at `2 gb` and
`2 gb + 1`, `layer + 2` at `4 gb` to `4 gb + 3`. -/
def tws (a : OctArgs) : Array K :=
  #[twiddleOf a.N a.layer a.gb, twiddleOf a.N (a.layer + 1) (2 * a.gb),
    twiddleOf a.N (a.layer + 1) (2 * a.gb + 1), twiddleOf a.N (a.layer + 2) (4 * a.gb),
    twiddleOf a.N (a.layer + 2) (4 * a.gb + 1), twiddleOf a.N (a.layer + 2) (4 * a.gb + 2),
    twiddleOf a.N (a.layer + 2) (4 * a.gb + 3)]

/-- The captures' words, each `(address, value)`. -/
def cells (a : OctArgs) : List (BitVec 64 × BitVec 64) :=
  [(a.env, a.self), (a.env + 8#64, a.pLayer), (a.env + 16#64, a.pGlobal), (a.env + 24#64, a.pBe),
    (a.env + 32#64, a.bufPtr), (a.env + 40#64, BitVec.ofNat 64 a.bufLen), (a.env + 48#64, a.pSrc),
    (a.env + 56#64, a.pE), (a.env + 64#64, a.pN), (a.pLayer, BitVec.ofNat 64 a.layer),
    (a.pGlobal, a.pSub), (a.pGlobal + 8#64, a.pNb), (a.pSub, BitVec.ofNat 64 a.sub),
    (a.pNb, BitVec.ofNat 64 a.nb), (a.pBe, BitVec.ofNat 64 a.be),
    (a.pSrc, (a.src.map (·.1)).getD 0), (a.pE, BitVec.ofNat 64 a.e), (a.pN, BitVec.ofNat 64 a.n)] ++
    (a.src.map fun s ↦ (a.pSrc + 8#64, BitVec.ofNat 64 s.2)).toList

/-- The captures' regions, each `(address, bytes)`: the captures, `layer`, `global`, `sub`,
`num_blocks`, `block_elems`, `src` (16 bytes), `eighth`, `num_ntts`. -/
def cellRegions (a : OctArgs) : List (BitVec 64 × Nat) :=
  [(a.env, 72), (a.pLayer, 8), (a.pGlobal, 16), (a.pSub, 8), (a.pNb, 8), (a.pBe, 8), (a.pSrc, 16),
    (a.pE, 8), (a.pN, 8)]

end OctArgs

section
variable [Kraken.Labels]

/-- The radix-8 closure's entry, with `S` bytes of stack: as `QuadPre`, with layers `layer` to
`layer + 2` (`radix8` reads rows `N - layer - 2` and `N - layer - 3` of the table's evaluations,
and calls `twiddle` for each of the three layers) and the shuffle table `.LCPI635_0`; the block, of
eight slabs of `eighth` rows of `n` words, in the buffer; the source, when there is one, a slice
that does not wrap (the code tests its block's pointer for zero, not only `src`'s). -/
def OctPre (S : Nat) (a : OctArgs) (m : MachineData) : Prop :=
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ StackOk m S ∧
  reg m .rdi = a.env ∧ (reg m .rsi).toNat = a.b ∧
  (∀ c ∈ a.cells, wordOf m.dmem c.1 8 = c.2.toNat) ∧
  (∀ r ∈ a.cellRegions, Mapped m.dmem r.1 r.2 ∧ OffStack m S r.1 r.2 ∧ Apart r.1 r.2 a.blk (8 * a.be)) ∧
  (∃ ev tb, NttAt m.dmem a.self ev tb a.N ∧
    (∀ r ∈ nttRegions a.self ev tb a.N, OffStack m S r.1 r.2 ∧ Apart r.1 r.2 a.blk (8 * a.be))) ∧
  TablesAt m S (twiddleTables ++ [(".LCPI635_0", layersShuffleBytes)]) ∧
  TablesApart a.blk (8 * a.be) (twiddleTables ++ [(".LCPI635_0", layersShuffleBytes)]) ∧
  GotAt m S [(a.blk, 8 * a.be)] ["memcpy"] ∧
  a.N ≤ 63 ∧ a.layer + 2 < a.N ∧ a.gb < 2 ^ a.layer ∧
  a.sub < 2 ^ 64 ∧ a.nb < 2 ^ 64 ∧ a.e < 2 ^ 64 ∧ a.n < 2 ^ 64 ∧
  (a.b + 1) * a.be ≤ a.bufLen ∧ 8 * a.bufLen < 2 ^ 64 ∧
  Mapped m.dmem a.blk (8 * a.be) ∧ OffStack m S a.blk (8 * a.be) ∧
  (match a.src with
    | none => True
    | some (p, len) => p ≠ 0 ∧ NoWrap p (8 * len) ∧ len = a.bufLen ∧
        Mapped m.dmem (p + BitVec.ofNat 64 (8 * a.start)) (8 * a.be) ∧
        OffStack m S (p + BitVec.ofNat 64 (8 * a.start)) (8 * a.be) ∧
        Apart (p + BitVec.ofNat 64 (8 * a.start)) (8 * a.be) a.blk (8 * a.be))

end

/-- The radix-8 closure's return: in the block, rows `k · eighth + r` of lane `l < n`, for `k < 8`
and `r < eighth`, are the radix-8 schedule (`runSchedule radix8Schedule`) with the block's seven
twiddles on the input's; memory changed only in the block and the stack below the entry RSP; the
callee-saved registers kept; the direction flag clear. -/
def OctPost (S : Nat) (a : OctArgs) (m m' : MachineData) : Prop :=
  (∀ r < a.e, ∀ l < a.n, ∀ k < 8,
    kAt m'.dmem (a.blk + BitVec.ofNat 64 (8 * ((k * a.e + r) * a.n + l))) =
      (runSchedule radix8Schedule a.tws ((List.range 8).map fun i ↦
        kAt m.dmem (a.inPtr + BitVec.ofNat 64 (8 * (a.start + (i * a.e + r) * a.n + l))))).getD k 0) ∧
  SameOutside m.dmem m'.dmem (fun p ↦ InRange a.blk (8 * a.be) p ∨ scratch m S p) ∧
  Saved m m' ∧ m'.df = false

/-- **The radix-8 closure's contract**, at its label `oct`. -/
def OctSpec [Host] (oct : Label) (S : Nat) : Prop :=
  ∀ a, SpecOrStop (Kraken.Labels.label! oct) (OctPre S a) (OctPost S a)

end

end ProverAsm.Commit.X64.RunLayers
