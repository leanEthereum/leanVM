module

public import ProverAsm.Model.Ntt.Fused
public import Bridge.Elf.X64.Spec.Got
public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# The contracts of `run_layers`' closures

The proof states the closures' contracts itself; their callees' are the statement's (`TwiddleSpec`,
`MemcpySpec`), and so are the regions and tables they name (`OffStack`, `nttRegions`, `TablesAt`,
`twiddleTables`, `layersShuffleBytes`). `TableAt.parts`: a table's facts, its stack facts as `OffStack`.

The contract of the lone-layer closure (`s2`, `RunLayersClosure4`): `LoneSpec`, the block `b` of a lone
layer's sweep, `butterfly_interleaved_block` with the twiddle `twiddle(layer, sub · num_blocks + b)`, on
the block copied from `src` when there is one.
And the radix-4 closure's (`s1`, `RunLayersClosure3`): `QuadSpec`, the block `b` of a radix-4
sweep, `butterfly_interleaved_fused_2layer` with the block's three twiddles (`QuadArgs.tws`), as
`Model.Ntt.Fused`'s `runSchedule radix4Schedule` on each group of four rows, from `src` when there
is one.
-/

namespace ProverAsm.Commit.X64.RunLayers

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 (twiddleLabel TwiddlePre TwiddlePost TwiddleSpec OffStack nttRegions twiddleStack twiddleTables
  layersShuffleBytes reduceShuffleBytes)
open ProverAsm.Statement (TableAt TablesAt tableAlign)
open ProverAsm.Model.Ntt LeanVM.Protocol.KeccakHash

@[expose] public section

/-- A table's facts: its bytes, data memory, off the stack, aligned. -/
theorem _root_.ProverAsm.Statement.TableAt.parts [Kraken.Labels] {m : MachineData} {n : Nat} {t : Label × List UInt8} (h : TableAt m n t) :
    BytesAt m.dmem (Kraken.label! t.1).toBitVec t.2 ∧ Mapped m.dmem (Kraken.label! t.1).toBitVec t.2.length ∧
      OffStack m n (Kraken.label! t.1).toBitVec t.2.length ∧
      (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0 :=
  ⟨h.1.1, h.2.1, ⟨h.2.2.1, h.2.2.2⟩, h.1.2⟩

/-- A table from its facts. -/
theorem _root_.ProverAsm.Statement.TableAt.of_parts [Kraken.Labels] {m : MachineData} {n : Nat} {t : Label × List UInt8}
    (hb : BytesAt m.dmem (Kraken.label! t.1).toBitVec t.2) (hm : Mapped m.dmem (Kraken.label! t.1).toBitVec t.2.length)
    (ho : OffStack m n (Kraken.label! t.1).toBitVec t.2.length)
    (ha : (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0) : TableAt m n t :=
  ⟨⟨hb, ha⟩, hm, ho.1, ho.2⟩

/-! ## The lone-layer closure -/

/-- The closure's captures and argument: the table of `standard(N)` at `self`; the captures at
`env`, which point to `layer`, `global`'s `sub` and `num_blocks`, `block_elems`, `src`,
`block_size_half` and `num_ntts` (at `pLayer` … `pN`); the buffer, `bufLen` words at `bufPtr`; the
source, if any, its pointer and length; the block `b`. -/
structure LoneArgs where
  N : Nat
  self : BitVec 64
  env : BitVec 64
  pLayer : BitVec 64
  pGlobal : BitVec 64
  pSub : BitVec 64
  pNb : BitVec 64
  pBe : BitVec 64
  pSrc : BitVec 64
  pHalf : BitVec 64
  pN : BitVec 64
  layer : Nat
  sub : Nat
  nb : Nat
  half : Nat
  n : Nat
  bufPtr : BitVec 64
  bufLen : Nat
  src : Option (BitVec 64 × Nat)
  b : Nat

namespace LoneArgs

/-- `block_elems = 2 · block_size_half · num_ntts`. -/
def be (a : LoneArgs) : Nat := 2 * a.half * a.n

/-- The block's first word in the buffer. -/
def start (a : LoneArgs) : Nat := a.b * a.be

/-- The block's address. -/
def blk (a : LoneArgs) : BitVec 64 := a.bufPtr + BitVec.ofNat 64 (8 * a.start)

/-- Where the closure reads the block: the source, else the buffer. -/
def inPtr (a : LoneArgs) : BitVec 64 := (a.src.map (·.1)).getD a.bufPtr

/-- The twiddle the block takes. -/
def tw (a : LoneArgs) : K := twiddleOf a.N a.layer (a.sub * a.nb + a.b)

/-- The captures' words, each `(address, value)`. -/
def cells (a : LoneArgs) : List (BitVec 64 × BitVec 64) :=
  [(a.env, a.self), (a.env + 8#64, a.pLayer), (a.env + 16#64, a.pGlobal), (a.env + 24#64, a.pBe),
    (a.env + 32#64, a.pSrc), (a.env + 40#64, a.bufPtr), (a.env + 48#64, BitVec.ofNat 64 a.bufLen),
    (a.env + 56#64, a.pHalf), (a.env + 64#64, a.pN), (a.pLayer, BitVec.ofNat 64 a.layer),
    (a.pGlobal, a.pSub), (a.pGlobal + 8#64, a.pNb), (a.pSub, BitVec.ofNat 64 a.sub),
    (a.pNb, BitVec.ofNat 64 a.nb), (a.pBe, BitVec.ofNat 64 a.be),
    (a.pSrc, (a.src.map (·.1)).getD 0), (a.pHalf, BitVec.ofNat 64 a.half),
    (a.pN, BitVec.ofNat 64 a.n)] ++
    (a.src.map fun s ↦ (a.pSrc + 8#64, BitVec.ofNat 64 s.2)).toList

/-- The captures' regions, each `(address, bytes)`: the captures, `layer`, `global`, `sub`,
`num_blocks`, `block_elems`, `src` (an `Option<&[u64]>`, 16 bytes), `block_size_half`, `num_ntts`. -/
def cellRegions (a : LoneArgs) : List (BitVec 64 × Nat) :=
  [(a.env, 72), (a.pLayer, 8), (a.pGlobal, 16), (a.pSub, 8), (a.pNb, 8), (a.pBe, 8), (a.pSrc, 16),
    (a.pHalf, 8), (a.pN, 8)]

end LoneArgs

/-- The word of `K` at `p`. -/
def kAt (d : DataMem) (p : BitVec 64) : K := K.ofLane (UInt64.ofNat (wordOf d p 8))

section
variable [Kraken.Labels]

/-- The tables `ts` are apart from the `n` bytes at `p`. -/
def TablesApart (p : BitVec 64) (n : Nat) (ts : List (Label × List UInt8)) : Prop :=
  ∀ t ∈ ts, Apart (Kraken.Labels.label! t.1).toBitVec t.2.length p n

/-- The lone-layer closure's entry, with `S` bytes of stack: the direction flag clear, RSP `8` modulo
`16`; RDI the captures, RSI the block; the captures' words (`src`'s length only when there is a
source), their regions off the stack and apart from the block; the table of `standard(N)` and `twiddle`'s data as `twiddle` needs them for
`twiddle(layer, sub · num_blocks + b)`; `sub`, `num_blocks`, `block_size_half` and `num_ntts` words;
the shuffle table; `memcpy`'s GOT slot; the block, of
`2 · half` rows of `n` words, in the buffer, off the stack; the source's block, apart from it. -/
def LonePre (S : Nat) (a : LoneArgs) (m : MachineData) : Prop :=
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ StackOk m S ∧
  reg m .rdi = a.env ∧ (reg m .rsi).toNat = a.b ∧
  (∀ c ∈ a.cells, wordOf m.dmem c.1 8 = c.2.toNat) ∧
  (∀ r ∈ a.cellRegions, Mapped m.dmem r.1 r.2 ∧ OffStack m S r.1 r.2 ∧ Apart r.1 r.2 a.blk (8 * a.be)) ∧
  (∃ ev tb, NttAt m.dmem a.self ev tb a.N ∧
    (∀ r ∈ nttRegions a.self ev tb a.N, OffStack m S r.1 r.2 ∧ Apart r.1 r.2 a.blk (8 * a.be))) ∧
  TablesAt m S (twiddleTables ++ [(".LCPI637_0", layersShuffleBytes)]) ∧
  TablesApart a.blk (8 * a.be) (twiddleTables ++ [(".LCPI637_0", layersShuffleBytes)]) ∧
  GotAt m S [(a.blk, 8 * a.be)] ["memcpy"] ∧
  a.N ≤ 63 ∧ a.layer < a.N ∧ a.sub * a.nb + a.b < 2 ^ a.layer ∧
  a.sub < 2 ^ 64 ∧ a.nb < 2 ^ 64 ∧ a.half < 2 ^ 64 ∧ a.n < 2 ^ 64 ∧
  (a.b + 1) * a.be ≤ a.bufLen ∧ 8 * a.bufLen < 2 ^ 64 ∧
  Mapped m.dmem a.blk (8 * a.be) ∧ OffStack m S a.blk (8 * a.be) ∧
  (match a.src with
    | none => True
    | some (p, len) => p ≠ 0 ∧ len = a.bufLen ∧
        Mapped m.dmem (p + BitVec.ofNat 64 (8 * a.start)) (8 * a.be) ∧
        OffStack m S (p + BitVec.ofNat 64 (8 * a.start)) (8 * a.be) ∧
        Apart (p + BitVec.ofNat 64 (8 * a.start)) (8 * a.be) a.blk (8 * a.be))

end

/-- The lone-layer closure's return: in the block, row `r < half` and row `half + r` of lane
`l < n` are the butterfly (`bfly`) of the input's with the block's twiddle; memory changed only in
the block and the stack below the entry RSP; the callee-saved registers kept; the direction flag
clear. -/
def LonePost (S : Nat) (a : LoneArgs) (m m' : MachineData) : Prop :=
  (∀ r < a.half, ∀ l < a.n,
    let u := kAt m.dmem (a.inPtr + BitVec.ofNat 64 (8 * (a.start + r * a.n + l)))
    let v := kAt m.dmem (a.inPtr + BitVec.ofNat 64 (8 * (a.start + (a.half + r) * a.n + l)))
    kAt m'.dmem (a.blk + BitVec.ofNat 64 (8 * (r * a.n + l))) = (bfly a.tw u v).1 ∧
      kAt m'.dmem (a.blk + BitVec.ofNat 64 (8 * ((a.half + r) * a.n + l))) = (bfly a.tw u v).2) ∧
  SameOutside m.dmem m'.dmem (fun p ↦ InRange a.blk (8 * a.be) p ∨ scratch m S p) ∧
  Saved m m' ∧ m'.df = false

/-- **The lone-layer closure's contract**, at its label `lone`. -/
def LoneSpec [Host] (lone : Label) (S : Nat) : Prop :=
  ∀ a, SpecOrStop (Kraken.Labels.label! lone) (LonePre S a) (LonePost S a)


/-! ## The radix-4 closure -/

/-- The radix-4 closure's captures and argument (`s1`, `RunLayersClosure3`): the table of `standard(N)`
at `self`; the captures at `env`, which point to `global` (whose words point to `sub` and
`num_blocks`), `layer`, `block_elems`, `src`, `quarter` and `num_ntts` (at `pGlobal` … `pN`), and hold
the buffer, `bufLen` words at `bufPtr`; the source, if any, its pointer and length; the block `b`. -/
structure QuadArgs where
  N : Nat
  self : BitVec 64
  env : BitVec 64
  pGlobal : BitVec 64
  pSub : BitVec 64
  pNb : BitVec 64
  pLayer : BitVec 64
  pBe : BitVec 64
  pSrc : BitVec 64
  pQ : BitVec 64
  pN : BitVec 64
  layer : Nat
  sub : Nat
  nb : Nat
  q : Nat
  n : Nat
  bufPtr : BitVec 64
  bufLen : Nat
  src : Option (BitVec 64 × Nat)
  b : Nat

namespace QuadArgs

/-- `block_elems = 4 · quarter · num_ntts`. -/
def be (a : QuadArgs) : Nat := 4 * a.q * a.n

/-- The block's first word in the buffer. -/
def start (a : QuadArgs) : Nat := a.b * a.be

/-- The block's address. -/
def blk (a : QuadArgs) : BitVec 64 := a.bufPtr + BitVec.ofNat 64 (8 * a.start)

/-- Where the closure reads the block: the source, else the buffer. -/
def inPtr (a : QuadArgs) : BitVec 64 := (a.src.map (·.1)).getD a.bufPtr

/-- The block's index in the whole domain. -/
def gb (a : QuadArgs) : Nat := a.sub * a.nb + a.b

/-- The block's three twiddles, breadth-first: `twiddle(layer, gb)`, `twiddle(layer + 1, 2 gb)`,
`twiddle(layer + 1, 2 gb + 1)`. -/
def tws (a : QuadArgs) : Array K :=
  #[twiddleOf a.N a.layer a.gb, twiddleOf a.N (a.layer + 1) (2 * a.gb),
    twiddleOf a.N (a.layer + 1) (2 * a.gb + 1)]

/-- The captures' words, each `(address, value)`. -/
def cells (a : QuadArgs) : List (BitVec 64 × BitVec 64) :=
  [(a.env, a.pGlobal), (a.env + 8#64, a.self), (a.env + 16#64, a.pLayer), (a.env + 24#64, a.pBe),
    (a.env + 32#64, a.bufPtr), (a.env + 40#64, BitVec.ofNat 64 a.bufLen), (a.env + 48#64, a.pSrc),
    (a.env + 56#64, a.pQ), (a.env + 64#64, a.pN), (a.pGlobal, a.pSub), (a.pGlobal + 8#64, a.pNb),
    (a.pSub, BitVec.ofNat 64 a.sub), (a.pNb, BitVec.ofNat 64 a.nb),
    (a.pLayer, BitVec.ofNat 64 a.layer), (a.pBe, BitVec.ofNat 64 a.be),
    (a.pSrc, (a.src.map (·.1)).getD 0), (a.pQ, BitVec.ofNat 64 a.q), (a.pN, BitVec.ofNat 64 a.n)] ++
    (a.src.map fun s ↦ (a.pSrc + 8#64, BitVec.ofNat 64 s.2)).toList

/-- The captures' regions, each `(address, bytes)`: the captures, `global`, `sub`, `num_blocks`,
`layer`, `block_elems`, `src` (16 bytes), `quarter`, `num_ntts`. -/
def cellRegions (a : QuadArgs) : List (BitVec 64 × Nat) :=
  [(a.env, 72), (a.pGlobal, 16), (a.pSub, 8), (a.pNb, 8), (a.pLayer, 8), (a.pBe, 8), (a.pSrc, 16),
    (a.pQ, 8), (a.pN, 8)]

end QuadArgs

section
variable [Kraken.Labels]

/-- The radix-4 closure's entry, with `S` bytes of stack: as `LonePre`, with `twiddle`'s
preconditions for layers `layer` and `layer + 1` and the shuffle table `.LCPI636_0`; the block, of
four slabs of `quarter` rows of `n` words, in the buffer; the source, when there is one, a slice that
does not wrap (the code tests its rows' pointers for zero, not only `src`'s). -/
def QuadPre (S : Nat) (a : QuadArgs) (m : MachineData) : Prop :=
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ StackOk m S ∧
  reg m .rdi = a.env ∧ (reg m .rsi).toNat = a.b ∧
  (∀ c ∈ a.cells, wordOf m.dmem c.1 8 = c.2.toNat) ∧
  (∀ r ∈ a.cellRegions, Mapped m.dmem r.1 r.2 ∧ OffStack m S r.1 r.2 ∧ Apart r.1 r.2 a.blk (8 * a.be)) ∧
  (∃ ev tb, NttAt m.dmem a.self ev tb a.N ∧
    (∀ r ∈ nttRegions a.self ev tb a.N, OffStack m S r.1 r.2 ∧ Apart r.1 r.2 a.blk (8 * a.be))) ∧
  TablesAt m S (twiddleTables ++ [(".LCPI636_0", layersShuffleBytes)]) ∧
  TablesApart a.blk (8 * a.be) (twiddleTables ++ [(".LCPI636_0", layersShuffleBytes)]) ∧
  GotAt m S [(a.blk, 8 * a.be)] ["memcpy"] ∧
  a.N ≤ 63 ∧ a.layer + 1 < a.N ∧ a.gb < 2 ^ a.layer ∧
  a.sub < 2 ^ 64 ∧ a.nb < 2 ^ 64 ∧ a.q < 2 ^ 64 ∧ a.n < 2 ^ 64 ∧
  (a.b + 1) * a.be ≤ a.bufLen ∧ 8 * a.bufLen < 2 ^ 64 ∧
  Mapped m.dmem a.blk (8 * a.be) ∧ OffStack m S a.blk (8 * a.be) ∧
  (match a.src with
    | none => True
    | some (p, len) => p ≠ 0 ∧ NoWrap p (8 * len) ∧ len = a.bufLen ∧
        Mapped m.dmem (p + BitVec.ofNat 64 (8 * a.start)) (8 * a.be) ∧
        OffStack m S (p + BitVec.ofNat 64 (8 * a.start)) (8 * a.be) ∧
        Apart (p + BitVec.ofNat 64 (8 * a.start)) (8 * a.be) a.blk (8 * a.be))

end

/-- The radix-4 closure's return: in the block, rows `r`, `q + r`, `2q + r` and `3q + r` of lane
`l < n`, for `r < q`, are the radix-4 schedule (`runSchedule radix4Schedule`) with the block's three
twiddles on the input's; memory changed only in the block and the stack below the entry RSP; the
callee-saved registers kept; the direction flag clear. -/
def QuadPost (S : Nat) (a : QuadArgs) (m m' : MachineData) : Prop :=
  (∀ r < a.q, ∀ l < a.n, ∀ k < 4,
    kAt m'.dmem (a.blk + BitVec.ofNat 64 (8 * ((k * a.q + r) * a.n + l))) =
      (runSchedule radix4Schedule a.tws ((List.range 4).map fun i ↦
        kAt m.dmem (a.inPtr + BitVec.ofNat 64 (8 * (a.start + (i * a.q + r) * a.n + l))))).getD k 0) ∧
  SameOutside m.dmem m'.dmem (fun p ↦ InRange a.blk (8 * a.be) p ∨ scratch m S p) ∧
  Saved m m' ∧ m'.df = false

/-- **The radix-4 closure's contract**, at its label `quad`. -/
def QuadSpec [Host] (quad : Label) (S : Nat) : Prop :=
  ∀ a, SpecOrStop (Kraken.Labels.label! quad) (QuadPre S a) (QuadPost S a)

end

end ProverAsm.Commit.X64.RunLayers
