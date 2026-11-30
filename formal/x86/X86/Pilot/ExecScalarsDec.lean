module

public import X86.Pilot.ExecScalarsModel
public import X86.Pilot.ExecPages
public import X86.Pilot.MallocKit

/-!
# `cpu::execute::execute_scalars`: the decoder

The model's state (`ExecScalarsModel`) read from the binary's memory. Layouts (bytes):

- `Program` at `P`: `prog: Vec<Op>` (ptr 8, len 16), `hints: Vec<(u32, Vec<RHint>)>` (ptr 32, len 40), `main_frame`
  (`u32` at 96). An `Op` is 40 bytes: the tag byte (`Xor` 0 to `Keccak` 5) at 0, `DerefMode` at 1, `u32`s at 4, 8, 12
  (`a b c`, `o1 o2 o3`, `oc od of`), `Set`'s `o` at 4 and `k` at 8. A hint entry is 32 bytes: its `pc` (`u32`) at 0,
  its `Vec<RHint>` (ptr 16, len 24); an `RHint` is 40 bytes.
- `Mem` at `M` (`ExecPages`): the pages (ptr 8, len 16; a cell 24 bytes: word, count `u32` at 16, state byte at 20),
  `links: WordMap` at 24, `chains` at 56, `edges` at 80 (`Vec<(u32, u32)>`), `unwritten_reads` at 104 (`Vec<u32>`),
  `used` at 128, `counts` (`u32`) at 136.
- `Advice` at `A`: `next: Vec<usize>` at 0, `witness` (ptr 24, len 32), `next_free` (`u32`) at 40.
- `Trace` at `T`: `rows: [Vec<u32>; 6]` at `24 t`, `bytecode_count: Vec<u32>` at 144, `counts` at 168.
- The `GPow` by its own decoder (`GRep`), as the semantics is the other contracts'.

Past the pages a cell is `Cell::UNWRITTEN`, as `Mem::cell` reads it; past a vector's length an element is zero and past
a map's size a slot empty, so the decoders read only the headers and the blocks.
-/

namespace X86.Pilot.ExecScalarsDec

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.ExecScalarsModel

@[expose] public section

/-- A `u32` at `a`. -/
def u32 (d : DataMem) (a : BitVec 64) : Nat := (wordN d a 4).toNat

/-- `a + o`. -/
def at' (a : BitVec 64) (o : Nat) : BitVec 64 := a + BitVec.ofNat 64 o

/-- The cell at `a`. -/
def cellOf (d : DataMem) (a : BitVec 64) : CellW :=
  ⟨(word d a, word d (at' a 8)), u32 d (at' a 16), (wordN d (at' a 20) 1).toNat⟩

/-- Element `i` of a `Vec<(u32, u32)>`'s block at `p` of length `n`, zero past it. -/
def pairAt (d : DataMem) (p : BitVec 64) (n i : Nat) : Nat × Nat :=
  if i < n then (u32 d (at' p (8 * i)), u32 d (at' p (8 * i + 4))) else (0, 0)

/-- A `WordMap` at `h`, its slots past its size empty. -/
def mapOf (d : DataMem) (h : BitVec 64) : GPowX.St :=
  (fun j => if j < GPowX.mN d h then GetOrInsert.view d (GPowX.mP d h) j else none, GPowX.mN d h, GPowX.mL d h)

/-- The first `n` `u32`s from `p`. -/
def u32s (d : DataMem) (p : BitVec 64) (n : Nat) : List Nat := (List.range n).map fun i => u32 d (at' p (4 * i))

/-- **The memory** at `M`. -/
def memOf (d : DataMem) (M : BitVec 64) : MemW where
  cell c := if c / 65536 < lenAt d M then cellOf d (cellAddr d M c) else .unw
  used := usedAt d M
  counts := u32 d (at' M 136)
  links := mapOf d (at' M 24)
  chains := pairAt d (ptrAt d (at' M 56)) (lenAt d (at' M 56))
  nch := lenAt d (at' M 56)
  edges := pairAt d (ptrAt d (at' M 80)) (lenAt d (at' M 80))
  ned := lenAt d (at' M 80)
  unread := u32s d (ptrAt d (at' M 104)) (lenAt d (at' M 104))

/-- **The advice** at `A`. -/
def advOf (d : DataMem) (A : BitVec 64) : AdvW where
  nextFree := u32 d (at' A 40)
  next i := if i < lenAt d A then (word d (at' (ptrAt d A) (8 * i))).toNat else 0

/-- **The trace** at `T`. -/
def trOf (d : DataMem) (T : BitVec 64) : TrW where
  rows t := if t < 6 then u32s d (ptrAt d (at' T (24 * t))) (lenAt d (at' T (24 * t))) else []
  bc i := if i < lenAt d (at' T 144) then u32 d (at' (ptrAt d (at' T 144)) (4 * i)) else 0

/-- A `KECCAK`'s record at `a`: the offsets the `u32`s from 4, the flags bytes 2 and 3, the output cells byte 1. -/
def kopOf (d : DataMem) (a : BitVec 64) : KOp :=
  ⟨fun i => u32 d (at' a (4 + 4 * i)), (wordN d (at' a 2) 1).toNat, (wordN d (at' a 3) 1).toNat,
    (wordN d (at' a 1) 1).toNat⟩

/-- The instruction at `a`. -/
def opOf (d : DataMem) (a : BitVec 64) : OpW :=
  let t := (wordN d a 1).toNat
  let u4 := u32 d (at' a 4)
  let u8 := u32 d (at' a 8)
  let u12 := u32 d (at' a 12)
  if t = 0 then .xor u4 u8 u12
  else if t = 1 then .mul u4 u8 u12
  else if t = 2 then .set u4 (word d (at' a 8), word d (at' a 16))
  else if t = 3 then .deref u4 u8 u12 (wordN d (at' a 1) 1).toNat
  else if t = 4 then .jump u4 u8 u12
  else .keccak (kopOf d a)

/-- The program's hint entries: entry `j` at `hp + 32 j`. -/
def hpOf (d : DataMem) (P : BitVec 64) : BitVec 64 := word d (at' P 32)
def hnOf (d : DataMem) (P : BitVec 64) : Nat := (word d (at' P 40)).toNat
def hEnt (d : DataMem) (P : BitVec 64) (j : Nat) : BitVec 64 := at' (hpOf d P) (32 * j)

/-- The last entry at `pc` among the first `n` (the table keeps the last, `hints[hpc] = hs` in order). -/
def lastAt (d : DataMem) (P : BitVec 64) (pc : Nat) : Nat → Option Nat
  | 0 => none
  | n + 1 => if u32 d (hEnt d P n) = pc then some n else lastAt d P pc n

/-- The hints of a slice `(ptr, len)`: their addresses. -/
def hintList (p : BitVec 64) (n : Nat) : List (BitVec 64) := (List.range n).map fun i => at' p (40 * i)

/-- **The program** at `P`. -/
def ctxOf (d : DataMem) (P : BitVec 64) : Ctx where
  nops := (word d (at' P 16)).toNat
  op i := opOf d (at' (word d (at' P 8)) (40 * i))
  hints pc := match lastAt d P pc (hnOf d P) with
    | some j => hintList (word d (at' (hEnt d P j) 16)) (word d (at' (hEnt d P j) 24)).toNat
    | none => []
  mainFrame := u32 d (at' P 96)

/-- The `GPow`'s representation, from its contracts: its decoder, its invariant, its blocks, each read only from its
96 bytes (the struct, `baby` at 88 too) and its blocks (`congr`). -/
structure GRep (S : Sem) where
  dec : DataMem → BitVec 64 → S.G
  ok : DataMem → BitVec 64 → Prop
  blk : DataMem → BitVec 64 → List (BitVec 64 × Nat)
  congr : ∀ d d' g, (∀ i < 96, d'.get? (g + BitVec.ofNat 64 i) = d.get? (g + BitVec.ofNat 64 i)) →
    (∀ b ∈ blk d g, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) →
    dec d' g = dec d g ∧ (ok d' g ↔ ok d g) ∧ blk d' g = blk d g
  own : ∀ d g, ok d g → ∀ b ∈ blk d g, Mapped d b.1 b.2 ∧ NoWrap b.1 b.2

variable [AllocModel]

/-- A vector's block, empty when it has none. -/
def vblk (d : DataMem) (v : BitVec 64) (e : Nat) : BitVec 64 × Nat := (ptrAt d v, blkAt d v e)

/-- **The `Mem`'s blocks** at `M`: its pages, the page array, the links' table, `chains`, `edges`,
`unwritten_reads`. -/
def memBlocks (d : DataMem) (M : BitVec 64) : List (BitVec 64 × Nat) :=
  (List.range (lenAt d M)).map (fun j => (pptr d M j, 1572864)) ++
    [vblk d M 24, (GPowX.mP d (at' M 24), 24 * GPowX.mN d (at' M 24)), vblk d (at' M 56) 8, vblk d (at' M 80) 8,
      vblk d (at' M 104) 4]

/-- The other blocks the loop owns, with the frame at `F`: `next`, the bytecode counts, the hints table (`16 * B`
bytes at frame word 0), the trace's six rows, the `GPow`'s. -/
def othBlocks {S : Sem} (GR : GRep S) (d : DataMem) (F : BitVec 64) (nops : Nat) : List (BitVec 64 × Nat) :=
  [vblk d (at' F 912) 8, vblk d (at' F 880) 4, (word d F, 16 * nops)] ++
    (List.range 6).map (fun t => vblk d (at' F (736 + 24 * t)) 4) ++ GR.blk d (at' F 640)

/-- **The blocks the loop owns**: the `Mem`'s (at frame offset 272) and the others. -/
def blocks {S : Sem} (GR : GRep S) (d : DataMem) (F : BitVec 64) (nops : Nat) : List (BitVec 64 × Nat) :=
  memBlocks d (at' F 272) ++ othBlocks GR d F nops

/-- Blocks apart, empty ones aside. -/
def apartL (l : List (BitVec 64 × Nat)) : Prop :=
  l.Pairwise fun a b => a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2

/-- **The representation** at frame `F`: each structure owns its blocks, the blocks apart from each other, from the
stack window `(W0, nW)`, from the allocator's registry and from the entry's data memory; the links' table at most
half full, as `WordMap::get` needs to end; each row's capacity at most `2 len + 58` (`grow_amortized` for at most
29 more `u32`s). -/
structure Rep {S : Sem} (GR : GRep S) (m0 : MachineData) (W0 : BitVec 64) (nW : Nat) (d : DataMem) (F : BitVec 64)
    (nops ns : Nat) : Prop where
  pages : PagesAt d (at' F 272)
  used : UsedOk d (at' F 272)
  links : GPowX.MapOk d (at' F 296)
  chains : VecAt d (at' F 328) 8
  edges : VecAt d (at' F 352) 8
  unread : VecAt d (at' F 376) 4
  g : GR.ok d (at' F 640)
  next : VecAt d (at' F 912) 8
  nextLen : lenAt d (at' F 912) = ns
  rows : ∀ t < 6, VecAt d (at' F (736 + 24 * t)) 4
  bc : VecAt d (at' F 880) 4
  bcLen : lenAt d (at' F 880) = nops
  hints : word d (at' F 440) ≠ 0 ∧ live d (word d F) = some (16 * nops) ∧ Mapped d (word d F) (16 * nops) ∧
    NoWrap (word d F) (16 * nops)
  apart : apartL (blocks GR d F nops)
  win : ∀ b ∈ blocks GR d F nops, b.2 ≠ 0 → Apart b.1 b.2 W0 nW
  fresh : ∀ b ∈ blocks GR d F nops, ∀ i < b.2, m0.dmem.get? (b.1 + BitVec.ofNat 64 i) = none
  own : ∀ b ∈ blocks GR d F nops, b.2 ≠ 0 → Mapped d b.1 b.2 ∧ NoWrap b.1 b.2
  half : GPowX.mN d (at' F 296) ≠ 0 →
    2 ≤ GPowX.mN d (at' F 296) ∧ GPowX.mL d (at' F 296) < GPowX.mN d (at' F 296)
  gh : ∀ b ∈ blocks GR d F nops, b.2 ≠ 0 → Apart b.1 b.2 base size
  glive : ∀ b ∈ GR.blk d (at' F 640), b.2 ≠ 0 → live d b.1 = some b.2
  rcap : ∀ t < 6, capAt d (at' F (736 + 24 * t)) ≤ 2 * lenAt d (at' F (736 + 24 * t)) + 58

/-- `othBlocks` with the hints table at `tp`. -/
def othBlocksT {S : Sem} (GR : GRep S) (d : DataMem) (F tp : BitVec 64) (nops : Nat) : List (BitVec 64 × Nat) :=
  [vblk d (at' F 912) 8, vblk d (at' F 880) 4, (tp, 16 * nops)] ++
    (List.range 6).map (fun t => vblk d (at' F (736 + 24 * t)) 4) ++ GR.blk d (at' F 640)

/-- `blocks` with the hints table at `tp`. -/
def blocksT {S : Sem} (GR : GRep S) (d : DataMem) (F tp : BitVec 64) (nops : Nat) : List (BitVec 64 × Nat) :=
  memBlocks d (at' F 272) ++ othBlocksT GR d F tp nops

/-- **`Rep` with the hints table at `tp`** rather than at frame word 0 (the end, which `B = 1` reaches before the
table's pointer is stored). -/
structure RepT {S : Sem} (GR : GRep S) (m0 : MachineData) (W0 : BitVec 64) (nW : Nat) (d : DataMem) (F tp : BitVec 64)
    (nops ns : Nat) : Prop where
  pages : PagesAt d (at' F 272)
  used : UsedOk d (at' F 272)
  links : GPowX.MapOk d (at' F 296)
  chains : VecAt d (at' F 328) 8
  edges : VecAt d (at' F 352) 8
  unread : VecAt d (at' F 376) 4
  g : GR.ok d (at' F 640)
  next : VecAt d (at' F 912) 8
  nextLen : lenAt d (at' F 912) = ns
  rows : ∀ t < 6, VecAt d (at' F (736 + 24 * t)) 4
  bc : VecAt d (at' F 880) 4
  bcLen : lenAt d (at' F 880) = nops
  hints : word d (at' F 440) ≠ 0 ∧ live d tp = some (16 * nops) ∧ Mapped d tp (16 * nops) ∧ NoWrap tp (16 * nops)
  apart : apartL (blocksT GR d F tp nops)
  win : ∀ b ∈ blocksT GR d F tp nops, b.2 ≠ 0 → Apart b.1 b.2 W0 nW
  fresh : ∀ b ∈ blocksT GR d F tp nops, ∀ i < b.2, m0.dmem.get? (b.1 + BitVec.ofNat 64 i) = none
  own : ∀ b ∈ blocksT GR d F tp nops, b.2 ≠ 0 → Mapped d b.1 b.2 ∧ NoWrap b.1 b.2
  half : GPowX.mN d (at' F 296) ≠ 0 →
    2 ≤ GPowX.mN d (at' F 296) ∧ GPowX.mL d (at' F 296) < GPowX.mN d (at' F 296)
  gh : ∀ b ∈ blocksT GR d F tp nops, b.2 ≠ 0 → Apart b.1 b.2 base size
  glive : ∀ b ∈ GR.blk d (at' F 640), b.2 ≠ 0 → live d b.1 = some b.2
  rcap : ∀ t < 6, capAt d (at' F (736 + 24 * t)) ≤ 2 * lenAt d (at' F (736 + 24 * t)) + 58

omit [AllocModel] in
theorem blocks_T {S : Sem} (GR : GRep S) (d : DataMem) (F : BitVec 64) (n : Nat) :
    blocks GR d F n = blocksT GR d F (word d F) n := rfl

theorem Rep.toT {S : Sem} {GR : GRep S} {m0 : MachineData} {W0 : BitVec 64} {nW : Nat} {d : DataMem}
    {F : BitVec 64} {n ns : Nat} (h : Rep GR m0 W0 nW d F n ns) : RepT GR m0 W0 nW d F (word d F) n ns :=
  ⟨h.pages, h.used, h.links, h.chains, h.edges, h.unread, h.g, h.next, h.nextLen, h.rows, h.bc, h.bcLen, h.hints,
    h.apart, h.win, h.fresh, h.own, h.half, h.gh, h.glive, h.rcap⟩

end

end X86.Pilot.ExecScalarsDec
