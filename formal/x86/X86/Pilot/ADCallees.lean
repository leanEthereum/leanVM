module

public import X86.Pilot.ADModel
public import X86.Pilot.PushKit
public import X86.Pilot.MallocKit
public import X86.Pilot.FieldMul
public import X86.Pilot.VecLanes
public import X86.Code.Image

/-!
# `aggregate_deferred_claims`' unproved callees: their contracts

`aggregate_deferred_claims` calls three functions no program theorem covers yet; their contracts are hypotheses of
its proof, stated here over `ADModel`:

- `EqTS`: `primitives::multilinear::eq_table_serial(r)` (`Multilinear_eq_table_serial`): a fresh vector of `2^k`
  elements, `ADModel.eqT r`; `EqT` the form `aggregate_deferred_claims` uses: the loaded image in the precondition, the
  products by `G_SPILL` (`gS`), proved in the program (`ADEqT.eqT48`).
- `RoundAD`: `aggregation::deferred::round` (`Deferred_round`): the transcript (`SampleVecModel.fsOf`) after observing
  the message and sampling, the message's two words and the challenge pushed, both tables folded into fresh blocks,
  the old ones freed.
- `HPush`: `Hints::push(name, entry)` (`Push`): the entry vector moved into stream `name` (`HintsAt`, `hPush`).

Each takes `K` bytes of stack below its return address (`MallocKit.Stk K`). Vectors are `{cap, ptr, len}` headers
(`PushKit.VecAt`); a vector's elements are `elV`. `Hints` is `Vec<(String, Vec<Vec<E>>)>`: 48-byte entries, the
name's `String` at 0 and the stream's `Vec` at 24 (`Hints::stream`'s layout).
-/

namespace X86.Pilot.ADCallees

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADModel
open X86.Pilot.SampleVecModel

@[expose] public section

/-- The `n` elements at `p`. -/
def elV (d : DataMem) (p : BitVec 64) (n : Nat) : List V :=
  (List.range n).map fun t => word128 d (p + BitVec.ofNat 64 (16 * t))

/-- A vector's elements. -/
def vecV (d : DataMem) (v : BitVec 64) : List V := elV d (ptrAt d v) (lenAt d v)

/-- A vector's block as a range (empty when the capacity is zero). -/
def blkR (d : DataMem) (v : BitVec 64) (e : Nat) : BitVec 64 × Nat := (ptrAt d v, blkAt d v e)

/-- `q` in one of the ranges. -/
def InAny (l : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop := ∃ r ∈ l, InRange r.1 r.2 q

/-- The ranges pairwise apart where both are nonempty. -/
def Sep (l : List (BitVec 64 × Nat)) : Prop := l.Pairwise fun a b => a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2

section
variable [XHostV] [AllocModel]

/-- The `G_SPILL` table at `FieldMul.tableAddr`. -/
def gOf (d : DataMem) : V := word128 d FieldMul.tableAddr

/-- **`G_SPILL`**, the reduction constant every product of the binary reads (its `.LCPI` copies and `field::mul`'s
table hold its bytes in the loaded image). -/
def gS : V := BitVec.ofNat 64 VecLanes.G1 ++ BitVec.ofNat 64 VecLanes.G0

/-- A byte of an item of the loaded image. -/
def ImgByte (q : BitVec 64) : Prop :=
  ∃ l ds a, X86.Code.image.find l = some (ds, a) ∧ InRange (Labels.label l).toBitVec (usizes ds) q

/-- The loaded image apart from the ranges: none of its bytes in one. -/
def ImgApart (R : List (BitVec 64 × Nat)) : Prop := ∀ q, ImgByte q → ¬InAny R q


/-- A block that may replace `(p0, n0)` across a call from `m`: each byte the old block's or not data memory. -/
def NewBlk (d : DataMem) (p0 : BitVec 64) (n0 : Nat) (r : BitVec 64 × Nat) : Prop :=
  ∀ i < r.2, ¬InRange p0 n0 (r.1 + BitVec.ofNat 64 i) → d.get? (r.1 + BitVec.ofNat 64 i) = none

/-! ## `eq_table_serial` -/

namespace EqTS

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def rOf (m : MachineData) : BitVec 64 := reg m .rsi
def kOf (m : MachineData) : Nat := (reg m .rdx).toNat

variable (K : Nat)

/-- **`eq_table_serial(r)`'s precondition**: `k` coordinates at `r`, `16 * 2^k < 2^63`; the output header and the
coordinates data memory, apart from each other, the registry and the stack; the `G_SPILL` table mapped. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk K m
  al : (rspOf m).toNat % 16 = 8
  k58 : kOf m ≤ 58
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W K m) (stack + K + 8)
  oG : Apart (outOf m) 24 base size
  rMap : Mapped m.dmem (rOf m) (16 * kOf m)
  rNw : NoWrap (rOf m) (16 * kOf m)
  rW : Apart (rOf m) (16 * kOf m) (W K m) (stack + K + 8)
  rO : Apart (rOf m) (16 * kOf m) (outOf m) 24
  tMap : Mapped m.dmem FieldMul.tableAddr 16
  tNw : NoWrap FieldMul.tableAddr 16
  tAl : FieldMul.tableAddr.toNat % 16 = 0
  tW : Apart FieldMul.tableAddr 16 (W K m) (stack + K + 8)

/-- **`eq_table_serial(r)`'s postcondition**: a vector of `2^k` elements, `eqT r`, in a block fresh and added to the
registry; every other byte outside the header, the registry and the stack as it was. -/
def Post (m m' : MachineData) : Prop :=
  VecAt m'.dmem (outOf m) 16 ∧ lenAt m'.dmem (outOf m) = 2 ^ kOf m ∧
    vecV m'.dmem (outOf m) = eqT (gOf m.dmem) (elV m.dmem (rOf m) (kOf m)) ∧
    Fresh m.dmem m'.dmem (ptrAt m'.dmem (outOf m)) (blkAt m'.dmem (outOf m) 16) ∧
    Adds m.dmem m'.dmem (ptrAt m'.dmem (outOf m)) (blkAt m'.dmem (outOf m) 16) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (ptrAt m'.dmem (outOf m))
      (blkAt m'.dmem (outOf m) 16) q ∨ InRange base size q ∨ InRange (W K m) (stack + K) q) ∧ Saved m m'

end EqTS

/-! ## `eq_table_serial`, as the binary runs it -/

namespace EqT

open EqTS (outOf rOf kOf)

/-- `eq_table_serial`'s reduction table (`G_SPILL`, 16 bytes). -/
def tA : BitVec 64 := (Labels.label ".LCPI.Leaves_4f5325c5.5").toBitVec

variable (K : Nat)

/-- **`eq_table_serial(r)`'s precondition**: `EqTS.Pre`, the loaded image (its reduction table `G_SPILL`), apart from
the stack, the registry and the output header; the table aligned, not wrapping; `r` apart from the registry. -/
structure Pre (m : MachineData) : Prop where
  ts : EqTS.Pre K m
  img : X86.Code.ImageLoaded m
  imgSep : ImgApart [(W K m, stack + K + 8), (base, size), (outOf m, 24)]
  tNw : NoWrap tA 16
  tAl : tA.toNat % 16 = 0
  tG : Apart tA 16 base size
  rG : Apart (rOf m) (16 * kOf m) base size

/-- **`eq_table_serial(r)`'s postcondition**: `EqTS.Post` with the products by `G_SPILL`. -/
def Post (m m' : MachineData) : Prop :=
  VecAt m'.dmem (outOf m) 16 ∧ lenAt m'.dmem (outOf m) = 2 ^ kOf m ∧
    vecV m'.dmem (outOf m) = eqT gS (elV m.dmem (rOf m) (kOf m)) ∧
    Fresh m.dmem m'.dmem (ptrAt m'.dmem (outOf m)) (blkAt m'.dmem (outOf m) 16) ∧
    Adds m.dmem m'.dmem (ptrAt m'.dmem (outOf m)) (blkAt m'.dmem (outOf m) 16) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (ptrAt m'.dmem (outOf m))
      (blkAt m'.dmem (outOf m) 16) q ∨ InRange base size q ∨ InRange (W K m) (stack + K) q) ∧ Saved m m'

end EqT

/-! ## `round` -/

namespace RoundAD

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def msOf (m : MachineData) : BitVec 64 := reg m .rsi
def csOf (m : MachineData) : BitVec 64 := reg m .rdx
def uOf (m : MachineData) : BitVec 64 := reg m .rcx
def mOf (m : MachineData) : BitVec 64 := reg m .r8

/-- The four vectors' headers. -/
def hdrs (m : MachineData) : List (BitVec 64) := [msOf m, csOf m, uOf m, mOf m]

/-- Their blocks at `m`. -/
def blks (m : MachineData) : List (BitVec 64 × Nat) := (hdrs m).map fun v => blkR m.dmem v 16

/-- The message and the challenge. -/
def msg (m : MachineData) : V × V := roundMsg gS (vecV m.dmem (uOf m)) (vecV m.dmem (mOf m))
def smp (m : MachineData) : Fs × V := sampleV (obs (obs (fsOf m.dmem (selfOf m)) (msg m).1) (msg m).2)

variable (K : Nat)

/-- **`round`'s precondition**: no challenge held, at most four scalars pending; the state (232 bytes), the four
headers and their blocks data memory, pairwise apart, apart from the registry and the stack; `m` at least as long as
`u`'s pairs; the pushes' capacities far from overflow; the round constants and `G_SPILL` mapped. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk K m
  al : (rspOf m).toNat % 16 = 8
  ground : (fsOf m.dmem (selfOf m)).ground = none
  pend : (fsOf m.dmem (selfOf m)).pend.toNat ≤ 4
  sMap : Mapped m.dmem (selfOf m) 232
  sNw : NoWrap (selfOf m) 232
  vec : ∀ v ∈ hdrs m, VecAt m.dmem v 16
  hMap : ∀ v ∈ hdrs m, Mapped m.dmem v 24 ∧ NoWrap v 24
  sep : Sep ((selfOf m, 232) :: (hdrs m).map (fun v => (v, 24)) ++ blks m ++ [(W K m, stack + K + 8), (base, size)])
  len : 2 * (lenAt m.dmem (uOf m) / 2) ≤ lenAt m.dmem (mOf m)
  fit : lenAt m.dmem (msOf m) + 2 < 2 ^ 56 ∧ lenAt m.dmem (csOf m) + 1 < 2 ^ 56
  rcAt : BytesAt m.dmem (KeccakF.tbl KeccakF.rcL) KeccakF.rcBytes
  tMap : Mapped m.dmem FieldMul.tableAddr 16
  tAl : FieldMul.tableAddr.toNat % 16 = 0
  /-- The loaded image (Keccak's tables, `G_SPILL`'s copies), apart from what `round` writes, its tables aligned. -/
  img : X86.Code.ImageLoaded m
  imgSep : ImgApart ((selfOf m, 232) :: (hdrs m).map (fun v => (v, 24)) ++ blks m ++
    [(W K m, stack + K + 8), (base, size)])
  tbl : ∀ l ∈ [".LCPI.Leaves_4f5325c5.5", ".LCPI.Leaves_4f5325c5.5"], NoWrap (Labels.label l).toBitVec 16 ∧
    (Labels.label l).toBitVec.toNat % 16 = 0

/-- **`round`'s postcondition**: the state after observing `(g1, g_inf)` and sampling `c`; `[g1, g_inf]` appended to
the messages, `c` to the challenges, `u` and `m` each `foldT` at `c`, all four still vectors whose blocks are their old
ones or bytes that were not data memory; every byte outside the state, the headers, the old blocks, the registry, the
stack and bytes not data memory as it was; data memory outside the old blocks kept. -/
def Post (m m' : MachineData) : Prop :=
  fsOf m'.dmem (selfOf m) = (smp m).1 ∧
    (∀ v ∈ hdrs m, VecAt m'.dmem v 16 ∧ NewBlk m.dmem (ptrAt m.dmem v) (blkAt m.dmem v 16) (blkR m'.dmem v 16)) ∧
    vecV m'.dmem (msOf m) = vecV m.dmem (msOf m) ++ [(msg m).1, (msg m).2] ∧
    vecV m'.dmem (csOf m) = vecV m.dmem (csOf m) ++ [(smp m).2] ∧
    vecV m'.dmem (uOf m) = foldT gS (vecV m.dmem (uOf m)) (smp m).2 ∧
    vecV m'.dmem (mOf m) = foldT gS (vecV m.dmem (mOf m)) (smp m).2 ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (selfOf m) 232 q ∨ InAny ((hdrs m).map fun v => (v, 24)) q ∨
      InAny (blks m) q ∨ InRange base size q ∨ InRange (W K m) (stack + K) q ∨ m.dmem.get? q = none) ∧
    SavedOut m m' (InAny (blks m))

end RoundAD

/-! ## `Hints::push` -/

/-- A stream: its name's bytes and its entries. -/
abbrev Strm := List UInt8 × List (List V)

/-- `Hints::push(name, e)`: `e` appended to stream `name`, a new stream at the end if there is none. -/
def hPush (hs : List Strm) (name : List UInt8) (e : List V) : List Strm :=
  match hs.findIdx? (·.1 == name) with
  | some i => hs.modify i fun s => (s.1, s.2 ++ [e])
  | none => hs ++ [(name, [e])]

/-- Entry `i` of the hints at `v`. -/
def hEnt (d : DataMem) (v : BitVec 64) (i : Nat) : BitVec 64 := ptrAt d v + BitVec.ofNat 64 (48 * i)
/-- Entry `j` of stream `i`. -/
def sEnt (d : DataMem) (v : BitVec 64) (i j : Nat) : BitVec 64 :=
  ptrAt d (hEnt d v i + BitVec.ofNat 64 24) + BitVec.ofNat 64 (24 * j)

/-- The bytes at `p`. -/
def bytesAt (d : DataMem) (p : BitVec 64) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => ((d.get? (p + BitVec.ofNat 64 i)).getD 0)

/-- **The hints at `v` are `hs`**: a vector of 48-byte entries, one per stream; entry `i`'s name a byte vector holding
the name, its stream a vector of 24-byte entries, entry `j` a vector of elements holding the entry. -/
def HintsAt (d : DataMem) (v : BitVec 64) (hs : List Strm) : Prop :=
  VecAt d v 48 ∧ lenAt d v = hs.length ∧ ∀ i (hi : i < hs.length),
    VecAt d (hEnt d v i) 1 ∧ bytesAt d (ptrAt d (hEnt d v i)) (lenAt d (hEnt d v i)) = hs[i].1 ∧
    VecAt d (hEnt d v i + BitVec.ofNat 64 24) 24 ∧ lenAt d (hEnt d v i + BitVec.ofNat 64 24) = hs[i].2.length ∧
    ∀ j (hj : j < hs[i].2.length), VecAt d (sEnt d v i j) 16 ∧ vecV d (sEnt d v i j) = hs[i].2[j]

/-- The blocks the hints at `v` own (`ns` streams, `es i` entries in stream `i`). -/
def hBlks (d : DataMem) (v : BitVec 64) (ns : Nat) (es : Nat → Nat) : List (BitVec 64 × Nat) :=
  blkR d v 48 :: (List.range ns).flatMap fun i =>
    blkR d (hEnt d v i) 1 :: blkR d (hEnt d v i + BitVec.ofNat 64 24) 24 ::
    (List.range (es i)).map fun j => blkR d (sEnt d v i j) 16

/-- The hints' blocks for `hs`. -/
def hBlksOf (d : DataMem) (v : BitVec 64) (hs : List Strm) : List (BitVec 64 × Nat) :=
  hBlks d v hs.length fun i => (hs.getD i ([], [])).2.length

namespace HPush

def hOf (m : MachineData) : BitVec 64 := reg m .rdi
def nmOf (m : MachineData) : BitVec 64 := reg m .rsi
def nlOf (m : MachineData) : Nat := (reg m .rdx).toNat
def eOf (m : MachineData) : BitVec 64 := reg m .rcx
def nameOf (m : MachineData) : List UInt8 := bytesAt m.dmem (nmOf m) (nlOf m)

variable (K : Nat)

/-- **`Hints::push`'s precondition**: the hints at `RDI` are `hs`, their blocks and header pairwise apart; the name's
bytes and the entry's header data memory; the entry a vector whose block is apart from the hints' and the stack; the
name short and the counts far from overflow. -/
structure Pre (hs : List Strm) (m : MachineData) : Prop where
  stk : Stk K m
  al : (rspOf m).toNat % 16 = 8
  hints : HintsAt m.dmem (hOf m) hs
  sep : Sep ((hOf m, 24) :: (eOf m, 24) :: (nmOf m, nlOf m) :: blkR m.dmem (eOf m) 16 :: hBlksOf m.dmem (hOf m) hs ++
    [(W K m, stack + K + 8), (base, size)])
  hMap : Mapped m.dmem (hOf m) 24 ∧ NoWrap (hOf m) 24
  eMap : Mapped m.dmem (eOf m) 24 ∧ NoWrap (eOf m) 24
  nMap : Mapped m.dmem (nmOf m) (nlOf m) ∧ NoWrap (nmOf m) (nlOf m)
  evec : VecAt m.dmem (eOf m) 16
  fit : nlOf m < 2 ^ 32 ∧ hs.length < 2 ^ 32 ∧ ∀ s ∈ hs, s.2.length < 2 ^ 32

/-- **`Hints::push`'s postcondition**: the hints are `hPush hs name e` (`e` the entry's elements), their blocks the
old ones, the entry's or bytes that were not data memory, pairwise apart; every byte outside the hints' header and
blocks, the registry, the stack and bytes not data memory as it was; data memory outside the old blocks kept. -/
def Post (hs : List Strm) (m m' : MachineData) : Prop :=
  HintsAt m'.dmem (hOf m) (hPush hs (nameOf m) (vecV m.dmem (eOf m))) ∧
    Sep ((hOf m, 24) :: hBlksOf m'.dmem (hOf m) (hPush hs (nameOf m) (vecV m.dmem (eOf m)))) ∧
    (∀ r ∈ hBlksOf m'.dmem (hOf m) (hPush hs (nameOf m) (vecV m.dmem (eOf m))),
      ∀ i < r.2, InAny (blkR m.dmem (eOf m) 16 :: hBlksOf m.dmem (hOf m) hs) (r.1 + BitVec.ofNat 64 i) ∨
        m.dmem.get? (r.1 + BitVec.ofNat 64 i) = none) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (hOf m) 24 q ∨ InAny (hBlksOf m.dmem (hOf m) hs) q ∨
      InRange base size q ∨ InRange (W K m) (stack + K) q ∨ m.dmem.get? q = none) ∧
    SavedOut m m' (InAny (hBlksOf m.dmem (hOf m) hs))

end HPush

end

end

end X86.Pilot.ADCallees
