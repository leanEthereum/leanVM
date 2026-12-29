module

public import ProverAsm.Bus.X64.LayoutTables.Linked
public import Elf.X64.Sym.Cfg.RtKeep
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.Bus.Layout
public import Bridge.ProverAsm.Statement.RawVec
public import Bridge.ProverAsm.Statement.Tables
public import Common.Clmul.Rust
public import ProverAsm.Model.Layout.Verifier.Tables
public import ProverX64V3Clmul.Execute.FormatContract

/-!
# The contracts of `verifier::layout::tables` and its callees

`verifier::layout::tables() -> Vec<Table>` and the verifier's code it calls (`Code/Verifier`, ingested as
component C13), each stated against the Rust-shaped model of `Model/Layout/Verifier` (`tablesRs`, `col`,
`FormRs.add`, ...). The field `E` is the verifier's `verifier::field::E`, three `u64` limbs `c0`, `c1`, `c2` at
`0`, `8`, `16`, the model's `E` (`Spec/Field.lean`). Its product `<E as Mul>::mul` is the verifier's own portable
code (`verifier::field::clmul`, integer and `vpmuludq` multiplies of masked words), not the prover's
`primitives::field` product (`pclmulqdq`, inlined): the two share no machine code.

The layouts, read off the pinned assembly (`col`, `drop_glue::<Table>`, `drop_glue::<Flushes>`, `tables`'s
return):

| type | bytes | fields |
| --- | --- | --- |
| `E` | 24 | `c0` 0, `c1` 8, `c2` 16 |
| `Vec<T>`, `String` | 24 | capacity 0, pointer 8, length 16 |
| `Form` (`BTreeMap<Vec<usize>, E>`) | 24 | the root node (`0` for none) 0, the root's height 8, the length 16 |
| `LeafNode<Vec<usize>, E>` | 544 | `parent` 0, `keys` 8 (24 each, eleven), `vals` 272 (24 each), `parent_idx` 536 (`u16`), `len` 538 (`u16`) |
| `InternalNode<Vec<usize>, E>` | 640 | the leaf's fields, `edges` 544 (8 each, twelve) |
| `Flushes` | 48 | `push` 0, `pull` 24 (each a `Vec<Vec<Form>>`) |
| `Table` | 104 | `columns` 0 (`Vec<String>`), `padding` 24 (`Vec<E>`), `flushes` 48, `opcode` 96 |

A `Form`'s memory is its tree of nodes (`Node`): each node's address, its keys (each a `Vec<usize>` with its
buffer) and values, and its children. The model's form is the tree's entries in order (`Node.entries`); the
blocks the form owns are its nodes and its keys' buffers (`Node.blocks`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutTables

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Model.Layout.Verifier
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)

/-! ## `Vec` -/

/-- A `Vec`'s or `String`'s capacity and buffer. -/
structure Buf where
  cap : Nat
  ptr : BitVec 64

/-- The block a buffer of elements of `size` bytes owns: none for capacity `0`. -/
def Buf.block (b : Buf) (size : Nat) : List (BitVec 64 × Nat) :=
  if b.cap = 0 then [] else [(b.ptr, size * b.cap)]

/-- A `Vec` at `a` with buffer `b` and `len ≤` capacity elements, the buffer nonzero and 8-byte aligned. -/
def VecHdrAt (d : DataMem) (a : BitVec 64) (b : Buf) (len : Nat) : Prop :=
  UsizeAt d a b.cap ∧ UsizeAt d (off a 8) b.ptr.toNat ∧ UsizeAt d (off a 16) len ∧ len ≤ b.cap ∧
    b.cap < 2 ^ 63 ∧ b.ptr ≠ 0 ∧ b.ptr.toNat % 8 = 0

/-- A `Vec<usize>` at `a` holding `xs`, in the buffer `b`. -/
def UsizesAt (d : DataMem) (a : BitVec 64) (b : Buf) (xs : List Nat) : Prop :=
  VecHdrAt d a b xs.length ∧ ∀ i (h : i < xs.length), UsizeAt d (off b.ptr (8 * i)) xs[i]

/-- A `String` at `a` holding `s`, in the buffer `b`. -/
def StringAt (d : DataMem) (a : BitVec 64) (b : Buf) (s : String) : Prop :=
  UsizeAt d a b.cap ∧ UsizeAt d (off a 8) b.ptr.toNat ∧ UsizeAt d (off a 16) s.utf8ByteSize ∧
    s.utf8ByteSize ≤ b.cap ∧ b.cap < 2 ^ 63 ∧ b.ptr ≠ 0 ∧ BytesAt d b.ptr s.toUTF8.toList

/-! ## `Form` -/

/-- A `BTreeMap<Vec<usize>, E>` node: its address, its keys (each its buffer, its monomial) and values, and its
children (none for a leaf). -/
inductive Node where
  | mk (addr : BitVec 64) (keys : List (Buf × List Nat × E)) (edges : List Node)

namespace Node

def addr : Node → BitVec 64
  | mk a _ _ => a

/-- `c₀ ++ k₀ :: c₁ ++ k₁ :: … ++ cₙ`: children's entries around the keys; a leaf's, its keys. -/
def weave {α : Type} : List (List α) → List α → List α
  | c :: cs, k :: ks => c ++ k :: weave cs ks
  | [], ks => ks
  | cs, [] => cs.flatten

/-- The node's entries in key order. -/
def entries : Node → List (List Nat × E)
  | mk _ keys edges => weave (edges.attach.map fun ⟨c, _⟩ ↦ c.entries) (keys.map (·.2))

/-- The node's bytes: a leaf's 544, an internal node's 640. -/
def size (edges : List Node) : Nat := if edges = [] then 544 else 640

/-- The blocks the subtree owns: its nodes and its keys' buffers. -/
def blocks : Node → List (BitVec 64 × Nat)
  | mk a keys edges => (a, size edges) :: keys.flatMap (·.1.block 8) ++
      (edges.attach.map fun ⟨c, _⟩ ↦ c.blocks).flatten

end Node

/-- The node `n` at height `h`, its parent `par` (its address and the edge's index, none for the root): at most
eleven keys, `len`, `parent` and (below the root) `parent_idx`; each key a `Vec<usize>` holding its monomial,
each value its coefficient; a leaf at height `0`, otherwise one more child than keys, each at its edge, at
height `h - 1`. -/
def NodeAt (d : DataMem) (h : Nat) (par : Option (BitVec 64 × Nat)) : Node → Prop
  | .mk a keys edges =>
    keys.length ≤ 11 ∧ WordAt d (off a 538) 2 keys.length ∧
    (match par with
      | none => UsizeAt d a 0
      | some (p, j) => UsizeAt d a p.toNat ∧ WordAt d (off a 536) 2 j) ∧
    (∀ i (hi : i < keys.length),
      UsizesAt d (off a (8 + 24 * i)) keys[i].1 keys[i].2.1 ∧ EsAt d (off a (272 + 24 * i)) [keys[i].2.2]) ∧
    (h = 0 → edges = []) ∧
    (0 < h → edges.length = keys.length + 1 ∧
      ∀ j (hj : j < edges.length), UsizeAt d (off a (544 + 8 * j)) edges[j].addr.toNat ∧
        NodeAt d (h - 1) (some (a, j)) edges[j])
termination_by n => n
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem hj)
  simp only [Node.mk.sizeOf_spec]
  omega

/-- **A `Form` at `a` holding `f`**, its tree `n` (none for an empty map): the root and its height, the length,
and the tree's entries `f`'s terms. -/
def FormAt (d : DataMem) (a : BitVec 64) (f : FormRs) : Option Node → Prop
  | none => UsizeAt d a 0 ∧ UsizeAt d (off a 16) 0 ∧ f.terms = []
  | some n => ∃ h, UsizeAt d a n.addr.toNat ∧ UsizeAt d (off a 8) h ∧ UsizeAt d (off a 16) f.terms.length ∧
      NodeAt d h none n ∧ n.entries = f.terms

/-- A subtree whose every node has at least five keys, as every node below a `BTreeMap`'s root has (`MIN_LEN`:
an insertion splits a full node of eleven keys and the key going in into halves of five and six keys). -/
inductive Node.Full : Node → Prop
  | mk (a : BitVec 64) (keys : List (Buf × List Nat × E)) (edges : List Node) :
      5 ≤ keys.length → (∀ c ∈ edges, Node.Full c) → Node.Full (.mk a keys edges)

/-- **A tree's occupancy**: an internal root has a key, and every node below the root at least five
(`Node.Full`). A tree of height `2` so has at least `71` entries (`heights_of_occupied`). -/
def Occupied : Option Node → Prop
  | none => True
  | some (.mk _ keys edges) => (edges ≠ [] → keys ≠ []) ∧ ∀ c ∈ edges, c.Full

/-- The blocks a form owns. -/
def formBlocks : Option Node → List (BitVec 64 × Nat)
  | none => []
  | some n => n.blocks

/-- A `Vec<Form>`'s memory: its buffer and each form's tree. -/
structure FormsShape where
  buf : Buf
  forms : List (Option Node)

def FormsShape.blocks (s : FormsShape) : List (BitVec 64 × Nat) :=
  s.buf.block 24 ++ s.forms.flatMap formBlocks

/-- A `Vec<Form>` at `a` holding `fs`. -/
def FormsAt (d : DataMem) (a : BitVec 64) (fs : List FormRs) (s : FormsShape) : Prop :=
  VecHdrAt d a s.buf fs.length ∧ s.forms.length = fs.length ∧
    ∀ i (h : i < fs.length) (h' : i < s.forms.length), FormAt d (off s.buf.ptr (24 * i)) fs[i] s.forms[i]

/-- A `Vec<Vec<Form>>`'s memory. -/
structure FormssShape where
  buf : Buf
  rows : List FormsShape

def FormssShape.blocks (s : FormssShape) : List (BitVec 64 × Nat) :=
  s.buf.block 24 ++ s.rows.flatMap FormsShape.blocks

/-- A `Vec<Vec<Form>>` at `a` holding `fss`. -/
def FormssAt (d : DataMem) (a : BitVec 64) (fss : List (List FormRs)) (s : FormssShape) : Prop :=
  VecHdrAt d a s.buf fss.length ∧ s.rows.length = fss.length ∧
    ∀ i (h : i < fss.length) (h' : i < s.rows.length), FormsAt d (off s.buf.ptr (24 * i)) fss[i] s.rows[i]

/-- A `Flushes`' memory: its pushes' and its pulls'. -/
structure FlushesShape where
  push : FormssShape
  pull : FormssShape

def FlushesShape.blocks (s : FlushesShape) : List (BitVec 64 × Nat) := s.push.blocks ++ s.pull.blocks

/-- A `Flushes` at `a` holding `f`. -/
def FlushesAt (d : DataMem) (a : BitVec 64) (f : FlushesRs) (s : FlushesShape) : Prop :=
  FormssAt d a f.push s.push ∧ FormssAt d (off a 24) f.pull s.pull

/-! ## `Table` -/

/-- A `Table`'s memory: its columns' `Vec` and each name's buffer, its padding's buffer, its flushes'. -/
structure TableShape where
  columns : Buf
  names : List Buf
  padding : Buf
  flushes : FlushesShape

def TableShape.blocks (s : TableShape) : List (BitVec 64 × Nat) :=
  s.columns.block 24 ++ s.names.flatMap (·.block 1) ++ s.padding.block 24 ++ s.flushes.blocks

/-- A `Vec<String>` at `a` holding the names `cs`, in the buffer `b`, each name in its buffer `names[i]`. -/
def ColumnsAt (d : DataMem) (a : BitVec 64) (cs : List String) (b : Buf) (names : List Buf) : Prop :=
  VecHdrAt d a b cs.length ∧ names.length = cs.length ∧
    ∀ i (h : i < cs.length) (h' : i < names.length), StringAt d (off b.ptr (24 * i)) names[i] cs[i]

/-- A `Table` at `a` holding `t`. -/
def TableAt (d : DataMem) (a : BitVec 64) (t : TableRs) (s : TableShape) : Prop :=
  ColumnsAt d a t.columns s.columns s.names ∧
    VecHdrAt d (off a 24) s.padding t.padding.length ∧ EsAt d s.padding.ptr t.padding ∧
    FlushesAt d (off a 48) t.flushes s.flushes ∧ UsizeAt d (off a 96) t.opcode

/-- The `Vec<Table>`'s memory. -/
structure TablesShape where
  buf : Buf
  tables : List TableShape

def TablesShape.blocks (s : TablesShape) : List (BitVec 64 × Nat) :=
  s.buf.block 104 ++ s.tables.flatMap TableShape.blocks

/-- **A `Vec<Table>` at `a` holding `ts`.** -/
def TablesAt (d : DataMem) (a : BitVec 64) (ts : List TableRs) (s : TablesShape) : Prop :=
  VecHdrAt d a s.buf ts.length ∧ s.tables.length = ts.length ∧
    ∀ i (h : i < ts.length) (h' : i < s.tables.length), TableAt d (off s.buf.ptr (104 * i)) ts[i] s.tables[i]

/-! ## The heap a call hands out -/

/-- The blocks `bs` were handed out by the call from `m` to `m'` (the runtime from `σ` to `σ'`): each is new,
they are pairwise apart, and the live blocks are they and the old ones, in some order (a call that allocates
and frees temporaries leaves the runtime's list of live blocks in an order of its own). -/
def NewBlocks (S : Nat) (σ σ' : RtState) (m m' : MachineData) (bs : List (BitVec 64 × Nat)) : Prop :=
  (∀ b ∈ bs, Handed S σ σ' (fun _ ↦ False) m m' b.1 b.2) ∧
    bs.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) ∧ σ'.live.Perm (bs ++ σ.live)

/-- The live blocks across a call that frees or reuses the blocks `old` and hands out `new`: `old` among the
live blocks before, `new` in their place after, the other blocks kept with their multiplicities. (`LiveSwap`
states membership only, which loses the multiplicity of a block of zero bytes.) -/
def SwapLive (σ σ' : RtState) (old new : List (BitVec 64 × Nat)) : Prop :=
  ∃ rest, σ.live.Perm (old ++ rest) ∧ σ'.live.Perm (new ++ rest)

theorem count_foldl_erase {α : Type} [BEq α] [LawfulBEq α] (a : α) :
    ∀ (ys l : List α), (ys.foldl List.erase l).count a = l.count a - ys.count a
  | [], l => by simp
  | y :: ys, l => by
    rw [List.foldl_cons, count_foldl_erase a ys, List.count_erase, List.count_cons]
    omega

/-- **`SwapLive` from counts**: each block as often after as before, less `old`, plus `new`; `old` among the
blocks before. -/
theorem SwapLive.of_count {σ σ' : RtState} {old new : List (BitVec 64 × Nat)}
    (hc : ∀ b, σ'.live.count b + old.count b = σ.live.count b + new.count b)
    (hle : ∀ b, old.count b ≤ σ.live.count b) : SwapLive σ σ' old new :=
  ⟨old.foldl List.erase σ.live,
    List.perm_iff_count.mpr fun b => by
      rw [List.count_append, count_foldl_erase]
      have := hle b
      omega,
    List.perm_iff_count.mpr fun b => by
      rw [List.count_append, count_foldl_erase]
      have := hc b
      have := hle b
      omega⟩

/-- **`SwapLive`'s counts.** -/
theorem SwapLive.count {σ σ' : RtState} {old new : List (BitVec 64 × Nat)} (h : SwapLive σ σ' old new)
    (b : BitVec 64 × Nat) :
    σ'.live.count b + old.count b = σ.live.count b + new.count b ∧ old.count b ≤ σ.live.count b := by
  obtain ⟨rest, h1, h2⟩ := h
  rw [h1.count_eq, h2.count_eq, List.count_append, List.count_append]
  omega

/-! ## The contracts -/

section
variable [Host]

/-- `verifier::field::clmul`. -/
def clmulLabel : Label := "_RNvNtCs2L9M1WNSt1a_8verifier5field5clmul"

/-- `clmul(a, b)`'s precondition, with `S` bytes of stack: RDI and RSI the words `a` and `b`; its
constants at their labels, apart from the stack, aligned as `tableAlign` has them. -/
def ClmulPre (S : Nat) (m : MachineData) : Prop :=
  StackOk m S ∧ Statement.TablesAt m S clmulRodata

/-- `clmul`'s postcondition: the callee-saved registers kept; RAX and RDX the low and the high word of
the carry-less product of `a` and `b` (`NativeRustcVm.Field.clmul`, the Rust transcribed); memory changed
only on the scratch stack; the direction flag kept. -/
def ClmulPost (S : Nat) (m m' : MachineData) : Prop :=
  Saved m m' ∧ reg m' .rax = (NativeRustcVm.Field.clmul (reg m .rdi) (reg m .rsi)).1 ∧
    reg m' .rdx = (NativeRustcVm.Field.clmul (reg m .rdi) (reg m .rsi)).2 ∧
    SameOutside m.dmem m'.dmem (scratch m S) ∧ m'.df = m.df

/-- **`clmul`'s contract.** -/
def ClmulSpec (S : Nat) : Prop := Spec (Kraken.label! clmulLabel) (ClmulPre S) (ClmulPost S)

/-- `<E as Mul>::mul(out, a, b)`'s precondition, with `S` bytes of stack: `clmul`'s constants, which it calls,
as `ClmulPre` has them; RDI the 24 bytes of the result, RSI and RDX the operands `x` and `y`; the three off the
stack. -/
def EMulPre (S : Nat) (x y : E) (m : MachineData) : Prop :=
  StackOk m S ∧ Statement.TablesAt m S clmulRodata ∧ EsAt m.dmem (reg m .rsi) [x] ∧ EsAt m.dmem (reg m .rdx) [y] ∧
    Mapped m.dmem (reg m .rdi) 24 ∧ OffStack m S (reg m .rdi) 24 ∧ OffStack m S (reg m .rsi) 24 ∧
    OffStack m S (reg m .rdx) 24

/-- `<E as Mul>::mul`'s postcondition: the callee-saved registers kept, the product `x * y` at RDI, memory
changed only there and on the scratch stack; the direction flag kept. -/
def EMulPost (S : Nat) (x y : E) (m m' : MachineData) : Prop :=
  Saved m m' ∧ EsAt m'.dmem (reg m .rdi) [x * y] ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange (reg m .rdi) 24 p ∨ scratch m S p) ∧ m'.df = m.df

/-- `<verifier::field::E as Mul>::mul`. -/
def eMulLabel : Label := "_RNvXs5_NtCs2L9M1WNSt1a_8verifier5fieldNtB5_1ENtNtNtCskADBYZwJmSU_4core3ops5arith3Mul3mul"

/-- **`<E as Mul>::mul`'s contract.** -/
def EMulSpec (S : Nat) : Prop :=
  ∀ x y, Spec (Kraken.label! eMulLabel) (EMulPre S x y) (EMulPost S x y)

/-- `E::square(out, x)`'s precondition, with `S` bytes of stack: its constant at its label (`squareRodata`);
RDI the 24 bytes of the result, RSI the operand `x`; both off the stack; the result apart from the constant. The
result may overlap `x`: the code loads all of `x` before its first store. -/
def ESquarePre (S : Nat) (x : E) (m : MachineData) : Prop :=
  StackOk m S ∧ Statement.TablesAt m S squareRodata ∧ EsAt m.dmem (reg m .rsi) [x] ∧
    Mapped m.dmem (reg m .rdi) 24 ∧ OffStack m S (reg m .rdi) 24 ∧ OffStack m S (reg m .rsi) 24 ∧
    Statement.ApartTables (reg m .rdi) 24 squareRodata

/-- `E::square`'s postcondition: the callee-saved registers kept, the square `x * x` at RDI, memory changed only
there and on the scratch stack; the direction flag kept. -/
def ESquarePost (S : Nat) (x : E) (m m' : MachineData) : Prop :=
  Saved m m' ∧ EsAt m'.dmem (reg m .rdi) [x * x] ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange (reg m .rdi) 24 p ∨ scratch m S p) ∧ m'.df = m.df

/-- `<verifier::field::E>::square`. -/
def eSquareLabel : Label := "_RNvMs1_NtCs2L9M1WNSt1a_8verifier5fieldNtB5_1E6square"

/-- **`E::square`'s contract.** -/
def ESquareSpec (S : Nat) : Prop :=
  ∀ x, Spec (Kraken.label! eSquareLabel) (ESquarePre S x) (ESquarePost S x)

/-- `verifier::layout::col`. -/
def colLabel : Label := "_RNvNtCs2L9M1WNSt1a_8verifier6layout3col"

/-- The constants `consts` (a label and its value), 24 bytes each, at their labels: data memory apart from the
stack and from `areas`, none of it the runtime's. -/
def ConstsAt [Kraken.Labels] (σ : RtState) (S : Nat) (areas : List (BitVec 64 × Nat)) (consts : List (Label × E))
    (m : MachineData) : Prop :=
  ∀ c ∈ consts, let a := (Kraken.Labels.label! c.1).toBitVec
    EsAt m.dmem a [c.2] ∧ OffStack m S a 24 ∧ (∀ r ∈ areas, Apart a 24 r.1 r.2) ∧
      ∀ i < 24, ¬ σ.own (off a i)

/-- **A table of slices at the label `l`** (`KECCAK_HEAD`, `ARITH_COLUMNS`, `TOWER_LANES`), relocated data that
`Statement.TablesAt` cannot state as bytes: for each of `refs`, in order, 16 bytes, the slice's label's address
and its length; the table 8-byte aligned (`.p2align 3`), apart from the stack, none of it the runtime's. The
slices' bytes are a table list's. -/
def RefTableAt [Kraken.Labels] (σ : RtState) (S : Nat) (l : Label) (refs : List (Label × Nat)) (m : MachineData) :
    Prop :=
  let a := (Kraken.label! l).toBitVec
  Statement.BufAt m S a (16 * refs.length) ∧ a.toNat % 8 = 0 ∧ (∀ i < 16 * refs.length, ¬ σ.own (off a i)) ∧
    ∀ i (h : i < refs.length),
      UsizeAt m.dmem (off a (16 * i)) (Kraken.label! refs[i].1).toBitVec.toNat ∧
        UsizeAt m.dmem (off a (16 * i + 8)) refs[i].2

/-- A table of `&str`s: each name's label and its length in bytes. -/
def strRefs (names : List (Label × List UInt8)) : List (Label × Nat) := names.map fun t ↦ (t.1, t.2.length)

omit [Host] in
/-- `rodata.sh` compares `KECCAK_HEAD`'s names' bytes with the assembly's but not its relocated pairs: the pairs'
order and lengths are the Rust source's `KECCAK_HEAD`'s (the model's `keccakHeadRs`, ASCII). -/
theorem keccakHeadNames_rs :
    keccakHeadNames.map (fun t => t.2.map UInt8.toNat) = keccakHeadRs.map (fun s => s.toList.map Char.toNat) := by
  decide

omit [Host] in
/-- Each of `KECCAK_HEAD`'s names is `tablesRodataI`'s, under a label of its own. -/
theorem keccakHeadNames_rodata :
    (∀ t ∈ keccakHeadNames, t ∈ tablesRodataI) ∧ (keccakHeadNames.map (·.1)).Nodup := by
  decide

omit [Host] in
/-- `JUMP_COLUMNS`' pairs, which `rodata.sh` cannot compare: their order and lengths are the Rust source's
(`jumpColumnsRs`), each name `tablesRodataI`'s under a label of its own. -/
theorem jumpColumnNames_rs :
    jumpColumnNames.map (fun t => t.2.map UInt8.toNat) = jumpColumnsRs.map (fun s => s.toList.map Char.toNat) ∧
      (∀ t ∈ jumpColumnNames, t ∈ tablesRodataI) ∧ (jumpColumnNames.map (·.1)).Nodup := by
  decide

omit [Host] in
/-- `DEREF_COLUMNS`' pairs, which `rodata.sh` cannot compare: their order and lengths are the Rust source's
(`derefColumnsRs`), each name `tablesRodataI`'s under a label of its own. -/
theorem derefColumnNames_rs :
    derefColumnNames.map (fun t => t.2.map UInt8.toNat) = derefColumnsRs.map (fun s => s.toList.map Char.toNat) ∧
      (∀ t ∈ derefColumnNames, t ∈ tablesRodataI) ∧ (derefColumnNames.map (·.1)).Nodup := by
  decide

omit [Host] in
/-- `SET_COLUMNS`' pairs, which `rodata.sh` cannot compare: their order and lengths are the Rust source's
(`setColumnsRs`), each name `tablesRodataI`'s under a label of its own. -/
theorem setColumnNames_rs :
    setColumnNames.map (fun t => t.2.map UInt8.toNat) = setColumnsRs.map (fun s => s.toList.map Char.toNat) ∧
      (∀ t ∈ setColumnNames, t ∈ tablesRodataI) ∧ (setColumnNames.map (·.1)).Nodup := by
  decide

/-- `OUTPUT_WINDOWS` as `output_word_windows` reads it: per output word its windows padded with zero ones to two, as
words `(slot, from, len, to)`, then the words' window counts. -/
def outputWindowsWords : List Nat :=
  (List.range outputWordsCountRs).flatMap (fun w =>
    let ws := outputWordWindowsRs w
    (ws ++ List.replicate (2 - ws.length) (⟨0, 0, 0, 0⟩ : LeanVM.Protocol.Verifier.Window)).flatMap fun x =>
      [x.slot, x.fromBit, x.len, x.toBit]) ++
    (List.range outputWordsCountRs).map fun w => (outputWordWindowsRs w).length

omit [Host] in
/-- **`OUTPUT_WINDOWS`' words are the model's windows** (`outputWordWindowsRs`), each word with at most two, so that
the `KECCAK` padding's loop does not panic (`cmpq $3`). -/
theorem outputWindowsTable_rs :
    outputWindowsTable = outputWindowsWords ∧ ∀ w < outputWordsCountRs, (outputWordWindowsRs w).length ≤ 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

omit [Host] in
/-- `VALUE_AT`'s words, which the slot loop reads, are the model's (`valueAtRs`), the generator's `valueAt`
(`RustTables.valueAt_eq`). -/
theorem valueAt_rs : (valueAtLabel, wordsLE valueAtRs) ∈ tablesRodata := by decide

omit [Host] in
/-- `ARITH_COLUMNS`' pairs, which `rodata.sh` cannot compare: their order and lengths are the Rust source's
(`arithColumnsRs`), each name under a label of its own. -/
theorem arithColumnNames_rs :
    arithColumnNames.map (fun t => t.2.map UInt8.toNat) = arithColumnsRs.map (fun s => s.toList.map Char.toNat) ∧
      (arithColumnNames.map (·.1)).Nodup := by
  decide

omit [Host] in
/-- `TOWER_LANES`' slices are the Rust source's (`towerLanesRs`), each pair two words. -/
theorem towerLanesSlices_rs :
    towerLanesSlices.map (·.2) = towerLanesRs.map (fun l => wordsLE (l.flatMap fun p => [p.1, p.2])) := by
  decide

/-- `col(index, exponent)`'s precondition, with `S` bytes of stack and the runtime at `σ`: RSP 8 past a multiple
of 16 (the ABI's); RDI the 24 bytes of the result `Form` (neither the runtime's nor on the stack), RSI the column,
RDX the exponent, `0` or `1` (as every call site passes it; the code computes `gpow` for no other); the return
address not the runtime's; `E::ONE` and `E::GEN`; `clmul`'s constants, which `<E as Mul>::mul` reads, as
`ClmulPre` has them and none of them the runtime's; the direction flag clear. The runtime's GOT slots, `malloc`'s
among them, are `RtPre`'s. -/
def ColPre (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ (∀ i < 8, ¬ σ.own (off (rspOf m) i)) ∧
    (reg m .rdx).toNat ≤ 1 ∧ Mapped m.dmem (reg m .rdi) 24 ∧ Regions σ m S [(reg m .rdi, 24)] ∧
    ConstsAt σ S [(reg m .rdi, 24)] [(oneLabel, eNew 1 0 0), (genLabel, eGen)] m ∧ Statement.TablesAt m S clmulRodata ∧
    ∀ t ∈ clmulRodata, ∀ i < t.2.length, ¬ σ.own (off (Kraken.label! t.1).toBitVec i)

/-- `col(index, exponent)`'s postcondition: memory changed only in the result, the runtime's memory, the stack
and what was unmapped; the result holds `col index exponent`, a one-entry tree whose node and key buffer are the
call's new live blocks, its root's height word `0` (a leaf); the result not the runtime's; the direction flag clear;
the hole left alone (`HoleKept`: its allocations map no byte of the hole). -/
def ColPost (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  ∃ σ' n, RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧
    FormAt m'.dmem (reg m .rdi) (col (reg m .rsi).toNat (reg m .rdx).toNat) (some n) ∧
    UsizeAt m'.dmem (off (reg m .rdi) 8) 0 ∧ NewBlocks S σ σ' m m' n.blocks ∧ NotOwned σ' [(reg m .rdi, 24)] ∧
    m'.df = false ∧ HoleKept m m'

/-- **`col`'s contract**: a failed allocation ends at `handle_alloc_error`, a stop entry. -/
def ColSpec (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! colLabel) (ColPre rt S σ) (ColPost rt S σ)

/-- `verifier::layout::prod`. -/
def prodLabel : Label := "_RNvNtCs2L9M1WNSt1a_8verifier6layout4prod"

/-- `prod(a, b, exponent)`'s precondition, with `S` bytes of stack and the runtime at `σ`: as `ColPre` has it, RDI
the 24 bytes of the result `Form`, RSI and RDX the columns, RCX the exponent, any `u64`; `E::square`'s constant
besides `clmul`'s, both as `TablesAt` has them and none of them the runtime's. The exponent is not bounded: the
pinned assembly's six calls (`prover-x86v3clmul.s`) pass 1 (lines 431493, 439315), 2 (430592), a counter's low bit
(429409, `prod(fp, o_x[k / 2], k % 2)`), `address(cell)`'s `cell - 4`, `0` or `cell - 9` (429210, up to 3) and a
cell (429574, `prod(fp, o_out, cell)`), the last up to `KECCAK_STATE_CELLS - 1 = 12` (`crates/verifier/src/layout.rs`'s
`keccak`). -/
def ProdPre (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ (∀ i < 8, ¬ σ.own (off (rspOf m) i)) ∧
    Mapped m.dmem (reg m .rdi) 24 ∧ Regions σ m S [(reg m .rdi, 24)] ∧
    ConstsAt σ S [(reg m .rdi, 24)] [(oneLabel, eNew 1 0 0), (genLabel, eGen)] m ∧
    Statement.TablesAt m S (clmulRodata ++ squareRodata) ∧
    ∀ t ∈ clmulRodata ++ squareRodata, ∀ i < t.2.length, ¬ σ.own (off (Kraken.label! t.1).toBitVec i)

/-- `prod(a, b, exponent)`'s postcondition: memory changed only in the result, the runtime's memory, the stack and
what was unmapped; the result holds `prod a b exponent`, a one-entry tree whose node and key buffer are the call's
new live blocks; the result not the runtime's; its height word `0` (`prod` writes one leaf); the direction flag
clear; the hole left alone (`HoleKept`). -/
def ProdPost (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  ∃ σ' n, RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧
    FormAt m'.dmem (reg m .rdi) (prod (reg m .rsi).toNat (reg m .rdx).toNat (reg m .rcx).toNat) (some n) ∧
    NewBlocks S σ σ' m m' n.blocks ∧ NotOwned σ' [(reg m .rdi, 24)] ∧ UsizeAt m'.dmem (off (reg m .rdi) 8) 0 ∧
    m'.df = false ∧ HoleKept m m'

/-- **`prod`'s contract**: a failed allocation ends at `handle_alloc_error`, a stop entry. -/
def ProdSpec (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! prodLabel) (ProdPre rt S σ) (ProdPost rt S σ)

/-- `<verifier::layout::Flushes>::pair`. -/
def pairLabel : Label := "_RNvMs0_NtCs2L9M1WNSt1a_8verifier6layoutNtB5_7Flushes4pair"

/-- `RawVec<Vec<Form>>::grow_one`, the verifier's: a `Vec<Form>` is 24 bytes aligned to 8. -/
def formsGrowOneLabel : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VecNtNtCs2L9M1WNSt1a_8verifier6layout4FormEE8grow_oneB16_"

end

section
variable [Kraken.Labels]

/-- `Flushes::pair(&mut self, push, pull)`'s precondition, with `S` bytes of stack and the runtime at `σ`: the
direction flag clear; RDI a `Flushes` whose `push` (offset 0) has buffer `bP` and `lP` elements and whose `pull`
(offset 24) has buffer `bL` and `lL`, each buffer's block (`24 · cap` bytes) below `2^63` bytes and live; RSI and
RDX the 24 bytes of the `Vec<Form>`s moved in; the `Flushes`, the two moved `Vec`s, the stack and the two blocks
pairwise apart, the first three not the runtime's and the `Flushes` apart from the runtime's GOT slots, which
`RawVec::grow_one` reads. -/
def PairPre (rt : Runtime) (S : Nat) (σ : RtState) (bP bL : Buf) (lP lL : Nat) (m : MachineData) : Prop :=
  let a := reg m .rdi
  RtPre rt S σ m ∧ m.df = false ∧ VecHdrAt m.dmem a bP lP ∧ VecHdrAt m.dmem (off a 24) bL lL ∧
    24 * bP.cap < 2 ^ 63 ∧ 24 * bL.cap < 2 ^ 63 ∧ BlocksLive σ m.dmem (bP.block 24 ++ bL.block 24) ∧
    Mapped m.dmem (reg m .rsi) 24 ∧ Mapped m.dmem (reg m .rdx) 24 ∧
    Statement.TranscriptTier.Disjoint ((a, 48) :: (reg m .rsi, 24) :: (reg m .rdx, 24) :: stackRegion m S ::
      (bP.block 24 ++ bL.block 24)) ∧
    NotOwned σ [(a, 48), (reg m .rsi, 24), (reg m .rdx, 24)] ∧ GotApart a 48

/-- `Flushes::pair`'s postcondition: the runtime goes to some `σ'`, memory changes only in the `Flushes`, the two
old blocks, the runtime's memory, the stack and what was unmapped (`RtPost`); `push` has buffer `bP'` and `lP + 1`
elements, the old elements' bytes then the 24 bytes RSI pointed at, and `pull` likewise with RDX's; each new
buffer's block below `2^63` bytes and live, the old blocks among the live ones replaced by the new
(`SwapLive`); each new buffer the old one or handed out of the runtime's memory, unmapped memory or either old
block (the second `grow_one` may reuse what the first freed); the `Flushes` not the runtime's; the direction flag
clear; the hole left alone (`HoleKept`). The forms the moved bytes describe are not restated: what they own is apart
from everything written.
The blocks it gives back may be gone from memory (`RtPostGive`). -/
def PairPost (rt : Runtime) (S : Nat) (σ : RtState) (bP bL : Buf) (lP lL : Nat) (m m' : MachineData) : Prop :=
  let a := reg m .rdi
  let old := bP.block 24 ++ bL.block 24
  ∃ σ' bP' bL', NativeRustcX64.Sym.Cfg.RtPostGive rt S σ σ' (fun p ↦ InRange a 48 p ∨ InRegions old p)
      (InRegions old) m m' ∧
    VecHdrAt m'.dmem a bP' (lP + 1) ∧ VecHdrAt m'.dmem (off a 24) bL' (lL + 1) ∧
    24 * bP'.cap < 2 ^ 63 ∧ 24 * bL'.cap < 2 ^ 63 ∧
    BytesAt m'.dmem bP'.ptr (bytesOf m.dmem bP.ptr (24 * lP) ++ bytesOf m.dmem (reg m .rsi) 24) ∧
    BytesAt m'.dmem bL'.ptr (bytesOf m.dmem bL.ptr (24 * lL) ++ bytesOf m.dmem (reg m .rdx) 24) ∧
    BlocksLive σ' m'.dmem (bP'.block 24 ++ bL'.block 24) ∧ SwapLive σ σ' old (bP'.block 24 ++ bL'.block 24) ∧
    (bP' = bP ∨ ∀ b ∈ bP'.block 24, Handed S σ σ' (InRegions old) m m' b.1 b.2) ∧
    (bL' = bL ∨ ∀ b ∈ bL'.block 24, Handed S σ σ' (InRegions old) m m' b.1 b.2) ∧
    NotOwned σ' [(a, 48)] ∧ m'.df = false ∧ HoleKept m m'

end

section
variable [Host]

/-- **`Flushes::pair`'s contract**: a failed allocation in `grow_one` ends at a stop entry. -/
def PairSpec (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ bP bL lP lL, SpecOrStop (Kraken.label! pairLabel) (PairPre rt S σ bP bL lP lL) (PairPost rt S σ bP bL lP lL)

/-! ## Dropping forms -/

/-- `core::ptr::drop_glue::<[Form]>`, a slice's forms dropped: the drop of a `Vec<Form>` before its buffer's
`free`. -/
def dropFormsLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueSNtNtCs2L9M1WNSt1a_8verifier6layout4FormEBG_"

end

section
variable [Kraken.Labels]

/-- `drop_glue::<[Form]>(ptr, len)`'s precondition, with `S` bytes of stack and the runtime at `σ`: the direction
flag clear; RSI the length of `fs`, RDI the slice, each form `fs[i]` at `24 · i` with its tree `ns[i]`; the trees'
blocks live; the slice, the stack and those blocks pairwise apart, the slice none of the runtime's. -/
def DropFormsPre (rt : Runtime) (S : Nat) (σ : RtState) (fs : List FormRs) (ns : List (Option Node))
    (m : MachineData) : Prop :=
  let rs := [(reg m .rdi, 24 * fs.length)]
  RtPre rt S σ m ∧ m.df = false ∧ (reg m .rsi).toNat = fs.length ∧ ns.length = fs.length ∧
    (∀ i (h : i < fs.length) (h' : i < ns.length), FormAt m.dmem (off (reg m .rdi) (24 * i)) fs[i] ns[i]) ∧
    BlocksLive σ m.dmem (ns.flatMap formBlocks) ∧ NotOwned σ rs ∧
    Statement.TranscriptTier.Disjoint (rs ++ stackRegion m S :: ns.flatMap formBlocks)

/-- `drop_glue::<[Form]>`'s postcondition: the runtime goes to some `σ'` and takes back the trees' blocks, the
only memory besides its own, the stack and what was unmapped that changes; the live blocks the old ones less
those; the direction flag clear; the hole left alone (`HoleKept`).
The blocks it gives back may be gone from memory (`RtPostFree`). -/
def DropFormsPost (rt : Runtime) (S : Nat) (σ : RtState) (ns : List (Option Node)) (m m' : MachineData) : Prop :=
  ∃ σ', NativeRustcX64.Sym.Cfg.RtPostFree rt S σ σ' (InRegions (ns.flatMap formBlocks)) m m' ∧
    σ.live.Perm (ns.flatMap formBlocks ++ σ'.live) ∧ m'.df = false ∧ HoleKept m m'

end

section
variable [Host]

/-- **`drop_glue::<[Form]>`'s contract**, the verifier's code (the standard library's `BTreeMap` drop, inlined:
each tree's keys' buffers and nodes handed to `free`). Its `unwrap_failed` (a parent missing while entries remain)
cannot be reached from trees that `NodeAt` describes. -/
def DropFormsSpec (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ fs ns, Spec (Kraken.label! dropFormsLabel) (DropFormsPre rt S σ fs ns) (DropFormsPost rt S σ ns)

/-! ## `format!` -/

/-- `alloc::fmt::format::format_inner`, the standard library's `format!` behind `keccak_columns`' names. -/
def formatInnerLabel : Label := "_RNvNvNtCsgFX3jaOk65H_5alloc3fmt6format12format_inner"

/-- The template of `format!("{}_{}", s, n)` as the pinned standard library encodes it: an argument, the literal
`"_"`, an argument (`.Lanon….39`, five bytes with its terminating zero). -/
def fmtPairTemplate : List UInt8 := [0xc0, 0x01, 0x5f, 0xc0, 0x00]

/-- `<&T as Display>::fmt` at `T = str`, the first argument's formatter. -/
def strDisplayLabel : Label := "_RNvXs1i_NtCskADBYZwJmSU_4core3fmtReNtB6_7Display3fmtCs2L9M1WNSt1a_8verifier"

/-- `<usize as Display>::fmt`, the second argument's formatter. -/
def usizeDisplayLabel : Label := "_RNvXsd_NtNtNtCskADBYZwJmSU_4core3fmt3num3impyNtB9_7Display3fmt"

/-- The two `format!` calls whose result `format_inner`'s contract states: `format!("{}_{}", s, n)` (`pair s`: the
`&str` `s`, `"_"`, the `usize` `n`) and a literal prefix then a `usize`, as `format!("out_{}", n)` (`lit p`: the
literal prefix `p`, as `"out_"`, `"inw_"` and `"cnt_"`, then the `usize` `n`), each `n` in decimal. -/
inductive FmtShape where
  | pair (s : String)
  | lit (p : String)

/-- The template the pinned standard library encodes for the shape: for `pair`, `fmtPairTemplate`; for `lit p`,
a literal piece (its length byte, below `0x80`, then its bytes), an argument (`0xc0`) and the end (`0`), as
`.Lanon….69` to `.71` hold `"out_{}"`, `"inw_{}"` and `"cnt_{}"`. -/
def FmtShape.template : FmtShape → List UInt8
  | .pair _ => fmtPairTemplate
  | .lit p => p.utf8ByteSize.toUInt8 :: p.toUTF8.toList ++ [0xc0, 0x00]

/-- The shapes the contract covers: a `lit` prefix of 1 to 63 bytes (one literal piece, its length one byte). -/
def FmtShape.Ok : FmtShape → Prop
  | .pair _ => True
  | .lit p => 0 < p.utf8ByteSize ∧ p.utf8ByteSize < 64

/-- The `String` the call returns. -/
def FmtShape.result (n : Nat) : FmtShape → String
  | .pair s => s ++ "_" ++ Model.Layout.Verifier.displayUsize n
  | .lit p => p ++ Model.Layout.Verifier.displayUsize n

/-- The arguments at `a` for the shape, and the ranges besides the template they lie in (`reads`): for `pair s`,
two arguments of 16 bytes each, a value's address and its formatter's, the first's value a `&str` (its pointer and
length) holding `s`, formatted by `strDisplayLabel`, the second's a `usize` `n`, formatted by `usizeDisplayLabel`;
for `lit p`, the second only. -/
def FmtShape.ArgsAt (d : DataMem) (a : BitVec 64) (n : Nat) : FmtShape → List (BitVec 64 × Nat) → Prop
  | .pair s, reads => ∃ ps q pn : BitVec 64, reads = [(a, 32), (ps, 16), (q, s.utf8ByteSize), (pn, 8)] ∧
      UsizeAt d a ps.toNat ∧ UsizeAt d (off a 8) (Kraken.label! strDisplayLabel).toBitVec.toNat ∧
      UsizeAt d (off a 16) pn.toNat ∧ UsizeAt d (off a 24) (Kraken.label! usizeDisplayLabel).toBitVec.toNat ∧
      UsizeAt d ps q.toNat ∧ UsizeAt d (off ps 8) s.utf8ByteSize ∧ BytesAt d q s.toUTF8.toList ∧ UsizeAt d pn n
  | .lit _, reads => ∃ pn : BitVec 64, reads = [(a, 16), (pn, 8)] ∧
      UsizeAt d a pn.toNat ∧ UsizeAt d (off a 8) (Kraken.label! usizeDisplayLabel).toBitVec.toNat ∧ UsizeAt d pn n

/-- `format_inner(out, template, args)`'s precondition for `format!("{}_{}", s, n)`, with `S` bytes of stack and the
runtime at `σ`: the direction flag clear; RSI the template `fmtPairTemplate`; RDX two arguments of 16 bytes each, a
value's address and its formatter's: the first's value a `&str` (its pointer and length) holding `s`, formatted by
`strDisplayLabel`, the second's a `usize` `n`, formatted by `usizeDisplayLabel`; RDI the 24 bytes of the returned
`String`, neither the runtime's nor on the stack, apart from the GOT slots and from every byte the call reads, which
are off the stack and not the runtime's either. -/
def FormatPre (rt : Runtime) (S : Nat) (σ : RtState) (s : String) (n : Nat) (m : MachineData) : Prop :=
  let a := reg m .rdx
  ∃ ps q pn : BitVec 64,
    RtPre rt S σ m ∧ m.df = false ∧ BytesAt m.dmem (reg m .rsi) fmtPairTemplate ∧
    UsizeAt m.dmem a ps.toNat ∧ UsizeAt m.dmem (off a 8) (Kraken.label! strDisplayLabel).toBitVec.toNat ∧
    UsizeAt m.dmem (off a 16) pn.toNat ∧ UsizeAt m.dmem (off a 24) (Kraken.label! usizeDisplayLabel).toBitVec.toNat ∧
    UsizeAt m.dmem ps q.toNat ∧ UsizeAt m.dmem (off ps 8) s.utf8ByteSize ∧ BytesAt m.dmem q s.toUTF8.toList ∧
    UsizeAt m.dmem pn n ∧ Mapped m.dmem (reg m .rdi) 24 ∧
    Regions σ m S [(reg m .rdi, 24)] ∧
    ∀ r ∈ [(reg m .rsi, 5), (a, 32), (ps, 16), (q, s.utf8ByteSize), (pn, 8)],
      OffStack m S r.1 r.2 ∧ (∀ i < r.2, ¬ σ.own (off r.1 i)) ∧ Apart (reg m .rdi) 24 r.1 r.2

/-- `format_inner`'s postcondition: memory changed only in the result, the runtime's memory, the stack and what was
unmapped; the result a `String` holding `s ++ "_" ++ displayUsize n` (`n` in decimal), its buffer the call's new
live block, if any; the result's 24 bytes, the caller's, not the runtime's after the call (`NotOwned`); the direction
flag clear. -/
def FormatPost (rt : Runtime) (S : Nat) (σ : RtState) (s : String) (n : Nat) (m m' : MachineData) : Prop :=
  ∃ σ' b, RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧
    StringAt m'.dmem (reg m .rdi) b (s ++ "_" ++ Model.Layout.Verifier.displayUsize n) ∧
    NewBlocks S σ σ' m m' (b.block 1) ∧ NotOwned σ' [(reg m .rdi, 24)] ∧ m'.df = false

/-- `format_inner(out, template, args)`'s precondition for the shape `sh` (`FmtShape.Ok`) and the `usize` `n`,
with `S` bytes of stack and the runtime at `σ`: the direction flag clear; RSI the template `sh.template`; RDX the
arguments (`FmtShape.ArgsAt`), at an even address (an odd RDX is `format_inner`'s mark of a template without
arguments, `ProverX64V3Clmul/Execute/FormatContract.lean`); the two constants of the program that `format_inner` reads
(`FmtConstsAt`), data memory; RDI the 24 bytes of the returned `String`, neither the runtime's nor on the stack,
apart from the GOT slots and from every byte the call reads, the constants' among them, which are off the stack and
not the runtime's either. -/
def FormatPreI (rt : Runtime) (S : Nat) (σ : RtState) (sh : FmtShape) (n : Nat) (m : MachineData) : Prop :=
  ∃ reads, sh.Ok ∧ RtPre rt S σ m ∧ m.df = false ∧ BytesAt m.dmem (reg m .rsi) sh.template ∧
    sh.ArgsAt m.dmem (reg m .rdx) n reads ∧ Mapped m.dmem (reg m .rdi) 24 ∧
    Regions σ m S [(reg m .rdi, 24)] ∧
    (∀ r ∈ (reg m .rsi, sh.template.length) :: reads,
      OffStack m S r.1 r.2 ∧ (∀ i < r.2, ¬ σ.own (off r.1 i)) ∧ Apart (reg m .rdi) 24 r.1 r.2) ∧
    (reg m .rdx).toNat % 2 = 0 ∧ FmtConstsAt m.dmem ∧
    ∀ r ∈ fmtConstRegions, Mapped m.dmem r.1 r.2 ∧ OffStack m S r.1 r.2 ∧
      (∀ i < r.2, ¬ σ.own (off r.1 i)) ∧ Apart (reg m .rdi) 24 r.1 r.2

/-- `format_inner`'s postcondition: memory changed only in the result, the runtime's memory, the stack and what was
unmapped; the result a `String` holding `sh.result n`, its buffer the call's new live block, if any; the result's
24 bytes, the caller's, not the runtime's after the call (`NotOwned`); the direction flag clear; the hole left alone
(`HoleKept`: its allocations map no byte of the hole). -/
def FormatPostI (rt : Runtime) (S : Nat) (σ : RtState) (sh : FmtShape) (n : Nat) (m m' : MachineData) : Prop :=
  ∃ σ' b, RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧ StringAt m'.dmem (reg m .rdi) b (sh.result n) ∧
    NewBlocks S σ σ' m m' (b.block 1) ∧ NotOwned σ' [(reg m .rdi, 24)] ∧ m'.df = false ∧ HoleKept m m'

/-- **`format_inner`'s contract on `format!("{}_{}", s, n)`**, standard library code (`alloc::fmt`, the standard
I/O and formatting class of `callees.txt`) left as a contract: the proofs take it as a hypothesis, as they take the
allocator's. A failed allocation ends at a stop entry. -/
def FormatSpec (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ s n, SpecOrStop (Kraken.label! formatInnerLabel) (FormatPre rt S σ s n) (FormatPost rt S σ s n)

/-- **`format_inner`'s contract on `format!("{}_{}", s, n)` and `format!("out_{}", n)`** (`FmtShape`), standard
library code (`alloc::fmt`, the standard I/O and formatting class of `callees.txt`) left as a contract: the proofs
take it as a hypothesis, an instance of the one contract `FormatInnerSpec` (`LayoutTables/FormatOf.lean`), which
`formatInner_spec` (`ProverAsm/Runtime/X64/Fmt/Spec.lean`) proves from the pinned code. A failed allocation ends at a
stop entry. -/
def FormatSpecI (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sh n, SpecOrStop (Kraken.label! formatInnerLabel) (FormatPreI rt S σ sh n) (FormatPostI rt S σ sh n)

end

/-! ## `value_column`'s jump table

`value_column` dispatches on `from - 42` through the relative jump table `.LJTI1183_0`: 39 `i32`s, entry `i` the
offset `.LLayoutValueColumn_b - .LJTI1183_0` of its arm `b` from the table (`jmpq *%rcx` after `leaq .LJTI1183_0(%rip),
%rax; movslq (%rax,%rdi,4), %rcx; addq %rax, %rcx`). The offsets depend on the distance from `.rodata` to `.text` in
the linked image, so the contract states what the loaded image has, as `FileAt.jump` does
(`Contract/Prove/LoadedImage.lean`): each entry holds a 32-bit word whose sign extension, added to the table's
address, is its arm's address (`VcJtAt`, with the table apart from the stack), and the runtime owns none of its
bytes (`VcJtOwn`). -/

section
variable [Kraken.Labels]

/-- `value_column`'s jump table. -/
def valueColumnJtLabel : Label := ".LJTI1183_0"

/-- The jump table's arms, in its order: entry `i` for `from = 42 + i`. -/
def valueColumnArms : List Label :=
  [".LLayoutValueColumn_5", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
    ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
    ".LLayoutValueColumn_14", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
    ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
    ".LLayoutValueColumn_17", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
    ".LLayoutValueColumn_20", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
    ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
    ".LLayoutValueColumn_23", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
    ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29", ".LLayoutValueColumn_29",
    ".LLayoutValueColumn_26", ".LLayoutValueColumn_29", ".LLayoutValueColumn_9"]

/-- **The jump table in memory**: its 156 bytes are data memory apart from the stack (`Statement.BufAt`), and entry
`j` holds a 32-bit word `v` that, sign extended and added to the table's address, is arm `j`'s address. -/
def VcJtAt (m : MachineData) (S : Nat) : Prop :=
  Statement.BufAt m S (Kraken.label! valueColumnJtLabel).toBitVec 156 ∧ ∀ j < 39, ∃ v : BitVec 32,
    WordAt m.dmem ((Kraken.label! valueColumnJtLabel).toBitVec + BitVec.ofNat 64 (4 * j)) 4 v.toNat ∧
      (Kraken.label! valueColumnJtLabel).toBitVec + v.signExtend 64 =
        (Kraken.label! (valueColumnArms.getD j "")).toBitVec

/-- The runtime owns no byte of the jump table. -/
def VcJtOwn (σ : RtState) : Prop :=
  ∀ i < 156, ¬ σ.own (off (Kraken.label! valueColumnJtLabel).toBitVec i)

end


section
variable [Host]

/-- `verifier::layout::tables`. -/
def tablesLabel : Label := "_RNvNtCs2L9M1WNSt1a_8verifier6layout6tables"

/-- `tables()`'s precondition: RSP 8 past a multiple of 16 (the ABI's; the body moves 16-byte values to the
stack aligned); RDI the 24 bytes of the returned `Vec<Table>`, neither the runtime's nor on the stack; the return
address not the runtime's; the direction flag clear; `E::ONE`, `E::GEN`, `clmul`'s and `E::square`'s constants,
which `col`, `prod`, `<E as Mul>::mul` and `E::square` read, as `ProdPre` has them; its own constants
(`tablesRodata`), at their labels apart from the stack, aligned as `tableAlign` has them, none of them the
runtime's; `KECCAK_HEAD` and `JUMP_COLUMNS`, the tables of names `keccak_columns` and `flushes_jump` read
(`RefTableAt`); the constants of the `Flushes` methods it calls and of `flushes_arith` (`stateDerivedRodata`,
`flushesRodata`, `flushesArithRodata`), as their contracts have them, none of them the runtime's; `DEREF_COLUMNS` and
`SET_COLUMNS`, the tables of names `flushes_deref` and `flushes_set` read; `ARITH_COLUMNS` (`.Lanon….249`, which
`named` reads) and `TOWER_LANES`, as `FlushesArithPre` has them, for the two calls of
`flushes_arith` (XOR's and MUL's `Flushes`). The runtime's GOT slots are `RtPre`'s. -/
def TablesPre (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ (rspOf m).toNat % 16 = 8 ∧ (∀ i < 8, ¬ σ.own (off (rspOf m) i)) ∧ Mapped m.dmem (reg m .rdi) 24 ∧
    Regions σ m S [(reg m .rdi, 24)] ∧ m.df = false ∧
    ConstsAt σ S [(reg m .rdi, 24)] [(oneLabel, eNew 1 0 0), (genLabel, eGen)] m ∧
    Statement.TablesAt m S (clmulRodata ++ squareRodata) ∧
    (∀ t ∈ clmulRodata ++ squareRodata, ∀ i < t.2.length, ¬ σ.own (off (Kraken.label! t.1).toBitVec i)) ∧
    Statement.TablesAt m S tablesRodata ∧
    (∀ t ∈ tablesRodata, ∀ i < t.2.length, ¬ σ.own (off (Kraken.label! t.1).toBitVec i)) ∧
    RefTableAt σ S keccakHeadLabel (strRefs keccakHeadNames) m ∧
    RefTableAt σ S jumpColumnsLabel (strRefs jumpColumnNames) m ∧
    Statement.TablesAt m S (stateDerivedRodata ++ flushesRodata ++ flushesArithRodata) ∧
    (∀ t ∈ stateDerivedRodata ++ flushesRodata ++ flushesArithRodata, ∀ i < t.2.length,
      ¬ σ.own (off (Kraken.label! t.1).toBitVec i)) ∧
    RefTableAt σ S derefColumnsLabel (strRefs derefColumnNames) m ∧
    RefTableAt σ S setColumnsLabel (strRefs setColumnNames) m ∧
    RefTableAt σ S arithColumnsLabel (strRefs arithColumnNames) m ∧
    RefTableAt σ S towerLanesLabel (towerLanesSlices.map fun t ↦ (t.1, t.2.length / 16)) m

/-- `tables()`'s postcondition: memory changed only in the result, the runtime's memory, the stack and what was
unmapped; the result holds `tablesRs`, and the blocks it owns are the call's new live blocks (every temporary
freed). -/
def TablesPost (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  ∃ σ' s, RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧ TablesAt m'.dmem (reg m .rdi) tablesRs s ∧
    NewBlocks S σ σ' m m' s.blocks ∧ m'.df = false

/-- **`tables`' contract**: a failed allocation ends at a stop entry. -/
def TablesSpec (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! tablesLabel) (TablesPre rt S σ) (TablesPost rt S σ)

/-- `tables()`'s precondition: RSP 8 past a multiple of 16 (the ABI's; the body moves 16-byte values to the
stack aligned); RDI the 24 bytes of the returned `Vec<Table>`, neither the runtime's nor on the stack; the return
address not the runtime's; the direction flag clear; `E::ONE`, `E::GEN`, `clmul`'s and `E::square`'s constants,
which `col`, `prod`, `<E as Mul>::mul` and `E::square` read, as `ProdPre` has them; its own constants
(`tablesRodataI`), at their labels apart from the stack, aligned as `tableAlign` has them, none of them the
runtime's; `KECCAK_HEAD` and `JUMP_COLUMNS`, the tables of names `keccak_columns` and `flushes_jump` read
(`RefTableAt`); the constants of the `Flushes` methods it calls and of `flushes_arith` (`stateDerivedRodata`,
`flushesRodata`, `flushesArithRodata`), as their contracts have them, none of them the runtime's; `DEREF_COLUMNS` and
`SET_COLUMNS`, the tables of names `flushes_deref` and `flushes_set` read; `ARITH_COLUMNS` (`.Lanon….249`, which
`named` reads) and `TOWER_LANES`, as `FlushesArithPre` has them, for the two calls of
`flushes_arith` (XOR's and MUL's `Flushes`); the result's 24 bytes apart from
`tablesRodataI`'s tables and from `KECCAK_HEAD`'s table, and `LayoutLinked`, the linked addresses that the chain over it
needs (`keccak_columns` builds it); the round constants of `verifier::hash::keccak_f` (`keccakFTables`),
which KECCAK's padding row calls, as `VerifierKeccakFPre` has them, none of them the runtime's;
`value_column`'s jump table (`VcJtAt`, `VcJtOwn`), which the `limb` closure and the output slots read, none of it
the runtime's; the two constants `format_inner` reads (`FmtConstsAt`), off the stack and none of them the runtime's.
The runtime's GOT slots are `RtPre`'s. -/
def TablesPreI (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ (rspOf m).toNat % 16 = 8 ∧ (∀ i < 8, ¬ σ.own (off (rspOf m) i)) ∧ Mapped m.dmem (reg m .rdi) 24 ∧
    Regions σ m S [(reg m .rdi, 24)] ∧ m.df = false ∧
    ConstsAt σ S [(reg m .rdi, 24)] [(oneLabel, eNew 1 0 0), (genLabel, eGen)] m ∧
    Statement.TablesAt m S (clmulRodata ++ squareRodata) ∧
    (∀ t ∈ clmulRodata ++ squareRodata, ∀ i < t.2.length, ¬ σ.own (off (Kraken.label! t.1).toBitVec i)) ∧
    Statement.TablesAt m S tablesRodataI ∧
    (∀ t ∈ tablesRodataI, ∀ i < t.2.length, ¬ σ.own (off (Kraken.label! t.1).toBitVec i)) ∧
    RefTableAt σ S keccakHeadLabel (strRefs keccakHeadNames) m ∧
    RefTableAt σ S jumpColumnsLabel (strRefs jumpColumnNames) m ∧
    Statement.TablesAt m S (stateDerivedRodata ++ flushesRodata ++ flushesArithRodata) ∧
    (∀ t ∈ stateDerivedRodata ++ flushesRodata ++ flushesArithRodata, ∀ i < t.2.length,
      ¬ σ.own (off (Kraken.label! t.1).toBitVec i)) ∧
    RefTableAt σ S derefColumnsLabel (strRefs derefColumnNames) m ∧
    RefTableAt σ S setColumnsLabel (strRefs setColumnNames) m ∧
    RefTableAt σ S arithColumnsLabel (strRefs arithColumnNames) m ∧
    RefTableAt σ S towerLanesLabel (towerLanesSlices.map fun t ↦ (t.1, t.2.length / 16)) m ∧
    Statement.ApartTables (reg m .rdi) 24 tablesRodataI ∧
    Apart (reg m .rdi) 24 (Kraken.label! keccakHeadLabel).toBitVec (16 * (strRefs keccakHeadNames).length) ∧
    LayoutLinked ∧
    Statement.TablesAt m S Statement.Keccak.keccakFTables ∧
    (∀ t ∈ Statement.Keccak.keccakFTables, ∀ i < t.2.length, ¬ σ.own (off (Kraken.label! t.1).toBitVec i)) ∧
    VcJtAt m S ∧ VcJtOwn σ ∧
    FmtConstsAt m.dmem ∧ ∀ r ∈ fmtConstRegions, Statement.BufAt m S r.1 r.2 ∧ ∀ i < r.2, ¬ σ.own (off r.1 i)

/-- `tables()`'s postcondition: memory changed only in the result, the runtime's memory, the stack and what was
unmapped; the result holds `tablesRs`, and the blocks it owns are the call's new live blocks (every temporary
freed); the runtime given nothing (`NoGift`); the hole left alone (`HoleKept`: no callee maps a byte of the hole). -/
def TablesPostI (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  ∃ σ' s, RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧ NoGift σ σ' m ∧
    TablesAt m'.dmem (reg m .rdi) tablesRs s ∧ NewBlocks S σ σ' m m' s.blocks ∧ m'.df = false ∧ HoleKept m m'

/-- **`tables`' contract**: a failed allocation ends at a stop entry. -/
def TablesSpecI (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! tablesLabel) (TablesPreI rt S σ) (TablesPostI rt S σ)

end

end ProverAsm.Bus.X64.LayoutTables

end
