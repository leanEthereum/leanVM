module

public import Elf.X64.Sym.Cfg.RtKeep
public import ProverAsm.Bus.X64.LayoutTables.ContractFlushes

/-!
# The contracts of the builders `verifier::layout::tables` calls

`Flushes::memory`, `memory_if_any`, `memory_cols` and `bytecode`, each in the shape of `StateDerivedSpec`: the
`Flushes` at RDI gains one push row and one pull row (`RowsPost`), the rows the model's method appends
(`rowOf`), every form in them a copy the call built; the forms moved in are freed. Then `layout_limb`,
`value_column`, `flushes_arith`, and `flushes_keccak`'s closures `limb` and `placed`, each stated against the
Rust-shaped model (`Model/Layout/Verifier/Tables.lean`).

The stack each needs is its own frame (the return address, its pushes and its locals, read off the pinned
assembly) on top of its callees', with `Sr` the stack `col`, `prod`, `pair`, `free`, `malloc` and the other
leaves' contracts are taken at, and `H` a bound on the height of the forms it clones (`CountedClosureSpec`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutTables

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Model.Layout.Verifier
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)

/-! ## What the contracts share -/

/-- The words `xs` from `a`, a `&[usize]`'s elements. -/
def NatsAt (d : DataMem) (a : BitVec 64) (xs : List Nat) : Prop :=
  ∀ i (h : i < xs.length), UsizeAt d (off a (8 * i)) xs[i]

/-- An `Option<usize>` as two words, its discriminant `tag` and its value `v` (any for `None`). -/
def OptIs (tag v : BitVec 64) : Option Nat → Prop
  | none => tag = 0
  | some n => tag = 1 ∧ v.toNat = n

/-- The one row each of `g`'s `push` and `pull` holds, for `g` a method applied to an empty `Flushes`: what the
method appends (each method ends in one `pair`). -/
def rowOf (g : FlushesRs) : List FormRs × List FormRs := (g.push.headD [], g.pull.headD [])

section
variable [Kraken.Labels]

/-- A call's entry: the runtime's precondition, the direction flag clear, RSP 8 past a multiple of 16 (the ABI's;
the callees store vectors to their frames aligned) and the return address not the runtime's. -/
def EntryOk (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ ∀ i < 8, ¬ σ.own (off (rspOf m) i)

/-- The read-only data the builders and their callees read: `E::ONE` and `E::GEN` (`ConstsAt`), and `clmul`'s,
`E::square`'s, `state_derived`'s and `flushesRodata`'s constants at their labels, aligned as `tableAlign` has them,
apart from the stack and from `areas` (what the call writes), none of them the runtime's. -/
def FlushesConstsAt (σ : RtState) (S : Nat) (areas : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  ConstsAt σ S areas [(oneLabel, eNew 1 0 0), (genLabel, eGen)] m ∧
    ∀ ts ∈ [clmulRodata, squareRodata, stateDerivedRodata, flushesRodata], Statement.TablesAt m S ts ∧
      (∀ b ∈ areas, Statement.ApartTables b.1 b.2 ts) ∧
      ∀ t ∈ ts, ∀ i < t.2.length, ¬ σ.own (off (Kraken.label! t.1).toBitVec i)

/-- `FlushesConstsAt` apart from fewer areas. -/
theorem FlushesConstsAt.sub {σ : RtState} {S : Nat} {areas areas' : List (BitVec 64 × Nat)} {m : MachineData}
    (h : FlushesConstsAt σ S areas m) (hs : ∀ r ∈ areas', r ∈ areas) : FlushesConstsAt σ S areas' m :=
  ⟨fun c hc => ⟨(h.1 c hc).1, (h.1 c hc).2.1, fun r hr => (h.1 c hc).2.2.1 r (hs r hr), (h.1 c hc).2.2.2⟩,
    fun ts hts => ⟨(h.2 ts hts).1, fun b hb => (h.2 ts hts).2.1 b (hs b hb), (h.2 ts hts).2.2⟩⟩

/-- A `Flushes` at `a`: `push` with buffer `bP` and `lP` rows, `pull` with buffer `bL` and `lL` rows, each
buffer's block below `2^63` bytes and live. -/
def SelfAt (σ : RtState) (d : DataMem) (a : BitVec 64) (bP bL : Buf) (lP lL : Nat) : Prop :=
  VecHdrAt d a bP lP ∧ VecHdrAt d (off a 24) bL lL ∧ 24 * bP.cap < 2 ^ 63 ∧ 24 * bL.cap < 2 ^ 63 ∧
    BlocksLive σ d (bP.block 24 ++ bL.block 24)

/-- A method's arguments: the regions `rs` it reads or writes (the `Flushes` first) mapped and apart from the
runtime's GOT slots, none of them the runtime's; the blocks `blocks` the forms passed own live; the regions, the
stack, the `Flushes`' buffers and those blocks pairwise apart. -/
def ArgsOk (σ : RtState) (S : Nat) (bP bL : Buf) (rs blocks : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  (∀ r ∈ rs, Mapped m.dmem r.1 r.2 ∧ GotApart r.1 r.2) ∧ NotOwned σ rs ∧ BlocksLive σ m.dmem blocks ∧
    Statement.TranscriptTier.Disjoint (rs ++ stackRegion m S :: (bP.block 24 ++ bL.block 24 ++ blocks))

/-- **A method's return**: the runtime goes to some `σ'`, memory changes only in the `Flushes` at `a`, its two old
buffers, the blocks `gone` of the forms moved in, the runtime's memory, the stack and what was unmapped
(`RtPost`); `push` has buffer `bP'` and `lP + 1` rows, the old rows' bytes then the `Vec<Form>` holding `push`
(`sP`), and `pull` likewise with `pull` (`sL`); each new buffer below `2^63` bytes, live, the old one or handed out
of the runtime's memory, unmapped memory, either old buffer or `gone` (`bytecode` frees the operands before it pushes
the row); the live blocks the old ones with the old buffers and
`gone` replaced by the new buffers and the rows' blocks, those handed out of the runtime's memory, unmapped memory
or `gone`, pairwise apart; the `Flushes` not the runtime's; the direction flag clear; the hole left alone
(`HoleKept`).
The blocks it gives back may be gone from memory (`RtPostGive`). -/
def RowsPost (rt : Runtime) (S : Nat) (σ : RtState) (a : BitVec 64) (bP bL : Buf) (lP lL : Nat)
    (push pull : List FormRs) (gone : List (BitVec 64 × Nat)) (m m' : MachineData) : Prop :=
  let old := bP.block 24 ++ bL.block 24
  ∃ σ' bP' bL' sP sL, NativeRustcX64.Sym.Cfg.RtPostGive rt S σ σ' (fun p ↦ InRange a 48 p ∨ InRegions (old ++ gone) p)
      (InRegions (old ++ gone)) m m' ∧
    VecHdrAt m'.dmem a bP' (lP + 1) ∧ VecHdrAt m'.dmem (off a 24) bL' (lL + 1) ∧
    24 * bP'.cap < 2 ^ 63 ∧ 24 * bL'.cap < 2 ^ 63 ∧
    BytesAt m'.dmem bP'.ptr (bytesOf m.dmem bP.ptr (24 * lP)) ∧
    BytesAt m'.dmem bL'.ptr (bytesOf m.dmem bL.ptr (24 * lL)) ∧
    FormsAt m'.dmem (off bP'.ptr (24 * lP)) push sP ∧ FormsAt m'.dmem (off bL'.ptr (24 * lL)) pull sL ∧
    let fresh := sP.blocks ++ sL.blocks
    BlocksLive σ' m'.dmem (bP'.block 24 ++ bL'.block 24) ∧
    SwapLive σ σ' (old ++ gone) (bP'.block 24 ++ bL'.block 24 ++ fresh) ∧
    (bP' = bP ∨ ∀ b ∈ bP'.block 24, Handed S σ σ' (InRegions (old ++ gone)) m m' b.1 b.2) ∧
    (bL' = bL ∨ ∀ b ∈ bL'.block 24, Handed S σ σ' (InRegions (old ++ gone)) m m' b.1 b.2) ∧
    (∀ b ∈ fresh, Handed S σ σ' (InRegions gone) m m' b.1 b.2) ∧
    fresh.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) ∧ NotOwned σ' [(a, 48)] ∧ m'.df = false ∧ HoleKept m m'

/-- A function returning a `Form` at `a`: the runtime goes to some `σ'`, memory changes only in the result, the
runtime's memory, the stack and what was unmapped; the result holds `f`, its tree `n`'s blocks the call's new live
blocks; its height word at most `1` (the result is insert-built with at most 25 entries, and an insert-built
`BTreeMap` (B = 6, nodes split into halves of at least 5 keys) with at most 70 entries has height ≤ 1); the result
not the runtime's; the direction flag clear; the hole left alone (`HoleKept`). -/
def FormPost (rt : Runtime) (S : Nat) (σ : RtState) (a : BitVec 64) (f : FormRs) (m m' : MachineData) : Prop :=
  ∃ σ' n, RtPost rt S σ σ' (InRange a 24) m m' ∧ FormAt m'.dmem a f n ∧ NewBlocks S σ σ' m m' (formBlocks n) ∧
    HeightsAt m'.dmem a 1 1 ∧ NotOwned σ' [(a, 24)] ∧ m'.df = false ∧ HoleKept m m'

end

/-! ## `Flushes::memory` -/

/-- `<verifier::layout::Flushes>::memory`. -/
def memoryLabel : Label := "_RNvMs0_NtCs2L9M1WNSt1a_8verifier6layoutNtB5_7Flushes6memory"

/-- `memory`'s stack: its 208 bytes (the return address, four pushes, 168 bytes of locals) and its callees'. -/
def memoryStack (Sr H : Nat) : Nat := countedClosureStack Sr H + 208

section
variable [Kraken.Labels]

/-- `Flushes::memory(&mut self, address, count, values)`'s precondition, with `S` bytes of stack and the runtime at
`σ`: `EntryOk`; RDI a `Flushes` (`SelfAt`); RSI the 24 bytes of the form `address` moved in, holding `fA`, its
tree `tA`; RDX `count`; RCX the three forms `values` (trees `tv`); every form's height at most `H`; `ArgsOk` for
the `Flushes`, the address and the values, the address's and the values' trees; `FlushesConstsAt` apart from the
`Flushes` and its buffers. -/
def MemoryPre (rt : Runtime) (S H : Nat) (σ : RtState) (bP bL : Buf) (lP lL : Nat) (fA : FormRs) (tA : Option Node)
    (vs : Vector FormRs 3) (tv : List (Option Node)) (m : MachineData) : Prop :=
  let a := reg m .rdi
  let rs := [(a, 48), (reg m .rsi, 24), (reg m .rcx, 72)]
  EntryOk rt S σ m ∧ SelfAt σ m.dmem a bP bL lP lL ∧ FormAt m.dmem (reg m .rsi) fA tA ∧
    FormSliceAt m.dmem (reg m .rcx) vs.toList tv ∧ HeightsAt m.dmem (reg m .rsi) 1 H ∧
    HeightsAt m.dmem (reg m .rcx) 3 H ∧ ArgsOk σ S bP bL rs (formBlocks tA ++ tv.flatMap formBlocks) m ∧
    FlushesConstsAt σ S (rs ++ bP.block 24 ++ bL.block 24) m

/-- `memory`'s postcondition: `RowsPost` with the row `memory` appends, the address's tree freed. -/
def MemoryPost (rt : Runtime) (S : Nat) (σ : RtState) (bP bL : Buf) (lP lL : Nat) (fA : FormRs) (tA : Option Node)
    (vs : Vector FormRs 3) (m m' : MachineData) : Prop :=
  let r := rowOf (({} : FlushesRs).memory fA (reg m .rdx).toNat vs)
  RowsPost rt S σ (reg m .rdi) bP bL lP lL r.1 r.2 (formBlocks tA) m m'

end

section
variable [Host]

/-- **`Flushes::memory`'s contract**: a failed allocation ends at a stop entry. -/
def MemorySpec (rt : Runtime) (Sr : Nat) : Prop :=
  ∀ S H σ bP bL lP lL fA tA vs tv, memoryStack Sr H ≤ S → SpecOrStop (Kraken.label! memoryLabel)
    (MemoryPre rt S H σ bP bL lP lL fA tA vs tv) (MemoryPost rt S σ bP bL lP lL fA tA vs)

end

/-! ## `Flushes::memory_if_any` -/

/-- `<verifier::layout::Flushes>::memory_if_any`. -/
def memoryIfAnyLabel : Label := "_RNvMs0_NtCs2L9M1WNSt1a_8verifier6layoutNtB5_7Flushes13memory_if_any"

/-- `memory_if_any`'s stack: its 912 bytes (the return address, six pushes, 856 bytes of locals) and its callees',
the counter, a sum of at most 69 terms, of height at most `1`. -/
def memoryIfAnyStack (Sr H : Nat) : Nat := countedClosureStack Sr (H + 1) + 912

section
variable [Kraken.Labels]

/-- `Flushes::memory_if_any(&mut self, flags, address, count, values)`'s precondition: as `MemoryPre`, with RSI
and RDX the slice `flags` (`fl`, at most 34 of them: the counter's `2 · fl.length + 1 ≤ 69` terms, and an
insert-built tree of at most 70 entries has height ≤ 1), not null if there is a flag (the code skips the flags for a
null pointer), RCX the address, R8 `count`, R9 the values. -/
def MemoryIfAnyPre (rt : Runtime) (S H : Nat) (σ : RtState) (bP bL : Buf) (lP lL : Nat) (fl : List Nat)
    (fA : FormRs) (tA : Option Node) (vs : Vector FormRs 3) (tv : List (Option Node)) (m : MachineData) : Prop :=
  let a := reg m .rdi
  let rs := [(a, 48), (reg m .rsi, 8 * fl.length), (reg m .rcx, 24), (reg m .r9, 72)]
  EntryOk rt S σ m ∧ SelfAt σ m.dmem a bP bL lP lL ∧ NatsAt m.dmem (reg m .rsi) fl ∧
    (fl ≠ [] → reg m .rsi ≠ 0) ∧ (reg m .rdx).toNat = fl.length ∧ fl.length ≤ 34 ∧ FormAt m.dmem (reg m .rcx) fA tA ∧
    FormSliceAt m.dmem (reg m .r9) vs.toList tv ∧ HeightsAt m.dmem (reg m .rcx) 1 H ∧
    HeightsAt m.dmem (reg m .r9) 3 H ∧ ArgsOk σ S bP bL rs (formBlocks tA ++ tv.flatMap formBlocks) m ∧
    FlushesConstsAt σ S (rs ++ bP.block 24 ++ bL.block 24) m

/-- `memory_if_any`'s postcondition: `RowsPost` with the row `memory_if_any` appends, the address's tree freed. -/
def MemoryIfAnyPost (rt : Runtime) (S : Nat) (σ : RtState) (bP bL : Buf) (lP lL : Nat) (fl : List Nat)
    (fA : FormRs) (tA : Option Node) (vs : Vector FormRs 3) (m m' : MachineData) : Prop :=
  let r := rowOf (({} : FlushesRs).memoryIfAny fl fA (reg m .r8).toNat vs)
  RowsPost rt S σ (reg m .rdi) bP bL lP lL r.1 r.2 (formBlocks tA) m m'

end

section
variable [Host]

/-- **`Flushes::memory_if_any`'s contract**: a failed allocation ends at a stop entry. -/
def MemoryIfAnySpec (rt : Runtime) (Sr : Nat) : Prop :=
  ∀ S H σ bP bL lP lL fl fA tA vs tv, memoryIfAnyStack Sr H ≤ S → SpecOrStop (Kraken.label! memoryIfAnyLabel)
    (MemoryIfAnyPre rt S H σ bP bL lP lL fl fA tA vs tv) (MemoryIfAnyPost rt S σ bP bL lP lL fl fA tA vs)

end

/-! ## `Flushes::memory_cols` -/

/-- `<verifier::layout::Flushes>::memory_cols`. -/
def memoryColsLabel : Label := "_RNvMs0_NtCs2L9M1WNSt1a_8verifier6layoutNtB5_7Flushes11memory_cols"

/-- `memory_cols`' stack: its 224 bytes (the return address, six pushes, 168 bytes of locals) and `memory`'s. -/
def memoryColsStack (Sr H : Nat) : Nat := memoryStack Sr H + 224

section
variable [Kraken.Labels]

/-- `Flushes::memory_cols(&mut self, address, count, columns)`'s precondition: as `MemoryPre`, with RSI the address,
RDX `count`, RCX and R8 the slice `columns` (`cs`), one to three of them. The pinned assembly reads `columns[0]`
with no test of the length (`movq (%r12), %r14`), builds limb 1 only when the length is at least 2
(`cmpq $2, %r13; jb`) and limb 2 only when it is 3 (`cmpq $3, %r13; jne`). -/
def MemoryColsPre (rt : Runtime) (S H : Nat) (σ : RtState) (bP bL : Buf) (lP lL : Nat) (fA : FormRs)
    (tA : Option Node) (cs : List Nat) (m : MachineData) : Prop :=
  let a := reg m .rdi
  let rs := [(a, 48), (reg m .rsi, 24), (reg m .rcx, 8 * cs.length)]
  EntryOk rt S σ m ∧ SelfAt σ m.dmem a bP bL lP lL ∧ FormAt m.dmem (reg m .rsi) fA tA ∧
    HeightsAt m.dmem (reg m .rsi) 1 H ∧ NatsAt m.dmem (reg m .rcx) cs ∧ (reg m .r8).toNat = cs.length ∧
    0 < cs.length ∧ cs.length ≤ 3 ∧
    ArgsOk σ S bP bL rs (formBlocks tA) m ∧ FlushesConstsAt σ S (rs ++ bP.block 24 ++ bL.block 24) m

/-- `memory_cols`' postcondition: `RowsPost` with the row `memory_cols` appends, the address's tree freed. -/
def MemoryColsPost (rt : Runtime) (S : Nat) (σ : RtState) (bP bL : Buf) (lP lL : Nat) (fA : FormRs)
    (tA : Option Node) (cs : List Nat) (m m' : MachineData) : Prop :=
  let r := rowOf (({} : FlushesRs).memoryCols fA (reg m .rdx).toNat cs)
  RowsPost rt S σ (reg m .rdi) bP bL lP lL r.1 r.2 (formBlocks tA) m m'

end

section
variable [Host]

/-- **`Flushes::memory_cols`' contract**: a failed allocation ends at a stop entry. -/
def MemoryColsSpec (rt : Runtime) (Sr : Nat) : Prop :=
  ∀ S H σ bP bL lP lL fA tA cs, memoryColsStack Sr H ≤ S → SpecOrStop (Kraken.label! memoryColsLabel)
    (MemoryColsPre rt S H σ bP bL lP lL fA tA cs) (MemoryColsPost rt S σ bP bL lP lL fA tA cs)

end

/-! ## `Flushes::bytecode` -/

/-- `<verifier::layout::Flushes>::bytecode`. -/
def bytecodeLabel : Label := "_RNvMs0_NtCs2L9M1WNSt1a_8verifier6layoutNtB5_7Flushes8bytecode"

/-- `bytecode`'s stack: its 304 bytes (the return address, six pushes, 248 bytes of locals) and its callees'. -/
def bytecodeStack (Sr H : Nat) : Nat := countedClosureStack Sr H + 304

section
variable [Kraken.Labels]

/-- `Flushes::bytecode(&mut self, pc, count, opcode, operands)`'s precondition: as `MemoryPre`, with RSI `pc`, RDX
`count`, RCX `opcode`, R8 the 24 bytes of the `Vec<Form>` `operands` moved in, holding `ops` in the blocks `so`,
at least one operand (a `Vec` without a block has any aligned pointer, also one into the stack), each nonempty and of
height at most `H`. The code passes `[constant(gpow(opcode))] ++ operands`, cloned by
`concat`, to `counted` as its suffix, whose heights `counted` reads: `spec_extend` gives an
empty form's clone a stale height word, so only a nonempty operand's height carries. Every caller passes `col` and
`constant` forms (`Model/Layout/Verifier/Tables.lean`), each one term. The constants (`FlushesConstsAt`) are apart
from the operands' blocks too: the code reads them after it frees the operands. -/
def BytecodePre (rt : Runtime) (S H : Nat) (σ : RtState) (bP bL : Buf) (lP lL : Nat) (ops : List FormRs)
    (so : FormsShape) (m : MachineData) : Prop :=
  let a := reg m .rdi
  let rs := [(a, 48), (reg m .r8, 24)]
  EntryOk rt S σ m ∧ SelfAt σ m.dmem a bP bL lP lL ∧ FormsAt m.dmem (reg m .r8) ops so ∧
    ops ≠ [] ∧ (∀ f ∈ ops, f.terms ≠ []) ∧ HeightsAt m.dmem so.buf.ptr ops.length H ∧ ArgsOk σ S bP bL rs so.blocks m ∧
    FlushesConstsAt σ S (rs ++ bP.block 24 ++ bL.block 24 ++ so.blocks) m

/-- `bytecode`'s postcondition: `RowsPost` with the row `bytecode` appends, the operands' vector freed. -/
def BytecodePost (rt : Runtime) (S : Nat) (σ : RtState) (bP bL : Buf) (lP lL : Nat) (ops : List FormRs)
    (so : FormsShape) (m m' : MachineData) : Prop :=
  let r := rowOf (({} : FlushesRs).bytecode (reg m .rsi).toNat (reg m .rdx).toNat (reg m .rcx).toNat ops)
  RowsPost rt S σ (reg m .rdi) bP bL lP lL r.1 r.2 so.blocks m m'

end

section
variable [Host]

/-- **`Flushes::bytecode`'s contract**, its operands of height `0` (every caller's are `col` and `constant` leaves):
a failed allocation ends at a stop entry. -/
def BytecodeSpec (rt : Runtime) (Sr : Nat) : Prop :=
  ∀ S σ bP bL lP lL ops so, bytecodeStack Sr 0 ≤ S → SpecOrStop (Kraken.label! bytecodeLabel)
    (BytecodePre rt S 0 σ bP bL lP lL ops so) (BytecodePost rt S σ bP bL lP lL ops so)

end

/-! ## `layout_limb` -/

/-- `verifier::layout::layout_limb`. -/
def layoutLimbLabel : Label := "_RNvNtCs2L9M1WNSt1a_8verifier6layout11layout_limb"

/-- `layout_limb`'s stack: its 544 bytes (the return address, six pushes, 488 bytes of locals) and its callees'. -/
def layoutLimbStack (Sr : Nat) : Nat := Sr + 544

section
variable [Kraken.Labels]

/-- `layout_limb(even, odd, flag, missing)`'s precondition: `EntryOk`; RDI the 24 bytes of the result `Form`,
neither the runtime's nor on the stack; RSI and RDX `even`, RCX and R8 `odd`, R9 `flag`; `missing` the two words
past the return address, which are not the runtime's; `FlushesConstsAt` apart from the result. -/
def LayoutLimbPre (rt : Runtime) (S : Nat) (σ : RtState) (e o : Option Nat) (miss : Option Nat) (m : MachineData) :
    Prop :=
  let sp := rspOf m
  EntryOk rt S σ m ∧ OptIs (reg m .rsi) (reg m .rdx) e ∧ OptIs (reg m .rcx) (reg m .r8) o ∧
    (∃ tag v : BitVec 64, UsizeAt m.dmem (off sp 8) tag.toNat ∧ UsizeAt m.dmem (off sp 16) v.toNat ∧
      OptIs tag v miss) ∧ (∀ i < 16, ¬ σ.own (off sp (8 + i))) ∧ Apart (off sp 8) 16 (reg m .rdi) 24 ∧
    Mapped m.dmem (reg m .rdi) 24 ∧ Regions σ m S [(reg m .rdi, 24)] ∧ FlushesConstsAt σ S [(reg m .rdi, 24)] m

/-- `layout_limb`'s postcondition: `FormPost` with `layoutLimbRs even odd flag missing`; the result a leaf, its
height word `0` (a sum of at most three terms). -/
def LayoutLimbPost (rt : Runtime) (S : Nat) (σ : RtState) (e o : Option Nat) (miss : Option Nat)
    (m m' : MachineData) : Prop :=
  FormPost rt S σ (reg m .rdi) (layoutLimbRs e o (reg m .r9).toNat miss) m m' ∧ HeightsAt m'.dmem (reg m .rdi) 1 0

end

section
variable [Host]

/-- **`layout_limb`'s contract**: a failed allocation ends at a stop entry. -/
def LayoutLimbSpec (rt : Runtime) (Sr : Nat) : Prop :=
  ∀ S σ e o miss, layoutLimbStack Sr ≤ S → SpecOrStop (Kraken.label! layoutLimbLabel)
    (LayoutLimbPre rt S σ e o miss) (LayoutLimbPost rt S σ e o miss)

end

/-! ## The drop glue of `array::IntoIter<Option<Form>, 3>`, on an empty range -/

/-- `core::ptr::drop_glue::<core::array::iter::IntoIter<Option<verifier::layout::Form>, 3>>`. -/
def intoIterDropLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtB4_5array4iter8IntoIterINtNtB4_6option6OptionNtNtCs2L9M1WNSt1a_8verifier6layout4FormEKj3_EEB1v_"

/-- The glue's frame below the return address: six pushes and 24 bytes of locals. -/
def intoIterDropFrame : Nat := 72

/-- The glue's precondition, with `S` bytes of stack, at least its frame: RDI the iterator, whose alive range
(its words 0 and 8, `start` and `end`) is empty, the 16 bytes off the stack. Only this case is stated: `layout_limb`
drops its iterators only after it has taken each element. -/
def IntoIterDropEmptyPre (S : Nat) (m : MachineData) : Prop :=
  StackOk m S ∧ intoIterDropFrame ≤ S ∧ OffStack m S (reg m .rdi) 16 ∧
    ∃ a : Nat, UsizeAt m.dmem (reg m .rdi) a ∧ UsizeAt m.dmem (off (reg m .rdi) 8) a

/-- The glue's postcondition on an empty range: the callee-saved registers kept, memory changed only on the
scratch stack, the direction flag kept. -/
def IntoIterDropEmptyPost (S : Nat) (m m' : MachineData) : Prop :=
  Saved m m' ∧ SameOutside m.dmem m'.dmem (scratch m S) ∧ m'.df = m.df

section
variable [Host]

/-- **The glue's contract on an empty range**, a pure leaf. A general contract of the glue (any alive range, each
`Some` form freed) may replace it later. -/
def IntoIterDropEmptySpec (S : Nat) : Prop :=
  Spec (Kraken.label! intoIterDropLabel) (IntoIterDropEmptyPre S) (IntoIterDropEmptyPost S)

end

/-! ## `value_column` -/

/-- `verifier::layout::value_column`. -/
def valueColumnLabel : Label := "_RNvNtCs2L9M1WNSt1a_8verifier6layout12value_column"

/-- The arguments `value_column(from, to, at)` returns on: an empty range, a whole aligned lane, or one of
`VALUE_WORDS` (`value_word` panics past them). -/
def ValueColumnArgs (f t a : Nat) : Prop :=
  t ≤ f ∨ (f % 8 = 0 ∧ t = f + 8 ∧ a = 0) ∨ (f, t, a) ∈ valueWordsRs

/-- `value_column`'s precondition, with `S` bytes of stack: RDI, RSI and RDX `from`, `to` and `at`, in
`ValueColumnArgs`; its jump table (`VcJtAt`) at its label, apart from the stack. -/
def ValueColumnPre [Kraken.Labels] (S : Nat) (m : MachineData) : Prop :=
  StackOk m S ∧ ValueColumnArgs (reg m .rdi).toNat (reg m .rsi).toNat (reg m .rdx).toNat ∧
    VcJtAt m S

/-- `value_column`'s postcondition: the callee-saved registers kept; RAX the discriminant of
`valueColumnRs from to at` and, for `Some`, RDX its column; memory changed only on the scratch stack; the direction
flag kept. -/
def ValueColumnPost (S : Nat) (m m' : MachineData) : Prop :=
  Saved m m' ∧ OptIs (reg m' .rax) (reg m' .rdx)
      (valueColumnRs (reg m .rdi).toNat (reg m .rsi).toNat (reg m .rdx).toNat) ∧
    SameOutside m.dmem m'.dmem (scratch m S) ∧ m'.df = m.df

section
variable [Host]

/-- **`value_column`'s contract.** -/
def ValueColumnSpec (S : Nat) : Prop := Spec (Kraken.label! valueColumnLabel) (ValueColumnPre S) (ValueColumnPost S)

end

/-! ## `flushes_arith` -/

/-- `verifier::layout::flushes_arith`. -/
def flushesArithLabel : Label := "_RNvNtCs2L9M1WNSt1a_8verifier6layout13flushes_arith"

/-- `flushes_arith`'s stack: its 688 bytes (the return address, six pushes, 632 bytes of locals) and its callees',
every form it builds a leaf. -/
def flushesArithStack (Sr : Nat) : Nat := memoryColsStack Sr 0 + bytecodeStack Sr 0 + 688

/-- A `Flushes`' two buffers below `2^63` bytes, as the `Flushes` methods' contracts need them. -/
abbrev FlCap (s : FlushesShape) : Prop := 24 * s.push.buf.cap < 2 ^ 63 ∧ 24 * s.pull.buf.cap < 2 ^ 63

section
variable [Kraken.Labels]

/-- `flushes_arith(opcode, multiply)`'s precondition: `EntryOk`; RDI the 48 bytes of the returned `Flushes`,
neither the runtime's nor on the stack; RSI `opcode`; DL `multiply`; `FlushesConstsAt` apart from the result;
`ARITH_COLUMNS`' names and `TOWER_LANES`' slices (`flushesArithRodata`) at their labels, apart from the stack and
the result, none of them the runtime's, and the two tables of slices (`RefTableAt`). -/
def FlushesArithPre (rt : Runtime) (S : Nat) (σ : RtState) (mul : Bool) (m : MachineData) : Prop :=
  let a := reg m .rdi
  EntryOk rt S σ m ∧ (reg m .rdx).toNat % 256 = mul.toNat ∧ Mapped m.dmem a 48 ∧ Regions σ m S [(a, 48)] ∧
    FlushesConstsAt σ S [(a, 48)] m ∧ Statement.TablesAt m S flushesArithRodata ∧
    Statement.ApartTables a 48 flushesArithRodata ∧
    (∀ t ∈ flushesArithRodata, ∀ i < t.2.length, ¬ σ.own (off (Kraken.label! t.1).toBitVec i)) ∧
    RefTableAt σ S arithColumnsLabel (strRefs arithColumnNames) m ∧
    RefTableAt σ S towerLanesLabel (towerLanesSlices.map fun t ↦ (t.1, t.2.length / 16)) m

/-- `flushes_arith`'s postcondition: memory changed only in the result, the runtime's memory, the stack and what
was unmapped; the result holds `flushesArithRs opcode multiply`, its two buffers below `2^63` bytes, the blocks it
owns the call's new live blocks; the result not the runtime's; the direction flag clear; the hole left alone
(`HoleKept`). -/
def FlushesArithPost (rt : Runtime) (S : Nat) (σ : RtState) (mul : Bool) (m m' : MachineData) : Prop :=
  ∃ σ' s, RtPost rt S σ σ' (InRange (reg m .rdi) 48) m m' ∧
    FlushesAt m'.dmem (reg m .rdi) (flushesArithRs (reg m .rsi).toNat mul) s ∧ FlCap s ∧
    NewBlocks S σ σ' m m' s.blocks ∧ NotOwned σ' [(reg m .rdi, 48)] ∧ m'.df = false ∧ HoleKept m m'

end

section
variable [Host]

/-- **`flushes_arith`'s contract**: a failed allocation ends at a stop entry. -/
def FlushesArithSpec (rt : Runtime) (Sr : Nat) : Prop :=
  ∀ S σ mul, flushesArithStack Sr ≤ S → SpecOrStop (Kraken.label! flushesArithLabel)
    (FlushesArithPre rt S σ mul) (FlushesArithPost rt S σ mul)

end

/-! ## `flushes_keccak`'s closures -/

/-- `flushes_keccak`'s closure `limb(e, o, high)`. -/
def keccakLimbLabel : Label := "_RNCNvNtCs2L9M1WNSt1a_8verifier6layout14flushes_keccaks4_0B5_"

/-- `limb`'s stack: its 624 bytes (the return address, six pushes, 568 bytes of locals), the 16 bytes of
`layout_limb`'s stack arguments, and `layout_limb`'s. -/
def keccakLimbStack (Sr : Nat) : Nat := layoutLimbStack Sr + 640

section
variable [Kraken.Labels]

/-- `limb(e, o, high)`'s precondition: `EntryOk`; RDI the 24 bytes of the result `Form`, neither the runtime's
nor on the stack; RSI the closure, whose words at 8, 16, 24 and 32 point to the captured `cell` (a message cell,
below 13), `val`, `in_odd` and `fill`; RDX and RCX `e`, R8 and R9 `o`; the byte past the return address `high`; the
closure, the captures and `high` off the stack (limb's frame, six pushes and 568 bytes of locals, is below its entry
RSP, and it reads the captures after its calls), not the runtime's and apart from the result; `FlushesConstsAt` apart
from the result; `keccakInRs` plus each lane below `2^64`, because the code adds `keccakInRs` to a lane with a 64-bit
wrap; `value_column`'s jump table (`VcJtAt`, `VcJtOwn`), not the runtime's. -/
def KeccakLimbPre (rt : Runtime) (S : Nat) (σ : RtState) (cell val inOdd fill : Nat) (e o : Option Nat) (high : Bool)
    (m : MachineData) : Prop :=
  let c := reg m .rsi
  let r := reg m .rdi
  EntryOk rt S σ m ∧ cell < keccakStateCellsRs ∧
    (∃ pc pv pi pf : BitVec 64, UsizeAt m.dmem (off c 8) pc.toNat ∧ UsizeAt m.dmem (off c 16) pv.toNat ∧
      UsizeAt m.dmem (off c 24) pi.toNat ∧ UsizeAt m.dmem (off c 32) pf.toNat ∧
      UsizeAt m.dmem pc cell ∧ UsizeAt m.dmem pv val ∧ UsizeAt m.dmem pi inOdd ∧ UsizeAt m.dmem pf fill ∧
      ∀ q ∈ [(off c 8, 32), (pc, 8), (pv, 8), (pi, 8), (pf, 8), (off (rspOf m) 8, 1)],
        OffStack m S q.1 q.2 ∧ Apart q.1 q.2 r 24 ∧ ∀ i < q.2, ¬ σ.own (off q.1 i)) ∧
    OptIs (reg m .rdx) (reg m .rcx) e ∧ OptIs (reg m .r8) (reg m .r9) o ∧
    (∀ n ∈ e, keccakInRs + n < 2 ^ 64) ∧ (∀ n ∈ o, keccakInRs + n < 2 ^ 64) ∧
    WordAt m.dmem (off (rspOf m) 8) 1 high.toNat ∧
    Mapped m.dmem r 24 ∧ Regions σ m S [(r, 24)] ∧ FlushesConstsAt σ S [(r, 24)] m ∧
    VcJtAt m S ∧ VcJtOwn σ

/-- `limb`'s postcondition: `FormPost` with `keccakLimbRs cell in_odd val fill e o high`. -/
def KeccakLimbPost (rt : Runtime) (S : Nat) (σ : RtState) (cell val inOdd fill : Nat) (e o : Option Nat)
    (high : Bool) (m m' : MachineData) : Prop :=
  FormPost rt S σ (reg m .rdi) (keccakLimbRs cell inOdd val fill e o high) m m'

end

section
variable [Host]

/-- **`limb`'s contract**: a failed allocation ends at a stop entry. -/
def KeccakLimbSpec (rt : Runtime) (Sr : Nat) : Prop :=
  ∀ S σ cell val inOdd fill e o high, keccakLimbStack Sr ≤ S → SpecOrStop (Kraken.label! keccakLimbLabel)
    (KeccakLimbPre rt S σ cell val inOdd fill e o high) (KeccakLimbPost rt S σ cell val inOdd fill e o high)

end

/-- `flushes_keccak`'s closure `placed(base, k)`. -/
def keccakPlacedLabel : Label := "_RNCNvNtCs2L9M1WNSt1a_8verifier6layout14flushes_keccaks6_0B5_"

/-- `placed`'s stack: its 384 bytes (the return address, six pushes, 328 bytes of locals) and its callees'. -/
def keccakPlacedStack (Sr : Nat) : Nat := Sr + 384

section
variable [Kraken.Labels]

/-- `placed(base, k)`'s precondition: `EntryOk`; RDI the 24 bytes of the result `Form`, neither the runtime's nor
on the stack; RSI the captured `place`, its eight columns; RDX the 24 bytes of the form `base` moved in, holding
`fb`, its tree `tb`, whose blocks are live, `fb` sorted, `base` a leaf (height `0`); RCX `k`, a limb of the
thirteen output cells; the result, `place`, `base`, the stack and the tree's blocks pairwise apart, the first three
not the runtime's; `FlushesConstsAt` apart from the result, `base` and `base`'s tree's blocks. -/
def KeccakPlacedPre (rt : Runtime) (S : Nat) (σ : RtState) (place : List Nat) (fb : FormRs) (tb : Option Node)
    (m : MachineData) : Prop :=
  let rs := [(reg m .rdi, 24), (reg m .rsi, 64), (reg m .rdx, 24)]
  EntryOk rt S σ m ∧ place.length = 8 ∧ NatsAt m.dmem (reg m .rsi) place ∧ FormAt m.dmem (reg m .rdx) fb tb ∧
    fb.Sorted ∧ HeightsAt m.dmem (reg m .rdx) 1 0 ∧ (reg m .rcx).toNat < 2 * keccakStateCellsRs ∧
    BlocksLive σ m.dmem (formBlocks tb) ∧ (∀ r ∈ rs, Mapped m.dmem r.1 r.2 ∧ GotApart r.1 r.2) ∧ NotOwned σ rs ∧
    Statement.TranscriptTier.Disjoint (rs ++ stackRegion m S :: formBlocks tb) ∧
    FlushesConstsAt σ S ([(reg m .rdi, 24), (reg m .rdx, 24)] ++ formBlocks tb) m

/-- `placed`'s postcondition: the runtime goes to some `σ'`, memory changes only in the result, `base`, the
runtime's memory, the stack, `base`'s tree's blocks and what was unmapped; the result holds
`keccakPlacedRs place base k`, its tree's blocks handed out of the runtime's memory, unmapped memory or `base`'s
tree, pairwise apart, replacing `base`'s tree's among the live blocks; its height word at most `1` (the result is
insert-built with at most 25 entries, and an insert-built `BTreeMap` (B = 6, nodes split into halves of at least 5
keys) with at most 70 entries has height ≤ 1); the result and `base` not the runtime's; the direction flag clear; the
hole left alone (`HoleKept`).
The blocks it gives back may be gone from memory (`RtPostGive`). -/
def KeccakPlacedPost (rt : Runtime) (S : Nat) (σ : RtState) (place : List Nat) (fb : FormRs) (tb : Option Node)
    (m m' : MachineData) : Prop :=
  let gone := formBlocks tb
  ∃ σ' n, NativeRustcX64.Sym.Cfg.RtPostGive rt S σ σ'
      (fun p ↦ InRange (reg m .rdi) 24 p ∨ InRange (reg m .rdx) 24 p ∨ InRegions gone p)
      (InRegions gone) m m' ∧
    FormAt m'.dmem (reg m .rdi) (keccakPlacedRs place fb (reg m .rcx).toNat) n ∧
    SwapLive σ σ' gone (formBlocks n) ∧ (∀ b ∈ formBlocks n, Handed S σ σ' (InRegions gone) m m' b.1 b.2) ∧
    (formBlocks n).Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) ∧
    HeightsAt m'.dmem (reg m .rdi) 1 1 ∧ NotOwned σ' [(reg m .rdi, 24), (reg m .rdx, 24)] ∧ m'.df = false ∧
    HoleKept m m'

end

section
variable [Host]

/-- **`placed`'s contract**: a failed allocation ends at a stop entry. -/
def KeccakPlacedSpec (rt : Runtime) (Sr : Nat) : Prop :=
  ∀ S σ place fb tb, keccakPlacedStack Sr ≤ S → SpecOrStop (Kraken.label! keccakPlacedLabel)
    (KeccakPlacedPre rt S σ place fb tb) (KeccakPlacedPost rt S σ place fb tb)

end

end ProverAsm.Bus.X64.LayoutTables

end
