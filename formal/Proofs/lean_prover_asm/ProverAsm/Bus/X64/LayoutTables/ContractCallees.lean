module

public import Elf.X64.Sym.Cfg.RtKeep
public import ProverAsm.Bus.X64.LayoutTables.ContractForm
public import Bridge.ProverAsm.Statement.RawVec
public import Bridge.ProverAsm.Statement.Keccak.Contracts

/-!
# The contracts of `verifier::layout::tables`' remaining callees

The verifier's copy of `do_reserve_and_handle` (`VerifierReserveSpec`, on `RawVec`'s `ReservePreFor` and
`ReservePostFor`), the verifier's `keccak_f` (`VerifierKeccakFSpec`, on the round constants and the postcondition
of the `keccak256` crate's), `Form::add_scaled` (`AddScaledSpec`), and `keccak_columns`' chain's `size_hint` on the
iterator `tables` builds (`ColumnsHintSpec`). `memset` is the runtime's `MemsetSpec`.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutTables

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Model.Layout.Verifier
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)

/-! ## `do_reserve_and_handle`, the verifier's copy -/

/-- `RawVecInner::reserve::do_reserve_and_handle::<Global>`, the copy in `verifier`: it takes the element's size in
RCX, its alignment `8` in its code (every `Vec` the verifier grows this way holds 8-aligned elements). -/
def verifierReserveLabel : Label :=
  "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs2L9M1WNSt1a_8verifier"

section
variable [Host]

/-- **The verifier's `do_reserve_and_handle`'s contract** for elements of `size` bytes: `RawVec`'s `ReservePreFor`
(no layout arguments in RCX and R8) with RCX the size, and `ReservePostFor`, the alignment `8`. -/
def VerifierReserveSpec (rt : Runtime) (S size : Nat) : Prop :=
  ∀ σ h, SpecOrStop (Kraken.label! verifierReserveLabel)
    (fun m ↦ Statement.RawVec.ReservePreFor size 8 false rt S σ h m ∧ (reg m .rcx).toNat = size)
    (Statement.RawVec.ReservePostFor size 8 rt S σ h)

end

/-! ## `keccak_f`, the verifier's -/

/-- `verifier::hash::keccak_f`. -/
def verifierKeccakFLabel : Label := "_RNvNtCs2L9M1WNSt1a_8verifier4hash8keccak_f"

/-- The verifier's `keccak_f`'s stack below RSP, in `Statement.Keccak.keccakFStack`'s convention (the return address
not counted): six pushes, the 304 bytes of `subq $304, %rsp`, and the red zone below them, which the code writes down
to `-128(%rsp)`. -/
def verifierKeccakFStack : Nat := 48 + 304 + 128

section
variable [Kraken.Labels]

/-- The verifier's `keccak_f`'s precondition: as the `keccak256` crate's (`KeccakFPre`), the same round constants
(`keccakFTables`, one label in both), with its own stack. -/
def VerifierKeccakFPre (m : MachineData) : Prop :=
  let a := reg m .rdi
  m.df = false ∧ StackOk m verifierKeccakFStack ∧
    Statement.TablesAt m verifierKeccakFStack Statement.Keccak.keccakFTables ∧
    Statement.BufAt m verifierKeccakFStack a 200 ∧ Statement.ApartTables a 200 Statement.Keccak.keccakFTables

/-- Its postcondition: the 200 bytes at RDI the lanes of `keccakF1600` of theirs, as the `keccak256` crate's. -/
def VerifierKeccakFPost (m m' : MachineData) : Prop :=
  let a := reg m .rdi
  BytesAt m'.dmem a (Statement.Transcript.lanesBytes
      (LeanVM.Semantics.keccakF1600 (Statement.Keccak.lanesOf (bytesOf m.dmem a 200)))) ∧
    Statement.Keccak.FrameDf verifierKeccakFStack (InRange a 200) m m'

end

section
variable [Host]

/-- **The verifier's `keccak_f`'s contract.** -/
def VerifierKeccakFSpec : Prop :=
  Spec (Kraken.label! verifierKeccakFLabel) VerifierKeccakFPre VerifierKeccakFPost

end

/-! ## `Form::add_scaled` -/

/-- `<verifier::layout::Form>::add_scaled`. -/
def addScaledLabel : Label := "_RNvMNtCs2L9M1WNSt1a_8verifier6layoutNtB2_4Form10add_scaled"

/-- `add_scaled`'s stack: its 368 bytes (the return address, six pushes, 312 bytes of locals) and its callees'. -/
def addScaledStack (Sr : Nat) : Nat := Sr + 368

section
variable [Kraken.Labels]

/-- `add_scaled(&mut self, &other, E::ONE)`'s precondition. The pinned code is `add_scaled` with `weight` `E::ONE`:
every call reaching it is `<Form as Add>::add` (`crates/verifier/src/layout.rs:57`, through `Form::sum`, `:37`), and
LLVM dropped the argument: the three call sites (`.Ltmp28329` in `Form::add`, `.Ltmp28000` in `flushes_keccak`'s
closure, `.Ltmp28210` in `flushes_arith`) set RDI and RSI only, and the body multiplies each coefficient by
`.Lanon.94652743c5a109e45c8ff487e7f2c5e1.51` (`E::ONE`). `RtPre`, the direction flag clear, RSP 8 past a multiple of
16 (the ABI's: the code stores to its frame with `vmovaps`); RDI the form `self` holding `f` (tree `tf`), sorted
(`FormRs.Sorted`: the search assumes a search tree; every form the model builds is, `FormRs.sum_sorted`), RSI the
form `other` holding `g` (tree `tg`); the trees' blocks live; `self`, `other`, the stack and the trees' blocks
pairwise apart, `self` none of the runtime's and apart from its GOT slots, `other`'s bytes not the runtime's;
`E::ONE` and `clmul`'s and `E::square`'s constants, apart from `self`. -/
def AddScaledPre (rt : Runtime) (S : Nat) (σ : RtState) (f g : FormRs) (tf tg : Option Node) (m : MachineData) :
    Prop :=
  let rs := [(reg m .rdi, 24), (reg m .rsi, 24)]
  let blocks := formBlocks tf ++ formBlocks tg
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ FormAt m.dmem (reg m .rdi) f tf ∧ f.Sorted ∧
    FormAt m.dmem (reg m .rsi) g tg ∧
    BlocksLive σ m.dmem blocks ∧
    (∀ r ∈ rs, Mapped m.dmem r.1 r.2) ∧ GotApart (reg m .rdi) 24 ∧ NotOwned σ rs ∧
    Statement.TranscriptTier.Disjoint (rs ++ stackRegion m S :: blocks) ∧
    ConstsAt σ S ((reg m .rdi, 24) :: formBlocks tf) [(oneLabel, eNew 1 0 0)] m ∧
    ∀ ts ∈ [clmulRodata, squareRodata], Statement.TablesAt m S ts ∧
      (∀ b ∈ (reg m .rdi, 24) :: formBlocks tf, Statement.ApartTables b.1 b.2 ts) ∧
      ∀ t ∈ ts, ∀ i < t.2.length, ¬ σ.own (off (Kraken.label! t.1).toBitVec i)

/-- `add_scaled`'s postcondition: the runtime goes to some `σ'`, memory changes only in `self`, its tree's blocks,
the runtime's memory, the stack and what was unmapped (`RtPost`); `self` holds `f.addScaled g 1`, its tree `n`'s
blocks replacing `tf`'s among the live blocks, those handed out of the runtime's memory, unmapped memory or `tf`'s
blocks, pairwise apart; its height kept at `0` (`HeightKept`); its tree occupied when `tf` was (`Occupied`); `self` not
the runtime's; `other` kept (its bytes and its tree's are not written); the direction flag clear; the hole left alone
(`HoleKept`).
The blocks it gives back may be gone from memory (`RtPostGive`). -/
def AddScaledPost (rt : Runtime) (S : Nat) (σ : RtState) (f g : FormRs) (tf : Option Node) (m m' : MachineData) :
    Prop :=
  let gone := formBlocks tf
  ∃ σ' n, NativeRustcX64.Sym.Cfg.RtPostGive rt S σ σ' (fun p ↦ InRange (reg m .rdi) 24 p ∨ InRegions gone p)
      (InRegions gone) m m' ∧
    FormAt m'.dmem (reg m .rdi) (f.addScaled g 1) n ∧ SwapLive σ σ' gone (formBlocks n) ∧
    (∀ b ∈ formBlocks n, Handed S σ σ' (InRegions gone) m m' b.1 b.2) ∧
    (formBlocks n).Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) ∧
    HeightKept m.dmem m'.dmem (reg m .rdi) (reg m .rdi) g (f.addScaled g 1).terms.length ∧
    (Occupied tf → Occupied n) ∧ NotOwned σ' [(reg m .rdi, 24)] ∧ m'.df = false ∧ HoleKept m m'

end

section
variable [Host]

/-- **`Form::add_scaled`'s contract**: a failed allocation ends at a stop entry. -/
def AddScaledSpec (rt : Runtime) (Sr : Nat) : Prop :=
  ∀ S σ f g tf tg, addScaledStack Sr ≤ S → SpecOrStop (Kraken.label! addScaledLabel)
    (AddScaledPre rt S σ f g tf tg) (AddScaledPost rt S σ f g tf)

end

/-! ## `keccak_columns`' `size_hint` -/

/-- `size_hint` of `keccak_columns`' chain `head.chain(lanes("in")).chain(out).chain(inw).chain(counts)`, the part
before `cnt_bc`. -/
def columnsHintLabel : Label :=
  "_RNvXs_NtNtNtCskADBYZwJmSU_4core4iter8adapters5chainINtB4_5ChainIBO_IBO_IBO_INtNtB6_3map3MapINtNtNtBa_5slice4iter4IterReENCNvNtCs2L9M1WNSt1a_8verifier6layout14keccak_columnss0_0EIB1c_INtNtNtBa_3ops5range5RangejENCNCB1W_00EEIB1c_B2U_NCB1W_s1_0EEIB1c_B2U_NCB1W_s2_0EEIB1c_B2U_NCB1W_s_0EENtNtNtB8_6traits8iterator8Iterator9size_hintB20_"

/-- Its stack: its 48 bytes (the return address, two pushes, 24 bytes of locals), the inner chain's return
address and the 16 bytes of red zone it uses. -/
def columnsHintStack : Nat := 48 + 8 + 16

/-- The chain as `tables` builds it, untouched, at `a`: its sixteen words (the counts' range `0..30`, `inw`'s
`0..27`, `lanes("in")`'s prefix at `p` and range `0..25`, `KECCAK_HEAD`'s slice iterator from `q`, its 288 bytes,
`out`'s range `0..36`), each `Option`'s tag `Some`. -/
def ColumnsIterAt (d : DataMem) (a p q : BitVec 64) : Prop :=
  ∀ i (h : i < 16), UsizeAt d (off a (8 * i))
    ([1, 0, 30, 1, 0, 27, 1, p.toNat, 2, 0, 25, q.toNat, q.toNat + 288, 1, 0, 36][i]'(by simpa using h))

section
variable [Kraken.Labels]

/-- `size_hint(&chain)`'s precondition: the stack; RDI the 24 bytes of the result `(usize, Option<usize>)`, off the
stack; RSI the chain (`ColumnsIterAt`), `p` and `q` not null (each is the pointer of a slice, and `0` is the empty
case of its `Option`), `q + 288` not wrapping; the result apart from the chain; the chain off the stack. -/
def ColumnsHintPre (p q : BitVec 64) (m : MachineData) : Prop :=
  StackOk m columnsHintStack ∧ ColumnsIterAt m.dmem (reg m .rsi) p q ∧ p ≠ 0 ∧ q ≠ 0 ∧
    q.toNat + 288 < 2 ^ 64 ∧
    Mapped m.dmem (reg m .rdi) 24 ∧ OffStack m columnsHintStack (reg m .rdi) 24 ∧
    Apart (reg m .rdi) 24 (reg m .rsi) 128 ∧ OffStack m columnsHintStack (reg m .rsi) 128

/-- Its postcondition: the callee-saved registers kept; the result `(n, Some(n))` for `n` the columns before
`cnt_bc`, `keccakColumnsRs.length - 1`; memory changed only in the result and on the scratch stack; the direction
flag kept. -/
def ColumnsHintPost (m m' : MachineData) : Prop :=
  let n := keccakColumnsRs.length - 1
  Saved m m' ∧ UsizeAt m'.dmem (reg m .rdi) n ∧ UsizeAt m'.dmem (off (reg m .rdi) 8) 1 ∧
    UsizeAt m'.dmem (off (reg m .rdi) 16) n ∧
    SameOutside m.dmem m'.dmem (fun x ↦ scratch m columnsHintStack x ∨ InRange (reg m .rdi) 24 x) ∧ m'.df = m.df

end

section
variable [Host]

/-- **`keccak_columns`' `size_hint`'s contract** on the chain `tables` builds. -/
def ColumnsHintSpec : Prop :=
  ∀ p q, Spec (Kraken.label! columnsHintLabel) (ColumnsHintPre p q) ColumnsHintPost

end

/-- The chain's count, `ColumnsHintPost`'s `n` plus `cnt_bc`: `KECCAK_HEAD`'s 18 names, 25 lanes, 36 output words, 27
input words, 30 counts. -/
theorem keccakColumnsRs_length : keccakColumnsRs.length = 18 + 25 + 36 + 27 + 30 + 1 := by
  simp only [keccakColumnsRs, List.length_append, List.length_map, List.length_range, List.length_cons,
    List.length_nil, keccakHeadRs, stateLanesRs, outputWordsCountRs, windowOffsetsRs, inputWordsCountRs, iwPartLoRs,
    keccakFlagsRs, valueWordsRs, keccakCountsRs, keccakReadCellsRs, keccakStateCellsRs, keccakReadsRs,
    keccakCapCellsRs, keccakSlotCellsRs]

end ProverAsm.Bus.X64.LayoutTables

end
