module

public import Bridge.ProverAsm.Statement.Build.X64
public import Bridge.ProverAsm.Statement.Bus.Layout

/-!
# The contracts of `g_pow`'s `TABLES` initializer

`isa::program::g_pow` reads `TABLES`, an `OnceLock<[Vec<K>; 2]>` (`GPowTablesMem`), through `get_or_init`:
when its `Once` word is not `0` it calls `OnceLock::initialize` (`gPowInitializeLabel`, ingested as
`Isa.FieldKClosure0`), which hands `Once::call` (`OnceCallSpec`) the closure at `gPowInitLabel` (ingested as
`Isa.FieldKClosure05`) through the vtable at `gPowInitVtableLabel`. The closure takes `TABLES`' address out of its
`Option` and builds the two tables with `spec_from_iter` (`gPowFromIterLabel`, ingested as `Isa.FieldKFromIter`),
the `Vec<K>` of the first `n` terms of `successors(Some(x), |p| Some(p * s))`: first `x = 1`, `s = g`, then, from
the first table's last power `g^(2^16 - 1)` times `g`, `x = 1`, `s = g^(2^16)`. `spec_from_iter` multiplies with
`verifier::field::clmul` (`ClmulSpec`) and its reduction inlined, allocates with `malloc` and grows the `Vec`
through `isa`'s `do_reserve_and_handle` (`Runtime.X64.Reserve.reserve_isa_spec`).

The contracts, innermost first:

- `FromIterSpec`: `spec_from_iter(out, it)` (RDI, RSI), the iterator `Take<Successors<K, _>>` at RSI (32 bytes:
  the `Option<K>`'s tag `1` and the term `x`, the closure's capture, the address of `s`, and the count `n`):
  a `Vec<K>` of `n ≥ 1` terms `x · s^i` (`powersFrom`) at RDI, its buffer a fresh live block;
- `GPowInitSpec`: `OnceLock::initialize` for `TABLES`: from `TABLES` not built or built (`GPowTablesAt`), it is
  built, with the runtime at some `σ'` that keeps every live block; memory changed only in `TABLES`, the runtime's
  memory and the stack.

Both functions allocate, so both posts state that the hole is left alone (`HoleKept`, decision 11).
-/

namespace ProverAsm.Contract.Layout.GPowInit

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64

@[expose] public section

/-- `OnceLock<[Vec<K>; 2]>::initialize` for `g_pow`'s `TABLES`. -/
def gPowInitializeLabel : Label :=
  "_RINvMNtNtCs8ZKwes1zzDd_3std4sync9once_lockINtB3_8OnceLockAINtNtCsgFX3jaOk65H_5alloc3vec3VecNtNtCs2L9M1WNSt1a_8verifier5field1KEj2_E10initializeNCINvB2_11get_or_initNCNvNtCsd8h9mZOP97a_3isa7program5g_pow0E0zEB2I_"

/-- `<Vec<K> as SpecFromIterNested<K, Take<Successors<K, _>>>>::from_iter` for `g_pow`'s closure. -/
def gPowFromIterLabel : Label :=
  "_RNvXNtNtCsgFX3jaOk65H_5alloc3vec21spec_from_iter_nestedINtB4_3VecNtNtCs2L9M1WNSt1a_8verifier5field1KEINtB2_18SpecFromIterNestedB11_INtNtNtNtCskADBYZwJmSU_4core4iter8adapters4take4TakeINtNtNtB2c_7sources10successors10SuccessorsB11_NCNCNCNvNtCsd8h9mZOP97a_3isa7program5g_pow000EEE9from_iterB3Q_"

/-- The first `n` terms of `x, x·s, x·s², …`. -/
def powersFrom (x s : K) (n : Nat) : List K := (List.range n).map fun i ↦ x * s ^ i

/-- A `K` at `a`: its 8 bytes. -/
def KWordAt (d : DataMem) (a : BitVec 64) (x : K) : Prop := KsAt d a [x]

section
variable [Kraken.Labels]

/-- `clmul`'s constants are none of the runtime's: a call into the runtime keeps them. -/
def ClmulRodataSafe (σ : RtState) : Prop :=
  ∀ t ∈ Bus.clmulRodata, ∀ i < t.2.length, ¬ σ.own (off (Kraken.label! t.1).toBitVec i)

/-- `spec_from_iter(out, it)`'s precondition, with the runtime at `σ` and `S` bytes of stack: the direction flag
clear, RSP `8` modulo `16`; the iterator's 32 bytes at RSI: the `Option`'s tag `1`, the term `x`, the address `ps` of
`s`, the count `n ≥ 1`; `s` at `ps`; the result's 24 bytes at RDI, the iterator's and `s`' bytes off the stack, none
of the runtime's and apart from its GOT slots, the result apart from the iterator and from `s`, its bytes data
memory; `clmul`'s constants at their labels (`TablesAt`), none of the runtime's. -/
def FromIterPre (rt : Runtime) (S : Nat) (σ : RtState) (x s : K) (ps : BitVec 64) (n : Nat) (m : MachineData) :
    Prop :=
  let it := reg m .rsi
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ 0 < n ∧
    UsizeAt m.dmem it 1 ∧ KWordAt m.dmem (off it 8) x ∧ UsizeAt m.dmem (off it 16) ps.toNat ∧
    UsizeAt m.dmem (off it 24) n ∧ KWordAt m.dmem ps s ∧
    Regions σ m S [(reg m .rdi, 24), (it, 32), (ps, 8)] ∧ Mapped m.dmem (reg m .rdi) 24 ∧
    TablesAt m S Bus.clmulRodata ∧ ClmulRodataSafe σ

/-- `spec_from_iter`'s return: at RDI a `Vec<K>` of capacity `cap ≥ n`, its buffer `p` a fresh block of `8 · cap`
bytes holding `powersFrom x s n`, length `n`; memory changed only at RDI, the runtime's memory and the stack, the
runtime given nothing; the live blocks the entry's and `p`'s; the direction flag clear; the hole left alone
(`HoleKept`). -/
def FromIterPost (rt : Runtime) (S : Nat) (σ : RtState) (x s : K) (n : Nat) (m m' : MachineData) : Prop :=
  let out := reg m .rdi
  ∃ (σ' : RtState) (p : BitVec 64) (cap : Nat), m'.df = false ∧ RtPost rt S σ σ' (InRange out 24) m m' ∧
    NoGift σ σ' m ∧ σ'.live = (p, 8 * cap) :: σ.live ∧ n ≤ cap ∧ UsizeAt m'.dmem out cap ∧
    UsizeAt m'.dmem (off out 8) p.toNat ∧
    UsizeAt m'.dmem (off out 16) n ∧ Fresh S σ σ' m m' p (8 * cap) ∧ KsAt m'.dmem p (powersFrom x s n) ∧
    HoleKept m m'

/-- `OnceLock::initialize`'s precondition for `TABLES`, with the runtime at `σ` and `S` bytes of stack: the
direction flag clear, RSP `8` modulo `16`; `TABLES` built or not (`GPowTablesAt`), off the stack and apart from the
runtime's GOT slots; the initializer's vtable holding its closure, the slot off the stack (`initialize` writes its
frame before `Once::call` reads it); `clmul`'s constants at their labels, none of the runtime's, apart from `TABLES`
(`Once::call` writes its word before the closure reads them). -/
def GPowInitPre (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ GPowTablesAt σ m.dmem ∧
    OffStack m S (addrOf gPowTablesLabel) 56 ∧ GotApart (addrOf gPowTablesLabel) 56 ∧
    GPowInitVtableAt m.dmem ∧ OffStack m S (addrOf gPowInitVtableLabel + 32#64) 8 ∧
    TablesAt m S Bus.clmulRodata ∧ RegionsApart [(addrOf gPowTablesLabel, 56)] (tableRegions Bus.clmulRodata) ∧
    ClmulRodataSafe σ

/-- The blocks a call leaves newly live, from `σ` to `σ'`, are `TABLES`' buffers in `m'` (`gPowBlocks`), each
`Fresh`: handed out of the runtime's memory or unmapped memory at the call; and when `TABLES` was not built at the
call (`TablesBuilt`), none of its buffers in `m'` was live then: the initializer hands out no scratch line, so this is
`GPowBuiltFresh` with no lines. -/
def GPowNewBlocks (S : Nat) (σ σ' : RtState) (m m' : MachineData) : Prop :=
  (∀ b ∈ σ'.live, b ∉ σ.live → b ∈ gPowBlocks m'.dmem ∧ Fresh S σ σ' m m' b.1 b.2) ∧
    (¬ TablesBuilt m.dmem → ∀ b ∈ gPowBlocks m'.dmem, b ∉ σ.live)

/-- `OnceLock::initialize`'s return for `TABLES`: built (the `Once` word `0`, `GPowTablesAt`) with the runtime at
some `σ'` that keeps every live block, the blocks newly live `TABLES`' fresh buffers (`GPowNewBlocks`); memory
changed only in `TABLES`, the runtime's memory and the stack; the direction flag clear; the hole left alone
(`HoleKept`). -/
def GPowInitPost (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  ∃ σ', m'.df = false ∧ RtPost rt S σ σ' (InRange (addrOf gPowTablesLabel) 56) m m' ∧ KeepsLive σ σ' ∧
    GPowNewBlocks S σ σ' m m' ∧ GPowTablesAt σ' m'.dmem ∧
    ProverAsm.Runtime.WordAt m'.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧ HoleKept m m'

end

/-- **`spec_from_iter`'s contract**, with `S` bytes of stack, for every runtime state. -/
def FromIterSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ x s ps n, SpecOrStop (Kraken.label! gPowFromIterLabel) (FromIterPre rt S σ x s ps n)
    (FromIterPost rt S σ x s n)

/-- **`g_pow`'s `TABLES` initializer's contract**, with `S` bytes of stack, for every runtime state. -/
def GPowInitSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! gPowInitializeLabel) (GPowInitPre rt S σ) (GPowInitPost rt S σ)

end

end ProverAsm.Contract.Layout.GPowInit
