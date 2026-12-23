module

public import ProverAsm.Mle.BitFold
public import Bridge.ProverAsm.Statement.Runtime
public import Bridge.ProverAsm.Statement.Commit.Layout

/-!
# `BitFold::new`'s contract on x86-64

`BitFold::new(weights)` (`crates/prover/primitives/src/bit_fold.rs`) on the pinned `x86v3clmul` tier,
ingested as `ProverX64V3Clmul.Field.BitFoldNew`. rustc returns the 56-byte `BitFold` through RDI and
passes the slice `weights` as RSI (address) and RDX (length). On this tier `BitFold` is `portable::Imp`
with the AVX2 nibble tables; in the pinned layout (`-Zprint-type-sizes`):

- `imp.tables: Vec<[F192; 259]>` at `0` (capacity, buffer, length), one table of 6216 bytes per byte of
  a row (`lookup_tables`);
- `imp.nibbles: Vec<[[u8; 32]; 2]>` at `24`, 64 bytes per entry, `24` entries per byte of a row
  (`nibble_tables::<32>`);
- `n_chunks` at `48`.

The model is `ProverAsm.Mle.bitFoldNew`. The code builds each byte table on its stack (`memset`, the
subset-sum loop, `memcpy` into the heap block), and pushes the nibble entries into a vector of the
capacity it allocated, so its `grow_one` is never called.

It panics (a stop entry) unless a row is 8 to 128 bytes, a power of two, and stops when an allocation
fails. This is a package contract (untrusted): the proof is `ProverX64V3Clmul.BitFold.new_spec`.
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Mle LeanVM.Parameters
open ProverAsm.Statement.Commit (off UsizeAt)

@[expose] public section

/-- `BitFold::new`'s label in the pinned prover. -/
def newLabel : Label := "_RNvMNtCs7VU6Pm764Vb_21primitives_x86v3clmul8bit_foldNtB2_7BitFold3new"

/-- `BitFold::new`'s own stack: six pushes, 6504 bytes of locals, a callee's return address. -/
abbrev newFrame : Nat := 6560

/-- The stack `BitFold::new` uses, with `S` bytes for its callees (`malloc`, `memset`, `memcpy`). -/
abbrev newStack (S : Nat) : Nat := newFrame + S

/-- A byte table's bytes: `259` words of 24 bytes. -/
abbrev tableBytes : Nat := 6216

/-- A nibble entry's bytes: two tables of 32. -/
abbrev entryBytes : Nat := 64

/-- The `BitFold`'s bytes at RDI. -/
abbrev outBytes : Nat := 56

/-- The row lengths `BitFold::new` accepts, in bytes. -/
def chunkCounts : List Nat := [8, 16, 32, 64, 128]

/-- The `n` bytes from `a` do not wrap around, are apart from the call's stack (`S` bytes below RSP and
the return address) and hold none of the runtime's memory. -/
def OffStack (σ : RtState) (m : MachineData) (S : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  NoWrap a n ∧ Apart a n (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧ ∀ i < n, ¬σ.own (off a i)

/-- **`BitFold::new`'s entry**, with `S` bytes of stack for its callees: the runtime at `σ`, the
direction flag clear and RSP `8` modulo `16` (the System V ABI at a call; the code stores to its
locals by `vmovaps`); the weights `ws` at RSI, their count in RDX; the result's 56 bytes at RDI, data
memory apart from the runtime's GOT slots; both off the stack and none of the runtime's, and apart. -/
def NewPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (ws : List E) (m : MachineData) :
    Prop :=
  let n := newStack S; let out := reg m .rdi; let w := reg m .rsi
  RtPre rt n σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ (reg m .rdx).toNat = ws.length ∧
    BytesAt m.dmem w (ws.flatMap E.toBytes) ∧ OffStack σ m n w (24 * ws.length) ∧
    Mapped m.dmem out outBytes ∧ OffStack σ m n out outBytes ∧ GotApart out outBytes ∧
    Apart out outBytes w (24 * ws.length)

/-- **`BitFold::new`'s return**: a row is `nc` bytes, `nc` one of `chunkCounts`, eight weights to a
byte; memory as `RtPost` allows with the result given; two blocks `malloc` handed out, now live:
`T`, the `nc` byte tables, and `N`, the `24 nc` nibble entries; the result's words; table `j`'s
entry `v` at `T + 6216 j + 24 v` and byte `i` of nibble table `h` of entry `e` at `N + 64 e + 32 h + i`,
as `bitFoldNew` has them. -/
def NewPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (ws : List E) (m m' : MachineData) :
    Prop :=
  let n := newStack S; let out := reg m .rdi; let nc := ws.length / 8; let bf := bitFoldNew ws.toArray
  ws.length = 8 * nc ∧ nc ∈ chunkCounts ∧
    ∃ σ' T N, RtPost rt n σ σ' (InRange out outBytes) m m' ∧
      Handed n σ σ' (fun _ ↦ False) m m' T (tableBytes * nc) ∧
      Handed n σ σ' (fun _ ↦ False) m m' N (entryBytes * (24 * nc)) ∧
      σ'.live = (N, entryBytes * (24 * nc)) :: (T, tableBytes * nc) :: σ.live ∧
      UsizeAt m'.dmem out nc ∧ UsizeAt m'.dmem (off out 8) T.toNat ∧
      UsizeAt m'.dmem (off out 16) nc ∧ UsizeAt m'.dmem (off out 24) (24 * nc) ∧
      UsizeAt m'.dmem (off out 32) N.toNat ∧ UsizeAt m'.dmem (off out 40) (24 * nc) ∧
      UsizeAt m'.dmem (off out 48) nc ∧
      (∀ j < nc, ∀ v < 259,
        BytesAt m'.dmem (off T (tableBytes * j + 24 * v)) (E.toBytes (bf.tables j v))) ∧
      ∀ e < 24 * nc, ∀ h < 2, ∀ i < 32,
        m'.dmem.get? (off N (entryBytes * e + 32 * h + i)) = some (bf.nibbles e h i)

/-- **`BitFold::new`'s contract**: it returns as `NewPost`, or stops (a row of another length, or an
allocation failed). -/
def NewSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ ws, SpecOrStop (Kraken.label! newLabel) (NewPre rt S σ ws) (NewPost rt S σ ws)

end

end ProverX64V3Clmul.BitFold
