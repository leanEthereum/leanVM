module

public import Bridge.ProverAsm.Statement.Bus.Spec

/-!
# The machine-code contracts of the bus's GKR and table sumcheck, x86-64 `x86v3clmul`

Statement-only module: the contract of each entry symbol of `lean_vm_core::{gkr, table_sumcheck}` (C8) in the pinned
tier (`formal/Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s`) whose arguments and result the specification's terms
describe, with its System V arguments, the layout of what they point to (`Bus/Layout.lean`), its footprint, the
runtime's contracts it calls (`ProverAsm.Runtime.Contracts`), and the transcript's moves and result as the
specification's scripts (`Bus/Spec.lean`). A run may end at a panic or abort entry (`SpecOrStop`).

- `gkr::prove_products_with(leaves: [Leaves; 3], ps) -> Products` (RDI the result's 96 bytes; RSI the three
  `Leaves`, moved; RDX the `ProverState`): the batched GKR `gkrA` over the three trees whose leaves the `Leaves`
  hold, its point and values in a new `Products`; the leaves' buffers taken back. The tier has no AVX-512, so
  `two_rounds` is dead and the code reads no register for it. Dispatches on the thread pool (`DrainSpec`:
  `next_level`, `fold_scalar`, `sum_tasks`, `vertical::{message, fold}`, `Sites/BusGkr.lean`).
- `gkr::products_into(current, out) -> &mut [F192]` (RDI, RSI the level; RDX, RCX the output; RAX, RDX): the
  products of the level's four-tuples, the level two above it (`mulPairsA` twice), as the leaf builder forms them.
  Calls `vertical::products_into`'s kernel (no dispatch) and `memcpy`.
- `table_sumcheck::prove(inputs: &[TableInput], zeta: &[F192], ps) -> Vec<Claims>` (RDI the result; RSI, RDX the six
  inputs; RCX, R8 the bus's point; R9 the `ProverState`): `tableFast`'s rounds and evaluations on the inputs'
  summands and columns (`tableSumcheckA`), and per table its claims at the rounds' point. `expand` and
  `fold_and_message` are inlined into it; their dispatches and the claims' `map_collect` are its
  (`Sites/BusTable.lean`).

The contracts whose arguments or result only the Rust-shaped models describe (`leaf::prove_balance` with
`build_leaves` inlined, on `Block`s of `Coord`s and returning `BusForm`s; the callees `gkr::coarsen`,
`QuaternaryLayerState::leave_groups`, `vertical::Message::flush`, `table_sumcheck::message_small`) are the
package's (`ProverAsm.Contract.Bus`).

The placement of the pinned functions on the host (`placed`) and the stack each entry uses are parameters, as in
`ProverAsm.Statement.Commit.X64`.
-/

namespace ProverAsm.Statement.Bus.X64

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus

@[expose] public section

/-! ## Labels -/

/-- `gkr::prove_products_with`. -/
def proveProductsLabel : Label := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr19prove_products_with"

/-- `table_sumcheck::prove`. -/
def tableProveLabel : Label := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck5prove"

/-- `gkr::products_into`. -/
def productsIntoLabel : Label := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr13products_into"

/-! ## What the contracts share -/

/-- The `n` bytes from `p` are the result's own: none (`n = 0`, a `Vec` that never allocated), or within a heap
block handed out during the call and live after it. -/
def Owned (S : Nat) (σ σ' : RtState) (m m' : MachineData) (p : BitVec 64) (n : Nat) : Prop :=
  n = 0 ∨ ∃ k, n ≤ k ∧ Fresh S σ σ' m m' p k

/-- **The transcript after a call**: the `ProverState` at `ps` holds the sponge `sp'` and the proof `proof ++ bytes`,
in its buffer `buf` of `cap0` bytes or in a fresh one. -/
def TranscriptPost (S : Nat) (σ σ' : RtState) (ps buf : BitVec 64) (cap0 : Nat) (sp' : Sponge)
    (proof bytes : List UInt8) (m m' : MachineData) : Prop :=
  ∃ ptr cap, Transcript.X64.StateAt m'.dmem ps sp' ∧ ProofBytesAt m'.dmem ps ptr (proof ++ bytes) ∧
    UsizeAt m'.dmem (off ps 240) cap ∧ ((ptr, cap) = (buf, cap0) ∨ Fresh S σ σ' m m' ptr cap)

/-- The return of a call into code that dispatches and frees the blocks `taken`: the runtime's invariant holds for
some `σ'` that keeps every other live block, the live blocks are apart from the runtime's memory, the callee-saved
registers and the mapped memory are kept, and memory changes only where code that dispatches may write
(`DispatchMem`) and in `W`. -/
def FreesPost (rt : Runtime) (S : Nat) (σ σ' : RtState) (pool wp : BitVec 64) (T : Nat)
    (tls W : BitVec 64 → Prop) (taken : List (BitVec 64 × Nat)) (m m' : MachineData) : Prop :=
  rt.Inv σ' m'.dmem ∧ LiveApart σ' ∧ (∀ b ∈ σ.live, b ∉ taken → b ∈ σ'.live) ∧ Saved m m' ∧
    Kept m.dmem m'.dmem ∧ SameOutside m.dmem m'.dmem (fun p ↦ DispatchMem S σ pool wp T tls m p ∨ W p)

/-! ## `gkr::prove_products_with` -/

/-- `prove_products_with`'s arguments: the trees' depth `D`; per tree its leaves `P t` (`2^D` of them), what its
`Leaves` holds and where; the transcript's sponge and proof, the proof's buffer and its capacity. -/
structure ProductsArgs where
  D : Nat
  P : Fin 3 → Array E
  leaves : Fin 3 → LeafVecs
  bufs : Fin 3 → LeavesBufs
  sponge : Sponge
  proof : List UInt8
  buf : BitVec 64
  cap0 : Nat

/-- The heap blocks the three `Leaves` own. -/
def ProductsArgs.taken (a : ProductsArgs) : List (BitVec 64 × Nat) :=
  (List.finRange 3).flatMap fun t ↦ (a.bufs t).blocks

/-- The regions `prove_products_with` reads or writes besides the runtime's: the result, the three `Leaves`, the
`ProverState`, the proof's buffer, the leaves' buffers. -/
def ProductsArgs.regions (a : ProductsArgs) (m : MachineData) : List (BitVec 64 × Nat) :=
  [(reg m .rdi, productsBytes), (reg m .rsi, 3 * leavesBytes), (reg m .rdx, proverStateBytes),
    (a.buf, a.cap0)] ++ a.taken

/-- `prove_products_with`'s entry state, with `S` bytes of stack: the runtime at `σ`, the pool set up; the result's
96 bytes at RDI mapped; at RSI the three `Leaves`, tree `t`'s at `96·t`, holding the leaves of the product tree of
`P t` (`LeavesOf`), in live heap blocks; `D` the first tree's depth, `log2Ceil` of its stored leaves; the push and
pull trees' products equal (the Rust asserts it before it sends anything); at RDX the `ProverState`, its proof's
buffer a live heap block. The regions are apart, off the stack, none of the runtime's. -/
def ProductsPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (tls : BitVec 64 → Prop) (a : ProductsArgs) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ PoolReady T pool wp cell m.dmem ∧ Mapped m.dmem (reg m .rdi) productsBytes ∧
    (∀ t : Fin 3, LeavesAt m.dmem (off (reg m .rsi) (leavesBytes * t.val)) (a.bufs t) (a.leaves t) ∧
      LeavesOf (a.P t) a.D (a.leaves t)) ∧
    (∀ b ∈ a.taken, b ∈ σ.live) ∧ a.D = LeanVM.log2Ceil (a.leaves 0).values.length ∧
    ((treeLayers a.D (a.P 1)).getD a.D #[]).getD 0 0 = ((treeLayers a.D (a.P 0)).getD a.D #[]).getD 0 0 ∧
    ProverStateAt m.dmem (reg m .rdx) a.buf a.sponge a.proof ∧ (a.buf, a.cap0) ∈ σ.live ∧
    a.proof.length ≤ a.cap0 ∧
    Regions σ m S (a.regions m) ∧ ∀ p, tls p → ¬ InRegions (a.regions m) p

/-- `prove_products_with`'s return: the transcript ran `gkrA` on the three trees (`productsA`), to the point and the
values there, which the result holds, its point in a fresh heap block; the leaves' blocks taken back, every other
live block kept; memory changed only in the result, the `Leaves`, the `ProverState`, the proof's buffer, the
leaves' buffers and where code that dispatches may write. -/
def ProductsPost (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64)
    (tls : BitVec 64 → Prop) (a : ProductsArgs) (m m' : MachineData) : Prop :=
  ∃ σ' point values sp' bytes zp zcap,
    transcriptRun (productsA a.D a.P) a.sponge = some ((point, values), sp', bytes) ∧
    FreesPost rt S σ σ' pool wp T tls (InRegions (a.regions m)) (a.taken ++ [(a.buf, a.cap0)]) m m' ∧
    TranscriptPost S σ σ' (reg m .rdx) a.buf a.cap0 sp' a.proof bytes m m' ∧
    ProductsAt m'.dmem (reg m .rdi) zp point values ∧ UsizeAt m'.dmem (reg m .rdi) zcap ∧
    Owned S σ σ' m m' zp (24 * zcap)

/-- **`prove_products_with`'s contract**, on a pool of `T` threads. -/
def ProductsSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ T pool wp cell tls a, SpecOrStop (Kraken.label! proveProductsLabel)
    (ProductsPre rt S σ T pool wp cell tls a) (ProductsPost rt S σ T pool wp tls a)

/-! ## `gkr::products_into` -/

/-- `products_into(current, out)`'s entry state, with `S` bytes of stack: the level `cur` at RDI, RSI; at RDX, RCX
the output, `⌊|cur| / 4⌋` slots, mapped; both off the stack and apart. -/
def ProductsIntoPre (S : Nat) (cur : List E) (m : MachineData) : Prop :=
  StackOk m S ∧ (reg m .rsi).toNat = cur.length ∧ EsAt m.dmem (reg m .rdi) cur ∧
    (reg m .rcx).toNat = cur.length / 4 ∧ Mapped m.dmem (reg m .rdx) (24 * (cur.length / 4)) ∧
    OffStack m S (reg m .rdi) (24 * cur.length) ∧ OffStack m S (reg m .rdx) (24 * (cur.length / 4)) ∧
    Apart (reg m .rdi) (24 * cur.length) (reg m .rdx) (24 * (cur.length / 4))

/-- `products_into`'s return: the output slice in RAX, RDX, holding the products of the level's four-tuples, the
level two above it (`mulPairsA` twice); memory changed only in the output and the stack. -/
def ProductsIntoPost (S : Nat) (cur : List E) (m m' : MachineData) : Prop :=
  reg m' .rax = reg m .rdx ∧ (reg m' .rdx).toNat = cur.length / 4 ∧
    EsAt m'.dmem (reg m .rdx) (mulPairsA (mulPairsA cur.toArray)).toList ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange (reg m .rdx) (24 * (cur.length / 4)) p ∨ scratch m S p) ∧
    Saved m m'

/-- **`products_into`'s contract.** -/
def ProductsIntoSpec [Host] (S : Nat) : Prop :=
  ∀ cur, SpecOrStop (Kraken.label! productsIntoLabel) (ProductsIntoPre S cur) (ProductsIntoPost S cur)

/-! ## `table_sumcheck::prove` -/

/-- `table_sumcheck::prove`'s arguments: the six tables and where their data is; the bus's point `zeta` and where;
the transcript's sponge and proof, the proof's buffer and its capacity. -/
structure TableArgs where
  ts : List TableInputData
  bufs : List TableInputBufs
  zeta : List E
  zetaPtr : BitVec 64
  sponge : Sponge
  proof : List UInt8
  buf : BitVec 64
  cap0 : Nat

/-- The variables of the sumcheck: the tallest table's log-height. -/
def TableArgs.n (a : TableArgs) : Nat := (a.ts.map (·.tau)).foldl max 0

/-- The regions `table_sumcheck::prove` reads or writes besides the runtime's: the result, the inputs, the point,
the `ProverState`, the proof's buffer, the inputs' data. -/
def TableArgs.regions (a : TableArgs) (m : MachineData) : List (BitVec 64 × Nat) :=
  [(reg m .rdi, 24), (reg m .rsi, 6 * tableInputBytes), (a.zetaPtr, 24 * a.zeta.length),
    (reg m .r9, proverStateBytes), (a.buf, a.cap0)] ++
    (a.bufs.zip a.ts).flatMap fun bt ↦ bt.1.regions bt.2

/-- `table_sumcheck::prove`'s entry state, with `S` bytes of stack: the runtime at `σ`, the pool set up; the result's
24 bytes at RDI mapped; at RSI, RDX the six `TableInput`s, input `t` at `96·t`, each table's columns `2^τ` words
each and its products over its columns; at RCX, R8 the point, at least `n` scalars; at R9 the `ProverState`, its
proof's buffer a live heap block. The regions are apart, off the stack, none of the runtime's. -/
def TablePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (tls : BitVec 64 → Prop) (a : TableArgs) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ PoolReady T pool wp cell m.dmem ∧ Mapped m.dmem (reg m .rdi) 24 ∧
    a.ts.length = 6 ∧ a.bufs.length = 6 ∧ (reg m .rdx).toNat = 6 ∧
    (∀ i < 6, TableInputAt m.dmem (off (reg m .rsi) (tableInputBytes * i)) (a.bufs.getD i default)
      (a.ts.getD i default)) ∧
    (∀ t ∈ a.ts, (∀ c ∈ t.cols, c.length = 2 ^ t.tau) ∧
      ∀ p ∈ t.prods, p.1 < t.coeffs.length ∧ p.2.1 < t.coeffs.length) ∧
    reg m .rcx = a.zetaPtr ∧ (reg m .r8).toNat = a.zeta.length ∧ EsAt m.dmem a.zetaPtr a.zeta ∧
    a.n ≤ a.zeta.length ∧
    ProverStateAt m.dmem (reg m .r9) a.buf a.sponge a.proof ∧ (a.buf, a.cap0) ∈ σ.live ∧
    a.proof.length ≤ a.cap0 ∧
    Regions σ m S (a.regions m) ∧ ∀ p, tls p → ¬ InRegions (a.regions m) p

/-- `table_sumcheck::prove`'s return: the transcript ran the table sumcheck (`tableSumcheckA`), whose value is every
table's evaluations; the result is a `Vec` of six `Claims` in fresh heap blocks, table `t`'s its point `chi[..τ_t]`
and its columns' evaluations there (`tableClaim`), for a point `chi` of `n` scalars, the evaluations in table order
those the transcript sent; every live block kept; memory changed only in the result, the `ProverState`, the proof's
buffer and where code that dispatches may write. -/
def TablePost (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (tls : BitVec 64 → Prop)
    (a : TableArgs) (m m' : MachineData) : Prop :=
  ∃ σ' evals sp' bytes chi vp vcap,
    transcriptRun (tableSumcheckA a.zeta a.ts) a.sponge = some (evals, sp', bytes) ∧
    FreesPost rt S σ σ' pool wp T tls
      (InRegions [(reg m .rdi, 24), (reg m .r9, proverStateBytes), (a.buf, a.cap0)]) [(a.buf, a.cap0)] m m' ∧
    TranscriptPost S σ σ' (reg m .r9) a.buf a.cap0 sp' a.proof bytes m m' ∧
    chi.length = a.n ∧ evals = a.ts.flatMap (fun t ↦ (tableClaim chi t).2) ∧
    VecAt m'.dmem (reg m .rdi) vp 6 ∧ UsizeAt m'.dmem (reg m .rdi) vcap ∧ Owned S σ σ' m m' vp (claimsBytes * vcap) ∧
    ∀ i < 6, ∃ cp ccap ep ecap,
      ClaimsAt m'.dmem (off vp (claimsBytes * i)) cp ep (tableClaim chi (a.ts.getD i default)).1
        (tableClaim chi (a.ts.getD i default)).2 ∧
      UsizeAt m'.dmem (off vp (claimsBytes * i)) ccap ∧ Owned S σ σ' m m' cp (24 * ccap) ∧
      UsizeAt m'.dmem (off vp (claimsBytes * i + 24)) ecap ∧ Owned S σ σ' m m' ep (24 * ecap)

/-- **`table_sumcheck::prove`'s contract**, on a pool of `T` threads. -/
def TableSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ T pool wp cell tls a, SpecOrStop (Kraken.label! tableProveLabel)
    (TablePre rt S σ T pool wp cell tls a) (TablePost rt S σ T pool wp tls a)

/-! ## The theorems -/

/-- The stack each entry point uses, and the runtime's callees' budget. -/
structure Frames where
  /-- The stack budget of the runtime's callees. -/
  rt : Nat
  products : Nat
  table : Nat
  productsInto : Nat

/-- **The x86-64 contracts of the bus's GKR and table sumcheck**, on any host placing the pinned functions
(`placed`) and under the runtime's contracts. -/
structure Theorems (placed : ∀ [Host], Prop) (F : Frames) : Prop where
  /-- `prove_products_with` runs the batched GKR on the three trees. -/
  products : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell → ProductsSpec rt F.products
  /-- `table_sumcheck::prove` runs the table sumcheck and returns the tables' claims. -/
  table : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell → TableSpec rt F.table
  /-- `products_into` forms the products of a level's four-tuples. -/
  productsInto : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell → ProductsIntoSpec F.productsInto

end

end ProverAsm.Statement.Bus.X64
