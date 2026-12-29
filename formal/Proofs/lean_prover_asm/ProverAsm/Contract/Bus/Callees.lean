module

public import ProverAsm.Contract.Bus.Balance
public import ProverAsm.Contract.Bus.Lanes
public import ProverAsm.Contract.Bus.LayoutDrop
public import ProverAsm.Model.Layout.LayoutOf
public import ProverAsm.Model.Bus.Leaves.Fill
public import ProverAsm.Model.Table.Kernel

/-!
# The machine-code contracts of `layout_of` and the bus's small callees, on the models

The out-of-line functions of `cpu::layout`, `lean_vm_core::leaf`, `gkr` and `table_sumcheck` in the pinned
`x86v3clmul` tier that the bus's entry points call, each stated on its Rust-shaped model:

| symbol | arguments | model |
| --- | --- | --- |
| `cpu::layout::layout_of(log_bytecode, log_mem, rows) -> Layout` | RDI the result; RSI, RDX; RCX the six row counts' address | `Model.Layout.layoutOf` |
| `leaf::accumulate_form(c, w, base, form)` | RDI; RSI `w`'s address; RDX; RCX | `Model.Bus.Balance.accumulateForm` |
| `leaf::push_terms(c, w, public, terms, constant)` | RDI; RSI `w`'s address; RDX; RCX; R8 | `Model.Bus.Leaves.pushTerms` |
| `LeafBlock::fill(&self, z0, out, cols)` | RDI; RSI; RDX, RCX; R8, R9 | `Model.Bus.Leaves.LeafBlock.fill` |
| `table_sumcheck::message_small(form, state, eqr, half, at_one) -> [F192; 2]` | RDI the result; RSI; RDX, RCX the state's vectors; R8, R9; then `half`, `at_one` on the stack | `Model.Table.messageSmall` |
| `QuaternaryLayerState::leave_groups(&mut self)` | RDI | `Model.Gkr.LayerState.leaveGroups`, the model's vertical kernels |
| `vertical::Message::flush(&mut self)` | RDI | `Model.Gkr.Vertical.Message.flush` |

`message_small`'s state and `eqr` arrive as slices (LLVM's argument promotion of `&State`), as its two call sites in
`table_sumcheck::prove` pass them. The bus's other helpers have no symbol of their own in the tier: `build_leaves`,
`decompose_prove`, `prove_bytecode_share` (in `prove_balance`), `expand`, `fold_and_message`, `fold_small`
(in `table_sumcheck::prove`), `vertical::{message, fold}`, `next_level`, `build_layers` (in
`gkr::prove_products_with`); their contracts are their callers'.

The layouts are the pinned toolchain's: `-Zprint-type-sizes` on `lean_vm_core_x86v3clmul` and `verifier` with the
tier's flags, which lists each type's fields by offset (2026-12-22):

| type | bytes | fields |
| --- | --- | --- |
| `cpu::layout::Layout` | 208 | `push` 0, `pull` 24, `count` 48, `placements` 72, `shape` 96 (`mu` 96, `n_lanes` 104), `taus` 112, `rows` 160 |
| `Option<Placement>` | 24 | the discriminant word at `0`, `variables` at `8`, `index` at `16` |
| `leaf::Source` | 24 | the discriminant word (`Col`, `Prod`, `Index`) at `0`, its fields from `8`; a term `(Source, F192)` 48 bytes, the coefficient at `24` |
| `leaf::LeafBlock` | 88 | `terms` 0, `side` 24, `offset` 32, `kappa` 40, `rows` 48, `const_part` 56, `onto` 80 (a byte) |
| `table_sumcheck::Form` | 96 | `lin` 0 (`(usize, F192)`s, 32 bytes), `groups` 24 (`(usize, Lin)`s, 32 bytes), `used` 48, `constant` 72 |
| `gkr::QuaternaryLayerState` | 104 | `values` 0, `groups` 24 (`[F192x8; 8]`s, 1536 bytes), `spare` 48, `ones` 72, `logical_rows` 96 |
| `vertical::Message` | 512 | `sums` 0 (four `Sum4`s), `total` 384, `block` 480, `eq` 488 |
| `gkr::SplitEq` | 80 | `lo` 0, `hi` 24, `lo8` 48, `lo_bits` 72 |
| `F192x8` | 192 | two `F192x4`s, lanes `0..4` then `4..8` |

The bits of an `F192x4` (three `__m256i`) and of an unreduced `Sum4` are the field library's: the contracts that read
them read through lane B's `F192x4.get` and `Sum4.reduce` (`Lanes.lean`: `X4At`, `Sum4At`).
-/

@[expose] public section

namespace ProverAsm.Contract.Bus.Callees

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.Bus.X64

/-! ## Labels -/

/-- `cpu::layout::layout_of`. -/
def layoutOfLabel : Label := "_RNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu6layout9layout_of"

/-- `leaf::accumulate_form`. -/
def accumulateFormLabel : Label := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf15accumulate_form"

/-- `leaf::push_terms`. -/
def pushTermsLabel : Label := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf10push_terms"

/-- `LeafBlock::fill`. -/
def fillLabel : Label := "_RNvMs0_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leafNtB5_9LeafBlock4fill"

/-- `table_sumcheck::message_small`. -/
def messageSmallLabel : Label := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck13message_small"

/-- `QuaternaryLayerState::leave_groups`. -/
def leaveGroupsLabel : Label :=
  "_RNvMs0_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkrNtB5_20QuaternaryLayerState12leave_groups"

/-- `vertical::Message::flush`. -/
def flushLabel : Label := "_RNvMNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr8verticalNtB2_7Message5flush"

/-! ## Lanes -/

/-- The 192 bytes at `a` hold an `F192x8` of the lanes `v`: lanes `0..4`, then `4..8`. -/
def X8At (d : DataMem) (a : BitVec 64) (v : Nat → E) : Prop :=
  X4At d a (fun p ↦ v p.val) ∧ X4At d (off a 96) (fun p ↦ v (4 + p.val))

/-! ## `cpu::layout::layout_of` -/

mutual

/-- **The `Coord` at `a`** is the layout model's `c` (the same layout as `Balance.CoordAt`). -/
def LCoordAt (d : DataMem) : BitVec 64 → ProverAsm.Model.Layout.Coord → Prop
  | a, .const v => UsizeAt d a 0 ∧ BytesAt d (off a 8) v.toBytes
  | a, .col i => UsizeAt d a 1 ∧ UsizeAt d (off a 8) i
  | a, .scaled i k => UsizeAt d a 2 ∧ UsizeAt d (off a 8) i ∧ BytesAt d (off a 16) k.toBytes
  | a, .prod i j k =>
    UsizeAt d a 3 ∧ UsizeAt d (off a 8) i ∧ UsizeAt d (off a 16) j ∧ BytesAt d (off a 24) k.toBytes
  | a, .index => UsizeAt d a 4
  | a, .pub s => UsizeAt d a 5 ∧ UsizeAt d (off a 8) s
  | a, .sum cs => UsizeAt d a 6 ∧ ∃ p, VecAt d (off a 8) p cs.length ∧ LCoordsAt d p cs

/-- The layout model's `Coord`s `cs` from `p`, 32 bytes each. -/
def LCoordsAt (d : DataMem) : BitVec 64 → List ProverAsm.Model.Layout.Coord → Prop
  | _, [] => True
  | p, c :: cs => LCoordAt d p c ∧ LCoordsAt d (off p 32) cs

end

/-- A `Vec<Block>` at `a` holding the layout model's blocks `bs`. -/
def LBlocksVecAt (d : DataMem) (a : BitVec 64) (bs : List ProverAsm.Model.Layout.Block) : Prop :=
  ∃ p, VecAt d a p bs.length ∧ ∀ i (h : i < bs.length),
    (∃ q, VecAt d (off p (40 * i)) q bs[i].coords.length ∧ LCoordsAt d q bs[i].coords) ∧
      UsizeAt d (off p (40 * i + 24)) bs[i].kappa ∧ UsizeAt d (off p (40 * i + 32)) bs[i].rows

/-- An `Option<Placement>` at `a`. -/
def OptPlacementAt (d : DataMem) (a : BitVec 64) : Option Placement → Prop
  | none => UsizeAt d a 0
  | some p => UsizeAt d a 1 ∧ UsizeAt d (off a 8) p.variableCount ∧ UsizeAt d (off a 16) p.index

/-- The six words `v` from `a`. -/
def Words6At (d : DataMem) (a : BitVec 64) (v : Vector Nat 6) : Prop :=
  ∀ i (h : i < 6), UsizeAt d (off a (8 * i)) v[i]

/-- **The `Layout` at `a`** is the model's `L`. -/
def LayoutAt (d : DataMem) (a : BitVec 64) (L : ProverAsm.Model.Layout.LayoutRs) : Prop :=
  LBlocksVecAt d a L.push ∧ LBlocksVecAt d (off a 24) L.pull ∧ LBlocksVecAt d (off a 48) L.count ∧
    (∃ p, VecAt d (off a 72) p L.placements.length ∧
      ∀ i (h : i < L.placements.length), OptPlacementAt d (off p (24 * i)) L.placements[i]) ∧
    UsizeAt d (off a 96) L.shape.mu ∧ UsizeAt d (off a 104) L.shape.nLanes ∧
    Words6At d (off a 112) L.taus ∧ Words6At d (off a 160) L.rows

/-- `layout_of`'s entry state, with `S` bytes of stack: the runtime at `σ`; the result's 208 bytes at RDI;
`log_bytecode`, `log_mem` in RSI, RDX; the six row counts at RCX. The sizes are bounded where the code's 64- and 32-bit arithmetic stops matching the model's
natural numbers (`Bus.X64.LayoutOf.Bounds`):

- `log_bytecode ≤ 31`: `final_pc = ((1 << log_bytecode) - 1) as u32` is computed in 32 bits, the shift's count masked to
  5 bits (`andl $31`, `movl $-1`, `shlxl`, `notl`). At `32` the count is `0`, and the
  code takes `g^0` where the model has `g^(2^32 - 1)`. A program has far fewer instructions: `Program::new`
  (`isa/program.rs`) refuses one of more than `2^MAX_LOG_BYTECODE`, the verifier's `30`;
- `log_mem ≤ 32` and at most `2^30` rows a table: every stacked column's log-size (`kappa`: `log_mem`,
  `log_bytecode`, a table's height, `q_keccak`'s height plus its `6` slot bits) is then at most `36`, so each
  `1 << kappa` (`shlxq`, masked mod 64) and the stack's running sums over its `108` blocks stay below `2^43`.

`layout_of` is called before `prove_execution` checks the stack's size against `MAX_STACKED_LOG`, so these are
wider than the verifier's window; the result's `mu` is not bounded here (`LayoutOfPost`).

At the call the direction flag is clear and RSP is `8` modulo `16`: the frame has a fixed size, and
`verifier::layout::tables`, which `layout_of` calls, asks both (`TablesPre`). -/
def LayoutOfPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (logBc logMem : Nat) (rows : Vector Nat 6)
    (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 208 ∧ (reg m .rsi).toNat = logBc ∧ (reg m .rdx).toNat = logMem ∧
    Words6At m.dmem (reg m .rcx) rows ∧ Regions σ m S [(reg m .rdi, 208), (reg m .rcx, 48)] ∧
    logBc ≤ 31 ∧ logMem ≤ 32 ∧ (∀ i (h : i < 6), rows[i] ≤ 2 ^ 30) ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8

/-- The `Layout` at `a` reads only its 208 bytes and the heap blocks `bs` (the `push`, `pull` and `count` blocks'
buffers, each block's coordinates' buffers, the placements' buffer): in every memory that agrees with `d` there it is
`L`, and its heap blocks are `bs` (`LayoutDrop.layoutBlocks`, in the order in which its drop frees them). -/
def LayoutIn (d : DataMem) (a : BitVec 64) (bs : List (BitVec 64 × Nat)) (L : ProverAsm.Model.Layout.LayoutRs) :
    Prop :=
  ∀ d', (∀ p, (InRange a 208 p ∨ InRegions bs p) → d'.get? p = d.get? p) →
    LayoutAt d' a L ∧ bs = LayoutDrop.layoutBlocks L d' a

/-- **What `layout_of` leaves with its layout**, from `m` with the runtime at `σ` to `m'` with it at `σ'`: the `Layout`
`L` at `a` in its heap blocks `bs` (`LayoutIn`), each listed once; no other new block is live, so the code that drops
the layout is left with the blocks that were live at `m`; the hole is left alone, and the direction flag is clear. -/
structure LayoutLeft (σ σ' : RtState) (m m' : MachineData) (a : BitVec 64) (bs : List (BitVec 64 × Nat))
    (L : ProverAsm.Model.Layout.LayoutRs) : Prop where
  layout : LayoutIn m'.dmem a bs L
  nodup : bs.Nodup
  live : ∀ b ∈ σ'.live, b ∈ σ.live ∨ b ∈ bs
  hole : HoleKept m m'
  df : m'.df = false

/-- `layout_of`'s return: the model's `layoutOf` at the result, in heap blocks `bs` handed out during the call,
fresh and live (`Fresh`: none of the runtime's after it, off the stack), so that the caller's code after it may
take the layout's bytes as its own (`LayoutLeft`); memory changed only in the result, the runtime's memory and the
stack; the runtime given nothing (`NoGift`). -/
def LayoutOfPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (logBc logMem : Nat) (rows : Vector Nat 6)
    (m m' : MachineData) : Prop :=
  ∃ σ' bs, RtPost rt S σ σ' (InRange (reg m .rdi) 208) m m' ∧ NoGift σ σ' m ∧ KeepsLive σ σ' ∧
    (∀ b ∈ bs, Fresh S σ σ' m m' b.1 b.2) ∧
    LayoutLeft σ σ' m m' (reg m .rdi) bs (ProverAsm.Model.Layout.layoutOf logBc logMem rows)

/-- **`layout_of`'s contract.** -/
def LayoutOfSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ logBc logMem rows, SpecOrStop (Kraken.label! layoutOfLabel) (LayoutOfPre rt S σ logBc logMem rows)
    (LayoutOfPost rt S σ logBc logMem rows)

/-! ## `leaf::accumulate_form` -/

/-- `accumulate_form`'s entry state: the runtime at `σ`; the coordinate `c` at RDI, in the bytes `inputs`; `w` at
RSI; `base` in RDX; the form `f` at RCX, its products' buffer of `cap` entries at `pp`, a live heap block. -/
def AccumulatePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (c : ProverAsm.Model.Bus.Balance.Coord) (w : E)
    (base : Nat) (f : ProverAsm.Model.Bus.Balance.BusForm) (pp : BitVec 64) (cap : Nat)
    (inputs : BitVec 64 → Prop) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ Balance.CoordAt m.dmem (reg m .rdi) c ∧
    (∀ d, (∀ p, inputs p → d.get? p = m.dmem.get? p) → Balance.CoordAt d (reg m .rdi) c) ∧
    BytesAt m.dmem (reg m .rsi) w.toBytes ∧ (reg m .rdx).toNat = base ∧
    Balance.BusFormAt m.dmem (reg m .rcx) f ∧ UsizeAt m.dmem (off (reg m .rcx) 32) pp.toNat ∧
    UsizeAt m.dmem (off (reg m .rcx) 24) cap ∧ (cap = 0 ∨ (pp, 40 * cap) ∈ σ.live) ∧
    Regions σ m S ([(reg m .rcx, 72), (reg m .rsi, 24), (pp, 40 * cap)] ++
      [(BitVec.ofNat 64 (wordOf m.dmem (off (reg m .rcx) 8) 8), 24 * f.coeffs.size)]) ∧
    ∀ p, inputs p → ¬ σ.own p ∧ ¬ scratch m S p ∧ ¬ InRange (reg m .rcx) 72 p ∧ ¬ InRange pp (40 * cap) p

/-- `accumulate_form`'s return: the form is the model's `accumulateForm`, its products' buffer kept or grown into a
fresh one; every other live block kept. The runtime does not own the form's 72 bytes or its coefficients' buffer:
only the old products' buffer may be freed. -/
def AccumulatePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (c : ProverAsm.Model.Bus.Balance.Coord) (w : E)
    (base : Nat) (f : ProverAsm.Model.Bus.Balance.BusForm) (pp : BitVec 64) (cap : Nat) (m m' : MachineData) :
    Prop :=
  ∃ σ', RtPost rt S σ σ' (fun p ↦ InRange (reg m .rcx) 72 p ∨ InRange pp (40 * cap) p ∨
      InRange (BitVec.ofNat 64 (wordOf m.dmem (off (reg m .rcx) 8) 8)) (24 * f.coeffs.size) p) m m' ∧
    (∀ b ∈ σ.live, b ≠ (pp, 40 * cap) → b ∈ σ'.live) ∧
    Statement.TranscriptTier.NotOwned σ' [(reg m .rcx, 72),
      (BitVec.ofNat 64 (wordOf m.dmem (off (reg m .rcx) 8) 8), 24 * f.coeffs.size)] ∧
    Balance.BusFormAt m'.dmem (reg m .rcx) (ProverAsm.Model.Bus.Balance.accumulateForm base c w f)

/-- **`accumulate_form`'s contract.** -/
def AccumulateSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ c w base f pp cap inputs, SpecOrStop (Kraken.label! accumulateFormLabel)
    (AccumulatePre rt S σ c w base f pp cap inputs) (AccumulatePost rt S σ c w base f pp cap)

/-! ## `leaf::push_terms` -/

mutual

/-- **The `Coord` at `a`** is the leaf builder's model's `c` (the same layout as `Balance.CoordAt`). -/
def TCoordAt (d : DataMem) : BitVec 64 → ProverAsm.Model.Bus.Leaves.Coord → Prop
  | a, .const v => UsizeAt d a 0 ∧ BytesAt d (off a 8) v.toBytes
  | a, .col i => UsizeAt d a 1 ∧ UsizeAt d (off a 8) i
  | a, .scaled i k => UsizeAt d a 2 ∧ UsizeAt d (off a 8) i ∧ BytesAt d (off a 16) k.toBytes
  | a, .prod i j k =>
    UsizeAt d a 3 ∧ UsizeAt d (off a 8) i ∧ UsizeAt d (off a 16) j ∧ BytesAt d (off a 24) k.toBytes
  | a, .index => UsizeAt d a 4
  | a, .publicCol s => UsizeAt d a 5 ∧ UsizeAt d (off a 8) s
  | a, .sum cs => UsizeAt d a 6 ∧ ∃ p, VecAt d (off a 8) p cs.length ∧ TCoordsAt d p cs

/-- The leaf builder's model's `Coord`s `cs` from `p`, 32 bytes each. -/
def TCoordsAt (d : DataMem) : BitVec 64 → List ProverAsm.Model.Bus.Leaves.Coord → Prop
  | _, [] => True
  | p, c :: cs => TCoordAt d p c ∧ TCoordsAt d (off p 32) cs

end

/-- A term `(Source, F192)` at `a`, 48 bytes. -/
def TermAt (d : DataMem) (a : BitVec 64) (t : ProverAsm.Model.Bus.Leaves.Term) : Prop :=
  (match t.1 with
    | .col i => UsizeAt d a 0 ∧ UsizeAt d (off a 8) i
    | .prod i j => UsizeAt d a 1 ∧ UsizeAt d (off a 8) i ∧ UsizeAt d (off a 16) j
    | .index => UsizeAt d a 2) ∧
    BytesAt d (off a 24) t.2.toBytes

/-- A `Vec<Term>` at `a` holding `ts` in the buffer at `p`. -/
def TermsAt (d : DataMem) (a p : BitVec 64) (ts : Array ProverAsm.Model.Bus.Leaves.Term) : Prop :=
  VecAt d a p ts.size ∧ ∀ i (h : i < ts.size), TermAt d (off p (48 * i)) ts[i]

/-- `push_terms`'s entry state: the runtime at `σ`; the coordinate `c` at RDI, in the bytes `inputs`; `w` at RSI;
`public` in RDX; the terms `ts` at RCX, their buffer of `cap` entries at `tp`, a live heap block; the constant `k`
at R8. -/
def PushTermsPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (c : ProverAsm.Model.Bus.Leaves.Coord) (w : E)
    (pub : Nat) (ts : Array ProverAsm.Model.Bus.Leaves.Term) (k : E) (tp : BitVec 64) (cap : Nat)
    (inputs : BitVec 64 → Prop) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ TCoordAt m.dmem (reg m .rdi) c ∧
    (∀ d, (∀ p, inputs p → d.get? p = m.dmem.get? p) → TCoordAt d (reg m .rdi) c) ∧
    BytesAt m.dmem (reg m .rsi) w.toBytes ∧ (reg m .rdx).toNat = pub ∧
    TermsAt m.dmem (reg m .rcx) tp ts ∧ UsizeAt m.dmem (reg m .rcx) cap ∧ (cap = 0 ∨ (tp, 48 * cap) ∈ σ.live) ∧
    BytesAt m.dmem (reg m .r8) k.toBytes ∧
    Regions σ m S [(reg m .rcx, 24), (reg m .rsi, 24), (reg m .r8, 24), (tp, 48 * cap)] ∧
    ∀ p, inputs p → ¬ σ.own p ∧ ¬ scratch m S p ∧ ¬ InRange (reg m .rcx) 24 p ∧ ¬ InRange (reg m .r8) 24 p ∧
      ¬ InRange tp (48 * cap) p

/-- `push_terms`'s return: the terms and the constant are the model's `pushTerms`, the terms' buffer kept or grown
into a fresh one; every other live block kept. The runtime does not own the terms' 24 bytes or the constant's:
only the old terms' buffer may be freed. -/
def PushTermsPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (c : ProverAsm.Model.Bus.Leaves.Coord) (w : E)
    (pub : Nat) (ts : Array ProverAsm.Model.Bus.Leaves.Term) (k : E) (tp : BitVec 64) (cap : Nat)
    (m m' : MachineData) : Prop :=
  let r := ProverAsm.Model.Bus.Leaves.pushTerms pub w c (ts, k)
  ∃ σ' tp', RtPost rt S σ σ' (fun p ↦ InRange (reg m .rcx) 24 p ∨ InRange (reg m .r8) 24 p ∨
      InRange tp (48 * cap) p) m m' ∧
    (∀ b ∈ σ.live, b ≠ (tp, 48 * cap) → b ∈ σ'.live) ∧
    Statement.TranscriptTier.NotOwned σ' [(reg m .rcx, 24), (reg m .r8, 24)] ∧
    TermsAt m'.dmem (reg m .rcx) tp' r.1 ∧ BytesAt m'.dmem (reg m .r8) r.2.toBytes

/-- **`push_terms`' contract.** -/
def PushTermsSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ c w pub ts k tp cap inputs, SpecOrStop (Kraken.label! pushTermsLabel)
    (PushTermsPre rt S σ c w pub ts k tp cap inputs) (PushTermsPost rt S σ c w pub ts k tp cap)

/-! ## `LeafBlock::fill` -/

/-- **The `LeafBlock` at `a`** is the model's `lb`, its terms in the buffer at `tp`. -/
def LeafBlockAt (d : DataMem) (a tp : BitVec 64) (lb : ProverAsm.Model.Bus.Leaves.LeafBlock) : Prop :=
  TermsAt d a tp lb.terms ∧ UsizeAt d (off a 24) lb.side ∧ UsizeAt d (off a 32) lb.offset ∧
    UsizeAt d (off a 40) lb.kappa ∧ UsizeAt d (off a 48) lb.rows ∧ BytesAt d (off a 56) lb.constPart.toBytes ∧
    BytesAt d (off a 80) [if lb.onto then 1 else 0]

/-- Slots of scalars from `a`, 24 bytes each, mapped: a written slot (`some`) holds its scalar. -/
def SlotsAt (d : DataMem) (a : BitVec 64) (xs : Array (Option E)) : Prop :=
  NoWrap a (24 * xs.size) ∧ Mapped d a (24 * xs.size) ∧
    ∀ i (h : i < xs.size), ∀ v, xs[i] = some v → BytesAt d (off a (24 * i)) v.toBytes

/-- `fill`'s entry state: the runtime at `σ`; the block `lb` at RDI, its terms at `tp`; `z0` in RSI; the output's
slots `out` at RDX, RCX; the columns at R8, R9, their words at `cs`. The block, its terms and the columns are in the
bytes `inputs`, apart from the output. -/
def FillPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (lb : ProverAsm.Model.Bus.Leaves.LeafBlock) (tp : BitVec 64)
    (z0 : Nat) (out : Array (Option E)) (cols : List (List K)) (cs : List (BitVec 64))
    (inputs : BitVec 64 → Prop) (m : MachineData) : Prop :=
  let inp := fun d ↦ LeafBlockAt d (reg m .rdi) tp lb ∧ ColsAt d (reg m .r8) cs cols
  RtPre rt S σ m ∧ inp m.dmem ∧ (∀ d, (∀ p, inputs p → d.get? p = m.dmem.get? p) → inp d) ∧
    (reg m .rsi).toNat = z0 ∧ (reg m .rcx).toNat = out.size ∧ SlotsAt m.dmem (reg m .rdx) out ∧
    (reg m .r9).toNat = cols.length ∧ Regions σ m S [(reg m .rdx, 24 * out.size)] ∧
    ∀ p, inputs p → ¬ σ.own p ∧ ¬ scratch m S p ∧ ¬ InRange (reg m .rdx) (24 * out.size) p

/-- `fill`'s return: the output slice in RAX, RDX (`out.assume_init_mut()`), its slots the model's `fill`; memory
changed only in the output, the runtime's memory and the stack; the live blocks as they were (`fill_lanes` frees the
coefficients' `Vec` it allocates); the runtime given nothing (`NoGift`); the hole left alone (`HoleKept`). -/
def FillPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (lb : ProverAsm.Model.Bus.Leaves.LeafBlock) (z0 : Nat)
    (out : Array (Option E)) (cols : List (List K)) (m m' : MachineData) : Prop :=
  ∃ σ', RtPost rt S σ σ' (InRange (reg m .rdx) (24 * out.size)) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧
    reg m' .rax = reg m .rdx ∧ (reg m' .rdx).toNat = out.size ∧
    SlotsAt m'.dmem (reg m .rdx)
      (ProverAsm.Model.Bus.Leaves.LeafBlock.fill lb z0 out (cols.map List.toArray).toArray) ∧ HoleKept m m'

/-- **`fill`'s contract.** -/
def FillSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ lb tp z0 out cols cs inputs, SpecOrStop (Kraken.label! fillLabel)
    (FillPre rt S σ lb tp z0 out cols cs inputs) (FillPost rt S σ lb z0 out cols)

/-! ## `table_sumcheck::message_small` -/

/-- **The `Form` at `a`** is the model's summand `s`. -/
def SummandAt (d : DataMem) (a : BitVec 64) (s : ProverAsm.Model.Table.Summand) : Prop :=
  (∃ p, VecAt d a p s.lin.length ∧ ∀ i (h : i < s.lin.length),
    UsizeAt d (off p (32 * i)) s.lin[i].1 ∧ BytesAt d (off p (32 * i + 8)) s.lin[i].2.toBytes) ∧
  (∃ p, VecAt d (off a 24) p s.groups.length ∧ ∀ i (h : i < s.groups.length),
    UsizeAt d (off p (32 * i)) s.groups[i].1 ∧ ∃ q, VecAt d (off p (32 * i + 8)) q s.groups[i].2.length ∧
      ∀ j (hj : j < s.groups[i].2.length), UsizeAt d (off q (32 * j)) s.groups[i].2[j].1 ∧
        BytesAt d (off q (32 * j + 8)) s.groups[i].2[j].2.toBytes) ∧
  (∃ p, VecAt d (off a 48) p s.used.length ∧ ∀ i (h : i < s.used.length), UsizeAt d (off p (8 * i)) s.used[i]) ∧
  BytesAt d (off a 72) s.constant.toBytes

/-- `message_small`'s entry state: the runtime at `σ`; the result's 48 bytes at RDI;
the summand `s` at RSI; its state, one `F192x8` a column of its width, at RDX, RCX; `eqr` at R8, R9; `half` and
`at_one` on the stack. The summand, the state and `eqr` are in the bytes `inputs`, apart from the result. -/
def MessageSmallPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (s : ProverAsm.Model.Table.Summand)
    (state : ProverAsm.Model.Table.State) (eqr : List E) (half : Nat) (atOne : Bool)
    (inputs : BitVec 64 → Prop) (m : MachineData) : Prop :=
  let inp := fun d ↦ SummandAt d (reg m .rsi) s ∧
    (∀ c < s.width, X8At d (off (reg m .rdx) (192 * c)) (state c)) ∧ EsAt d (reg m .r8) eqr
  RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 48 ∧ inp m.dmem ∧
    (∀ d, (∀ p, inputs p → d.get? p = m.dmem.get? p) → inp d) ∧
    (reg m .rcx).toNat = s.width ∧ (reg m .r9).toNat = eqr.length ∧ stackArg m 1 = half ∧
    stackArg m 2 % 256 = (if atOne then 1 else 0) ∧ Mapped m.dmem (off (rspOf m) 8) 16 ∧
    Regions σ m S [(reg m .rdi, 48)] ∧
    ∀ p, inputs p → ¬ σ.own p ∧ ¬ scratch m S p ∧ ¬ InRange (reg m .rdi) 48 p

/-- `message_small`'s return: the model's `messageSmall`, its two scalars at the result; memory changed only in the
result, the runtime's memory and the stack; every live block kept; the runtime given nothing (`NoGift`). -/
def MessageSmallPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (s : ProverAsm.Model.Table.Summand)
    (state : ProverAsm.Model.Table.State) (eqr : List E) (half : Nat) (atOne : Bool) (m m' : MachineData) :
    Prop :=
  let r := ProverAsm.Model.Table.messageSmall s state eqr.toArray half atOne
  ∃ σ', RtPost rt S σ σ' (InRange (reg m .rdi) 48) m m' ∧ NoGift σ σ' m ∧ KeepsLive σ σ' ∧
    EsAt m'.dmem (reg m .rdi) [r.1, r.2]

/-- **`message_small`'s contract**. -/
def MessageSmallSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ s state eqr half atOne inputs, SpecOrStop (Kraken.label! messageSmallLabel)
    (MessageSmallPre rt S σ s state eqr half atOne inputs) (MessageSmallPost rt S σ s state eqr half atOne)

/-! ## `QuaternaryLayerState::leave_groups` -/

/-- The model's layer state, with its vertical kernels' groups. -/
abbrev Layer := ProverAsm.Model.Gkr.LayerState ProverAsm.Model.Gkr.Vertical.kernels

/-- A group (`[F192x8; 8]`, 1536 bytes) at `a`, if written. -/
def GroupAt (d : DataMem) (a : BitVec 64) : Option ProverAsm.Model.Gkr.Vertical.Group → Prop
  | none => Mapped d a 1536
  | some g => ∀ j : Fin 8, X8At d (off a (192 * j.val)) fun p ↦ if h : p < 8 then g j ⟨p, h⟩ else 0

/-- **The `QuaternaryLayerState` at `a`** is the model's `st`, its rows in the buffer at `vp` of `vcap` scalars. -/
def LayerAt (d : DataMem) (a vp : BitVec 64) (vcap : Nat) (st : Layer) : Prop :=
  VecEAt d a vp st.values.toList ∧ UsizeAt d a vcap ∧
    (∃ p, VecAt d (off a 24) p st.groups.size ∧
      ∀ i (h : i < st.groups.size), GroupAt d (off p (1536 * i)) st.groups[i]) ∧
    (∃ p, VecAt d (off a 72) p st.ones.length ∧ RangesAt d p st.ones) ∧ UsizeAt d (off a 96) st.logicalRows

/-- `leave_groups`' entry state: the runtime at `σ`; the state `st` at RDI, its rows'
buffer a live heap block (or none); the state apart, off the stack, none of the runtime's. -/
def LeaveGroupsPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (st : Layer) (vp : BitVec 64)
    (vcap : Nat) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ LayerAt m.dmem (reg m .rdi) vp vcap st ∧ (vcap = 0 ∨ (vp, 24 * vcap) ∈ σ.live) ∧
    Regions σ m S [(reg m .rdi, 104)]

/-- `leave_groups`' return: the state is the model's `leaveGroups`, its rows in a buffer of the old one or a fresh
one; every live block but the old rows' kept; memory changed only in the state, its buffers, the runtime's memory
and the stack. The runtime does not own the state's 104 bytes: only its old buffers may be freed. -/
def LeaveGroupsPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (st : Layer) (vp : BitVec 64)
    (vcap : Nat) (m m' : MachineData) : Prop :=
  ∃ σ' vp' vcap', RtPost rt S σ σ' (fun p ↦ InRange (reg m .rdi) 104 p ∨ InRange vp (24 * vcap) p ∨
      ∃ g, BitVec.ofNat 64 (wordOf m.dmem (off (reg m .rdi) 32) 8) = g ∧ InRange g (1536 * st.groups.size) p)
      m m' ∧
    (∀ b ∈ σ.live, b ≠ (vp, 24 * vcap) → b ∈ σ'.live) ∧
    Statement.TranscriptTier.NotOwned σ' [(reg m .rdi, 104)] ∧
    LayerAt m'.dmem (reg m .rdi) vp' vcap' (ProverAsm.Model.Gkr.LayerState.leaveGroups st) ∧
    ((vp', vcap') = (vp, vcap) ∨ Owned S σ σ' (InRange vp (24 * vcap)) m m' vp' (24 * vcap'))

/-- **`leave_groups`' contract**. -/
def LeaveGroupsSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ st vp vcap, SpecOrStop (Kraken.label! leaveGroupsLabel) (LeaveGroupsPre rt S σ st vp vcap)
    (LeaveGroupsPost rt S σ st vp vcap)

/-! ## `vertical::Message::flush` -/

/-- **The `SplitEq` at `a`** is the model's `eq`. -/
def SplitEqAt (d : DataMem) (a : BitVec 64) (eq : ProverAsm.Model.Gkr.SplitEq) : Prop :=
  (∃ p, VecEAt d a p eq.lo.toList) ∧ (∃ p, VecEAt d (off a 24) p eq.hi.toList) ∧ UsizeAt d (off a 72) eq.loBits

/-- **The `Message` at `a`** is the model's `msg`: each `Sum4` reducing to its sum, the totals, the block. -/
def MessageAt (d : DataMem) (a : BitVec 64) (msg : ProverAsm.Model.Gkr.Vertical.Message) : Prop :=
  (∀ i : Fin 4, Sum4At d (off a (96 * i.val)) (msg.sums i)) ∧
    EsAt d (off a 384) (List.ofFn msg.total) ∧ UsizeAt d (off a 480) msg.block

/-- `flush`'s read-only data: `G_SPILL_256`, the reduction's nibble table twice (`.LCPI404_0`, read by `vmovdqa`,
32-aligned in `tableAlign`). -/
def flushTables : List (Label × List UInt8) := [(".LCPI404_0", reduceNibbles ++ reduceNibbles)]

/-- `flush`'s entry state, with `S` bytes of stack: the message `msg` at RDI, 32-aligned (`Message` is
`repr(align(32))`; the code moves its sums and totals with `vmovdqa`), its `SplitEq` `eq` at the word `488`, the
`SplitEq` and its `hi` buffer apart from the message's first 480 bytes (the code zeroes the sums before it reads
them); the message off the stack; the table of `flushTables` in place, apart from the message. -/
def FlushPre [Kraken.Labels] (S : Nat) (eq : ProverAsm.Model.Gkr.SplitEq)
    (msg : ProverAsm.Model.Gkr.Vertical.Message) (m : MachineData) : Prop :=
  StackOk m S ∧ MessageAt m.dmem (reg m .rdi) msg ∧ (reg m .rdi).toNat % 32 = 0 ∧ msg.block < eq.hi.size ∧
    (∃ e, UsizeAt m.dmem (off (reg m .rdi) 488) e.toNat ∧ SplitEqAt m.dmem e eq ∧ NoWrap e 80 ∧
      (∀ p, InRange e 80 p → ¬ InRange (reg m .rdi) 480 p) ∧
      ∀ p, (∃ q, VecEAt m.dmem (off e 24) q eq.hi.toList ∧ InRange q (24 * eq.hi.size) p) →
        ¬ InRange (reg m .rdi) 480 p) ∧
    OffStack m S (reg m .rdi) 512 ∧
    ProverAsm.Statement.TablesAt m S flushTables ∧ ProverAsm.Statement.ApartTables (reg m .rdi) 480 flushTables

/-- `flush`'s return: the message is the model's `Message.flush`; memory changed only in its sums and totals and
the stack; the direction flag kept. -/
def FlushPost (S : Nat) (eq : ProverAsm.Model.Gkr.SplitEq)
    (msg : ProverAsm.Model.Gkr.Vertical.Message) (m m' : MachineData) : Prop :=
  MessageAt m'.dmem (reg m .rdi) (ProverAsm.Model.Gkr.Vertical.Message.flush eq msg) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange (reg m .rdi) 480 p ∨ scratch m S p) ∧ Saved m m' ∧ m'.df = m.df

/-- **`flush`'s contract**. -/
def FlushSpec [Host] (S : Nat) : Prop :=
  ∀ eq msg, SpecOrStop (Kraken.label! flushLabel) (FlushPre S eq msg) (FlushPost S eq msg)

/-! ## The theorems -/

/-- The stack each function uses, and the runtime's callees' budget. -/
structure Frames where
  rt : Nat
  layoutOf : Nat
  accumulate : Nat
  pushTerms : Nat
  fill : Nat
  messageSmall : Nat
  leaveGroups : Nat
  flush : Nat

/-- **The x86-64 contracts of `layout_of` and the bus's small callees**, on any host placing the pinned functions
(`placed`) and under the runtime's contracts. -/
structure Theorems (placed : ∀ [Host], Prop) (F : Frames) : Prop where
  layoutOf : ∀ [Host] rt tb cell off, placed → Contracts rt F.rt tb cell off → LayoutOfSpec rt F.layoutOf
  accumulate : ∀ [Host] rt tb cell off, placed → Contracts rt F.rt tb cell off → AccumulateSpec rt F.accumulate
  pushTerms : ∀ [Host] rt tb cell off, placed → Contracts rt F.rt tb cell off → PushTermsSpec rt F.pushTerms
  fill : ∀ [Host] rt tb cell off, placed → Contracts rt F.rt tb cell off → FillSpec rt F.fill
  messageSmall : ∀ [Host] rt tb cell off, placed → Contracts rt F.rt tb cell off →
    MessageSmallSpec rt F.messageSmall
  leaveGroups : ∀ [Host] rt tb cell off, placed → Contracts rt F.rt tb cell off → LeaveGroupsSpec rt F.leaveGroups
  flush : ∀ [Host], placed → FlushSpec F.flush

end ProverAsm.Contract.Bus.Callees

end
