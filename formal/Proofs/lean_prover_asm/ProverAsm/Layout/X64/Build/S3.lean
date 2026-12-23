module

public import ProverAsm.Layout.X64.Build.D1
public import ProverAsm.Layout.X64.Build.Walks3L
public import ProverAsm.Layout.X64.Build.Walks3B

/-!
# The build fragment's third segment (S3): its steps

S3 runs from `c3` (`.LBB325_250`, D2's end) to D3's start (`cD3`): the windows' copies, the spare slots' loop
(`c3L`) and `block_lanes_into`'s padding block (`c3B`). The runtime along the fragment at `c3` is D2's (after
`split_stack`'s dispatch), so S3 states its steps over any runtime predicate `R` that meets `RunOk`: callees find
their runtime precondition, the runtime's memory is outer memory, the start's regions are none of it, a walk that
writes the frame, `IN_TASK` and blocks handed out along the fragment keeps it, so does a call into the runtime that
gives it nothing, and the tables keep their bytes.

The facts (`P3`) are `PR`'s, with `R` and the three blocks of S2 (the output and input words' buffers, the windows)
handed out along the fragment (`Blocks3`), and `.LCPI325_1` at its label (ghost 165). After `block_lanes_into`
(`P3B`) and at D3's start (`PD3`) the padding block is the model's (`PadAt`), or there is none (ghost 206 `-1`).

- `c3_step`, `c3L_step`: the walks `wk3`, `wk3L` reach a stop, the loop's cut, `block_lanes_into`'s return
  (`c3B`) or D3's start;
- `c3B_step`: `wk3B` reaches D3's start.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (RtK FreshK)
open ProverAsm.Model.Witness.Columns (Buf Win Bufs)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-! ## The runtime along S3 -/

section
variable [Kraken.Labels]

/-- The vtables `Table::fill`'s dispatch reads (`TableFillPre`'s). -/
def vtFill : List (BitVec 64 × Nat) :=
  ProverAsm.Statement.vtableRegions
    (ProverAsm.Statement.dispatchVtables tableFillVtables ++ [(gPowInitVtableLabel, 40)])

/-- **A block handed out along the fragment that is no worker's scratch line**: live at `σ`, live at the start
only as a block the fragment may have given back (a scratch's line at the start, or one of `tk`: the allocator
may hand it out again), mapped and not wrapping in `d`, each byte the runtime's at the start, not data memory then, or in a block the
fragment may have given back by then (a scratch's line at the start, which a dispatch may free, or one of `tk`);
nonempty, and apart from the line each of the `T` workers' `SCRATCH` cells records in `d` (its capacity at `8`, its
buffer at `16`): a dispatch may make a new line of what the runtime owned. -/
def FreshB (σs : RtState) (T : Nat) (sc : Scratches) (tk : List (BitVec 64 × Nat)) (σ : RtState)
    (m0 : MachineData) (b : BitVec 64 × Nat) (d : MachineData) : Prop :=
  (b ∈ σ.live ∧ (b ∈ σs.live → b ∈ sc.blocks T ++ tk) ∧ Mapped d.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧
    ∀ i < b.2, σs.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i) ∨
      InRegions (sc.blocks T ++ tk) (b.1 + BitVec.ofNat 64 i)) ∧ 0 < b.2 ∧ ∀ i < T, ∀ (n : Nat) (p : BitVec 64),
    WordAt d.dmem (scratchCell (sc.tbs i) sc.off + 8#64) 8 n →
    WordAt d.dmem (scratchCell (sc.tbs i) sc.off + 16#64) 8 p.toNat →
    ∀ q, InRange b.1 b.2 q → ¬ InRange p (lineBytes * n) q

/-- The blocks of `FreshB` at `σ` in `d` live at `σ'` are those of `FreshB` at `σ'` in `d'`, whatever the blocks
given back. -/
def KeepsB (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (σ σ' : RtState) (d d' : MachineData) :
    Prop :=
  ∀ tk b, FreshB σs T sc tk σ m0 b d → b ∈ σ'.live → FreshB σs T sc tk σ' m0 b d'

omit [Kraken.Labels] in
/-- A block of `FreshB` with fewer blocks given back is one with more. -/
theorem FreshB.mono {σs : RtState} {T : Nat} {sc : Scratches} {tk tk' : List (BitVec 64 × Nat)} {σ : RtState}
    {m0 : MachineData} {b : BitVec 64 × Nat} {d : MachineData} (h : FreshB σs T sc tk σ m0 b d)
    (ht : ∀ x ∈ tk, x ∈ tk') : FreshB σs T sc tk' σ m0 b d :=
  ⟨⟨h.1.1, fun hs => (List.mem_append.mp (h.1.2.1 hs)).elim (List.mem_append_left _)
      fun hx => List.mem_append_right _ (ht _ hx), h.1.2.2.1, h.1.2.2.2.1,
    fun i hi => (h.1.2.2.2.2 i hi).imp_right (Or.imp_right
    fun ⟨r, hr, hq⟩ => ⟨r, (List.mem_append.mp hr).elim (List.mem_append_left _)
      fun hr => List.mem_append_right _ (ht r hr), hq⟩)⟩, h.2⟩

omit [Kraken.Labels] in
/-- **A block of `FreshB` stays one**: live at a later `σ'`, data memory and the scratches' cells kept. -/
theorem FreshB.keep {σs : RtState} {T : Nat} {sc : Scratches} {tk : List (BitVec 64 × Nat)} {σ σ' : RtState}
    {m0 : MachineData} {b : BitVec 64 × Nat} {d d' : MachineData} (h : FreshB σs T sc tk σ m0 b d)
    (hl : b ∈ σ'.live) (hk : Kept d.dmem d'.dmem)
    (hc : ∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → d'.dmem.get? q = d.dmem.get? q) :
    FreshB σs T sc tk σ' m0 b d' := by
  refine ⟨⟨hl, h.1.2.1, fun i hi => hk _ (h.1.2.2.1 i hi), h.1.2.2.2⟩, h.2.1, fun i hi n p h8 h16 => h.2.2 i hi n p (h8.of_agree fun j hj => ?_)
    (h16.of_agree fun j hj => ?_)⟩
  · exact (hc i hi _ (inR2 _ (by unfold scratchCellBytes; omega))).symm
  · exact (hc i hi _ (inR2 _ (by unfold scratchCellBytes; omega))).symm

/-- **A byte a call that dispatches may name** at `σ` in `d`: the frame's, a block's handed out along the fragment
(`FreshB`), `TABLES`' or a vtable's of `vtFill`. -/
def CallReg (σs : RtState) (T : Nat) (sc : Scratches) (tk : List (BitVec 64 × Nat)) (m0 : MachineData)
    (σ : RtState) (d : MachineData) (q : BitVec 64) : Prop :=
  Fragment.InFrag m0 2888 q ∨ (∃ b, FreshB σs T sc tk σ m0 b d ∧ InRange b.1 b.2 q) ∨
    InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions vtFill q

/-- The read-only bytes the fragment reads after its dispatches: the vtables, the `tls_index`, the tables and
constants. -/
def rodD : List (BitVec 64 × Nat) :=
  ProverAsm.Statement.vtableRegions buildVtables ++
    ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod

/-- **`rodD` kept since the start `m0`.** -/
def RodKept (m0 d : MachineData) : Prop :=
  ∀ q, InRegions rodD q → (m0.dmem.get? q).isSome → d.dmem.get? q = m0.dmem.get? q

/-- **What the fragment asks of the runtime along it `R`**, `IN_TASK` at `it`, with `S` bytes of stack, the
fragment free to free the start's blocks `tk`: a callee entered at the frame's base finds its runtime precondition
(`pre`); the runtime's memory is outer memory, was not data memory at the start or is one of `tk` (`own`); S1's
regions, the pool's memory and the tables are none of it (`notOwn`); a walk that writes the frame, `IN_TASK` and
blocks handed out along the fragment keeps `R` (`walk`), so does a call into the runtime that gives it nothing and
writes frame bytes (`call`), and `free` of a block handed out along the fragment (`free`), each keeping the blocks
handed out (`KeepsB`); the start's blocks but the scratches' lines and `tk` stay live (`live`); a block a call
hands out is one of the fragment's (`handed`); the tables keep their bytes (`rod`); at a call
from the frame's base the pool is ready with some lines in the scratches, apart from what the call names, and what
code that dispatches may write is none of the frame, S1's regions, the tables and the blocks handed out (`ready`),
and is the fragment's outer memory, unmapped at the start or one of `tk` (`out`); the read-only bytes `rodD` are
kept (`rodK`); a call that dispatches with those lines and writes the frame, blocks handed out, `TABLES` and, when
`TABLES` was not built before it, `TABLES`' buffers after it, live then, keeps `R` and the blocks handed out
(`dispatch`). -/
structure RunOk (rt : Runtime) (S : Nat) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (it : BitVec 64) (m0 : MachineData) (tk : List (BitVec 64 × Nat)) (R : RtState → MachineData → Prop) :
    Prop where
  pre : ∀ {σ : RtState} {d : MachineData} {Sr : Nat}, R σ d → Kept m0.dmem d.dmem →
    rspOf d = Fragment.fragBase m0 → Sr + 8 ≤ S → RtPre rt Sr σ d
  own : ∀ {σ : RtState} {d : MachineData} {q : BitVec 64}, R σ d → σ.own q →
    OutB S σs pool wp T sc it m0 q ∨ Unm m0 q ∨ InRegions tk q
  notOwn : ∀ {σ : RtState} {d : MachineData} {q : BitVec 64}, R σ d →
    (InRegions (buildRegions it m0) q ∨ PoolMem pool wp T m0.dmem q ∨ InRegions buildRod q) →
    (m0.dmem.get? q).isSome → ¬ σ.own q
  walk : ∀ {σ : RtState} {d d' : MachineData} {W : BitVec 64 → Prop}, R σ d → Kept d.dmem d'.dmem →
    SameOutside d.dmem d'.dmem W →
    (∀ q, W q → Fragment.InFrag m0 2888 q ∨ InRange it 1 q ∨ ∃ b, FreshB σs T sc tk σ m0 b d ∧ InRange b.1 b.2 q) →
    R σ d' ∧ KeepsB σs T sc m0 σ σ d d'
  call : ∀ {σ σ' : RtState} {d d' : MachineData} {Sr : Nat} {G : BitVec 64 → Prop}, Sr + 8 ≤ S → R σ d →
    Kept m0.dmem d.dmem → rspOf d = Fragment.fragBase m0 → RtPost rt Sr σ σ' G d d' → NoGift σ σ' d →
    KeepsLive σ σ' → (∀ b ∈ σ'.live, b ∉ σ.live → Handed Sr σ σ' (fun _ => False) d d' b.1 b.2) →
    (∀ q, G q → Fragment.InFrag m0 2888 q) → R σ' d' ∧ KeepsB σs T sc m0 σ σ' d d'
  handed : ∀ {σ σ' : RtState} {d d' : MachineData} {Sr : Nat} {G : BitVec 64 → Prop} {b : BitVec 64 × Nat},
    Sr + 8 ≤ S → R σ d → Kept m0.dmem d.dmem → rspOf d = Fragment.fragBase m0 → RtPost rt Sr σ σ' G d d' →
    Handed Sr σ σ' (fun _ => False) d d' b.1 b.2 → b ∈ σ'.live → 0 < b.2 →
    (∀ q, G q → Fragment.InFrag m0 2888 q) → FreshB σs T sc tk σ' m0 b d'
  rod : ∀ {σ : RtState} {d : MachineData} {q : BitVec 64}, R σ d → InRegions buildRod q →
    (m0.dmem.get? q).isSome → d.dmem.get? q = m0.dmem.get? q
  free : ∀ {σ σ' : RtState} {d d' : MachineData} {Sr : Nat} {b : BitVec 64 × Nat}, Sr + 8 ≤ S → R σ d →
    Kept m0.dmem d.dmem → rspOf d = Fragment.fragBase m0 → FreshB σs T sc tk σ m0 b d →
    RtPost rt Sr σ σ' (InRange b.1 b.2) d d' → σ'.live = σ.live.erase b → R σ' d' ∧ KeepsB σs T sc m0 σ σ' d d'
  live : ∀ {σ : RtState} {d : MachineData} {b : BitVec 64 × Nat}, R σ d → b ∈ σs.live → b ∉ sc.blocks T →
    b ∉ tk → b ∈ σ.live
  ready : ∀ {σ : RtState} {d : MachineData} {Sr : Nat}, R σ d → Kept m0.dmem d.dmem →
    rspOf d = Fragment.fragBase m0 → Sr + 8 ≤ S → ∃ lines, PoolReady σ T pool wp cell { sc with lines } d.dmem ∧
      (∀ rs, (∀ q, InRegions rs q → CallReg σs T sc tk m0 σ d q) →
        SharedApart σ Sr pool wp T cell { sc with lines } rs d ∧ ScratchPre T { sc with lines } rs) ∧
      ∀ q, DispatchMem Sr σ pool wp T { sc with lines } d q → ¬ Fragment.InFrag m0 2888 q ∧
        ¬ InRegions (buildRegions it m0) q ∧ ¬ InRegions buildRod q ∧
        ∀ b, FreshB σs T sc tk σ m0 b d → ¬ InRange b.1 b.2 q
  out : ∀ {σ : RtState} {d : MachineData} {Sr : Nat} {lines : Nat → BitVec 64 × Nat} {q : BitVec 64}, R σ d →
    Kept m0.dmem d.dmem → rspOf d = Fragment.fragBase m0 → Sr + 8 ≤ S →
    PoolReady σ T pool wp cell { sc with lines } d.dmem → DispatchMem Sr σ pool wp T { sc with lines } d q →
    OutB S σs pool wp T sc it m0 q ∨ Unm m0 q ∨ InRegions tk q
  rodK : ∀ {σ : RtState} {d : MachineData}, R σ d → RodKept m0 d
  dispatch : ∀ {σ σ' : RtState} {d d' : MachineData} {Sr : Nat} {lines : Nat → BitVec 64 × Nat}
    {W : BitVec 64 → Prop}, Sr + 8 ≤ S → R σ d → Kept m0.dmem d.dmem → rspOf d = Fragment.fragBase m0 →
    PoolReady σ T pool wp cell { sc with lines } d.dmem →
    DispatchPost rt Sr σ σ' pool wp cell T { sc with lines } W d.dmem d d' →
    (∀ q, W q → Fragment.InFrag m0 2888 q ∨ (∃ b, FreshB σs T sc tk σ m0 b d ∧ InRange b.1 b.2 q) ∨
      (¬ TablesBuilt d.dmem ∧ (InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks d'.dmem) q))) →
    (∀ b ∈ gPowBlocks d'.dmem, b ∈ σ'.live) →
    R σ' d' ∧ ∀ tk' b, FreshB σs T sc tk' σ m0 b d → FreshB σs T sc tk' σ' m0 b d'

/-- **`free` of the start's block `b` takes the runtime along the fragment from `R` to `R'`**, keeping the blocks
handed out. -/
def FreesTo (rt : Runtime) (S : Nat) (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData)
    (b : BitVec 64 × Nat) (R R' : RtState → MachineData → Prop) : Prop :=
  ∀ {σ σ' : RtState} {d d' : MachineData} {Sr : Nat}, Sr + 8 ≤ S → R σ d → Kept m0.dmem d.dmem →
    rspOf d = Fragment.fragBase m0 → b ∈ σ.live → RtPost rt Sr σ σ' (InRange b.1 b.2) d d' →
    σ'.live = σ.live.erase b → R' σ' d' ∧ KeepsB σs T sc m0 σ σ' d d'

/-- S2's blocks at S3: the output words' buffer (ghost 98), the input words' (99) and the windows (173), handed out
along the fragment before it gave any block of the start's back. -/
def Blocks3 (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (g : Nat → BitVec 64) (σ : RtState)
    (d : MachineData) : Prop :=
  FreshB σs T sc [] σ m0 (g 98, 864) d ∧ FreshB σs T sc [] σ m0 (g 99, 648) d ∧
    FreshB σs T sc [] σ m0 (g 173, 16 * nCols) d

/-- The model's buffers' addresses: the stack `q`'s, output word `w`'s (`words w`), input word `v`'s (`inputs v`). -/
structure BufAddrs where
  q : BitVec 64
  words : Nat → BitVec 64
  inputs : Nat → BitVec 64

/-- A buffer's address. -/
def BufAddrs.at (ba : BufAddrs) : Buf → BitVec 64
  | .stack => ba.q
  | .word w => ba.words w
  | .input v => ba.inputs v

/-- The buffers' blocks, 8 bytes a slot: the stack's, then the output words', then the input words'. -/
def BufAddrs.blocks (ba : BufAddrs) (b : Bufs) : List (BitVec 64 × Nat) :=
  (ba.q, 8 * b.q.size) :: (List.range b.words.size).map (fun w ↦ (ba.words w, 8 * (b.words.getD w #[]).size)) ++
    (List.range b.inputs.size).map (fun v ↦ (ba.inputs v, 8 * (b.inputs.getD v #[]).size))

/-- **The windows** at `wa` (`nCols` slices, 16 bytes each), the model's `wins`: window `c`'s length at `16 c + 8`
and, when nonempty, its address (its buffer's, `8 off` on) at `16 c`; an empty window's address is any. -/
def WinsAt (d : DataMem) (wa : BitVec 64) (ba : BufAddrs) (wins : Array Win) : Prop :=
  wins.size = nCols ∧ ∀ c (h : c < wins.size), UsizeAt d (off wa (16 * c + 8)) wins[c].len ∧
    (wins[c].len ≠ 0 → UsizeAt d (off wa (16 * c)) (ba.at wins[c].buf + BitVec.ofNat 64 (8 * wins[c].off)).toNat)

/-- **The buffers** at `ba`, the model's `b`: each written slot (`some v`) holds `v`'s word. -/
def BufsAt (d : DataMem) (ba : BufAddrs) (b : Bufs) : Prop :=
  (∀ j v, b.q[j]? = some (some v) → KsAt d (off ba.q (8 * j)) [v]) ∧
    (∀ w j v, (b.words.getD w #[])[j]? = some (some v) → KsAt d (off (ba.words w) (8 * j)) [v]) ∧
    ∀ i j v, (b.inputs.getD i #[])[j]? = some (some v) → KsAt d (off (ba.inputs i) (8 * j)) [v]

end

/-! ## The facts -/

section
variable [Host]

/-- **S3's facts**, with more of the runtime `X`: `PR`'s, the runtime `R`, S2's blocks (`Blocks3`) and `X` at the
same state; `.LCPI325_1` (ghost 165) at its label. -/
def P3X (R X : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches) (pool wp : BitVec 64)
    (k : Nat) (tb it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PR (fun σ d => R σ d ∧ Blocks3 σs T sc m0 g σ d ∧ X σ d) σs T pool wp k tb it m0 g d ∧
    g 165 = addrOf ".LCPI325_1"

/-- **S3's facts** at `c3` and `c3L`. -/
abbrev P3 (R : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches)
    (pool wp : BitVec 64) (k : Nat) (tb it : BitVec 64) (m0 : MachineData) :
    (Nat → BitVec 64) → MachineData → Prop :=
  P3X R (fun _ _ => True) σs T sc pool wp k tb it m0

/-- `block_lanes_into`'s words: the model's padding block's committed lanes, as `BlockLanesIntoPost` states them. -/
def padCol (i : Nat) : BitVec 64 :=
  (ProverAsm.Model.KeccakGkr.Witness.blockLanesInto 12 #[] none ⟨fun _ ↦ 0, fun _ ↦ 0⟩).col i

/-- **The padding block** at its `Vec`'s capacity `cap`, buffer `ptr` and length `len`: a block of `8 cap` bytes
handed out along the fragment, `len` its `blockLanesWords 12` words, the model's. -/
def PadAt (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (cap ptr len : BitVec 64) (σ : RtState)
    (d : MachineData) : Prop :=
  FreshB σs T sc [] σ m0 (ptr, 8 * cap.toNat) d ∧ cap.toNat < 2 ^ 63 ∧ len.toNat = blockLanesWords 12 ∧
    len.toNat ≤ cap.toNat ∧ ∀ i < blockLanesWords 12, WordAt d.dmem (ptr + BitVec.ofNat 64 (8 * i)) 8 (padCol i).toNat

/-- **The padding block** (`PadAt`), not `g_powers`' buffer (ghosts 22 and 26): `free` of the one keeps the
other live. -/
def PadG (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (g : Nat → BitVec 64)
    (cap ptr len : BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  PadAt σs T sc m0 cap ptr len σ d ∧ (ptr, 8 * cap.toNat) ≠ (g 22, 8 * (g 26).toNat)

/-- **The facts after `block_lanes_into`** (`c3B`): `P3`'s, the padding block at ghosts 208 (capacity), 209
(buffer) and 210 (length). -/
def P3B (R : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches)
    (pool wp : BitVec 64) (k : Nat) (tb it : BitVec 64) (m0 : MachineData)
    (g : Nat → BitVec 64) : MachineData → Prop :=
  P3X R (PadG σs T sc m0 g (g 208) (g 209) (g 210)) σs T sc pool wp k tb it m0 g

/-- The padding block at D3's start: none (ghost 206 `-1`), or at ghosts 206 (capacity), 207 (buffer, also R13's
ghost 211) and 208 (length). -/
def PadD3 (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (g : Nat → BitVec 64) (σ : RtState)
    (d : MachineData) : Prop :=
  g 206 = BitVec.allOnes 64 ∨ PadG σs T sc m0 g (g 206) (g 207) (g 208) σ d ∧ g 211 = g 207

/-- **The facts at D3's start** (`cD3`): `P3`'s and the padding block (`PadD3`). -/
def PD3 (R : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches)
    (pool wp : BitVec 64) (k : Nat) (tb it : BitVec 64) (m0 : MachineData)
    (g : Nat → BitVec 64) : MachineData → Prop :=
  P3X R (PadD3 σs T sc m0 g) σs T sc pool wp k tb it m0 g

end

/-! ## Cuts with S3's regions -/

theorem rs3_lt : ∀ p ∈ rs3, p.1 < 200 := by decide

section

/-- Two cuts with S3's regions, ghosts agreeing below `200`, have the same regions. -/
theorem regions3 {A B : Cut2} (hA : A.rs = rs3) (hB : B.rs = rs3) {g g' : Nat → BitVec 64}
    (he : ∀ j < 200, g' j = g j) : B.regions g' = A.regions g := by
  unfold Cut.regions
  rw [hA, hB]
  exact List.map_congr_left fun p hp => by rw [he p.1 (rs3_lt p hp)]

/-- A range of one list within a range of another, over the same regions. -/
theorem inLim_sub {env env' : Env} {l l' : List (Nat × Nat × Nat)} (hr : env'.regions = env.regions)
    (hs : ∀ q ∈ l, ∃ q' ∈ l', q'.1 = q.1 ∧ q'.2.1 ≤ q.2.1 ∧ q.2.2 ≤ q'.2.2) {a : BitVec 64}
    (h : InLim env l a) : InLim env' l' a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨q', hq', e, l1, l2⟩ := hs q hq
  exact ⟨q', hq', b, sz, by rw [hr, e]; exact hb, by omega, by omega⟩

/-- S3's ranges, its walks' writes and `block_lanes_into`'s result lie in its dirty ranges. -/
theorem lim3_sub : ∀ q ∈ dirty3 ++ lim3 ++ [(0, 2200, 2224)], ∃ q' ∈ dirty3,
    q'.1 = q.1 ∧ q'.2.1 ≤ q.2.1 ∧ q.2.2 ≤ q'.2.2 := by
  decide

/-- A byte of an environment's region `r` at `(b, n)`, in its range `(r, lo, hi)`. -/
theorem inRange_of_inLim {env : Env} {r lo hi : Nat} {b : BitVec 64} {n : Nat}
    (hb : env.regions[r]? = some (b, n)) (hnw : NoWrap b n) (hhi : hi ≤ n) {q : BitVec 64}
    (h : InLim env [(r, lo, hi)] q) : InRange b n q := by
  obtain ⟨q', hq', b', sz, hb', h1, h2⟩ := h
  rw [List.mem_singleton] at hq'
  subst hq'
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  unfold NoWrap at hnw
  rw [inRange_iff hnw]
  simp only at h1 h2
  omega

end

section
variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- A base of a cut with S3's regions. -/
theorem base3 {B : Cut2} (hB : B.rs = rs3) {g' : Nat → BitVec 64} (d : MachineData) {r j n : Nat}
    (hr : rs3[r]? = some (j, n)) : (B.envAt k g' d).base r = g' j := by
  unfold Env.base
  show (((B.regions g')[r]?).map (·.1)).getD 0 = _
  rw [Cut.regions_get, hB, hr]
  rfl

/-- **`c3`'s aliases** at a cut with S3's regions, from a source with them: the `Pool`, `.LCPI325_0` and
`IN_TASK` (`aliasD`), `.LCPI325_1` (ghost 165) and the program (R12's ghost). -/
theorem alias3 (hA : At2 k m0 8 Out H A P g st) (hAr : A.rs = rs3) (hAa : A.aliases = c3.aliases) {B : Cut2}
    (hBr : B.rs = rs3) {g' : Nat → BitVec 64} (he : ∀ j < 200, g' j = g j) (h87 : g' 87 = addrOf ".LCPI325_0")
    (h165 : g' 165 = addrOf ".LCPI325_1") (d : MachineData) :
    ∀ q ∈ c3.aliases, q.1.eval (B.envAt k g' d) = (B.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have h0 : BitVec.ofInt 64 (0 : Int) = 0#64 := rfl
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact aliasD_at hA (rest := [(98, 864), (99, 648), (165, 16), (173, 16 * nCols)]) hAr
      (by rw [hAa]; rfl) (B := B) (rest' := [(98, 864), (99, 648), (165, 16), (173, 16 * nCols)]) hBr
      (fun j hj => he j (by omega)) h87 d q hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [base3 hBr d (r := rD + 2) (j := 165) (n := 16) rfl, h0, BitVec.add_zero, h165]
      rfl
    · rw [base3 hBr d (r := rs1.length - 1) (j := Reg64.r12.idx) (n := 24) rfl, h0, BitVec.add_zero]
      rfl


end

/-! ## The leaves of S3's walks -/

section

/-- **A leaf `leaf3Ok` accepts**: a stop call, the loop's cut, D3's start or `block_lanes_into`'s call. -/
theorem leaf3_cases {A : Cut2} {lf : Leaf} (h : leaf3Ok A lf = true) :
    (∃ j, lf.stop = .at j ∧ j ∈ stopSites ∧ lf.S.reg .rsp = some (.ptr 0 8)) ∨
    (lf.stop = .at 1781 ∧ edgeOk2 (σ3L lf.S) A c3L rs3.length lf.S lim3 = true ∧ bound3L lf = true) ∨
    (lf.stop = .at 1856 ∧ edgeOk2 (σ3D lf.S) A cD3 rs3.length lf.S lim3 = true ∧ pad3 A lf.S = true) ∨
    (lf.stop = .call blockLanesIntoLabel 1829 ∧ A.i ≠ 1829 ∧ lf.S.reg .rsp = some (.ptr 0 0) ∧
      lf.S.reg .rdi = some (.ptr 0 2200) ∧ lf.S.reg .rsi = some (.lit 12) ∧
      lf.S.reg .rdx = some (.ptr 0 1352) ∧ slot3 lf.S = true ∧
      callOk2 (σ3B lf.S) [] resBL A c3B rs3.length lf.S lim3 [(0, 2200, 2224)] [] = true) := by
  rcases lf with ⟨cs, S', stop⟩
  unfold leaf3Ok at h
  cases stop with
  | «at» j =>
    dsimp only at h ⊢
    split at h
    next h1 => exact .inl ⟨j, rfl, by simpa using h1, by simpa using h⟩
    split at h
    next h2 =>
      obtain rfl : j = 1781 := by simpa using h2
      simp only [Bool.and_eq_true] at h
      exact .inr (.inl ⟨rfl, h.1, h.2⟩)
    split at h
    next h3 =>
      obtain rfl : j = 1856 := by simpa using h3
      simp only [Bool.and_eq_true] at h
      exact .inr (.inr (.inl ⟨rfl, h.1, h.2⟩))
    cases h
  | call l r =>
    dsimp only at h ⊢
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hA, hl⟩, hr⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    rw [bne_iff_ne] at hA
    rw [beq_iff_eq] at hl hr h1 h2 h3 h4
    subst hl hr
    exact .inr (.inr (.inr ⟨rfl, hA, h1, h2, h3, h4, h5, h6⟩))
  | _ => cases h

/-- A call leaf `leaf3Ok` accepts returns to 1829, the cut's `ret` (a cut other than `c3B`'s). -/
theorem leaf3_ret [Host] {k : Nat} {A : Cut2} (hA : A.i ≠ 1829 → A.ret = 1829) {g : Nat → BitVec 64}
    {d : MachineData} {lf : Leaf} (h : leaf3Ok A lf = true) : lf.stop.RetOk (A.envAt k g d) k := by
  rcases leaf3_cases h with ⟨j, hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, hi, -⟩ <;> rw [hs]
  · trivial
  · trivial
  · trivial
  · show (Host.addrOf (k + A.ret)).toBitVec = _
    rw [hA hi]

/-- **The windows' index into `c3L` below `N_COLUMNS`**, from `bound3L`. -/
theorem bound3L_eval [Kraken.Labels] {env : Env} {lf : Leaf} (h : bound3L lf = true) (hc : CondsOk env lf.conds) :
    ((regOf lf.S .rdi).eval env).toNat < nCols := by
  unfold bound3L at h
  split at h
  · rename_i n hn
    rw [hn]
    simp only [Sym.eval, BitVec.toNat_ofNat]
    have := of_decide_eq_true h
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) this
  · have hm := List.mem_of_elem_eq_true h
    have := mem_of_allOf hc hm
    simp only [SBool.eval, CmpOp.apply, Bool.not_eq_eq_eq_not, Bool.not_false] at this
    rw [BitVec.ult_iff_lt] at this
    exact this

end

/-! ## S3's facts across a walk -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {tk : List (BitVec 64 × Nat)} {R : RtState → MachineData → Prop} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {S' : SState}

omit [Host] in
/-- A byte of a worker's `SCRATCH` cell is one of the scratches' regions. -/
theorem cell_reg {i : Nat} (hi : i < T) {q : BitVec 64}
    (hq : InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) : InRegions (sc.regions T) q :=
  ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩

/-- **A block of `FreshB` across memory that changes only frame bytes.** -/
theorem FreshB.frame (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {σ : RtState}
    {b : BitVec 64 × Nat} {d d' : MachineData} (hf : FreshB σs T sc tk σ m0 b d) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hW : ∀ q, W q → Fragment.InFrag m0 2888 q) :
    FreshB σs T sc tk σ m0 b d' :=
  hf.keep hf.1.1 hk fun _ hi q hq => hs q fun hw => (h.frame.byte (hW q hw)).2 (cell_reg hi hq)

/-- **The runtime and S2's blocks across a walk of S3**: it writes the frame, `IN_TASK` and the windows; the blocks
handed out stay so (`KeepsB`). -/
theorem run3_walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 tk R) (hA : At2 k m0 8 Out H A P g st)
    (hAr : A.rs = rs3)
    (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel) {σ : RtState} (hr : R σ st.data)
    (hb : Blocks3 σs T sc m0 g σ st.data) (hm : Match (A.envAt k g st.data) S' st1.data)
    (hw : writesWithin S' lim3 = true) :
    R σ st1.data ∧ Blocks3 σs T sc m0 g σ st1.data ∧ KeepsB σs T sc m0 σ σ st.data st1.data ∧
      Kept st.data.dmem st1.data.dmem := by
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  obtain ⟨hO, hI, hW⟩ := hb
  suffices hWq : ∀ q, InLim (A.envAt k g st.data) lim3 q → Fragment.InFrag m0 2888 q ∨
      InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨
      ∃ b, FreshB σs T sc tk σ m0 b st.data ∧ InRange b.1 b.2 q by
    obtain ⟨hr', hkb⟩ := hRO.walk hr hk (hm.sameOutside_within hA.wf hw) hWq
    exact ⟨hr', ⟨hkb _ _ hO hO.1.1, hkb _ _ hI hI.1.1, hkb _ _ hW hW.1.1⟩, hkb, hk⟩
  intro q hq
  have hq' : InLim (A.envAt k g st.data) (dirtyB ++ ([(4, 0, 1)] ++ [(rWin, 0, 16 * nCols)])) q := hq
  rcases inLim_append.mp hq' with hq | hq
  · exact .inl (Fragment.inFrag_of_inLim (Fragment.region0 hA (by rw [hAr]; rfl) _) h.frame.noWrap
      (by decide) hq)
  · rcases inLim_append.mp hq with hq | hq
    · have hb4 : (A.envAt k g st.data).regions[4]? = some (tb + addrOf inTaskDtpoffLabel, 1) := by
        show (A.regions g)[4]? = _
        rw [Cut.regions_get, hAr, show rs3[4]? = some (56, 1) from rfl, Option.map_some, hg56]
      exact .inr (.inl (inRange_of_inLim hb4 (hA.wf.noWrap 4 _ _ hb4) (Nat.le_refl _) hq))
    · have hbW : (A.envAt k g st.data).regions[rWin]? = some (g 173, 16 * nCols) := by
        show (A.regions g)[rWin]? = _
        rw [Cut.regions_get, hAr, show rs3[rWin]? = some (173, 16 * nCols) from rfl, Option.map_some]
      exact .inr (.inr ⟨_, hW.mono fun _ h => absurd h List.not_mem_nil, inRange_of_inLim hbW hW.1.2.2.2.1 (Nat.le_refl _) hq⟩)

/-- **An edge of S3 between cuts with its regions**: its ghosts from `200` on, its writes in `lim3`. -/
theorem edge3 (hA : At2 k m0 8 Out (fun _ _ => False) A P g st) (hAr : A.rs = rs3) (hAd : A.dirty = dirty3)
    (hAa : A.aliases = c3.aliases) {B : Cut2} (hBr : B.rs = rs3) (hBd : B.dirty = dirty3)
    (hBa : B.aliases = c3.aliases) {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 200 ≤ q.1)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 σ A B rs3.length S' lim3 = true) (h87 : g 87 = addrOf ".LCPI325_0")
    (h165 : g 165 = addrOf ".LCPI325_1")
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st1.data)).toNat < q.2)
    {P' : (Nat → BitVec 64) → MachineData → Prop} (hP' : P' (gOf σ (A.envAt k g st.data)) st1.data) :
    At2 k m0 8 Out (fun _ _ => False) B P' (gOf σ (A.envAt k g st.data)) st1 := by
  have he : ∀ j < 200, gOf σ (A.envAt k g st.data) j = g j := fun j hj => gOf_low hσ _ hj
  refine At2.next (σ := σ) (p := rs3.length) (lim := lim3) hA hm hpc hok
    (fresh2_none (Nat.le_of_eq (congrArg List.length hBr))) ?_ hbd ?_ hP'
  · rw [hBa]
    exact alias3 hA hAr hAa hBr he ((he 87 (by omega)).trans h87) ((he 165 (by omega)).trans h165) _
  · intro q hq
    rcases hq with hq | hq
    · refine .inl ?_
      rw [hBd]
      rw [hAd] at hq
      exact inLim_sub (l := dirty3 ++ lim3) (regions3 hAr hBr he)
        (fun q hq => lim3_sub q (List.mem_append_left _ hq)) hq
    · exact hq.elim

end

end

end ProverAsm.Layout.X64.Build
