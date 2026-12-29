module

public import Bridge.ProverAsm.Statement.Prove
public import Bridge.ProverAsm.Statement.Tables
import ProverAsm.Heavy

/-!
# One condition on the loaded image at an entry

`EntryPre` (`Bridge/ProverAsm/Statement/Prove.lean`) says nothing of the loaded image but the runtime's GOT slots. This
module states the missing part. The trusted text does not have it.

- `Image`: the objects that an entry reads, by label. Prove and Execute have different ones.
- `LoadedImage`: the condition at the entry state, in five parts. The first two are what the linked file gives:
  `LinkOk` (addresses only) and `FileAt` (static bytes and relocated words). The other three are what the loader and the
  program's start establish: `LoaderAt` (GOT slots, `tls_index` words, the thread-locals' offsets), `HeldApart` (each
  object is data memory, off the runtime's memory, the heap, the thread's block and the call's objects) and `FirstState`
  (the writable statics).
- `RuntimeAt`: `RuntimeOk`'s facts at given witnesses. `RuntimeImage` opens the runtime state `σ`, the thread's block
  `tb` and the offset `off` once, for both.
- `EntryImagePre`: `EntryPre` with `RuntimeImage` in the place of `RuntimeOk`, at `EntryPre`'s own `stackSize`.
- `RuntimeImage.runtimeOk`, `EntryImagePre.entryPre`: `RuntimeOk` and `EntryPre`, by projection.
- `LoadedImage.mono`: the condition for more objects gives it for fewer, so Prove's gives the shared part.

`FirstState` is the state at the first call of the process. A later call needs another form (`ReadyState`).
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (TableDataAt tableRegions Input InputAt OutputAt RuntimeOk EntryPre)

@[expose] public section

/-! ## The objects -/

/-- **The objects of the linked file that an entry reads**, by label:

- `tables`: read-only tables, each its bytes, aligned as `tableAlign` says;
- `parts`: bytes at an offset of a read-only object;
- `reads`: read-only bytes whose values no contract asks, each object and its size;
- `aligns`: the labels whose addresses a contract asks to be aligned, and to what;
- `slots`: relocated words of read-only objects (a vtable's method, a pointer in a table): the object, the word's
  offset, and the label whose address it holds;
- `jumps`: relative jump tables, each with its targets in order;
- `got`, `weak`: the GOT slots besides `runtimeSyms`, and those of weak symbols;
- `tls`: the `tls_index` labels of the local-dynamic accesses;
- `statics`: the writable statics and their sizes;
- `onces`: the `Once` words in them, each its static and its offset;
- `locals`: the dispatcher's thread-locals, each its `@DTPOFF` label and its size;
- `groups`: the read-only objects that a proof needs pairwise apart, tables and relocated words. The linker can merge
  equal constants, so this is asked of a group only. -/
structure Image where
  tables : List (Label × List UInt8) := []
  parts : List (Label × Nat × List UInt8) := []
  reads : List (Label × Nat) := []
  aligns : List (Label × Nat) := []
  slots : List (Label × Nat × Label) := []
  jumps : List (Label × List Label) := []
  got : List Label := []
  weak : List Label := []
  tls : List Label := []
  statics : List (Label × Nat) := []
  onces : List (Label × Nat) := []
  locals : List (Label × Nat) := []
  groups : List (List (Label × List UInt8) × List (Label × Nat)) := []

namespace Image

/-- The objects of both. -/
def add (I J : Image) : Image where
  tables := I.tables ++ J.tables
  parts := I.parts ++ J.parts
  reads := I.reads ++ J.reads
  aligns := I.aligns ++ J.aligns
  slots := I.slots ++ J.slots
  jumps := I.jumps ++ J.jumps
  got := I.got ++ J.got
  weak := I.weak ++ J.weak
  tls := I.tls ++ J.tls
  statics := I.statics ++ J.statics
  onces := I.onces ++ J.onces
  locals := I.locals ++ J.locals
  groups := I.groups ++ J.groups

/-- Each object of `I` is one of `J`. -/
structure Sub (I J : Image) : Prop where
  tables : I.tables ⊆ J.tables
  parts : I.parts ⊆ J.parts
  reads : I.reads ⊆ J.reads
  aligns : I.aligns ⊆ J.aligns
  slots : I.slots ⊆ J.slots
  jumps : I.jumps ⊆ J.jumps
  got : I.got ⊆ J.got
  weak : I.weak ⊆ J.weak
  tls : I.tls ⊆ J.tls
  statics : I.statics ⊆ J.statics
  onces : I.onces ⊆ J.onces
  locals : I.locals ⊆ J.locals
  groups : I.groups ⊆ J.groups

theorem sub_add_left (I J : Image) : I.Sub (I.add J) where
  tables _ h := List.mem_append_left _ h
  parts _ h := List.mem_append_left _ h
  reads _ h := List.mem_append_left _ h
  aligns _ h := List.mem_append_left _ h
  slots _ h := List.mem_append_left _ h
  jumps _ h := List.mem_append_left _ h
  got _ h := List.mem_append_left _ h
  weak _ h := List.mem_append_left _ h
  tls _ h := List.mem_append_left _ h
  statics _ h := List.mem_append_left _ h
  onces _ h := List.mem_append_left _ h
  locals _ h := List.mem_append_left _ h
  groups _ h := List.mem_append_left _ h

section
variable [Kraken.Labels] (I : Image)

/-- The read-only objects' bytes. -/
def readOnly : List (BitVec 64 × Nat) :=
  (tableRegions I.tables ++ I.parts.map (fun p ↦ (addrOf p.1 + BitVec.ofNat 64 p.2.1, p.2.2.length))) ++
    (I.slots.map (fun s ↦ (addrOf s.1 + BitVec.ofNat 64 s.2.1, 8)) ++
      (I.jumps.map (fun j ↦ (addrOf j.1, 4 * j.2.length)) ++ I.reads.map fun l ↦ (addrOf l.1, l.2)))

/-- The words that the loader writes before the program runs. -/
def loaderWords : List (BitVec 64 × Nat) :=
  (I.got ++ I.weak).map (fun l ↦ (gotAddr l, 8)) ++ I.tls.map fun l ↦ (addrOf l, 16)

/-- What the program only reads. -/
def fixed : List (BitVec 64 × Nat) := I.readOnly ++ I.loaderWords

/-- The writable statics. -/
def writable : List (BitVec 64 × Nat) := I.statics.map fun l ↦ (addrOf l.1, l.2)

/-- The dispatcher's thread-locals, its block at `tb`. -/
def cells (tb : BitVec 64) : List (BitVec 64 × Nat) := I.locals.map fun l ↦ (tb + addrOf l.1, l.2)

end

end Image

section
variable [Kraken.Labels]

/-! ## What the linked file gives -/

/-- **The linked addresses**: a statement on labels only.

- `noWrap`, `got`: each object does not wrap around and is off the runtime's GOT slots;
- `off`: no byte that the program only reads is in a writable static;
- `align`: the alignments;
- `apart`: two statics are apart;
- `gotOff`: a read-only object and a `tls_index` are apart from each listed GOT slot: the objects are in other sections,
  and an index has GOT entries of its own;
- `tlsOff`: a `tls_index` is apart from the read-only objects;
- `groups`: the objects of a group are pairwise apart. -/
structure LinkOk (I : Image) : Prop where
  noWrap : ∀ r ∈ I.fixed ++ I.writable, NoWrap r.1 r.2
  got : ∀ r ∈ I.fixed ++ I.writable, GotApart r.1 r.2
  off : ∀ r ∈ I.fixed, ∀ w ∈ I.writable, ∀ q, InRange r.1 r.2 q → ¬ InRange w.1 w.2 q
  align : ∀ a ∈ I.aligns, (addrOf a.1).toNat % a.2 = 0
  apart : ∀ a ∈ I.statics, ∀ b ∈ I.statics, a ≠ b → Apart (addrOf a.1) a.2 (addrOf b.1) b.2
  gotOff : ∀ r ∈ I.readOnly ++ I.tls.map (fun l ↦ (addrOf l, 16)), ∀ l ∈ I.got ++ I.weak,
    Apart r.1 r.2 (gotAddr l) 8
  tlsOff : ∀ l ∈ I.tls, ∀ r ∈ I.readOnly, Apart (addrOf l) 16 r.1 r.2
  groups : ∀ g ∈ I.groups,
    (tableRegions g.1 ++ g.2.map fun s : Label × Nat ↦ (addrOf s.1 + BitVec.ofNat 64 s.2, 8)).Pairwise
      fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2

/-- **The static bytes and the relocated words**, in the memory `d`: each table's bytes, aligned; the parts'
bytes; each relocated word the address of its label; each entry of a jump table the distance of its target from the
table. -/
structure FileAt (I : Image) (d : DataMem) : Prop where
  table : ∀ t ∈ I.tables, TableDataAt d t
  part : ∀ p ∈ I.parts, BytesAt d (addrOf p.1 + BitVec.ofNat 64 p.2.1) p.2.2
  slot : ∀ s ∈ I.slots,
    ProverAsm.Runtime.WordAt d (addrOf s.1 + BitVec.ofNat 64 s.2.1) 8 (addrOf s.2.2).toNat
  jump : ∀ j ∈ I.jumps, ∀ i (h : i < j.2.length), ∃ v : BitVec 32,
    ProverAsm.Runtime.WordAt d (addrOf j.1 + BitVec.ofNat 64 (4 * i)) 4 v.toNat ∧
      addrOf j.1 + v.signExtend 64 = addrOf j.2[i]

/-! ## What the loader and the program's start establish -/

/-- **The loader's words** in the memory of `m`: each GOT slot holds its function, a weak one its function or `0`; the
offset word of each `tls_index` is `0`; `off` is `SCRATCH`'s `@DTPOFF`; `__cxa_thread_atexit_impl` is linked. -/
structure LoaderAt (I : Image) (off : Nat) (m : MachineData) : Prop where
  got : ∀ l ∈ I.got, SlotBound m l
  weak : ∀ l ∈ I.weak, WeakSlot m l
  tls : ∀ l ∈ I.tls, ProverAsm.Runtime.WordAt m.dmem (addrOf l + 8#64) 8 0
  scratch : ScratchDtpoff off
  cxa : CxaThreadAtexitLinked

/-- **The call's objects** at the entry state `m`: the input's areas `R`, the output's struct at RSI, its buffer (`cap`
units of `unit` bytes at `buf`), and the entry's `n` bytes of stack with the return address. -/
def CallByte (n unit : Nat) (R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (m : MachineData) (q : BitVec 64) :
    Prop :=
  R q ∨ InRange (reg m .rsi) 32 q ∨ InRange buf (unit * cap) q ∨ scratchRet m n q

/-- The byte `q` is none of the runtime's, in no live heap block, and in no object of the call. -/
def OffRun (σ : RtState) (n unit : Nat) (R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (m : MachineData)
    (q : BitVec 64) : Prop :=
  ¬ σ.own q ∧ (∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) ∧ ¬ CallByte n unit R buf cap m q

/-- **The image in the running process** at the entry state `m`, the runtime at `σ`, the thread's block at `tb`:

- `held`: each object of the image is data memory, off the runtime, the heap and the call's objects;
- `cells`, `cellsNoWrap`, `cellsGot`: the same for the dispatcher's thread-locals, and they are off the GOT slots;
- `cellsOff`: no byte of the image is in one of them;
- `cellsApart`: two of them are apart. -/
structure HeldApart (I : Image) (σ : RtState) (tb : BitVec 64) (n unit : Nat) (R : BitVec 64 → Prop)
    (buf : BitVec 64) (cap : Nat) (m : MachineData) : Prop where
  held : ∀ r ∈ I.fixed ++ I.writable, Mapped m.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ n unit R buf cap m q
  cells : ∀ r ∈ I.cells tb, Mapped m.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ n unit R buf cap m q
  cellsNoWrap : ∀ r ∈ I.cells tb, NoWrap r.1 r.2
  cellsGot : ∀ r ∈ I.cells tb, GotApart r.1 r.2
  cellsOff : ∀ r ∈ I.fixed ++ I.writable, ∀ c ∈ I.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange c.1 c.2 q
  cellsApart : ∀ a ∈ I.locals, ∀ b ∈ I.locals, a ≠ b →
    ∀ q, InRange (tb + addrOf a.1) a.2 q → ¬ InRange (tb + addrOf b.1) b.2 q

/-- **The writable statics at the first call**, in the memory `d`: each listed `Once` word is the file's `3` (not
started); no thread has panicked; std's statics are usable; and the dispatcher's `IN_TASK` and `WORKER_ID` are `0`. -/
structure FirstState (I : Image) (tb : BitVec 64) (d : DataMem) : Prop where
  once : ∀ o ∈ I.onces, ProverAsm.Runtime.WordAt d (addrOf o.1 + BitVec.ofNat 64 o.2) 4 3
  panic : NoPanic d
  std : StdUsable tb d
  random : RandomStatics d
  inTask : ProverAsm.Runtime.WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0
  worker : ProverAsm.Runtime.WordAt d (tb + addrOf workerIdDtpoffLabel) 8 0

/-- **The loaded image at the entry state `m`**, for the objects `I`, with the runtime at `σ`, the thread's block at
`tb`, `SCRATCH` at the offset `off`, and the entry's `n` bytes of stack. -/
structure LoadedImage (I : Image) (σ : RtState) (tb : BitVec 64) (off n unit : Nat) (R : BitVec 64 → Prop)
    (buf : BitVec 64) (cap : Nat) (m : MachineData) : Prop where
  link : LinkOk I
  file : FileAt I m.dmem
  loader : LoaderAt I off m
  held : HeldApart I σ tb n unit R buf cap m
  first : FirstState I tb m.dmem

/-! ## Fewer objects -/

omit [Kraken.Labels] in
theorem append_sub {α : Type _} {a b c d : List α} (h1 : a ⊆ c) (h2 : b ⊆ d) : a ++ b ⊆ c ++ d := fun _ hx =>
  (List.mem_append.mp hx).elim (fun h => List.mem_append_left _ (h1 h)) fun h => List.mem_append_right _ (h2 h)

omit [Kraken.Labels] in
theorem map_sub {α β : Type _} {a b : List α} (f : α → β) (h : a ⊆ b) : a.map f ⊆ b.map f := fun x hx => by
  obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨y, h hy, hxy⟩

theorem Image.Sub.readOnly {I J : Image} (h : I.Sub J) : I.readOnly ⊆ J.readOnly :=
  append_sub (append_sub (map_sub _ h.tables) (map_sub _ h.parts))
    (append_sub (map_sub _ h.slots) (append_sub (map_sub _ h.jumps) (map_sub _ h.reads)))

theorem Image.Sub.fixed {I J : Image} (h : I.Sub J) : I.fixed ⊆ J.fixed :=
  append_sub h.readOnly (append_sub (map_sub _ (append_sub h.got h.weak)) (map_sub _ h.tls))

theorem Image.Sub.writable {I J : Image} (h : I.Sub J) : I.writable ⊆ J.writable := map_sub _ h.statics

theorem Image.Sub.cells {I J : Image} (h : I.Sub J) (tb : BitVec 64) : I.cells tb ⊆ J.cells tb := map_sub _ h.locals

theorem Image.Sub.all {I J : Image} (h : I.Sub J) : I.fixed ++ I.writable ⊆ J.fixed ++ J.writable :=
  append_sub h.fixed h.writable

/-- **The condition for more objects gives it for fewer.** -/
theorem LoadedImage.mono {I J : Image} (hs : I.Sub J) {σ : RtState} {tb : BitVec 64} {off n unit : Nat}
    {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {m : MachineData}
    (h : LoadedImage J σ tb off n unit R buf cap m) : LoadedImage I σ tb off n unit R buf cap m where
  link := {
    noWrap := fun r hr => h.link.noWrap r (hs.all hr)
    got := fun r hr => h.link.got r (hs.all hr)
    off := fun r hr w hw => h.link.off r (hs.fixed hr) w (hs.writable hw)
    align := fun a ha => h.link.align a (hs.aligns ha)
    apart := fun a ha b hb => h.link.apart a (hs.statics ha) b (hs.statics hb)
    gotOff := fun r hr l hl => h.link.gotOff r (append_sub hs.readOnly (map_sub _ hs.tls) hr) l
      (append_sub hs.got hs.weak hl)
    tlsOff := fun l hl r hr => h.link.tlsOff l (hs.tls hl) r (hs.readOnly hr)
    groups := fun g hg => h.link.groups g (hs.groups hg) }
  file := {
    table := fun t ht => h.file.table t (hs.tables ht)
    part := fun p hp => h.file.part p (hs.parts hp)
    slot := fun s hs' => h.file.slot s (hs.slots hs')
    jump := fun j hj => h.file.jump j (hs.jumps hj) }
  loader := {
    got := fun l hl => h.loader.got l (hs.got hl)
    weak := fun l hl => h.loader.weak l (hs.weak hl)
    tls := fun l hl => h.loader.tls l (hs.tls hl)
    scratch := h.loader.scratch
    cxa := h.loader.cxa }
  held := {
    held := fun r hr => h.held.held r (hs.all hr)
    cells := fun r hr => h.held.cells r (hs.cells tb hr)
    cellsNoWrap := fun r hr => h.held.cellsNoWrap r (hs.cells tb hr)
    cellsGot := fun r hr => h.held.cellsGot r (hs.cells tb hr)
    cellsOff := fun r hr c hc => h.held.cellsOff r (hs.all hr) c (hs.cells tb hc)
    cellsApart := fun a ha b hb => h.held.cellsApart a (hs.locals ha) b (hs.locals hb) }
  first := {
    once := fun o ho => h.first.once o (hs.onces ho)
    panic := h.first.panic
    std := h.first.std
    random := h.first.random
    inTask := h.first.inTask
    worker := h.first.worker }

end

/-! ## The entry -/

section
variable [Host]

/-- **`RuntimeOk`'s facts at given witnesses.** -/
structure RuntimeAt (rt : Runtime) (σ : RtState) (tb cell : BitVec 64) (off S Sw : Nat) (m : MachineData)
    (own : BitVec 64 → Prop) : Prop where
  contracts : RuntimeContracts rt S Sw tb cell off
  pre : RtPre rt S σ m
  ownEq : own = σ.own

/-- **The runtime and the loaded image at one entry state**: the runtime, its state `σ`, the thread's block `tb`, the
`WORKER_ID` cell and the offset `off` are opened once, for both. -/
def RuntimeImage (I : Image) (S Sw n unit : Nat) (R own : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat)
    (m : MachineData) : Prop :=
  ∃ (rt : Runtime) (σ : RtState) (tb cell : BitVec 64) (off : Nat),
    RuntimeAt rt σ tb cell off S Sw m own ∧ LoadedImage I σ tb off n unit R buf cap m

/-- **`EntryPre` with the loaded image**: `RuntimeImage` in the place of `RuntimeOk`, at the same `stackSize`. -/
def EntryImagePre (I : Image) (S Sw stackSize unit : Nat) (x : Input) (R own : BitVec 64 → Prop) (buf : BitVec 64)
    (cap : Nat) (initState : MachineData) (retAddr : Int64) : Prop :=
  let inp := reg initState .rdi
  let outp := reg initState .rsi
  let stack := fun p ↦ InRange (rspOf initState - BitVec.ofNat 64 stackSize) (stackSize + 8) p
  InputAt R initState.dmem inp x ∧ OutputAt initState.dmem outp buf cap unit ∧
    StackOk initState stackSize ∧ (rspOf initState).toNat % 16 = 8 ∧ initState.df = false ∧
    BytesAt initState.dmem (rspOf initState)
      (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)) ∧
    RuntimeImage I S Sw stackSize unit R own buf cap initState ∧
    (∀ p, R p → ¬ InRange outp 32 p ∧ ¬ InRange buf (unit * cap) p ∧ ¬ stack p ∧ ¬ own p) ∧
    (∀ p, InRange outp 32 p → ¬ InRange buf (unit * cap) p ∧ ¬ stack p ∧ ¬ own p) ∧
    (∀ p, InRange buf (unit * cap) p → ¬ stack p ∧ ¬ own p) ∧
    HoleUnmapped initState.dmem

variable {I J : Image} {S Sw n unit : Nat} {x : Input} {R own : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}
  {m : MachineData} {retAddr : Int64}

/-- **The old `RuntimeOk`, by projection.** -/
theorem RuntimeImage.runtimeOk (h : RuntimeImage I S Sw n unit R own buf cap m) : RuntimeOk S Sw m own := by
  obtain ⟨rt, σ, tb, cell, off, hr, -⟩ := h
  exact ⟨rt, σ, tb, cell, off, hr.contracts, hr.pre, hr.ownEq⟩

/-- **The old `EntryPre`, by projection.** -/
theorem EntryImagePre.entryPre (h : EntryImagePre I S Sw n unit x R own buf cap m retAddr) :
    EntryPre S Sw n unit x R own buf cap m retAddr := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7.runtimeOk, h8⟩

/-- **The runtime and the image of a start, at common witnesses.** -/
theorem EntryImagePre.image (h : EntryImagePre I S Sw n unit x R own buf cap m retAddr) :
    RuntimeImage I S Sw n unit R own buf cap m := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := h
  exact h7

theorem RuntimeImage.mono (hs : I.Sub J) (h : RuntimeImage J S Sw n unit R own buf cap m) :
    RuntimeImage I S Sw n unit R own buf cap m := by
  obtain ⟨rt, σ, tb, cell, off, hr, hi⟩ := h
  exact ⟨rt, σ, tb, cell, off, hr, hi.mono hs⟩

/-- **A start for more objects is one for fewer.** -/
theorem EntryImagePre.mono (hs : I.Sub J) (h : EntryImagePre J S Sw n unit x R own buf cap m retAddr) :
    EntryImagePre I S Sw n unit x R own buf cap m retAddr := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7.mono hs, h8⟩

end

end

#guard_axioms LoadedImage.mono
#guard_axioms RuntimeImage.runtimeOk
#guard_axioms EntryImagePre.entryPre
#guard_axioms EntryImagePre.image
#guard_axioms EntryImagePre.mono

end ProverAsm.Contract.Prove.EntryImage
