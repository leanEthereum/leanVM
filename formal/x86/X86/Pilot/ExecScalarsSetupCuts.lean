module

public import X86.Pilot.ExecScalarsSetupDefs
public import X86.Pilot.ExecScalarsGSpec
public import X86.Pilot.ExecScalarsFinCopy
public import X86.Pilot.ExecScalarsImg

/-!
# `cpu::execute::execute_scalars`: the entry from 50, its cuts and steps

After the witness names' check (`At50`), by directive (0-based, as `X86/Code/F/Execute_execute_scalars_3f9f3033.lean`):
`malloc(8)` (57, the `GPow`'s powers), the inline `GPow::new` at frame offset 64 and `get_or_insert(Fr + 120, 1, 0)`
(78, its coarse map), `GPow::extend(Fr + 64, max(B + 2, main_frame))` (83), the 96 bytes moved to 640, the `Mem` at
272 and `Mem::grow(Fr + 272, max(main_frame, 2) - 1)` (117), `put(0, pi[0])` (122), `put(1, pi[1])` (130),
`vec![0; n]` at 912 (141) and the `Advice`'s fields, `__rust_alloc(16 B, 8)` (152, the hints table), the table's
empty slices (157), the hints' slices (205), `__rust_alloc_zeroed(4 B, 4)` (223, the bytecode counts), the trace,
then `B = 1` to the end (`je _168` at 256) or the first head (261).

The cuts after each call's return (`C58` to `C224`) share `SC`: the frame, the caller's words, the entry's data
memory outside the window and the registry, frame words 24, 32, 40, and the blocks built so far (`Own`: pairwise
apart, not data memory at the entry, mapped, apart from the registry). The `GPow`'s representation enters by two
instantiation hypotheses: `GNewLaw` (the inline header with its coarse map is a `GPow` whose `grow` is `gnew`) and
`GMoveLaw` (its decoder reads the header's bytes, not its address). The steps (`S58Ok` to `EndOk`) compose into
`SetupOk` (`setupOk`).
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsLoop
open X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsGSpec

@[expose] public section

/-! ## The model's start -/

/-- The `Mem` before the public input: the cells to `max(main_frame, 2) - 1` allocated. -/
def mem0 (C : Ctx) : MemW := MemW.empty.ensure (max C.mainFrame 2 - 1)

/-- `initW` taken apart. -/
theorem initW_ok {S : Sem} {C : Ctx} {pi : W2 × W2} {s0 : StW S.G} (h : initW S C pi = .ok s0) :
    C.mainFrame < maxCells ∧ 0 < C.nops ∧ ∃ m1, (mem0 C).putS 0 pi.1 = .ok m1 ∧ m1.putS 1 pi.2 = .ok s0.mem ∧
      s0.g = S.gnew (max (C.nops + 2) C.mainFrame) ∧ s0.adv = ⟨C.mainFrame, fun _ => 0⟩ ∧
      s0.tr = ⟨fun _ => [], fun _ => 0⟩ ∧ s0.pc = 0 ∧ s0.fp = 0 ∧ s0.steps = 0 := by
  unfold initW at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  obtain ⟨m1, e1, h3⟩ := bind_ok h
  obtain ⟨m2, e2, h4⟩ := bind_ok h3
  cases h4
  exact ⟨by omega, by omega, m1, mapError_ok e1, mapError_ok e2, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable [AllocModel]

/-! ## The `GPow`'s instantiation hypotheses -/

section
variable {S : Sem}

/-- The empty `WordMap`'s state. -/
def mapE : GPowX.St := (fun _ => none, 0, 0)

/-- **The inline `GPow::new`** at `g`, its powers' buffer `p` (one word, 1) and its coarse map after
`get_or_insert(1, 0)`: pow `{1, p, 1}`, index `{0, 8, 0, 0}`, `baby` `None`; the header and both blocks data memory,
not wrapping, apart from the registry and each other, the blocks live. -/
structure GNewHdr (d : DataMem) (g : BitVec 64) : Prop where
  hMap : Mapped d g 96
  hNw : NoWrap g 96
  hG : Apart g 96 base size
  cap : word d g = 1#64
  len : word d (at' g 16) = 1#64
  one : word d (word d (at' g 8)) = 1#64
  i0 : word d (at' g 24) = 0#64
  i1 : word d (at' g 32) = 8#64
  i2 : word d (at' g 40) = 0#64
  i3 : word d (at' g 48) = 0#64
  crs : mapOf d (at' g 56) = GPowX.stepM mapE 1#64 0#64
  crsOk : GPowX.MapOk d (at' g 56)
  baby : word d (at' g 88) = 0#64
  pNz : word d (at' g 8) ≠ 0
  pLive : live d (word d (at' g 8)) = some 8
  pMap : Mapped d (word d (at' g 8)) 8
  pNw : NoWrap (word d (at' g 8)) 8
  pG : Apart (word d (at' g 8)) 8 base size
  pH : Apart (word d (at' g 8)) 8 g 96
  cH : Apart (GPowX.mP d (at' g 56)) (24 * GPowX.mN d (at' g 56)) g 96
  pC : Apart (word d (at' g 8)) 8 (GPowX.mP d (at' g 56)) (24 * GPowX.mN d (at' g 56))

/-- **`GNewLaw`** (an instantiation hypothesis): the inline header is a `GPow` (`GInv`) whose blocks' bytes are its
powers' buffer's or its coarse table's, and growing it to `n ≥ 3` is the model's `gnew n`. -/
def GNewLaw (GR : GRep S) : Prop :=
  ∀ d g, GNewHdr d g → GInv GR d g ∧
    (∀ b ∈ GR.blk d g, ∀ i < b.2, InRange (word d (at' g 8)) 8 (b.1 + BitVec.ofNat 64 i) ∨
      InRange (GPowX.mP d (at' g 56)) (24 * GPowX.mN d (at' g 56)) (b.1 + BitVec.ofNat 64 i)) ∧
    ∀ n, 3 ≤ n → n < 2 ^ 30 → S.grow (GR.dec d g) n = S.gnew n

/-- **`GMoveLaw`** (an instantiation hypothesis): a `GPow`'s twelve words copied from `g` to `g'`, its blocks' bytes
and registry entries kept, the new header placed as `GInv` asks, decode to the same `GPow`. -/
def GMoveLaw (GR : GRep S) : Prop :=
  ∀ d d' g g', GR.ok d g → (∀ j < 12, word d' (g' + BitVec.ofNat 64 (8 * j)) = word d (g + BitVec.ofNat 64 (8 * j))) →
    (∀ b ∈ GR.blk d g, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) →
    (∀ b ∈ GR.blk d g, live d' b.1 = live d b.1) → Mapped d' g' 96 → NoWrap g' 96 → Apart g' 96 base size →
    (∀ b ∈ GR.blk d g, b.2 ≠ 0 → Apart b.1 b.2 g' 96) →
    GR.dec d' g' = GR.dec d g ∧ GR.ok d' g' ∧ GR.blk d' g' = GR.blk d g

end

/-! ## The precondition -/

variable [XHostV]

/-- `B`, `main_frame`, the `Program`'s hint entries. -/
abbrev nB (m : MachineData) : Nat := (ctx m).nops
abbrev mfOf (m : MachineData) : Nat := (ctx m).mainFrame
def hpP (m : MachineData) : BitVec 64 := hpOf m.dmem (progP m)
def hnP (m : MachineData) : Nat := hnOf m.dmem (progP m)

/-- **The entry's precondition**: the check's (`EP`), the `Program`'s 100 bytes apart from the registry, the image, the
program as the loop reads it, the result's slot, the ABI's alignment; the public input (32 bytes) and the hint entries
(32 bytes each) data memory, not wrapping, apart from the window and the registry, every entry's `pc` below `B` (else
the table's bounds check traps); each `pc`'s hints fewer than `2^58`; `vec![0; n]`'s bound. -/
structure SetBP (m : MachineData) : Prop where
  ep : EP m
  pG : Apart (progP m) 100 base size
  img : ExecScalarsImg.ImgOk m
  prog : ProgOk m
  out : ExecScalarsFinCopy.OutOk m
  al : (rspOf m).toNat % 16 = 8
  piMap : Mapped m.dmem (piP m) 32
  piNw : NoWrap (piP m) 32
  piW : Apart (piP m) 32 (Wn m) nWn
  piG : Apart (piP m) 32 base size
  hMap : Mapped m.dmem (hpP m) (32 * hnP m)
  hNw : NoWrap (hpP m) (32 * hnP m)
  hW : hnP m ≠ 0 → Apart (hpP m) (32 * hnP m) (Wn m) nWn
  hG : hnP m ≠ 0 → Apart (hpP m) (32 * hnP m) base size
  hpc : ∀ j < hnP m, u32 m.dmem (hEnt m.dmem (progP m) j) < nB m
  hlen : ∀ pc < nB m, ((ctx m).hints pc).length < 2 ^ 58
  ns : 8 * nStreams m ≤ 9223372036854775800

/-! ## The cuts -/

/-- **The blocks built** `L`: pairwise apart, not data memory at the entry, mapped, not wrapping, apart from the
registry. -/
structure Own (m : MachineData) (d : DataMem) (L : List (BitVec 64 × Nat)) : Prop where
  apart : apartL L
  fresh : ∀ b ∈ L, ∀ i < b.2, m.dmem.get? (b.1 + BitVec.ofNat 64 i) = none
  own : ∀ b ∈ L, b.2 ≠ 0 → Mapped d b.1 b.2 ∧ NoWrap b.1 b.2
  gh : ∀ b ∈ L, b.2 ≠ 0 → Apart b.1 b.2 base size

/-- **What every cut from 50 holds**: RSP the frame, the caller's words, the entry's data memory outside the window
and the registry, frame words 24, 32, 40 (`B` as the `Program` has it), the blocks `L`. -/
structure SC (m : MachineData) (st : MachineState) (L : List (BitVec 64 × Nat)) : Prop where
  rsp : rspOf st.data = Fr m
  cf : CallFrame m (Fr m) (ws m) st.data
  keep : ∀ q, ¬InRange (Wn m) nWn q → ¬InRange base size q → (m.dmem.get? q).isSome →
    st.data.dmem.get? q = m.dmem.get? q
  w24 : word st.data.dmem (at' (Fr m) 24) = progP m
  w32 : word st.data.dmem (at' (Fr m) 32) = outP m
  w40 : word st.data.dmem (at' (Fr m) 40) = word m.dmem (at' (progP m) 16)
  own : Own m st.data.dmem L

/-- The `GPow`'s header while built, the `Mem`'s, the `Advice`'s. -/
def gF (m : MachineData) : BitVec 64 := at' (Fr m) 64
def gG (m : MachineData) : BitVec 64 := at' (Fr m) 640
def mM (m : MachineData) : BitVec 64 := at' (Fr m) 272
def aA (m : MachineData) : BitVec 64 := at' (Fr m) 912

/-- The registers callee-saved from the entry's check: R15 `&public_input`, RBX `n`, R14 the witness. -/
structure Rs (m : MachineData) (st : MachineState) : Prop where
  r15 : reg st.data .r15 = piP m
  rbx : reg st.data .rbx = reg m .rcx
  r14 : reg st.data .r14 = wit m

/-- `max(B + 2, main_frame)`, `GPow::new`'s argument. -/
def upG (m : MachineData) : Nat := max (nB m + 2) (mfOf m)

section
variable {S : Sem} (GR : GRep S)

/-- **After `malloc(8)`** (58): RAX the powers' buffer. -/
structure C58 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 58)
  sc : SC m st [(reg st.data .rax, 8)]
  rs : Rs m st
  nz : reg st.data .rax ≠ 0
  lv : live st.data.dmem (reg st.data .rax) = some 8
  rbp : reg st.data .rbp = 8#64
  r12 : reg st.data .r12 = BitVec.ofNat 64 (upG m)

/-- The inline `GPow`'s blocks: the powers' buffer and the coarse table. -/
def newBlk (d : DataMem) (g : BitVec 64) : List (BitVec 64 × Nat) :=
  [(word d (at' g 8), 8), (GPowX.mP d (at' g 56), 24 * GPowX.mN d (at' g 56))]

/-- **After `get_or_insert`** (79): the inline `GPow` at frame offset 64. -/
structure C79 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 79)
  sc : SC m st (newBlk st.data.dmem (gF m))
  rs : Rs m st
  hdr : GNewHdr st.data.dmem (gF m)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (upG m)
  r13 : reg st.data .r13 = at' (Fr m) 120

/-- **After `GPow::extend`** (84): the `GPow` at frame offset 64, the model's `gnew`. -/
structure C84 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 84)
  sc : SC m st (GR.blk st.data.dmem (gF m))
  rs : Rs m st
  inv : GInv GR st.data.dmem (gF m)
  dec : GR.dec st.data.dmem (gF m) = S.gnew (upG m)

/-- The `Mem`'s and the `GPow`'s blocks. -/
def mgBlk (d : DataMem) (m : MachineData) : List (BitVec 64 × Nat) := memBlocks d (mM m) ++ GR.blk d (gG m)

/-- **After `Mem::grow`** (118): the `GPow` at 640, the `Mem` at 272 with its cells to `max(main_frame, 2) - 1`. -/
structure C118 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 118)
  sc : SC m st (mgBlk GR st.data.dmem m)
  rs : Rs m st
  inv : GInv GR st.data.dmem (gG m)
  dec : GR.dec st.data.dmem (gG m) = S.gnew (upG m)
  mi : MemInv st.data.dmem (mM m)
  mem : memOf st.data.dmem (mM m) = mem0 (ctx m)
  r12 : reg st.data .r12 = mM m

/-- **After `put(0, pi[0])`** (123): the `Mem` `mw`. -/
structure C123 (k : Nat) (m : MachineData) (mw : MemW) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 123)
  sc : SC m st (mgBlk GR st.data.dmem m)
  rs : Rs m st
  inv : GInv GR st.data.dmem (gG m)
  dec : GR.dec st.data.dmem (gG m) = S.gnew (upG m)
  mi : MemInv st.data.dmem (mM m)
  mem : memOf st.data.dmem (mM m) = mw
  rax : reg st.data .rax = 0#64

/-- **After `put(1, pi[1])`** (131): the `Mem` the model's start. -/
structure C131 (k : Nat) (m : MachineData) (s0 : StW S.G) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 131)
  sc : SC m st (mgBlk GR st.data.dmem m)
  rs : Rs m st
  inv : GInv GR st.data.dmem (gG m)
  dec : GR.dec st.data.dmem (gG m) = s0.g
  mi : MemInv st.data.dmem (mM m)
  mem : memOf st.data.dmem (mM m) = s0.mem
  rax : reg st.data .rax = 0#64

/-- The blocks with `next`'s. -/
def aBlk (d : DataMem) (m : MachineData) : List (BitVec 64 × Nat) := mgBlk GR d m ++ [vblk d (aA m) 8]

/-- The structures built by 142: the `GPow`, the `Mem`, `next` (`vec![0; n]`). -/
structure Built (m : MachineData) (s0 : StW S.G) (d : DataMem) : Prop where
  inv : GInv GR d (gG m)
  dec : GR.dec d (gG m) = s0.g
  mi : MemInv d (mM m)
  mem : memOf d (mM m) = s0.mem
  next : VecAt d (aA m) 8
  nextLen : lenAt d (aA m) = nStreams m
  zero : ∀ i < nStreams m, word d (at' (ptrAt d (aA m)) (8 * i)) = 0#64
  glive : ∀ b ∈ GR.blk d (gG m), b.2 ≠ 0 → live d b.1 = some b.2

/-- **After `vec![0; n]`** (142): R15 the `Advice`, R12 `&Program`, EBP `main_frame`, R13 zero. -/
structure C142 (k : Nat) (m : MachineData) (s0 : StW S.G) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 142)
  sc : SC m st (aBlk GR st.data.dmem m)
  bt : Built GR m s0 st.data.dmem
  rbx : reg st.data .rbx = reg m .rcx
  r14 : reg st.data .r14 = wit m
  r15 : reg st.data .r15 = aA m
  r12 : reg st.data .r12 = progP m
  rbp : (reg st.data .rbp).toNat = mfOf m
  r13 : reg st.data .r13 = 0#64

/-- The `Advice`'s fields past `next`: `next_free` `main_frame`, the witness slice. -/
structure AdvF (m : MachineData) (d : DataMem) : Prop where
  nf : u32 d (at' (aA m) 40) = mfOf m
  w : word d (at' (aA m) 24) = wit m
  n : word d (at' (aA m) 32) = reg m .rcx

/-- The blocks with the hints table's at `tp`. -/
def tBlk (d : DataMem) (m : MachineData) (tp : BitVec 64) : List (BitVec 64 × Nat) :=
  aBlk GR d m ++ [(tp, 16 * nB m)]

/-- **After `__rust_alloc(16 B, 8)`** (153): RAX the hints table, RBX its size, R14 `B`, R12 `&Program`. -/
structure C153 (k : Nat) (m : MachineData) (s0 : StW S.G) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 153)
  sc : SC m st (tBlk GR st.data.dmem m (reg st.data .rax))
  bt : Built GR m s0 st.data.dmem
  af : AdvF m st.data.dmem
  nz : reg st.data .rax ≠ 0
  lv : live st.data.dmem (reg st.data .rax) = some (16 * nB m)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (16 * nB m)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (nB m)
  r12 : reg st.data .r12 = progP m
  r13 : reg st.data .r13 = 0#64

/-- The hints table at `tp`: every `pc`'s slice as the program's hints. -/
def TblOk (m : MachineData) (d : DataMem) (tp : BitVec 64) : Prop :=
  ∀ pc < nB m, hintList (word d (at' tp (16 * pc))) (word d (at' tp (16 * pc + 8))).toNat = (ctx m).hints pc

/-- **The table filled** (215, `_31`): RBP the table, R13 and R14 `B`, RSI `&Program`. -/
structure C215 (k : Nat) (m : MachineData) (s0 : StW S.G) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 215)
  sc : SC m st (tBlk GR st.data.dmem m (reg st.data .rbp))
  bt : Built GR m s0 st.data.dmem
  af : AdvF m st.data.dmem
  lv : live st.data.dmem (reg st.data .rbp) = some (16 * nB m)
  tbl : TblOk m st.data.dmem (reg st.data .rbp)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (nB m)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (nB m)
  rsi : reg st.data .rsi = progP m

/-- The blocks with the bytecode counts' at `bp`. -/
def bBlk (d : DataMem) (m : MachineData) (tp bp : BitVec 64) : List (BitVec 64 × Nat) :=
  tBlk GR d m tp ++ [(bp, 4 * nB m)]

/-- **After `__rust_alloc_zeroed(4 B, 4)`** (224): RAX the counts, RBX `B`, frame word 440 `B`. -/
structure C224 (k : Nat) (m : MachineData) (s0 : StW S.G) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 224)
  sc : SC m st (bBlk GR st.data.dmem m (reg st.data .rbp) (reg st.data .rax))
  bt : Built GR m s0 st.data.dmem
  af : AdvF m st.data.dmem
  lv : live st.data.dmem (reg st.data .rbp) = some (16 * nB m)
  tbl : TblOk m st.data.dmem (reg st.data .rbp)
  nz : reg st.data .rax ≠ 0
  blv : live st.data.dmem (reg st.data .rax) = some (4 * nB m)
  bz : ∀ i < nB m, u32 st.data.dmem (at' (reg st.data .rax) (4 * i)) = 0
  r13 : reg st.data .r13 = BitVec.ofNat 64 (nB m)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nB m)
  w440 : word st.data.dmem (at' (Fr m) 440) = BitVec.ofNat 64 (nB m)

/-! ## The steps -/

/-- **`malloc(8)`** (50 to 58). -/
def S58Ok (k : Nat) : Prop := ∀ m st, SetBP m → At50 k m st → Eventually stepX (C58 k m) st

/-- **The inline `GPow::new`, `get_or_insert`** (58 to 79). -/
def S79Ok (k : Nat) : Prop := ∀ m st, SetBP m → C58 k m st → Eventually stepX (C79 k m) st

/-- **`GPow::extend`** (79 to 84). -/
def S84Ok (k : Nat) : Prop := ∀ m st, SetBP m → 0 < nB m → C79 k m st → Eventually stepX (C84 GR k m) st

/-- **The move, the `Mem`, `Mem::grow`** (84 to 118). -/
def S118Ok (k : Nat) : Prop := ∀ m st, SetBP m → C84 GR k m st → Eventually stepX (C118 GR k m) st

/-- **`put(0, pi[0])`** (118 to 123). -/
def S123Ok (k : Nat) : Prop :=
  ∀ m mw st, SetBP m → (mem0 (ctx m)).putS 0 (piOf m).1 = .ok mw → C118 GR k m st →
    Eventually stepX (C123 GR k m mw) st

/-- **`put(1, pi[1])`** (123 to 131). -/
def S131Ok (k : Nat) : Prop :=
  ∀ m mw s0 st, SetBP m → mw.putS 1 (piOf m).2 = .ok s0.mem → s0.g = S.gnew (upG m) → C123 GR k m mw st →
    Eventually stepX (C131 GR k m s0) st

/-- **`vec![0; n]`** (131 to 142). -/
def S142Ok (k : Nat) : Prop :=
  ∀ m s0 st, SetBP m → C131 GR k m s0 st → Eventually stepX (C142 GR k m s0) st

/-- **The `Advice`'s fields, `__rust_alloc(16 B, 8)`** (142 to 153). -/
def S153Ok (k : Nat) : Prop :=
  ∀ m s0 st, SetBP m → 0 < nB m → C142 GR k m s0 st → Eventually stepX (C153 GR k m s0) st

/-- **The table's empty slices, the hints' slices** (153 to 215, two loops). -/
def S215Ok (k : Nat) : Prop :=
  ∀ m s0 st, SetBP m → C153 GR k m s0 st → Eventually stepX (C215 GR k m s0) st

/-- **`__rust_alloc_zeroed(4 B, 4)`** (215 to 224). -/
def S224Ok (k : Nat) : Prop :=
  ∀ m s0 st, SetBP m → C215 GR k m s0 st → Eventually stepX (C224 GR k m s0) st

/-- **The trace, the first head or (`B = 1`) the end** (224 to 261 or 1058). -/
def EndOk (k : Nat) : Prop :=
  ∀ m s0 st, SetBP m → initW S (ctx m) (piOf m) = .ok s0 → C224 GR k m s0 st →
    Eventually stepX (HeadOrDone GR k m s0) st

/-! ## The composition -/

/-- **The entry**, from the check and the steps. -/
theorem setupOk {k : Nat} (hc : ∀ m, EP m → Eventually stepX (At50 k m) ⟨m, Host.addrOf k⟩)
    (h58 : S58Ok k) (h79 : S79Ok k) (h84 : S84Ok GR k) (h118 : S118Ok GR k) (h123 : S123Ok GR k)
    (h131 : S131Ok GR k) (h142 : S142Ok GR k) (h153 : S153Ok GR k) (h215 : S215Ok GR k) (h224 : S224Ok GR k)
    (hend : EndOk GR k) : SetupOk (GR := GR) k SetBP := by
  intro m hbp s0 h0
  obtain ⟨-, hB, m1, e1, e2, eg, -⟩ := initW_ok h0
  exact Eventually.bind (hc m hbp.ep) fun st1 c1 =>
    Eventually.bind (h58 m st1 hbp c1) fun st2 c2 =>
    Eventually.bind (h79 m st2 hbp c2) fun st3 c3 =>
    Eventually.bind (h84 m st3 hbp hB c3) fun st4 c4 =>
    Eventually.bind (h118 m st4 hbp c4) fun st5 c5 =>
    Eventually.bind (h123 m m1 st5 hbp e1 c5) fun st6 c6 =>
    Eventually.bind (h131 m m1 s0 st6 hbp e2 eg c6) fun st7 c7 =>
    Eventually.bind (h142 m s0 st7 hbp c7) fun st8 c8 =>
    Eventually.bind (h153 m s0 st8 hbp hB c8) fun st9 c9 =>
    Eventually.bind (h215 m s0 st9 hbp c9) fun st10 c10 =>
    Eventually.bind (h224 m s0 st10 hbp c10) fun st11 c11 => hend m s0 st11 hbp h0 c11

end

end

end X86.Pilot.ExecScalarsSetup
