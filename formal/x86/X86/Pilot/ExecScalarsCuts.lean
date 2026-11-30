module

public import X86.Pilot.ExecScalarsDec
public import X86.Spec.CallFrame
public import X86.Pilot.MemCell
public import X86.Pilot.F128Inv
public import X86.Pilot.GPow
public import X86.Tables
public import X86.Pilot.KeccakF

/-!
# `cpu::execute::execute_scalars`: the cuts and the steps

`execute_scalars(program, witness, public_input)` (RDI the result's slot, RSI `&Program`, RDX and RCX the witness
slice, R8 `&[F128; 2]`) pushes six registers and takes a 1688-byte frame (`Fr m`, RSP at every cut, the pushes and
the return address at 1688 to 1744). Frame words: 0 the hints table's pointer (`Vec<&[RHint]>`, 16 bytes a `pc`),
24 `&Program`, 32 the result's slot, 40 `B - 1` (`u32`), 440 the table's capacity, 496 `B`; the step saves `pc` at
424, `steps` at 504, `pc + 1` (`u32`) at 60, the bytecode read (`u32`) at 48, and builds the row at 512. The
structures: `Mem` at 272, `GPow` at 640, `Trace` at 736, `Advice` at 912 (`ExecScalarsDec`).

The cuts of a turn, by directive: the loop head `Head` (261, `.LExecute_execute_scalars_37`: RDX `pc`, R14 `fp`,
R12 `steps`, RBP and R13 the table's pointer and length), a hint's call `HintAt` (279, `_42`: R15 the `RHint`, R12
the bytes of hints left, RBX `pc`), the hints done `At44` (291, `_44`), an opcode's arm `ArmAt` (`armDir`, after
`grow_to`, the bytecode count and the jump through `.LJTI171_0`: RAX the `u32` at 4, R12 the word at 8, frame word 8
its high half, RCX the word at 16, RSI, RDI, R8 the `u32`s at 24, 28, 32, R13 byte 1 (the `DerefMode`, `OutCells`),
R15's and RDX's low bytes bytes 2 and 3, R11 the bytecode read, R10's low byte the tag; the row's counts zero), the
row `RowAt` (869, `_131`: RBX the table, RAX and R15 the row's last count and end, EBP the next `fp`, frame word 60
the next `pc`), and the end `DoneAt` (1058, `_168`: RBX `B`). Every cut holds `Body`: the frame, the caller's words,
the entry's data memory outside the stack window unchanged, the representation (`Rep`), the constant frame words and
the hints table as `ctx m`'s hints.

The steps left as hypotheses, one per piece of the binary: `HeadOk` (the two checks at 261), `HintOk` (one
`apply_hint` call, through `ApplyHint.dispatch` and the arms' contracts), `FetchOk` (`grow_to`, the fetch, the
jump), one per opcode (`XorOk`, `MulOk`, `SetOk`, `DerefOk`, `JumpOk`, `KeccakOk`), `RowOk` (the row appended, the
back edge), `SetupOk` (the entry to the first head) and `FinOk` (the `Execution` built and the frees).
`ExecScalarsLoop` composes them. The contract is for a run that succeeds (`runW = .ok sF`), as its callers need:
each step's model is then `.ok`, which rules out the binary's fault paths.
-/

namespace X86.Pilot.ExecScalarsCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec

@[expose] public section

variable [AllocModel]

/-- The stack the callees may use below the frame besides the allocator's `stack`: at least each callee's own
`Stk` requirement plus its return address. -/
def cStk : Nat := 4096

/-- The frame: RSP at every cut. -/
def Fr (m : MachineData) : BitVec 64 := R 1736 m
/-- The stack window: the callees' stacks, the frame, the return address. -/
def Wn (m : MachineData) : BitVec 64 := W (1736 + cStk) m
def nWn : Nat := stack + cStk + 1744

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(1688, reg m .rbx), (1696, reg m .r12), (1704, reg m .r13), (1712, reg m .r14), (1720, reg m .r15),
    (1728, reg m .rbp), (1736, word m.dmem (rspOf m))]

/-- The arguments: the result's slot, `&Program`, the witness slice, `&public_input`. -/
def outP (m : MachineData) : BitVec 64 := reg m .rdi
def progP (m : MachineData) : BitVec 64 := reg m .rsi
def nStreams (m : MachineData) : Nat := (reg m .rcx).toNat
def piP (m : MachineData) : BitVec 64 := reg m .r8

/-- The program as the loop reads it. -/
def ctx (m : MachineData) : Ctx := ctxOf m.dmem (progP m)

/-- The public input. -/
def piOf (m : MachineData) : W2 × W2 :=
  ((word m.dmem (piP m), word m.dmem (at' (piP m) 8)), (word m.dmem (at' (piP m) 16), word m.dmem (at' (piP m) 24)))

/-- Instruction `pc`'s record. -/
def opA (m : MachineData) (pc : Nat) : BitVec 64 := at' (word m.dmem (at' (progP m) 8)) (40 * pc)

/-- An opcode's arm, by directive. -/
def armDir : OpW → Nat
  | .xor .. | .mul .. => 337
  | .set .. => 517
  | .deref .. => 441
  | .jump .. => 658
  | .keccak _ => 540

/-- The model's bounds the registers need. -/
structure OkW {G : Type} (s : StW G) : Prop where
  pc : s.pc < 2 ^ 32
  fp : s.fp < 2 ^ 32
  steps : s.steps ≤ maxSteps
  bc : ∀ i, s.tr.bc i ≤ s.steps
  fpc : s.fp < maxCells
  rl : ∀ t, (s.tr.rows t).length ≤ 29 * s.steps

/-- The program's bytes the fetch reads, data memory at the entry outside the stack window and the registry: the
`prog` vector's header (`P` to `P + 24`) and each instruction's record, its tag below 6; `B + 2 < 2^30` (`GPow::new`
asserts it); a `KECCAK`'s `OutCells` and flags valid (the enum's three values, the booleans). -/
structure ProgOk (m : MachineData) : Prop where
  hMap : Mapped m.dmem (progP m) 24
  hNw : NoWrap (progP m) 24
  hW : Apart (progP m) 24 (Wn m) nWn
  hG : Apart (progP m) 24 base size
  recs : ∀ pc < (ctx m).nops, Mapped m.dmem (opA m pc) 40 ∧ NoWrap (opA m pc) 40 ∧ Apart (opA m pc) 40 (Wn m) nWn ∧
    Apart (opA m pc) 40 base size ∧ Apart (opA m pc) 40 (progP m) 24
  tag : ∀ pc < (ctx m).nops, (wordN m.dmem (opA m pc) 1).toNat < 6
  small : (ctx m).nops + 2 < 2 ^ 30
  kb : ∀ pc < (ctx m).nops, (wordN m.dmem (opA m pc) 1).toNat = 5 → (wordN m.dmem (at' (opA m pc) 1) 1).toNat < 3 ∧
    (wordN m.dmem (at' (opA m pc) 2) 1).toNat < 2 ∧ (wordN m.dmem (at' (opA m pc) 3) 1).toNat < 2

section
variable {S : Sem} (GR : GRep S)

/-- The decoded structures at `d` are `(x, tr)`. -/
def DecAt (m : MachineData) (d : DataMem) (x : MemW × S.G × AdvW) (tr : TrW) : Prop :=
  memOf d (at' (Fr m) 272) = x.1 ∧ GR.dec d (at' (Fr m) 640) = x.2.1 ∧ advOf d (at' (Fr m) 912) = x.2.2 ∧
    trOf d (at' (Fr m) 736) = tr

/-- **What every cut holds.** -/
structure Body (m : MachineData) (st : MachineState) : Prop where
  stk : Stk (1736 + cStk) m
  rsp : rspOf st.data = Fr m
  cf : CallFrame m (Fr m) (ws m) st.data
  keep : ∀ q, ¬InRange (Wn m) nWn q → ¬InRange base size q → (m.dmem.get? q).isSome →
    st.data.dmem.get? q = m.dmem.get? q
  rep : Rep GR m (Wn m) nWn st.data.dmem (Fr m) (ctx m).nops (nStreams m)
  pos : 0 < (ctx m).nops
  hlen : ∀ pc < (ctx m).nops, ((ctx m).hints pc).length < 2 ^ 58
  w24 : word st.data.dmem (at' (Fr m) 24) = progP m
  w32 : word st.data.dmem (at' (Fr m) 32) = outP m
  w40 : u32 st.data.dmem (at' (Fr m) 40) = (ctx m).nops - 1
  w496 : word st.data.dmem (at' (Fr m) 496) = BitVec.ofNat 64 (ctx m).nops
  prog : ProgOk m
  tbl : ∀ pc < (ctx m).nops,
    hintList (word st.data.dmem (at' (word st.data.dmem (Fr m)) (16 * pc)))
      (word st.data.dmem (at' (word st.data.dmem (Fr m)) (16 * pc + 8))).toNat = (ctx m).hints pc
  al : (rspOf m).toNat % 16 = 8

/-- **What the end's cuts hold**: `Body` with the hints table at `tp` (RBP at the end), its frame word 0 and `B` at
496 not read (`B = 1` leaves the loop before storing them). -/
structure EBody (m : MachineData) (st : MachineState) (tp : BitVec 64) : Prop where
  stk : Stk (1736 + cStk) m
  rsp : rspOf st.data = Fr m
  cf : CallFrame m (Fr m) (ws m) st.data
  keep : ∀ q, ¬InRange (Wn m) nWn q → ¬InRange base size q → (m.dmem.get? q).isSome →
    st.data.dmem.get? q = m.dmem.get? q
  rep : RepT GR m (Wn m) nWn st.data.dmem (Fr m) tp (ctx m).nops (nStreams m)
  pos : 0 < (ctx m).nops
  w24 : word st.data.dmem (at' (Fr m) 24) = progP m
  w32 : word st.data.dmem (at' (Fr m) 32) = outP m
  w40 : u32 st.data.dmem (at' (Fr m) 40) = (ctx m).nops - 1
  prog : ProgOk m
  al : (rspOf m).toNat % 16 = 8

theorem Body.toE {S : Sem} {GR : GRep S} {m : MachineData} {st : MachineState} (h : Body GR m st) :
    EBody GR m st (word st.data.dmem (Fr m)) :=
  ⟨h.stk, h.rsp, h.cf, h.keep, h.rep.toT, h.pos, h.w24, h.w32, h.w40, h.prog, h.al⟩

variable [XHost]

/-- `.LJTI171_0`, the arms by the instruction's tag. -/
def jtL : Label := ".LJTI171_0"
def jtT : BitVec 64 := (Labels.label jtL).toBitVec

/-- The arm of tag `t`. -/
def armLab : Nat → Label
  | 0 => ".LExecute_execute_scalars_49" | 1 => ".LExecute_execute_scalars_49" | 2 => ".LExecute_execute_scalars_71"
  | 3 => ".LExecute_execute_scalars_60" | 4 => ".LExecute_execute_scalars_96" | _ => ".LExecute_execute_scalars_74"

/-- `OutCells::cells` by the enum's byte (`.Lswitch.table` of `execute_scalars`). -/
def swT : BitVec 64 :=
  (Labels.label ".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu7execute15execute_scalars").toBitVec
def swBytes : List UInt8 := [1, 2, 13]

/-- `KECCAK_CELLS`: cell `c`'s operand (8 bytes) and step (4 bytes) at `16 c`. -/
def kcT : BitVec 64 := (Labels.label ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.34").toBitVec
def kcBytes : List UInt8 :=
  (List.range 26).flatMap fun c => KeccakF.leBytes 8 (KOp.cellOp c).1 ++ KeccakF.leBytes 8 (KOp.cellOp c).2

/-- `field::mul`'s table `G_SPILL` (`FieldMul.tableAddr`). -/
def mulT : BitVec 64 := (Labels.label ".LCPI301_0").toBitVec

/-- `G_SPILL`'s value, `G1` then `G0`. -/
def gSpillW : BitVec 128 := BitVec.ofNat 64 14112292170975327407 ++ BitVec.ofNat 64 7815787534036572928

/-- The read-only data the loop reads: the jump table, its six words the arms, data memory at the entry outside the
window and the registry, apart from the program's bytes the fetch reads; `field::mul`'s table, `G_SPILL`, data memory
at the entry outside the window and the registry, 16-byte aligned; `Cell::UNWRITTEN` (`Mem::cell` past the pages),
24 zero bytes below `2 ^ 32`; `F128::inv`'s tables (`G_SPILL`, `F64::inv`'s `STEPS`); `g_pow`'s (`G_LOW`, `G_HIGH`,
its bit masks); `KECCAK`'s: `CELL_LANES` (`lanes_of_cells`' and `cells_of_state`'s), `OutCells::cells`,
`KECCAK_CELLS`, Keccak-f's round constants. -/
structure JtOk (m : MachineData) : Prop where
  jt : ∀ t < 6, word m.dmem (jtT + BitVec.ofNat 64 (8 * t)) = (Labels.label (armLab t)).toBitVec
  map : Mapped m.dmem jtT 48
  nw : NoWrap jtT 48
  w : Apart jtT 48 (Wn m) nWn
  g : Apart jtT 48 base size
  hdr : Apart jtT 48 (progP m) 24
  recs : ∀ pc < (ctx m).nops, Apart jtT 48 (opA m pc) 40
  mul : Mapped m.dmem mulT 16
  mulNw : NoWrap mulT 16
  mulAl : mulT.toNat % 16 = 0
  mulW : Apart mulT 16 (Wn m) nWn
  mulG : Apart mulT 16 base size
  mulB : word128 m.dmem mulT = gSpillW
  lab : BytesAt m.dmem MemCell.lab (List.replicate 24 0)
  lab32 : MemCell.lab.toNat + 24 ≤ 2 ^ 32
  labW : Apart MemCell.lab 24 (Wn m) nWn
  labG : Apart MemCell.lab 24 base size
  gAt : BytesAt m.dmem F128Inv.G F128Inv.gBytes
  gNw : NoWrap F128Inv.G 16
  gAl : F128Inv.G.toNat % 16 = 0
  gW : Apart F128Inv.G 16 (Wn m) nWn
  gG : Apart F128Inv.G 16 base size
  tAt : BytesAt m.dmem F64Inv.T F64Inv.stepBytes
  tNw : NoWrap F64Inv.T 128
  tW : Apart F64Inv.T 128 (Wn m) nWn
  tG : Apart F64Inv.T 128 base size
  pLo : BytesAt m.dmem GPow.loT X86.Tables.gLow.data.toList
  pHi : BytesAt m.dmem GPow.hiT X86.Tables.gHigh.data.toList
  pM : BytesAt m.dmem GPow.mT GPow.mBytes
  pLoNw : NoWrap GPow.loT 524288
  pHiNw : NoWrap GPow.hiT 524288
  pMNw : NoWrap GPow.mT 8
  pLoW : Apart GPow.loT 524288 (Wn m) nWn
  pHiW : Apart GPow.hiT 524288 (Wn m) nWn
  pMW : Apart GPow.mT 8 (Wn m) nWn
  pLoG : Apart GPow.loT 524288 base size
  pHiG : Apart GPow.hiT 524288 base size
  pMG : Apart GPow.mT 8 base size
  pLH : Apart GPow.loT 524288 GPow.hiT 524288
  lcAt : BytesAt m.dmem LanesOfCells.lab LanesOfCells.cellBytes
  lcNw : NoWrap LanesOfCells.lab 832
  lcW : Apart LanesOfCells.lab 832 (Wn m) nWn
  lcG : Apart LanesOfCells.lab 832 base size
  swAt : BytesAt m.dmem swT swBytes
  swNw : NoWrap swT 3
  swW : Apart swT 3 (Wn m) nWn
  swG : Apart swT 3 base size
  kcAt : BytesAt m.dmem kcT kcBytes
  kcNw : NoWrap kcT 416
  kcW : Apart kcT 416 (Wn m) nWn
  kcG : Apart kcT 416 base size
  swKc : Apart swT 3 kcT 416
  rcAt : BytesAt m.dmem (KeccakF.tbl KeccakF.rcL) KeccakF.rcBytes
  rcNw : NoWrap (KeccakF.tbl KeccakF.rcL) 192
  rcW : Apart (KeccakF.tbl KeccakF.rcL) 192 (Wn m) nWn
  rcG : Apart (KeccakF.tbl KeccakF.rcL) 192 base size

/-- **The loop head** (261) at state `s`, which does not halt. -/
structure Head (k : Nat) (m : MachineData) (s : StW S.G) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 261)
  bd : Body GR m st
  rdx : reg st.data .rdx = BitVec.ofNat 64 s.pc
  r14 : reg st.data .r14 = BitVec.ofNat 64 s.fp
  r12 : reg st.data .r12 = BitVec.ofNat 64 s.steps
  rbp : reg st.data .rbp = word st.data.dmem (Fr m)
  r13 : reg st.data .r13 = word st.data.dmem (at' (Fr m) 496)
  dec : DecAt GR m st.data.dmem (s.mem, s.g, s.adv) s.tr
  ok : OkW s
  nh : ¬halts S (ctx m) s

/-- The words a turn saves at 261: `pc` at 424, `steps` at 504. -/
def Saved2 (m : MachineData) (s : StW S.G) (d : DataMem) : Prop :=
  word d (at' (Fr m) 424) = BitVec.ofNat 64 s.pc ∧ word d (at' (Fr m) 504) = BitVec.ofNat 64 s.steps

/-- **Hint `i`'s call** (279) in the turn from `s`, the structures at `x` after the hints before it. -/
structure HintAt (k : Nat) (m : MachineData) (s : StW S.G) (i : Nat) (x : MemW × S.G × AdvW) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 279)
  bd : Body GR m st
  lt : i < ((ctx m).hints s.pc).length
  r15 : reg st.data .r15 = ((ctx m).hints s.pc).getD i 0
  r12 : reg st.data .r12 = BitVec.ofNat 64 (40 * (((ctx m).hints s.pc).length - i))
  rbx : reg st.data .rbx = BitVec.ofNat 64 s.pc
  r14 : reg st.data .r14 = BitVec.ofNat 64 s.fp
  sv : Saved2 m s st.data.dmem
  dec : DecAt GR m st.data.dmem x s.tr
  ok : OkW s

/-- **The hints done** (291) in the turn from `s`, the structures at `x`. -/
structure At44 (k : Nat) (m : MachineData) (s : StW S.G) (x : MemW × S.G × AdvW) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 291)
  bd : Body GR m st
  rbx : reg st.data .rbx = BitVec.ofNat 64 s.pc
  r14 : reg st.data .r14 = BitVec.ofNat 64 s.fp
  sv : Saved2 m s st.data.dmem
  dec : DecAt GR m st.data.dmem x s.tr
  ok : OkW s

/-- The state the step runs on: the hints' structures `x`, the `GPow` grown to `max(pc + 2, fp)`. -/
def preStep (s : StW S.G) (x : MemW × S.G × AdvW) : StW S.G :=
  { s with mem := x.1, g := S.grow x.2.1 (max (s.pc + 2) s.fp), adv := x.2.2 }

/-- The trace once instruction `pc` is counted. -/
def trCounted (s : StW S.G) : TrW := { s.tr with bc := upd s.tr.bc s.pc (s.tr.bc s.pc + 1) }

/-- **An opcode's arm** (`armDir`) on state `s` (`preStep`'s), its record's fields in registers. -/
structure ArmAt (k : Nat) (m : MachineData) (s : StW S.G) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + armDir ((ctx m).op s.pc))
  bd : Body GR m st
  lt : s.pc < (ctx m).nops
  rax : reg st.data .rax = BitVec.ofNat 64 (u32 m.dmem (at' (opA m s.pc) 4))
  r12 : reg st.data .r12 = word m.dmem (at' (opA m s.pc) 8)
  w8 : word st.data.dmem (at' (Fr m) 8) = word m.dmem (at' (opA m s.pc) 8) >>> 32
  rcx : reg st.data .rcx = word m.dmem (at' (opA m s.pc) 16)
  r13 : reg st.data .r13 = wordN m.dmem (at' (opA m s.pc) 1) 1
  r11 : reg st.data .r11 = BitVec.ofNat 64 (s.tr.bc s.pc)
  bc32 : s.tr.bc s.pc < 2 ^ 32
  rbx : reg st.data .rbx = BitVec.ofNat 64 s.pc
  rbp : reg st.data .rbp = BitVec.ofNat 64 s.fp
  r14 : reg st.data .r14 = BitVec.ofNat 64 s.fp
  w60 : u32 st.data.dmem (at' (Fr m) 60) = s.pc + 1
  sv : Saved2 m s st.data.dmem
  dec : DecAt GR m st.data.dmem (s.mem, s.g, s.adv) (trCounted s)
  ok : OkW s
  r10 : low .W8 (reg st.data .r10) = low .W8 (BitVec.ofNat 64 (wordN m.dmem (opA m s.pc) 1).toNat)
  jt : JtOk m
  rsi : reg st.data .rsi = BitVec.ofNat 64 (u32 m.dmem (at' (opA m s.pc) 24))
  rdi : reg st.data .rdi = BitVec.ofNat 64 (u32 m.dmem (at' (opA m s.pc) 28))
  r8 : reg st.data .r8 = BitVec.ofNat 64 (u32 m.dmem (at' (opA m s.pc) 32))
  r15 : low .W8 (reg st.data .r15) = low .W8 (wordN m.dmem (at' (opA m s.pc) 2) 1)
  dl : low .W8 (reg st.data .rdx) = low .W8 (wordN m.dmem (at' (opA m s.pc) 3) 1)
  z : ∀ i < 29, u32 st.data.dmem (at' (Fr m) (512 + 4 * i)) = 0

/-- Table `t`'s access counts a row: `SET` one, `KECCAK` 26, the others three. -/
def rowW (t : Nat) : Nat := if t = 2 then 1 else if t = 5 then 26 else 3

/-- **The row** (869) of the step on `s`, its arm's result `r`: table, counts, memory, `GPow`, next `(pc, fp)`. -/
structure RowAt (k : Nat) (m : MachineData) (s : StW S.G) (r : ArmR S) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 869)
  bd : Body GR m st
  rbx : reg st.data .rbx = BitVec.ofNat 64 r.1
  rax : reg st.data .rax = at' (Fr m) (512 + 4 * r.2.1.length)
  r15 : reg st.data .r15 = at' (Fr m) (524 + 4 * r.2.1.length)
  rbp : reg st.data .rbp = BitVec.ofNat 64 r.2.2.2.2.2
  r14 : reg st.data .r14 = BitVec.ofNat 64 s.fp
  w60 : u32 st.data.dmem (at' (Fr m) 60) = r.2.2.2.2.1
  w48 : word st.data.dmem (at' (Fr m) 48) = BitVec.ofNat 64 (s.tr.bc s.pc)
  row : ∀ i < r.2.1.length, u32 st.data.dmem (at' (Fr m) (520 + 4 * i)) = r.2.1.getD i 0
  sv : Saved2 m s st.data.dmem
  dec : DecAt GR m st.data.dmem (r.2.2.1, r.2.2.2.1, s.adv) (trCounted s)
  ok : OkW s
  nxt : r.2.2.2.2.1 < 2 ^ 32 ∧ r.2.2.2.2.2 < 2 ^ 32
  fpc : r.2.2.2.2.2 < maxCells
  wid : r.1 < 6 ∧ r.2.1.length = rowW r.1

/-- The state after the step on `s` with the arm's result `r` (`stepW`'s), one more step counted. -/
def afterRow (s : StW S.G) (r : ArmR S) : StW S.G :=
  let (t, cs, m, g, pc', fp') := r
  ⟨m, g, s.adv, ⟨upd s.tr.rows t (s.tr.rows t ++ ([s.pc, s.fp] ++ cs ++ [s.tr.bc s.pc])), (trCounted s).bc⟩,
    pc', fp', s.steps + 1⟩

/-- **The end** (1058): the loop left at `s`, RBP the hints table's pointer (`EBody`'s). -/
structure DoneAt (k : Nat) (m : MachineData) (s : StW S.G) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1058)
  bd : EBody GR m st (reg st.data .rbp)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (ctx m).nops
  r12 : reg st.data .r12 = BitVec.ofNat 64 s.steps
  dec : DecAt GR m st.data.dmem (s.mem, s.g, s.adv) s.tr
  ok : OkW s

/-- The head, or the end if `s` halts. -/
def HeadOrDone (k : Nat) (m : MachineData) (s : StW S.G) (st : MachineState) : Prop :=
  (halts S (ctx m) s ∧ DoneAt GR k m s st) ∨ Head GR k m s st

/-! ## The steps -/

/-- **The checks at the head**: past `pc ≤ B - 1` and `steps < MAX_STEPS`, to the first hint's call or, with none, to
the hints done. -/
def HeadOk (k : Nat) : Prop :=
  ∀ m s st, Head GR k m s st → ¬(ctx m).nops - 1 < s.pc → s.steps < maxSteps →
    Eventually stepX (fun st' => (((ctx m).hints s.pc) ≠ [] ∧ HintAt GR k m s 0 (s.mem, s.g, s.adv) st') ∨
      (((ctx m).hints s.pc) = [] ∧ At44 GR k m s (s.mem, s.g, s.adv) st')) st

/-- **One hint** (`apply_hint` on hint `i`, the loop's increment): to the next hint's call or the hints done. -/
def HintOk (k : Nat) : Prop :=
  ∀ m s i x x' st, HintAt GR k m s i x st →
    S.hint (((ctx m).hints s.pc).getD i 0) s.fp x.1 x.2.1 x.2.2 = .ok x' →
    Eventually stepX (fun st' => (i + 1 < ((ctx m).hints s.pc).length ∧ HintAt GR k m s (i + 1) x' st') ∨
      (i + 1 = ((ctx m).hints s.pc).length ∧ At44 GR k m s x' st')) st

/-- **The fetch**: `grow_to(max(pc + 2, fp))`, the bytecode count, the record's fields, the jump to the arm. -/
def FetchOk (k : Nat) : Prop :=
  ∀ m s x st, JtOk m → At44 GR k m s x st → s.pc < (ctx m).nops → Eventually stepX (ArmAt GR k m (preStep s x)) st

/-- An opcode's step: from its arm, under the model's result, to the row. -/
def OpStepOk (k : Nat) (isOp : OpW → Prop) : Prop :=
  ∀ m s r st, isOp ((ctx m).op s.pc) → ArmAt GR k m s st →
    opStep S (ctx m) s.pc s.fp s.mem s.g ((ctx m).op s.pc) = .ok r → Eventually stepX (RowAt GR k m s r) st

def XorOk (k : Nat) : Prop := OpStepOk GR k fun o => ∃ a b c, o = .xor a b c
def MulOk (k : Nat) : Prop := OpStepOk GR k fun o => ∃ a b c, o = .mul a b c
def SetOk (k : Nat) : Prop := OpStepOk GR k fun o => ∃ a v, o = .set a v
def DerefOk (k : Nat) : Prop := OpStepOk GR k fun o => ∃ a b c md, o = .deref a b c md
def JumpOk (k : Nat) : Prop := OpStepOk GR k fun o => ∃ a b c, o = .jump a b c
def KeccakOk (k : Nat) : Prop := OpStepOk GR k fun o => ∃ ra, o = .keccak ra

/-- **The row and the back edge**: the row appended to its table, then the head or the end. -/
def RowOk (k : Nat) : Prop :=
  ∀ m s r st, RowAt GR k m s r st → s.steps < maxSteps → Eventually stepX (HeadOrDone GR k m (afterRow s r)) st

end

end

end X86.Pilot.ExecScalarsCuts
