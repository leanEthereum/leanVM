module

public import X86.Pilot.FromElemF64
public import X86.Cfg.Tac2Kit

/-!
# `FillCtx::fill`'s pool task (`New_call_10`): the contract and the loops' cuts

The Rust (`fill` in `crates/stable_prover/lean_vm_core/src/tables.rs`, run by `parallel::chunks_mut(&mut tasks, 1, f)`):
task `t ∈ s..e` takes `tasks[t]`, the chunks (`&mut [F64]`, one per column) of rows `4096 t ..`, allocates
`staged = vec![F64::ZERO; 64 * width]`, and, a stage of 64 rows at a time, computes each row's values into `staged`
(`row` or the padding) and copies them to the columns; then frees `staged`.

`cv m r k` is the value of row `r`'s column `k` (the stage's body, from directive 86 back to 86 or on to 464), a
parameter of this file: the contract holds for any `cv` the body realizes (`StageOk`), `BP` the body's own
precondition. Three cuts: the task head (39, `At39`), the stage head (86, `At86`), the task's tail (464, `At464`).

Region 0 of every walk is the frame `G`, 392 bytes from 384 below the return address (RSP `G + 8` in the body, so
`n(%rsp)` is offset `n + 8`). Offsets: 8 `&self`, 16 the staged length, 24 the chunks, 32 their end, 48 `&padding`,
72 `16384 t + 256 j`, 80 the staged pointer, 112 `512 j`, 120 `&tasks`, 128 the tasks' count, 136 the chunk size,
144 `e`, 152 `4096 t`, 160 `&width`, 168 `t`, 176 the stage count, 184 to 240 the closure's other words, 312 the
staged vector, 336 the saves, 384 the return address.
-/

namespace X86.Pilot.NC10Model

open X86.Sym X86.Alloc X86.AllocModel

@[expose] public section

/-! ## The entry's values -/

def clo (m : MachineData) : BitVec 64 := reg m .rdi
/-- The closure's word at `o`. -/
def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (clo m + BitVec.ofNat 64 o)
def widthP (m : MachineData) : BitVec 64 := cw m 0
def tasksP (m : MachineData) : BitVec 64 := cw m 72
def tlenOf (m : MachineData) : Nat := (cw m 88).toNat
def sOf (m : MachineData) : Nat := (reg m .rsi).toNat
def eOf (m : MachineData) : Nat := (reg m .rdx).toNat
def widthOf (m : MachineData) : Nat := (word m.dmem (widthP m)).toNat
/-- Task `t`'s chunks: `Vec { cap, ptr, len }` at `tasks[t]`. -/
def tv (m : MachineData) (t : Nat) : BitVec 64 := tasksP m + BitVec.ofNat 64 (24 * t)
def chP (m : MachineData) (t : Nat) : BitVec 64 := word m.dmem (tv m t + BitVec.ofNat 64 8)
def nch (m : MachineData) (t : Nat) : Nat := (word m.dmem (tv m t + BitVec.ofNat 64 16)).toNat
/-- Column `k`'s chunk of task `t`: its pointer and length. -/
def colP (m : MachineData) (t k : Nat) : BitVec 64 := word m.dmem (chP m t + BitVec.ofNat 64 (16 * k))
def colN (m : MachineData) (t k : Nat) : Nat := (word m.dmem (chP m t + BitVec.ofNat 64 (16 * k + 8))).toNat
/-- Task `t`'s rows (column 0's length) and stages. -/
def lenOf (m : MachineData) (t : Nat) : Nat := colN m t 0
def nst (m : MachineData) (t : Nat) : Nat := (lenOf m t + 63) / 64

/-- The frame's base, and the callees' window below it. -/
def G (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 384

section
variable [AllocModel]

def WIN : Nat := stack + 512
def WB (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (WIN + 384)

/-! ## The contract -/

/-- Row `r`'s column `k`, from the machine at the entry. -/
abbrev Cv := MachineData → Nat → Nat → BitVec 64

/-- The bytes of task `t`'s columns. -/
def Col (m : MachineData) (t : Nat) (q : BitVec 64) : Prop :=
  ∃ k < nch m t, InRange (colP m t k) (8 * colN m t k) q

/-- In range `s..e`. -/
def InT (m : MachineData) (t : Nat) : Prop := sOf m ≤ t ∧ t < eOf m

/-- The precondition: the closure's targets readable; chunk size 1, `e` within the tasks; each task's chunks nonempty,
its columns data memory, none shorter than column 0; the frame and the callees' window below the return address data
memory; what is written (the frame, the columns, the registry) apart from what is read and from each other's tasks;
bounds for the arithmetic and `vec!`'s size. -/
structure Pre (m : MachineData) : Prop where
  sp : WIN + 384 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (WB m) (WIN + 392)
  fNw : NoWrap (WB m) (WIN + 392)
  df : m.df = false
  cMap : Mapped m.dmem (clo m) 96
  cNw : NoWrap (clo m) 96
  wMap : Mapped m.dmem (widthP m) 8
  wNw : NoWrap (widthP m) 8
  tMap : Mapped m.dmem (tasksP m) (24 * tlenOf m)
  tNw : NoWrap (tasksP m) (24 * tlenOf m)
  csz : cw m 80 = 1
  eLe : eOf m ≤ tlenOf m
  big : 16384 * (eOf m + 1) < 2 ^ 63
  wBig : 512 * widthOf m ≤ 9223372036854775800
  chMap : ∀ t, InT m t → Mapped m.dmem (chP m t) (16 * nch m t)
  chNw : ∀ t, InT m t → NoWrap (chP m t) (16 * nch m t)
  nchPos : ∀ t, InT m t → nch m t ≠ 0
  colMap : ∀ t, InT m t → ∀ k < nch m t, Mapped m.dmem (colP m t k) (8 * colN m t k)
  colNw : ∀ t, InT m t → ∀ k < nch m t, NoWrap (colP m t k) (8 * colN m t k)
  colLen : ∀ t, InT m t → ∀ k < nch m t, lenOf m t ≤ colN m t k
  fC : Apart (WB m) (WIN + 392) (clo m) 96
  fW : Apart (WB m) (WIN + 392) (widthP m) 8
  fT : Apart (WB m) (WIN + 392) (tasksP m) (24 * tlenOf m)
  fCh : ∀ t, InT m t → Apart (WB m) (WIN + 392) (chP m t) (16 * nch m t)
  fCol : ∀ t, InT m t → ∀ k < nch m t, Apart (WB m) (WIN + 392) (colP m t k) (8 * colN m t k)
  fR : Apart (WB m) (WIN + 392) base size
  rC : Apart base size (clo m) 96
  rW : Apart base size (widthP m) 8
  rT : Apart base size (tasksP m) (24 * tlenOf m)
  rCh : ∀ t, InT m t → Apart base size (chP m t) (16 * nch m t)
  rCol : ∀ t, InT m t → ∀ k < nch m t, Apart base size (colP m t k) (8 * colN m t k)
  colC : ∀ t, InT m t → ∀ k < nch m t, Apart (colP m t k) (8 * colN m t k) (clo m) 96
  colW : ∀ t, InT m t → ∀ k < nch m t, Apart (colP m t k) (8 * colN m t k) (widthP m) 8
  colT : ∀ t, InT m t → ∀ k < nch m t, Apart (colP m t k) (8 * colN m t k) (tasksP m) (24 * tlenOf m)
  colCh : ∀ t, InT m t → ∀ k < nch m t, ∀ t', InT m t' →
    Apart (colP m t k) (8 * colN m t k) (chP m t') (16 * nch m t')
  colX : ∀ t, InT m t → ∀ k < nch m t, ∀ t', InT m t' → t ≠ t' → ∀ k' < nch m t',
    Apart (colP m t k) (8 * colN m t k) (colP m t' k') (8 * colN m t' k')

/-- Task `t`'s rows before `r` written: column `k`'s row `i` is `cv m (4096 t + i) k`. -/
def DoneR (cv : Cv) (m : MachineData) (t r : Nat) (d : DataMem) : Prop :=
  ∀ k < nch m t, ∀ i < r, i < lenOf m t → word d (colP m t k + BitVec.ofNat 64 (8 * i)) = cv m (4096 * t + i) k

/-- What the tasks before `t` may change: the frame and window, the registry, bytes that were not data memory at the
entry, and their columns. -/
def XT (m : MachineData) (t : Nat) (q : BitVec 64) : Prop :=
  InRange (WB m) (WIN + 384) q ∨ InRange base size q ∨ m.dmem.get? q = none ∨ ∃ t', sOf m ≤ t' ∧ t' < t ∧ Col m t' q

/-- The postcondition: every task's rows written; every byte outside `XT` at `e` as it was; the callee-saved
registers kept. -/
def Post (cv : Cv) (m m' : MachineData) : Prop :=
  (∀ t, InT m t → DoneR cv m t (lenOf m t) m'.dmem) ∧ SameOutside m.dmem m'.dmem (XT m (eOf m)) ∧ Saved m m'

/-! ## The frame's words -/

/-- The saves (from 336: RBX, R12, R13, R14, R15, RBP) and the return address. -/
def wsX (m : MachineData) : List (Nat × BitVec 64) :=
  [(336, reg m .rbx), (344, reg m .r12), (352, reg m .r13), (360, reg m .r14), (368, reg m .r15),
    (376, reg m .rbp), (384, word m.dmem (rspOf m))]

/-- With the prologue's copies of the closure, `e` and `&width`. -/
def wsE (m : MachineData) : List (Nat × BitVec 64) :=
  wsX m ++ [(8, cw m 16), (48, cw m 64), (120, cw m 72), (128, cw m 88), (136, cw m 80), (144, reg m .rdx),
    (160, widthP m), (184, cw m 32), (192, cw m 40), (200, cw m 56), (208, cw m 24), (216, cw m 48), (240, cw m 8)]

/-- At task `t`'s head: `16384 t` too. -/
def wsT (m : MachineData) (t : Nat) : List (Nat × BitVec 64) := wsE m ++ [(72, BitVec.ofNat 64 (16384 * t))]

/-- In task `t`, `staged` at `(c, p, len)`: the vector, the chunks and their end, `4096 t`, `t`, the stage count. -/
def wsS (m : MachineData) (t : Nat) (c p : BitVec 64) : List (Nat × BitVec 64) :=
  wsT m t ++ [(312, c), (320, p), (328, BitVec.ofNat 64 (64 * widthOf m)), (24, chP m t),
    (32, chP m t + BitVec.ofNat 64 (16 * nch m t)), (152, BitVec.ofNat 64 (4096 * t)), (168, BitVec.ofNat 64 t),
    (176, BitVec.ofNat 64 (nst m t))]

/-- At stage `j`: the staged pointer and length, `16384 t + 256 j`, `512 j`. -/
def wsJ (m : MachineData) (t : Nat) (c p : BitVec 64) (j : Nat) : List (Nat × BitVec 64) :=
  wsS m t c p ++ [(88, p), (16, BitVec.ofNat 64 (64 * widthOf m)),
    (80, BitVec.ofNat 64 (16384 * t + 256 * j)), (112, BitVec.ofNat 64 (512 * j))]

/-- `staged`'s buffer: for a nonzero capacity `c`, a block of `8 c` bytes allocated since the entry, live. -/
structure Stg (m : MachineData) (d : DataMem) (c p : BitVec 64) : Prop where
  ge : 64 * widthOf m ≤ c.toNat
  lt : c.toNat * 8 < 2 ^ 63
  blk : c ≠ 0 → p ≠ 0 ∧ NoWrap p (8 * c.toNat) ∧ Mapped d p (8 * c.toNat) ∧ Apart p (8 * c.toNat) base size ∧
    (∀ i < 8 * c.toNat, m.dmem.get? (p + BitVec.ofNat 64 i) = none) ∧ live d p = some (8 * c.toNat)

/-! ## The cuts -/

section
variable [Host]

/-- **The task head** (directive 39) of task `t`: R12 `t`, R13 `&width`, RSP `G + 8`; the frame's words; the bytes
written (`XT` at `t`); the tasks before `t` done. -/
structure At39 (k : Nat) (cv : Cv) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 39)
  lo : sOf m ≤ t
  hi : t < eOf m
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  r12 : reg st.data .r12 = BitVec.ofNat 64 t
  r13 : reg st.data .r13 = widthP m
  cf : CallFrame m (G m) (wsT m t) st.data
  frame : SameOutside m.dmem st.data.dmem (XT m t)
  done : ∀ t', sOf m ≤ t' → t' < t → DoneR cv m t' (lenOf m t') st.data.dmem

/-- **The stage head** (directive 86), stage `j` of task `t`, `staged` at `(c, p)`: RAX `j`, R12 `t`, R13 `&width`,
RBP the chunks' end; the frame's words; the bytes written (`XT` at `t + 1`); task `t`'s first `64 j` rows. -/
structure At86 (k : Nat) (cv : Cv) (m : MachineData) (t j : Nat) (c p : BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 86)
  lo : sOf m ≤ t
  hi : t < eOf m
  jlt : j < nst m t
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  rax : reg st.data .rax = BitVec.ofNat 64 j
  r12 : reg st.data .r12 = BitVec.ofNat 64 t
  r13 : reg st.data .r13 = widthP m
  rbp : reg st.data .rbp = chP m t + BitVec.ofNat 64 (16 * nch m t)
  stg : Stg m st.data.dmem c p
  cf : CallFrame m (G m) (wsJ m t c p j) st.data
  frame : SameOutside m.dmem st.data.dmem (XT m (t + 1))
  done : ∀ t', sOf m ≤ t' → t' < t → DoneR cv m t' (lenOf m t') st.data.dmem
  cur : DoneR cv m t (64 * j) st.data.dmem

/-- **The task's tail** (directive 464), `staged` at `(c, p)`: R12 `t`; the frame's words; the tasks to `t` done. -/
structure At464 (k : Nat) (cv : Cv) (m : MachineData) (t : Nat) (c p : BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 464)
  lo : sOf m ≤ t
  hi : t < eOf m
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  r12 : reg st.data .r12 = BitVec.ofNat 64 t
  r13 : reg st.data .r13 = widthP m
  stg : Stg m st.data.dmem c p
  cf : CallFrame m (G m) (wsS m t c p) st.data
  frame : SameOutside m.dmem st.data.dmem (XT m (t + 1))
  done : ∀ t', sOf m ≤ t' → t' ≤ t → DoneR cv m t' (lenOf m t') st.data.dmem

/-- The return, with the postcondition. -/
def AtRet (cv : Cv) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post cv m st.data

/-- **One stage** (the hypothesis the task's proof takes): from stage `j`'s head, its rows computed into `staged`
and copied to the columns, to the next stage's head or, after the last, the task's tail. -/
def StageOk (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t j c p st, At86 k cv m t j c p st →
    Eventually (step1 Host.exe) (fun st' => At86 k cv m t (j + 1) c p st' ∨ At464 k cv m t c p st') st

/-- **One task**: from its head, its rows written, to the next task's head or the return. -/
def TaskOk (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t st, At39 k cv m t st →
    Eventually (step1 Host.exe) (fun st' => At39 k cv m (t + 1) st' ∨ AtRet cv m st') st

end

end

end

end X86.Pilot.NC10Model
