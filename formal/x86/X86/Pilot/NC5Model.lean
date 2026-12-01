module

public import X86.Pilot.NC5Walks
public import X86.Pilot.Memcpy
public import X86.Pilot.Transpose64
public import X86.Spec.CallStep
public import X86.Cfg.Tac

/-!
# `keccak_gkr::open::slices`' pool task: the model and the contract

`slices` (`crates/stable_prover/keccak_gkr/src/open.rs`) hands `parallel::chunks_mut` a closure over the output, in
chunks of `16 * 64` values; the task runs chunks (slots) `s..e` (RSI, RDX). The closure at RDI holds the committed
words (0) and their count (8), `&n` (16), `&folds` (24), the output (32), the chunk length (40) and the output's length
(48). For slot `j`, fold chunk `c` and instance `i`, the task gathers the 64 words `words[16 (64 c + t) + i]` of the
slot's words (`committed[j n..][..n]`, zero past them), transposes them as bits (`transpose64`), and adds to output
value `1024 j + 64 i + z` the fold of row `z` by fold `c` (`fold_row`: one table lookup per byte of the row, the eight
tables of 256 entries each). Its precondition fixes what `slices` gives it: the chunk length `1024`, an output of whole
chunks, folds of at least eight tables.
-/

namespace X86.Pilot.NC5Model

open X86.Sym X86.Code.F.New_call_a0181791 X86.Pilot.NC5Walks X86.Pilot.Transpose64

@[expose] public section

/-! ## The model -/

def clOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
/-- Closure word `o`. -/
def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 o)
/-- `n`, the words per slot. -/
def nN (m : MachineData) : Nat := (word m.dmem (cw m 16)).toNat
/-- The folds' `Vec`: its buffer, its length; fold `c`'s tables and their count. -/
def fA (m : MachineData) : BitVec 64 := word m.dmem (cw m 24 + BitVec.ofNat 64 8)
def fN (m : MachineData) : Nat := (word m.dmem (cw m 24 + BitVec.ofNat 64 16)).toNat
def fS (m : MachineData) (c : Nat) : BitVec 64 := fA m + BitVec.ofNat 64 (24 * c)
def tA (m : MachineData) (c : Nat) : BitVec 64 := word m.dmem (fS m c + BitVec.ofNat 64 8)
def tN (m : MachineData) (c : Nat) : Nat := (word m.dmem (fS m c + BitVec.ofNat 64 16)).toNat
/-- Slot `j`'s words and output. -/
def wP (m : MachineData) (j : Nat) : BitVec 64 := cw m 0 + BitVec.ofNat 64 (8 * (j * nN m))
def oS (m : MachineData) (j : Nat) : BitVec 64 := cw m 32 + BitVec.ofNat 64 (16384 * j)

/-- Word `t` gathered for slot `j`, fold chunk `c`, instance `i`: `words[16 (64 c + t) + i]`, zero past `n`. -/
def gw (m : MachineData) (j c i t : Nat) : BitVec 64 :=
  if 16 * (64 * c + t) + i < nN m then word m.dmem (wP m j + BitVec.ofNat 64 (8 * (16 * (64 * c + t) + i))) else 0
/-- Row `z` of the gathered words transposed. -/
def trW (m : MachineData) (j c i z : Nat) : BitVec 64 :=
  (trans bvOps ((List.range 64).map (gw m j c i))).getD z 0
/-- Byte `k` of a row. -/
def bN (x : BitVec 64) (k : Nat) : Nat := x.toNat / 2 ^ (8 * k) % 256
/-- Limb `h` (0 or 8) of entry `b` of fold `c`'s table `k`. -/
def lk (m : MachineData) (c k b h : Nat) : BitVec 64 := word m.dmem (tA m c + BitVec.ofNat 64 (4096 * k + 16 * b + h))
/-- `fold_row`'s limb `h` of a row: its eight bytes' entries summed. -/
def foldH (m : MachineData) (c : Nat) (x : BitVec 64) (h : Nat) : BitVec 64 :=
  (List.range 8).foldl (fun a k => a ^^^ lk m c k (bN x k) h) 0
/-- Limb `h` of output value `(j, i, z)` after `c` fold chunks. -/
def acc (m : MachineData) (j i z h : Nat) : Nat → BitVec 64
  | 0 => word m.dmem (oS m j + BitVec.ofNat 64 (1024 * i + 16 * z + h))
  | c + 1 => acc m j i z h c ^^^ foldH m c (trW m j c i z) h

/-! ## The stack -/

/-- The frame (region 0 of the walks), the stack the task and its callees use. -/
def Fb (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 1248
def T (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 1344

/-- The folds' end, the output's chunk length in bytes. -/
def fEnd (m : MachineData) : BitVec 64 := fA m + BitVec.ofNat 64 (24 * fN m)

/-- The saves and the return address; with the closure's words and `e`, what every point after the entry keeps. -/
def wsX (m : MachineData) : List (Nat × BitVec 64) :=
  [(1200, m.regs.get64 .rbx), (1208, m.regs.get64 .r12), (1216, m.regs.get64 .r13), (1224, m.regs.get64 .r14),
    (1232, m.regs.get64 .r15), (1240, m.regs.get64 .rbp), (1248, word m.dmem (rspOf m))]
def wsK (m : MachineData) : List (Nat × BitVec 64) :=
  (16, cw m 24) :: (32, cw m 32) :: (40, cw m 8) :: (48, cw m 48) :: (56, cw m 40) :: (64, m.regs.get64 .rdx) :: wsX m
/-- At slot `j`: its words; inside it: `j`, the folds' end, its output and the output's end; inside fold chunk `c`:
the chunk's index, words and fold. -/
def wsS (m : MachineData) (j : Nat) : List (Nat × BitVec 64) := (8, wP m j) :: wsK m
def wsJ (m : MachineData) (j : Nat) : List (Nat × BitVec 64) :=
  (72, BitVec.ofNat 64 j) :: (80, fEnd m) :: (88, oS m j) :: (24, oS m j + BitVec.ofNat 64 16384) :: wsS m j
def wsC (m : MachineData) (j c : Nat) : List (Nat × BitVec 64) :=
  (104, BitVec.ofNat 64 (1024 * c)) :: (96, wP m j + BitVec.ofNat 64 (8192 * c)) :: (112, fS m c) :: wsJ m j

section
variable [XHostV]

/-- The precondition: the stack (1344 bytes below RSP to the return address, RSP 8 past a multiple of 16), the
closure, `n`'s cell, the folds' `Vec` and buffer, each fold's first eight tables, the task's words and output, and
`transpose64`'s masks data memory, not wrapping, the output apart from all, the stack apart from what is read; the
chunk length 1024, the output whole chunks, the slots' words within the committed words, eight tables or more. -/
structure Pre (m : MachineData) : Prop where
  kLo : 1344 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 1352
  kNw : NoWrap (T m) 1352
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  cMap : Mapped m.dmem (clOf m) 56
  cNw : NoWrap (clOf m) 56
  cK : Apart (clOf m) 56 (T m) 1352
  nMap : Mapped m.dmem (cw m 16) 8
  nNw : NoWrap (cw m 16) 8
  nK : Apart (cw m 16) 8 (T m) 1352
  cN : Apart (clOf m) 56 (cw m 16) 8
  hMap : Mapped m.dmem (cw m 24) 24
  hNw : NoWrap (cw m 24) 24
  hK : Apart (cw m 24) 24 (T m) 1352
  aMap : Mapped m.dmem (fA m) (24 * fN m)
  aNw : NoWrap (fA m) (24 * fN m)
  aK : Apart (fA m) (24 * fN m) (T m) 1352
  fB : 1024 * (fN m + 1) ≤ 2 ^ 64
  chunk : cw m 40 = BitVec.ofNat 64 1024
  oLen : 1024 * eOf m ≤ (cw m 48).toNat
  wLen : eOf m * nN m ≤ (cw m 8).toNat
  tCnt : ∀ c < fN m, 8 ≤ tN m c
  tMap : ∀ c < fN m, Mapped m.dmem (tA m c) 32768
  tNw : ∀ c < fN m, NoWrap (tA m c) 32768
  tK : ∀ c < fN m, Apart (tA m c) 32768 (T m) 1352
  tO : ∀ c < fN m, Apart (tA m c) 32768 (oS m (sOf m)) (16384 * (eOf m - sOf m))
  wMap : Mapped m.dmem (wP m (sOf m)) (8 * nN m * (eOf m - sOf m))
  wNw : NoWrap (wP m (sOf m)) (8 * nN m * (eOf m - sOf m))
  wK : Apart (wP m (sOf m)) (8 * nN m * (eOf m - sOf m)) (T m) 1352
  wO : Apart (wP m (sOf m)) (8 * nN m * (eOf m - sOf m)) (oS m (sOf m)) (16384 * (eOf m - sOf m))
  oMap : Mapped m.dmem (oS m (sOf m)) (16384 * (eOf m - sOf m))
  oNw : NoWrap (oS m (sOf m)) (16384 * (eOf m - sOf m))
  oK : Apart (oS m (sOf m)) (16384 * (eOf m - sOf m)) (T m) 1352
  oC : Apart (oS m (sOf m)) (16384 * (eOf m - sOf m)) (clOf m) 56
  oN : Apart (oS m (sOf m)) (16384 * (eOf m - sOf m)) (cw m 16) 8
  oH : Apart (oS m (sOf m)) (16384 * (eOf m - sOf m)) (cw m 24) 24
  oA : Apart (oS m (sOf m)) (16384 * (eOf m - sOf m)) (fA m) (24 * fN m)
  mAt : BytesAt m.dmem tbl maskBytes
  mNw : NoWrap tbl 48
  mK : Apart tbl 48 (T m) 1352
  mO : Apart tbl 48 (oS m (sOf m)) (16384 * (eOf m - sOf m))

end

/-- Written once slots `s..j` are: their output, the stack below the return address. -/
def Wr (m : MachineData) (j : Nat) (p : BitVec 64) : Prop :=
  InRange (oS m (sOf m)) (16384 * (j - sOf m)) p ∨ InRange (T m) 1344 p

/-- Slots `s..j` done: every value's limbs after all the fold chunks. -/
def DoneS (m : MachineData) (d : DataMem) (j : Nat) : Prop :=
  ∀ j', sOf m ≤ j' → j' < j → ∀ i < 16, ∀ z < 64, ∀ h < 2,
    word d (oS m j' + BitVec.ofNat 64 (1024 * i + 16 * z + 8 * h)) = acc m j' i z (8 * h) (fN m)

/-- Slot `j` in progress: instance `i`'s first `r` rows and the instances before it past fold chunk `c`, the rest
before it. -/
def Cur (m : MachineData) (d : DataMem) (j c i r : Nat) : Prop :=
  ∀ i' < 16, ∀ z < 64, ∀ h < 2, word d (oS m j + BitVec.ofNat 64 (1024 * i' + 16 * z + 8 * h)) =
    acc m j i' z (8 * h) (if i' < i ∨ (i' = i ∧ z < r) then c + 1 else c)

/-- The postcondition: every value of the task's slots its limbs after all the fold chunks; nothing written but the
slots' output and the stack below the return address; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  DoneS m m'.dmem (eOf m) ∧ SameOutside m.dmem m'.dmem (Wr m (eOf m)) ∧ Saved m m'

section
variable [XHostV]

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-! ## Points -/

/-- A slot's head. -/
structure H37 (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 37)
  rsp : rspOf st.data = Fb m + BitVec.ofNat 64 8
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 j
  rbx : st.data.regs.get64 .rbx = word m.dmem (cw m 16)
  ge : sOf m ≤ j
  lt : j < eOf m
  cf : CallFrame m (Fb m) (wsS m j) st.data
  done : DoneS m st.data.dmem j
  frame : SameOutside m.dmem st.data.dmem (Wr m j)

/-- A slot's latch, the slot done. -/
structure P30 (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 30)
  rsp : rspOf st.data = Fb m + BitVec.ofNat 64 8
  rbx : st.data.regs.get64 .rbx = word m.dmem (cw m 16)
  ge : sOf m ≤ j
  lt : j < eOf m
  cf : CallFrame m (Fb m) (wsS m j) st.data
  w72 : word st.data.dmem (Fb m + BitVec.ofNat 64 72) = BitVec.ofNat 64 j
  done : DoneS m st.data.dmem (j + 1)
  frame : SameOutside m.dmem st.data.dmem (Wr m (j + 1))

/-- At the exit. -/
structure EX (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 175)
  rsp : rspOf st.data = Fb m + BitVec.ofNat 64 8
  cf : CallFrame m (Fb m) (wsX m) st.data
  done : DoneS m st.data.dmem (eOf m)
  frame : SameOutside m.dmem st.data.dmem (Wr m (eOf m))

/-- A fold chunk's head. -/
structure P83 (k : Nat) (m : MachineData) (j c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 83)
  rsp : rspOf st.data = Fb m + BitVec.ofNat 64 8
  rbx : st.data.regs.get64 .rbx = word m.dmem (cw m 16)
  ge : sOf m ≤ j
  lt : j < eOf m
  hc : c < fN m
  cf : CallFrame m (Fb m) (wsJ m j) st.data
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (1024 * c)
  r14 : st.data.regs.get64 .r14 = fS m c
  r15 : st.data.regs.get64 .r15 = wP m j + BitVec.ofNat 64 (8192 * c)
  done : DoneS m st.data.dmem j
  frame : SameOutside m.dmem st.data.dmem (Wr m (j + 1))
  cur : Cur m st.data.dmem j c 0 0

/-- What every point of instance `i` of fold chunk `c` of slot `j` keeps. -/
structure In (m : MachineData) (j c i : Nat) (st : MachineState) : Prop where
  rbx : st.data.regs.get64 .rbx = word m.dmem (cw m 16)
  ge : sOf m ≤ j
  lt : j < eOf m
  hc : c < fN m
  hi : i < 16
  cf : CallFrame m (Fb m) (wsC m j c) st.data
  rbp : st.data.regs.get64 .rbp = oS m j + BitVec.ofNat 64 (1024 * i)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (1024 * c + i)
  r15 : st.data.regs.get64 .r15 = wP m j + BitVec.ofNat 64 (8 * (1024 * c + i))
  done : DoneS m st.data.dmem j
  frame : SameOutside m.dmem st.data.dmem (Wr m (j + 1))

/-- An instance's head. -/
structure P96 (k : Nat) (m : MachineData) (j c i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 96)
  rsp : rspOf st.data = Fb m + BitVec.ofNat 64 8
  inn : In m j c i st
  cur : Cur m st.data.dmem j c i 0

/-- Gathered word `t`'s head (`P111`) and its read (`P102`). -/
structure P111 (k : Nat) (m : MachineData) (j c i t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 111)
  rsp : rspOf st.data = Fb m + BitVec.ofNat 64 8
  inn : In m j c i st
  cur : Cur m st.data.dmem j c i 0
  ht : t < 64
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 t
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (1024 * c + i + 16 * t)
  rcx : st.data.regs.get64 .rcx = wP m j + BitVec.ofNat 64 (8 * (1024 * c + i + 16 * t))
  gath : ∀ t' < t, word st.data.dmem (Fb m + BitVec.ofNat 64 (128 + 8 * t')) = gw m j c i t'

structure P102 (k : Nat) (m : MachineData) (j c i t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 102)
  rsp : rspOf st.data = Fb m + BitVec.ofNat 64 8
  inn : In m j c i st
  cur : Cur m st.data.dmem j c i 0
  ht : t < 64
  hin : 1024 * c + i + 16 * t < nN m
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 t
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (1024 * c + i + 16 * t)
  rcx : st.data.regs.get64 .rcx = wP m j + BitVec.ofNat 64 (8 * (1024 * c + i + 16 * t))
  gath : ∀ t' < t, word st.data.dmem (Fb m + BitVec.ofNat 64 (128 + 8 * t')) = gw m j c i t'

/-- Back from the first copy (`P123`), from the transpose (`P125`), from the second copy (`P130`). -/
structure P123 (k : Nat) (m : MachineData) (j c i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 123)
  rsp : rspOf st.data = Fb m + BitVec.ofNat 64 8
  inn : In m j c i st
  cur : Cur m st.data.dmem j c i 0
  r14 : st.data.regs.get64 .r14 = Fb m + BitVec.ofNat 64 688
  rows : ∀ t < 64, word st.data.dmem (Fb m + BitVec.ofNat 64 (688 + 8 * t)) = gw m j c i t

structure P125 (k : Nat) (m : MachineData) (j c i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 125)
  rsp : rspOf st.data = Fb m + BitVec.ofNat 64 8
  inn : In m j c i st
  cur : Cur m st.data.dmem j c i 0
  r14 : st.data.regs.get64 .r14 = Fb m + BitVec.ofNat 64 688
  tr : ∀ z < 64, word st.data.dmem (Fb m + BitVec.ofNat 64 (688 + 8 * z)) = trW m j c i z

structure P130 (k : Nat) (m : MachineData) (j c i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 130)
  rsp : rspOf st.data = Fb m + BitVec.ofNat 64 8
  inn : In m j c i st
  cur : Cur m st.data.dmem j c i 0
  r12 : st.data.regs.get64 .r12 = Fb m + BitVec.ofNat 64 160
  tr : ∀ z < 64, word st.data.dmem (Fb m + BitVec.ofNat 64 (160 + 8 * z)) = trW m j c i z

/-- Row `r`'s head. -/
structure P143 (k : Nat) (m : MachineData) (j c i r : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 143)
  rsp : rspOf st.data = Fb m + BitVec.ofNat 64 8
  inn : In m j c i st
  cur : Cur m st.data.dmem j c i r
  hr : r < 64
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 8
  rcx : st.data.regs.get64 .rcx = tA m c
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (16 * r)
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 r
  r14 : st.data.regs.get64 .r14 = fS m c
  tr : ∀ z < 64, word st.data.dmem (Fb m + BitVec.ofNat 64 (160 + 8 * z)) = trW m j c i z

/-- An instance's latch, the instance past fold chunk `c`. -/
structure P90 (k : Nat) (m : MachineData) (j c i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 90)
  rsp : rspOf st.data = Fb m + BitVec.ofNat 64 8
  inn : In m j c i st
  cur : Cur m st.data.dmem j c i 64
  r14 : st.data.regs.get64 .r14 = fS m c

end

/-! ## Places -/

/-- The places, as numbers. -/
theorem geo [XHostV] {m : MachineData} (hpre : Pre m) :
    (Fb m).toNat = (rspOf m).toNat - 1248 ∧ (T m).toNat = (rspOf m).toNat - 1344 ∧
      (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have hl := hpre.kLo
  have hk := hpre.kNw
  unfold NoWrap at hk
  have ht : (T m).toNat = (rspOf m).toNat - 1344 := toNat_below hl
  exact ⟨toNat_below (by omega), ht, by rw [ht] at hk; omega⟩

end

end X86.Pilot.NC5Model
