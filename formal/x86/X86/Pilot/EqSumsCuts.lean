module

public import X86.Pilot.EqSumsModel
public import X86.Spec.CallStep

/-!
# `multilinear::eq_sums`: the cuts

The points between the walks, each a return from a call, a `DIV`'s result or a loop head. What every point keeps:
the frame (`Fm`: the pushes and the return address, every byte outside the stack, the registry and what was not data
memory as at the entry, the registry at the entry's data memory); `lo` and `hi` (`Tabs`); the frame's slots as a
table of words (`L0` to `L102`); past `dispatch`, the slots' vectors (`Slots`, their blocks `ps b`), past `malloc`,
the sums' block `s` (`Sb`).

Frame offsets are from `B` (the walks' region 0; RSP at `B + 16` between calls): 16 the slots' block, 24 the sums'
capacity, 32 the columns' count, 40 the slots' capacity, 48 the output, 56 `lo_bits`, 64 `rows`, 72 `n_tasks`, 80 and
88 the columns' slice, 96 `blocks`, 104 to 144 `lo` and `hi` from `eq_table`, then the task's closure, 160 `lo`'s copy,
192 `hi`'s, 224 the columns' slice, 240 the fold closure.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt toV)
open X86.Pilot.NC39Model (xv)

@[expose] public section

section
variable [AllocModel]

/-- What every point keeps: the frame, the memory outside `Fx`, the registry at the entry's data memory. -/
structure Fm (D : Nat) (m d : MachineData) : Prop where
  cf : CallFrame m (B m) (ws m) d
  fr : SameOutside m.dmem d.dmem (Fx D m)
  lvo : ∀ q, (m.dmem.get? q).isSome → live d.dmem q = live m.dmem q

/-- `lo` and `hi`: blocks, apart, holding their tables. -/
structure Tabs (m : MachineData) (d : DataMem) (lo hi : BitVec 64) : Prop where
  lB : Bk m d lo (16 * 2 ^ lb m)
  hB : Bk m d hi (16 * 2 ^ nh m)
  lh : Apart lo (16 * 2 ^ lb m) hi (16 * 2 ^ nh m)
  lT : TblAt d lo (loT m) (2 ^ lb m)
  hT : TblAt d hi (hiT m) (2 ^ nh m)

/-! ## The frame's words -/

def n64 (n : Nat) : BitVec 64 := BitVec.ofNat 64 n

/-- At the first call: the output, the columns' slice. -/
def L0 (m : MachineData) : List (Nat × BitVec 64) := [(48, outOf m), (224, reg m .rcx), (232, reg m .r8)]

/-- `lo`'s `Vec` from `eq_table`. -/
def Llo (m : MachineData) (lo : BitVec 64) : List (Nat × BitVec 64) :=
  [(104, n64 (2 ^ lb m)), (112, lo), (120, n64 (2 ^ lb m))]

/-- `hi`'s `Vec` from `eq_table`. -/
def Lhi (m : MachineData) (hi : BitVec 64) : List (Nat × BitVec 64) :=
  [(128, n64 (2 ^ nh m)), (136, hi), (144, n64 (2 ^ nh m))]

/-- What the walk past `eq_table(hi)` writes: `lo_bits`, `rows`, both copies, the fold closure. -/
def L28 (m : MachineData) (lo hi : BitVec 64) : List (Nat × BitVec 64) :=
  [(56, n64 (lb m)), (64, n64 (rows m)), (160, n64 (2 ^ lb m)), (168, lo), (176, n64 (2 ^ lb m)),
    (192, n64 (2 ^ nh m)), (200, hi), (208, n64 (2 ^ nh m)), (240, B m + n64 64), (248, B m + n64 192),
    (256, B m + n64 56), (264, B m + n64 224), (272, B m + n64 160)]

/-- `n_tasks`, the columns' slice, `blocks`. -/
def L66 (m : MachineData) : List (Nat × BitVec 64) :=
  [(72, n64 (nT m)), (80, reg m .rcx), (88, reg m .r8), (96, n64 (bk m))]

/-- The task's closure. -/
def Lcl (m : MachineData) (a : BitVec 64) : List (Nat × BitVec 64) :=
  [(104, B m + n64 80), (112, B m + n64 72), (120, B m + n64 96), (128, B m + n64 240), (136, a)]

/-- The words every point from `dispatch`'s call on keeps. -/
def L88 (m : MachineData) (lo hi a : BitVec 64) : List (Nat × BitVec 64) :=
  L0 m ++ L28 m lo hi ++ L66 m ++ [(40, n64 (bk m))] ++ Lcl m a

/-- Past the size check: the slots' block, the sums' capacity, the columns' count. -/
def L134 (m : MachineData) (a : BitVec 64) : List (Nat × BitVec 64) :=
  [(16, a), (24, reg m .r8), (32, reg m .r8)]

/-! ## The slots' vectors and the sums -/

/-- Slot `b`'s header in the slots' block `a`. -/
def sa (a : BitVec 64) (b : Nat) : BitVec 64 := a + n64 (24 * b)

/-- **The slots' vectors from `b0` on**: each header `{cap: cols, ptr: ps b, len: cols}`; the vectors' blocks fresh,
live, holding block `b`'s sums, apart from each other, from `lo`, `hi` and the slots' block. -/
structure Slots (m : MachineData) (d : DataMem) (lo hi a : BitVec 64) (ps : Nat → BitVec 64) (b0 : Nat) : Prop where
  cap : ∀ b < bk m, word d (sa a b) = reg m .r8
  ptr : ∀ b < bk m, word d (sa a b + n64 8) = ps b
  len : ∀ b < bk m, word d (sa a b + n64 16) = reg m .r8
  blk : ∀ b, b0 ≤ b → b < bk m → Bk m d (ps b) (16 * cN m)
  val : ∀ b, b0 ≤ b → b < bk m → ∀ t < cN m, word128 d (ps b + n64 (16 * t)) = (insE m).slotV b t
  ap : ∀ b1 b2, b0 ≤ b1 → b1 < b2 → b2 < bk m → Apart (ps b1) (16 * cN m) (ps b2) (16 * cN m)
  apLo : ∀ b, b0 ≤ b → b < bk m → Apart (ps b) (16 * cN m) lo (16 * 2 ^ lb m)
  apHi : ∀ b, b0 ≤ b → b < bk m → Apart (ps b) (16 * cN m) hi (16 * 2 ^ nh m)
  apA : ∀ b, b0 ≤ b → b < bk m → Apart (ps b) (16 * cN m) a (24 * bk m)

/-- The slots' capacities, each `cols`. -/
def Caps (m : MachineData) (d : DataMem) (a : BitVec 64) : Prop := ∀ b < bk m, word d (sa a b) = reg m .r8

/-- The slots' block: a block of `24 blocks` bytes, apart from `lo` and `hi`. -/
structure Ab (m : MachineData) (d : DataMem) (lo hi a : BitVec 64) : Prop where
  blk : Bk m d a (24 * bk m)
  apLo : Apart a (24 * bk m) lo (16 * 2 ^ lb m)
  apHi : Apart a (24 * bk m) hi (16 * 2 ^ nh m)

/-- The sums' block: a block of `16 cols` bytes, apart from `lo`, `hi`, the slots' block and the vectors not yet
freed. -/
structure Sb (m : MachineData) (d : DataMem) (lo hi a s : BitVec 64) (ps : Nat → BitVec 64) (b0 : Nat) : Prop where
  blk : Bk m d s (16 * cN m)
  apLo : Apart s (16 * cN m) lo (16 * 2 ^ lb m)
  apHi : Apart s (16 * cN m) hi (16 * 2 ^ nh m)
  apA : Apart s (16 * cN m) a (24 * bk m)
  apS : ∀ b, b0 ≤ b → b < bk m → Apart s (16 * cN m) (ps b) (16 * cN m)

/-- Slot `t` of the sums after blocks below `b` (and block `b` for slots below `u`). -/
def sumAt (m : MachineData) (b u t : Nat) : V :=
  if t < u then xv (b + 1) (fun b' => (insE m).slotV b' t) else xv b (fun b' => (insE m).slotV b' t)

end

/-! ## The cuts -/

section
variable [XHostV] [AllocModel]

/-- **Back from `eq_table(lo)`** (21). -/
structure A21 (D k : Nat) (m : MachineData) (lo : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 21)
  rsp : rspOf st.data = B m + n64 16
  fm : Fm D m st.data
  w : WordsAt st.data.dmem (B m) (L0 m ++ Llo m lo)
  rbp : reg st.data .rbp = pP m
  r12 : reg st.data .r12 = reg m .rdx
  r13 : reg st.data .r13 = n64 (lb m)
  r14 : reg st.data .r14 = reg m .r8
  r15 : reg st.data .r15 = reg m .rcx
  lB : Bk m st.data.dmem lo (16 * 2 ^ lb m)
  lT : TblAt st.data.dmem lo (loT m) (2 ^ lb m)

/-- **Back from `eq_table(hi)`** (28). -/
structure A28 (D k : Nat) (m : MachineData) (lo hi : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 28)
  rsp : rspOf st.data = B m + n64 16
  fm : Fm D m st.data
  w : WordsAt st.data.dmem (B m) (L0 m ++ Llo m lo ++ Lhi m hi)
  r13 : reg st.data .r13 = n64 (lb m)
  r14 : reg st.data .r14 = reg m .r8
  r15 : reg st.data .r15 = reg m .rcx
  tabs : Tabs m st.data.dmem lo hi

/-- **Past `DIV`** (61 for 64 bits, 66 for 32): `n_tasks` in RAX. -/
structure ADiv (D k i : Nat) (m : MachineData) (lo hi : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  rsp : rspOf st.data = B m + n64 16
  fm : Fm D m st.data
  w : WordsAt st.data.dmem (B m) (L0 m ++ L28 m lo hi)
  rax : reg st.data .rax = n64 (nT m)
  rbx : reg st.data .rbx = n64 (rows m)
  r12 : reg st.data .r12 = n64 (2 ^ nh m)
  r14 : reg st.data .r14 = reg m .r8
  r15 : reg st.data .r15 = reg m .rcx
  tabs : Tabs m st.data.dmem lo hi

/-- **At the slots' `malloc`** (81). -/
structure A81 (D k : Nat) (m : MachineData) (lo hi : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 81)
  rsp : rspOf st.data = B m + n64 16
  fm : Fm D m st.data
  w : WordsAt st.data.dmem (B m) (L0 m ++ L28 m lo hi ++ L66 m)
  rbx : reg st.data .rbx = n64 (rows m)
  r12 : reg st.data .r12 = n64 (2 ^ nh m)
  r13 : reg st.data .r13 = n64 (bk m)
  r14 : reg st.data .r14 = n64 (24 * bk m)
  tabs : Tabs m st.data.dmem lo hi

/-- **Back from the slots' `malloc`** (84): the block `a`. -/
structure A84 (D k : Nat) (m : MachineData) (lo hi a : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 84)
  rsp : rspOf st.data = B m + n64 16
  fm : Fm D m st.data
  w : WordsAt st.data.dmem (B m) (L0 m ++ L28 m lo hi ++ L66 m)
  rax : reg st.data .rax = a
  rbx : reg st.data .rbx = n64 (rows m)
  r12 : reg st.data .r12 = n64 (2 ^ nh m)
  r13 : reg st.data .r13 = n64 (bk m)
  r14 : reg st.data .r14 = n64 (24 * bk m)
  tabs : Tabs m st.data.dmem lo hi
  ab : Ab m st.data.dmem lo hi a

/-- **At `dispatch`'s setup** (88). -/
structure A88 (D k : Nat) (m : MachineData) (lo hi a : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 88)
  rsp : rspOf st.data = B m + n64 16
  fm : Fm D m st.data
  w : WordsAt st.data.dmem (B m) (L0 m ++ L28 m lo hi ++ L66 m ++ [(40, n64 (bk m))])
  rbx : reg st.data .rbx = n64 (rows m)
  r12 : reg st.data .r12 = n64 (2 ^ nh m)
  r13 : reg st.data .r13 = n64 (bk m)
  r14 : reg st.data .r14 = n64 (24 * bk m)
  r15 : reg st.data .r15 = a
  tabs : Tabs m st.data.dmem lo hi
  ab : Ab m st.data.dmem lo hi a

/-- **Back from `dispatch`** (102): every slot's vector. -/
structure A102 (D k : Nat) (m : MachineData) (lo hi a : BitVec 64) (ps : Nat → BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 102)
  rsp : rspOf st.data = B m + n64 16
  fm : Fm D m st.data
  w : WordsAt st.data.dmem (B m) (L88 m lo hi a)
  rbx : reg st.data .rbx = n64 (rows m)
  r12 : reg st.data .r12 = n64 (2 ^ nh m)
  r14 : reg st.data .r14 = n64 (24 * bk m)
  r15 : reg st.data .r15 = a
  tabs : Tabs m st.data.dmem lo hi
  ab : Ab m st.data.dmem lo hi a
  caps : Caps m st.data.dmem a
  slots : 0 < cN m → Slots m st.data.dmem lo hi a ps 0

/-- **Back from the sums' `malloc`** (122): the block `s`. -/
structure A122 (D k : Nat) (m : MachineData) (lo hi a s : BitVec 64) (ps : Nat → BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 122)
  rsp : rspOf st.data = B m + n64 16
  fm : Fm D m st.data
  w : WordsAt st.data.dmem (B m) (L88 m lo hi a ++ [(16, a), (32, reg m .r8)])
  rax : reg st.data .rax = s
  rbx : reg st.data .rbx = n64 (rows m)
  rbp : reg st.data .rbp = n64 (16 * cN m)
  r12 : reg st.data .r12 = n64 (2 ^ nh m)
  r14 : reg st.data .r14 = n64 (24 * bk m)
  tabs : Tabs m st.data.dmem lo hi
  ab : Ab m st.data.dmem lo hi a
  slots : Slots m st.data.dmem lo hi a ps 0
  sb : Sb m st.data.dmem lo hi a s ps 0

/-- **At `memset`'s setup** (134). -/
structure A134 (D k : Nat) (m : MachineData) (lo hi a s : BitVec 64) (ps : Nat → BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 134)
  rsp : rspOf st.data = B m + n64 16
  fm : Fm D m st.data
  w : WordsAt st.data.dmem (B m) (L88 m lo hi a ++ L134 m a)
  rax : reg st.data .rax = a
  rbx : reg st.data .rbx = n64 (rows m)
  rbp : reg st.data .rbp = n64 (16 * cN m)
  r12 : reg st.data .r12 = n64 (2 ^ nh m)
  r13 : reg st.data .r13 = s
  r14 : reg st.data .r14 = n64 (24 * bk m)
  r15 : reg st.data .r15 = reg m .r8
  tabs : Tabs m st.data.dmem lo hi
  ab : Ab m st.data.dmem lo hi a
  slots : Slots m st.data.dmem lo hi a ps 0
  sb : Sb m st.data.dmem lo hi a s ps 0

/-- **Back from `memset`** (142): the sums zero. -/
structure A142 (D k : Nat) (m : MachineData) (lo hi a s : BitVec 64) (ps : Nat → BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 142)
  rsp : rspOf st.data = B m + n64 16
  fm : Fm D m st.data
  w : WordsAt st.data.dmem (B m) (L88 m lo hi a ++ L134 m a)
  rbx : reg st.data .rbx = n64 (rows m)
  rbp : reg st.data .rbp = n64 (16 * cN m)
  r12 : reg st.data .r12 = n64 (2 ^ nh m)
  r13 : reg st.data .r13 = s
  r14 : reg st.data .r14 = a + n64 (24 * bk m)
  r15 : reg st.data .r15 = reg m .r8
  tabs : Tabs m st.data.dmem lo hi
  ab : Ab m st.data.dmem lo hi a
  slots : Slots m st.data.dmem lo hi a ps 0
  sb : Sb m st.data.dmem lo hi a s ps 0
  zero : ∀ t < cN m, word128 st.data.dmem (s + n64 (16 * t)) = 0

/-- The registers and memory of the combine loop over block `b`. -/
structure Lp (D : Nat) (m : MachineData) (lo hi a s : BitVec 64) (ps : Nat → BitVec 64) (b : Nat) (d : MachineData) :
    Prop where
  rsp : rspOf d = B m + n64 16
  fm : Fm D m d
  w : WordsAt d.dmem (B m) (L88 m lo hi a ++ L134 m a)
  lt : b < bk m
  rbx : reg d .rbx = sa a b
  rbp : reg d .rbp = s + n64 (16 * cN m)
  r12 : reg d .r12 = n64 (2 ^ nh m)
  r13 : reg d .r13 = s
  r14 : reg d .r14 = a + n64 (24 * bk m)
  r15 : reg d .r15 = reg m .r8
  tabs : Tabs m d.dmem lo hi
  ab : Ab m d.dmem lo hi a
  slots : Slots m d.dmem lo hi a ps b
  sb : Sb m d.dmem lo hi a s ps b

/-- **The combine loop's head** (152), block `b` next: the sums after the blocks below `b`. -/
structure H152 (D k : Nat) (m : MachineData) (lo hi a s : BitVec 64) (ps : Nat → BitVec 64) (b : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 152)
  lp : Lp D m lo hi a s ps b st.data
  sum : ∀ t < cN m, word128 st.data.dmem (s + n64 (16 * t)) = sumAt m b 0 t

/-- **The XOR loop's head** (162), slot `u` of block `b` next. -/
structure H162 (D k : Nat) (m : MachineData) (lo hi a s : BitVec 64) (ps : Nat → BitVec 64) (b u : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 162)
  lp : Lp D m lo hi a s ps b st.data
  ul : u < cN m
  rax : reg st.data .rax = reg m .r8
  rcx : reg st.data .rcx = ps b + n64 (16 * cN m)
  rdx : reg st.data .rdx = n64 (16 * u)
  rdi : reg st.data .rdi = ps b
  sum : ∀ t < cN m, word128 st.data.dmem (s + n64 (16 * t)) = sumAt m b u t

/-- **Back from `free(ps b)`** (180): block `b` added and freed. -/
structure A180 (D k : Nat) (m : MachineData) (lo hi a s : BitVec 64) (ps : Nat → BitVec 64) (b : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 180)
  rsp : rspOf st.data = B m + n64 16
  fm : Fm D m st.data
  w : WordsAt st.data.dmem (B m) (L88 m lo hi a ++ L134 m a)
  lt : b < bk m
  rbx : reg st.data .rbx = sa a b
  rbp : reg st.data .rbp = s + n64 (16 * cN m)
  r12 : reg st.data .r12 = n64 (2 ^ nh m)
  r13 : reg st.data .r13 = s
  r14 : reg st.data .r14 = a + n64 (24 * bk m)
  r15 : reg st.data .r15 = reg m .r8
  tabs : Tabs m st.data.dmem lo hi
  ab : Ab m st.data.dmem lo hi a
  slots : Slots m st.data.dmem lo hi a ps (b + 1)
  sb : Sb m st.data.dmem lo hi a s ps (b + 1)
  sum : ∀ t < cN m, word128 st.data.dmem (s + n64 (16 * t)) = sumAt m (b + 1) 0 t

/-- The sums done, the slots freed; with no column `s` is dangling. -/
structure Fin (D : Nat) (m : MachineData) (lo hi s : BitVec 64) (d : MachineData) : Prop where
  fm : Fm D m d
  r13 : reg d .r13 = s
  r15 : reg d .r15 = reg m .r8
  tabs : Tabs m d.dmem lo hi
  sblk : 0 < cN m → Bk m d.dmem s (16 * cN m)
  sLo : 0 < cN m → Apart s (16 * cN m) lo (16 * 2 ^ lb m)
  sHi : 0 < cN m → Apart s (16 * cN m) hi (16 * 2 ^ nh m)
  sum : ∀ t < cN m, word128 d.dmem (s + n64 (16 * t)) = sumV m t

/-- **Past the combine loop** (184). -/
structure A184 (D k : Nat) (m : MachineData) (lo hi a s : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 184)
  rsp : rspOf st.data = B m + n64 16
  fin : Fin D m lo hi s st.data
  w : WordsAt st.data.dmem (B m) (L88 m lo hi a ++ L134 m a)
  ab : Ab m st.data.dmem lo hi a
  sA : 0 < cN m → Apart s (16 * cN m) a (24 * bk m)

/-- **Back from `free(slots)`** (189). -/
structure A189 (D k : Nat) (m : MachineData) (lo hi s : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 189)
  rsp : rspOf st.data = B m + n64 16
  fin : Fin D m lo hi s st.data
  w : WordsAt st.data.dmem (B m) (L0 m ++ L28 m lo hi ++ [(24, reg m .r8)])

/-- The output written: `{cap: cols, ptr: s, len: cols}`. -/
def Out (m : MachineData) (d : DataMem) (s : BitVec 64) : Prop :=
  word d (outOf m) = reg m .r8 ∧ word d (outOf m + n64 8) = s ∧ word d (outOf m + n64 16) = reg m .r8

/-- **Back from `free(hi)`** (199). -/
structure A199 (D k : Nat) (m : MachineData) (lo s : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 199)
  rsp : rspOf st.data = B m + n64 16
  cf : CallFrame m (B m) (ws m) st.data
  fr : SameOutside m.dmem st.data.dmem (fun q => InRange (outOf m) 24 q ∨ Fx D m q)
  lvo : ∀ q, (m.dmem.get? q).isSome → live st.data.dmem q = live m.dmem q
  w : WordsAt st.data.dmem (B m) [(160, n64 (2 ^ lb m)), (168, lo)]
  lB : Bk m st.data.dmem lo (16 * 2 ^ lb m)
  sblk : 0 < cN m → Bk m st.data.dmem s (16 * cN m)
  sLo : 0 < cN m → Apart s (16 * cN m) lo (16 * 2 ^ lb m)
  sum : ∀ t < cN m, word128 st.data.dmem (s + n64 (16 * t)) = sumV m t
  out : Out m st.data.dmem s

/-- **Back from `free(lo)`** (204). -/
structure A204 (D k : Nat) (m : MachineData) (s : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 204)
  rsp : rspOf st.data = B m + n64 16
  cf : CallFrame m (B m) (ws m) st.data
  fr : SameOutside m.dmem st.data.dmem (fun q => InRange (outOf m) 24 q ∨ Fx D m q)
  lvo : ∀ q, (m.dmem.get? q).isSome → live st.data.dmem q = live m.dmem q
  sblk : 0 < cN m → Bk m st.data.dmem s (16 * cN m)
  sum : ∀ t < cN m, word128 st.data.dmem (s + n64 (16 * t)) = sumV m t
  out : Out m st.data.dmem s


/-! ## The path with no column -/

/-- **No column, at 134**: no sums' block (`r13` dangling), `16 cols` zero. -/
structure Z134 (D k : Nat) (m : MachineData) (lo hi a : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 134)
  z : cN m = 0
  rsp : rspOf st.data = B m + n64 16
  fm : Fm D m st.data
  w : WordsAt st.data.dmem (B m) (L88 m lo hi a ++ L134 m a)
  rax : reg st.data .rax = a
  rbx : reg st.data .rbx = n64 (rows m)
  r12 : reg st.data .r12 = n64 (2 ^ nh m)
  r13 : reg st.data .r13 = n64 8
  r14 : reg st.data .r14 = n64 (24 * bk m)
  r15 : reg st.data .r15 = reg m .r8
  tabs : Tabs m st.data.dmem lo hi
  ab : Ab m st.data.dmem lo hi a
  caps : Caps m st.data.dmem a

/-- **No column, at 181**: the slots' end in R14. -/
structure Z181 (D k : Nat) (m : MachineData) (lo hi a : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 181)
  z : cN m = 0
  rsp : rspOf st.data = B m + n64 16
  fm : Fm D m st.data
  w : WordsAt st.data.dmem (B m) (L88 m lo hi a ++ L134 m a)
  rbx : reg st.data .rbx = n64 (rows m)
  r12 : reg st.data .r12 = n64 (2 ^ nh m)
  r13 : reg st.data .r13 = n64 8
  r14 : reg st.data .r14 = a + n64 (24 * bk m)
  r15 : reg st.data .r15 = reg m .r8
  tabs : Tabs m st.data.dmem lo hi
  ab : Ab m st.data.dmem lo hi a
  caps : Caps m st.data.dmem a

/-- **No column, the skip loop's head** (221), slot `b` next: its capacity zero, nothing to free. -/
structure Z221 (D k : Nat) (m : MachineData) (lo hi a : BitVec 64) (b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 221)
  z : cN m = 0
  lt : b < bk m
  rsp : rspOf st.data = B m + n64 16
  fm : Fm D m st.data
  w : WordsAt st.data.dmem (B m) (L88 m lo hi a ++ L134 m a)
  rbx : reg st.data .rbx = sa a b
  r13 : reg st.data .r13 = n64 8
  r14 : reg st.data .r14 = a + n64 (24 * bk m)
  r15 : reg st.data .r15 = reg m .r8
  tabs : Tabs m st.data.dmem lo hi
  ab : Ab m st.data.dmem lo hi a
  caps : Caps m st.data.dmem a

end

end

end X86.Pilot.EqSums
