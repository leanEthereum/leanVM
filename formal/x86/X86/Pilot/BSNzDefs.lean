module

public import X86.Pilot.BSZeroDefs

/-!
# `deferred::bytecode_sums`: the nonzero point's branch, its cuts

The frame (`B m`, RSP at `B m + 16`) past the branch's first walk: the output pointer spilled at 80 (`NFix`). The cuts,
each at a callee's return or a loop's head:

* `A38`: back from `eq_table_serial(point[10..])`, its `Vec` at 16 (`EqV`), its block holding `eqT (rhi m) (nv m)`.
* `A50`: back from `from_iter` (the weights, `eq[3 ps..16 ps]`): their `Vec` at 152 (`Wts`).
* `A54`: back from `free` of the eq block; `D68`: at the division `13312 ps / 13 ps`.
* `A88`: back from `__rust_alloc(24 blocks, 8)` (the blocks' slots `bb`), the closures' words written (`cloW`).
* `A104`: back from `dispatch`: slot `b` of `bb` a `Vec` of 1024 slots, block `sp b` (`Slots`), values `slotB m b`.
* `A110`: back from `from_elem(1024)`: the accumulator `Vec` at 16, its block `a` zeroed (`AccV`).
* `L113`: the blocks loop's head (`b`); `I123`: the XOR loop's head (`b`, `t`); `A137`: back from `free(sp b)`.
* `A143`: back from `free(bb)`: the accumulator is `accB m`.
* `A150`: back from `__rust_alloc(16384, 8)` (the result's block `r`); `A200`: back from `reserve(1024)`.
* `L217`: the result loop's head (`t`); `A221`: back from `try_map` (element `t` reduced at 112).
* `A235`: back from `free(a)`; `A244`: back from `free` of the weights block.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums_ccb8c562
open X86.Pilot.EqTableSerial (TblAt eqT)

@[expose] public section

variable [AllocModel]

/-- **What every cut of the nonzero branch keeps**: `ZFix`'s RSP, caller's words, frame and registry, and the output
pointer at 80. -/
structure NFix (D : Nat) (m : MachineData) (d : MachineData) : Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 16
  cf : CallFrame m (B m) (ws m) d
  fr : SameOutside m.dmem d.dmem
    (fun q => InRange (W D m) (Kw D + 224) q ∨ InRange base size q ∨ m.dmem.get? q = none)
  lv : ∀ q, (m.dmem.get? q).isSome → live d.dmem q = live m.dmem q
  out : word d.dmem (B m + BitVec.ofNat 64 80) = outOf m

/-- A block of `n` bytes allocated since the entry: nonnull, fresh, live. -/
structure NBlk (m : MachineData) (p : BitVec 64) (n : Nat) (d : DataMem) : Prop where
  ne : p ≠ 0
  fresh : Fresh m.dmem d p n
  lv : live d p = some n

/-- A `Vec` header at the frame's `o`: `{ cap: c, ptr: p, len: l }`. -/
def Hd (m : MachineData) (o : Nat) (c : Nat) (p : BitVec 64) (l : Nat) (d : DataMem) : Prop :=
  word d (B m + BitVec.ofNat 64 o) = BitVec.ofNat 64 c ∧ word d (B m + BitVec.ofNat 64 (o + 8)) = p ∧
    word d (B m + BitVec.ofNat 64 (o + 16)) = BitVec.ofNat 64 l

/-- `eq_table_serial`'s `Vec` at 16, its block. -/
structure EqV (m : MachineData) (e : BitVec 64) (d : DataMem) : Prop where
  hd : Hd m 16 (2 ^ nv m) e (2 ^ nv m) d
  bk : NBlk m e (16 * 2 ^ nv m) d

/-- The weights' `Vec` at 152, its block holding the model's weights. -/
structure Wts (m : MachineData) (w : BitVec 64) (d : DataMem) : Prop where
  hd : Hd m 152 (nW m) w (nW m) d
  bk : NBlk m w (16 * nW m) d
  val : ∀ i < nW m, ∀ h < 2, word d (w + BitVec.ofNat 64 (16 * i + 8 * h)) = wt m i h

/-- The live rows, `table[3 ps 1024..]`. -/
def rowsP (m : MachineData) : BitVec 64 := tP m + BitVec.ofNat 64 (8 * (3072 * ps m))

/-- The closures' words (`combine_rows`' fold closure at 96, the init closure's `&width` at 80 and 144, `n` at 88,
`blocks` at 104, the width at 176) and the weights' pointer at 72. -/
def cloW (m : MachineData) (w : BitVec 64) : List (Nat × BitVec 64) :=
  [(72, w), (88, BitVec.ofNat 64 (nW m)), (96, B m + BitVec.ofNat 64 176), (104, BitVec.ofNat 64 (nB m)),
    (112, w), (120, BitVec.ofNat 64 (nW m)), (128, rowsP m), (136, BitVec.ofNat 64 (13312 * ps m)),
    (144, B m + BitVec.ofNat 64 176), (176, BitVec.ofNat 64 1024)]

/-- The blocks' slots from `lo` on: `Vec { cap: 1024, ptr: sp b, len: 1024 }` at `bb + 24 b`, `sp b` a block of 1024
slots holding block `b`'s accumulator, apart from each other, the weights and `bb`. -/
structure Slots (m : MachineData) (w bb : BitVec 64) (sp : Nat → BitVec 64) (d : DataMem) (lo : Nat) : Prop where
  cap : ∀ b, lo ≤ b → b < nB m → word d (bb + BitVec.ofNat 64 (24 * b)) = BitVec.ofNat 64 1024
  ptr : ∀ b, lo ≤ b → b < nB m → word d (bb + BitVec.ofNat 64 (24 * b + 8)) = sp b
  len : ∀ b, lo ≤ b → b < nB m → word d (bb + BitVec.ofNat 64 (24 * b + 16)) = BitVec.ofNat 64 1024
  bk : ∀ b, lo ≤ b → b < nB m → NBlk m (sp b) 32768 d
  val : ∀ b, lo ≤ b → b < nB m → ∀ t < 1024, ∀ j < 4,
    word d (sp b + BitVec.ofNat 64 (32 * t + 8 * j)) = slotB m b t j
  ap : ∀ b1 b2, lo ≤ b1 → b1 < b2 → b2 < nB m → Apart (sp b1) 32768 (sp b2) 32768
  apW : ∀ b, lo ≤ b → b < nB m → Apart (sp b) 32768 w (16 * nW m)
  apB : ∀ b, lo ≤ b → b < nB m → Apart (sp b) 32768 bb (24 * nB m)

/-- The accumulator's slots: slot `t`'s word `j` is `c t j`. -/
def AccV (a : BitVec 64) (d : DataMem) (c : Nat → Nat → BitVec 64) : Prop :=
  ∀ t < 1024, ∀ j < 4, word d (a + BitVec.ofNat 64 (32 * t + 8 * j)) = c t j

/-- The accumulator after the blocks `< b`. -/
def accP (m : MachineData) (b t j : Nat) : BitVec 64 := NC15Model.xs b fun b' => slotB m b' t j

/-- The accumulator's block `a`, live, 16-byte aligned, apart from the weights, `bb` and the slots from `lo` on. -/
structure AccB (m : MachineData) (w bb : BitVec 64) (sp : Nat → BitVec 64) (a : BitVec 64) (d : DataMem) (lo : Nat) :
    Prop where
  bk : NBlk m a 32768 d
  apW : Apart a 32768 w (16 * nW m)
  apB : Apart a 32768 bb (24 * nB m)
  apS : ∀ b, lo ≤ b → b < nB m → Apart a 32768 (sp b) 32768
  al : a.toNat % 16 = 0

/-- The result's elements `< t`: element `t'`'s words `sumW m t'`. -/
def ResV (m : MachineData) (r : BitVec 64) (d : DataMem) (t : Nat) : Prop :=
  ∀ t' < t, ∀ h < 2, word d (r + BitVec.ofNat 64 (16 * t' + 8 * h)) = sumW m t' h

variable [XHostV]

/-! ## The cuts -/

/-- Back from `eq_table_serial` (38). -/
structure A38 (k D : Nat) (m : MachineData) (e : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 38)
  nf : NFix D m st.data
  nz : ¬AllZero m
  eq : EqV m e st.data.dmem
  tbl : TblAt st.data.dmem e (eqT (rhi m) (nv m)) (2 ^ nv m)
  r12 : st.data.regs.get64 .r12 = m.regs.get64 .rdx
  r13 : st.data.regs.get64 .r13 = B m + BitVec.ofNat 64 16
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (16 * ps m)
  r15 : st.data.regs.get64 .r15 = m.regs.get64 .rsi
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (ps m)

/-- Back from `from_iter` (50). -/
structure A50 (k D : Nat) (m : MachineData) (e w : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 50)
  nf : NFix D m st.data
  nz : ¬AllZero m
  eq : EqV m e st.data.dmem
  wts : Wts m w st.data.dmem
  ap : Apart e (16 * 2 ^ nv m) w (16 * nW m)
  r12 : st.data.regs.get64 .r12 = m.regs.get64 .rdx
  r13 : st.data.regs.get64 .r13 = e
  r15 : st.data.regs.get64 .r15 = m.regs.get64 .rsi
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (ps m)

/-- Back from `free` of the eq block (54). -/
structure A54 (k D : Nat) (m : MachineData) (w : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 54)
  nf : NFix D m st.data
  nz : ¬AllZero m
  wts : Wts m w st.data.dmem
  r12 : st.data.regs.get64 .r12 = m.regs.get64 .rdx
  r15 : st.data.regs.get64 .r15 = m.regs.get64 .rsi
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (ps m)

/-- At the division (68): `13312 ps / 13 ps`. -/
structure D68 (k D : Nat) (m : MachineData) (w : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 68)
  nf : NFix D m st.data
  nz : ¬AllZero m
  wts : Wts m w st.data.dmem
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (13312 * ps m)
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (nW m)
  rdx : st.data.regs.get64 .rdx = 0
  rdi : st.data.regs.get64 .rdi = w
  rsi : st.data.regs.get64 .rsi = rowsP m
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (13312 * ps m)

/-- Back from `__rust_alloc` of the blocks' slots (88). -/
structure A88 (k D : Nat) (m : MachineData) (w bb : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 88)
  nf : NFix D m st.data
  nz : ¬AllZero m
  wts : Wts m w st.data.dmem
  clo : WordsAt st.data.dmem (B m) (cloW m w)
  bk : NBlk m bb (24 * nB m) st.data.dmem
  ap : Apart bb (24 * nB m) w (16 * nW m)
  rax : st.data.regs.get64 .rax = bb
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (24 * nB m)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (nB m)

/-- Back from `dispatch` (104). -/
structure A104 (k D : Nat) (m : MachineData) (w bb : BitVec 64) (sp : Nat → BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 104)
  nf : NFix D m st.data
  nz : ¬AllZero m
  wts : Wts m w st.data.dmem
  clo : WordsAt st.data.dmem (B m) (cloW m w)
  bk : NBlk m bb (24 * nB m) st.data.dmem
  ap : Apart bb (24 * nB m) w (16 * nW m)
  sl : Slots m w bb sp st.data.dmem 0
  rbx : st.data.regs.get64 .rbx = B m + BitVec.ofNat 64 96
  rbp : st.data.regs.get64 .rbp = bb
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (24 * nB m)

/-- What the blocks loop keeps: the weights (their pointer at 72 too), `bb`, the accumulator's `Vec` at 16 and block,
RBP, R13, R15, R12, RBX. -/
structure XFix (D : Nat) (m : MachineData) (w bb a : BitVec 64) (d : MachineData) : Prop where
  nf : NFix D m d
  nz : ¬AllZero m
  wts : Wts m w d.dmem
  bk : NBlk m bb (24 * nB m) d.dmem
  ap : Apart bb (24 * nB m) w (16 * nW m)
  hd : Hd m 16 1024 a 1024 d.dmem
  w72 : word d.dmem (B m + BitVec.ofNat 64 72) = w
  rbp : d.regs.get64 .rbp = bb
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 1024
  r13 : d.regs.get64 .r13 = bb + BitVec.ofNat 64 (24 * nB m)
  r15 : d.regs.get64 .r15 = a
  rbx : d.regs.get64 .rbx = B m + BitVec.ofNat 64 96

/-- Back from `from_elem` (110). -/
structure A110 (k D : Nat) (m : MachineData) (w bb : BitVec 64) (sp : Nat → BitVec 64) (a : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 110)
  nf : NFix D m st.data
  nz : ¬AllZero m
  wts : Wts m w st.data.dmem
  bk : NBlk m bb (24 * nB m) st.data.dmem
  ap : Apart bb (24 * nB m) w (16 * nW m)
  hd : Hd m 16 1024 a 1024 st.data.dmem
  sl : Slots m w bb sp st.data.dmem 0
  acc : AccB m w bb sp a st.data.dmem 0
  av : AccV a st.data.dmem fun _ _ => 0
  w72 : word st.data.dmem (B m + BitVec.ofNat 64 72) = w
  rbp : st.data.regs.get64 .rbp = bb
  r12 : st.data.regs.get64 .r12 = B m + BitVec.ofNat 64 16
  r13 : st.data.regs.get64 .r13 = bb + BitVec.ofNat 64 (24 * nB m)
  rbx : st.data.regs.get64 .rbx = B m + BitVec.ofNat 64 96

/-- The blocks loop's head (113): blocks `< b` XOR'd into the accumulator, their slots freed. -/
structure L113 (k D : Nat) (m : MachineData) (w bb : BitVec 64) (sp : Nat → BitVec 64) (a : BitVec 64) (b : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 113)
  xf : XFix D m w bb a st.data
  lt : b < nB m
  sl : Slots m w bb sp st.data.dmem b
  acc : AccB m w bb sp a st.data.dmem b
  av : AccV a st.data.dmem (accP m b)
  r14 : st.data.regs.get64 .r14 = bb + BitVec.ofNat 64 (24 * b)

/-- The XOR loop's head (123): slots `< t` past block `b`. -/
structure I123 (k D : Nat) (m : MachineData) (w bb : BitVec 64) (sp : Nat → BitVec 64) (a : BitVec 64) (b t : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 123)
  xf : XFix D m w bb a st.data
  lt : b < nB m
  tl : t < 1024
  sl : Slots m w bb sp st.data.dmem b
  acc : AccB m w bb sp a st.data.dmem b
  av : AccV a st.data.dmem fun t' j => if t' < t then accP m (b + 1) t' j else accP m b t' j
  r14 : st.data.regs.get64 .r14 = bb + BitVec.ofNat 64 (24 * b)
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 1024
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 32768
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (32 * t)
  rdi : st.data.regs.get64 .rdi = sp b

/-- Back from `free(sp b)` (137). -/
structure A137 (k D : Nat) (m : MachineData) (w bb : BitVec 64) (sp : Nat → BitVec 64) (a : BitVec 64) (b : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 137)
  xf : XFix D m w bb a st.data
  lt : b < nB m
  sl : Slots m w bb sp st.data.dmem (b + 1)
  acc : AccB m w bb sp a st.data.dmem (b + 1)
  av : AccV a st.data.dmem (accP m (b + 1))
  r14 : st.data.regs.get64 .r14 = bb + BitVec.ofNat 64 (24 * b)

/-- What every cut past the blocks keeps: the weights (their pointer at 72 too), the accumulator's block holding
`accB m`. -/
structure RFix (D : Nat) (m : MachineData) (w a : BitVec 64) (d : MachineData) : Prop where
  nf : NFix D m d
  nz : ¬AllZero m
  wts : Wts m w d.dmem
  bk : NBlk m a 32768 d.dmem
  apW : Apart a 32768 w (16 * nW m)
  av : AccV a d.dmem (accB m)
  w72 : word d.dmem (B m + BitVec.ofNat 64 72) = w

/-- Back from `free(bb)` (143). -/
structure A143 (k D : Nat) (m : MachineData) (w a : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 143)
  rf : RFix D m w a st.data
  hd : Hd m 16 1024 a 1024 st.data.dmem
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 1024
  r15 : st.data.regs.get64 .r15 = a
  rbx : st.data.regs.get64 .rbx = B m + BitVec.ofNat 64 96

/-- The result's block `r`, apart from the weights and the accumulator. -/
structure RBlk (m : MachineData) (w a r : BitVec 64) (d : DataMem) : Prop where
  bk : NBlk m r 16384 d
  apW : Apart r 16384 w (16 * nW m)
  apA : Apart r 16384 a 32768

/-- Back from `__rust_alloc` of the result (150). -/
structure A150 (k D : Nat) (m : MachineData) (w a r : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 150)
  rf : RFix D m w a st.data
  rb : RBlk m w a r st.data.dmem
  rax : st.data.regs.get64 .rax = r
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 1024
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 1024
  r15 : st.data.regs.get64 .r15 = a

/-- Back from `reserve` (200): the result's `Vec { cap: 1024, ptr: r, len: 0 }` at 16. -/
structure A200 (k D : Nat) (m : MachineData) (w a r : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 200)
  rf : RFix D m w a st.data
  rb : RBlk m w a r st.data.dmem
  hd : Hd m 16 1024 r 0 st.data.dmem
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 1024
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 1024
  r13 : st.data.regs.get64 .r13 = B m + BitVec.ofNat 64 16
  r15 : st.data.regs.get64 .r15 = a

/-- What the result loop keeps: the header, RBP, R13, R15, the spills at 56 and 64. -/
structure TFix (D : Nat) (m : MachineData) (w a r : BitVec 64) (d : MachineData) : Prop where
  rf : RFix D m w a d
  rb : RBlk m w a r d.dmem
  hd : Hd m 16 1024 r 0 d.dmem
  s56 : word d.dmem (B m + BitVec.ofNat 64 56) = r
  s64 : word d.dmem (B m + BitVec.ofNat 64 64) = BitVec.ofNat 64 1024
  rbp : d.regs.get64 .rbp = BitVec.ofNat 64 1024
  r13 : d.regs.get64 .r13 = B m + BitVec.ofNat 64 112
  r15 : d.regs.get64 .r15 = a

/-- The result loop's head (217): elements `< t` written. -/
structure L217 (k D : Nat) (m : MachineData) (w a r : BitVec 64) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 217)
  tf : TFix D m w a r st.data
  lt : t < 1024
  res : ResV m r st.data.dmem t
  rsi : st.data.regs.get64 .rsi = a + BitVec.ofNat 64 (32 * t)
  rbx : st.data.regs.get64 .rbx = r + BitVec.ofNat 64 (16 * t + 8)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (32 * (1024 - t))

/-- Back from `try_map` (221): element `t` reduced at 112. -/
structure A221 (k D : Nat) (m : MachineData) (w a r : BitVec 64) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 221)
  tf : TFix D m w a r st.data
  lt : t < 1024
  res : ResV m r st.data.dmem t
  el : ∀ h < 2, word st.data.dmem (B m + BitVec.ofNat 64 (112 + 8 * h)) = sumW m t h
  r14 : st.data.regs.get64 .r14 = a + BitVec.ofNat 64 (32 * (t + 1))
  rbx : st.data.regs.get64 .rbx = r + BitVec.ofNat 64 (16 * t + 8)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (32 * (1024 - t))

/-- Back from `free(a)` (235): the result written, the output pointer in RBX. -/
structure A235 (k D : Nat) (m : MachineData) (w r : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 235)
  nf : NFix D m st.data
  nz : ¬AllZero m
  wts : Wts m w st.data.dmem
  rb : NBlk m r 16384 st.data.dmem
  apW : Apart r 16384 w (16 * nW m)
  res : ResV m r st.data.dmem 1024
  c16 : word st.data.dmem (B m + BitVec.ofNat 64 16) = BitVec.ofNat 64 1024
  w72 : word st.data.dmem (B m + BitVec.ofNat 64 72) = w
  rbx : st.data.regs.get64 .rbx = outOf m
  r14 : st.data.regs.get64 .r14 = r
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1024

/-- Back from `free` of the weights block (244): `out` written, so the frame widened by it. -/
structure A244 (k D : Nat) (m : MachineData) (r : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 244)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  cf : CallFrame m (B m) (ws m) st.data
  fr : SameOutside m.dmem st.data.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (W D m) (Kw D + 224) q ∨
    InRange base size q ∨ m.dmem.get? q = none)
  lv : ∀ q, (m.dmem.get? q).isSome → live st.data.dmem q = live m.dmem q
  nz : ¬AllZero m
  rb : NBlk m r 16384 st.data.dmem
  res : ResV m r st.data.dmem 1024
  o0 : word st.data.dmem (outOf m) = BitVec.ofNat 64 1024
  o8 : word st.data.dmem (outOf m + BitVec.ofNat 64 8) = r
  o16 : word st.data.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 1024

end

end X86.Pilot.BS
