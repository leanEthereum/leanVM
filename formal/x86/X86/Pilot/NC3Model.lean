module

public import X86.Pilot.NC3Walks
public import X86.Spec.Alloc

/-!
# `product::polynomial`'s pool task (`New_call_3`): the model, the contract and the item loop's invariants

The Rust (`map_collect` and `fold_reduce` in `crates/stable_prover/parallel/src/lib.rs`, `polynomial` in
`crates/stable_prover/keccak_gkr/src/product.rs`): for each item `i` of the task's range `s..e`, `out[i]` is the fold
over `block(i, n_tasks, blocks)` from `(Vec::new(), vec![Acc8::ZERO; 192])` of `polynomial`'s closure #1, which on its
first task allocates the bits (`vec![0; 38400]`) and XORs each task's 1536 unreduced products into the 192 `Acc8`
accumulators (6144 words). `c m j w` is word `w` of task `j`'s contribution (the fold's body, from directive 67 back
to 67 or on to 385), a parameter of this file: the contract holds for any `c` the body realizes (`BodyOk`).
`accV c m i n w` is word `w` after the item's first `n` tasks, `outV c m i w` the item's output.

The sums are a block from `posix_memalign` (32-byte aligned, 49152 bytes), the bits one from `calloc` (307200 bytes)
or dangling at 8 for an empty block; both fresh: not data memory at the entry (`NB`).
-/

namespace X86.Pilot.NC3Model

open X86.Sym X86.Alloc X86.AllocModel X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks

@[expose] public section

/-- The XOR of `f i` for `i < n`. -/
def xs : Nat → (Nat → BitVec 64) → BitVec 64
  | 0, _ => 0
  | n + 1, f => xs n f ^^^ f n

/-- A fold's contribution: word `w` of task `j`'s XOR into the sums, from the machine at the entry. -/
abbrev Cf := MachineData → Nat → Nat → BitVec 64

/-! ## The arguments -/

def clo (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
/-- Closure word `o`: `&n_tasks` (8), `&blocks` (16), the fold's closure (24), `out` (32). -/
def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (clo m + BitVec.ofNat 64 o)
def nP (m : MachineData) : BitVec 64 := cw m 8
def bP (m : MachineData) : BitVec 64 := cw m 16
def fcP (m : MachineData) : BitVec 64 := cw m 24
def outB (m : MachineData) : BitVec 64 := cw m 32
def nV (m : MachineData) : BitVec 64 := word m.dmem (nP m)
def bV (m : MachineData) : BitVec 64 := word m.dmem (bP m)

/-- `block(i, n_tasks, blocks)`, as the binary computes it (the products wrapping). -/
def loV (m : MachineData) (i : Nat) : BitVec 64 := nV m * BitVec.ofNat 64 i / bV m
def hiV (m : MachineData) (i : Nat) : BitVec 64 := nV m * (BitVec.ofNat 64 i + 1) / bV m
def loN (m : MachineData) (i : Nat) : Nat := (loV m i).toNat
def hiN (m : MachineData) (i : Nat) : Nat := (hiV m i).toNat

/-- The sums after item `i`'s first `n` tasks, and the item's output. -/
def accV (c : Cf) (m : MachineData) (i n w : Nat) : BitVec 64 := xs n fun u => c m (loN m i + u) w
def outV (c : Cf) (m : MachineData) (i w : Nat) : BitVec 64 := accV c m i (hiN m i - loN m i) w

/-- The broadcast constant's word (`.LCPI.Leaves_4f5325c5.5`). -/
def onesV : BitVec 64 := BitVec.ofNat 64 11647409

/-! ## The stack and the slots -/

def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
/-- The frame: 35584 bytes below the aligned area, RSP 32 into it. -/
def F (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 35584
/-- `out[i]` and the range's slots. -/
def slotA (m : MachineData) (i : Nat) : BitVec 64 := outB m + BitVec.ofNat 64 (48 * i)
def outS (m : MachineData) : BitVec 64 := slotA m (sOf m)
def oN (m : MachineData) : Nat := 48 * (eOf m - sOf m)

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(0, m.regs.get64 .rbx), (8, m.regs.get64 .r12), (16, m.regs.get64 .r13), (24, m.regs.get64 .r14),
    (32, m.regs.get64 .r15), (40, m.regs.get64 .rbp), (48, word m.dmem (rspOf m))]

/-- A frame word. -/
def fw (m : MachineData) (d : DataMem) (o : Nat) : BitVec 64 := word d (F m + BitVec.ofNat 64 o)

section
variable [AllocModel]

/-- The stack below the return address, the callees' frames (the allocator's `stack` and 8192 bytes) included. -/
def KN : Nat := stack + 43856
def T0 (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 KN

/-- A block fresh since `d0`: nonnull, not wrapping, data memory, apart from the registry, no byte data memory in
`d0`. -/
structure NB (d0 d : DataMem) (p : BitVec 64) (n : Nat) : Prop where
  ne : p ≠ 0
  nw : NoWrap p n
  map : Mapped d p n
  rg : Apart p n base size
  fresh : ∀ b < n, d0.get? (p + BitVec.ofNat 64 b) = none

/-- An item's output in `d`: `out[i] = (bits, sums)`, the bits `(0, 8, 0)` for an empty block, else `(38400, p,
38400)` for a fresh block `p` of 307200 bytes; the sums `(192, q, 192)` for a fresh 32-byte aligned block `q` of
49152 bytes holding `outV`. -/
structure OutOk (c : Cf) (m : MachineData) (i : Nat) (d : DataMem) : Prop where
  w24 : word d (slotA m i + BitVec.ofNat 64 24) = 192
  w40 : word d (slotA m i + BitVec.ofNat 64 40) = 192
  len : word d (slotA m i + BitVec.ofNat 64 16) = word d (slotA m i)
  bits : (hiN m i ≤ loN m i ∧ word d (slotA m i) = 0 ∧ word d (slotA m i + BitVec.ofNat 64 8) = 8) ∨
    (loN m i < hiN m i ∧ word d (slotA m i) = 38400 ∧ NB m.dmem d (word d (slotA m i + BitVec.ofNat 64 8)) 307200)
  sums : NB m.dmem d (word d (slotA m i + BitVec.ofNat 64 32)) 49152
  sal : (word d (slotA m i + BitVec.ofNat 64 32)).toNat % 32 = 0
  sv : ∀ w < 6144, word d (word d (slotA m i + BitVec.ofNat 64 32) + BitVec.ofNat 64 (8 * w)) = outV c m i w

/-- Written by items `s .. i`: their slots, the stack, the registry and bytes that were not data memory. -/
def Wr (m : MachineData) (i : Nat) (q : BitVec 64) : Prop :=
  InRange (outS m) (48 * (i - sOf m)) q ∨ InRange (T0 m) KN q ∨ InRange base size q ∨ m.dmem.get? q = none

/-- Written within an item from `d0`: the stack, the registry and bytes that were not data memory in `d0`. -/
def Y (m : MachineData) (d0 : DataMem) (q : BitVec 64) : Prop :=
  InRange (T0 m) KN q ∨ InRange base size q ∨ d0.get? q = none

section
variable [XHostV]

/-- The broadcast constant's address. -/
def ONES : BitVec 64 := (Labels.label onesL).toBitVec

/-- The precondition of the item loop: the stack, the closure, `n_tasks`, `blocks`, the slots and the constant data
memory, not wrapping, apart as the Rust's borrows are; the registry apart from what is written and from `n_tasks` and
`blocks`; `blocks` nonzero; DF clear. The fold's body adds its own (`BodyOk`'s `BP`). -/
structure Pre (m : MachineData) : Prop where
  bPos : bV m ≠ 0
  kLo : KN ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T0 m) (KN + 8)
  kNw : NoWrap (T0 m) (KN + 8)
  df : m.df = false
  cMap : Mapped m.dmem (clo m) 40
  cNw : NoWrap (clo m) 40
  nMap : Mapped m.dmem (nP m) 8
  nNw : NoWrap (nP m) 8
  bMap : Mapped m.dmem (bP m) 8
  bNw : NoWrap (bP m) 8
  oMap : Mapped m.dmem (outS m) (oN m)
  oNw : NoWrap (outS m) (oN m)
  lMap : Mapped m.dmem ONES 8
  lNw : NoWrap ONES 8
  lV : word m.dmem ONES = onesV
  oK : Apart (outS m) (oN m) (T0 m) (KN + 8)
  cK : Apart (clo m) 40 (T0 m) (KN + 8)
  nK : Apart (nP m) 8 (T0 m) (KN + 8)
  bK : Apart (bP m) 8 (T0 m) (KN + 8)
  lK : Apart ONES 8 (T0 m) (KN + 8)
  lC : Apart ONES 8 (clo m) 40
  cO : Apart (clo m) 40 (outS m) (oN m)
  nO : Apart (nP m) 8 (outS m) (oN m)
  bO : Apart (bP m) 8 (outS m) (oN m)
  nb : Apart (nP m) 8 (bP m) 8
  gK : Apart base size (T0 m) (KN + 8)
  gO : Apart base size (outS m) (oN m)
  gN : Apart base size (nP m) 8
  gB : Apart base size (bP m) 8

/-- The postcondition: `out[i]` for each item of the range; nothing written but the slots, the stack below the return
address, the registry and bytes that were not data memory; the callee-saved registers kept. -/
def Post (c : Cf) (m m' : MachineData) : Prop :=
  (∀ i, sOf m ≤ i → i < eOf m → OutOk c m i m'.dmem) ∧ SameOutside m.dmem m'.dmem (Wr m (eOf m)) ∧ Saved m m'

def Ret (c : Cf) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post c m st.data

/-! ## The invariants -/

/-- What every point after the prologue keeps: RBP, RBX, R13, R14, the caller's words, the prologue's frame words. -/
structure Fx (m : MachineData) (st : MachineState) : Prop where
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  rbx : st.data.regs.get64 .rbx = F m + BitVec.ofNat 64 480
  r13 : st.data.regs.get64 .r13 = F m + BitVec.ofNat 64 544
  r14 : st.data.regs.get64 .r14 = F m + BitVec.ofNat 64 512
  cf : CallFrame m (SA m) (ws m) st.data
  c88 : fw m st.data.dmem 88 = fcP m
  c112 : fw m st.data.dmem 112 = outB m
  c120 : fw m st.data.dmem 120 = bP m
  c128 : fw m st.data.dmem 128 = nP m
  c136 : fw m st.data.dmem 136 = m.regs.get64 .rdx
  c448 : ∀ t < 4, fw m st.data.dmem (448 + 8 * t) = onesV

/-- Items `s .. i` done, nothing else written. -/
structure Dn (c : Cf) (m : MachineData) (i : Nat) (d : DataMem) : Prop where
  done : ∀ i', sOf m ≤ i' → i' < i → OutOk c m i' d
  frame : SameOutside m.dmem d (Wr m i)

/-- The sums at `p` after `n` tasks of item `i`. -/
def Acc (c : Cf) (m : MachineData) (i n : Nat) (d : DataMem) (p : BitVec 64) : Prop :=
  ∀ w < 6144, word d (p + BitVec.ofNat 64 (8 * w)) = accV c m i n w

/-- Item `i` under way from `d0`, the memory at its head: the items before it done in `d0`, then only the stack, the
registry and bytes fresh since `d0` written. -/
structure It (c : Cf) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  ge : sOf m ≤ i
  lt : i < eOf m
  rsp : rspOf st.data = F m + BitVec.ofNat 64 32
  fx : Fx m st
  w72 : fw m st.data.dmem 72 = BitVec.ofNat 64 i
  dn : Dn c m i d0
  k0 : Kept m.dmem d0
  kd : Kept d0 st.data.dmem
  fr : SameOutside d0 st.data.dmem (Y m d0)

/-- The item's sums block `sp`: fresh since `d0`, 32-byte aligned, after `n` tasks. -/
structure Sums (c : Cf) (m : MachineData) (i n : Nat) (d0 d : DataMem) (sp : BitVec 64) : Prop where
  nb : NB d0 d sp 49152
  al : sp.toNat % 32 = 0
  acc : Acc c m i n d sp

/-- The bits in a task: none (capacity 0, dangling at 8), or a fresh block of 307200 bytes apart from the sums. -/
def BitsIn (d0 d : DataMem) (bc bp sp : BitVec 64) : Prop :=
  (bc = 0 ∧ bp = 8) ∨ (bc = 38400 ∧ NB d0 d bp 307200 ∧ Apart bp 307200 sp 49152)

/-- The bits after the fold: none for an empty block, else the block. -/
def BitsOut (m : MachineData) (i : Nat) (d0 d : DataMem) (bc bp sp : BitVec 64) : Prop :=
  (hiN m i ≤ loN m i ∧ bc = 0 ∧ bp = 8) ∨
    (loN m i < hiN m i ∧ bc = 38400 ∧ NB d0 d bp 307200 ∧ Apart bp 307200 sp 49152)

/-- An item's head (36). -/
structure H36 (k : Nat) (c : Cf) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 36)
  it : It c m i st.data.dmem st

/-- Back from `posix_memalign` (43): the sums' block in the slot. -/
structure A43 (k : Nat) (c : Cf) (m : MachineData) (i : Nat) (d0 : DataMem) (sp : BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 43)
  it : It c m i d0 st
  rax : (st.data.regs.get64 .rax).toNat % 2 ^ 32 = 0
  slot : fw m st.data.dmem 10984 = sp
  nb : NB d0 st.data.dmem sp 49152
  al : sp.toNat % 32 = 0

/-- Back from `memset` (52): the sums zero. -/
structure A52 (k : Nat) (c : Cf) (m : MachineData) (i : Nat) (d0 : DataMem) (sp : BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 52)
  it : It c m i d0 st
  w80 : fw m st.data.dmem 80 = sp
  sums : Sums c m i 0 d0 st.data.dmem sp

/-- Back from `block` (58). -/
structure A58 (k : Nat) (c : Cf) (m : MachineData) (i : Nat) (d0 : DataMem) (sp : BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 58)
  it : It c m i d0 st
  w80 : fw m st.data.dmem 80 = sp
  sums : Sums c m i 0 d0 st.data.dmem sp
  rax : st.data.regs.get64 .rax = loV m i
  rdx : st.data.regs.get64 .rdx = hiV m i

/-- Task `j`'s head (67), the fold's body's entry: RCX `j`, R15 the bits' length; the bits, the sums and the block's
end in the frame. -/
structure T67 (k : Nat) (c : Cf) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bc bp : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 67)
  it : It c m i d0 st
  ge : loN m i ≤ j
  lt : j < hiN m i
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 j
  r15 : st.data.regs.get64 .r15 = bc
  w56 : fw m st.data.dmem 56 = bp
  w64 : fw m st.data.dmem 64 = bc
  w80 : fw m st.data.dmem 80 = sp
  w144 : fw m st.data.dmem 144 = hiV m i
  sums : Sums c m i (j - loN m i) d0 st.data.dmem sp
  bits : BitsIn d0 st.data.dmem bc bp sp

/-- The fold done (385): R15 the bits' length, the bits and the sums in the frame. -/
structure A385 (k : Nat) (c : Cf) (m : MachineData) (i : Nat) (d0 : DataMem) (sp bc bp : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 385)
  it : It c m i d0 st
  r15 : st.data.regs.get64 .r15 = bc
  w56 : fw m st.data.dmem 56 = bp
  w64 : fw m st.data.dmem 64 = bc
  w80 : fw m st.data.dmem 80 = sp
  sums : Sums c m i (hiN m i - loN m i) d0 st.data.dmem sp
  bits : BitsOut m i d0 st.data.dmem bc bp sp

/-- The exit (403): every item done. -/
structure X403 (k : Nat) (c : Cf) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 403)
  rsp : rspOf st.data = F m + BitVec.ofNat 64 32
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  cf : CallFrame m (SA m) (ws m) st.data
  dn : Dn c m (eOf m) st.data.dmem

/-- **The fold's body**, from task `j`'s head to the next task's or past the block's last, under its own precondition
`BP`: the hypothesis the item loop's contract takes. -/
def BodyOk (k : Nat) (c : Cf) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ i j d0 sp bc bp st, T67 k c m i j d0 sp bc bp st →
    Eventually (stepX) (fun st' => (∃ bc' bp', T67 k c m i (j + 1) d0 sp bc' bp' st') ∨
      ∃ bc' bp', A385 k c m i d0 sp bc' bp' st') st

end

end

end

end X86.Pilot.NC3Model
