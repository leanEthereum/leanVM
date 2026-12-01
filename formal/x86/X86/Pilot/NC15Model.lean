module

public import X86.Pilot.NC15Walks
public import X86.Pilot.Block
public import X86.Pilot.FromElemZ
public import X86.Spec.CallStep
public import X86.Cfg.Tac

/-!
# `combine_rows`' fold block task: the model and the contract

The Rust (`fold_reduce` in `crates/stable_prover/parallel/src/lib.rs`, its closures in `StableProver::combine_rows`,
`crates/stable_prover/lean_vm_core/src/prover.rs`), block `b` of the task's range `s..e`: `acc = vec![ZERO; width]`
(`from_elem`), then for `i` in `block(b, n, blocks)` and each slot `t` below `min(width, acc.len())`,
`acc[t] ^= weights[i].mul_base_unreduced(rows[width i + t])`: limb `h` of weight `i` times the row word, carry-less
(`termW`), into the slot's half `h`; `out[b] = acc`. The binary reads the init closure's `width` (`wA`, the vector's
length) and the fold closure's (`wF`) through separate pointers; `combine_rows` passes one.

The closure: the init closure (0), `&n` (8), `&blocks` (16), the fold closure (24), the output (32). The fold closure:
`weights` (pointer, length), `rows` (pointer, length), `&width`.
-/

namespace X86.Pilot.NC15Model

open X86.Sym X86.Code.F.New_call_28e09140 X86.Pilot.NC15Walks X86.Alloc X86.AllocModel

@[expose] public section

def feL : Label := X86.Code.F.From_elem_454346b3.sym

/-- The XOR of `f k` for `k < n`. -/
def xs : Nat → (Nat → BitVec 64) → BitVec 64
  | 0, _ => 0
  | n + 1, f => xs n f ^^^ f n

theorem xs_zero : ∀ n, xs n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by rw [xs, xs_zero n]; exact BitVec.xor_self

/-! ## The inputs -/

def clOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 o)
/-- The init closure's `&width`, `width` (the vector's length). -/
def wAP (m : MachineData) : BitVec 64 := word m.dmem (cw m 0)
def wAW (m : MachineData) : BitVec 64 := word m.dmem (wAP m)
def wA (m : MachineData) : Nat := (wAW m).toNat
def nW (m : MachineData) : BitVec 64 := word m.dmem (cw m 8)
def bkW (m : MachineData) : BitVec 64 := word m.dmem (cw m 16)
def fc (m : MachineData) : BitVec 64 := cw m 24
def outP (m : MachineData) : BitVec 64 := cw m 32
def fw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (fc m + BitVec.ofNat 64 o)
def wP (m : MachineData) : BitVec 64 := fw m 0
def wlen (m : MachineData) : Nat := (fw m 8).toNat
def rP (m : MachineData) : BitVec 64 := fw m 16
def rlen (m : MachineData) : Nat := (fw m 24).toNat
/-- The fold closure's `&width`, `width`. -/
def wFP (m : MachineData) : BitVec 64 := fw m 32
def wFW (m : MachineData) : BitVec 64 := word m.dmem (wFP m)
def wF (m : MachineData) : Nat := (wFW m).toNat

/-- `block(b, n, blocks)`, the products wrapping. -/
def loW (m : MachineData) (b : Nat) : BitVec 64 := nW m * BitVec.ofNat 64 b / bkW m
def hiW (m : MachineData) (b : Nat) : BitVec 64 := nW m * (BitVec.ofNat 64 b + 1) / bkW m
def loT (m : MachineData) (b : Nat) : Nat := (loW m b).toNat
def hiT (m : MachineData) (b : Nat) : Nat := (hiW m b).toNat

/-- Limb `h` of weight `i`, word `t` of row `i`. -/
def wt (m : MachineData) (i h : Nat) : BitVec 64 := word m.dmem (wP m + BitVec.ofNat 64 (16 * i + 8 * h))
def row (m : MachineData) (i t : Nat) : BitVec 64 := word m.dmem (rP m + BitVec.ofNat 64 (8 * (wF m * i + t)))
/-- Word `j` of row `i`'s term in slot `t`: half `j / 2` of the product of limb `j / 2` by the row word; none past
the row. -/
def termW (m : MachineData) (i t j : Nat) : BitVec 64 :=
  if t < wF m then (BitVec.clmul (wt m i (j / 2)) (row m i t)).extractLsb' (64 * (j % 2)) 64 else 0
/-- Slot `t`'s word `j` after block `b`'s first `n` rows; after all of them. -/
def accV (m : MachineData) (b n t j : Nat) : BitVec 64 := xs n fun k => termW m (loT m b + k) t j
def slotV (m : MachineData) (b t j : Nat) : BitVec 64 := accV m b (hiT m b - loT m b) t j

/-! ## The frame -/

variable [AllocModel]

/-- The frame (region 0), the stack the task and its callees use (from `from_elem`'s window to the return address). -/
def G (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 232
def T (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 304)
/-- Output slot `b`, its vector's pointer. -/
def outE (m : MachineData) (b : Nat) : BitVec 64 := outP m + BitVec.ofNat 64 (24 * b)
def slotP (m : MachineData) (d : DataMem) (b : Nat) : BitVec 64 := word d (outE m b + BitVec.ofNat 64 8)

/-- The frame's words: the closure's, `e`, the pushes, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(16, fc m), (24, outP m), (32, cw m 16), (40, cw m 8), (48, cw m 0), (56, m.regs.get64 .rdx),
    (184, m.regs.get64 .rbx), (192, m.regs.get64 .r12), (200, m.regs.get64 .r13), (208, m.regs.get64 .r14),
    (216, m.regs.get64 .r15), (224, m.regs.get64 .rbp), (232, word m.dmem (rspOf m))]

/-- What the task may change by block `b`: the outputs before it, the registry, the stack, bytes that were not data
memory at the entry (the vectors' blocks). -/
def XT (m : MachineData) (b : Nat) (q : BitVec 64) : Prop :=
  InRange (outE m (sOf m)) (24 * (b - sOf m)) q ∨ InRange base size q ∨ InRange (T m) (stack + 304) q ∨
    m.dmem.get? q = none

variable [XHostV]

/-- A read-only input: mapped, not wrapping, apart from the stack, the outputs and the registry. -/
structure Ro (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem a n
  nw : NoWrap a n
  k : Apart a n (T m) (stack + 312)
  o : Apart a n (outE m (sOf m)) (24 * (eOf m - sOf m))
  g : Apart a n base size

/-- The precondition: the stack (`from_elem`'s window up to the return address, 16-byte aligned at the call), the
outputs of the range, apart from it and the registry; the closures, the cells they point to, `weights` and `rows`
read-only, those a walk reads together apart; DF clear. The Rust's invariants the binary's checks need: `blocks`
nonzero (`block`'s division), `32 width` within `isize::MAX` (`from_elem`), and each nonempty block's rows in
`weights` and `rows` (`weights[i]`, `rows[width i..][..width]`). -/
structure Pre (m : MachineData) : Prop where
  sp : stack + 304 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  kMap : Mapped m.dmem (T m) (stack + 312)
  kNw : NoWrap (T m) (stack + 312)
  kG : Apart (T m) (stack + 312) base size
  df : m.df = false
  oMap : Mapped m.dmem (outE m (sOf m)) (24 * (eOf m - sOf m))
  oNw : NoWrap (outE m (sOf m)) (24 * (eOf m - sOf m))
  oK : Apart (outE m (sOf m)) (24 * (eOf m - sOf m)) (T m) (stack + 312)
  oG : Apart (outE m (sOf m)) (24 * (eOf m - sOf m)) base size
  cl : Ro m (clOf m) 40
  c0 : Ro m (cw m 0) 8
  a0 : Ro m (wAP m) 8
  nC : Ro m (cw m 8) 8
  bC : Ro m (cw m 16) 8
  fC : Ro m (fc m) 40
  wC : Ro m (wFP m) 8
  wtC : Ro m (wP m) (16 * wlen m)
  rC : Ro m (rP m) (8 * rlen m)
  c0a : Apart (cw m 0) 8 (wAP m) 8
  nb : Apart (cw m 8) 8 (cw m 16) 8
  fwc : Apart (fc m) 40 (wFP m) 8
  fwt : Apart (fc m) 40 (wP m) (16 * wlen m)
  wwt : Apart (wFP m) 8 (wP m) (16 * wlen m)
  bk : bkW m ≠ 0
  n32 : 32 * wA m ≤ 9223372036854775792
  inb : ∀ b, sOf m ≤ b → b < eOf m → loT m b < hiT m b → hiT m b ≤ wlen m ∧ hiT m b * wF m ≤ rlen m

/-- A block of `n` bytes allocated since the entry, live, 16-byte aligned. -/
structure Blk (m : MachineData) (d : DataMem) (p : BitVec 64) (n : Nat) : Prop where
  ne : p ≠ 0
  al : p.toNat % 16 = 0
  nw : NoWrap p n
  map : Mapped d p n
  rg : Apart p n base size
  fresh : ∀ i < n, m.dmem.get? (p + BitVec.ofNat 64 i) = none
  lv : live d p = some n

/-- Output slot `b`: `Vec { cap: width, ptr, len: width }`, `ptr` dangling (16) for `width = 0`, else a block of its
slots, slot `t`'s words `slotV b t`. -/
structure Slot (m : MachineData) (d : DataMem) (b : Nat) : Prop where
  cap : word d (outE m b) = wAW m
  len : word d (outE m b + BitVec.ofNat 64 16) = wAW m
  z : wA m = 0 → slotP m d b = BitVec.ofNat 64 16
  blk : wA m ≠ 0 → Blk m d (slotP m d b) (32 * wA m)
  val : ∀ t < wA m, ∀ j < 4, word d (slotP m d b + BitVec.ofNat 64 (32 * t + 8 * j)) = slotV m b t j

/-- Slots `s..b` done, their blocks apart. -/
structure Done (m : MachineData) (d : DataMem) (b : Nat) : Prop where
  slot : ∀ b', sOf m ≤ b' → b' < b → Slot m d b'
  ap : ∀ b1 b2, sOf m ≤ b1 → b1 < b2 → b2 < b → wA m ≠ 0 →
    Apart (slotP m d b1) (32 * wA m) (slotP m d b2) (32 * wA m)

/-- The registry's entries at the entry's data memory as at the entry. -/
def RK (m : MachineData) (d : DataMem) : Prop := ∀ q, (m.dmem.get? q).isSome → live d q = live m.dmem q

/-- The postcondition: every output slot of the range done; every byte outside `XT` as it was; the registry's entries
at the entry's data memory kept; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  Done m m'.dmem (eOf m) ∧ SameOutside m.dmem m'.dmem (XT m (eOf m)) ∧ RK m m'.dmem ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-! ## The invariants -/

/-- What every point keeps, block `b` running or next; the registry at the entry's data memory as at the entry. -/
structure Bs (m : MachineData) (b : Nat) (d : MachineData) : Prop where
  cf : CallFrame m (G m) (ws m) d
  done : Done m d.dmem b
  frame : SameOutside m.dmem d.dmem (XT m b)
  lv : RK m d.dmem

/-- The registers every point past the entry keeps: RSP, the frame's pointers. -/
structure Rg (m : MachineData) (d : MachineData) : Prop where
  rsp : rspOf d = G m + BitVec.ofNat 64 16
  r13 : d.regs.get64 .r13 = G m + BitVec.ofNat 64 160
  r14 : d.regs.get64 .r14 = G m + BitVec.ofNat 64 112
  r15 : d.regs.get64 .r15 = G m + BitVec.ofNat 64 128

/-- Block `b`'s vector at 88 (`Vec { cap, ptr: p, len }`): its block apart from the done slots'. -/
structure Acc (m : MachineData) (b : Nat) (p : BitVec 64) (d : DataMem) : Prop where
  cap : word d (G m + BitVec.ofNat 64 88) = wAW m
  ptr : word d (G m + BitVec.ofNat 64 96) = p
  len : word d (G m + BitVec.ofNat 64 104) = wAW m
  z : wA m = 0 → p = BitVec.ofNat 64 16
  blk : wA m ≠ 0 → Blk m d p (32 * wA m)
  ap : ∀ b', sOf m ≤ b' → b' < b → wA m ≠ 0 → Apart (slotP m d b') (32 * wA m) p (32 * wA m)

/-- The vector's slots: slot `t` after `f t` rows. -/
def Vals (m : MachineData) (b : Nat) (p : BitVec 64) (d : DataMem) (f : Nat → Nat) : Prop :=
  ∀ t < wA m, ∀ j < 4, word d (p + BitVec.ofNat 64 (32 * t + 8 * j)) = accV m b (f t) t j

/-- At block `b`'s head (25). -/
structure H25 (k : Nat) (m : MachineData) (b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 25)
  ge : sOf m ≤ b
  lt : b < eOf m
  bs : Bs m b st.data
  rg : Rg m st.data
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 b

/-- Back from `from_elem` (31): the vector zeroed. -/
structure A31 (k : Nat) (m : MachineData) (b : Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 31)
  ge : sOf m ≤ b
  lt : b < eOf m
  bs : Bs m b st.data
  rg : Rg m st.data
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 b
  acc : Acc m b p st.data.dmem
  vals : Vals m b p st.data.dmem fun _ => 0

/-- What a point of block `b`'s rows keeps. -/
structure Bk (m : MachineData) (b : Nat) (p : BitVec 64) (d : MachineData) : Prop where
  ge : sOf m ≤ b
  lt : b < eOf m
  bs : Bs m b d
  rg : Rg m d
  acc : Acc m b p d.dmem
  w64 : word d.dmem (G m + BitVec.ofNat 64 64) = BitVec.ofNat 64 b

/-- Back from `block` (38). -/
structure A38 (k : Nat) (m : MachineData) (b : Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 38)
  bk : Bk m b p st.data
  rax : st.data.regs.get64 .rax = loW m b
  rdx : st.data.regs.get64 .rdx = hiW m b
  vals : Vals m b p st.data.dmem fun _ => 0

/-- What a point of a nonempty block's rows keeps: `max(lo, weights.len())` at 72, `hi` at 80, the vector in RSI and
RDI. -/
structure Rw (m : MachineData) (b : Nat) (p : BitVec 64) (d : MachineData) : Prop where
  bk : Bk m b p d
  lohi : loT m b < hiT m b
  w72 : word d.dmem (G m + BitVec.ofNat 64 72) = fw m 8
  w80 : word d.dmem (G m + BitVec.ofNat 64 80) = hiW m b
  rsi : d.regs.get64 .rsi = p
  rdi : d.regs.get64 .rdi = wAW m

/-- At row `i`'s head (48): rows `lo..i` folded. -/
structure I48 (k : Nat) (m : MachineData) (b i : Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 48)
  rw : Rw m b p st.data
  i1 : loT m b ≤ i
  i2 : i < hiT m b
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 i
  vals : Vals m b p st.data.dmem fun _ => i - loT m b

/-- The slots a row updates: `min(width, acc.len())`. -/
def nT (m : MachineData) : Nat := min (wA m) (wF m)

/-- At slot `t`'s turn of row `i` (74): slots before `t` past row `i`. -/
structure T74 (k : Nat) (m : MachineData) (b i t : Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 74)
  rw : Rw m b p st.data
  i1 : loT m b ≤ i
  i2 : i < hiT m b
  t2 : t < nT m
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 i
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 (nT m)
  r9 : st.data.regs.get64 .r9 = rP m + BitVec.ofNat 64 (8 * (wF m * i))
  r10 : st.data.regs.get64 .r10 = wt m i 0
  r11 : st.data.regs.get64 .r11 = wt m i 1
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 t
  vals : Vals m b p st.data.dmem fun t' => if t' < t then i + 1 - loT m b else i - loT m b

/-- Row `i` folded (103). -/
structure C103 (k : Nat) (m : MachineData) (b i : Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 103)
  rw : Rw m b p st.data
  i1 : loT m b ≤ i
  i2 : i < hiT m b
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 i
  vals : Vals m b p st.data.dmem fun _ => i + 1 - loT m b

/-- The block's rows folded (107). -/
structure O107 (k : Nat) (m : MachineData) (b : Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 107)
  bk : Bk m b p st.data
  vals : Vals m b p st.data.dmem fun _ => hiT m b - loT m b

end

end X86.Pilot.NC15Model
