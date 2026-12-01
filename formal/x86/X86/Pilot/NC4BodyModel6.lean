module

public import X86.Pilot.NC4BodyStage2
public import X86.Pilot.NC4BodyWalks5

/-!
# `skip::sums`' fold body (`New_call_4`): the sums at the mixed points (stage 5)

After `block_sums` (367), for each mixed point `t` (head 381) the fold's
`sums[p] ^= at.eval([p0.sum(), p1.sum()]).mul_unreduced(tasks[task])`, `p = MIXED_POINTS[t].0`
(`crates/stable_prover/keccak_gkr/src/skip.rs`): the row's two sums as `AtS::eval`'s three words (`evW`, in the order
the binary XORs the row's words), `BitFold::fold_row` over their first `min(len, 24)` bytes (`foldN`), the unreduced
product (`mulW`, `F128::mul_unreduced`) XORed into the accumulator's slot `p` (frame `1568 + 32 p`). The task's
contribution `cF` is the XOR of its 130 products at their slots.
-/

namespace X86.Pilot.NC4BodyModel6

open X86.Sym X86.Pilot.NC4Model X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel4 X86.Pilot.NC4BodyStage2
open X86.Pilot.NC4BodyWalks5 (pe)

@[expose] public section

/-! ## The closure's `at` and `tasks` -/

/-- `&at` (closure word 16), the tasks' pointer (24) and length (32). -/
def atP (m : MachineData) : BitVec 64 := word m.dmem (fcP m + BitVec.ofNat 64 16)
def tkP (m : MachineData) : BitVec 64 := word m.dmem (fcP m + BitVec.ofNat 64 24)
def tkN (m : MachineData) : BitVec 64 := word m.dmem (fcP m + BitVec.ofNat 64 32)
/-- `at.powers`' byte tables: pointer (word 32) and count (word 40); `fold_row` reads `min(count, 24)`. -/
def tbP (m : MachineData) : BitVec 64 := word m.dmem (atP m + BitVec.ofNat 64 32)
def tbL (m : MachineData) : BitVec 64 := word m.dmem (atP m + BitVec.ofNat 64 40)
def nbN (m : MachineData) : Nat := min (tbL m).toNat 24

/-! ## The values -/

/-- Row `t`'s half `h` sum's word `e`: the XOR of its words `16 h + 2 u' + e`. -/
def rsum (ra : Nat → Nat → BitVec 64) (t h e : Nat) : BitVec 64 := xs 8 fun u => ra t (16 * h + pe u + e)

/-- `AtS::eval`'s words `[low, low >> 64 ^ high, high >> 64]` of `[low, high] = [p0.sum(), p1.sum()]`. -/
def evW (ra : Nat → Nat → BitVec 64) (t q : Nat) : BitVec 64 :=
  if q = 0 then rsum ra t 0 0 else if q = 1 then rsum ra t 1 0 ^^^ rsum ra t 0 1 else rsum ra t 1 1

/-- Their byte `b`. -/
def evB (ra : Nat → Nat → BitVec 64) (t b : Nat) : Nat := (evW ra t (b / 8)).toNat / 256 ^ (b % 8) % 256

/-- `BitFold::fold_row`'s limb `h` over the first `n` bytes: table `c`'s entry at byte `c`. -/
def foldN (m : MachineData) (ra : Nat → Nat → BitVec 64) (t h n : Nat) : BitVec 64 :=
  xs n fun c => word m.dmem (tbP m + BitVec.ofNat 64 (4096 * c + 16 * evB ra t c + 8 * h))

/-- `at.eval` of task `j`'s row `t`, limb `h`. -/
def ev (m : MachineData) (j t h : Nat) : BitVec 64 := foldN m (rowAcc m j 40) t h (nbN m)

/-- `tasks[j]`'s limb `h`. -/
def tk (m : MachineData) (j h : Nat) : BitVec 64 := word m.dmem (tkP m + BitVec.ofNat 64 (16 * j + 8 * h))

/-- `F128::mul_unreduced`'s word `e`: `[e0 ^ e2, e1 ^ (e2 << 1)]`, `e0 = a0 b0`, `e1 = a0 b1 ^ a1 b0`, `e2 = a1 b1`. -/
def mulW (a0 a1 b0 b1 : BitVec 64) (e : Nat) : BitVec 64 :=
  if e < 2 then (BitVec.clmul a0 b0 ^^^ BitVec.clmul a1 b1).extractLsb' (64 * e) 64
  else (BitVec.clmul a0 b1 ^^^ BitVec.clmul a1 b0 ^^^ BitVec.clmul a1 b1 <<< 1).extractLsb' (64 * (e - 2)) 64

/-- Turn `t`'s product, word `e`. -/
def pw (m : MachineData) (j t e : Nat) : BitVec 64 := mulW (ev m j t 0) (ev m j t 1) (tk m j 0) (tk m j 1) e

/-- The accumulator's word `w` from task `j`'s first `t` products. -/
def cAcc (m : MachineData) (j t w : Nat) : BitVec 64 := xs t fun t' => if mpP t' = w / 4 then pw m j t' (w % 4) else 0

/-- **Task `j`'s contribution**: its 130 products, each at its point's slot. -/
def cF : Cf := fun m j w => cAcc m j 130 w

/-! ## The precondition -/

/-- `at` (48 bytes) and its byte tables (4096 bytes each) data memory, not wrapping, apart from the stack and the
slots; `at` apart from the closure. -/
structure BP5 (m : MachineData) : Prop where
  aMap : Mapped m.dmem (atP m) 48
  aNw : NoWrap (atP m) 48
  aK : Apart (atP m) 48 (T0 m) 93896
  aO : Apart (atP m) 48 (outS m) (oN m)
  tMap : Mapped m.dmem (tbP m) (4096 * nbN m)
  tNw : NoWrap (tbP m) (4096 * nbN m)
  tK : Apart (tbP m) (4096 * nbN m) (T0 m) 93896
  tO : Apart (tbP m) (4096 * nbN m) (outS m) (oN m)
  af : Apart (atP m) 48 (fcP m) 40

/-- Task `j`'s: `j < tasks.len`, `tasks[j]` data memory, not wrapping, apart from the stack and the slots. -/
structure TP5 (m : MachineData) (j : Nat) : Prop where
  jlt : j < (tkN m).toNat
  eMap : Mapped m.dmem (tkP m + BitVec.ofNat 64 (16 * j)) 16
  eNw : NoWrap (tkP m + BitVec.ofNat 64 (16 * j)) 16
  eK : Apart (tkP m + BitVec.ofNat 64 (16 * j)) 16 (T0 m) 93896
  eO : Apart (tkP m + BitVec.ofNat 64 (16 * j)) 16 (outS m) (oN m)

/-! ## The points -/

/-- What every point of the sums' loop keeps. -/
structure K8 (c : Cf) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  it : It c m i st
  ge : loN m i ≤ j
  lt : j < hiN m i
  w40 : fw m st.data.dmem 40 = hiV m i
  w48 : fw m st.data.dmem 48 = bP m
  w56 : fw m st.data.dmem 56 = BitVec.ofNat 64 i
  w64 : fw m st.data.dmem 64 = BitVec.ofNat 64 (j + 1)
  w72 : fw m st.data.dmem 72 = BitVec.ofNat 64 j
  rows : ∀ t < 130, ∀ x < 32, fw m st.data.dmem (58592 + 256 * t + 8 * x) = rowAcc m j 40 t x

/-- The accumulator after the first `t` products. -/
def AccT (c : Cf) (m : MachineData) (i j t : Nat) (d : DataMem) : Prop :=
  ∀ w < 648, fw m d (1568 + 8 * w) = accV c m i (j - loN m i) w ^^^ cAcc m j t w

/-- The loop's registers: `tasks.len`, the tables, their count and `min(count, 24)`, `&tasks[j]`, `j`. -/
structure G8 (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  rax : st.data.regs.get64 .rax = tkN m
  rcx : st.data.regs.get64 .rcx = tbP m
  rdx : st.data.regs.get64 .rdx = tbL m
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (nbN m)
  rdi : st.data.regs.get64 .rdi = tkP m + BitVec.ofNat 64 (16 * j)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 j

section
variable [XHostV]

/-- Turn `t`'s head (381). -/
structure H381 (k : Nat) (c : Cf) (m : MachineData) (i j t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 381)
  k8 : K8 c m i j st
  g8 : G8 m j st
  lt : t < 130
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 t
  acc : AccT c m i j t st.data.dmem

/-- The byte loop's head (442), byte `b`: `AtS::eval`'s words at frame 6752. -/
structure H442 (k : Nat) (c : Cf) (m : MachineData) (i j t b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 442)
  k8 : K8 c m i j st
  g8 : G8 m j st
  lt : t < 130
  lb : b < nbN m
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 t
  r9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 (mpP t)
  rbx : st.data.regs.get64 .rbx = tbP m + BitVec.ofNat 64 (4096 * b)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 b
  r10 : st.data.regs.get64 .r10 = foldN m (rowAcc m j 40) t 1 b
  r11 : st.data.regs.get64 .r11 = foldN m (rowAcc m j 40) t 0 b
  wds : ∀ q < 3, fw m st.data.dmem (6752 + 8 * q) = evW (rowAcc m j 40) t q
  acc : AccT c m i j t st.data.dmem

/-- The product (460): `at.eval` in R11 (low) and R10. -/
structure H460 (k : Nat) (c : Cf) (m : MachineData) (i j t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 460)
  k8 : K8 c m i j st
  g8 : G8 m j st
  lt : t < 130
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 t
  r9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 (mpP t)
  r10 : st.data.regs.get64 .r10 = ev m j t 1
  r11 : st.data.regs.get64 .r11 = ev m j t 0
  acc : AccT c m i j t st.data.dmem

end

end

end X86.Pilot.NC4BodyModel6
