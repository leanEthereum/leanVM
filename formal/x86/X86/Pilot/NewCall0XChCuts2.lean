module

public import X86.Pilot.NewCall0XChCuts

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop (241 to 1334), the cuts (2)

Round `f` with `n` running chains (`run`), their block at frame 32 (`RB`), R13 its end: the inputs' loop at 425
(input `k`: `spec_extend` of the public parameter, back at 442, of the address, back at 453, of the payload at 2240,
back at 457; the vector at 96, `DV`); `__rust_alloc(32 n)` back at 474; its zero fill at 478; `hash_many` back at 317
(317e when none ran); `free` of the inputs back at 321; `__rust_alloc(16 n)` back at 329; the digests' copy at 334;
`free` of the hashes back at 367; the scatter at 374, done at 388; `free` of the digests back at 393.
-/

namespace X86.Pilot.NewCall0XChCuts

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XChModel

@[expose] public section

/-- Running chain `k` of round `f`. -/
abbrev rc (m : MachineData) (i f k : Nat) : Nat := (run m i f).getD k 0

/-- The round's count. -/
abbrev nR (m : MachineData) (i f : Nat) : Nat := (run m i f).length

theorem nR_le (m : MachineData) (i f : Nat) : nR m i f ≤ 58 := runJ_length_le m i f 58

/-- The running chains' block. -/
abbrev pR (m : MachineData) (d : DataMem) : BitVec 64 := word d (SP m + BitVec.ofNat 64 32)
abbrev cR (m : MachineData) (d : DataMem) : Nat := (word d (SP m + BitVec.ofNat 64 40)).toNat

/-- Round `f`'s payload of running chain `c`: its value, its index as `u128`. -/
def payB (m : MachineData) (i f c : Nat) : List UInt8 := chAt m i c f ++ u128B c

section
variable [AllocModel] [XHost]

/-- **The inputs' vector at 96** holds `bs`, its block allocated since `d0`, apart from the running chains'. -/
structure DV (m : MachineData) (i : Nat) (d0 d : DataMem) (bs : List UInt8) : Prop where
  va : VecAt d (SP m + BitVec.ofNat 64 96) 1
  len : lenAt d (SP m + BitVec.ofNat 64 96) = bs.length
  pos : capAt d (SP m + BitVec.ofNat 64 96) ≠ 0
  blk : OB m i d0 d (ptrAt d (SP m + BitVec.ofNat 64 96)) (capAt d (SP m + BitVec.ofNat 64 96) * 1)
  sep : Apart (ptrAt d (SP m + BitVec.ofNat 64 96)) (capAt d (SP m + BitVec.ofNat 64 96) * 1) (pR m d) (cR m d * 8)
  bytes : bytesOf d (ptrAt d (SP m + BitVec.ofNat 64 96)) bs.length = bs

/-- Round `f`'s digests `0 .. k` at `p`, `w` bytes apart (16 of each). -/
def DgAt (m : MachineData) (i f : Nat) (d : DataMem) (p : BitVec 64) (w k : Nat) : Prop :=
  ∀ k' < k, bytesOf d (p + BitVec.ofNat 64 (w * k')) 16 = chAt m i (rc m i f k') (f + 1)

/-- What the cuts from 425 to 374 keep: frame 48, R13 the running chains' end, their block. -/
structure YR (m : MachineData) (i : Nat) (d0 : DataMem) (f : Nat) (st : MachineState) : Prop where
  yb : YB m i d0 f st
  f48 : F48 m st.data.dmem f
  r13 : st.data.regs.get64 .r13 = pR m st.data.dmem + BitVec.ofNat 64 (8 * nR m i f)
  ne : run m i f ≠ []
  rb : RB m i d0 st.data.dmem (run m i f)

/-! ## The inputs -/

/-- **The inputs' loop** (425) at running chain `k`: the vector at 96 the first `k` inputs; R15 the running chains'
element `k`, R12 eight times those left, RBX the step's tweak byte, R14 below 58. -/
structure Y425 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f k' : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 425)
  yr : YR m i d0 f st
  r14 : (st.data.regs.get64 .r14).toNat < 58
  ends : EAt m st.data.dmem fun c => chAt m i c f
  lt : k' < nR m i f
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (1 + 32 * f)
  r15 : st.data.regs.get64 .r15 = pR m st.data.dmem + BitVec.ofNat 64 (8 * k')
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (8 * (nR m i f - k'))
  dv : DV m i d0 st.data.dmem (datB m i f k')

/-- **Back from appending the public parameter** (442): the payload at 2240, RBP 96. -/
structure Y442 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f k' : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 442)
  yr : YR m i d0 f st
  r14 : (st.data.regs.get64 .r14).toNat < 58
  ends : EAt m st.data.dmem fun c => chAt m i c f
  lt : k' < nR m i f
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (1 + 32 * f)
  r15 : st.data.regs.get64 .r15 = pR m st.data.dmem + BitVec.ofNat 64 (8 * (k' + 1))
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (8 * (nR m i f - k'))
  rbp : st.data.regs.get64 .rbp = SP m + BitVec.ofNat 64 96
  pay : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 2240) 32 = payB m i f (rc m i f k')
  dv : DV m i d0 st.data.dmem (datB m i f k' ++ ppB m.dmem (xT m i))

/-- **Back from appending the address** (453). -/
structure Y453 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f k' : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 453)
  yr : YR m i d0 f st
  r14 : (st.data.regs.get64 .r14).toNat < 58
  ends : EAt m st.data.dmem fun c => chAt m i c f
  lt : k' < nR m i f
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (1 + 32 * f)
  r15 : st.data.regs.get64 .r15 = pR m st.data.dmem + BitVec.ofNat 64 (8 * (k' + 1))
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (8 * (nR m i f - k'))
  rbp : st.data.regs.get64 .rbp = SP m + BitVec.ofNat 64 96
  pay : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 2240) 32 = payB m i f (rc m i f k')
  dv : DV m i d0 st.data.dmem (datB m i f k' ++ ppB m.dmem (xT m i) ++
    addrT (UInt8.ofNat (1 + 32 * f)) (WotsMessageDigest.layerHi (BitVec.ofNat 64 0)) (BitVec.ofNat 64 (eN m i)))

/-- **Back from appending the payload** (457): the first `k + 1` inputs. -/
structure Y457 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f k' : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 457)
  yr : YR m i d0 f st
  r14 : (st.data.regs.get64 .r14).toNat < 58
  ends : EAt m st.data.dmem fun c => chAt m i c f
  lt : k' < nR m i f
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (1 + 32 * f)
  r15 : st.data.regs.get64 .r15 = pR m st.data.dmem + BitVec.ofNat 64 (8 * (k' + 1))
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (8 * (nR m i f - k'))
  dv : DV m i d0 st.data.dmem (datB m i f (k' + 1))

/-! ## The hash -/

/-- What the cuts from 474 to 317 keep: the inputs complete (their block RBX, its size at 56, their length at 128),
R12 `n`, R14 below 58. -/
structure YD (m : MachineData) (i : Nat) (d0 : DataMem) (f : Nat) (st : MachineState) : Prop where
  yr : YR m i d0 f st
  r14 : (st.data.regs.get64 .r14).toNat < 58
  ends : EAt m st.data.dmem fun c => chAt m i c f
  dv : DV m i d0 st.data.dmem (datB m i f (nR m i f))
  rbx : st.data.regs.get64 .rbx = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 96)
  w56 : word st.data.dmem (SP m + BitVec.ofNat 64 56) = word st.data.dmem (SP m + BitVec.ofNat 64 96)
  w128 : word st.data.dmem (SP m + BitVec.ofNat 64 128) = BitVec.ofNat 64 (64 * nR m i f)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (nR m i f)

/-- **Back from `__rust_alloc(32 n)`** (474): RAX the hashes' block, RBP `32 n`. -/
structure Y474 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 474)
  yd : YD m i d0 f st
  zt : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 2240) 32 = List.replicate 32 0
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (32 * nR m i f)
  nz : st.data.regs.get64 .rax ≠ 0
  blk : OB m i d0 st.data.dmem (st.data.regs.get64 .rax) (32 * nR m i f)
  sepD : Apart (st.data.regs.get64 .rax) (32 * nR m i f) (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 96))
    (capAt st.data.dmem (SP m + BitVec.ofNat 64 96) * 1)
  sepR : Apart (st.data.regs.get64 .rax) (32 * nR m i f) (pR m st.data.dmem) (cR m st.data.dmem * 8)

/-- **The zero fill** (478) at hash `o`: R15 the hashes' block, its first `32 o` bytes zero, RAX `32 o`. -/
structure Y478 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f o : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 478)
  yd : YD m i d0 f st
  zt : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 2240) 32 = List.replicate 32 0
  lt : o < nR m i f
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (32 * nR m i f)
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (32 * o)
  blk : OB m i d0 st.data.dmem (st.data.regs.get64 .r15) (32 * nR m i f)
  sepD : Apart (st.data.regs.get64 .r15) (32 * nR m i f) (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 96))
    (capAt st.data.dmem (SP m + BitVec.ofNat 64 96) * 1)
  sepR : Apart (st.data.regs.get64 .r15) (32 * nR m i f) (pR m st.data.dmem) (cR m st.data.dmem * 8)
  zero : bytesOf st.data.dmem (st.data.regs.get64 .r15) (32 * o) = List.replicate (32 * o) 0

/-- **Back from `hash_many`** (317): the round's digests at R15, 32 bytes apart; RBP the running chains' capacity. -/
structure Y317 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 317)
  yd : YD m i d0 f st
  rbp : st.data.regs.get64 .rbp = word st.data.dmem (SP m + BitVec.ofNat 64 40)
  blk : OB m i d0 st.data.dmem (st.data.regs.get64 .r15) (32 * nR m i f)
  sepD : Apart (st.data.regs.get64 .r15) (32 * nR m i f) (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 96))
    (capAt st.data.dmem (SP m + BitVec.ofNat 64 96) * 1)
  sepR : Apart (st.data.regs.get64 .r15) (32 * nR m i f) (pR m st.data.dmem) (cR m st.data.dmem * 8)
  dg : DgAt m i f st.data.dmem (st.data.regs.get64 .r15) 32 (nR m i f)

/-- **Back from `hash_many` with no chain running** (317): R12, RBP, frame 56 zero, R14 58. -/
structure Y317e (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 317)
  yb : YB m i d0 f st
  ends : EAt m st.data.dmem fun c => chAt m i c f
  f48 : F48 m st.data.dmem f
  r12 : st.data.regs.get64 .r12 = 0
  rbp : st.data.regs.get64 .rbp = 0
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 58
  w56 : word st.data.dmem (SP m + BitVec.ofNat 64 56) = 0
  none : ∀ c < 58, f < dg m i c

/-! ## The digests and the scatter -/

/-- What the cuts from 321 to 334 keep: the digests at R15 (its block apart from the running chains'), R12 `n`, R14
below 58. -/
structure YH (m : MachineData) (i : Nat) (d0 : DataMem) (f : Nat) (st : MachineState) : Prop where
  yr : YR m i d0 f st
  r14 : (st.data.regs.get64 .r14).toNat < 58
  ends : EAt m st.data.dmem fun c => chAt m i c f
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (nR m i f)
  blk : OB m i d0 st.data.dmem (st.data.regs.get64 .r15) (32 * nR m i f)
  sepR : Apart (st.data.regs.get64 .r15) (32 * nR m i f) (pR m st.data.dmem) (cR m st.data.dmem * 8)
  dg : DgAt m i f st.data.dmem (st.data.regs.get64 .r15) 32 (nR m i f)

/-- **Back from freeing the inputs** (321): RBP the running chains' capacity. -/
structure Y321 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 321)
  yh : YH m i d0 f st
  rbp : st.data.regs.get64 .rbp = word st.data.dmem (SP m + BitVec.ofNat 64 40)

/-- **Back from `__rust_alloc(16 n)`** (329): RAX the digests' block. -/
structure Y329 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 329)
  yh : YH m i d0 f st
  nz : st.data.regs.get64 .rax ≠ 0
  gblk : OB m i d0 st.data.dmem (st.data.regs.get64 .rax) (16 * nR m i f)
  sepH : Apart (st.data.regs.get64 .rax) (16 * nR m i f) (st.data.regs.get64 .r15) (32 * nR m i f)
  sepG : Apart (st.data.regs.get64 .rax) (16 * nR m i f) (pR m st.data.dmem) (cR m st.data.dmem * 8)

/-- **The digests' copy** (334) at digest `k'`: RBX the digests' block, the first `k'` copied, RAX `16 k'`, RCX the
count left. -/
structure Y334 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f k' : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 334)
  yh : YH m i d0 f st
  lt : k' < nR m i f
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (16 * k')
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (nR m i f - k')
  gblk : OB m i d0 st.data.dmem (st.data.regs.get64 .rbx) (16 * nR m i f)
  sepH : Apart (st.data.regs.get64 .rbx) (16 * nR m i f) (st.data.regs.get64 .r15) (32 * nR m i f)
  sepG : Apart (st.data.regs.get64 .rbx) (16 * nR m i f) (pR m st.data.dmem) (cR m st.data.dmem * 8)
  cp : DgAt m i f st.data.dmem (st.data.regs.get64 .rbx) 16 k'

/-- What the cuts from 367 to 388 keep: the digests at RBX (16 bytes apart, their block apart from the running
chains'), RBP `n`. -/
structure YG (m : MachineData) (i : Nat) (d0 : DataMem) (f : Nat) (st : MachineState) : Prop where
  yr : YR m i d0 f st
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (nR m i f)
  gblk : OB m i d0 st.data.dmem (st.data.regs.get64 .rbx) (16 * nR m i f)
  sepG : Apart (st.data.regs.get64 .rbx) (16 * nR m i f) (pR m st.data.dmem) (cR m st.data.dmem * 8)
  cp : DgAt m i f st.data.dmem (st.data.regs.get64 .rbx) 16 (nR m i f)

/-- **Back from freeing the hashes** (367): R12 `n`, R14 below 58. -/
structure Y367 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 367)
  yg : YG m i d0 f st
  r14 : (st.data.regs.get64 .r14).toNat < 58
  ends : EAt m st.data.dmem fun c => chAt m i c f
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (nR m i f)

/-- **The scatter** (374) at digest `k'`: the first `k'` back in the ends; RAX `16 k'`, RCX the running chains'
element `k'`, R12 `16 n`, R14 their block. -/
structure Y374 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f k' : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 374)
  yg : YG m i d0 f st
  ends : EAt m st.data.dmem (endsK m i f k')
  lt : k' < nR m i f
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (16 * k')
  rcx : st.data.regs.get64 .rcx = pR m st.data.dmem + BitVec.ofNat 64 (8 * k')
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (16 * nR m i f)
  r14v : st.data.regs.get64 .r14 = pR m st.data.dmem

/-- **The scatter done** (388): the ends round `f + 1`'s values. -/
structure Y388 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 388)
  yb : YB m i d0 f st
  ends : EAt m st.data.dmem fun c => chAt m i c (f + 1)
  f48 : F48 m st.data.dmem f
  ne : run m i f ≠ []
  rb : RB m i d0 st.data.dmem (run m i f)
  r14v : st.data.regs.get64 .r14 = pR m st.data.dmem
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (nR m i f)
  gblk : OB m i d0 st.data.dmem (st.data.regs.get64 .rbx) (16 * nR m i f)
  sepG : Apart (st.data.regs.get64 .rbx) (16 * nR m i f) (pR m st.data.dmem) (cR m st.data.dmem * 8)

/-- **Back from freeing the digests** (393). -/
structure Y393 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 393)
  yb : YB m i d0 f st
  ends : EAt m st.data.dmem fun c => chAt m i c (f + 1)
  f48 : F48 m st.data.dmem f
  ne : run m i f ≠ []
  rb : RB m i d0 st.data.dmem (run m i f)
  r14v : st.data.regs.get64 .r14 = pR m st.data.dmem

end

end

end X86.Pilot.NewCall0XChCuts
