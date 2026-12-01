module

public import X86.Pilot.NewCall0XChModel

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop (241 to 1334), the cuts (1)

`NewCall0XComp.SCh` split at the loop heads and after each call (one call per walk), round `f` (RBX, frame 48 its
successor). What every cut keeps is `YB` (`XH` with the streams `hs0`, the tuple's words, the codeword and its digits
at 256 and 896). The ends at 1216 are round `f`'s values (`chAt`) until the scatter (`endsK`). A block the round
allocates is `OB`: allocated since `d0`, apart from the hints' blocks.

Round `f` (asm indices): the outer head 242; the digit scan 247 (to `malloc(32)` at the first running chain, back at
256, or none running: 292); the running chains' collection at 268 (`grow_amortized` back at 283), done at 342;
`__rust_alloc(64 n)` back at 355; this file. The batch's inputs, its hash and the scatter: `NewCall0XChCuts2`.
-/

namespace X86.Pilot.NewCall0XChCuts

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XChModel

@[expose] public section

/-- `u64`s `es` at `p`. -/
def U64s (d : DataMem) (p : BitVec 64) (es : List Nat) : Prop :=
  ∀ k < es.length, word d (p + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 (es.getD k 0)

section
variable [AllocModel] [XHostV]

/-- The hints' blocks. -/
def HB (m : MachineData) (i : Nat) (d : DataMem) : List (BitVec 64 × Nat) :=
  hBlksOf d (SP m + BitVec.ofNat 64 176) (hs0 m.dmem (xT m i))

/-- **A block of the round**: allocated since `d0`, apart from the hints' blocks. -/
def OB (m : MachineData) (i : Nat) (d0 d : DataMem) (p : BitVec 64) (n : Nat) : Prop :=
  FB d0 d p n ∧ ∀ x ∈ HB m i d, x.2 ≠ 0 → Apart p n x.1 x.2

/-- **The running chains' vector at 2240** holds `es`, its block allocated since `d0`. -/
structure RV (m : MachineData) (i : Nat) (d0 d : DataMem) (es : List Nat) : Prop where
  va : VecAt d (SP m + BitVec.ofNat 64 2240) 8
  len : lenAt d (SP m + BitVec.ofNat 64 2240) = es.length
  pos : capAt d (SP m + BitVec.ofNat 64 2240) ≠ 0
  blk : OB m i d0 d (ptrAt d (SP m + BitVec.ofNat 64 2240)) (capAt d (SP m + BitVec.ofNat 64 2240) * 8)
  els : U64s d (ptrAt d (SP m + BitVec.ofNat 64 2240)) es

/-- **The running chains' block, its header at 32 and 40** (from 342 on): `es`, its block allocated since `d0`. -/
structure RB (m : MachineData) (i : Nat) (d0 d : DataMem) (es : List Nat) : Prop where
  le : es.length ≤ (word d (SP m + BitVec.ofNat 64 40)).toNat
  pos : (word d (SP m + BitVec.ofNat 64 40)).toNat ≠ 0
  fit : (word d (SP m + BitVec.ofNat 64 40)).toNat * 8 < 2 ^ 63
  blk : OB m i d0 d (word d (SP m + BitVec.ofNat 64 32)) ((word d (SP m + BitVec.ofNat 64 40)).toNat * 8)
  els : U64s d (word d (SP m + BitVec.ofNat 64 32)) es

/-- **What every cut of the loop keeps**: the streams `hs0` at 176, the tuple's words, the bottom digest a codeword
(its tag at 80), its digits at 256 and 896; round `f` below 3. -/
structure YB (m : MachineData) (i : Nat) (d0 : DataMem) (f : Nat) (st : MachineState) : Prop where
  xh : XH m i d0 (hs0 m.dmem (xT m i)) st
  ws : WordsAt st.data.dmem (SP m) (tbF m i)
  ok : WotsCodeword.isCodeword (dgB m.dmem (xT m i)) = true
  tag : st.data.dmem.get? (SP m + BitVec.ofNat 64 80) = some 1
  cw1 : CwAt st.data.dmem (SP m + BitVec.ofNat 64 256) (dgB m.dmem (xT m i))
  cw2 : CwAt st.data.dmem (SP m + BitVec.ofNat 64 896) (dgB m.dmem (xT m i))
  lt : f < 3

/-- The ends at 1216: chain `c`'s value `v c`. -/
abbrev EAt (m : MachineData) (d : DataMem) (v : Nat → List UInt8) : Prop :=
  DsAt d (SP m + BitVec.ofNat 64 1216) 58 v

/-- Frame 48: round `f`'s successor. -/
abbrev F48 (m : MachineData) (d : DataMem) (f : Nat) : Prop :=
  word d (SP m + BitVec.ofNat 64 48) = BitVec.ofNat 64 (f + 1)

/-! ## The cuts -/

/-- **The outer head** (242) at round `f`: the ends round `f`'s values. -/
structure Y242 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 242)
  yb : YB m i d0 f st
  ends : EAt m st.data.dmem fun c => chAt m i c f
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 f

/-- **The digit scan** (247) at chain `j`: none of the first `j` running; R13 `j`, RAX 0. -/
structure Y247 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 247)
  yb : YB m i d0 f st
  ends : EAt m st.data.dmem fun c => chAt m i c f
  f48 : F48 m st.data.dmem f
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 f
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 j
  rax : st.data.regs.get64 .rax = 0
  le : j ≤ 58
  scan : ∀ c < j, f < dg m i c

/-- **No chain running** (292): R14 58, RAX 0. -/
structure Y292 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 292)
  yb : YB m i d0 f st
  ends : EAt m st.data.dmem fun c => chAt m i c f
  f48 : F48 m st.data.dmem f
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 f
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 58
  rax : st.data.regs.get64 .rax = 0
  none : ∀ c < 58, f < dg m i c

/-- **Back from `malloc(32)`** (256) at the first running chain `j`: RAX the block, R13 `j + 1`, R14 `j`. -/
structure Y256 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 256)
  yb : YB m i d0 f st
  ends : EAt m st.data.dmem fun c => chAt m i c f
  f48 : F48 m st.data.dmem f
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 f
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (j + 1)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 j
  lt : j < 58
  hd : dg m i j ≤ f
  scan : ∀ c < j, f < dg m i c
  nz : st.data.regs.get64 .rax ≠ 0
  blk : OB m i d0 st.data.dmem (st.data.regs.get64 .rax) 32

/-- **The collection** (268) at chain `j`: the vector at 2240 the running chains among the first `j` (nonempty),
R15 their count, R12 eight times it, RAX the block, RCX 58, R13 `j`, R14 the first (below 58). -/
structure Y268 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 268)
  yb : YB m i d0 f st
  ends : EAt m st.data.dmem fun c => chAt m i c f
  f48 : F48 m st.data.dmem f
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 f
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 j
  r14 : (st.data.regs.get64 .r14).toNat < 58
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 58
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (runJ m i f j).length
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (8 * (runJ m i f j).length)
  rax : st.data.regs.get64 .rax = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 2240)
  le : j ≤ 58
  ne : runJ m i f j ≠ []
  rv : RV m i d0 st.data.dmem (runJ m i f j)

/-- **Back from `grow_amortized`** (283) at running chain `j`: the vector with room, RAX `Ok`, RBP `j`. -/
structure Y283 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 283)
  yb : YB m i d0 f st
  ends : EAt m st.data.dmem fun c => chAt m i c f
  f48 : F48 m st.data.dmem f
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 f
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (j + 1)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 j
  r14 : (st.data.regs.get64 .r14).toNat < 58
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (runJ m i f j).length
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (8 * (runJ m i f j).length)
  rax : st.data.regs.get64 .rax = BitVec.allOnes 64
  lt : j < 58
  hd : dg m i j ≤ f
  ne : runJ m i f j ≠ []
  rv : RV m i d0 st.data.dmem (runJ m i f j)
  room : (runJ m i f j).length < capAt st.data.dmem (SP m + BitVec.ofNat 64 2240)

/-- **The collection done** (342): the vector at 2240 the round's running chains, R15 their count. -/
structure Y342 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 342)
  yb : YB m i d0 f st
  ends : EAt m st.data.dmem fun c => chAt m i c f
  f48 : F48 m st.data.dmem f
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 f
  r14 : (st.data.regs.get64 .r14).toNat < 58
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (run m i f).length
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (8 * (run m i f).length)
  ne : run m i f ≠ []
  rv : RV m i d0 st.data.dmem (run m i f)

/-- **Back from `__rust_alloc(64 n)`** (355): RAX the inputs' block (apart from the running chains'), the running
chains' header at 32 and 40, RBP `64 n`. -/
structure Y355 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 355)
  yb : YB m i d0 f st
  ends : EAt m st.data.dmem fun c => chAt m i c f
  f48 : F48 m st.data.dmem f
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 f
  r14 : (st.data.regs.get64 .r14).toNat < 58
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (run m i f).length
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (8 * (run m i f).length)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (64 * (run m i f).length)
  ne : run m i f ≠ []
  rb : RB m i d0 st.data.dmem (run m i f)
  nz : st.data.regs.get64 .rax ≠ 0
  blk : OB m i d0 st.data.dmem (st.data.regs.get64 .rax) (64 * (run m i f).length)
  sep : Apart (st.data.regs.get64 .rax) (64 * (run m i f).length) (word st.data.dmem (SP m + BitVec.ofNat 64 32))
    ((word st.data.dmem (SP m + BitVec.ofNat 64 40)).toNat * 8)

/-- **The round's end** (401): the ends round `f + 1`'s values, R12 1216, R13 1231. -/
structure Y401 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (f : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 401)
  yb : YB m i d0 f st
  ends : EAt m st.data.dmem fun c => chAt m i c (f + 1)
  f48 : F48 m st.data.dmem f
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 1231

end

end

end X86.Pilot.NewCall0XChCuts
