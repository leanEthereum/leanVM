module

public import X86.Pilot.NewCall0SModel
public import X86.Pilot.NewCall0XCuts

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanSPHINCS slot's cuts, to the FORS key

The leanSPHINCS branch from the head (directive 42) through the walks' starts (`NewCall0W*`), each a cut: the return
of `push_packed("sp_rand")` (520); `H_msg`'s hasher (527 `memset`, 531 to 544 its four `update`s), its loop (549, the
clone 557, the counter 562, `finalize` 565) and the leaves' copy (624); `sp_unused` (628 `from_iter`, 634 its push);
the secrets' loop (635, 641); FORS's trees (654, the leaf 678), their paths (682, `malloc` 704, the push 720, the node
740); the roots' copy (761) and the key (775).

What every cut keeps is `SB`, as a leanXMSS cut's `NewCall0XCuts.XB` for an index among the leanSPHINCS slots, and the
head's memory as the entry's outside `XT` (so the tuple and the image read as at the entry). The
hints at `SP m + 96` are `NewCall0XCuts.HAt`. Offsets are the asm's, from `SP m` (RSP in the body); the model's
values are over the entry's memory.
-/

namespace X86.Pilot.NewCall0SCuts

open X86 X86.Sym X86.Model X86.Model.Keccak X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Pilot.HasherModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0SModel

@[expose] public section

/-- The hasher at `a` has absorbed `inp`. -/
def HVs (d : DataMem) (a : BitVec 64) (inp : List UInt8) : Prop :=
  HasherVal d a (updM zeroState [] inp).1 (updM zeroState [] inp).2

/-- The digest and the index. -/
def dgS (m : MachineData) (i : Nat) : List UInt8 := hmsgB m.dmem (sT m i)
def ixS (m : MachineData) (i : Nat) : Nat := idxS m.dmem (sT m i)

/-- The tuple's address plus `o`. -/
def tO (m : MachineData) (i o : Nat) : BitVec 64 := sT m i + BitVec.ofNat 64 o

section
variable [AllocModel]

/-- A block of `n` bytes fresh since `d0`, as `malloc` leaves it. -/
def Fresh0 (d0 d : DataMem) (p : BitVec 64) (n : Nat) : Prop := p ≠ 0 ∧ FB d0 d p n

variable [XHostV]

/-- A block apart from the hints' blocks at `SP m + 96`. -/
def BSep (m : MachineData) (d : DataMem) (hs : List Strm) (p : BitVec 64) (n : Nat) : Prop :=
  ∀ x ∈ hBlksOf d (SP m + BitVec.ofNat 64 96) hs, x.2 ≠ 0 → Apart p n x.1 x.2

/-- **What every cut keeps**. -/
structure SB (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  rng : nC m + nX m ≤ i ∧ i < eOf m
  rsp : rspOf st.data = SP m
  cf : CallFrame m (SA m) (svWs m) st.data
  cst : Cst m st.data.dmem
  c1176 : fwd m st.data.dmem 1176 = BitVec.ofNat 64 i
  fr : SameOutside d0 st.data.dmem
    (fun q => InRange (Z m) (stack + KS + 8) q ∨ InRange base size q ∨ d0.get? q = none)
  kp : Kept d0 st.data.dmem
  lv : ∀ q, (d0.get? q).isSome → live st.data.dmem q = live d0 q
  k0 : Kept m.dmem d0
  m0 : SameOutside m.dmem d0 (XT m i)

/-- **`SB` and the hints at 96 are `hs`**. -/
structure SH (m : MachineData) (i : Nat) (d0 : DataMem) (hs : List Strm) (st : MachineState) : Prop where
  sb : SB m i d0 st
  h : HAt d0 st.data.dmem (SP m + BitVec.ofNat 64 96) hs

/-- The streams after `sp_rand`. -/
def hsR (m : MachineData) (i : Nat) : List Strm := hPush [] (nm "sp_rand") [word128 m.dmem (randA (sT m i))]

/-! ## `H_msg` -/

/-- `Z`'s prefixes. -/
def zP (m : MachineData) (i n : Nat) : List UInt8 := (zB m.dmem (sT m i)).take n

/-- **Back from `push_packed("sp_rand")`** (520): RBX plus R12 the tuple, RBP the tuple, R15 the randomizer, R13 896,
R14 0, the message's address at 24. -/
structure X520 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 520)
  sh : SH m i d0 (hsR m i) st
  ws : WordsAt st.data.dmem (SP m) [(24, tO m i 32)]
  t : st.data.regs.get64 .rbx + st.data.regs.get64 .r12 = sT m i
  rbp : st.data.regs.get64 .rbp = sT m i
  r15 : st.data.regs.get64 .r15 = randA (sT m i)
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 896
  r14 : st.data.regs.get64 .r14 = 0

/-- **Between `H_msg`'s hasher calls** (527 `memset`, 531, 536, 540, 544 the `update`s): the hasher at 2240 has
absorbed `Z`'s first `n` bytes; RBX 2240, R12 the root, RBP the tuple, R15 the randomizer, R13 896, R14 0. -/
structure XZ (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (p n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + p)
  sh : SH m i d0 (hsR m i) st
  ws : WordsAt st.data.dmem (SP m) ((24, tO m i 32) :: if 32 ≤ n then [(56, sT m i)] else [])
  hv : HVs st.data.dmem (SP m + BitVec.ofNat 64 2240) (zP m i n)
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 2240
  r12 : st.data.regs.get64 .r12 = tO m i 16
  rbp : st.data.regs.get64 .rbp = sT m i
  r15 : st.data.regs.get64 .r15 = randA (sT m i)
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 896
  r14 : st.data.regs.get64 .r14 = 0

/-- `H_msg`'s first `j` calls' outputs at 320. -/
def OutP (m : MachineData) (i : Nat) (d : DataMem) (j : Nat) : Prop :=
  ∀ j' < j, bytesOf d (SP m + BitVec.ofNat 64 (320 + 32 * j')) 32 = k32 (zB m.dmem (sT m i) ++ be32 j')

/-- The loop's common facts at call `j`: `Z` absorbed at 2240, the outputs before `j`, R12 1216, R13 896, the
tuple at 56. -/
structure XJ (m : MachineData) (i : Nat) (d0 : DataMem) (j : Nat) (st : MachineState) : Prop where
  sh : SH m i d0 (hsR m i) st
  lt : j < 2
  ws : WordsAt st.data.dmem (SP m) [(56, sT m i)]
  hv : HVs st.data.dmem (SP m + BitVec.ofNat 64 2240) (zB m.dmem (sT m i))
  out : OutP m i st.data.dmem j
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 896
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (32 * j)

/-- **`H_msg`'s loop head** (549) at call `j`: R14 `j`. -/
structure X549 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 549)
  xj : XJ m i d0 j st
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 j

/-- **Back from the clone** (557) and **the counter's `update`** (562): the clone at 1216 has absorbed `Z`, then
`BE_32(j)` from 562; R14 `j`, R15 `32 (j + 1)`, RBP `j + 1`. -/
structure XC (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (p : Nat) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + p)
  xj : XJ m i d0 j st
  hc : HVs st.data.dmem (SP m + BitVec.ofNat 64 1216) (zB m.dmem (sT m i) ++ if p = 557 then [] else be32 j)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 j
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (32 * j + 32)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (j + 1)

/-- **Back from `finalize`** (565): call `j`'s output at 256. -/
structure X565 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 565)
  xj : XJ m i d0 j st
  o : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 256) 32 = k32 (zB m.dmem (sT m i) ++ be32 j)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (32 * j + 32)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (j + 1)

/-! ## `digest_fields`, `sp_unused`, the secrets -/

/-- The leaves at `a`: tree `c`'s at `a + 8 c`. -/
def LvAt (m : MachineData) (i : Nat) (d : DataMem) (a : BitVec 64) : Prop :=
  ∀ c < 24, word d (a + BitVec.ofNat 64 (8 * c)) = BitVec.ofNat 64 (leafS m.dmem (sT m i) c)

/-- The FORS phase's words: the tuple, its FORS openings, the index (248, 576), the bottom leaf. -/
def tF (m : MachineData) (i : Nat) : List (Nat × BitVec 64) :=
  [(56, sT m i), (80, tO m i 64), (248, BitVec.ofNat 64 (ixS m i)), (576, BitVec.ofNat 64 (ixS m i))]

/-- What the FORS phase keeps: its words, the leaves at 584, RBP the tuple, R13 896. -/
structure FK (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  ws : WordsAt d.dmem (SP m) (tF m i)
  lv : LvAt m i d.dmem (SP m + BitVec.ofNat 64 584)
  rbp : d.regs.get64 .rbp = sT m i
  r13 : d.regs.get64 .r13 = SP m + BitVec.ofNat 64 896

/-- **Back from the leaves' copy** (624): the digest at 464, the leaves at 1216 too, the bottom leaf at 32; R12 1216,
R15 256. -/
structure X624 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 624)
  sh : SH m i d0 (hsR m i) st
  fk : FK m i st.data
  dg : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 464) 64 = dgS m i
  lv : LvAt m i st.data.dmem (SP m + BitVec.ofNat 64 1216)
  w32 : WordsAt st.data.dmem (SP m) [(32, BitVec.ofNat 64 (lf0 m.dmem (sT m i)))]
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r15 : st.data.regs.get64 .r15 = SP m + BitVec.ofNat 64 256

/-- **Back from `exponent_bytes`** (628): its vector at 1216, its block apart from the hints' blocks. -/
structure X628 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 628)
  sh : SH m i d0 (hsR m i) st
  fk : FK m i st.data
  v : VAt d0 st.data.dmem (SP m + BitVec.ofNat 64 1216) (expB m.dmem (((dgS m i).drop 34).take 6))
  dsep : DSep st.data.dmem (SP m + BitVec.ofNat 64 96) (SP m + BitVec.ofNat 64 1216) (hsR m i)
  w32 : WordsAt st.data.dmem (SP m) [(32, BitVec.ofNat 64 (lf0 m.dmem (sT m i)))]
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r15 : st.data.regs.get64 .r15 = SP m + BitVec.ofNat 64 256

/-- **The secrets' loop** (634 before it, `c = 0`; 635 its head; 641 back from secret `c`'s push, `n = c + 1`): the
streams through `n` secrets; RBX `224 + 176 c`, R14 96. -/
structure XS (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (p c n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + p)
  sh : SH m i d0 (hsSec m.dmem (sT m i) n) st
  fk : FK m i st.data
  lt : c < 24
  w32 : WordsAt st.data.dmem (SP m) [(32, BitVec.ofNat 64 (lf0 m.dmem (sT m i)))]
  rbx : p ≠ 634 → st.data.regs.get64 .rbx = BitVec.ofNat 64 (224 + 176 * c)
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r14 : st.data.regs.get64 .r14 = SP m + BitVec.ofNat 64 96
  r15 : st.data.regs.get64 .r15 = SP m + BitVec.ofNat 64 256

/-! ## FORS -/

/-- The roots of the first `c` trees at `a`. -/
def RtAt (m : MachineData) (i : Nat) (d : DataMem) (a : BitVec 64) (c : Nat) : Prop :=
  ∀ c' < c, bytesOf d (a + BitVec.ofNat 64 (16 * c')) 16 = fcur m.dmem (sT m i) c' 10

/-- FORS's common facts at tree `c`: the phase's words, the bottom key's tree and leaf big endian at 40 and 32, the
roots before `c` at 1216; RBX 2240, R15 256. -/
structure FT (m : MachineData) (i : Nat) (c : Nat) (d : MachineData) : Prop where
  fk : FK m i d
  lt : c < 24
  tr : bytesOf d.dmem (SP m + BitVec.ofNat 64 40) 8 = be64 (tr0 m.dmem (sT m i))
  lf : bytesOf d.dmem (SP m + BitVec.ofNat 64 32) 4 = be32 (lf0 m.dmem (sT m i))
  rt : RtAt m i d.dmem (SP m + BitVec.ofNat 64 1216) c
  rbx : d.regs.get64 .rbx = SP m + BitVec.ofNat 64 2240
  r15 : d.regs.get64 .r15 = SP m + BitVec.ofNat 64 256

/-- **FORS's loop head** (654) at tree `c`: RDX `c`, R12 the opening. -/
structure X654 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 654)
  sh : SH m i d0 (hsF m.dmem (sT m i) c) st
  ft : FT m i c st.data
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 c
  r12 : st.data.regs.get64 .r12 = fpA (sT m i) c 0

/-- **Back from tree `c`'s leaf** (678): the leaf at 896, the leaf index at 24, `c` at 48. -/
structure X678 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 678)
  sh : SH m i d0 (hsF m.dmem (sT m i) c) st
  ft : FT m i c st.data
  ws : WordsAt st.data.dmem (SP m) [(24, BitVec.ofNat 64 (leafS m.dmem (sT m i) c)), (48, BitVec.ofNat 64 c)]
  cur : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 896) 16 = fleaf m.dmem (sT m i) c
  r12 : st.data.regs.get64 .r12 = fpA (sT m i) c 0

/-- A path's common facts at height `z` (1 to 10) of tree `c`: the leaf index at 24, `c` at 48, `10 - z` at 16, the
opening at 72; R14 `z`, R12 the sibling. -/
structure FZ (m : MachineData) (i : Nat) (c z : Nat) (d : MachineData) : Prop where
  ft : FT m i c d
  lo : 1 ≤ z
  hi : z ≤ 10
  ws : WordsAt d.dmem (SP m) [(16, BitVec.ofNat 64 (10 - z)), (24, BitVec.ofNat 64 (leafS m.dmem (sT m i) c)),
    (48, BitVec.ofNat 64 c), (72, fpA (sT m i) c 0)]
  r14 : d.regs.get64 .r14 = BitVec.ofNat 64 z
  r12 : d.regs.get64 .r12 = fpA (sT m i) c (z - 1)

/-- `FT`'s memory: the phase's words and leaves, the bottom key, the roots before `c`. -/
structure FTm (m : MachineData) (i : Nat) (c : Nat) (d : DataMem) : Prop where
  ws : WordsAt d (SP m) (tF m i)
  lv : LvAt m i d (SP m + BitVec.ofNat 64 584)
  lt : c < 24
  tr : bytesOf d (SP m + BitVec.ofNat 64 40) 8 = be64 (tr0 m.dmem (sT m i))
  lf : bytesOf d (SP m + BitVec.ofNat 64 32) 4 = be32 (lf0 m.dmem (sT m i))
  rt : RtAt m i d (SP m + BitVec.ofNat 64 1216) c

/-- `FZ` with `FT`'s registers left out: while the children are in RBP, R15, R13 and RBX (704 to 740). -/
structure FZm (m : MachineData) (i : Nat) (c z : Nat) (d : MachineData) : Prop where
  ft : FTm m i c d.dmem
  lo : 1 ≤ z
  hi : z ≤ 10
  ws : WordsAt d.dmem (SP m) [(16, BitVec.ofNat 64 (10 - z)), (24, BitVec.ofNat 64 (leafS m.dmem (sT m i) c)),
    (48, BitVec.ofNat 64 c), (72, fpA (sT m i) c 0)]
  r14 : d.regs.get64 .r14 = BitVec.ofNat 64 z
  r12 : d.regs.get64 .r12 = fpA (sT m i) c (z - 1)

/-- Height `z`'s children over tree `c`'s node below. -/
def fch (m : MachineData) (i c z : Nat) : List UInt8 × List UInt8 :=
  fkids m.dmem (sT m i) c (fcur m.dmem (sT m i) c (z - 1)) (z - 1)

/-- **The path's head** (682) at height `z`: the node below at 896, the streams through `z - 1` nodes. -/
structure X682 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (c z : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 682)
  sh : SH m i d0 (hsNode m.dmem (sT m i) c (z - 1) (hsF m.dmem (sT m i) c)) st
  fz : FZ m i c z st.data
  cur : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 896) 16 = fcur m.dmem (sT m i) c (z - 1)
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 896

/-- **Back from the node's `malloc`** (704): the block fresh and apart from the hints' blocks, the children at 320 and
in RBP, R15, R13, RBX. -/
structure X704 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (c z : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 704)
  sh : SH m i d0 (hsNode m.dmem (sT m i) c (z - 1) (hsF m.dmem (sT m i) c)) st
  fz : FZm m i c z st.data
  ch : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 320) 32 = (fch m i c z).1 ++ (fch m i c z).2
  w : [st.data.regs.get64 .rbp, st.data.regs.get64 .r15, st.data.regs.get64 .r13, st.data.regs.get64 .rbx] =
    (List.range 4).map fun j => word st.data.dmem (SP m + BitVec.ofNat 64 (320 + 8 * j))
  blk : Fresh0 d0 st.data.dmem (st.data.regs.get64 .rax) 32
  sep : BSep m st.data.dmem (hsNode m.dmem (sT m i) c (z - 1) (hsF m.dmem (sT m i) c))
    (st.data.regs.get64 .rax) 32

/-- **Back from the node's push** (720): the streams through `z` nodes, the children at 320. -/
structure X720 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (c z : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 720)
  sh : SH m i d0 (hsNode m.dmem (sT m i) c z (hsF m.dmem (sT m i) c)) st
  fz : FZm m i c z st.data
  ch : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 320) 32 = (fch m i c z).1 ++ (fch m i c z).2
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 2240

/-- **Back from the node** (740): the node at 896; R15 `10 - z`, RBP the tuple, RBX 2240. -/
structure X740 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (c z : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 740)
  sh : SH m i d0 (hsNode m.dmem (sT m i) c z (hsF m.dmem (sT m i) c)) st
  fz : FZm m i c z st.data
  cur : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 896) 16 = fcur m.dmem (sT m i) c z
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 896
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (10 - z)
  rbp : st.data.regs.get64 .rbp = sT m i
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 2240

/-- **Back from the roots' copy** (761): the roots at 1216 and 2240. -/
structure X761 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 761)
  sh : SH m i d0 (hsF m.dmem (sT m i) 24) st
  fk : FK m i st.data
  tr : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 40) 8 = be64 (tr0 m.dmem (sT m i))
  lf : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 32) 4 = be32 (lf0 m.dmem (sT m i))
  rt : RtAt m i st.data.dmem (SP m + BitVec.ofNat 64 1216) 24
  rt2 : RtAt m i st.data.dmem (SP m + BitVec.ofNat 64 2240) 24
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 2240
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r15 : st.data.regs.get64 .r15 = SP m + BitVec.ofNat 64 256

/-- **Back from the FORS key** (775): the key at 784. -/
structure X775 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 775)
  sh : SH m i d0 (hsF m.dmem (sT m i) 24) st
  fk : FK m i st.data
  sg : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 784) 16 = fkey m.dmem (sT m i)
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 2240
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r15 : st.data.regs.get64 .r15 = SP m + BitVec.ofNat 64 256

end

end

end X86.Pilot.NewCall0SCuts
