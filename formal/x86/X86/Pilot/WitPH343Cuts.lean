module

public import X86.Pilot.WitPHeadCuts

/-!
# `Witness::prove`'s head from 343 to 423: the cuts

`Tables::new` (two zeroed vectors, each by `malloc` and the pool's `filled`), the claim copied to frame 880. `KT`:
what the cuts from 343 keep of the earlier objects (`K324` but RBX); `Q343 rs`: `HK`, the transcript after
`add_scalar`, `KT`, the blocks `rs` and `ob343` owned; `T343 i`: the tables' lengths at 3040 and 3048, the first
table at 8224 on the second turn.

Turn `i` of the table loop: `L357` (the loop's head), `M368` (the zero value stored, the size in RDI), `M371 p`
(back from `malloc`: the block `p`), `M380 p`, `M384 p` (the closure at 33856), `D388 p` (back from the pool: the
block zero). Then `P400` (both tables by their headers), `M405`, `M410` (the tables' words copied), `E414` (the
claim at 880), `M419`.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.WitPModel
  X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' esAt eAt vecE)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **What the cuts from 343 keep** of the earlier objects: `K209`, the word weights by their frame words (416, 128,
424), `2 ^ n_log` at 120, the words by theirs (408, 400, 528). -/
structure KT (m : MachineData) (seg rl : List V) (d : DataMem) : Prop where
  kp : K209 m seg rl d
  wws : OwnS m d (fw m d 416) (fw m d 128) (fw m d 424) (wordWeightsM (shapeOf m) (firstM (instOf m) seg rl))
  n120 : fw m d 120 = nn m
  words : OwnS m d (fw m d 408) (fw m d 400) (fw m d 528) (eqSumsM (shapeOf m) (cmOf m) (instOf m))

/-- The tables' blocks owned at turn `i`: the first's (header at 8224) on the second. -/
def tbs (m : MachineData) (d : DataMem) (i : Nat) : List (BitVec 64 × Nat) :=
  if i = 1 then [vb d (ab m 8224)] else []

/-- **The tables' lengths**, the first table on the second turn. -/
structure T343 (m : MachineData) (i : Nat) (d : DataMem) : Prop where
  lt : i < 2
  l0 : fw m d 3040 = BitVec.ofNat 64 (tl m 0)
  l1 : fw m d 3048 = BitVec.ofNat 64 (tl m 1)
  t0 : i = 1 → OwnV m d (ab m 8224) (List.replicate (tl m 0) 0)

end

section
variable (C : Callees) (R : Rep C) [XHostV] [AllocModel]

/-- **What the cuts from 343 keep**: `HK`, the transcript after `add_scalar`, `KT`, the blocks `rs` and `ob343`
owned. -/
structure Q343 (K : Nat) (m : MachineData) (seg rl : List V) (rs : List (BitVec 64 × Nat)) (st : MachineState) :
    Prop where
  hk : HK K m seg rl st
  tr : TrB C R m seg rl st
  kt : KT m seg rl st.data.dmem
  ob : OwnB m st.data.dmem (old m st.data.dmem) (rs ++ ob343 m st.data.dmem)

/-- The table loop's registers at turn `i`: the header's cell in R15, R12's low byte 1 on the first turn and 0 on
the second. -/
structure LR (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  r15 : reg st.data .r15 = ab m (8224 + 24 * i)
  r12 : (reg st.data .r12).setWidth 8 = if i = 0 then 1#8 else 0#8

/-- **Cut 357 at turn `i`**, the table loop's head: the length's cell in RBX, the size bounds in RCX and RDX,
XMM0 zero. -/
structure L357 (K k : Nat) (m : MachineData) (seg rl : List V) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 357)
  q : Q343 C R K m seg rl (tbs m st.data.dmem i) st
  t : T343 m i st.data.dmem
  lr : LR m i st
  rbx : reg st.data .rbx = ab m (3040 + 8 * i)
  rcx : reg st.data .rcx = 9223372036854775800#64
  rdx : reg st.data .rdx = 1152921504606846975#64
  mm0 : st.data.zmms.get512 .mm0 = 0#512

/-- **Cut 368 at turn `i`**: the zero value at 59456, the length in R14, the size in RDI. -/
structure M368 (K k : Nat) (m : MachineData) (seg rl : List V) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 368)
  q : Q343 C R K m seg rl (tbs m st.data.dmem i) st
  t : T343 m i st.data.dmem
  lr : LR m i st
  rbx : reg st.data .rbx = ab m (3040 + 8 * i)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (tl m i)
  rdi : reg st.data .rdi = BitVec.ofNat 64 (16 * tl m i)
  z0 : fw m st.data.dmem 59456 = 0#64
  z8 : fw m st.data.dmem 59464 = 0#64

/-- What the cuts from `malloc`'s return to the pool's keep at turn `i`, the block `p`. -/
structure MB (K : Nat) (m : MachineData) (seg rl : List V) (i : Nat) (p : BitVec 64) (st : MachineState) : Prop
    where
  q : Q343 C R K m seg rl ((p, 16 * tl m i) :: tbs m st.data.dmem i) st
  nb : NB m st.data.dmem p (16 * tl m i)
  t : T343 m i st.data.dmem
  lr : LR m i st
  r14 : reg st.data .r14 = BitVec.ofNat 64 (tl m i)
  z0 : fw m st.data.dmem 59456 = 0#64
  z8 : fw m st.data.dmem 59464 = 0#64

/-- **Cut 371**, back from `malloc`: the block in RAX. -/
structure M371 (K k : Nat) (m : MachineData) (seg rl : List V) (i : Nat) (p : BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 371)
  b : MB C R K m seg rl i p st
  rax : reg st.data .rax = p
  rbx : reg st.data .rbx = ab m (3040 + 8 * i)

/-- **Cut 380**: the block in R13, the length at 24. -/
structure M380 (K k : Nat) (m : MachineData) (seg rl : List V) (i : Nat) (p : BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 380)
  b : MB C R K m seg rl i p st
  r13 : reg st.data .r13 = p
  rbx : reg st.data .rbx = ab m (3040 + 8 * i)
  w24 : fw m st.data.dmem 24 = BitVec.ofNat 64 (tl m i)

/-- **Cut 384**: the closure (the zero value's cell, the block) at 33856, RBX past the length's cell. -/
structure M384 (K k : Nat) (m : MachineData) (seg rl : List V) (i : Nat) (p : BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 384)
  b : MB C R K m seg rl i p st
  r13 : reg st.data .r13 = p
  rbx : reg st.data .rbx = ab m (3048 + 8 * i)
  w24 : fw m st.data.dmem 24 = BitVec.ofNat 64 (tl m i)
  c0 : fw m st.data.dmem 33856 = ab m 59456
  c8 : fw m st.data.dmem 33864 = p

/-- **Cut 388 at turn `i`**, back from the pool's fill: the block's elements zero. -/
structure D388 (K k : Nat) (m : MachineData) (seg rl : List V) (i : Nat) (p : BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 388)
  q : Q343 C R K m seg rl ((p, 16 * tl m i) :: tbs m st.data.dmem i) st
  nb : NB m st.data.dmem p (16 * tl m i)
  t : T343 m i st.data.dmem
  lr : LR m i st
  r14 : reg st.data .r14 = BitVec.ofNat 64 (tl m i)
  r13 : reg st.data .r13 = p
  rbx : reg st.data .rbx = ab m (3048 + 8 * i)
  w24 : fw m st.data.dmem 24 = BitVec.ofNat 64 (tl m i)
  zs : ∀ j < tl m i, eAt st.data.dmem p j = 0

/-- **What the cuts from 400 keep**: `HK`, the transcript, `KT`, both tables by their headers (8224, 8248). -/
structure P400 (K : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  hk : HK K m seg rl st
  tr : TrB C R m seg rl st
  kt : KT m seg rl st.data.dmem
  t0 : OwnV m st.data.dmem (ab m 8224) (List.replicate (tl m 0) 0)
  t1 : OwnV m st.data.dmem (ab m 8248) (List.replicate (tl m 1) 0)

/-- **Cut 400**, past the table loop. -/
structure M400 (K k : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 400)
  p : P400 C R K m seg rl st

/-- **Cut 405**: the first table's words in R15, 304 and 296. -/
structure M405 (K k : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 405)
  p : P400 C R K m seg rl st
  r15 : reg st.data .r15 = fw m st.data.dmem 8224
  w304 : fw m st.data.dmem 304 = fw m st.data.dmem 8232
  w296 : fw m st.data.dmem 296 = fw m st.data.dmem 8240

/-- **Cut 410**: the second's in R12, 368 and 360. -/
structure M410 (K k : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 410)
  p : P400 C R K m seg rl st
  r15 : reg st.data .r15 = fw m st.data.dmem 8224
  w304 : fw m st.data.dmem 304 = fw m st.data.dmem 8232
  w296 : fw m st.data.dmem 296 = fw m st.data.dmem 8240
  r12 : reg st.data .r12 = fw m st.data.dmem 8248
  w368 : fw m st.data.dmem 368 = fw m st.data.dmem 8256
  w360 : fw m st.data.dmem 360 = fw m st.data.dmem 8264

/-- **Cut 414**, back from the claim's copy to 880. -/
structure E414 (K k : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 414)
  hk : HK K m seg rl st
  tr : TrB C R m seg rl st
  kt : KT m seg rl st.data.dmem
  claim : ClAt m st.data.dmem (ab m 880) (firstM (instOf m) seg rl)
  tb : TbAt m st.data.dmem [reg st.data .r15, fw m st.data.dmem 304, fw m st.data.dmem 296, reg st.data .r12,
    fw m st.data.dmem 368, fw m st.data.dmem 360] (tablesM (shapeOf m))

/-- **Cut 419**: `ps + 24` at 392, `ps` in R14. -/
structure M419 (K k : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 419)
  hk : HK K m seg rl st
  tr : TrB C R m seg rl st
  kt : KT m seg rl st.data.dmem
  claim : ClAt m st.data.dmem (ab m 880) (firstM (instOf m) seg rl)
  tb : TbAt m st.data.dmem [reg st.data .r15, fw m st.data.dmem 304, fw m st.data.dmem 296, reg st.data .r12,
    fw m st.data.dmem 368, fw m st.data.dmem 360] (tablesM (shapeOf m))
  r14 : reg st.data .r14 = psP m
  w392 : fw m st.data.dmem 392 = at' (psP m) 24

end

end

end X86.Pilot.WitPHead
