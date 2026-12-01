module

public import X86.Pilot.WitPHeadRep
public import X86.Pilot.WitPHOwnDefs

/-!
# `Witness::prove`'s head (84 to 423): the cuts

One cut at each call's return (a `malloc` is passed inside the step after it), the weights loop's head (162) and
the tables loop's second turn (388). Frame offsets are from `B m`; `inst`, `sh` the entry's instance and shape.

- `H90`: `lanes = eq_table(r_lane)` at 3040. `H96`: `eq_table(instance[..4])` at 33856. `H119`: that table copied
  to 8224, its block freed. `H150`: the result at 544, `n_log - 4` at 536, `mu` at 33856, the point
  (`concat`) at 59456.
- `H162 j`, `H175 j`: the weights' loop (block at frame 24, `j` written), before and after `field::mul`.
- `H209`: the claim at 1440, `lanes` freed. `H219`: `slot_weights` at 8224. `H265`: the word weights (block at 128,
  `2 ^ slot_log` of them), `slot_weights` freed. `H324`: `eq_sums`' words at 8224, the chunks' slices (R13, R12 of
  them), the blocks it owns. `H328`: the slices freed. `H336`: `dot`'s value in RDX:RAX.
- `H343`: past `add_scalar` (`TrB`), the words by their frame copies (408, 400, 528). `H388 i`: table `i` filled
  (R13, R14 and frame 24), its header to be stored at R15.
- `H414`: the claim copied to 880, the tables' words as cut 423 reads them.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.WitPModel
  X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' esAt eAt vecE)

@[expose] public section

variable (C : Callees) (R : Rep C)

section
variable [AllocModel]

/-- **A block of `n` bytes at `p` the call allocated**: nonzero, live, data memory, not wrapping, apart from the
registry. -/
structure NB (m : MachineData) (d : DataMem) (p : BitVec 64) (n : Nat) : Prop where
  ne : p ≠ 0
  lv : live d p = some n
  map : Mapped d p n
  nw : NoWrap p n
  g : Apart p n base size
  fr : FreshB m p n

end

section
variable [XHostV] [AllocModel]

/-- `B m + o`. -/
abbrev ab (m : MachineData) (o : Nat) : BitVec 64 := at' (B m) o

/-- **Cut 90**, back from `eq_table(r_lane)`. -/
structure H90 (K k : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 90)
  hk : HK K m seg rl st
  tr : TrA C R m seg rl st
  rbx : reg st.data .rbx = outP m
  r13 : reg st.data .r13 = ilen m
  r15 : reg st.data .r15 = fw m st.data.dmem 792
  r12 : reg st.data .r12 = fw m st.data.dmem 800
  lanes : OwnV m st.data.dmem (ab m 3040) (eqL rl)
  ob : OwnB m st.data.dmem (old m st.data.dmem) [vb st.data.dmem (ab m 3040)]

/-- **Cut 96**, back from `eq_table(instance[..4])`. -/
structure H96 (K k : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 96)
  hk : HK K m seg rl st
  tr : TrA C R m seg rl st
  rbx : reg st.data .rbx = outP m
  r13 : reg st.data .r13 = ilen m
  r15 : reg st.data .r15 = fw m st.data.dmem 792
  r12 : reg st.data .r12 = fw m st.data.dmem 800
  lanes : OwnV m st.data.dmem (ab m 3040) (eqL rl)
  mu : OwnV m st.data.dmem (ab m 33856) (eqL ((instOf m).take 4))
  ob : OwnB m st.data.dmem (old m st.data.dmem) [vb st.data.dmem (ab m 33856), vb st.data.dmem (ab m 3040)]

/-- **Cut 119**, `mu` copied to 8224, its block freed. -/
structure H119 (K k : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 119)
  hk : HK K m seg rl st
  tr : TrA C R m seg rl st
  rbx : reg st.data .rbx = outP m
  r13 : reg st.data .r13 = ilen m
  r15 : reg st.data .r15 = fw m st.data.dmem 792
  r12 : reg st.data .r12 = fw m st.data.dmem 800
  lanes : OwnV m st.data.dmem (ab m 3040) (eqL rl)
  mu : esAt st.data.dmem (ab m 8224) 16 = eqL ((instOf m).take 4)
  ob : OwnB m st.data.dmem (old m st.data.dmem) [vb st.data.dmem (ab m 3040)]

/-- What the cuts from 150 to the claim's assembly keep: the result at 544, `n_log - 4` at 536, `lanes`, `mu` at
33856, the point at 59456. -/
structure K150 (m : MachineData) (seg rl : List V) (d : DataMem) : Prop where
  o544 : fw m d 544 = outP m
  t536 : fw m d 536 = BitVec.ofNat 64 ((shapeOf m).nLog - 4)
  lanes : OwnV m d (ab m 3040) (eqL rl)
  mu : esAt d (ab m 33856) 16 = eqL ((instOf m).take 4)
  point : OwnV m d (ab m 59456) ((instOf m).drop 4 ++ seg)

/-- **Cut 150**, back from `concat`. -/
structure H150 (K k : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 150)
  hk : HK K m seg rl st
  tr : TrA C R m seg rl st
  kp : K150 m seg rl st.data.dmem
  ob : OwnB m st.data.dmem (old m st.data.dmem) [vb st.data.dmem (ab m 59456), vb st.data.dmem (ab m 3040)]

/-- The weights' block at `p`: 25600 bytes, live, data memory, not wrapping, apart from the registry, the call's. -/
structure WBlk (m : MachineData) (d : DataMem) (p : BitVec 64) : Prop where
  ne : p ≠ 0
  lv : live d p = some 25600
  map : Mapped d p 25600
  nw : NoWrap p 25600
  g : Apart p 25600 base size
  fr : FreshB m p 25600

/-- What the weights' loop keeps at turn `j`: `K150`, the block at frame 24 with the first `j` weights, RBX, R14
(`1`), R12 and R13 (`lanes`' pointer and length), R15. -/
structure WL (m : MachineData) (seg rl : List V) (j : Nat) (st : MachineState) : Prop where
  kp : K150 m seg rl st.data.dmem
  lt : j < 1600
  blk : WBlk m st.data.dmem (fw m st.data.dmem 24)
  wr : ∀ i < j, eAt st.data.dmem (fw m st.data.dmem 24) i = wgt rl i
  r14 : reg st.data .r14 = 1#64
  r12 : reg st.data .r12 = fw m st.data.dmem 3048
  r13 : reg st.data .r13 = fw m st.data.dmem 3056
  r15 : reg st.data .r15 = fw m st.data.dmem 24 + BitVec.ofNat 64 (16 * j + 8)
  ob : OwnB m st.data.dmem (old m st.data.dmem)
    [(fw m st.data.dmem 24, 25600), vb st.data.dmem (ab m 59456), vb st.data.dmem (ab m 3040)]

/-- **Cut 162 at turn `j`**, the weights' loop's head. -/
structure H162 (K k : Nat) (m : MachineData) (seg rl : List V) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 162)
  hk : HK K m seg rl st
  tr : TrA C R m seg rl st
  wl : WL m seg rl j st
  rbx : reg st.data .rbx = BitVec.ofNat 64 j

/-- **Cut 175 at turn `j`**, back from `field::mul`: weight `j` in RDX:RAX. -/
structure H175 (K k : Nat) (m : MachineData) (seg rl : List V) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 175)
  hk : HK K m seg rl st
  tr : TrA C R m seg rl st
  wl : WL m seg rl j st
  rbx : reg st.data .rbx = BitVec.ofNat 64 (j + 1)
  rax : reg st.data .rax = (wgt rl j).extractLsb' 0 64
  rdx : reg st.data .rdx = (wgt rl j).extractLsb' 64 64

/-- What the cuts from 209 to `add_scalar` keep: the result at 544, `n_log - 4` at 536, the first claim at 1440. -/
structure K209 (m : MachineData) (seg rl : List V) (d : DataMem) : Prop where
  o544 : fw m d 544 = outP m
  t536 : fw m d 536 = BitVec.ofNat 64 ((shapeOf m).nLog - 4)
  claim : ClAt m d (ab m 1440) (firstM (instOf m) seg rl)

/-- **Cut 209**, the claim assembled, `lanes` freed. -/
structure H209 (K k : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 209)
  hk : HK K m seg rl st
  tr : TrA C R m seg rl st
  kp : K209 m seg rl st.data.dmem
  ob : OwnB m st.data.dmem (old m st.data.dmem) [vb st.data.dmem (ab m 1440), vb st.data.dmem (ab m 1464)]

/-- **Cut 219**, back from `slot_weights`. -/
structure H219 (K k : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 219)
  hk : HK K m seg rl st
  tr : TrA C R m seg rl st
  kp : K209 m seg rl st.data.dmem
  rbx : reg st.data .rbx = ilen m
  sw : OwnV m st.data.dmem (ab m 8224) (swL (shapeOf m) (firstM (instOf m) seg rl))
  ob : OwnB m st.data.dmem (old m st.data.dmem)
    [vb st.data.dmem (ab m 8224), vb st.data.dmem (ab m 1440), vb st.data.dmem (ab m 1464)]

/-- **Cut 265**, the word weights copied, `slot_weights` freed. -/
structure H265 (K k : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 265)
  hk : HK K m seg rl st
  tr : TrA C R m seg rl st
  kp : K209 m seg rl st.data.dmem
  rbx : reg st.data .rbx = ilen m
  r14 : reg st.data .r14 = BitVec.ofNat 64 576460752303423488
  r12 : reg st.data .r12 = cnt m
  r13 : reg st.data .r13 = cnt m
  wws : OwnS m st.data.dmem (cnt m) (fw m st.data.dmem 128) (cnt m)
    (wordWeightsM (shapeOf m) (firstM (instOf m) seg rl))
  ob : OwnB m st.data.dmem (old m st.data.dmem)
    [(fw m st.data.dmem 128, (cnt m).toNat * 16), vb st.data.dmem (ab m 1440), vb st.data.dmem (ab m 1464)]

/-- What the cuts from 324 keep: `K209`, the word weights by their frame words (416, 128, 424), `2 ^ n_log` at 120
and in RBX. -/
structure K324 (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  kp : K209 m seg rl st.data.dmem
  wws : OwnS m st.data.dmem (fw m st.data.dmem 416) (fw m st.data.dmem 128) (fw m st.data.dmem 424)
    (wordWeightsM (shapeOf m) (firstM (instOf m) seg rl))
  n120 : fw m st.data.dmem 120 = nn m
  rbx : reg st.data .rbx = nn m

/-- **Cut 324**, back from `eq_sums`: the words at 8224; the slices' block in R13 (R12 slices). -/
structure H324 (K k : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 324)
  hk : HK K m seg rl st
  tr : TrA C R m seg rl st
  kp : K324 m seg rl st
  words : OwnV m st.data.dmem (ab m 8224) (eqSumsM (shapeOf m) (cmOf m) (instOf m))
  r12 : reg st.data .r12 = cnt m
  r15 : reg st.data .r15 = ab m 8224
  sl : NB m st.data.dmem (reg st.data .r13) ((cnt m).toNat * 16)
  ob : OwnB m st.data.dmem (old m st.data.dmem)
    [(reg st.data .r13, (cnt m).toNat * 16), vb st.data.dmem (ab m 8224),
      (fw m st.data.dmem 128, (fw m st.data.dmem 416).toNat * 16), vb st.data.dmem (ab m 1440),
      vb st.data.dmem (ab m 1464)]

/-- The blocks the cuts from 328 own: the words', the word weights', the claim's. -/
def ob328 (m : MachineData) (d : DataMem) : List (BitVec 64 × Nat) :=
  [vb d (ab m 8224), (fw m d 128, (fw m d 416).toNat * 16), vb d (ab m 1440), vb d (ab m 1464)]

/-- **Cut 328**, the slices freed. -/
structure H328 (K k : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 328)
  hk : HK K m seg rl st
  tr : TrA C R m seg rl st
  kp : K324 m seg rl st
  words : OwnV m st.data.dmem (ab m 8224) (eqSumsM (shapeOf m) (cmOf m) (instOf m))
  r15 : reg st.data .r15 = ab m 8224
  ob : OwnB m st.data.dmem (old m st.data.dmem) (ob328 m st.data.dmem)

/-- **Cut 336**, back from `dot`: the words' pointer and length copied to 400 and 528, the value in RDX:RAX. -/
structure H336 (K k : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 336)
  hk : HK K m seg rl st
  tr : TrA C R m seg rl st
  kp : K324 m seg rl st
  words : OwnV m st.data.dmem (ab m 8224) (eqSumsM (shapeOf m) (cmOf m) (instOf m))
  w400 : fw m st.data.dmem 400 = ptrAt st.data.dmem (ab m 8224)
  w528 : fw m st.data.dmem 528 = word st.data.dmem (ab m 8240)
  rax : reg st.data .rax = (dotM (eqSumsM (shapeOf m) (cmOf m) (instOf m))
    (wordWeightsM (shapeOf m) (firstM (instOf m) seg rl))).extractLsb' 0 64
  rdx : reg st.data .rdx = (dotM (eqSumsM (shapeOf m) (cmOf m) (instOf m))
    (wordWeightsM (shapeOf m) (firstM (instOf m) seg rl))).extractLsb' 64 64
  r15 : reg st.data .r15 = ab m 8224
  ob : OwnB m st.data.dmem (old m st.data.dmem) (ob328 m st.data.dmem)

/-- What the cuts past `add_scalar` keep: `K324`, the words by their frame words (408, 400, 528). -/
structure K343 (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  kp : K324 m seg rl st
  words : OwnS m st.data.dmem (fw m st.data.dmem 408) (fw m st.data.dmem 400) (fw m st.data.dmem 528)
    (eqSumsM (shapeOf m) (cmOf m) (instOf m))

/-- The blocks the cuts from 343 own: the words' (by their frame words), the word weights', the claim's. -/
def ob343 (m : MachineData) (d : DataMem) : List (BitVec 64 × Nat) :=
  [(fw m d 400, (fw m d 408).toNat * 16), (fw m d 128, (fw m d 416).toNat * 16), vb d (ab m 1440), vb d (ab m 1464)]

/-- **Cut 343**, past `add_scalar` (or its absence for one segment). -/
structure H343 (K k : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 343)
  hk : HK K m seg rl st
  tr : TrB C R m seg rl st
  kp : K343 m seg rl st
  r15 : reg st.data .r15 = ab m 8224
  ob : OwnB m st.data.dmem (old m st.data.dmem) (ob343 m st.data.dmem)

/-- The tables' lengths: the first's, then the second's. -/
def tl (m : MachineData) (i : Nat) : Nat := if i = 0 then tabLen (shapeOf m) else tabLen (shapeOf m) / 2

/-- **Cut 388 at turn `i`**, back from the pool's fill of table `i` (R13 its block, R14 and frame 24 its length,
its header to go to R15 = `B + 8224 + 24 i`); the first table's header at 8224 on the second turn; the lengths at
3040 and 3048, RBX past turn `i`'s; R12's low bit set on the first turn, R12 zero on the second. -/
structure H388 (K k : Nat) (m : MachineData) (seg rl : List V) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 388)
  hk : HK K m seg rl st
  tr : TrB C R m seg rl st
  kp : K343 m seg rl st
  lt : i < 2
  l0 : fw m st.data.dmem 3040 = BitVec.ofNat 64 (tl m 0)
  l1 : fw m st.data.dmem 3048 = BitVec.ofNat 64 (tl m 1)
  rbx : reg st.data .rbx = ab m (3048 + 8 * i)
  r15 : reg st.data .r15 = ab m (8224 + 24 * i)
  r12 : (reg st.data .r12).toNat % 2 = (if i = 0 then 1 else 0) ∧ (i = 1 → reg st.data .r12 = 0)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (tl m i)
  w24 : fw m st.data.dmem 24 = BitVec.ofNat 64 (tl m i)
  tab : OwnS m st.data.dmem (BitVec.ofNat 64 (tl m i)) (reg st.data .r13) (BitVec.ofNat 64 (tl m i))
    (List.replicate (tl m i) 0)
  t0 : i = 1 → OwnV m st.data.dmem (ab m 8224) (List.replicate (tl m 0) 0)

/-- **Cut 414**, back from the claim's copy to 880: the tables' words as cut 423 reads them. -/
structure H414 (K k : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 414)
  hk : HK K m seg rl st
  tr : TrB C R m seg rl st
  kp : K343 m seg rl st
  claim : ClAt m st.data.dmem (ab m 880) (firstM (instOf m) seg rl)
  tb : TbAt m st.data.dmem [reg st.data .r15, fw m st.data.dmem 304, fw m st.data.dmem 296, reg st.data .r12,
    fw m st.data.dmem 368, fw m st.data.dmem 360] (tablesM (shapeOf m))

end

end

end X86.Pilot.WitPHead
