module

public import X86.Pilot.NC4BodyModel
public import X86.Pilot.EmbedRunFrame

/-!
# `skip::sums`' fold body (`New_call_4`): the points of `block_sums`' loops (stage 2)

`block_sums` (`crates/stable_prover/keccak_gkr/src/skip.rs`) for task `j`: rows `r < 5` (head 120), steps `z < 8`
(head 126, the Rust's `z` is `8 z`), the five positions `row_positions(r, 8 z)` (`jsN`) in frame words 160 to 192,
then for each run `q < 5` (head 144) `embed_run` into `extended[q]` (frame `6752 + 10368 q`) and the packs moved to
their slots (`tern`). The block's rows (frame 58592, 130 rows of 32 words) hold `ra`, which only the mixed points'
loop changes.
-/

namespace X86.Pilot.NC4BodyModel2

open X86.Sym X86.Pilot.NC4Model X86.Pilot.NC4BodyModel

@[expose] public section

/-- `row_positions(r, 8 z)[c]`. -/
def jsN (r z c : Nat) : Nat := 320 * r + 8 * z + 64 * c

/-- `ternary(n)`: pack `n`'s slot. -/
def tern (n : Nat) : Nat := n % 2 + 3 * (n / 2 % 2) + 9 * (n / 4 % 2) + 27 * (n / 8 % 2) + 81 * (n / 16 % 2)

/-- `embed_run(block, p, ..)`'s pack `n` lane `i`: field `n % 4` of word `n / 4` of position `p + i`. -/
def emb (m : MachineData) (j p n i : Nat) : BitVec 64 :=
  EmbedRunModel.mapField (word m.dmem (blkT m j + BitVec.ofNat 64 (64 * p) + BitVec.ofNat 64 (64 * i + 8 * (n / 4))))
    (n % 4)

/-- What every point of `block_sums`' loops keeps: stage 1's `M117` but `extended`, the rows holding `ra`. -/
structure Kz (c : Cf) (m : MachineData) (i j : Nat) (ra : Nat → Nat → BitVec 64) (st : MachineState) : Prop where
  bk : Bk c m i j st
  r13 : st.data.regs.get64 .r13 = wdP m
  w64 : fw m st.data.dmem 64 = BitVec.ofNat 64 (j + 1)
  w72 : fw m st.data.dmem 72 = BitVec.ofNat 64 j
  w136 : fw m st.data.dmem 136 = blkT m j
  rows : ∀ t < 130, ∀ x < 32, fw m st.data.dmem (58592 + 256 * t + 8 * x) = ra t x

/-- `extended[q']` for `q' < q`: each pack at its slot. -/
def ExtD (m : MachineData) (d : DataMem) (j r z q : Nat) : Prop :=
  ∀ q' < q, ∀ n < 32, ∀ i < 8, fw m d (6752 + 10368 * q' + 64 * tern n + 8 * i) = emb m j (jsN r z q') n i

/-- The positions at frame words 160 to 192. -/
def PosD (m : MachineData) (d : DataMem) (r z : Nat) : Prop :=
  ∀ c < 5, fw m d (160 + 8 * c) = BitVec.ofNat 64 (jsN r z c)

section
variable [XHostV]

/-- `embed_run`'s tables, at their labels, apart from the stack and the slots. -/
structure BP2 (m : MachineData) : Prop where
  tAt : BytesAt m.dmem EmbedRun.t0A EmbedRunModel.t0B
  tabAt : ∀ i < 16, BytesAt m.dmem (EmbedRun.tabA i) (EmbedRunModel.tabB.getD i [])
  tNw : ∀ e ∈ EmbedRun.allTabs, NoWrap e.1 e.2
  tAp : EmbedRun.allTabs.Pairwise fun e e' => Apart e.1 e.2 e'.1 e'.2
  tK : ∀ e ∈ EmbedRun.allTabs, Apart e.1 e.2 (T0 m) 93896
  tO : ∀ e ∈ EmbedRun.allTabs, Apart e.1 e.2 (outS m) (oN m)
  al0 : EmbedRun.t0A.toNat % 32 = 0
  al15 : (EmbedRun.tabA 14).toNat % 32 = 0
  al16 : (EmbedRun.tabA 15).toNat % 32 = 0

/-- Task `j`'s block: 12800 words, data memory, apart from the stack, the slots and the tables. -/
structure TP2 (m : MachineData) (j : Nat) : Prop where
  bMap : Mapped m.dmem (blkT m j) 102400
  bNw : NoWrap (blkT m j) 102400
  bK : Apart (blkT m j) 102400 (T0 m) 93896
  bO : Apart (blkT m j) 102400 (outS m) (oN m)
  bT : ∀ e ∈ EmbedRun.allTabs, Apart e.1 e.2 (blkT m j) 102400

/-- Row `r`'s head (120). -/
structure H120 (k : Nat) (c : Cf) (m : MachineData) (i j r : Nat) (ra : Nat → Nat → BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 120)
  kz : Kz c m i j ra st
  lt : r < 5
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 r
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (320 * r)

/-- Step `z`'s head (126): `r + 1` and `320 r` at frame words 104 and 112. -/
structure H126 (k : Nat) (c : Cf) (m : MachineData) (i j r z : Nat) (ra : Nat → Nat → BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 126)
  kz : Kz c m i j ra st
  lr : r < 5
  lz : z < 8
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (8 - z)
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (jsN r z 0)
  w104 : fw m st.data.dmem 104 = BitVec.ofNat 64 (r + 1)
  w112 : fw m st.data.dmem 112 = BitVec.ofNat 64 (320 * r)

/-- What the runs' points keep: step `z`'s counters in frame words 104 to 128, the positions. -/
structure Rz (c : Cf) (m : MachineData) (i j r z : Nat) (ra : Nat → Nat → BitVec 64) (st : MachineState) :
    Prop where
  kz : Kz c m i j ra st
  lr : r < 5
  lz : z < 8
  w104 : fw m st.data.dmem 104 = BitVec.ofNat 64 (r + 1)
  w112 : fw m st.data.dmem 112 = BitVec.ofNat 64 (320 * r)
  w120 : fw m st.data.dmem 120 = BitVec.ofNat 64 (jsN r z 0)
  w128 : fw m st.data.dmem 128 = BitVec.ofNat 64 (8 - z)
  pos : PosD m st.data.dmem r z

/-- Run `q`'s head (144): `extended[q']` done for `q' < q`. -/
structure H144 (k : Nat) (c : Cf) (m : MachineData) (i j r z q : Nat) (ra : Nat → Nat → BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 144)
  rz : Rz c m i j r z ra st
  lq : q < 5
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 q
  rbx : st.data.regs.get64 .rbx = F m + BitVec.ofNat 64 (8736 + 10368 * q)
  ext : ExtD m st.data.dmem j r z q

/-- Back from `embed_run` (153): `extended[q]`'s packs, unmoved. -/
structure C153 (k : Nat) (c : Cf) (m : MachineData) (i j r z q : Nat) (ra : Nat → Nat → BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 153)
  rz : Rz c m i j r z ra st
  lq : q < 5
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 q
  rbx : st.data.regs.get64 .rbx = F m + BitVec.ofNat 64 (8736 + 10368 * q)
  r14 : st.data.regs.get64 .r14 = F m + BitVec.ofNat 64 (6752 + 10368 * q)
  ext : ExtD m st.data.dmem j r z q
  out : ∀ n < 32, ∀ i < 8, fw m st.data.dmem (6752 + 10368 * q + 64 * n + 8 * i) = emb m j (jsN r z q) n i

/-- The runs done (190). -/
structure H190 (k : Nat) (c : Cf) (m : MachineData) (i j r z : Nat) (ra : Nat → Nat → BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 190)
  rz : Rz c m i j r z ra st
  ext : ExtD m st.data.dmem j r z 5

end

end

end X86.Pilot.NC4BodyModel2
