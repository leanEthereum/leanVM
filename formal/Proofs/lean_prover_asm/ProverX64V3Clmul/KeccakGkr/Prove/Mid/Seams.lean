module

public import ProverX64V3Clmul.KeccakGkr.Prove.P1666
public import ProverAsm.Mle.BitFold
public import ProverAsm.FieldE.Equiv
public import Bridge.ProverAsm.Statement.Commit.Layout

/-!
# `Witness::prove` from `slot_weights`' return to the segment's `eq_table`: the seams (x86-64)

The stretch `c267` → `c1658` (`P1666`) is split at four cuts, directive indices of
`WitnessProve.code` (`jt`'s numbering); code offset `o` of RSP is region `0`'s `o + 16`:

Each cut's `ret` is the return of the first call its walk reaches (`malloc` at `723`, `902`;
`posix_memalign` at `1308`; `free` at `1596`).

| seam | directive | after | owner of the step into it |
| --- | --- | --- | --- |
| `c702`, `P702` | `.LBB220_121` | the two slot scans and the groups `Vec` | KwScan (`267 → 702`) |
| `c883`, `P883` | after `movb $0, (%r13)` | `map_collect`'s dispatch: the `BitFold`s | KwDisp1 (`702 → 883`) |
| `c1239`, `P1239` | after the stores `1228`–`1238` | `step_sums`' dispatch, the frees, `AtInstance` | KwDisp2 (`883 → 1239`) |
| `c1590`, `P1590` | `.LBB220_286` | `AtInstance::value`'s dispatch, the accumulators' XOR | KwDisp3 (`1239 → 1590`) |

and `1590 → 1658` (`add_scalar`) is KwMidA's.

The frame's words every seam keeps (`seamWords`, checked against the stores of `267`–`1658`):
`out` (code `536`), `ps` (`232`), `n_log` (`216`, `560`), `depth` (`160`, `568`), `committed`'s
pointer (`464`) and length (`312`), `self` (`544`), the point's buffer (`8`) and capacity (`64`), the
weights' clone (`152`), `L` (`224`), the segment's `Vec` (`472`), `eq`'s (`496`), `&output` (`416`,
overwritten at `1592`), `segments - 1` (`456`, stored at `264`), the first claim (`1488`).

Ghosts: `30`, `31` depth and `n_log`, `35`–`39`, `43`, `48`–`56`, `60`–`62` as at `c267`; from here
`100`–`102` the groups' `Vec` (capacity, buffer, length; code `88`), `103`, `104` table 0's slots'
buffer and capacity (code `16`, `24`), `105`, `106` table 1's (code `0`, `40`), `107`, `108` the
`BitFold`s' `Vec` (code `576`, `584`), `112` `IN_TASK`'s address (code `32`, stored at `755`), `113`
`__tls_get_addr`'s result (code `72`, stored at `745`), `81`–`89` the `AtInstance` (code `344` to
`408`, stored at `1228`–`1238`: `sums` capacity, buffer, length `n`; `committed_weights` `60`–`62`;
`block_weights`' clone capacity, buffer, length), `114`, `115` the accumulators' buffer and count
(code `0`, `144`, stored at `1395`, `1396`), `116`–`121` the XOR of the accumulators (RBX, R15, YMM4's
four lanes).

The memory layouts (from the asm):
- a slots `Vec<usize>`: 8 bytes an entry (`movq %r12, (%r8,%r13,8)`, `337`, `414`);
- the groups, `Vec<(usize, &[usize])>`: 24 bytes an entry, the table `k` at `0`, the slice's
  pointer at `8` and length at `16` (`606`–`611`, `674`–`679`);
- the `BitFold`s, `Vec<BitFold>`: 56 bytes an entry (`imulq $56`, `707`), `BitFold::new`'s layout
  (`ProverX64V3Clmul.BitFold.NewPost`);
- `sums`, `Vec<[F192; 2]>`: 48 bytes an entry, length `n` (`n` at code `304` stored at `1009` and at
  `360` at `1230`; `vec![[F192::ZERO; 2]; n]`, `886`–`890`: `48 n` bytes);
- an accumulator: 128 bytes a worker (`shlq $7`, `1281`; `subq $-128`, `1551`), the tag `1` at `0`,
  the `F192Unreduced`'s `d0` at `8`, `d1`, `d2` at `24` (`1555`–`1559`).

A seam's predicate may be strengthened by its two owners together; KwMidA owns this file.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (SliceAt F192At at')

@[expose] public section

/-! ## The cuts -/

/-- `n = 1 << n_log`, as `274` computes it (code `320`). -/
def nS : Sym := .bin .shl .W64 (.lit 1) (.var 31)

/-- `segments - 1`, as `257` computes it (code `456`). -/
def segm1S : Sym := .bin .sub .W64 (.var 56) (.lit 1)

/-- The frame's words every seam keeps (see the module's docstring). -/
def seamWords : List Write :=
  [⟨0, 552, 8, .ptr 1 0⟩, ⟨0, 248, 8, .ptr 3 0⟩, ⟨0, 232, 8, .var 31⟩, ⟨0, 176, 8, .var 30⟩,
    ⟨0, 576, 8, .var 31⟩, ⟨0, 584, 8, .var 30⟩,
    ⟨0, 480, 8, .var 2⟩, ⟨0, 328, 8, .var 8⟩, ⟨0, 560, 8, .ptr 2 0⟩, ⟨0, 24, 8, .var 38⟩,
    ⟨0, 80, 8, .var 39⟩, ⟨0, 168, 8, .var 43⟩, ⟨0, 240, 8, ptLenS⟩,
    ⟨0, 488, 8, .var 35⟩, ⟨0, 496, 8, .var 36⟩, ⟨0, 504, 8, .var 37⟩,
    ⟨0, 512, 8, .var 51⟩, ⟨0, 520, 8, .var 52⟩, ⟨0, 528, 8, .var 53⟩,
    ⟨0, 432, 8, .ptr 4 0⟩, ⟨0, 472, 8, segm1S⟩,
    ⟨0, 1504, 8, .var 39⟩, ⟨0, 1512, 8, .var 38⟩, ⟨0, 1520, 8, ptLenS⟩,
    ⟨0, 1528, 8, .lit 1600⟩, ⟨0, 1536, 8, .var 43⟩, ⟨0, 1544, 8, .lit 1600⟩,
    ⟨0, 1552, 8, .lit 0⟩, ⟨0, 1560, 8, .lit 0⟩, ⟨0, 1568, 8, .lit 0⟩,
    ⟨0, 1576, 8, .var 49⟩, ⟨0, 1584, 8, .var 50⟩, ⟨0, 1592, 8, .var 48⟩]

/-- The scans' inputs, kept to `c883`: `block_weights` (code `128`, `144`), `committed_weights`'
`Vec` (`192`), the two weight slices (`1032`, stored at `269`–`273`), `n` (`320`). -/
def scanWords : List Write :=
  [⟨0, 144, 8, .var 54⟩, ⟨0, 160, 8, .var 55⟩,
    ⟨0, 208, 8, .var 60⟩, ⟨0, 216, 8, .var 61⟩, ⟨0, 224, 8, .var 62⟩,
    ⟨0, 1048, 8, .var 61⟩, ⟨0, 1056, 8, .var 62⟩, ⟨0, 1064, 8, .var 54⟩, ⟨0, 1072, 8, .var 55⟩,
    ⟨0, 336, 8, nS⟩]

/-- The slots' and the groups' `Vec`s (code `0`, `16`, `24`, `40`, `88`). -/
def groupWords : List Write :=
  [⟨0, 32, 8, .var 103⟩, ⟨0, 40, 8, .var 104⟩, ⟨0, 16, 8, .var 105⟩, ⟨0, 56, 8, .var 106⟩,
    ⟨0, 104, 8, .var 100⟩, ⟨0, 112, 8, .var 101⟩, ⟨0, 120, 8, .var 102⟩]

/-- **The groups built** (`.LBB220_121`, directive `702`): R14 their count. -/
def c702 : Cut2 := base 702 [(.r14, .var 102)] (seamWords ++ scanWords ++ groupWords) 724

/-- The dispatches' thread words: `IN_TASK`'s address (code `32`), the TLS block (`72`). -/
def tlsWords : List Write := [⟨0, 48, 8, .var 112⟩, ⟨0, 88, 8, .var 113⟩]

/-- **The `BitFold`s built** (directive `883`, `IN_TASK` clear again): R13 `IN_TASK`'s address,
R14 the groups' count, R15 `&groups` (code `88`), RBP table 1's slots' buffer; the `BitFold`s' `Vec`
at code `576` (capacity `107`, buffer `108`, length still `0`). -/
def c883 : Cut2 :=
  base 883 [(.r13, .var 112), (.r14, .var 102), (.r15, .ptr 0 104), (.rbp, .var 105)]
    (seamWords ++ scanWords ++ groupWords ++ tlsWords ++
      [⟨0, 592, 8, .var 107⟩, ⟨0, 600, 8, .var 108⟩, ⟨0, 608, 8, .lit 0⟩]) 903

/-- The `AtInstance` at code `344` (ghosts `81` to `89`). -/
def atWords : List Write :=
  [⟨0, 360, 8, .var 81⟩, ⟨0, 368, 8, .var 82⟩, ⟨0, 376, 8, .var 83⟩,
    ⟨0, 384, 8, .var 84⟩, ⟨0, 392, 8, .var 85⟩, ⟨0, 400, 8, .var 86⟩,
    ⟨0, 408, 8, .var 87⟩, ⟨0, 416, 8, .var 88⟩, ⟨0, 424, 8, .var 89⟩]

/-- **The `AtInstance` stored** (directive `1239`): RAX `n` (`1231`); `n` also at code `304`
(`1009`) and `n >> 32` at `528` (`996`). -/
def c1239 : Cut2 :=
  base 1239 [(.rax, .var 83)]
    (seamWords ++ tlsWords ++ atWords ++
      [⟨0, 320, 8, .var 83⟩, ⟨0, 544, 8, .bin .shr .W64 (.var 83) (.lit 32)⟩]) 1309

/-- **The accumulators XORed** (`.LBB220_286`, directive `1590`): RBX, R15 the XOR's `d0`, YMM4 its
`d1`, `d2`; R12, R13, R14, RBP reloaded (`1586`–`1589`); the accumulators' buffer at code `0` and
their count at `144`. -/
def c1590 : Cut2 :=
  let c := base 1590 [(.rbx, .var 116), (.r15, .var 117), (.r12, .var 38), (.r13, .var 31),
    (.r14, .ptr 3 0), (.rbp, .ptr 4 0)]
    (seamWords ++ atWords ++ [⟨0, 16, 8, .var 114⟩, ⟨0, 160, 8, .var 115⟩]) 1597
  { c with vregs := [(.mm4, [.var 118, .var 119, .var 120, .var 121])] }

end

/-! ## The model's values -/

@[expose] public section

variable [Kraken.Labels]

open ProverAsm.Model.KeccakGkr (weightedSlots stepGroups groupRow)

/-- The two weight tables `step_sums` reads: the committed outputs' and the caller's. -/
def wtsM (c : Call) : List (Array LeanVM.Parameters.E) := [cwM c, c.output.blockWeights]

/-- Table `k`'s weighted slots. -/
def slotsM (c : Call) (k : Nat) : List Nat := weightedSlots ((wtsM c).getD k #[])

/-- `step_sums`' groups. -/
def groupsM (c : Call) : List (Nat × List Nat) := stepGroups (wtsM c)

/-- Group `g`'s row of weights, `BitFold::new`'s argument. -/
def rowM (c : Call) (g : Nat × List Nat) : Array LeanVM.Parameters.E :=
  groupRow ((wtsM c).getD g.1 #[]) g.2

/-- Table `k`'s slots' buffer: ghost `103` for table `0`, `105` for table `1`. -/
def slotsBuf (g : Nat → BitVec 64) (k : Nat) : BitVec 64 := if k = 0 then g 103 else g 105

/-- `n`, the steps: `2^n_log`. -/
def nM (c : Call) : Nat := 2 ^ c.w.shape.nLog

/-- The steps `AtInstance::value` sums: whole chunks of `min 512 n`. -/
def valueSteps (c : Call) : Nat := nM c / min 512 (nM c) * min 512 (nM c)

/-- An `E` as the code's `F192`. -/
def ofE (x : LeanVM.Parameters.E) : ProverAsm.FieldE.F192 :=
  ⟨x.c0.lane.toBitVec, x.c1.lane.toBitVec, x.c2.lane.toBitVec⟩

/-- **The accumulators' XOR**: `eq[t].mul_unreduced(sums[t][0])` over the steps `t` of
`valueSteps`. -/
def accM (c : Call) : ProverAsm.FieldE.F192Unreduced :=
  (List.range (valueSteps c)).foldl (fun u t ↦ u.xor (ProverAsm.FieldE.mulUnreduced
    (ofE ((eqM c).getD t 0)) (ofE ((atM c).sums.getD (2 * t) 0)))) ⟨0, 0, 0⟩

/-- **A dispatch's vtable** at the label `l`: its `call` slot (offset `40`) the trampoline `tramp`,
its `48` bytes read bytes (`Rd`, so no write of the run reaches them) that do not wrap around. The
dispatches' segments take it as a hypothesis on the entry's memory; the composition turns each into
a field of `ProvePre`. -/
def ProveVt (Rd : BitVec 64 → Prop) (d : DataMem) (l tramp : Label) : Prop :=
  VtableSlotAt d (addrOf l) 40 (Kraken.label! tramp) ∧ NoWrap (addrOf l) 48 ∧
    ∀ i < 48, Rd (addrOf l + BitVec.ofNat 64 i)

/-! ## Layouts -/

/-- The `usize`s `xs` from `a`, 8 bytes each. -/
def UsizesAt (d : DataMem) (a : BitVec 64) (xs : List Nat) : Prop :=
  a.toNat + 8 * xs.length ≤ 2 ^ 64 ∧
    ∀ i (h : i < xs.length), ProverAsm.Statement.Commit.UsizeAt d (a + BitVec.ofNat 64 (8 * i)) xs[i]

/-- A heap `Vec`'s block, capacity `cap` of `size` bytes at `ptr`: none for capacity `0`. -/
def capBl (ptr cap : BitVec 64) (size : Nat) : List Region :=
  if cap = 0 then [] else [(ptr, size * cap.toNat)]

/-- **The groups** from `a`, 24 bytes each: table `k` at `0`, the slice's pointer at `8` (its
`usize`s the group's slots), its length at `16`. The slice lies in table `k`'s slots' buffer `sb k`
(`len k` entries), `o` entries in (`movq %r14, 8(%rax,%rcx,8)` with R14 the buffer stepped by
`8 · size`, `607`–`610`, `675`–`678`). -/
def GroupsAt (d : DataMem) (a : BitVec 64) (gs : List (Nat × List Nat)) (sb : Nat → BitVec 64)
    (len : Nat → Nat) : Prop :=
  a.toNat + 24 * gs.length ≤ 2 ^ 64 ∧
    ∀ i (h : i < gs.length), ∃ (sp : BitVec 64) (o : Nat),
      sp = sb gs[i].1 + BitVec.ofNat 64 (8 * o) ∧ o + gs[i].2.length ≤ len gs[i].1 ∧
      ProverAsm.Statement.Commit.UsizeAt d (a + BitVec.ofNat 64 (24 * i)) gs[i].1 ∧
      ProverAsm.Statement.Commit.UsizeAt d (a + BitVec.ofNat 64 (24 * i + 8)) sp.toNat ∧
      ProverAsm.Statement.Commit.UsizeAt d (a + BitVec.ofNat 64 (24 * i + 16)) gs[i].2.length ∧
      UsizesAt d sp gs[i].2

/-- **A `BitFold` at `a`** of the row `ws`, its blocks `T` (the byte tables) and `N` (the nibble
entries): `BitFold::new`'s result (`ProverX64V3Clmul.BitFold.NewPost`). -/
def FoldAt (d : DataMem) (a : BitVec 64) (ws : Array LeanVM.Parameters.E) (T N : BitVec 64) :
    Prop :=
  let nc := ws.size / 8; let bf := ProverAsm.Mle.bitFoldNew ws
  open ProverAsm.Statement.Commit in
  UsizeAt d a nc ∧ UsizeAt d (off a 8) T.toNat ∧ UsizeAt d (off a 16) nc ∧
    UsizeAt d (off a 24) (24 * nc) ∧ UsizeAt d (off a 32) N.toNat ∧
    UsizeAt d (off a 40) (24 * nc) ∧ UsizeAt d (off a 48) nc ∧
    (∀ j < nc, ∀ v < 259, BytesAt d (off T (6216 * j + 24 * v))
      (LeanVM.Parameters.E.toBytes (bf.tables j v))) ∧
    ∀ e < 24 * nc, ∀ h < 2, ∀ i < 32, d.get? (off N (64 * e + 32 * h + i)) = some (bf.nibbles e h i)

/-- A `BitFold`'s two blocks. -/
def foldBl (ws : Array LeanVM.Parameters.E) (tn : BitVec 64 × BitVec 64) : List Region :=
  [(tn.1, 6216 * (ws.size / 8)), (tn.2, 64 * (24 * (ws.size / 8)))]

/-- **`Vec<[F192; 2]>`'s entries** from `a`: entry `t` at `48 t`, its two `F192`s at `0` and `24`
the flat list's `2 t` and `2 t + 1`. -/
def PairsAt (R : BitVec 64 → Prop) (d : DataMem) (a : Nat) (xs : Array LeanVM.Parameters.E) :
    Prop :=
  a + 24 * xs.size ≤ 2 ^ 64 ∧ ∀ i < xs.size, F192At R d (BitVec.ofNat 64 (a + 24 * i)) (xs.getD i 0)

/-! ## The facts every seam carries -/

/-- **The facts from `267` that every seam keeps**: the shape's ghosts, `segments` (ghost `56`), the
segment, the point, the weights' clone, the first claim's `mu`, `eq`, the output claim's value and
the instance's `eq` table read bytes. -/
structure MidK (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  g30 : g 30 = BitVec.ofNat 64 c.w.shape.depth
  g31 : g 31 = BitVec.ofNat 64 c.w.shape.nLog
  g56 : g 56 = BitVec.ofNat 64 (24 / c.w.shape.depth)
  seg : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 36).toNat (segment c)
  segLen : g 37 = BitVec.ofNat 64 (segment c).length
  segCap : (segment c).length ≤ (g 35).toNat ∧ (g 35).toNat < 2 ^ 63
  segCap0 : segN c = 0 → g 35 = 0
  point : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 38).toNat (pointM c)
  pointLen : (pointM c).length = ptLen c ∧ g 39 = BitVec.ofNat 64 (ptLen c)
  clone : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 43).toNat c.output.weights
  weightsLen : c.output.weights.length = 1600
  mu : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (fr c 1560) (firstM c).mu
  eq : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 52).toNat (eqM c).toList
  eqLen : g 53 = BitVec.ofNat 64 (eqM c).size ∧ (eqM c).size ≤ (g 51).toNat ∧
    (g 51).toNat < 2 ^ 63
  value : F192At c.Rd c.m0.dmem (at' (reg c.m0 .r9) 72) c.output.value

/-- The run's blocks every seam keeps: the point's, the weights' clone, `eq`'s, the segment's. -/
def keptBl (c : Call) (g : Nat → BitVec 64) : List Region :=
  (g 38, 24 * ptLen c) :: (g 43, 38400) :: (g 52, 24 * (g 51).toNat) :: segBl c g

/-- The run with the blocks `bl`, of positive size and apart, the transcript after the segment. -/
def MidRun (c : Call) (bl : List Region) (d : MachineData) : Prop :=
  (∃ lines σc, RunAt c lines bl (sp1 c) σc d) ∧ (∀ b ∈ bl, 0 < b.2) ∧
    bl.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2

/-! ## The seams -/

/-- The scans' blocks: `committed_weights`', the slots', the groups'. -/
def blk702 (c : Call) (g : Nat → BitVec 64) : List Region :=
  keptBl c g ++ (g 61, 24 * (g 60).toNat) :: capBl (g 103) (g 104) 8 ++ capBl (g 105) (g 106) 8 ++
    capBl (g 101) (g 100) 24

/-- **`P702`**: the slots and the groups. -/
structure P702 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  k : MidK c g d
  run : MidRun c (blk702 c g) d
  /-- `committed_weights` (as `P267.cw`). -/
  cw : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 61).toNat (cwM c).toList
  cwLen : g 62 = BitVec.ofNat 64 (cwM c).size ∧ (cwM c).size ≤ (g 60).toNat ∧
    (g 60).toNat < 2 ^ 63
  bw : SliceAt 24 8 (F192At c.Rd) c.m0.dmem (g 54).toNat c.output.blockWeights.toList
  bwLen : g 55 = BitVec.ofNat 64 c.output.blockWeights.size
  /-- `block_weights`' length (`P267.bws`). -/
  bws : c.output.blockWeights.size = 64 * 2 ^ (shM c).slotLog
  /-- Table 0's slots (buffer `103`, capacity `104`) and table 1's (`105`, `106`). -/
  slots0 : UsizesAt d.dmem (g 103) (slotsM c 0) ∧ (slotsM c 0).length ≤ (g 104).toNat
  slots1 : UsizesAt d.dmem (g 105) (slotsM c 1) ∧ (slotsM c 1).length ≤ (g 106).toNat
  /-- The groups (`100` capacity, `101` buffer, `102` length). -/
  groups : GroupsAt d.dmem (g 101) (groupsM c) (slotsBuf g) fun k ↦ (slotsM c k).length
  groupsLen : g 102 = BitVec.ofNat 64 (groupsM c).length ∧ (groupsM c).length ≤ (g 100).toNat

/-- **`P883`**: `P702`'s facts, and the `BitFold`s (`Vec` capacity `107` the groups' count, buffer
`108`), their blocks `tns`; the dispatch's thread words. -/
structure P883 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  k : MidK c g d
  cw : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 61).toNat (cwM c).toList
  cwLen : g 62 = BitVec.ofNat 64 (cwM c).size ∧ (cwM c).size ≤ (g 60).toNat ∧
    (g 60).toNat < 2 ^ 63
  bw : SliceAt 24 8 (F192At c.Rd) c.m0.dmem (g 54).toNat c.output.blockWeights.toList
  bwLen : g 55 = BitVec.ofNat 64 c.output.blockWeights.size
  /-- `block_weights`' length, `64 · 2^slot_log`: `to_vec`'s clone (`1210`–`1227`) allocates. -/
  bws : c.output.blockWeights.size = 64 * 2 ^ (shM c).slotLog
  slots0 : UsizesAt d.dmem (g 103) (slotsM c 0) ∧ (slotsM c 0).length ≤ (g 104).toNat
  slots1 : UsizesAt d.dmem (g 105) (slotsM c 1) ∧ (slotsM c 1).length ≤ (g 106).toNat
  groups : GroupsAt d.dmem (g 101) (groupsM c) (slotsBuf g) fun k ↦ (slotsM c k).length
  groupsLen : g 102 = BitVec.ofNat 64 (groupsM c).length ∧ (groupsM c).length ≤ (g 100).toNat
  tls : g 112 = c.X.it ∧ g 113 = c.X.tb + BitVec.ofNat 64 c.X.dtp
  /-- The `BitFold`s, group `i`'s at `108 + 56 i`, its blocks `tns[i]`, with the run's. -/
  folds : ∃ tns : List (BitVec 64 × BitVec 64), tns.length = (groupsM c).length ∧
    g 107 = BitVec.ofNat 64 (groupsM c).length ∧
    (g 108).toNat + 56 * (groupsM c).length ≤ 2 ^ 64 ∧
    (∀ i (h : i < (groupsM c).length) (h' : i < tns.length),
      FoldAt d.dmem (g 108 + BitVec.ofNat 64 (56 * i)) (rowM c (groupsM c)[i]) tns[i].1 tns[i].2) ∧
    MidRun c (blk702 c g ++ capBl (g 108) (g 107) 56 ++
      ((groupsM c).zip tns).flatMap fun x ↦ foldBl (rowM c x.1) x.2) d

/-- The blocks from `AtInstance::new` on: `committed_weights`', `sums`' (48 bytes an entry), the
clone of `block_weights`. -/
def blk1239 (c : Call) (g : Nat → BitVec 64) : List Region :=
  keptBl c g ++ (g 85, 24 * (g 84).toNat) :: capBl (g 82) (g 81) 48 ++ capBl (g 88) (g 87) 24

/-- **The `AtInstance`** at code `344` (ghosts `81`–`89`), the model's `atM c`. -/
structure AtI (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  sums : PairsAt (fun _ ↦ True) d.dmem (g 82).toNat (atM c).sums
  sumsLen : (atM c).sums.size = 2 * nM c ∧ g 83 = BitVec.ofNat 64 (nM c) ∧ nM c ≤ (g 81).toNat
  cw : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 85).toNat (cwM c).toList
  cwLen : g 86 = BitVec.ofNat 64 (cwM c).size ∧ (cwM c).size ≤ (g 84).toNat ∧
    (g 84).toNat < 2 ^ 63
  bw : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 88).toNat c.output.blockWeights.toList
  bwLen : g 89 = BitVec.ofNat 64 c.output.blockWeights.size ∧ g 87 = g 89

/-- **`P1239`**: the `AtInstance`, the run with its blocks; the dispatch's thread words. -/
structure P1239 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  k : MidK c g d
  ai : AtI c g d
  tls : g 112 = c.X.it ∧ g 113 = c.X.tb + BitVec.ofNat 64 c.X.dtp
  run : MidRun c (blk1239 c g) d

/-- The code's `F192Unreduced` in RBX, R15 (`d0`'s low and high words) and YMM4's lanes (`d1`,
`d2`). -/
def accOf (g : Nat → BitVec 64) : ProverAsm.FieldE.F192Unreduced :=
  ⟨g 117 ++ g 116, g 119 ++ g 118, g 121 ++ g 120⟩

/-- **`P1590`**: the `AtInstance`; the accumulators' XOR `accM c` in registers; their buffer
(`114`, `128` bytes each of the `115` workers) a block of the run. -/
structure P1590 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  k : MidK c g d
  ai : AtI c g d
  acc : accOf g = accM c
  run : MidRun c (blk1239 c g ++ capBl (g 114) (g 115) 128) d

end

end ProverX64V3Clmul.KeccakGkr.Prove
