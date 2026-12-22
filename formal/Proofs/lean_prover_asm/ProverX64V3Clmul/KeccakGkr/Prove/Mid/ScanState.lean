module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanK

/-!
# `Witness::prove`'s slot scans and groups: the facts at each cut (x86-64)

The predicates of `ScanCuts`' cuts, each over `ScanK` (`ScanK.lean`), generic in the table `k`
(`0`: `committed_weights`, `1`: the output's `block_weights`); `s` is the slot, ghost `64`, `w` the
table's weights `wM c k`.

| predicate | cuts (`k = 0`, `k = 1`) | the scans' blocks | facts |
| --- | --- | --- | --- |
| `PA` | `c289`, `c457` | `preBl` | phase `a`: `s` below the slots, none before it weighted, region `9` the slot |
| `PAi` | `c298`, `c466` | `preBl` | and the inner loop: offset `66 = 48 t`, the slot's first `2 t` weights zero |
| `PAm` | `c317`, `c489` | `preBl` | slot `s` weighted, `malloc(32)`'s result `69` null or a new block |
| `PAb` | `c319`, `c491` | `preBl`, `(69, 32)` | the block |
| `PB` | `c347`, `c507` | `preBl`, `tblBl` | phase `b`: the `Vec` holds `slotsUpto w s` (`VecB`) |
| `PBi` | `c361`, `c523` | `preBl`, `tblBl` | and the inner loop |
| `PPush` | `c337`, `c414`, `c584` | `preBl`, `tblBl` | slot `s` weighted, room in the `Vec` |
| `PRe` | `c398`, `c564` | `preBl` | the `Vec` full, `realloc`'s result `77` null or the new block, `78` its capacity |
| `PGl` | `c616`, `c684` | `tblBl 0`, `tblBl 1`, `grpBl` | the groups' loop: `GrpDone`, `71` the slots left |
| `PGp` | `c632`, `c605`, `c699`, `c673` | as `PGl` | a group's push: `73` its size, `71` the slots left after it, room |

Every predicate has the tables before `k` scanned (`Prior`). The edges' ghosts (`ScanCuts`) carry
each predicate to the next; `P702.of_scan` gives `P702` from `PGl`'s facts with every group done.

`GrpDone c k j gs`: table `k`'s first `j` slots grouped, the groups so far `gs` at `101` (its
length `102`, at most its capacity `100`), the slots left from `72`; `groupsM c` is `gs`, then the
groups of the slots left, then table `1`'s (for `k = 0`). `GrpDone.next` is a group's push in the
model.

The satisfiability witnesses (`ScanWitness`, at the end): a memory holding table `k`'s `Vec`
(`usizesAt_witness`) and the groups (`groupsAt_witness`) at the code's layout, and the facts'
arithmetic at each kind of cut (`vecB_sat`, `grp_sat`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.KeccakGkr (slotsUpto slotW grpSize)

@[expose] public section

variable [Kraken.Labels]

/-- The slot (ghost `64`). -/
abbrev sOf (g : Nat → BitVec 64) : Nat := (g 64).toNat

/-- **The inner loop** of a slot of table `k`: the offset `66` is `48 t` for a `t < 32`, and the
slot's first `2 t` weights are zero (the loop tests two at a time). -/
def InnerAt (c : Call) (k : Nat) (g : Nat → BitVec 64) : Prop :=
  ∃ t < 32, g 66 = BitVec.ofNat 64 (48 * t) ∧ ∀ z < 2 * t, (wM c k).getD (64 * sOf g + z) 0 = 0

/-- **Phase `b`'s `Vec`** of table `k` at slot `s`: it holds the weighted slots before `s`, at
least one, their count `slotsCnt`, its capacity at least `4` and below `2^60` (`isize::MAX / 8`). -/
structure VecB (c : Call) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  slots : UsizesAt d.dmem (slotsBuf g k) (slotsUpto (wM c k) (sOf g))
  cnt : slotsCnt g k = BitVec.ofNat 64 (slotsUpto (wM c k) (sOf g)).length
  pos : 0 < (slotsUpto (wM c k) (sOf g)).length
  le : (slotsUpto (wM c k) (sOf g)).length ≤ (slotsCap g k).toNat
  cap4 : 4 ≤ (slotsCap g k).toNat
  capLt : (slotsCap g k).toNat < 2 ^ 60

/-! ## The scans -/

/-- **Phase `a`, slot `s`** of table `k` (`c289`, `c457`): `s` below the table's slots, no slot
before it weighted; region `9` the slot's `64` weights (ghost `65`). -/
structure PA (c : Call) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  sk : ScanK c (preBl g k) g d
  prior : Prior c k g d
  lt : sOf g < nSlots c k
  base : g 65 = wBuf g k + BitVec.ofNat 64 (1536 * sOf g)
  none : slotsUpto (wM c k) (sOf g) = []

/-- **Phase `a`'s inner loop** (`c298`, `c466`). -/
structure PAi (c : Call) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends PA c k g d where
  inner : InnerAt c k g

/-- **After the first weighted slot's `malloc(32)`** (`c317`, `c489`): slot `s` weighted, the result
(ghost `69`) null or a new block of the run. -/
structure PAm (c : Call) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  sk : ScanK c (preBl g k) g d
  prior : Prior c k g d
  lt : sOf g < nSlots c k
  none : slotsUpto (wM c k) (sOf g) = []
  w : slotW (wM c k) (sOf g) = true
  res : g 69 = 0 ∨ g 69 ≠ 0 ∧ MidRun c (scanBl c g (preBl g k ++ [(g 69, 32)])) d

/-- **The first weighted slot's block** (`c319`, `c491`): `(69, 32)` a block of the run. -/
structure PAb (c : Call) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  sk : ScanK c (preBl g k ++ [(g 69, 32)]) g d
  prior : Prior c k g d
  lt : sOf g < nSlots c k
  none : slotsUpto (wM c k) (sOf g) = []
  w : slotW (wM c k) (sOf g) = true

/-- **Phase `b`, slot `s`** of table `k` (`c347`, `c507`): the `Vec` (`VecB`), its block among the
run's; region `9` the slot. -/
structure PB (c : Call) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  sk : ScanK c (preBl g k ++ tblBl g k) g d
  prior : Prior c k g d
  lt : sOf g < nSlots c k
  base : g 65 = wBuf g k + BitVec.ofNat 64 (1536 * sOf g)
  vb : VecB c k g d

/-- **Phase `b`'s inner loop** (`c361`, `c523`). -/
structure PBi (c : Call) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends PB c k g d where
  inner : InnerAt c k g

/-- **A push of slot `s`** (`c337`, `c414`, `c584`): `s` weighted, room in the `Vec`; region `9`
the entry (ghost `75`, `slotsBuf + 8 · count`). -/
structure PPush (c : Call) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  sk : ScanK c (preBl g k ++ tblBl g k) g d
  prior : Prior c k g d
  lt : sOf g < nSlots c k
  w : slotW (wM c k) (sOf g) = true
  vb : VecB c k g d
  room : (slotsUpto (wM c k) (sOf g)).length < (slotsCap g k).toNat

/-- **After `realloc`** (`c398`, `c564`): slot `s` weighted, the `Vec` full; its new capacity (ghost
`78`) twice the old, below `2^60`; the result (ghost `77`) null, or the new block of the run, which
replaces the old one and holds the slots. -/
structure PRe (c : Call) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  sk : ScanK c (preBl g k) g d
  prior : Prior c k g d
  lt : sOf g < nSlots c k
  w : slotW (wM c k) (sOf g) = true
  cnt : slotsCnt g k = BitVec.ofNat 64 (slotsUpto (wM c k) (sOf g)).length
  full : (slotsUpto (wM c k) (sOf g)).length = (slotsCap g k).toNat
  cap4 : 4 ≤ (slotsCap g k).toNat
  ncap : (g 78).toNat = 2 * (slotsCap g k).toNat ∧ (g 78).toNat < 2 ^ 60
  res : g 77 = 0 ∨ g 77 ≠ 0 ∧ MidRun c (scanBl c g (preBl g k ++ [(g 77, 8 * (g 78).toNat)])) d ∧
    UsizesAt d.dmem (g 77) (slotsUpto (wM c k) (sOf g))

/-! ## The groups -/

/-- **Table `k`'s first `j` slots grouped**: the groups so far `gs` at `101` (length `102`, at most
the capacity `100`), each a slice of its table's `Vec`; `groupsM c` is `gs`, then the groups of
table `k`'s slots left, then table `1`'s (for `k = 0`); the slots left from `72`. -/
structure GrpDone (c : Call) (k j : Nat) (gs : List (Nat × List Nat)) (g : Nat → BitVec 64)
    (d : MachineData) : Prop where
  le : j ≤ (slotsM c k).length
  split : groupsM c = gs ++ grps k ((slotsM c k).drop j) ++ (if k = 0 then tblGroups c 1 else [])
  grp : GroupsAt d.dmem (g 101) gs (slotsBuf g) fun k ↦ (slotsM c k).length
  len : g 102 = BitVec.ofNat 64 gs.length
  cap : gs.length ≤ (g 100).toNat
  start : g 72 = slotsBuf g k + BitVec.ofNat 64 (8 * j)

/-- The groups' cuts' blocks: both tables' and the groups'. -/
def grpsBl (g : Nat → BitVec 64) : List Region := tblBl g 0 ++ tblBl g 1 ++ grpBl g

/-- **Table `k`'s groups' loop** (`c616`, `c684`): `j` of its slots grouped, some left, their
count `71`. -/
structure PGl (c : Call) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  sk : ScanK c (grpsBl g) g d
  prior : Prior c 2 g d
  head : ∃ j gs, GrpDone c k j gs g d ∧ j < (slotsM c k).length ∧
    g 71 = BitVec.ofNat 64 ((slotsM c k).length - j)

/-- **A group's push** (`c632` after `grow_one`, `c605`; `c699`, `c673`): its size `73`
(`grpSize` of the slots left), the slots left after it `71`, room in the groups' `Vec`; at `c605`,
`c673` region `8` the entry (ghost `74`, `101 + 24 · 102`). -/
structure PGp (c : Call) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  sk : ScanK c (grpsBl g) g d
  prior : Prior c 2 g d
  mid : ∃ j gs, GrpDone c k j gs g d ∧ j < (slotsM c k).length ∧
    (g 73).toNat = grpSize ((slotsM c k).length - j) ∧
    g 71 = BitVec.ofNat 64 ((slotsM c k).length - j - grpSize ((slotsM c k).length - j)) ∧
    gs.length < (g 100).toNat

/-! ## The cuts' predicates -/

abbrev P289 (c : Call) := PA c 0
abbrev P298 (c : Call) := PAi c 0
abbrev P317 (c : Call) := PAm c 0
abbrev P319 (c : Call) := PAb c 0
abbrev P347 (c : Call) := PB c 0
abbrev P361 (c : Call) := PBi c 0
abbrev P337 (c : Call) := PPush c 0
abbrev P414 (c : Call) := PPush c 0
abbrev P398 (c : Call) := PRe c 0
abbrev P457 (c : Call) := PA c 1
abbrev P466 (c : Call) := PAi c 1
abbrev P489 (c : Call) := PAm c 1
abbrev P491 (c : Call) := PAb c 1
abbrev P507 (c : Call) := PB c 1
abbrev P523 (c : Call) := PBi c 1
abbrev P584 (c : Call) := PPush c 1
abbrev P564 (c : Call) := PRe c 1
abbrev P616 (c : Call) := PGl c 0
abbrev P632 (c : Call) := PGp c 0
abbrev P605 (c : Call) := PGp c 0
abbrev P684 (c : Call) := PGl c 1
abbrev P699 (c : Call) := PGp c 1
abbrev P673 (c : Call) := PGp c 1

end

/-! ## Lemmas -/

public section

variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d d' : MachineData} {k : Nat}

theorem prior_zero : Prior c 0 g d := fun _ h ↦ absurd h (Nat.not_lt_zero _)

theorem prior_one (h : TblDone c 0 g d) : Prior c 1 g d := fun j hj ↦ by
  obtain rfl : j = 0 := by omega
  exact h

theorem prior_two (h0 : TblDone c 0 g d) (h1 : TblDone c 1 g d) : Prior c 2 g d := fun j hj ↦ by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact h0
  · exact h1

theorem Prior.keep {n : Nat} (h : Prior c n g d) (hag : ∀ j < n, AgreeBl (tblBl g j) d.dmem d'.dmem) :
    Prior c n g d' := fun j hj ↦ (h j hj).keep (hag j hj)

theorem Prior.congr {n : Nat} (h : Prior c n g d)
    (e : ∀ i ∈ [67, 70, 103, 104, 105, 106], g' i = g i) : Prior c n g' d :=
  fun j hj ↦ (h j hj).congr e

/-- `GrpDone` reads only the groups' ghosts (`72`, `100` to `102`) and the slots' buffers (`103`,
`105`). -/
theorem GrpDone.congr {j : Nat} {gs : List (Nat × List Nat)} (h : GrpDone c k j gs g d)
    (e : ∀ i ∈ [72, 100, 101, 102, 103, 105], g' i = g i) : GrpDone c k j gs g' d := by
  have hsb : slotsBuf g' = slotsBuf g := by
    funext k; simp only [slotsBuf, e 103 (by simp), e 105 (by simp)]
  exact ⟨h.le, h.split, by rw [e 101 (by simp), hsb]; exact h.grp, (e 102 (by simp)).trans h.len,
    by rw [e 100 (by simp)]; exact h.cap, by rw [e 72 (by simp), hsb]; exact h.start⟩

/-- **A group's push in the model**: the group of the slots left from `j`, its first `grpSize`. -/
theorem GrpDone.split_next {j : Nat} {gs : List (Nat × List Nat)} (h : GrpDone c k j gs g d)
    (hj : j < (slotsM c k).length) :
    groupsM c = (gs ++ [(k, ((slotsM c k).drop j).take (grpSize ((slotsM c k).length - j)))]) ++
      grps k ((slotsM c k).drop (j + grpSize ((slotsM c k).length - j))) ++
      (if k = 0 then tblGroups c 1 else []) := by
  rw [h.split, grps_drop hj]
  simp

/-- **Every group done**: table `1`'s slots all grouped, the groups are `groupsM c`. -/
theorem GrpDone.final {gs : List (Nat × List Nat)}
    (h : GrpDone c 1 (slotsM c 1).length gs g d) : gs = groupsM c := by
  rw [h.split]
  simp [grps_nil]

/-- **`P702` from the groups' facts**: the scans' run with both tables' and the groups' blocks,
both tables scanned, every group done. -/
theorem P702.of_scan (hk : ScanK c (grpsBl g) g d) (hp : Prior c 2 g d)
    {gs : List (Nat × List Nat)} (hg : GrpDone c 1 (slotsM c 1).length gs g d)
    (hbws : c.output.blockWeights.size = 64 * 2 ^ (shM c).slotLog) : P702 c g d := by
  have h0 := hp 0 (by decide)
  have h1 := hp 1 (by decide)
  have hgs := hg.final
  subst hgs
  exact ⟨hk.k, by rw [blk702_eq]; exact hk.run, hk.cw, hk.cwLen, hk.bw, hk.bwLen, hbws,
    ⟨h0.slots, h0.le⟩, ⟨h1.slots, h1.le⟩, hg.grp, ⟨hg.len, hg.cap⟩⟩

/-- **Table `k` scanned at its last slot**: phase `b`'s `Vec` after the slots below `s + 1 =`
the table's count. -/
theorem TblDone.of_vec {xs : List Nat} (hs : xs = slotsM c k)
    (hu : UsizesAt d.dmem (slotsBuf g k) xs) (hle : xs.length ≤ (slotsCap g k).toNat)
    (hn : slotsCnt g k = BitVec.ofNat 64 xs.length) : TblDone c k g d := by
  subst hs
  exact ⟨hu, hle, hn⟩

/-- The slots up to the table's last are the table's. -/
theorem slotsUpto_last {s : Nat} (hs : s < nSlots c k) (hl : nSlots c k ≤ s + 1) :
    slotsUpto (wM c k) (s + 1) = slotsM c k := by
  rw [slotsM_eq, show nSlots c k = s + 1 by omega]

end

end ProverX64V3Clmul.KeccakGkr.Prove
