module

public import ProverAsm.Commit.X64.RunLayers.Quad.Setup
public import ProverAsm.Commit.X64.RunLayers.Quad.Bfly

/-!
# The radix-4 closure: the inner loop's facts

The inner loop takes group `i`'s lanes `c … c + 7`, from lane `c` at its head `c306`. Lane `l` of
group `i` starts as the input's four words `xin a d0 i l r`, row `r` the group's row in slab `r`.
The first stage (twiddle `0`) takes the pairs of rows `(0, 2)` and `(1, 3)` to `y1`; the second
(twiddle `1`) the pair `(0, 1)`, the third (twiddle `2`) the pair `(2, 3)`: `grpOut` (`grpOut_eq`).

- `QL` (`Inv.lean`): the facts every cut of the loop carries: `P11`, the twiddles, `quarter`
  (`55`), `num_ntts` (`56`);
- `LaneG`: group `i`'s rows and the source's, lane `c` next (`58`);
- `ChunkG`, `SrcG`: the rows' chunks at lane `c`, regions `13` to `16` and `17` to `20`;
- `S1L`, `S2L`: the 32 lanes after the first stage, after the second.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Model.Ntt ProverAsm.Statement.Commit
open LeanVM.Parameters
open ProverAsm.Commit.X64.RunLayers.Lone (kAt_load)

set_option Elab.async false

@[expose] public section

/-! ## The schedule on a lane -/

/-- **The radix-4 schedule** on four words: the first stage on `(0, 2)` and `(1, 3)`, then `(0, 1)`
and `(2, 3)`. -/
theorem run4 (t : Array K) (x0 x1 x2 x3 : K) :
    runSchedule radix4Schedule t [x0, x1, x2, x3] =
      [(bfly (t.getD 1 0) (bfly (t.getD 0 0) x0 x2).1 (bfly (t.getD 0 0) x1 x3).1).1,
        (bfly (t.getD 1 0) (bfly (t.getD 0 0) x0 x2).1 (bfly (t.getD 0 0) x1 x3).1).2,
        (bfly (t.getD 2 0) (bfly (t.getD 0 0) x0 x2).2 (bfly (t.getD 0 0) x1 x3).2).1,
        (bfly (t.getD 2 0) (bfly (t.getD 0 0) x0 x2).2 (bfly (t.getD 0 0) x1 x3).2).2] := by
  simp only [runSchedule, radix4Schedule, List.foldl_cons, List.foldl_nil, List.getD_cons_zero,
    List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]

/-- Row `r`'s word of lane `l` of group `i` in the input `d0`. -/
def xin (a : QuadArgs) (d0 : DataMem) (i l r : Nat) : K := qinAt a d0 (r * a.q + i) l

/-- Row `r`'s word of lane `l` of group `i` after the first stage. -/
def y1 (a : QuadArgs) (d0 : DataMem) (i l r : Nat) : K :=
  let o := bfly (a.tws.getD 0 0) (xin a d0 i l (r % 2)) (xin a d0 i l (r % 2 + 2))
  if r < 2 then o.1 else o.2

/-- **A lane after the schedule**, from the first stage's words. -/
theorem grpOut_eq (a : QuadArgs) (d0 : DataMem) (i l : Nat) :
    grpOut a d0 i l =
      [(bfly (a.tws.getD 1 0) (y1 a d0 i l 0) (y1 a d0 i l 1)).1,
        (bfly (a.tws.getD 1 0) (y1 a d0 i l 0) (y1 a d0 i l 1)).2,
        (bfly (a.tws.getD 2 0) (y1 a d0 i l 2) (y1 a d0 i l 3)).1,
        (bfly (a.tws.getD 2 0) (y1 a d0 i l 2) (y1 a d0 i l 3)).2] := by
  simp only [grpOut, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, run4, y1, xin]
  simp

/-! ## The loop's facts -/

/-- A ghost as `K`. -/
def kg (g : Nat → BitVec 64) (j : Nat) : K := K.ofLane (UInt64.ofBitVec (g j))

section
variable [Host]

/-- **Group `i`'s rows, lane `c` next**, with a source (`s`) or without: the group's index (`41`), its
rows in the block (`42` to `45`), lane `c` (`58`); with a source, its first row (`46`), the next
group's (`47`), its other rows (`61` to `63`) and the next group's (`72` to `74`), its rows `2` and
`3` at lane `c` (`59`, `60`); without, `46` and `47` zero. -/
def LaneG (a : QuadArgs) (g : Nat → BitVec 64) (s : Bool) (i c : Nat) : Prop :=
  g 41 = BitVec.ofNat 64 i ∧ g 42 = qrow a 0 i ∧ g 43 = qrow a 1 i ∧ g 44 = qrow a 2 i ∧
    g 45 = qrow a 3 i ∧ g 58 = BitVec.ofNat 64 c ∧
    match a.src with
    | none => s = false ∧ g 46 = 0 ∧ g 47 = 0
    | some (p, _) => s = true ∧ g 46 = srow a p 0 i ∧ g 47 = srow a p 0 (i + 1) ∧
        g 61 = srow a p 1 i ∧ g 62 = srow a p 2 i ∧ g 63 = srow a p 3 i ∧
        g 72 = srow a p 1 (i + 1) ∧ g 73 = srow a p 2 (i + 1) ∧ g 74 = srow a p 3 (i + 1) ∧
        g 59 = srow a p 2 i + BitVec.ofNat 64 (8 * c) ∧ g 60 = srow a p 3 i + BitVec.ofNat 64 (8 * c)

/-- The block's rows' chunks at lane `c` (regions `13` to `16`). -/
def ChunkG (a : QuadArgs) (g : Nat → BitVec 64) (i c : Nat) : Prop :=
  ∀ r < 4, g (64 + r) = qrow a r i + BitVec.ofNat 64 (8 * c)

/-- The source's rows' chunks at lane `c` (regions `17` to `20`). -/
def SrcG (a : QuadArgs) (g : Nat → BitVec 64) (i c : Nat) : Prop :=
  ∃ p len, a.src = some (p, len) ∧ ∀ r < 4, g (68 + r) = srow a p r i + BitVec.ofNat 64 (8 * c)

/-- **The lanes after the first stage**: YMM`2r` and YMM`2r+1` hold row `r`'s eight. -/
def S1L (a : QuadArgs) (d0 : DataMem) (g : Nat → BitVec 64) (i c : Nat) : Prop :=
  ∀ r < 4, ∀ h < 2, ∀ t < 4, kg g (80 + 4 * (2 * r + h) + t) = y1 a d0 i (c + 4 * h + t) r

/-- **The lanes after the second stage**: row `0`'s the pair `(0, 1)`'s top, the others as after the
first. -/
def S2L (a : QuadArgs) (d0 : DataMem) (g : Nat → BitVec 64) (i c : Nat) : Prop :=
  ∀ r < 4, ∀ h < 2, ∀ t < 4, kg g (80 + 4 * (2 * r + h) + t) =
    if r = 0 then
      (bfly (a.tws.getD 1 0) (y1 a d0 i (c + 4 * h + t) 0) (y1 a d0 i (c + 4 * h + t) 1)).1
    else y1 a d0 i (c + 4 * h + t) r

/-- **The inner loop's head** (`c306`): group `i`, lane `c` next with `c + 8 ≤ n`. -/
def P306 (S : Nat) (a : QuadArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  QL S a m0 g d ∧ ∃ i < a.q, ∃ c, c + 8 ≤ a.n ∧ LaneG a g s i c ∧ QRows a m0.dmem d.dmem i c

/-- **Before the loads** (`c320`, `c330`): also the chunks. -/
def P330 (S : Nat) (a : QuadArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  QL S a m0 g d ∧ ∃ i < a.q, ∃ c, c + 8 ≤ a.n ∧ LaneG a g s i c ∧ ChunkG a g i c ∧
    (s = true → SrcG a g i c) ∧ QRows a m0.dmem d.dmem i c

/-- **The second stage** (`c405`): the lanes after the first. -/
def P405 (S : Nat) (a : QuadArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  QL S a m0 g d ∧ ∃ i < a.q, ∃ c, c + 8 ≤ a.n ∧ LaneG a g s i c ∧ ChunkG a g i c ∧
    QRows a m0.dmem d.dmem i c ∧ S1L a m0.dmem g i c

/-- **The third stage** (`c432`): the lanes after the second. -/
def P432 (S : Nat) (a : QuadArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  QL S a m0 g d ∧ ∃ i < a.q, ∃ c, c + 8 ≤ a.n ∧ LaneG a g s i c ∧ ChunkG a g i c ∧
    QRows a m0.dmem d.dmem i c ∧ S2L a m0.dmem g i c

/-- **The tail's head** (`c229`): group `i`, lane `c` next with fewer than eight lanes left. -/
def P229 (S : Nat) (a : QuadArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  QL S a m0 g d ∧ ∃ i < a.q, ∃ c ≤ a.n, a.n < c + 8 ∧ LaneG a g s i c ∧ QRows a m0.dmem d.dmem i c

end

/-! ## The measure

Group `i` (ghost `41`) weighs `q - i` times a width `Wq = 4n + 128` above every position, less its
position. The positions: the group's head `c193` `0`; with lane `c` next (ghost `58`), the inner
loop's cuts `4c + 1` (`c306`) to `4c + 4` (`c432`), the tail's head `4c + 5`; the tail's cuts from
`4n + 6` on. -/

/-- The measure's width per group, above every position. -/
def Wq (a : QuadArgs) : Nat := 4 * a.n + 128

/-- **The measure at a cut of group `g 41`** at position `p`. -/
def grpM (a : QuadArgs) (g : Nat → BitVec 64) (p : Nat) : Nat :=
  (a.q - (g 41).toNat) * Wq a + (Wq a - 1 - p)

/-- The measure at a lane's cut `k` (`1` `c306`, `2` `c320` and `c330`, `3` `c405`, `4` `c432`, `5`
`c229`), lane `g 58` next. -/
def μLane (k : Nat) (a : QuadArgs) (g : Nat → BitVec 64) : Nat := grpM a g (4 * (g 58).toNat + k)

/-- **On in a group.** -/
theorem grpM_same {a : QuadArgs} {g g' : Nat → BitVec 64} {p p' : Nat} (h41 : g' 41 = g 41)
    (hp : p < p') (hW : p + 1 < Wq a) : grpM a g' p' < grpM a g p := by
  unfold grpM at *
  rw [h41]
  omega

/-- **The next group.** -/
theorem grpM_next {a : QuadArgs} {g g' : Nat → BitVec 64} {i : Nat}
    (h41 : g 41 = BitVec.ofNat 64 i) (h41' : g' 41 = BitVec.ofNat 64 (i + 1)) (hi : i < a.q)
    (hq : a.q < 2 ^ 64) (p p' : Nat) : grpM a g' p' < grpM a g p := by
  have : 0 < Wq a := by unfold Wq; omega
  unfold grpM
  rw [h41, h41', BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), show a.q - i = a.q - (i + 1) + 1 by omega, Nat.add_one_mul]
  omega

/-- **On to lane `c'`** from lane `c`, cut `k` to cut `k'`. -/
theorem μLane_lt {a : QuadArgs} {g g' : Nat → BitVec 64} {k k' c c' : Nat} (h41 : g' 41 = g 41)
    (h58 : g 58 = BitVec.ofNat 64 c) (h58' : g' 58 = BitVec.ofNat 64 c') (hn : a.n < 2 ^ 64)
    (hc : c ≤ a.n) (hc' : c' ≤ a.n) (hk : k ≤ 5) (hlt : 4 * c + k < 4 * c' + k') :
    μLane k' a g' < μLane k a g := by
  unfold μLane
  rw [h58, h58', BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  exact grpM_same h41 hlt (by unfold Wq; omega)



/-! ## The chunks at lane `c` -/

/-- The source's block: where it starts in the source. -/
def srcBlk (a : QuadArgs) (p : BitVec 64) : BitVec 64 := p + BitVec.ofNat 64 (8 * a.start)

/-- Row `r`'s chunk at lane `c`, as an offset into the block. -/
theorem qrow_chunk (a : QuadArgs) (r i c : Nat) :
    qrow a r i + BitVec.ofNat 64 (8 * c) = a.blk + BitVec.ofNat 64 (8 * ((r * a.q + i) * a.n + c)) := by
  rw [qrow, addr_add, Nat.mul_add]

/-- The source's row `r`'s chunk at lane `c`, as an offset into the source's block. -/
theorem srow_chunk (a : QuadArgs) (p : BitVec 64) (r i c : Nat) :
    srow a p r i + BitVec.ofNat 64 (8 * c) =
      srcBlk a p + BitVec.ofNat 64 (8 * ((r * a.q + i) * a.n + c)) := by
  rw [srow, srcBlk, addr_add, addr_add, ← Nat.mul_add, ← Nat.mul_add, Nat.add_assoc]

/-- A chunk of eight words of row `r` of group `i` lies in a block of `be` words. -/
theorem chunk_in (a : QuadArgs) {i c r : Nat} (hi : i < a.q) (hr : r < 4) (hc : c + 8 ≤ a.n) :
    8 * ((r * a.q + i) * a.n + c) + 64 ≤ 8 * a.be := by
  have := qword_in a (r := r * a.q + i) (l := c + 7) (slab_row_lt hr hi) (by omega)
  omega

/-- Two rows' chunks at the same lane are apart. -/
theorem chunk_apart (a : QuadArgs) {i c r r2 : Nat} (hi : i < a.q) (hc : c + 8 ≤ a.n) (hne : r ≠ r2) :
    8 * ((r * a.q + i) * a.n + c) + 64 ≤ 8 * ((r2 * a.q + i) * a.n + c) ∨
      8 * ((r2 * a.q + i) * a.n + c) + 64 ≤ 8 * ((r * a.q + i) * a.n + c) := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : r * a.q + i + 1 ≤ r2 * a.q + i := by
      have := Nat.mul_le_mul_right a.q hlt
      rw [Nat.succ_mul] at this
      omega
    have := Nat.mul_le_mul_right a.n h1
    rw [Nat.succ_mul] at this
    omega
  · have h1 : r2 * a.q + i + 1 ≤ r * a.q + i := by
      have := Nat.mul_le_mul_right a.q hlt
      rw [Nat.succ_mul] at this
      omega
    have := Nat.mul_le_mul_right a.n h1
    rw [Nat.succ_mul] at this
    omega

/-! ## The loop's regions -/

section
variable [Host] {k S : Nat} {a : QuadArgs} {m0 : MachineData}

/-- The source's block, in numbers: off the stack, not wrapping, apart from the block. -/
theorem src_toNat (h : QuadPre S a m0) {p : BitVec 64} {len : Nat} (hs : a.src = some (p, len)) :
    (srcBlk a p).toNat + 8 * a.be ≤ 2 ^ 64 ∧
      ((srcBlk a p).toNat + 8 * a.be ≤ (rspOf m0).toNat - S ∨
        (rspOf m0).toNat + 8 ≤ (srcBlk a p).toNat) ∧
      Apart (srcBlk a p) (8 * a.be) a.blk (8 * a.be) ∧
      Mapped m0.dmem (srcBlk a p) (8 * a.be) := by
  obtain ⟨-, -, -, hm, ho, hap⟩ := src_some h hs
  rw [offStack_iff (stack_facts h).1] at ho
  exact ⟨ho.1, ho.2, hap, hm⟩

/-- **The regions of a loop cut**: `R13`'s, then `X`'s. -/
theorem rsX_R {B : Cut} {X : List (Nat × Nat)} (hB : B.rs = rs13 ++ X) {g : Nat → BitVec 64}
    (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48) (h5 : g 5 = a.env) (hG : G11 a m0 g) :
    B.regions g = R13 a m0 ++ X.map fun p => (g p.1, p.2) := by
  have := rs13_R (B := { B with rs := rs13 }) rfl h17 h5 hG
  show B.rs.map (fun p => (g p.1, p.2)) = _
  rw [hB, List.map_append, ← this]
  rfl

/-- `R13`'s region `r < 13` of a loop cut. -/
theorem R13_get {B : Cut} {g : Nat → BitVec 64} {L : List (BitVec 64 × Nat)}
    (hR : B.regions g = R13 a m0 ++ L) {r : Nat} (hr : r < 13) :
    (B.regions g)[r]? = (R13 a m0)[r]? := by
  rw [hR, List.getElem?_append_left (by simp [R13, R10]; omega)]

/-- **`R13`'s regions and a chunk of the block** are apart. -/
theorem R13_apart (h : QuadPre S a m0) (hS : 800 ≤ S) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (R13 a m0)[r]? = some (b, n)) {x : BitVec 64} {w : Nat} (h1 : a.blk.toNat ≤ x.toNat)
    (h2 : x.toNat + w ≤ a.blk.toNat + 8 * a.be) : Apart x w b n ∧ Apart b n x w := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbo⟩ := pre_parts h
  have hg := frame_geom 680 (m0 := m0) (by omega)
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  rw [offStack_iff hS0] at hbo
  unfold Apart
  rcases R13_cases hr with hx | hx | hx
  · obtain ⟨-, -, -, hap⟩ := offs_ok h _ hx
    unfold Apart at hap
    dsimp only at hap
    omega
  · cases hx
    rw [h48]
    omega
  · cases hx
    omega

/-- **`R13`'s writable regions and a chunk of the source's block** are apart: the frames, on the
stack. -/
theorem R13_apart_src (h : QuadPre S a m0) (hS : 800 ≤ S) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (R13 a m0)[r]? = some (b, n)) (hr4 : r = 0 ∨ r = 4) {p : BitVec 64} {len : Nat}
    (hs : a.src = some (p, len)) {x : BitVec 64} {w : Nat}
    (h1 : (srcBlk a p).toNat ≤ x.toNat)
    (h2 : x.toNat + w ≤ (srcBlk a p).toNat + 8 * a.be) : Apart x w b n ∧ Apart b n x w := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, hso, -, -⟩ := src_toNat h hs
  have hg := frame_geom 680 (m0 := m0) (by omega)
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  unfold Apart
  rcases hr4 with rfl | rfl
  · simp only [R13, R10, List.cons_append, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rw [h48]
    omega
  · simp only [R13, R10, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    omega

/-- **A loop cut's new regions** (from `13` on): chunks of the block, born and writable, or chunks
of the source's block, read-only and not born, the cut's regions below `13` but the frames
read-only; two writable ones apart. -/
theorem fresh_lp (h : QuadPre S a m0) (hS : 800 ≤ S) {B : Cut2} {g : Nat → BitVec 64}
    {d : MachineData} (hk : Kept m0.dmem d.dmem) {L : List (BitVec 64 × Nat)}
    (hR : B.regions g = R13 a m0 ++ L)
    (hro : ∀ r < 13, r ≠ 0 → r ≠ 4 → r ∈ B.ro)
    (hcls : ∀ r b n, 13 ≤ r → (B.regions g)[r]? = some (b, n) →
      (r ∈ B.born ∧ r ∉ B.ro ∧ a.blk.toNat ≤ b.toNat ∧ b.toNat + n ≤ a.blk.toNat + 8 * a.be) ∨
      (r ∉ B.born ∧ r ∈ B.ro ∧ ∃ p len, a.src = some (p, len) ∧
        (srcBlk a p).toNat ≤ b.toNat ∧ b.toNat + n ≤ (srcBlk a p).toNat + 8 * a.be))
    (hnn : ∀ r r2 b n b2 n2, 13 ≤ r → 13 ≤ r2 → r2 ≠ r → (B.regions g)[r]? = some (b, n) →
      (B.regions g)[r2]? = some (b2, n2) → r ∉ B.ro → r2 ∉ B.ro → Apart b n b2 n2) :
    Fresh2 m0 d (OutB S a m0) B g 13 := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, hbm, -⟩ := pre_parts h
  have hnw := blk_nw h
  have hg := frame_geom 680 (m0 := m0) (by omega)
  intro r hr b n hb
  rcases hcls r b n hr hb with ⟨hbr, hro', h1, h2⟩ | ⟨hbr, hro', p, len, hs, h1, h2⟩
  · have hx : ∀ i < n, b + BitVec.ofNat 64 i =
        a.blk + BitVec.ofNat 64 (b.toNat - a.blk.toNat + i) := fun i hi =>
      BitVec.eq_of_toNat_eq (by
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
        omega)
    refine ⟨fun i hi => by rw [hx i hi]; exact hk _ (hbm _ (by omega)), by unfold NoWrap; omega,
      fun r2 b2 n2 hne hb2 _ => ?_, fun hn => absurd hbr hn, fun _ i hi => .inl (.inr ?_)⟩
    · by_cases hr2 : r2 < 13
      · rw [R13_get hR hr2] at hb2
        exact (R13_apart h hS hb2 h1 h2).1
      · rcases hcls r2 b2 n2 (by omega) hb2 with ⟨-, hro2, -⟩ | ⟨-, -, p, len, hs, h3, h4⟩
        · exact hnn r r2 b n b2 n2 hr (by omega) hne hb hb2 hro' hro2
        · obtain ⟨-, -, hap, -⟩ := src_toNat h hs
          unfold Apart at hap ⊢
          omega
    · rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
      omega
  · obtain ⟨hsnw, hso, hap, hsm⟩ := src_toNat h hs
    have hx : ∀ i < n, b + BitVec.ofNat 64 i =
        srcBlk a p + BitVec.ofNat 64 (b.toNat - (srcBlk a p).toNat + i) := fun i hi =>
      BitVec.eq_of_toNat_eq (by
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
        omega)
    refine ⟨fun i hi => by rw [hx i hi]; exact hk _ (hsm _ (by omega)), by unfold NoWrap; omega,
      fun r2 b2 n2 hne hb2 hor => ?_, fun _ i hi hout => ?_, fun hn => absurd hn hbr⟩
    · have hr2 : r2 ∉ B.ro := hor.resolve_left (not_not.mpr hro')
      by_cases hr13 : r2 < 13
      · rw [R13_get hR hr13] at hb2
        have h04 : r2 = 0 ∨ r2 = 4 := by
          by_contra hc
          exact hr2 (hro r2 hr13 (by omega) (by omega))
        exact (R13_apart_src h hS hb2 h04 hs h1 h2).1
      · rcases hcls r2 b2 n2 (by omega) hb2 with ⟨-, -, h3, h4⟩ | ⟨-, hro2, -⟩
        · unfold Apart at hap ⊢
          omega
        · exact absurd hro2 hr2
    · have he : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ (by omega)
      rcases hout with ho | ho
      · rw [out_iff hS0 hS, he] at ho
        omega
      · rw [inRange_iff hnw, he] at ho
        unfold Apart at hap
        omega


/-- **The rows' chunks at lane `c` as a loop cut's new regions**: the block's rows', born and
writable, from region `13`; the source's, read-only, from region `17`. -/
theorem fresh_chunks (h : QuadPre S a m0) (hS : 800 ≤ S) {B : Cut2} {g : Nat → BitVec 64}
    {d : MachineData} (hk : Kept m0.dmem d.dmem) {L : List (BitVec 64 × Nat)}
    (hR : B.regions g = R13 a m0 ++ L) (hro : ∀ r < 13, r ≠ 0 → r ≠ 4 → r ∈ B.ro) {i c : Nat}
    (hi : i < a.q) (hc : c + 8 ≤ a.n)
    (hrg : ∀ r b n, 13 ≤ r → (B.regions g)[r]? = some (b, n) → n = 64 ∧
      ((∃ j < 4, r = 13 + j ∧ r ∈ B.born ∧ r ∉ B.ro ∧ b = qrow a j i + BitVec.ofNat 64 (8 * c)) ∨
        (∃ j < 4, r = 17 + j ∧ r ∉ B.born ∧ r ∈ B.ro ∧
          ∃ p len, a.src = some (p, len) ∧ b = srow a p j i + BitVec.ofNat 64 (8 * c)))) :
    Fresh2 m0 d (OutB S a m0) B g 13 := by
  have hnw := blk_nw h
  have hbe : ∀ j < 4, (qrow a j i + BitVec.ofNat 64 (8 * c)).toNat =
      a.blk.toNat + 8 * ((j * a.q + i) * a.n + c) := fun j hj => by
    have := chunk_in a hi hj hc
    rw [qrow_chunk, toNat_add_ofNat _ _ (by omega)]
  refine fresh_lp h hS hk hR hro (fun r b n hr hb => ?_) fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro1 hro2 => ?_
  · obtain ⟨rfl, ⟨j, hj, rfl, hbr, hro', rfl⟩ | ⟨j, hj, rfl, hbr, hro', p, len, hs, rfl⟩⟩ :=
      hrg r b n hr hb
    · have := chunk_in a hi hj hc
      exact .inl ⟨hbr, hro', by rw [hbe j hj]; omega, by rw [hbe j hj]; omega⟩
    · obtain ⟨hsnw, -⟩ := src_toNat h hs
      have := chunk_in a hi hj hc
      have he : (srow a p j i + BitVec.ofNat 64 (8 * c)).toNat =
          (srcBlk a p).toNat + 8 * ((j * a.q + i) * a.n + c) := by
        rw [srow_chunk, toNat_add_ofNat _ _ (by omega)]
      exact .inr ⟨hbr, hro', p, len, hs, by rw [he]; omega, by rw [he]; omega⟩
  · obtain ⟨rfl, ⟨j, hj, rfl, -, -, rfl⟩ | ⟨j, hj, rfl, -, hro', -⟩⟩ := hrg r b n hr hb
    · obtain ⟨rfl, ⟨j2, hj2, rfl, -, -, rfl⟩ | ⟨j2, hj2, rfl, -, hro2', -⟩⟩ := hrg r2 b2 n2 hr2 hb2
      · unfold Apart
        rw [hbe j hj, hbe j2 hj2]
        have := chunk_apart a (i := i) hi hc (show j ≠ j2 by omega)
        omega
      · exact absurd hro2' hro2
    · exact absurd hro' hro1

omit [Host] in
/-- The ghosts from `m` on, kept by an edge that sets only ghosts below `m`. -/
theorem gOf_above [Kraken.Labels] {E : Env} {m j : Nat} (hj : m ≤ j) :
    ∀ {σ : List (Nat × Sym)}, (∀ q ∈ σ, q.1 < m) → gOf σ E j = E.vars j
  | [], _ => rfl
  | q :: σ, hσ => by
    have h1 := hσ q List.mem_cons_self
    have ih := gOf_above (E := E) hj (σ := σ) fun q' hq' => hσ q' (List.mem_cons_of_mem _ hq')
    unfold gOf sv at ih ⊢
    simp only [List.lookup, show (j == q.1) = false from beq_false_of_ne (by omega)]
    exact ih

/-- **The loop's facts** under new ghosts that keep those below `32`, `quarter` and `num_ntts`, and
new memory with the same `QuadBase`. -/
theorem QL.of_low {g g' : Nat → BitVec 64} {d d' : MachineData} (hq : QL S a m0 g d)
    (hb : QuadBase S a m0 d') (hl : ∀ j < 32, g' j = g j) (h55 : g' 55 = g 55)
    (h56 : g' 56 = g 56) : QL S a m0 g' d' := by
  obtain ⟨⟨-, hG⟩, ⟨t1, t2, t3⟩, q55, q56, hn⟩ := hq
  exact ⟨⟨hb, G11_of hG fun j hj => hl j (by omega)⟩,
    ⟨(hl 29 (by omega)).trans t1, (hl 30 (by omega)).trans t2, (hl 31 (by omega)).trans t3⟩,
    h55.trans q55, h56.trans q56, hn⟩

omit [Host] in
/-- **Group `i`'s rows** under new ghosts that keep `LaneG`'s. -/
theorem LaneG.of_eq {g g' : Nat → BitVec 64} {s : Bool} {i c : Nat} (hL : LaneG a g s i c)
    (he : ∀ j, j < 64 ∨ (72 ≤ j ∧ j < 75) → g' j = g j) : LaneG a g' s i c := by
  obtain ⟨h41, h42, h43, h44, h45, h58, hs⟩ := hL
  refine ⟨(he 41 (by omega)).trans h41, (he 42 (by omega)).trans h42, (he 43 (by omega)).trans h43,
    (he 44 (by omega)).trans h44, (he 45 (by omega)).trans h45, (he 58 (by omega)).trans h58, ?_⟩
  revert hs
  cases a.src with
  | none =>
    rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (he 46 (by omega)).trans h2, (he 47 (by omega)).trans h3⟩
  | some q =>
    rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨h1, (he 46 (by omega)).trans h2, (he 47 (by omega)).trans h3, (he 61 (by omega)).trans h4,
      (he 62 (by omega)).trans h5, (he 63 (by omega)).trans h6, (he 72 (by omega)).trans h7,
      (he 73 (by omega)).trans h8, (he 74 (by omega)).trans h9, (he 59 (by omega)).trans h10,
      (he 60 (by omega)).trans h11⟩

/-- **A source row is not null**, its rows not empty. -/
theorem srow_ne (h : QuadPre S a m0) {p : BitVec 64} {len : Nat} (hs : a.src = some (p, len))
    {i j : Nat} (hi : i < a.q) (hj : j < 4) (hn : 0 < a.n) : srow a p j i ≠ 0 := by
  obtain ⟨hp0, hnw, rfl, -⟩ := src_some h hs
  obtain ⟨-, hbl, -, -⟩ := nums h
  have hr := slab_row_lt hj hi
  have hm : (j * a.q + i) * a.n + a.n ≤ a.be := by
    have := Nat.mul_le_mul_right a.n (show j * a.q + i + 1 ≤ 4 * a.q by omega)
    rw [Nat.succ_mul] at this
    exact this
  have hst : a.start + a.be ≤ a.bufLen := hbl
  unfold NoWrap at hnw
  have hp : 0 < p.toNat := Nat.pos_of_ne_zero fun h0 => hp0 (BitVec.eq_of_toNat_eq (by simpa using h0))
  intro h0
  have h1 := congrArg BitVec.toNat h0
  rw [srow, toNat_add_ofNat _ _ (by omega)] at h1
  simp at h1
  omega

/-- **A leaf into a loop cut** `B` (`R13`'s regions, then `X`'s) from a loop cut whose first
regions are `R13`'s: the leaf writes the block or the frames; `B`'s new regions, its aliases past the
captures' and its facts given. -/
theorem to_lp (h : QuadPre S a m0) (hS : 800 ≤ S) {A B : Cut2} {X : List (Nat × Nat)}
    {Y : List (Sym × Nat × Int)} {P Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hb : QuadBase S a m0 st.data)
    (hG : G11 a m0 g) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOkF 18 σ A B 13 Sy lim = true)
    (hlim : ∀ x, InLim (A.envAt k g st.data) lim x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    (hcov : ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim) x →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty x ∨
        InRange a.blk (8 * a.be) x)
    (hBrs : B.rs = rs13 ++ X) (hBbd : B.bounds = bnds) (hBal : B.aliases = cellAl ++ Y)
    (hlow : ∀ j < 29, gOf σ (A.envAt k g st.data) j = g j)
    (hQ : QuadBase S a m0 st'.data → G11 a m0 (gOf σ (A.envAt k g st.data)) →
      B.regions (gOf σ (A.envAt k g st.data)) =
        R13 a m0 ++ X.map (fun p => (gOf σ (A.envAt k g st.data) p.1, p.2)) →
      Fresh2 m0 st'.data (OutB S a m0) B (gOf σ (A.envAt k g st.data)) 13 ∧
      (∀ q ∈ Y, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
        (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      Q (gOf σ (A.envAt k g st.data)) st'.data) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) B Q g' st' := by
  have hw : writesWithin Sy lim = true := by
    simp only [edgeOkF, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hb' := base_step hb rfl rfl hA.wf hm hw hlim
  have hG' := G11_of hG hlow
  have hR' := rsX_R (B := B.toCut) hBrs ((hlow 17 (by omega)).trans hA.fixed.base_eq)
    ((hlow 5 (by omega)).trans ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1)) hG'
  obtain ⟨hfr, hal, hq⟩ := hQ hb' hG' hR'
  exact ⟨_, hA.nextF hm hpc hok hfr
    (fun q hq => by
      rw [hBal] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact cellAl_ok h hR' hb'.2 q hq
      · exact hal q hq)
    (by rw [hBbd]; exact bnds_ok h hS ((base_of hR' 4).trans rfl) ((base_of hR' 3).trans rfl))
    (fun x hx => hx.elim (fun hx => (hcov x hx).imp id id) .inr) hq⟩

/-- **A leaf into a loop cut without new regions** (`c306`, `c229`), from a loop cut. -/
theorem to_lp0 (h : QuadPre S a m0) (hS : 800 ≤ S) {A B : Cut2}
    {P Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hb : QuadBase S a m0 st.data)
    (hG : G11 a m0 g) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOkF 18 σ A B 13 Sy lim = true)
    (hlim : ∀ x, InLim (A.envAt k g st.data) lim x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    (hcov : ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim) x →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty x ∨
        InRange a.blk (8 * a.be) x)
    (hBrs : B.rs = rs13) (hBbd : B.bounds = bnds) (hBal : B.aliases = cellAl)
    (hlow : ∀ j < 29, gOf σ (A.envAt k g st.data) j = g j)
    (hQ : QuadBase S a m0 st'.data → G11 a m0 (gOf σ (A.envAt k g st.data)) →
      Q (gOf σ (A.envAt k g st.data)) st'.data) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) B Q g' st' :=
  to_lp h hS hA hb hG hm hpc hok hlim hcov (X := []) (Y := []) (by rw [hBrs, List.append_nil]) hBbd
    (by rw [hBal, List.append_nil]) hlow fun hb' hG' _ =>
      ⟨fresh2_none (by rw [hBrs]; decide), (fun _ h => nomatch h), hQ hb' hG'⟩

/-- **The frames are scratch**: a range of region `0` or `4` of a cut whose first regions are
`R13`'s. -/
theorem frames_scr (h : QuadPre S a m0) (hS : 800 ≤ S) {E : Env} {L : List (BitVec 64 × Nat)}
    (hR : E.regions = R13 a m0 ++ L) {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 48) ∨ (q.1 = 4 ∧ q.2.2 ≤ 680)) :
    ∀ x, InLim E lim x → scratch m0 S x := fun _ hx =>
  scr_of_inLim h hS (by rw [hR]; rfl) (.inl (by rw [hR]; rfl)) hl hx

/-- **The block where a leaf writes only scratch.** -/
theorem QRows.of_scr (h : QuadPre S a m0) {E : Env} (hwf : E.WFRo) {Sy : SState}
    {d' : MachineData} (hm : Match E Sy d') {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : ∀ x, InLim E lim x → scratch m0 S x) {d0 : DataMem}
    {j c : Nat} (hq : QRows a d0 E.mem0 j c) : QRows a d0 d'.dmem j c := by
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbo⟩ := pre_parts h
  have hnw := blk_nw h
  rw [offStack_iff hS0] at hbo
  refine hq.frame fun i hi => hm.sameOutside_within hwf hw _ fun hx => ?_
  have hs := hl _ hx
  rw [scratch_iff hS0, toNat_add_ofNat _ _ (by omega)] at hs
  omega

omit [Host] in
/-- A word of the frame (region `4`), loaded. -/
theorem frame_load [Kraken.Labels] {E : Env} (hR4 : E.regions[4]? = some (fBase 680 m0, 680))
    {o : Nat} {v : BitVec 64} (hw : wordOf E.mem0 (fBase 680 m0 + BitVec.ofNat 64 o) 8 = v.toNat) :
    (Sym.load 4 o 8).eval E = v := by
  show E.load 4 o 8 = v
  rw [load_eq, Env.base_eq hR4]
  exact ofNat_word hw

omit [Host] in
/-- Row `s` of the next group in the source: `n` words on. -/
theorem srow_succ (a : QuadArgs) (p : BitVec 64) (s i : Nat) :
    srow a p s i + BitVec.ofNat 64 (8 * a.n) = srow a p s (i + 1) := by
  rw [srow, srow, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  ring

omit [Host] in
/-- **Group `i`'s rows without a source.** -/
theorem LaneG.src_false {g : Nat → BitVec 64} {i c : Nat} (hL : LaneG a g false i c) :
    a.src = none ∧ g 46 = 0 ∧ g 47 = 0 := by
  obtain ⟨-, -, -, -, -, -, hs⟩ := hL
  revert hs
  cases h : a.src with
  | none => exact fun ⟨_, h46, h47⟩ => ⟨rfl, h46, h47⟩
  | some q => exact fun hs => absurd hs.1 (by decide)

omit [Host] in
/-- **Group `i`'s rows with a source.** -/
theorem LaneG.src_true {g : Nat → BitVec 64} {i c : Nat} (hL : LaneG a g true i c) :
    ∃ p len, a.src = some (p, len) ∧ g 46 = srow a p 0 i ∧ g 47 = srow a p 0 (i + 1) ∧
      g 61 = srow a p 1 i ∧ g 62 = srow a p 2 i ∧ g 63 = srow a p 3 i ∧
      g 72 = srow a p 1 (i + 1) ∧ g 73 = srow a p 2 (i + 1) ∧ g 74 = srow a p 3 (i + 1) ∧
      g 59 = srow a p 2 i + BitVec.ofNat 64 (8 * c) ∧ g 60 = srow a p 3 i + BitVec.ofNat 64 (8 * c) := by
  obtain ⟨-, -, -, -, -, -, hs⟩ := hL
  revert hs
  cases h : a.src with
  | none => exact fun hs => absurd hs.1 (by decide)
  | some q =>
    obtain ⟨p, len⟩ := q
    exact fun ⟨_, hs⟩ => ⟨p, len, rfl, hs⟩

omit [Host] in
/-- Row `b`'s chunk at lane `c`. -/
theorem a8_eval [Kraken.Labels] {E : Env} {b c : Nat} {x : BitVec 64} (hb : E.vars b = x)
    (h58 : E.vars 58 = BitVec.ofNat 64 c) : (a8 b).eval E = x + BitVec.ofNat 64 (8 * c) := by
  show BinOp.apply .add .W64 (E.vars b) (BinOp.apply .mul .W64 (E.vars 58) (BitVec.ofNat 64 8)) = _
  rw [add64, mul64, hb, h58, ← BitVec.ofNat_mul, Nat.mul_comm]

omit [Host] in
/-- A loop cut's regions from `13` on: its own. -/
theorem regions_hi {B : Cut} {X : List (Nat × Nat)} (hB : B.rs = rs13 ++ X) (g : Nat → BitVec 64)
    (j : Nat) : (B.regions g)[13 + j]? = X[j]?.map fun p => (g p.1, p.2) := by
  have hl : rs13.length = 13 := rfl
  rw [Cut.regions_get, hB, List.getElem?_append_right (by rw [hl]; omega), hl,
    Nat.add_sub_cancel_left]

/-- **The source's block as at the entry**, at a loop cut whose writable bytes are in the block or
scratch. -/
theorem src_same (h : QuadPre S a m0) (hS : 800 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st)
    (hd : ∀ x, InLim (A.envAt k g st.data) A.dirty x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    {p : BitVec 64} {len : Nat} (hs : a.src = some (p, len)) :
    ∀ i < 8 * a.be, st.data.dmem.get? (srcBlk a p + BitVec.ofNat 64 i) =
      m0.dmem.get? (srcBlk a p + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨hsnw, hso, hap, hsm⟩ := src_toNat h hs
  have hnw := blk_nw h
  have hg := frame_geom 680 (m0 := m0) (by omega)
  unfold Apart at hap
  intro i hi
  have hx : (srcBlk a p + BitVec.ofNat 64 i).toNat = (srcBlk a p).toNat + i :=
    toNat_add_ofNat _ _ (by omega)
  have hnb : ¬InRange a.blk (8 * a.be) (srcBlk a p + BitVec.ofNat 64 i) := by
    rw [inRange_iff hnw, hx]; omega
  have hns : ¬scratch m0 S (srcBlk a p + BitVec.ofNat 64 i) := by
    rw [scratch_iff hS0, hx]; omega
  refine hA.frame _ fun hc => ?_
  rcases hc with hc | hc | hc | hc
  · exact (hd _ hc).elim hnb hns
  · exact hnb hc
  · rcases hc with hc | hc
    · rw [out_iff hS0 (by omega), hx] at hc; omega
    · exact hnb hc
  · have hm := hsm i hi
    unfold Unm at hc
    rw [Option.isNone_iff_eq_none.mp hc] at hm
    cases hm

omit [Host] in
/-- **A word of the block's rows' chunks at lane `c`** (regions `13` to `16`), not yet done: the
input's, without a source. -/
theorem ld_blk [Kraken.Labels] {E : Env} {d0 : DataMem} {i c : Nat}
    (hreg : ∀ s < 4, E.regions[13 + s]? = some (qrow a s i + BitVec.ofNat 64 (8 * c), 64))
    (hrows : QRows a d0 E.mem0 i c) (hi : i < a.q) (hc : c + 8 ≤ a.n) (hs : a.src = none)
    {s h t : Nat} (hs4 : s < 4) (hh : h < 2) (ht : t < 4) :
    K.ofLane (UInt64.ofBitVec (E.load (13 + s) (32 * h + 8 * t) 8)) = xin a d0 i (c + 4 * h + t) s := by
  rw [kAt_load (hreg s hs4), qrow_chunk, addr_add,
    show 8 * ((s * a.q + i) * a.n + c) + (32 * h + 8 * t) = 8 * ((s * a.q + i) * a.n + (c + 4 * h + t))
      by ring]
  have he := (hrows i hi (c + 4 * h + t) (by omega) s hs4).2 (by unfold Lone.Done; omega)
  unfold qblkAt at he
  rw [he, xin, qinAt, QuadArgs.inPtr, hs, Option.map_none, Option.getD_none, QuadArgs.blk, addr_add]
  congr 2
  ring

/-- **A word of the source's rows' chunks at lane `c`** (regions `17` to `20`): the input's. -/
theorem ld_src (h : QuadPre S a m0) (hS : 800 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st)
    (hd : ∀ x, InLim (A.envAt k g st.data) A.dirty x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    {p : BitVec 64} {len : Nat} (hs : a.src = some (p, len)) {i c : Nat}
    (hreg : ∀ s < 4, (A.regions g)[17 + s]? = some (srow a p s i + BitVec.ofNat 64 (8 * c), 64))
    (hi : i < a.q) (hc : c + 8 ≤ a.n) {s w t : Nat} (hs4 : s < 4) (hw4 : w < 2) (ht : t < 4) :
    K.ofLane (UInt64.ofBitVec ((A.envAt k g st.data).load (17 + s) (32 * w + 8 * t) 8)) =
      xin a m0.dmem i (c + 4 * w + t) s := by
  rw [kAt_load (env := A.envAt k g st.data) (hreg s hs4), srow_chunk, addr_add,
    show 8 * ((s * a.q + i) * a.n + c) + (32 * w + 8 * t) = 8 * ((s * a.q + i) * a.n + (c + 4 * w + t))
      by ring]
  have hw := qword_in a (r := s * a.q + i) (l := c + 4 * w + t) (slab_row_lt hs4 hi) (by omega)
  have he : kAt st.data.dmem (srcBlk a p + BitVec.ofNat 64 (8 * ((s * a.q + i) * a.n + (c + 4 * w + t)))) =
      kAt m0.dmem (srcBlk a p + BitVec.ofNat 64 (8 * ((s * a.q + i) * a.n + (c + 4 * w + t)))) := by
    unfold kAt
    rw [wordOf_congr (d := m0.dmem) fun j hj => by
      have := src_same h hS hA hd hs (8 * ((s * a.q + i) * a.n + (c + 4 * w + t)) + j) (by omega)
      rw [← addr_add] at this
      exact this]
  show kAt st.data.dmem _ = _
  rw [he, xin, qinAt, QuadArgs.inPtr, hs, Option.map_some, Option.getD_some, srcBlk, addr_add]
  congr 3
  ring

/-- **A leaf into a cut of the block's chunks at lane `c`** (`rsD`, `alD`: `c330`, `c405`, `c432`),
from a loop cut: the chunks' ghosts `ChunkG`, the rows' `LaneG`. -/
theorem to_rsD (h : QuadPre S a m0) (hS : 800 ≤ S) {A B : Cut2}
    {P Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hb : QuadBase S a m0 st.data)
    (hG : G11 a m0 g) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOkF 18 σ A B 13 Sy lim = true)
    (hlim : ∀ x, InLim (A.envAt k g st.data) lim x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    (hcov : ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim) x →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty x ∨
        InRange a.blk (8 * a.be) x)
    (hBrs : B.rs = rsD) (hBbd : B.bounds = bnds) (hBal : B.aliases = alD)
    (hBborn : B.born = [13, 14, 15, 16]) (hBro : B.ro = [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12])
    (hlow : ∀ j < 29, gOf σ (A.envAt k g st.data) j = g j) {s : Bool} {i c : Nat} (hi : i < a.q)
    (hc : c + 8 ≤ a.n) (hL : LaneG a (gOf σ (A.envAt k g st.data)) s i c)
    (hch : ChunkG a (gOf σ (A.envAt k g st.data)) i c)
    (hQ : QuadBase S a m0 st'.data → G11 a m0 (gOf σ (A.envAt k g st.data)) →
      Q (gOf σ (A.envAt k g st.data)) st'.data) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) B Q g' st' := by
  let g' := gOf σ (A.envAt k g st.data)
  have hX : B.rs = rs13 ++ [(64, 64), (65, 64), (66, 64), (67, 64)] := hBrs
  obtain ⟨-, h42, h43, h44, h45, h58, -⟩ := hL
  refine to_lp h hS hA hb hG hm hpc hok hlim hcov hX hBbd hBal hlow fun hb' _ hR' => ⟨?_, ?_, hQ hb' ?_⟩
  · refine fresh_chunks h hS (hA.kept.trans (hm.kept_ro hA.wf)) hR' (by rw [hBro]; decide) hi hc
      fun r b n hr hb => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [regions_hi hX] at hb
    rw [hBborn, hBro]
    rcases j with _ | _ | _ | _ | j <;> simp at hb <;> obtain ⟨rfl, rfl⟩ := hb
    exacts [⟨rfl, .inl ⟨0, by decide, rfl, by decide, by decide, hch 0 (by decide)⟩⟩,
      ⟨rfl, .inl ⟨1, by decide, rfl, by decide, by decide, hch 1 (by decide)⟩⟩,
      ⟨rfl, .inl ⟨2, by decide, rfl, by decide, by decide, hch 2 (by decide)⟩⟩,
      ⟨rfl, .inl ⟨3, by decide, rfl, by decide, by decide, hch 3 (by decide)⟩⟩]
  · have hbase : ∀ j < 4, (B.envAt k g' st'.data).base (13 + j) = g' (64 + j) := fun j hj => by
      apply Env.base_eq (n := 64)
      show (B.regions g')[13 + j]? = _
      rw [regions_hi hX]
      interval_cases j <;> rfl
    have ha8 : ∀ j < 4, (a8 (42 + j)).eval (B.envAt k g' st'.data) = g' (64 + j) := fun j hj => by
      rw [a8_eval (c := c) rfl h58]
      refine Eq.trans ?_ (hch j hj).symm
      interval_cases j
      exacts [congrArg (· + _) h42, congrArg (· + _) h43, congrArg (· + _) h44, congrArg (· + _) h45]
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      rw [show BitVec.ofInt 64 0 = 0#64 from by decide, BitVec.add_zero]
    · exact (ha8 0 (by decide)).trans (hbase 0 (by decide)).symm
    · exact (ha8 1 (by decide)).trans (hbase 1 (by decide)).symm
    · exact (ha8 2 (by decide)).trans (hbase 2 (by decide)).symm
    · exact (ha8 3 (by decide)).trans (hbase 3 (by decide)).symm
  · exact G11_of hG hlow

omit [Host] in
/-- `num_ntts` below a literal, from the code's test. -/
theorem n_ult {g : Nat → BitVec 64} (h56 : g 56 = BitVec.ofNat 64 a.n) (hn : a.n < 2 ^ 64) {x : Nat}
    (hx : x < 2 ^ 64) (b : Bool) (hb : CmpOp.apply .ult .W64 (g 56) (BitVec.ofNat 64 x) = b) :
    a.n < x ↔ b = true := by
  rw [ult64, h56, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt hx] at hb
  subst hb
  simp

omit [Host] in
/-- A word tested for zero, as the code tests a row's pointer. -/
theorem and_zero {x : BitVec 64} (b : Bool)
    (hb : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = b) :
    x = 0 ↔ b = true := by
  rw [eq64, and64, BitVec.and_self] at hb
  subst hb
  simp


omit [Host] in
/-- **A twiddle the code tests zero** (ghost `29 + j`): it is zero. -/
theorem tws_zero {g : Nat → BitVec 64} {j : Nat} (hg : g (29 + j) = (a.tws.getD j 0).lane.toBitVec)
    (hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g (29 + j)) (g (29 + j))) (BitVec.ofNat 64 0) =
      true) : a.tws.getD j 0 = 0 :=
  K.ext (hg.symm.trans ((and_zero _ hc).mpr rfl) |>.trans rfl)

omit [Host] in
/-- **The second stage skipped**, its twiddle zero: the lanes after it are the first stage's. -/
theorem S2L_of_S1L {d0 : DataMem} {g : Nat → BitVec 64} {i c : Nat} (h1 : a.tws.getD 1 0 = 0)
    (hS1 : S1L a d0 g i c) : S2L a d0 g i c := fun r hr w hw t ht => by
  rw [hS1 r hr w hw t ht]
  split_ifs with h0
  · subst h0
    rw [h1, bfly_fst, zero_mul, add_zero]
  · rfl

end

end

end ProverAsm.Commit.X64.RunLayers.Quad
