module

public import ProverAsm.Commit.X64.RunLayers.Quad.Setup
public import ProverAsm.Commit.X64.RunLayers.Quad.Bfly

/-!
# The radix-4 closure: the inner loop's facts

The inner loop takes group `i`'s lanes `c … c + 7`, from lane `c` at its head `c306`. Lane `l` of
group `i` starts as the input's four words `xin a d0 i l r`, row `r` the group's row in slab `r`.
The first stage (twiddle `0`) takes the pairs of rows `(0, 2)` and `(1, 3)` to `y1`; the second
(twiddle `1`) the pair `(0, 1)`, the third (twiddle `2`) the pair `(2, 3)`: `Shape.out` (`grpOut_eq`).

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
def xin (a : QuadArgs) (d0 : DataMem) (i l r : Nat) : K := a.shape.inAt d0 (r * a.q + i) l

/-- Row `r`'s word of lane `l` of group `i` after the first stage. -/
def y1 (a : QuadArgs) (d0 : DataMem) (i l r : Nat) : K :=
  let o := bfly (a.tws.getD 0 0) (xin a d0 i l (r % 2)) (xin a d0 i l (r % 2 + 2))
  if r < 2 then o.1 else o.2

/-- **A lane after the schedule**, from the first stage's words. -/
theorem grpOut_eq (a : QuadArgs) (d0 : DataMem) (i l : Nat) :
    a.shape.out d0 i l =
      [(bfly (a.tws.getD 1 0) (y1 a d0 i l 0) (y1 a d0 i l 1)).1,
        (bfly (a.tws.getD 1 0) (y1 a d0 i l 0) (y1 a d0 i l 1)).2,
        (bfly (a.tws.getD 2 0) (y1 a d0 i l 2) (y1 a d0 i l 3)).1,
        (bfly (a.tws.getD 2 0) (y1 a d0 i l 2) (y1 a d0 i l 3)).2] := by
  simp only [Shape.out, QuadArgs.shape, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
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
  g 41 = BitVec.ofNat 64 i ∧ g 42 = a.shape.row 0 i ∧ g 43 = a.shape.row 1 i ∧ g 44 = a.shape.row 2 i ∧
    g 45 = a.shape.row 3 i ∧ g 58 = BitVec.ofNat 64 c ∧
    match a.src with
    | none => s = false ∧ g 46 = 0 ∧ g 47 = 0
    | some (p, _) => s = true ∧ g 46 = a.shape.srow p 0 i ∧ g 47 = a.shape.srow p 0 (i + 1) ∧
        g 61 = a.shape.srow p 1 i ∧ g 62 = a.shape.srow p 2 i ∧ g 63 = a.shape.srow p 3 i ∧
        g 72 = a.shape.srow p 1 (i + 1) ∧ g 73 = a.shape.srow p 2 (i + 1) ∧ g 74 = a.shape.srow p 3 (i + 1) ∧
        g 59 = a.shape.srow p 2 i + BitVec.ofNat 64 (8 * c) ∧ g 60 = a.shape.srow p 3 i + BitVec.ofNat 64 (8 * c)

/-- The block's rows' chunks at lane `c` (regions `13` to `16`). -/
def ChunkG (a : QuadArgs) (g : Nat → BitVec 64) (i c : Nat) : Prop :=
  ∀ r < 4, g (64 + r) = a.shape.row r i + BitVec.ofNat 64 (8 * c)

/-- The source's rows' chunks at lane `c` (regions `17` to `20`). -/
def SrcG (a : QuadArgs) (g : Nat → BitVec 64) (i c : Nat) : Prop :=
  ∃ p len, a.src = some (p, len) ∧ ∀ r < 4, g (68 + r) = a.shape.srow p r i + BitVec.ofNat 64 (8 * c)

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
  QL S a m0 g d ∧ ∃ i < a.q, ∃ c, c + 8 ≤ a.n ∧ LaneG a g s i c ∧ a.shape.Rows m0.dmem d.dmem i c

/-- **Before the loads** (`c320`, `c330`): also the chunks. -/
def P330 (S : Nat) (a : QuadArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  QL S a m0 g d ∧ ∃ i < a.q, ∃ c, c + 8 ≤ a.n ∧ LaneG a g s i c ∧ ChunkG a g i c ∧
    (s = true → SrcG a g i c) ∧ a.shape.Rows m0.dmem d.dmem i c

/-- **The second stage** (`c405`): the lanes after the first. -/
def P405 (S : Nat) (a : QuadArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  QL S a m0 g d ∧ ∃ i < a.q, ∃ c, c + 8 ≤ a.n ∧ LaneG a g s i c ∧ ChunkG a g i c ∧
    a.shape.Rows m0.dmem d.dmem i c ∧ S1L a m0.dmem g i c

/-- **The third stage** (`c432`): the lanes after the second. -/
def P432 (S : Nat) (a : QuadArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  QL S a m0 g d ∧ ∃ i < a.q, ∃ c, c + 8 ≤ a.n ∧ LaneG a g s i c ∧ ChunkG a g i c ∧
    a.shape.Rows m0.dmem d.dmem i c ∧ S2L a m0.dmem g i c

/-- **The tail's head** (`c229`): group `i`, lane `c` next with fewer than eight lanes left. -/
def P229 (S : Nat) (a : QuadArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  QL S a m0 g d ∧ ∃ i < a.q, ∃ c ≤ a.n, a.n < c + 8 ∧ LaneG a g s i c ∧ a.shape.Rows m0.dmem d.dmem i c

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



/-! ## The loop's regions -/

section
variable [Host] {k S : Nat} {a : QuadArgs} {m0 : MachineData}

/-- **The regions of a loop cut**: `R13`'s, then `X`'s. -/
theorem rsX_R {B : Cut} {X : List (Nat × Nat)} (hB : B.rs = rs13 ++ X) {g : Nat → BitVec 64}
    (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48) (h5 : g 5 = a.env) (hG : G11 a m0 g) :
    B.regions g = R13 a m0 ++ X.map fun p => (g p.1, p.2) := by
  have := rs13_R (B := { B with rs := rs13 }) rfl h17 h5 hG
  show B.rs.map (fun p => (g p.1, p.2)) = _
  rw [hB, List.map_append, ← this]
  rfl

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
    ∃ p len, a.src = some (p, len) ∧ g 46 = a.shape.srow p 0 i ∧ g 47 = a.shape.srow p 0 (i + 1) ∧
      g 61 = a.shape.srow p 1 i ∧ g 62 = a.shape.srow p 2 i ∧ g 63 = a.shape.srow p 3 i ∧
      g 72 = a.shape.srow p 1 (i + 1) ∧ g 73 = a.shape.srow p 2 (i + 1) ∧ g 74 = a.shape.srow p 3 (i + 1) ∧
      g 59 = a.shape.srow p 2 i + BitVec.ofNat 64 (8 * c) ∧ g 60 = a.shape.srow p 3 i + BitVec.ofNat 64 (8 * c) := by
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
/-- **A word of the block's rows' chunks at lane `c`** (regions `13` to `16`), not yet done: the
input's, without a source. -/
theorem ld_blk [Kraken.Labels] {E : Env} {d0 : DataMem} {i c : Nat}
    (hreg : ∀ s < 4, E.regions[13 + s]? = some (a.shape.row s i + BitVec.ofNat 64 (8 * c), 64))
    (hrows : a.shape.Rows d0 E.mem0 i c) (hi : i < a.q) (hc : c + 8 ≤ a.n) (hs : a.src = none)
    {s h t : Nat} (hs4 : s < 4) (hh : h < 2) (ht : t < 4) :
    K.ofLane (UInt64.ofBitVec (E.load (13 + s) (32 * h + 8 * t) 8)) = xin a d0 i (c + 4 * h + t) s := by
  rw [kAt_load (hreg s hs4), Shape.row_chunk, QuadArgs.shape_q, QuadArgs.shape_n, QuadArgs.shape_blk,
    addr_add,
    show 8 * ((s * a.q + i) * a.n + c) + (32 * h + 8 * t) = 8 * ((s * a.q + i) * a.n + (c + 4 * h + t))
      by ring]
  have he := (hrows i hi (c + 4 * h + t) (by simp only [QuadArgs.shape_n]; omega) s hs4).2
    (by unfold Done; omega)
  unfold Shape.blkAt at he
  simp only [QuadArgs.shape_q, QuadArgs.shape_n, QuadArgs.shape_blk] at he
  rw [he, xin, Shape.inAt, QuadArgs.shape_inPtr, QuadArgs.shape_start, QuadArgs.shape_n, QuadArgs.inPtr, hs, Option.map_none, Option.getD_none, QuadArgs.blk, addr_add]
  congr 2
  ring

/-- **A word of the source's rows' chunks at lane `c`** (regions `17` to `20`): the input's. -/
theorem ld_src (h : QuadPre S a m0) (hS : 800 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st)
    (hd : ∀ x, InLim (A.envAt k g st.data) A.dirty x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    {p : BitVec 64} {len : Nat} (hs : a.src = some (p, len)) {i c : Nat}
    (hreg : ∀ s < 4, (A.regions g)[17 + s]? = some (a.shape.srow p s i + BitVec.ofNat 64 (8 * c), 64))
    (hi : i < a.q) (hc : c + 8 ≤ a.n) {s w t : Nat} (hs4 : s < 4) (hw4 : w < 2) (ht : t < 4) :
    K.ofLane (UInt64.ofBitVec ((A.envAt k g st.data).load (17 + s) (32 * w + 8 * t) 8)) =
      xin a m0.dmem i (c + 4 * w + t) s := by
  rw [kAt_load (env := A.envAt k g st.data) (hreg s hs4), Shape.srow_chunk, QuadArgs.shape_q,
    QuadArgs.shape_n, addr_add,
    show 8 * ((s * a.q + i) * a.n + c) + (32 * w + 8 * t) = 8 * ((s * a.q + i) * a.n + (c + 4 * w + t))
      by ring]
  have hw := Shape.word_in (s := a.shape) (r := s * a.q + i) (l := c + 4 * w + t) (Shape.slab_row_lt hs4 hi)
    (by simp only [QuadArgs.shape_n]; omega)
  simp only [QuadArgs.shape_n, QuadArgs.shape_be] at hw
  have he : kAt st.data.dmem (a.shape.srcBlk p + BitVec.ofNat 64 (8 * ((s * a.q + i) * a.n + (c + 4 * w + t)))) =
      kAt m0.dmem (a.shape.srcBlk p + BitVec.ofNat 64 (8 * ((s * a.q + i) * a.n + (c + 4 * w + t)))) := by
    unfold kAt
    rw [wordOf_congr (d := m0.dmem) fun j hj => by
      have := src_same h hS hA hd hs (8 * ((s * a.q + i) * a.n + (c + 4 * w + t)) + j) (by omega)
      rw [← addr_add] at this
      exact this]
  show kAt st.data.dmem _ = _
  rw [he, xin, Shape.inAt, QuadArgs.shape_inPtr, QuadArgs.shape_start, QuadArgs.shape_n, QuadArgs.inPtr,
    hs, Option.map_some, Option.getD_some, Shape.srcBlk, QuadArgs.shape_start, addr_add]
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
  · refine fresh_chunks h hS R13_ok (hA.kept.trans (hm.kept_ro hA.wf)) hR' (nR := 13) rfl (by rw [hBro]; decide) hi hc
      (by decide)
      fun r b n hr hb => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [regions_hi hX (m := 13) rfl] at hb
    rw [hBborn, hBro]
    rcases j with _ | _ | _ | _ | j <;> simp at hb <;> obtain ⟨rfl, rfl⟩ := hb
    exacts [⟨rfl, .inl ⟨0, by simp, rfl, by decide, by decide, hch 0 (by decide)⟩⟩,
      ⟨rfl, .inl ⟨1, by simp, rfl, by decide, by decide, hch 1 (by decide)⟩⟩,
      ⟨rfl, .inl ⟨2, by simp, rfl, by decide, by decide, hch 2 (by decide)⟩⟩,
      ⟨rfl, .inl ⟨3, by simp, rfl, by decide, by decide, hch 3 (by decide)⟩⟩]
  · have hbase : ∀ j < 4, (B.envAt k g' st'.data).base (13 + j) = g' (64 + j) := fun j hj => by
      apply Env.base_eq (n := 64)
      show (B.regions g')[13 + j]? = _
      rw [regions_hi hX (m := 13) rfl]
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
