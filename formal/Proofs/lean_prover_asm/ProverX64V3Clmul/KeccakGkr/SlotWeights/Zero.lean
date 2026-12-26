module

public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Alloc
public import ProverX64V3Clmul.Mle.FillDbl.Block

/-!
# `slot_weights`' zeroing

The output's `64 · 2^slot_log` entries are zeroed eight a turn at `zC` (the cursor ghost `26`, the
count `27`), the last sixteen by the loop's last turn and its tail; then the segments' loop starts
(`oC`), or, with `count = 0`, the end (`xC`).

- `LoopF`: the facts from `malloc`'s return on: `eq`'s table and entries, `slot_log`, the output's
  block, both held by the run, apart.
- `LoopF.step`: across a walk that writes the frame and the output's block.
- `zero_entries`: entries a walk zeroes.
- `fresh_out`: a region inside the output's block, new at an edge.
- `edgeM`: from `malloc`'s return, `handle_error` (a stop) or the zeroing's head.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverAsm.Model.KeccakGkr (Shape)
open ProverX64V3Clmul.Mle.FillTab (Disp)
open LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.Field.Powers (gOf_keep gOf_given apart_of_ne)

set_option Elab.async false

@[expose] public section

/-- The output's bytes, the heap the loops write. -/
def Hb (sh : Shape) (g : Nat → BitVec 64) (a : BitVec 64) : Prop :=
  InRange (g 25) (24 * lenOf sh) a

/-- **From `malloc`'s return on**: `eq`'s `Vec` and entries, `slot_log`, the output's block. -/
structure LoopF [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop)
    (m0 : MachineData) (sh : Shape) (c : KeccakClaim) (g : Nat → BitVec 64) (d : MachineData) :
    Prop where
  labs : Labs g
  df : d.df = false
  cap : g 21 = BitVec.ofNat 64 (nOf sh c)
  len : g 23 = BitVec.ofNat 64 (nOf sh c)
  ne : g 22 ≠ 0
  eqv : ∀ x < nOf sh c, EAt d.dmem (g 22 + BitVec.ofNat 64 (24 * x))
    (ProverAsm.Mle.eqWeight (rOf sh c) x)
  slot : g 24 = BitVec.ofNat 64 sh.slotLog
  slotLe : sh.slotLog ≤ 10
  bne : g 25 ≠ 0
  bal : (g 25).toNat % 8 = 0
  run : Run rt S σ X lines D m0 [(g 22, 24 * nOf sh c), (g 25, 24 * lenOf sh)] d
  apart : Apart (g 22) (24 * nOf sh c) (g 25) (24 * lenOf sh)

/-- **The zeroing's head**: `27 - 8` entries zeroed, the cursor (ghost `26`) at the next, `16`
entries left at least. -/
def PZ [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop)
    (m0 : MachineData) (sh : Shape) (c : KeccakClaim) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  LoopF rt S σ X lines D m0 sh c g d ∧ 8 ≤ (g 27).toNat ∧ (g 27).toNat % 8 = 0 ∧
    (g 27).toNat + 8 ≤ lenOf sh ∧ g 26 = g 25 + BitVec.ofNat 64 (24 * ((g 27).toNat - 8)) ∧
    ∀ e < (g 27).toNat - 8, EAt d.dmem (g 25 + BitVec.ofNat 64 (24 * e)) 0

/-- **The output's entry `e`** after `s` segments and `j` weights of the next: `eq[e / 1600 -
first] · weights[e mod 1600]` for the entries written, else `0`. -/
def swAt (sh : Shape) (c : KeccakClaim) (first s j e : Nat) : E :=
  if 1600 * first ≤ e ∧ e < 1600 * (first + s) + j then
    (LeanVM.Prover.eqTable (rOf sh c)).getD (e / 1600 - first) 0 * c.weights.getD (e % 1600) 0
  else 0

/-- **The output's entries** from the ghosts: entry `e` is `swAt s j e`. -/
def Outs (sh : Shape) (c : KeccakClaim) (first s j : Nat) (g : Nat → BitVec 64) (d : DataMem) :
    Prop :=
  ∀ e < lenOf sh, EAt d (g 25 + BitVec.ofNat 64 (24 * e)) (swAt sh c first s j e)

/-- **At the end** (`xC`): the output's `count` segments written. -/
def PX [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop)
    (m0 : MachineData) (sh : Shape) (c : KeccakClaim) (first count : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  LoopF rt S σ X lines D m0 sh c g d ∧ Outs sh c first count 0 g d.dmem

/-- **The segments' state**: segment `s` (ghost `28`) below `count`, `1600 (first + s)` (29), the
output's cursor at entry `1600 (first + s)` plus `16` (30), the weights' pointer and length (31,
32). -/
structure SegG (c : KeccakClaim) (wp : BitVec 64) (first count s : Nat) (g : Nat → BitVec 64) :
    Prop where
  lt : s < count
  g29 : g 29 = BitVec.ofNat 64 (1600 * (first + s))
  g30 : g 30 = g 25 + BitVec.ofNat 64 (24 * (1600 * (first + s)) + 16)
  g31 : g 31 = wp
  g32 : g 32 = BitVec.ofNat 64 c.weights.length

/-- **At a segment's head** (`oC`): segment `s` the ghost `28`, at most `eq`'s length (each
segment before it passed the bound check on `eq`), the segments before it written. -/
def PO [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop)
    (m0 : MachineData) (sh : Shape) (c : KeccakClaim) (wp : BitVec 64) (first count : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LoopF rt S σ X lines D m0 sh c g d ∧ SegG c wp first count (g 28).toNat g ∧
    (g 28).toNat ≤ nOf sh c ∧ Outs sh c first (g 28).toNat 0 g d.dmem

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState}
  {Sc : Nat} {X : Disp} {lines : Nat → BitVec 64 × Nat} {D : BitVec 64 → Prop}
  {sh : Shape} {c : KeccakClaim} {pp wp : BitVec 64} {first count : Nat} {m0 d d' : MachineData}

omit [Kraken.Labels] in
theorem lenOf_le (h : sh.slotLog ≤ 10) : lenOf sh ≤ 65536 := by
  have : 2 ^ sh.slotLog ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) h
  unfold lenOf
  omega

omit [Kraken.Labels] in
theorem lenOf_ge : 64 ≤ lenOf sh := by
  have := Nat.one_le_two_pow (n := sh.slotLog)
  unfold lenOf
  omega

omit [Kraken.Labels] in
theorem lenOf_mod : lenOf sh % 8 = 0 := by
  unfold lenOf
  omega

/-- A block of the run, as numbers. -/
theorem Run.block {bl : List (BitVec 64 × Nat)}
    (h : Run rt S σ X lines D m0 bl d) {b : BitVec 64 × Nat}
    (hb : b ∈ bl) : Mapped d.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧
      ∀ p, InRange b.1 b.2 p → σ.own p ∨ (m0.dmem.get? p).isNone ∨ D p := by
  obtain ⟨σc, hf, hbl⟩ := h.byD
  exact ⟨(hf.2.2.1.2.2 b (hbl b hb).1).1, (hf.2.2.1.2.2 b (hbl b hb).1).2.1, (hbl b hb).2⟩

/-- **Entries of a block keep their values** where the writes miss the frame and a block apart. -/
theorem entries_keep (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    {bl : List (BitVec 64 × Nat)} (h : Run rt S σ X lines D m0 bl d) {b : BitVec 64} {N : Nat}
    (hb : (b, 24 * N) ∈ bl) {b1 : BitVec 64} {n1 : Nat} (hap : Apart b (24 * N) b1 n1)
    (hnw1 : NoWrap b1 n1) {f : Nat → E}
    (hv : ∀ x < N, EAt d.dmem (b + BitVec.ofNat 64 (24 * x)) (f x)) {Wk : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem Wk) (hW : ∀ p, Wk p → Fr m0 p ∨ InRange b1 n1 p) :
    ∀ x < N, EAt d'.dmem (b + BitVec.ofNat 64 (24 * x)) (f x) := fun x hx ↦
  EAt.of_agree (hv x hx) fun t ht ↦ by
    obtain ⟨-, hnw, hborn⟩ := Run.block h hb
    have hn0 : b.toNat + 24 * N ≤ 18446744073709551616 := hnw
    have hn1 : b1.toNat + n1 ≤ 18446744073709551616 := hnw1
    unfold Apart at hap
    have hlt : 24 * x + t < 24 * N := by omega
    have hta : (b + BitVec.ofNat 64 (24 * x + t)).toNat = b.toNat + (24 * x + t) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 24 * x + t < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : b.toNat + (24 * x + t) < 2 ^ 64)]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine hs _ fun hw ↦ ?_
    rcases hW _ hw with h' | h'
    · exact born_not_fr hpre (hborn _ (inRange_add hlt (by omega))) h'
    · rw [Sym.inRange_iff (by omega), hta] at h'
      omega

/-- **`LoopF` across a walk** that writes the frame and the output's block, the ghosts `18` to `25`
kept. -/
theorem LoopF.step (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    {g g' : Nat → BitVec 64}
    (h : LoopF rt S σ X lines D m0 sh c g d) (hg : ∀ j, 18 ≤ j → j ≤ 25 → g' j = g j)
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) {Wk : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem Wk) (hW : ∀ p, Wk p → Fr m0 p ∨ Hb sh g p) :
    LoopF rt S σ X lines D m0 sh c g' d' := by
  obtain ⟨⟨h18, h19, h20⟩, hdf0, h21, h23, h22, hv, h24, hL, h25, h25a, hrun, hap⟩ := h
  have hnw1 := (Run.block hrun (List.mem_cons_of_mem _ List.mem_cons_self)).2.1
  rw [← hg 22 (by decide) (by decide), ← hg 25 (by decide) (by decide)] at hrun hap
  rw [← hg 22 (by decide) (by decide)] at hv h22
  rw [← hg 25 (by decide) (by decide)] at h25 h25a hnw1
  have hW' : ∀ p, Wk p → Fr m0 p ∨ InRange (g' 25) (24 * lenOf sh) p := fun p hp ↦ by
    rw [hg 25 (by decide) (by decide)]; exact hW p hp
  refine ⟨⟨?_, ?_, ?_⟩, hdf.trans hdf0, by rw [hg 21 (by decide) (by decide)]; exact h21,
    by rw [hg 23 (by decide) (by decide)]; exact h23, h22,
    entries_keep hpre hrun List.mem_cons_self hap hnw1 hv hs hW',
    by rw [hg 24 (by decide) (by decide)]; exact h24, hL, h25, h25a,
    Run.step hpre hrun hk hs fun p hp ↦ (hW' p hp).imp id fun h ↦
      ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩, hap⟩
  · rw [hg 18 (by decide) (by decide)]; exact h18
  · rw [hg 19 (by decide) (by decide)]; exact h19
  · rw [hg 20 (by decide) (by decide)]; exact h20

omit [Kraken.Labels] in
theorem limb_zero (q : Nat) : ProverX64V3Clmul.Pool.FillEq.limb (ProverAsm.Mle.F192.ofE 0) q = 0 := by
  match q with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- **Entries a walk zeroes**: `n` entries from region `r`'s base, every byte a write of `0`. -/
theorem zero_entries {env : Env} {Sx : SState} {m : MachineData} (hm : Match env Sx m) {r : Nat}
    {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) {n : Nat} (hn : 24 * n ≤ sz)
    (hw : ∀ o < 24 * n, findWrite r o Sx.mem = some (.lit 0, o % 8)) :
    ∀ j < n, EAt m.dmem (b + BitVec.ofNat 64 (24 * j)) 0 := fun j hj ↦
  ProverX64V3Clmul.Mle.FillDbl.eAt_of_bytes fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem r b sz hb _ (by omega)]
    unfold memByte
    rw [hw _ (by omega), limb_zero, show (24 * j + i) % 8 = i % 8 by omega]
    rfl

/-- `PM` with a block: `LoopF`. -/
theorem PM.loopF {g : Nat → BitVec 64} (h : PM rt S σ X lines D m0 sh c g d) (hne : g 25 ≠ 0) :
    LoopF rt S σ X lines D m0 sh c g d := by
  obtain ⟨hl, hdf, h21, h23, h22, hv, h24, hL, hres⟩ := h
  rcases hres with ⟨h0, -⟩ | ⟨-, hal, hrun, hap⟩
  · exact absurd h0 hne
  · exact ⟨hl, hdf, h21, h23, h22, hv, h24, hL, hne, hal, hrun, hap⟩

omit [Kraken.Labels] in
/-- A cut whose regions start with the base regions has them first. -/
theorem regions_prefix {B : Cut} {l : List (Nat × Nat)} (hrs : B.rs = baseRs ++ l)
    {g : Nat → BitVec 64} {r : Nat} (hr : r < 6) :
    (B.regions g)[r]? = (({ B with rs := baseRs } : Cut).regions g)[r]? := by
  rw [Cut.regions_get, Cut.regions_get, hrs, List.getElem?_append_left (by simp [baseRs]; omega)]

/-- **A byte of a base region** is data memory at the entry and no outer memory. -/
theorem base_byte (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0) {A : Cut}
    (hArs : A.rs = baseRs) {g : Nat → BitVec 64} (hfix : Fixed m0 frameBytes g) (hl : Labs g)
    {r : Nat} {b : BitVec 64} {n : Nat} (hb : (A.regions g)[r]? = some (b, n)) {i : Nat}
    (hi : i < n) :
    0 < n ∧ (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧
      ¬ Out S σ D m0 (b + BitVec.ofNat 64 i) := by
  refine ⟨by omega, base_mapped0 hpre hArs hfix hl hb hi, ?_⟩
  rw [base_regions hArs hfix hl] at hb
  have hr : r < 6 := by
    by_contra hc
    rw [List.getElem?_eq_none (by simp; omega)] at hb
    cases hb
  interval_cases r <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
  · exact frame_not_out hpre (inRange_add hi (by unfold frameBytes; omega))
  · exact Area.not_out hpre hpre.out hi
  · exact Area.not_out hpre hpre.claimA hi
  · exact got_not_out hpre (by simp [runtimeSyms]) hi
  · exact got_not_out hpre (by simp [runtimeSyms]) hi
  · exact Area.not_out hpre hpre.tableA hi

/-- **A range of bytes the run's blocks hold is apart from a base region.** -/
theorem born_apart_base (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0) {A : Cut}
    (hArs : A.rs = baseRs) {g : Nat → BitVec 64} (hfix : Fixed m0 frameBytes g) (hl : Labs g)
    {b : BitVec 64} {n : Nat} (hn : 0 < n) (hnw : NoWrap b n)
    (hborn : ∀ i < n, σ.own (b + BitVec.ofNat 64 i) ∨
      (m0.dmem.get? (b + BitVec.ofNat 64 i)).isNone ∨ D (b + BitVec.ofNat 64 i))
    {r : Nat} {b2 : BitVec 64} {n2 : Nat} (hb2 : (A.regions g)[r]? = some (b2, n2)) :
    Apart b n b2 n2 := by
  have hn2 : 0 < n2 := (base_byte hpre hArs hfix hl hb2 (i := 0) (by
    rw [base_regions hArs hfix hl] at hb2
    have hr : r < 6 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp; omega)] at hb2
      cases hb2
    interval_cases r <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at hb2 <;> omega)).1
  refine apart_of_ne hn hn2 hnw fun i hi j hj he ↦ ?_
  obtain ⟨-, hs, hno⟩ := base_byte hpre hArs hfix hl hb2 hj
  rw [← he] at hs hno
  rcases hborn i hi with h | h | h
  · exact hno (.inl h)
  · exact not_isNone_of_isSome hs h
  · exact hno (.inr (.inr h))

/-- **`n` bytes from entry `e` of the output's block**: data memory, not wrapping, held by the run
(the runtime's, unmapped or `D`'s at the entry). -/
theorem LoopF.out_sub {g : Nat → BitVec 64} (h : LoopF rt S σ X lines D m0 sh c g d) {e n : Nat}
    (hn : 0 < n) (hen : 24 * e + n ≤ 24 * lenOf sh) :
    Mapped d.dmem (g 25 + BitVec.ofNat 64 (24 * e)) n ∧
      NoWrap (g 25 + BitVec.ofNat 64 (24 * e)) n ∧
      (g 25 + BitVec.ofNat 64 (24 * e)).toNat = (g 25).toNat + 24 * e ∧
      ∀ i < n, σ.own (g 25 + BitVec.ofNat 64 (24 * e) + BitVec.ofNat 64 i) ∨
        (m0.dmem.get? (g 25 + BitVec.ofNat 64 (24 * e) + BitVec.ofNat 64 i)).isNone ∨
        D (g 25 + BitVec.ofNat 64 (24 * e) + BitVec.ofNat 64 i) := by
  obtain ⟨hmap, hnw, hborn⟩ := Run.block h.run (List.mem_cons_of_mem _ List.mem_cons_self)
  have hnw' : (g 25).toNat + 24 * lenOf sh ≤ 2 ^ 64 := hnw
  have hidx : ∀ i, g 25 + BitVec.ofNat 64 (24 * e) + BitVec.ofNat 64 i =
      g 25 + BitVec.ofNat 64 (24 * e + i) := fun i ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have he : (g 25 + BitVec.ofNat 64 (24 * e)).toNat = (g 25).toNat + 24 * e :=
    toNat_add_of_lt (by omega)
  refine ⟨fun i hi ↦ by rw [hidx]; exact hmap _ (by omega), by unfold NoWrap; rw [he]; omega, he,
    fun i hi ↦ by rw [hidx]; exact hborn _ (inRange_add (by omega) (by omega))⟩

/-- **The cursor's `384` bytes are new at the zeroing's head**: entries `e` to `e + 16` of the
output's block, apart from the base regions, the run's. -/
theorem fresh_cursor (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    {g : Nat → BitVec 64} (hL : LoopF rt S σ X lines D m0 sh c g d) (hfix : Fixed m0 frameBytes g)
    {e : Nat} (he : g 26 = g 25 + BitVec.ofNat 64 (24 * e)) (hle : 24 * e + 384 ≤ 24 * lenOf sh) :
    Fresh2 m0 d (Out S σ D m0) zC g 6 := by
  intro r hr b n hb
  rw [Cut.regions_get] at hb
  have hr6 : r = 6 := by
    by_contra hc
    rw [List.getElem?_eq_none (by simp [zC, baseRs]; omega)] at hb
    cases hb
  subst hr6
  simp only [zC, baseRs, List.cons_append, List.nil_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨hmap, hnw, -, hborn⟩ := hL.out_sub (e := e) (n := 384) (by omega) hle
  rw [he]
  refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 _ ↦ ?_, fun hnb ↦ absurd (by decide) hnb,
    fun _ i hi ↦ ?_⟩
  · have hr2 : r2 < 6 := by
      rw [Cut.regions_get] at hb2
      by_contra hc
      rw [List.getElem?_eq_none (by simp [zC, baseRs]; omega)] at hb2
      cases hb2
    rw [regions_prefix (B := zC.toCut) rfl hr2] at hb2
    exact born_apart_base hpre rfl hfix hL.labs (by omega) hnw hborn hb2
  · rcases hborn i hi with h | h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)
    · exact .inl (.inr (.inr h))

/-- **A range of the precondition apart from `out` keeps its bytes** along the run. -/
theorem Area.run_same (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    {a : BitVec 64} {n : Nat} (h : Area S σ D m0 a n) (hout : Apart (reg m0 .rdi) 24 a n)
    {bl : List (BitVec 64 × Nat)} (hrun : Run rt S σ X lines D m0 bl d) {i : Nat} (hi : i < n) :
    d.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) := by
  obtain ⟨σc, hf, -⟩ := hrun.byD
  have hT := hpre.rt.1.1
  have htop := hpre.rt.1.2.1
  have hnw := h.2.1
  have hst := h.2.2.1
  unfold NoWrap at hnw
  unfold Apart at hst hout
  rw [stack_toNat hpre] at hst
  have hai : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_of_lt (by omega)
  refine hf.2.2.2.1 _ fun hp ↦ ?_
  rcases hp with hp | (hp | hp | hp) | hp | hp
  · exact (h.2.2.2.2 i hi).1 hp
  · rw [scratch_iff hT, hai] at hp
    omega
  · have hl := (reg m0 .rdi).isLt
    rw [inRange_num rfl (by have := hpre.out.2.1; unfold NoWrap at this; omega), hai] at hp
    omega
  · exact (h.2.2.2.2 i hi).2 hp
  · exact (h.2.2.2.2 i hi).2 hp
  · exact not_isNone_of_isSome (h.1 i hi) hp

/-- `out` and the claim are apart. -/
theorem out_claim_apart (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0) :
    Apart (reg m0 .rdi) 24 (reg m0 .rcx) 48 := by
  exact ((List.pairwise_cons.mp hpre.apart).1 (reg m0 .rcx, 48) (by simp)).resolve_right
    (by omega)

/-- The zeroing is done when the count reaches the output's length. -/
theorem zdone_iff {env : Env} {g : Nat → BitVec 64} (hv : env.vars = g)
    (hL : LoopF rt S σ X lines D m0 sh c g d) (hle : (g 27).toNat + 8 ≤ lenOf sh) :
    (SBool.cmp .eq .W64 (.bin .shl .W64 (.lit 64) (.var 24))
      (.bin .add .W64 (.lit 8) (.var 27))).eval env = true ↔ (g 27).toNat + 8 = lenOf sh := by
  have hlen := lenOf_le hL.slotLe
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have hs : (Sym.bin .shl .W64 (.lit 64) (.var 24)).eval env = BitVec.ofNat 64 (lenOf sh) := by
    simp only [Sym.eval, hv, hL.slot]
    exact (shl_table _ hL.slotLe).1
  simp only [SBool.eval, CmpOp.apply, low_W64, hs]
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hv, beq_iff_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat, h64] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat, h64]
    omega

omit [Kraken.Labels] in
theorem and15 (v : BitVec 64) : (v &&& BitVec.ofNat 64 15).toNat = v.toNat % 16 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState}
  {Sc : Nat} {X : Disp} {lines : Nat → BitVec 64 × Nat} {D : BitVec 64 → Prop}
  {sh : Shape} {c : KeccakClaim} {pp wp : BitVec 64} {first count : Nat} {m0 : MachineData}

/-- **The reduction table's alignment**, the bound of the cuts from the zeroing on. -/
theorem bounds_table (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0) {B : Cut2}
    (hbd : B.bounds = [alignFact 5 16]) {l : List (Nat × Nat)} (hrs : B.rs = baseRs ++ l)
    {g : Nat → BitVec 64} (hl : Labs g) {k : Nat} {dd : MachineData} :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g dd)).toNat < q.2 := by
  intro q hq
  rw [hbd, List.mem_singleton] at hq
  subst hq
  have hb5 : (B.envAt k g dd).base 5 = addrOf tableLabel := by
    have h5 : (B.toCut.regions g)[5]? = some (g 20, 16) := by
      rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [baseRs])]; rfl
    rw [← hl.table]
    exact Env.base_eq (env := B.envAt k g dd) h5
  simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64, hb5]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, show (16 - 1 : Nat) = 15 from rfl,
    and15]
  have := hpre.table16
  omega

/-- **From `malloc`'s return**: `handle_error` (a stop) for the null pointer, else the zeroing's
head with nothing zeroed. -/
theorem edgeM (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hp : Placed OpenSlotWeights.code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameBytes (Out S σ D m0) NoH mC (PM rt S σ X lines D m0 sh c) g st (rtRel (SwRel σ X lines))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k m0 frameBytes (Out S σ D m0) (Hb sh) zC (PZ rt S σ X lines D m0 sh c) g' st' (rtRel (SwRel σ X lines)))
        st := by
  have hvars : (mC.envAt k g st.data).vars = g := rfl
  refine At2.walk hp hA wM ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ ↦ .done _ (.inl ⟨_, by simp [stopEntries], hpc.1⟩),
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 25) (.var 25)) (.lit 0)).eval
      (mC.envAt k g st.data) = false := hc.1
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hvars, low_W64, ext_W64,
    BitVec.and_self, beq_eq_false_iff_ne] at hc1
  have hL := hA.p.loopF hc1
  have hT' : frameBytes ≤ (rspOf m0).toNat := by have := hpre.rt.1.1; omega
  have hso : SameOutside st.data.dmem st'.data.dmem (Fr m0) :=
    (hm.sameOutside_within hA.wf (ProverX64V3Clmul.Field.Powers.edgeOkF_writes ok_wM.1)).mono
      fun a h ↦ inLim_fr (cu := mC.toCut) rfl hA.fixed hT' (by simp [lim0]) h
  have hk := hm.kept_ro hA.wf
  have hkeep : ∀ j, j ≠ 26 → j ≠ 27 → gOf σZ0 (mC.envAt k g st.data) j = g j := fun j h1 h2 ↦
    gOf_keep fun q hq he ↦ by
      simp only [σZ0, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact h1 he.symm
      · exact h2 he.symm
  have h26 : gOf σZ0 (mC.envAt k g st.data) 26 = g 25 := (gOf_given (σ := σZ0) rfl).trans rfl
  have h27 : gOf σZ0 (mC.envAt k g st.data) 27 = 8#64 := (gOf_given (σ := σZ0) rfl).trans rfl
  have hL' : LoopF rt S σ X lines D m0 sh c (gOf σZ0 (mC.envAt k g st.data)) st'.data :=
    LoopF.step hpre hL (fun j h1 h2 ↦ hkeep j (by omega) (by omega)) hk hm.df hso
      fun p hp ↦ .inl hp
  have hfix : Fixed m0 frameBytes (gOf σZ0 (mC.envAt k g st.data)) :=
    hA.fixed.of_low fun j hj ↦ hkeep j (by omega) (by omega)
  have hlen := lenOf_ge (sh := sh)
  refine .done _ (.inr ⟨_, hA.nextF (B := zC) hm hpc ok_wM.1 ?_ (fun q hq ↦ by cases hq)
    (bounds_table hpre rfl rfl hL'.labs)
    (fun a h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wM.2 (h.elim id False.elim))) ?_⟩)
  · exact fresh_cursor hpre hL' hfix (e := 0)
      (by rw [h26, hkeep 25 (by omega) (by omega)]; simp) (by omega)
  · refine ⟨hL', ?_, ?_, ?_, ?_, fun e he ↦ ?_⟩ <;> rw [h27] at *
    · decide
    · decide
    · simp only [BitVec.toNat_ofNat]; omega
    · rw [h26, hkeep 25 (by omega) (by omega)]; simp
    · simp at he

/-- **A turn of the zeroing** that writes `t` zero entries at the cursor (and the frame): the
entries zeroed before and these, memory changed only in the frame and the output. -/
theorem zero_turn (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameBytes (Out S σ D m0) (Hb sh) zC (PZ rt S σ X lines D m0 sh c) g st (rtRel (SwRel σ X lines)))
    {S1 : SState} {st' : MachineState} (hm : Match (zC.envAt k g st.data) S1 st'.data) {t : Nat}
    (ht0 : 0 < t) (ht : t ≤ 16) (hlen : (g 27).toNat - 8 + t ≤ lenOf sh)
    (hw : writesWithin S1 (lim0 ++ [(6, 0, 24 * t)]) = true)
    (hzw : ∀ o < 24 * t, findWrite 6 o S1.mem = some (.lit 0, o % 8)) :
    Kept st.data.dmem st'.data.dmem ∧
      SameOutside st.data.dmem st'.data.dmem (fun p ↦ Fr m0 p ∨ Hb sh g p) ∧
      (∀ e < (g 27).toNat - 8 + t, EAt st'.data.dmem (g 25 + BitVec.ofNat 64 (24 * e)) 0) ∧
      ∀ a, InLim (zC.envAt k g st.data) [(6, 0, 24 * t)] a → Hb sh g a := by
  obtain ⟨hL, h8, -, hle, h26, hz⟩ := hA.p
  have hT' : frameBytes ≤ (rspOf m0).toNat := by have := hpre.rt.1.1; omega
  have hr6 : (zC.envAt k g st.data).regions[6]? = some (g 26, 384) := by
    show (zC.toCut.regions g)[6]? = _
    rw [Cut.regions_get]; rfl
  obtain ⟨-, hnw, hc0, -⟩ := hL.out_sub (e := (g 27).toNat - 8) (n := 24 * t) (by omega)
    (by omega)
  have hnw' : (g 25).toNat + 24 * lenOf sh ≤ 2 ^ 64 :=
    (Run.block hL.run (List.mem_cons_of_mem _ List.mem_cons_self)).2.1
  rw [← h26] at hnw hc0
  unfold NoWrap at hnw
  -- The writes: the frame, or the `24 t` bytes at the cursor, in the output.
  have hW6 : ∀ a, InLim (zC.envAt k g st.data) [(6, 0, 24 * t)] a → InRange (g 26) (24 * t) a :=
    fun a h ↦ by
      obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
      rw [List.mem_singleton] at hq
      subst hq
      rw [hr6] at hb
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
      rw [inRange_num rfl (by omega)]
      simp only at h1 h2
      omega
  have hHb : ∀ a, InRange (g 26) (24 * t) a → Hb sh g a := fun a h ↦ by
    rw [inRange_num rfl (by omega)] at h
    unfold Hb
    rw [inRange_num rfl hnw']
    omega
  have hW : ∀ a, InLim (zC.envAt k g st.data) (lim0 ++ [(6, 0, 24 * t)]) a →
      Fr m0 a ∨ InRange (g 26) (24 * t) a := fun a h ↦ by
    rcases inLim_append.mp h with h | h
    · exact .inl (inLim_fr (cu := zC.toCut) rfl hA.fixed hT' (by simp [lim0]) h)
    · exact .inr (hW6 a h)
  have hk := hm.kept_ro hA.wf
  have hs : SameOutside st.data.dmem st'.data.dmem (fun p ↦ Fr m0 p ∨ InRange (g 26) (24 * t) p) :=
    (hm.sameOutside_within hA.wf hw).mono hW
  refine ⟨hk, hs.mono fun a h ↦ h.imp id (hHb a), fun e he ↦ ?_, fun a h ↦ hHb a (hW6 a h)⟩
  · by_cases hold : e < (g 27).toNat - 8
    · -- An entry zeroed before: its bytes are below the cursor, off the frame.
      obtain ⟨-, -, he0, hbe⟩ := hL.out_sub (e := e) (n := 24) (by omega) (by omega)
      refine EAt.of_agree (hz e hold) fun i hi ↦ hs _ fun h ↦ ?_
      rcases h with h | h
      · exact born_not_fr hpre (hbe i hi) h
      · rw [inRange_num rfl (by omega), toNat_add_of_lt (by omega), he0] at h
        omega
    · -- An entry this turn zeroes: `j = e - (27 - 8)` from the cursor.
      have hj := zero_entries hm hr6 (n := t) (by omega) hzw (e - ((g 27).toNat - 8)) (by omega)
      rwa [h26, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add,
        show (g 27).toNat - 8 + (e - ((g 27).toNat - 8)) = e by omega] at hj

/-- **The zeroing**: from its head, the next turn's head, or, all entries zeroed, the first
segment's head (`count ≠ 0`) or the end (`count = 0`). -/
theorem edgeZ (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hp : Placed OpenSlotWeights.code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameBytes (Out S σ D m0) (Hb sh) zC (PZ rt S σ X lines D m0 sh c) g st (rtRel (SwRel σ X lines))) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k m0 frameBytes (Out S σ D m0) (Hb sh) zC (PZ rt S σ X lines D m0 sh c) g' st' (rtRel (SwRel σ X lines)) ∧
        lenOf sh - (g' 27).toNat < lenOf sh - (g 27).toNat) ∨
      (∃ g', At2 k m0 frameBytes (Out S σ D m0) (Hb sh) oC
        (PO rt S σ X lines D m0 sh c wp first count) g' st' (rtRel (SwRel σ X lines))) ∨
      ∃ g', At2 k m0 frameBytes (Out S σ D m0) (Hb sh) xC
        (PX rt S σ X lines D m0 sh c first count) g' st' (rtRel (SwRel σ X lines)))
      st := by
  have hvars : (zC.envAt k g st.data).vars = g := rfl
  obtain ⟨hL, h8, hmod, hle, h26, hz⟩ := hA.p
  have hlenM := lenOf_mod (sh := sh)
  have hlenL := lenOf_le hL.slotLe
  have hr6 : (zC.envAt k g st.data).regions[6]? = some (g 26, 384) := by
    show (zC.toCut.regions g)[6]? = _
    rw [Cut.regions_get]; rfl
  have hb6 : (zC.envAt k g st.data).base 6 = g 26 := Env.base_eq hr6
  -- The frame's and the cursor's writes are covered at the next cut.
  have hcovZ : ∀ {B : Cut2} {σ' : List (Nat × Sym)} {d1 : MachineData}
      {t : Nat}, (zC.dirty ++ lim0).all (covered σ' [] zC B) = true →
      (∀ a, InLim (zC.envAt k g st.data) [(6, 0, 24 * t)] a → Hb sh g a) →
      gOf σ' (zC.envAt k g st.data) 25 = g 25 →
      ∀ a, InLim (zC.envAt k g st.data) (zC.dirty ++ (lim0 ++ [(6, 0, 24 * t)])) a ∨ Hb sh g a →
        InLim (B.envAt k (gOf σ' (zC.envAt k g st.data)) d1) B.dirty a ∨
          Hb sh (gOf σ' (zC.envAt k g st.data)) a := by
    intro B σ' d1 t hcv hH h25 a h
    have hHb : Hb sh g a → Hb sh (gOf σ' (zC.envAt k g st.data)) a := fun h ↦ by
      unfold Hb at h ⊢; rw [h25]; exact h
    rcases h with h | h
    · rcases inLim_append.mp h with h | h
      · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcv (inLim_append.mpr (.inl h)))
      · rcases inLim_append.mp h with h | h
        · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcv (inLim_append.mpr (.inr h)))
        · exact .inr (hHb (hH a h))
    · exact .inr (hHb h)
  refine At2.walk hp hA wZ ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- Another turn: eight entries zeroed.
    have hcmp : (SBool.cmp .eq .W64 (.bin .shl .W64 (.lit 64) (.var 24))
        (.bin .add .W64 (.lit 8) (.var 27))).eval (zC.envAt k g st.data) = false := by
      simpa [SBool.eval] using hc.1
    have hne : (g 27).toNat + 8 ≠ lenOf sh := fun h ↦ by
      rw [(zdone_iff hvars hL hle).mpr h] at hcmp
      cases hcmp
    obtain ⟨hk, hs, hzs, hH⟩ := zero_turn hpre hA hm (t := 8) (by decide) (by decide) (by omega)
      (ProverX64V3Clmul.Field.Powers.edgeOkF_writes ok_wZ_loop.1) ok_wZ_loop.2.2.1
    have hkeep : ∀ j, j ≠ 26 → j ≠ 27 → gOf σZ (zC.envAt k g st.data) j = g j := fun j h1 h2 ↦
      gOf_keep fun q hq he ↦ by
        simp only [σZ, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact h1 he.symm
        · exact h2 he.symm
    have h26' : gOf σZ (zC.envAt k g st.data) 26 = g 26 + BitVec.ofNat 64 192 := by
      rw [gOf_given (σ := σZ) rfl, ok_wZ_loop.2.2.2.1]
      simp only [Sym.eval, hb6]
      rfl
    have h27' : (gOf σZ (zC.envAt k g st.data) 27).toNat = (g 27).toNat + 8 := by
      rw [gOf_given (σ := σZ) rfl, ok_wZ_loop.2.2.2.2]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hvars, BitVec.toNat_add,
        BitVec.toNat_ofNat]
      omega
    have hL' : LoopF rt S σ X lines D m0 sh c (gOf σZ (zC.envAt k g st.data)) st'.data :=
      LoopF.step hpre hL (fun j h1 h2 ↦ hkeep j (by omega) (by omega)) hk hm.df hs fun _ h ↦ h
    have hfix : Fixed m0 frameBytes (gOf σZ (zC.envAt k g st.data)) :=
      hA.fixed.of_low fun j hj ↦ hkeep j (by omega) (by omega)
    have hcur : gOf σZ (zC.envAt k g st.data) 26 =
        gOf σZ (zC.envAt k g st.data) 25 + BitVec.ofNat 64 (24 * (g 27).toNat) := by
      rw [h26', hkeep 25 (by omega) (by omega), h26, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    refine .done _ (.inl ⟨_, hA.nextF (B := zC) hm hpc ok_wZ_loop.1
      (fresh_cursor hpre hL' hfix hcur (by omega)) (fun q hq ↦ by cases hq)
      (bounds_table hpre rfl rfl hL'.labs)
      (hcovZ (t := 8) ok_wZ_loop.2.1 hH (hkeep 25 (by omega) (by omega))) ?_, by omega⟩)
    refine ⟨hL', by omega, by omega, by omega, ?_, fun e he ↦ ?_⟩
    · rw [h27', show (g 27).toNat + 8 - 8 = (g 27).toNat by omega]
      exact hcur
    · rw [hkeep 25 (by omega) (by omega)]
      exact hzs e (by omega)
  all_goals
    have hcmp : (SBool.cmp .eq .W64 (.bin .shl .W64 (.lit 64) (.var 24))
        (.bin .add .W64 (.lit 8) (.var 27))).eval (zC.envAt k g st.data) = true := by
      simpa [SBool.eval] using hc.2.1
    have hdone : (g 27).toNat + 8 = lenOf sh := (zdone_iff hvars hL hle).mp hcmp
    have h9 : g 9 = BitVec.ofNat 64 count := (hA.fixed.regs .r9).trans hpre.countR
    have hsmall := hpre.small
    have hc0 := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hvars, h9] at hc0
  · -- All entries zeroed, `count = 0`: the end.
    have hcnt : count = 0 := by
      have := congrArg BitVec.toNat (beq_iff_eq.mp hc0)
      simp only [BitVec.toNat_ofNat, Width.bits] at this
      omega
    obtain ⟨hk, hs, hzs, hH⟩ := zero_turn hpre hA hm (t := 16) (by decide) (by decide) (by omega)
      (ProverX64V3Clmul.Field.Powers.edgeOkF_writes ok_wZ_out.1) ok_wZ_out.2.2
    have hL' : LoopF rt S σ X lines D m0 sh c (gOf [] (zC.envAt k g st.data)) st'.data :=
      LoopF.step hpre hL (fun _ _ _ ↦ rfl) hk hm.df hs fun _ h ↦ h
    refine .done _ (.inr (.inr ⟨_, hA.nextF (B := xC) hm hpc ok_wZ_out.1
      (fresh2_none (Nat.le_of_eq rfl)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (hcovZ (t := 16) ok_wZ_out.2.1 hH rfl) ⟨hL', fun e he ↦ ?_⟩⟩))
    have h0 : swAt sh c first count 0 e = 0 := by
      unfold swAt
      split <;> first | omega | rfl
    rw [h0]
    exact hzs e (by omega)
  · -- All entries zeroed, `count ≠ 0`: the first segment.
    have hcnt : count ≠ 0 := fun h ↦ by
      subst h
      simp at hc0
    obtain ⟨hk, hs, hzs, hH⟩ := zero_turn hpre hA hm (t := 16) (by decide) (by decide) (by omega)
      (ProverX64V3Clmul.Field.Powers.edgeOkF_writes ok_wZ_seg.1) ok_wZ_seg.2.2.1
    obtain ⟨-, -, -, hr10, hr11, hr9, hr8⟩ := ok_wZ_seg
    have hkeep : ∀ j, j < 28 ∨ 32 < j → gOf σO0 (zC.envAt k g st.data) j = g j := fun j hj ↦
      gOf_keep fun q hq he ↦ by
        simp only [σO0, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp only at he <;> omega
    have hL' : LoopF rt S σ X lines D m0 sh c (gOf σO0 (zC.envAt k g st.data)) st'.data :=
      LoopF.step hpre hL (fun j h1 h2 ↦ hkeep j (by omega)) hk hm.df hs fun _ h ↦ h
    have h8g : g 8 = BitVec.ofNat 64 first := (hA.fixed.regs .r8).trans hpre.firstR
    have hb2 : (zC.envAt k g st.data).base 2 = reg m0 .rcx := by
      show (((zC.toCut.regions g)[2]?).map (·.1)).getD 0 = _
      rw [Cut.regions_get]
      exact hA.fixed.regs .rcx
    have hcl := hpre.claim
    have hword : ∀ {o v : Nat}, o + 8 ≤ 48 → WordAt m0.dmem (reg m0 .rcx + BitVec.ofNat 64 o) 8 v →
        (zC.envAt k g st.data).load 2 o 8 = BitVec.ofNat 64 v := fun ho hw ↦
      ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (by
        rw [hb2]
        exact hw.of_agree fun i hi ↦ by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact Area.run_same hpre hpre.claimA (out_claim_apart hpre) hL.run (by omega))
    refine .done _ (.inr (.inl ⟨_, hA.nextF (B := oC) hm hpc ok_wZ_seg.1
      (fresh2_none (Nat.le_of_eq rfl)) (fun q hq ↦ by cases hq)
      (bounds_table hpre rfl rfl hL'.labs)
      (hcovZ (t := 16) ok_wZ_seg.2.1 hH (hkeep 25 (by omega))) ⟨hL', ?_, ?_, fun e he ↦ ?_⟩⟩))
    · have h28 : gOf σO0 (zC.envAt k g st.data) 28 = 0#64 := (gOf_given (σ := σO0) rfl).trans rfl
      rw [h28, BitVec.toNat_zero]
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · rw [gOf_given (σ := σO0) rfl, hr10]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hvars, h8g]
        rw [show 1600 * (first + 0) = first * 1600 by ring, BitVec.ofNat_mul]
      · rw [gOf_given (σ := σO0) rfl, hr11, hkeep 25 (by omega)]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hvars, h8g]
        rw [show 24 * (1600 * (first + 0)) + 16 = first * 38400 + 16 by ring, BitVec.ofNat_add,
          BitVec.ofNat_mul]
        ac_rfl
      · rw [gOf_given (σ := σO0) rfl, hr9]
        simp only [Sym.eval]
        rw [hword (o := 32) (by decide) hcl.wPtr]
        simp
      · rw [gOf_given (σ := σO0) rfl, hr8]
        simp only [Sym.eval]
        exact hword (o := 40) (by decide) hcl.wLen
    · have h28 : gOf σO0 (zC.envAt k g st.data) 28 = 0#64 := (gOf_given (σ := σO0) rfl).trans rfl
      rw [h28, BitVec.toNat_zero]
      exact Nat.zero_le _
    · have h28 : gOf σO0 (zC.envAt k g st.data) 28 = 0#64 := (gOf_given (σ := σO0) rfl).trans rfl
      have h0 : swAt sh c first (gOf σO0 (zC.envAt k g st.data) 28).toNat 0 e = 0 := by
        unfold swAt
        rw [h28, BitVec.toNat_zero]
        split <;> first | omega | rfl
      rw [h0, hkeep 25 (by omega)]
      exact hzs e (by omega)

end

end ProverX64V3Clmul.KeccakGkr.SlotWeights
