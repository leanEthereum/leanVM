module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Create
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.Sem
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.InsKit

/-!
# `drift::sort`: `find_existing_run`'s start

From `f` the rest's first two words `R[0]`, `R[1]` (region 4), indices of `sizes` (the panics'
bounds checks refuted), then at `f1` their sizes' words (regions 5, 6) and the run's direction
`is_less(R[1], R[0])` (`desc_eval`): with two words left, the sorted run of them, or the swap of a
strictly descending pair (`sw`, `PSw`); else a scan from the third word, non-descending (`a0`) or
strictly descending (`d0`) (`PScan`).

`RunCtx` is what every cut of the run's creation knows besides `v`: the loop's state but for `v`, the
rest's length at least two and the good run's length, the run's start (ghost 28) at the rest.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05
open ProverAsm.Model.Sort
open ProverAsm.Commit.X64 (ult_toNat eq_toNat add_toNat)
open ScratchSort (Hv BornApart FrameByte RegionOk)

set_option Elab.async false

@[expose] public section

theorem frameCut_f1 : FrameCut f1 := ⟨rfl, fun q hq => by simpa [f1, mcut] using hq⟩
theorem frameCut_a0 : FrameCut a0 := ⟨rfl, fun q hq => by simpa [a0, scanH, mcut] using hq⟩
theorem frameCut_d0 : FrameCut d0 := ⟨rfl, fun q hq => by simpa [d0, scanH, mcut] using hq⟩
theorem frameCut_sw : FrameCut sw := ⟨rfl, fun q hq => by simpa [sw, mcut] using hq⟩
theorem frameCut_rn : FrameCut rn := ⟨rfl, fun q hq => by simpa [rn, mcut] using hq⟩

/-- **The run's context**: the loop's state but for `v` (`W ++ R` a permutation of `xs`, the runs,
the stack), the scan (23) at `W`'s end, the rest (24) `R`, at least two words and the good run's
length (27), the stack's length (26), the run's start (28) at `R`. -/
def RunCtx [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c : BitVec 64)
    (g : Nat → BitVec 64) (W R rs ds : List Nat) (d : DataMem) : Prop :=
  Clo m0 c g ∧ MgOk m0 g ∧ (W ++ R).Perm xs ∧ RunsAt sizes (reg m0 .rcx).toNat eager (rs ++ [(g 25).toNat]) W ∧
    (rs ++ [(g 25).toNat]).head? = some 1 ∧ StackAt d (rspOf m0 - BitVec.ofNat 64 816) rs ds ∧ DepthsOk ds ∧
    (g 23).toNat = W.length ∧ (g 24).toNat = R.length ∧ (g 26).toNat = rs.length ∧ (g 27).toNat ≤ R.length ∧
    2 ≤ R.length ∧ g 28 = reg m0 .rdi + BitVec.ofNat 64 (8 * W.length)

/-- The run's direction between consecutive words `p`, `q`: strictly descending (`is_less(q, p)`)
when `dsc`, else not. -/
def Dir (sizes : List Nat) (dsc : Bool) (p q : Nat) : Prop := decide (KeyLt sizes q p) = dsc

/-- **The facts at `f1`**: the rest's first two words (29, 30) and their sizes' addresses (31, 32),
`sizes`' length (67), `c` (68). -/
def PF1 [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c sp : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ W R rs ds, RunCtx m0 sizes xs eager c g W R rs ds d.dmem ∧ UsizesAt d.dmem (reg m0 .rdi) (W ++ R) ∧
    g 29 = BitVec.ofNat 64 (R.getD 1 0) ∧ g 30 = BitVec.ofNat 64 (R.getD 0 0) ∧
    g 31 = sp + BitVec.ofNat 64 (R.getD 1 0) * BitVec.ofNat 64 8 ∧
    g 32 = sp + BitVec.ofNat 64 (R.getD 0 0) * BitVec.ofNat 64 8 ∧
    g 67 = BitVec.ofNat 64 sizes.length ∧ g 68 = c

/-- **The facts at a scan's head** (`a0`, `d0`), at the rest's word `i` (35): the word before it (29)
and its size (36), the direction (37), the word's address (38), `sizes`' pointer (66) and length
(67); the words before `i` all in the direction. -/
def PScan [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c sp : BitVec 64)
    (dsc : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ W R rs ds i, RunCtx m0 sizes xs eager c g W R rs ds d.dmem ∧ UsizesAt d.dmem (reg m0 .rdi) (W ++ R) ∧
    2 ≤ i ∧ i < R.length ∧ g 35 = BitVec.ofNat 64 i ∧ g 29 = BitVec.ofNat 64 (R.getD (i - 1) 0) ∧
    g 36 = BitVec.ofNat 64 (sizes.getD (R.getD (i - 1) 0) 0) ∧ g 37 = Sort4.bitv dsc ∧
    g 38 = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + i)) ∧ g 66 = sp ∧
    g 67 = BitVec.ofNat 64 sizes.length ∧ Adj (Dir sizes dsc) R i

/-- **The facts at the reverse's single swaps** (`sw`): the run `R.take L` strictly descending, `j`
(35) of its `L / 2` (39) swaps done, `L` (40); the word `j`'s (41) and its mirror's (38) addresses. -/
def PSw [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ W R rs ds L j, RunCtx m0 sizes xs eager c g W R rs ds d.dmem ∧
    UsizesAt d.dmem (reg m0 .rdi) (W ++ revK (R.take L) j ++ R.drop L) ∧ Adj (Dir sizes true) R L ∧
    2 ≤ L ∧ L ≤ R.length ∧ j < L / 2 ∧ g 35 = BitVec.ofNat 64 j ∧ g 39 = BitVec.ofNat 64 (L / 2) ∧
    g 40 = BitVec.ofNat 64 L ∧ g 41 = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + j)) ∧
    g 38 = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + (L - 1 - j)))

/-- **The facts at the run's end** (`rn`): its length `L` (35), at least two words of the rest, all in
the direction (37). -/
def PRn [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ W R rs ds L dsc, RunCtx m0 sizes xs eager c g W R rs ds d.dmem ∧ UsizesAt d.dmem (reg m0 .rdi) (W ++ R) ∧
    2 ≤ L ∧ L ≤ R.length ∧ g 35 = BitVec.ofNat 64 L ∧ g 37 = Sort4.bitv dsc ∧ Adj (Dir sizes dsc) R L

/-! ## The arithmetic and the compares -/

section
variable [Kraken.Labels] {E : Env}

theorem ite_not_eval (c : SBool) (a b : Sym) : (Sym.ite (.not c) a b).eval E = (Sym.ite c b a).eval E := by
  show (if (!c.eval E) = true then _ else _) = (if c.eval E = true then _ else _)
  cases c.eval E <;> rfl

omit [Kraken.Labels] in
theorem andB_eq (b : Bool) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (Sort4.bitv b) (Sort4.bitv b)) (BitVec.ofNat 64 0) = !b := by
  cases b <;> decide

omit [Kraken.Labels] in
theorem eq1B (b : Bool) : CmpOp.apply .eq .W8 (Sort4.bitv b) (BitVec.ofNat 64 1) = b := by
  cases b <;> decide

/-- `is_less(x, y)`, the sizes `sy` of `y` and `sx` of `x` (`lessBit sy sx x y`): `KeyLt x y`. -/
theorem lessBit_key (sizes : List Nat) {sx sy a b : Sym} {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (hsx : sizes.getD x 0 < 2 ^ 64) (hsy : sizes.getD y 0 < 2 ^ 64)
    (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y)
    (hsxe : sx.eval E = BitVec.ofNat 64 (sizes.getD x 0)) (hsye : sy.eval E = BitVec.ofNat 64 (sizes.getD y 0)) :
    (Sort4.lessBit sy sx a b).eval E = Sort4.bitv (decide (KeyLt sizes x y)) := by
  rw [Sort4.eval_lessBit, hsxe, hsye, ha, hb, Quicksort.isLessV_key sizes hx hy hsx hsy]

omit [Kraken.Labels] in
/-- A word of `ys` at `p`, loaded from a region whose bytes are its. -/
theorem load_word {r : Nat} {b p : BitVec 64} {n off i : Nat} {ys : List Nat} (hr : E.regions[r]? = some (b, n))
    (hv : UsizesAt E.mem0 p ys) (hbase : b + BitVec.ofNat 64 off = p + BitVec.ofNat 64 (8 * i))
    (hi : i < ys.length) : E.load r off 8 = BitVec.ofNat 64 (ys.getD i 0) := by
  refine Coarsen.load_usize hr ?_
  rw [hbase, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hv.2 i hi

end

theorem off_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem getD_append_r (l r : List Nat) (t : Nat) : (l ++ r).getD (l.length + t) 0 = r.getD t 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem adj_take {R : List Nat} {rel : Nat → Nat → Prop} {L : Nat} (h : Adj rel R L) (hL : L ≤ R.length) :
    Adj rel (R.take L) (R.take L).length := by
  intro j a b hj h1 h2
  rw [List.length_take_of_le hL] at hj
  rw [List.getElem?_take_of_lt (by omega)] at h1 h2
  exact h j a b hj h1 h2

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {sizes xs : List Nat}
  {c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- The precondition's `sizes`: its words, its length below `2^64`, each word an index of it. -/
theorem sizes_facts (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {d : DataMem}
    (hk : ScratchSort.Keeps σ S m0 d) :
    UsizesAt d sp sizes ∧ UsizeAt d c sp.toNat ∧ UsizeAt d (off c 8) sizes.length ∧ sizes.length < 2 ^ 64 :=
  have h := clos_of hpre hk
  ⟨h.2.2.2, h.2.1, h.2.2.1, h.2.2.1.1⟩

/-- A word of a permutation of `xs` is an index of `sizes`. -/
theorem idx_lt (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {ys : List Nat} (hp : ys.Perm xs)
    {i : Nat} (hi : i < ys.length) : ys.getD i 0 < sizes.length := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hpre.2.2.2.1 _ (hp.mem_iff.mp (List.getElem_mem _))

/-- `v`'s words across a leaf that writes only the frame. -/
theorem v_frame (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 816 (Out σ S m0) (Hv m0) A P g st (rtRel σ.own)) (hc : FrameCut A)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(0, 0, 816)] = true)
    {ys : List Nat} (hl : ys.length = xs.length) (hv : UsizesAt st.data.dmem (reg m0 .rdi) ys) :
    UsizesAt st'.data.dmem (reg m0 .rdi) ys := by
  have hb := pre_base hpre
  have hn := hb.2.2.1
  have hnw := hb.v_region.1.1
  unfold NoWrap at hnw
  refine StackOffsets.UsizesAt.of_eq hv fun i hi => hm.sameOutside_within hA.wf hw _ fun h => ?_
  refine (ScratchSort.VS.ok (F := 816) hb (.inl ?_)).2.1 (ScratchSort.dirty_frame hA hc h |>.ok hb hS).1
  rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega), hn]
  omega

/-- **The run's context across a leaf**: the ghosts up to `28` kept, the stack kept. -/
theorem RunCtx.next {g g' : Nat → BitVec 64} {W R rs ds : List Nat} {d d' : DataMem}
    (h : RunCtx m0 sizes xs eager c g W R rs ds d) (e : ∀ j < 29, g' j = g j)
    (hst : StackAt d' (rspOf m0 - BitVec.ofNat 64 816) rs ds) : RunCtx m0 sizes xs eager c g' W R rs ds d' := by
  obtain ⟨⟨c18, c19, c20⟩, hmg, hp, hr, hbt, -, hds, h23, h24, h26, h27, h2, h28⟩ := h
  refine ⟨⟨(e 18 (by decide)).trans c18, (e 19 (by decide)).trans c19, (e 20 (by decide)).trans c20⟩,
    ?_, hp, ?_, ?_, hst, hds, ?_, ?_, ?_, ?_, h2, (e 28 (by decide)).trans h28⟩
  · unfold MgOk; rw [e 27 (by decide)]; exact hmg
  all_goals first
    | (rwa [e 25 (by decide)])
    | (rwa [e 23 (by decide)])
    | (rwa [e 24 (by decide)])
    | (rwa [e 26 (by decide)])
    | (rwa [e 27 (by decide)])

/-- **A leaf to a cut of the run's creation** whose regions are `rs0` and `ext`, the regions beyond
`rs0` given, its aliases the closure's and `al`, no bounds; the ghosts below `29` kept. -/
theorem run_next (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {A B : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st
        (rtRel σ.own)) (hcA : FrameCut A) (hcB : FrameCut B)
    (hdB : (0, 0, 816) ∈ B.dirty)
    (hm : Match (A.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + B.i))
    {σ' : List (Nat × Sym)} {p : Nat} (hok : edgeOkF 18 σ' A B p Sy (writable A) = true)
    (hclo : Clo m0 c g) (e : ∀ j < 29, gOf σ' (A.envAt k g st.data) j = g j)
    (hrs : B.rs.take 4 = rs0) (hro : 0 ∉ B.ro ∧ 1 ∈ B.ro ∧ 2 ∈ B.ro ∧ 3 ∈ B.ro)
    (hbn : 0 ∉ B.born ∧ 1 ∉ B.born ∧ 2 ∉ B.born ∧ 3 ∉ B.born)
    (hext : ∀ r b n, 4 ≤ r → (B.regions (gOf σ' (A.envAt k g st.data)))[r]? = some (b, n) →
      RegionOk 816 σ S m0 B r b n)
    (hba : BornApart B (gOf σ' (A.envAt k g st.data))) {al : List (Sym × Nat × Int)}
    (hal : B.aliases = clos ++ al)
    (hal' : ∀ q ∈ al, q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) s.data) =
      (B.envAt k (gOf σ' (A.envAt k g st.data)) s.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : B.bounds = []) (hQ : Q' (gOf σ' (A.envAt k g st.data)) s.data) :
    At2 k m0 816 (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B Q') (gOf σ' (A.envAt k g st.data)) s (rtRel σ.own) := by
  have hb := pre_base hpre
  obtain ⟨-, -, hregA, -, -⟩ := hA.p
  obtain ⟨hww, -⟩ := ScratchSort.ww_of_edgeOkF hok
  have e17 := ScratchSort.base17 hA
  have hclo' : Clo m0 c (gOf σ' (A.envAt k g st.data)) :=
    ⟨(e 18 (by decide)).trans hclo.1, (e 19 (by decide)).trans hclo.2.1, (e 20 (by decide)).trans hclo.2.2⟩
  have hk := ScratchSort.keeps_leaf hb hS hA hcA hregA.bornVS hm hww
  refine ScratchSort.next_at hb hS hA hcA hcB hdB hm hpc hok
    (fun r b n hbr => ?_) hba (fun q hq => ?_) (fun q hq => by rw [hbd] at hq; cases hq) hQ
  · rcases Nat.lt_or_ge r 4 with hr | hr
    · exact rs0_ok hpre hrs hro hbn ((e 17 (by decide)).trans e17) hclo' hr hbr
    · exact hext r b n hr hbr
  · rw [hal, List.mem_append] at hq
    rcases hq with hq | hq
    · exact clos_al hpre hrs hclo' hk ((e 9 (by decide)).trans (hA.fixed.regs .r9)) q hq
    · exact hal' q hq

/-- A cut's region `r`, its base the ghost `j`. -/
theorem regions_of {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} {r j n : Nat}
    (h : B.rs[r]? = some (j, n)) : (B.envAt k g d).regions[r]? = some (g j, n) := by
  show (B.regions g)[r]? = _
  rw [Cut.regions_get, h]; rfl

/-- **A leaf to the run's depth** (`dp`) with the next run `N`: `v` holding `W ++ N ++ R'`, the ghosts
below `33` kept. -/
theorem run_dp (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own)) (hcA : FrameCut A)
    (hm : Match (A.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + dp.i))
    {σ' : List (Nat × Sym)} (hok : edgeOkF 18 σ' A dp 4 Sy (writable A) = true)
    (hσ : ∀ j < 33, σ'.lookup j = none) {W N R' rs ds : List Nat} (hclo : Clo m0 c g) (hmg : MgOk m0 g)
    (hv : UsizesAt s.data.dmem (reg m0 .rdi) (W ++ (N ++ R'))) (hperm : (W ++ (N ++ R')).Perm xs)
    (hruns : RunsAt sizes (reg m0 .rcx).toNat eager (rs ++ [(g 25).toNat]) W)
    (hbot : (rs ++ [(g 25).toNat]).head? = some 1)
    (hst : StackAt s.data.dmem (rspOf m0 - BitVec.ofNat 64 816) rs ds) (hds : DepthsOk ds)
    (h23 : (g 23).toNat = W.length) (h26 : (g 26).toNat = rs.length) (hN : 0 < N.length)
    (hrun : RunOk sizes (reg m0 .rcx).toNat eager (gOf σ' (A.envAt k g st.data) 33).toNat N) :
    At2 k m0 816 (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 sizes xs eager c))
      (gOf σ' (A.envAt k g st.data)) s (rtRel σ.own) := by
  have hb := pre_base hpre
  obtain ⟨-, -, hregA, -, -⟩ := hA.p
  have e : ∀ j < 33, gOf σ' (A.envAt k g st.data) j = g j := fun j hj => gOf_none (hσ j hj)
  have hclo' : Clo m0 c (gOf σ' (A.envAt k g st.data)) :=
    ⟨(e 18 (by decide)).trans hclo.1, (e 19 (by decide)).trans hclo.2.1, (e 20 (by decide)).trans hclo.2.2⟩
  have hmg' : MgOk m0 (gOf σ' (A.envAt k g st.data)) := by unfold MgOk; rw [e 27 (by decide)]; exact hmg
  obtain ⟨hww, -⟩ := ScratchSort.ww_of_edgeOkF hok
  obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := dp) (g := gOf σ' (A.envAt k g st.data)) rfl (by decide) rfl
    ((e 17 (by decide)).trans (ScratchSort.base17 hA)) hclo'
  refine ScratchSort.next_at hb hS hA hcA frameCut_dp (by decide) hm hpc hok hreg hba
    (by rw [show dp.aliases = clos from rfl]
        exact clos_al hpre rfl hclo' (ScratchSort.keeps_leaf hb hS hA hcA hregA.bornVS hm hww)
          ((e 9 (by decide)).trans (hA.fixed.regs .r9)))
    (fun q hq => by cases hq)
    ⟨hclo', hmg', W, N, R', rs, ds, ⟨hv, hperm, ?_, ?_, hst, hds⟩, hrun,
      fun h => absurd h (List.ne_nil_of_length_pos hN), ?_, ?_, hN⟩
  · rwa [e 25 (by decide)]
  · rwa [e 25 (by decide)]
  · rwa [e 23 (by decide)]
  · rwa [e 26 (by decide)]

/-- **From `f`**: the rest's first two words, indices of `sizes`, to `f1`. -/
theorem f_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) f (Pq rt σ S m0 f (PF m0 sizes xs eager c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) f1 (Pq rt σ S m0 f1 (PF1 m0 sizes xs eager c sp)) g' st (rtRel σ.own) ∧
        g' 23 = g 23) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, hclo, hmg, W, R, rs, ds, ⟨hv, hperm, hruns, hbot, hst, hds⟩, h23, h24, h2, h27, h26,
    h28⟩ := hA.p
  have hlen : (W ++ R).length = xs.length := hperm.length_eq
  have hend := hb.v_end
  rw [List.length_append] at hlen
  set E := f.envAt k g st.data with hE
  have hk := ScratchSort.keeps_at hb hS hA frameCut_f
  obtain ⟨hsz, hcsp, hclen, hslen⟩ := sizes_facts hpre hk
  have e20 : g 20 = c := hclo.2.2
  have r3 : E.regions[3]? = some (c, 16) := by rw [regions_of (B := f) (r := 3) (j := 20) rfl, e20]
  have r4 : E.regions[4]? = some (g 28, 16) := regions_of (B := f) (r := 4) (j := 28) rfl
  have L38 : E.load 3 8 8 = BitVec.ofNat 64 sizes.length := Coarsen.load_usize r3 hclen
  have L30 : E.load 3 0 8 = sp := by
    rw [Coarsen.load_usize (off := 0) r3 (by rw [BitVec.add_zero]; exact hcsp)]; simp
  have Lw : ∀ t < 2, E.load 4 (8 * t) 8 = BitVec.ofNat 64 (R.getD t 0) := fun t ht => by
    rw [load_word r4 (i := W.length + t) hv (by rw [h28, off_add, Nat.mul_add]) (by simp; omega),
      getD_append_r]
  have L0 := Lw 0 (by decide)
  have L8 := Lw 1 (by decide)
  simp only [Nat.mul_zero, Nat.mul_one] at L0 L8
  have hR0 := idx_lt hpre hperm (i := W.length) (by simp; omega)
  have hR1 := idx_lt hpre hperm (i := W.length + 1) (by simp; omega)
  rw [show W.length = W.length + 0 from rfl, getD_append_r] at hR0
  rw [getD_append_r] at hR1
  have hlt : ∀ t, t = 0 ∨ t = 1 → (E.load 4 (8 * t) 8).toNat < (E.load 3 8 8).toNat := by
    rintro t (rfl | rfl)
    · rw [Nat.mul_zero, L0, L38, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslen,
        Nat.mod_eq_of_lt (by omega)]; exact hR0
    · rw [Nat.mul_one, L8, L38, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslen,
        Nat.mod_eq_of_lt (by omega)]; exact hR1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wF ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hc, _⟩ => (Quicksort.panic_false hc.1 (hlt 1 (.inr rfl))).elim,
      fun s ⟨_, hc, _⟩ => (Quicksort.panic_false hc.1 (hlt 0 (.inl rfl))).elim,
      fun s ⟨hm, hc, hpc⟩ => .done _ ⟨gOf σF1 E, ?_, gOf_none (by decide)⟩, trivial⟩
  have hσ : ∀ j < 29, σF1.lookup j = none := by decide
  have e : ∀ j < 29, gOf σF1 E j = g j := fun j hj => gOf_none (hσ j hj)
  have hk' := ScratchSort.keeps_leaf hb hS hA frameCut_f (by
    obtain ⟨-, -, hr, -⟩ := hA.p; exact hr.bornVS) hm (ScratchSort.ww_of_edgeOkF okFF1).1
  obtain ⟨-, hcsp', -, -⟩ := sizes_facts hpre hk'
  have g31 : gOf σF1 E 31 = sp + BitVec.ofNat 64 (R.getD 1 0) * BitVec.ofNat 64 8 := by
    show BinOp.apply .add .W64 (E.load 3 0 8) (BinOp.apply .mul .W64 (E.load 4 8 8) (BitVec.ofNat 64 8)) = _
    rw [L30, L8]; simp only [BinOp.apply, low_W64, ext_W64]
  have g32 : gOf σF1 E 32 = sp + BitVec.ofNat 64 (R.getD 0 0) * BitVec.ofNat 64 8 := by
    show BinOp.apply .add .W64 (E.load 3 0 8) (BinOp.apply .mul .W64 (E.load 4 0 8) (BitVec.ofNat 64 8)) = _
    rw [L30, L0]; simp only [BinOp.apply, low_W64, ext_W64]
  have g68 : gOf σF1 E 68 = c := load_c hpre rfl hclo.2.1 hk
  have hsp : (sp, 8 * sizes.length) ∈ rsMine sizes sp (reg m0 .r9) c := by simp [rsMine]
  refine run_next hS hpre hA frameCut_f frameCut_f1 (by decide) hm hpc okFF1 hclo e (by decide) (by decide)
    (by decide) (fun r b n hr hbr => ?_)
    (fun r r2 _ _ _ _ hne hr hr2 => by
      simp only [f1, mcut, List.mem_singleton] at hr hr2; exact absurd (hr.trans hr2.symm) hne)
    rfl (fun q hq => ?_) rfl ⟨W, R, rs, ds, RunCtx.next ⟨hclo, hmg, hperm, hruns, hbot, hst, hds, h23, h24, h26,
      h27, h2, h28⟩ e (stackAt_leaf hm (by rw [← ScratchSort.base17 hA]; exact regions_of (B := f) (r := 0) rfl)
        wRun_stack.1 hst hds),
      v_frame hS hpre hA frameCut_f hm wRun_frame.1 (by simp; omega) hv, L8, L0, g31, g32, L38, g68⟩
  · match r, hr, hbr with
    | 4, _, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk 816 σ S m0 f1 4 (gOf σF1 E 28) 16
      rw [e 28 (by decide), h28]
      exact ScratchSort.vwin_regionOk hb (by decide) (by decide) (by decide) (by omega)
    | 5, _, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk 816 σ S m0 f1 5 (gOf σF1 E 31) 8
      rw [g31]
      exact ScratchSort.size_regionOk hb hsp (by decide) (by decide) hR1
    | 6, _, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk 816 σ S m0 f1 6 (gOf σF1 E 32) 8
      rw [g32]
      exact ScratchSort.size_regionOk hb hsp (by decide) (by decide) hR0
    | r + 7, _, hbr => cases hbr
  · set E1 := f1.envAt k (gOf σF1 E) s.data
    have r3' : E1.regions[3]? = some (c, 16) := by
      rw [regions_of (B := f1) (r := 3) (j := 20) rfl, e 20 (by decide), e20]
    have L30' : E1.load 3 0 8 = sp := by
      rw [Coarsen.load_usize (off := 0) r3' (by rw [BitVec.add_zero]; exact hcsp')]; simp
    have z : BitVec.ofInt 64 0 = 0#64 := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · show gOf σF1 E 28 = _
      rw [ScratchSort.base_of (B := f1) (r := 4) (j := 28) (n := 16) rfl, z, BitVec.add_zero]
    · show BinOp.apply .add .W64 (E1.load 3 0 8) (BinOp.apply .mul .W64 (gOf σF1 E 29) (BitVec.ofNat 64 8)) = _
      rw [ScratchSort.base_of (B := f1) (r := 5) (j := 31) (n := 8) rfl, z, BitVec.add_zero, L30', g31]
      show BinOp.apply .add .W64 sp (BinOp.apply .mul .W64 (E.load 4 8 8) (BitVec.ofNat 64 8)) = _
      rw [L8]; simp only [BinOp.apply, low_W64, ext_W64]
    · show BinOp.apply .add .W64 (E1.load 3 0 8) (BinOp.apply .mul .W64 (gOf σF1 E 30) (BitVec.ofNat 64 8)) = _
      rw [ScratchSort.base_of (B := f1) (r := 6) (j := 32) (n := 8) rfl, z, BitVec.add_zero, L30', g32]
      show BinOp.apply .add .W64 sp (BinOp.apply .mul .W64 (E.load 4 0 8) (BitVec.ofNat 64 8)) = _
      rw [L0]; simp only [BinOp.apply, low_W64, ext_W64]
    · show gOf σF1 E 68 = _
      rw [ScratchSort.base_of (B := f1) (r := 3) (j := 20) (n := 16) rfl, z, BitVec.add_zero, g68, e 20 (by decide),
        e20]

omit [Host] in
/-- `v + 8 a + 8 b`, as the code computes it. -/
theorem addr2 {p : BitVec 64} {a b : Nat} :
    BinOp.apply .add .W64 (p + BitVec.ofNat 64 (8 * a)) (BinOp.apply .mul .W64 (BitVec.ofNat 64 b)
        (BitVec.ofNat 64 8)) =
      p + BitVec.ofNat 64 (8 * (a + b)) := by
  simp only [BinOp.apply, low_W64, ext_W64, Sort4.ofNat_mul8, off_add, Nat.mul_add]

/-- **A leaf to a scan's head** (`a0`, `d0`). -/
theorem to_scan (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {A B : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st
        (rtRel σ.own)) (hcA : FrameCut A) (hcB : FrameCut B)
    (hB : B.rs = rs0 ++ [(38, 8)] ∧ B.born = [4] ∧ B.ro = ro0 ∧
      B.aliases = clos ++ [(add64 (.var 28) (mul8 (.var 35)), 4, 0)] ∧ B.bounds = [] ∧ (0, 0, 816) ∈ B.dirty)
    (hm : Match (A.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + B.i))
    {σ' : List (Nat × Sym)} (hok : edgeOkF 18 σ' A B 4 Sy (writable A) = true)
    (e : ∀ j < 29, gOf σ' (A.envAt k g st.data) j = g j) {W R rs ds : List Nat}
    (hctx : RunCtx m0 sizes xs eager c g W R rs ds st.data.dmem)
    (hst : StackAt s.data.dmem (rspOf m0 - BitVec.ofNat 64 816) rs ds)
    (hv : UsizesAt s.data.dmem (reg m0 .rdi) (W ++ R)) {dsc : Bool} {i : Nat} (hi2 : 2 ≤ i) (hiR : i < R.length)
    (g35 : gOf σ' (A.envAt k g st.data) 35 = BitVec.ofNat 64 i)
    (g29 : gOf σ' (A.envAt k g st.data) 29 = BitVec.ofNat 64 (R.getD (i - 1) 0))
    (g36 : gOf σ' (A.envAt k g st.data) 36 = BitVec.ofNat 64 (sizes.getD (R.getD (i - 1) 0) 0))
    (g37 : gOf σ' (A.envAt k g st.data) 37 = Sort4.bitv dsc)
    (g38 : gOf σ' (A.envAt k g st.data) 38 = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + i)))
    (g66 : gOf σ' (A.envAt k g st.data) 66 = sp)
    (g67 : gOf σ' (A.envAt k g st.data) 67 = BitVec.ofNat 64 sizes.length) (hadj : Adj (Dir sizes dsc) R i) :
    At2 k m0 816 (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B (PScan m0 sizes xs eager c sp dsc))
      (gOf σ' (A.envAt k g st.data)) s (rtRel σ.own) := by
  have hb := pre_base hpre
  obtain ⟨hrs, hbn, hro, hal, hbd, hdB⟩ := hB
  have hctx' := RunCtx.next hctx e hst
  have hlen : (W ++ R).length = xs.length := hctx.2.2.1.length_eq
  rw [List.length_append] at hlen
  have h28 := hctx'.2.2.2.2.2.2.2.2.2.2.2.2
  refine run_next hS hpre hA hcA hcB hdB hm hpc hok hctx.1 e (by rw [hrs]; rfl) (by rw [hro]; decide)
    (by rw [hbn]; decide) (fun r b n hr hbr => ?_)
    (fun r r2 _ _ _ _ hne hr hr2 => by
      rw [hbn, List.mem_singleton] at hr hr2; exact absurd (hr.trans hr2.symm) hne)
    hal (fun q hq => ?_) hbd ⟨W, R, rs, ds, i, hctx', hv, hi2, hiR, g35, g29, g36, g37, g38, g66, g67, hadj⟩
  · have hbr' : (B.rs[r]?).map (fun p => (gOf σ' (A.envAt k g st.data) p.1, p.2)) = some (b, n) := by
      rw [← Cut.regions_get]; exact hbr
    rw [hrs] at hbr'
    rcases (by omega : r = 4 ∨ 5 ≤ r) with rfl | h5
    · simp only [rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.map_some, Option.some.injEq, Prod.mk.injEq] at hbr'
      obtain ⟨rfl, rfl⟩ := hbr'
      rw [g38]
      exact ScratchSort.vwin_regionOk hb (by rw [hro]; decide) (by rw [hbn]; decide) (by decide) (by omega)
    · rw [List.getElem?_eq_none (by simp [rs0]; omega)] at hbr'; cases hbr'
  · rw [List.mem_singleton] at hq
    subst hq
    show BinOp.apply .add .W64 (gOf σ' (A.envAt k g st.data) 28)
      (BinOp.apply .mul .W64 (gOf σ' (A.envAt k g st.data) 35) (BitVec.ofNat 64 8)) = _
    rw [ScratchSort.base_of (B := B) (r := 4) (j := 38) (n := 8) (by rw [hrs]; rfl), g38, g35, h28, addr2,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **A leaf to the run's end** (`rn`). -/
theorem to_rn (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own)) (hcA : FrameCut A)
    (hm : Match (A.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + rn.i))
    {σ' : List (Nat × Sym)} (hok : edgeOkF 18 σ' A rn 4 Sy (writable A) = true)
    (e : ∀ j < 29, gOf σ' (A.envAt k g st.data) j = g j) {W R rs ds : List Nat}
    (hctx : RunCtx m0 sizes xs eager c g W R rs ds st.data.dmem)
    (hst : StackAt s.data.dmem (rspOf m0 - BitVec.ofNat 64 816) rs ds)
    (hv : UsizesAt s.data.dmem (reg m0 .rdi) (W ++ R)) {dsc : Bool} {L : Nat} (hL2 : 2 ≤ L) (hLR : L ≤ R.length)
    (g35 : gOf σ' (A.envAt k g st.data) 35 = BitVec.ofNat 64 L)
    (g37 : gOf σ' (A.envAt k g st.data) 37 = Sort4.bitv dsc) (hadj : Adj (Dir sizes dsc) R L) :
    At2 k m0 816 (Out σ S m0) (Hv m0) rn (Pq rt σ S m0 rn (PRn m0 sizes xs eager c))
      (gOf σ' (A.envAt k g st.data)) s (rtRel σ.own) :=
  run_next hS hpre hA hcA frameCut_rn (by decide) hm hpc hok hctx.1 e (by decide) (by decide) (by decide)
    (fun r b n hr hbr => by
      have hbr' : (rn.rs[r]?).map (fun p => (gOf σ' (A.envAt k g st.data) p.1, p.2)) = some (b, n) := by
        rw [← Cut.regions_get]; exact hbr
      rw [List.getElem?_eq_none (by simp [rn, mcut, rs0]; omega)] at hbr'; cases hbr')
    (fun _ _ _ _ _ _ _ hr => by cases hr) (al := []) rfl (fun q hq => by cases hq) rfl
    ⟨W, R, rs, ds, L, dsc, RunCtx.next hctx e hst, hv, hL2, hLR, g35, g37, hadj⟩

/-- **A leaf to the reverse's single swaps** (`sw`), `j` of the `L / 2` swaps done. -/
theorem to_sw (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own)) (hcA : FrameCut A)
    (hm : Match (A.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + sw.i))
    {σ' : List (Nat × Sym)} (hok : edgeOkF 18 σ' A sw 4 Sy (writable A) = true)
    (e : ∀ j < 29, gOf σ' (A.envAt k g st.data) j = g j) {W R rs ds : List Nat}
    (hctx : RunCtx m0 sizes xs eager c g W R rs ds st.data.dmem)
    (hst : StackAt s.data.dmem (rspOf m0 - BitVec.ofNat 64 816) rs ds) {L j : Nat}
    (hv : UsizesAt s.data.dmem (reg m0 .rdi) (W ++ revK (R.take L) j ++ R.drop L))
    (hadj : Adj (Dir sizes true) R L) (hL2 : 2 ≤ L) (hLR : L ≤ R.length) (hj : j < L / 2)
    (g35 : gOf σ' (A.envAt k g st.data) 35 = BitVec.ofNat 64 j)
    (g39 : gOf σ' (A.envAt k g st.data) 39 = BitVec.ofNat 64 (L / 2))
    (g40 : gOf σ' (A.envAt k g st.data) 40 = BitVec.ofNat 64 L)
    (g41 : gOf σ' (A.envAt k g st.data) 41 = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + j)))
    (g38 : gOf σ' (A.envAt k g st.data) 38 = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + (L - 1 - j)))) :
    At2 k m0 816 (Out σ S m0) (Hv m0) sw (Pq rt σ S m0 sw (PSw m0 sizes xs eager c))
      (gOf σ' (A.envAt k g st.data)) s (rtRel σ.own) := by
  have hb := pre_base hpre
  have hctx' := RunCtx.next hctx e hst
  have hlen : (W ++ R).length = xs.length := hctx.2.2.1.length_eq
  rw [List.length_append] at hlen
  have hend := hb.v_end
  have h28 := hctx'.2.2.2.2.2.2.2.2.2.2.2.2
  have ht : ∀ a, a + 8 ≤ 8 * xs.length → (reg m0 .rdi + BitVec.ofNat 64 a).toNat = (reg m0 .rdi).toNat + a :=
    fun a ha => toNat_add_ofNat _ _ (by omega)
  refine run_next hS hpre hA hcA frameCut_sw (by decide) hm hpc hok hctx.1 e (by decide) (by decide)
    (by decide) (fun r b n hr hbr => ?_) (fun r r2 b b2 n n2 hne hr hr2 hbr hbr2 => ?_)
    (al := [(add64 (.var 28) (mul8 (.var 35)), 4, 0), (.var 38, 5, 0)]) rfl (fun q hq => ?_) rfl
    ⟨W, R, rs, ds, L, j, hctx', hv, hadj, hL2, hLR, hj, g35, g39, g40, g41, g38⟩
  · have hbr' : (sw.rs[r]?).map (fun p => (gOf σ' (A.envAt k g st.data) p.1, p.2)) = some (b, n) := by
      rw [← Cut.regions_get]; exact hbr
    rcases (by omega : r = 4 ∨ r = 5 ∨ 6 ≤ r) with rfl | rfl | h6
    · simp only [sw, mcut, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hbr'
      obtain ⟨rfl, rfl⟩ := hbr'
      rw [g41]
      exact ScratchSort.vwin_regionOk hb (by decide) (by decide) (by decide) (by omega)
    · simp only [sw, mcut, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hbr'
      obtain ⟨rfl, rfl⟩ := hbr'
      rw [g38]
      exact ScratchSort.vwin_regionOk hb (by decide) (by decide) (by decide) (by omega)
    · rw [List.getElem?_eq_none (by simp [sw, mcut, rs0]; omega)] at hbr'; cases hbr'
  · have h45 : (r = 4 ∧ r2 = 5) ∨ (r = 5 ∧ r2 = 4) := by
      simp only [sw, mcut, List.mem_cons, List.not_mem_nil, or_false] at hr hr2; omega
    have hb4 : ((sw.rs[4]?).map fun p => (gOf σ' (A.envAt k g st.data) p.1, p.2)) =
        some (reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + j)), 8) := by
      simp only [sw, mcut, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, g41]
    have hb5 : ((sw.rs[5]?).map fun p => (gOf σ' (A.envAt k g st.data) p.1, p.2)) =
        some (reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + (L - 1 - j))), 8) := by
      simp only [sw, mcut, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, g38]
    rw [Cut.regions_get] at hbr hbr2
    unfold Apart
    rcases h45 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hb4] at hbr; rw [hb5] at hbr2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr2)
      rw [ht _ (by omega), ht _ (by omega)]; omega
    · rw [hb5] at hbr; rw [hb4] at hbr2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr2)
      rw [ht _ (by omega), ht _ (by omega)]; omega
  · have z : BitVec.ofInt 64 0 = 0#64 := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show BinOp.apply .add .W64 (gOf σ' (A.envAt k g st.data) 28)
        (BinOp.apply .mul .W64 (gOf σ' (A.envAt k g st.data) 35) (BitVec.ofNat 64 8)) = _
      rw [ScratchSort.base_of (B := sw) (r := 4) (j := 41) (n := 8) rfl, g41, g35, h28, addr2, z, BitVec.add_zero]
    · show gOf σ' (A.envAt k g st.data) 38 = _
      rw [ScratchSort.base_of (B := sw) (r := 5) (j := 38) (n := 8) rfl, z]
      exact (BitVec.add_zero _).symm

omit [Host] in
/-- The scan's direction from the first two words. -/
theorem desc_eval [Kraken.Labels] {E : Env} {sizes : List Nat} {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (hsx : sizes.getD x 0 < 2 ^ 64) (hsy : sizes.getD y 0 < 2 ^ 64)
    (h29 : E.vars 29 = BitVec.ofNat 64 x) (h30 : E.vars 30 = BitVec.ofNat 64 y)
    (h5 : E.load 5 0 8 = BitVec.ofNat 64 (sizes.getD x 0)) (h6 : E.load 6 0 8 = BitVec.ofNat 64 (sizes.getD y 0)) :
    descS.eval E = Sort4.bitv (decide (KeyLt sizes x y)) := by
  rw [show descS.eval E = (Sort4.lessBit (.load 6 0 8) (.load 5 0 8) (.var 29) (.var 30)).eval E from
    ite_not_eval _ _ _]
  exact lessBit_key sizes hx hy hsx hsy h29 h30 h5 h6

/-- **From `f1`**: the direction of the rest's first two words; two words left: the sorted run of
them, or their swap; else a scan from the third word. -/
theorem f1_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) f1 (Pq rt σ S m0 f1 (PF1 m0 sizes xs eager c sp)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 sizes xs eager c)) g' st
          (rtRel σ.own) ∧ g' 23 = g 23) ∨
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) a0 (Pq rt σ S m0 a0 (PScan m0 sizes xs eager c sp false)) g' st
          (rtRel σ.own) ∧ g' 23 = g 23) ∨
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) d0 (Pq rt σ S m0 d0 (PScan m0 sizes xs eager c sp true)) g' st
          (rtRel σ.own) ∧ g' 23 = g 23) ∨
      ∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) sw (Pq rt σ S m0 sw (PSw m0 sizes xs eager c)) g' st
          (rtRel σ.own) ∧ g' 23 = g 23) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, W, R, rs, ds, hctx, hv, g29, g30, g31, g32, g67, g68⟩ := hA.p
  obtain ⟨hclo, hmg, hperm, hruns, hbot, hst, hds, h23, h24, h26, h27, h2, h28⟩ := id hctx
  have hlen : (W ++ R).length = xs.length := hperm.length_eq
  have hend := hb.v_end
  rw [List.length_append] at hlen
  set E := f1.envAt k g st.data with hE
  have hk := ScratchSort.keeps_at hb hS hA frameCut_f1
  obtain ⟨hsz, -, -, hslen⟩ := sizes_facts hpre hk
  have hR0 := idx_lt hpre hperm (i := W.length + 0) (by simp; omega)
  have hR1 := idx_lt hpre hperm (i := W.length + 1) (by simp; omega)
  rw [getD_append_r] at hR0 hR1
  have L5 : E.load 5 0 8 = BitVec.ofNat 64 (sizes.getD (R.getD 1 0) 0) :=
    Sort4.load_size (by rw [regions_of (B := f1) (r := 5) (j := 31) rfl, g31]) hsz hR1
  have L6 : E.load 6 0 8 = BitVec.ofNat 64 (sizes.getD (R.getD 0 0) 0) :=
    Sort4.load_size (by rw [regions_of (B := f1) (r := 6) (j := 32) rfl, g32]) hsz hR0
  have hdesc := desc_eval (E := E) (by omega) (by omega) (ScratchSort.size_lt hsz _) (ScratchSort.size_lt hsz _)
    g29 g30 L5 L6
  set dsc := decide (KeyLt sizes (R.getD 1 0) (R.getD 0 0)) with hdsc
  have cD : (SBool.cmp .eq .W8 (.bin .and .W8 descS descS) (.lit 0)).eval E = !dsc := by
    show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (descS.eval E) (descS.eval E)) (BitVec.ofNat 64 0) = _
    rw [hdesc, andB_eq]
  have c2 : (SBool.cmp .eq .W64 (.var 24) (.lit 2)).eval E = decide (R.length = 2) := by
    show CmpOp.apply .eq .W64 (g 24) (BitVec.ofNat 64 2) = _
    rw [eq_toNat, h24]; simp
  have hr0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [← ScratchSort.base17 hA]; exact regions_of (B := f1) (r := 0) rfl
  have hadj2 : Adj (Dir sizes dsc) R 2 := adj_two (a := R.getD 0 0) (b := R.getD 1 0)
    (by rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
    (by rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
    rfl
  have e0 : ∀ {σ' : List (Nat × Sym)}, (∀ j < 29, σ'.lookup j = none) → ∀ j < 29, gOf σ' E j = g j :=
    fun h j hj => gOf_none (h j hj)
  have hσS : ∀ j < 29, σScan0.lookup j = none := by decide
  have g38 : gOf σScan0 E 38 = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + 2)) := by
    show BinOp.apply .add .W64 (g 28) (BinOp.apply .mul .W64 (BitVec.ofNat 64 2) (BitVec.ofNat 64 8)) = _
    rw [h28, addr2]
  have g66 : gOf σScan0 E 66 = sp := by
    show E.load 3 0 8 = _
    obtain ⟨-, hcsp, -, -⟩ := sizes_facts hpre hk
    rw [Coarsen.load_usize (off := 0) (by rw [regions_of (B := f1) (r := 3) (j := 20) rfl, hclo.2.2])
      (by rw [BitVec.add_zero]; exact hcsp)]; simp
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wF1 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨gOf [(33, .lit 5)] E, ?_, gOf_none (by decide)⟩),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inl ⟨gOf σScan0 E, ?_, gOf_none (by decide)⟩)),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (.inl ⟨gOf σScan0 E, ?_, gOf_none (by decide)⟩))),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (.inr ⟨gOf σSw2 E, ?_, gOf_none (by decide)⟩))), trivial⟩
  · -- two words, non-descending: the sorted run of them
    have h1 : (SBool.cmp .eq .W64 (.var 24) (.lit 2)).eval E = true := hc.1
    have h2' : (SBool.cmp .eq .W8 (.bin .and .W8 descS descS) (.lit 0)).eval E = true := hc.2.1
    rw [c2, decide_eq_true_eq] at h1
    rw [cD, Bool.not_eq_true', hdsc, decide_eq_false_iff_not] at h2'
    obtain ⟨a, b, rfl⟩ : ∃ a b, R = [a, b] := by
      match R, h1 with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    refine run_dp hS hpre hA frameCut_f1 hm hpc okF1Dp (by decide) (N := [a, b]) (R' := []) hclo hmg
      (by rw [List.append_nil]; exact v_frame hS hpre hA frameCut_f1 hm wRun_frame.2.1 (by simp; omega) hv)
      (by rwa [List.append_nil]) hruns hbot (stackAt_leaf hm hr0 wRun_stack.2.1 hst hds) hds h23 h26
      (by simp) ?_
    show RunOk sizes _ eager (BitVec.ofNat 64 5).toNat [a, b]
    exact runOk_sorted (a := [a, b]) (List.pairwise_pair.mpr (keyLe_of_not_lt h2'))
  · -- a non-descending scan
    have h1 : (SBool.cmp .eq .W64 (.var 24) (.lit 2)).eval E = false := hc.1
    have h2' : (SBool.cmp .eq .W8 (.bin .and .W8 descS descS) (.lit 0)).eval E = true := hc.2.1
    rw [c2, decide_eq_false_iff_not] at h1
    rw [cD, Bool.not_eq_true'] at h2'
    have hdscv : dsc = false := h2'
    exact to_scan hS hpre hA frameCut_f1 frameCut_a0 ⟨rfl, rfl, rfl, rfl, rfl, by decide⟩ hm hpc okF1A0
      (e0 hσS) hctx (stackAt_leaf hm hr0 wRun_stack.2.2.1 hst hds)
      (v_frame hS hpre hA frameCut_f1 hm wRun_frame.2.2.1 (by simp; omega) hv) (i := 2) le_rfl (by omega) rfl g29
      (by show E.load 5 0 8 = _; exact L5) (by show descS.eval E = _; rw [hdesc, hdscv]) g38 g66 g67
      (hdscv ▸ hadj2)
  · -- a strictly descending scan
    have h1 : (SBool.not (.cmp .eq .W64 (.var 24) (.lit 2))).eval E = true := hc.1
    have h2' : (SBool.cmp .eq .W8 (.bin .and .W8 descS descS) (.lit 0)).eval E = false := hc.2.1
    rw [show (SBool.not (.cmp .eq .W64 (.var 24) (.lit 2))).eval E = !(decide (R.length = 2)) by
      show (!(SBool.cmp .eq .W64 (.var 24) (.lit 2)).eval E) = _; rw [c2]] at h1
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at h1
    rw [cD, Bool.not_eq_false'] at h2'
    have hdscv : dsc = true := h2'
    exact to_scan hS hpre hA frameCut_f1 frameCut_d0 ⟨rfl, rfl, rfl, rfl, rfl, by decide⟩ hm hpc okF1D0
      (e0 hσS) hctx (stackAt_leaf hm hr0 wRun_stack.2.2.1 hst hds)
      (v_frame hS hpre hA frameCut_f1 hm wRun_frame.2.2.1 (by simp; omega) hv) (i := 2) le_rfl (by omega) rfl g29
      (by show E.load 5 0 8 = _; exact L5) (by show descS.eval E = _; rw [hdesc, hdscv]) g38 g66 g67
      (hdscv ▸ hadj2)
  · -- two words, strictly descending: their swap
    have h1 : (SBool.not (.cmp .eq .W64 (.var 24) (.lit 2))).eval E = false := hc.1
    have h2' : (SBool.cmp .eq .W8 (.bin .and .W8 descS descS) (.lit 0)).eval E = false := hc.2.1
    rw [show (SBool.not (.cmp .eq .W64 (.var 24) (.lit 2))).eval E = !(decide (R.length = 2)) by
      show (!(SBool.cmp .eq .W64 (.var 24) (.lit 2)).eval E) = _; rw [c2]] at h1
    rw [Bool.not_eq_false', decide_eq_true_eq] at h1
    rw [cD, Bool.not_eq_false'] at h2'
    have hdscv : dsc = true := h2'
    refine to_sw hS hpre hA frameCut_f1 hm hpc okF1Sw (e0 (by decide)) hctx
      (stackAt_leaf hm hr0 wRun_stack.2.2.2.1 hst hds) (L := 2) (j := 0) ?_ (hdscv ▸ hadj2) le_rfl (by omega)
      (by decide) rfl rfl rfl ?_ ?_
    · rw [revK_zero, List.append_assoc, List.take_append_drop]
      exact v_frame hS hpre hA frameCut_f1 hm wRun_frame.2.2.2.1 (by simp; omega) hv
    · show g 28 = _; rw [h28]; rfl
    · show BinOp.apply .add .W64 (g 28) (BitVec.ofNat 64 8) = _
      rw [h28]; simp only [BinOp.apply, low_W64, ext_W64, off_add]; rfl

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
