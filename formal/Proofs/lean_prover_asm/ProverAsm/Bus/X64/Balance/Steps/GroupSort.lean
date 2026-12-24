module

public import ProverAsm.Bus.X64.Balance.Steps.GroupCollect

/-!
# `prove_balance`'s groups: a group's blocks sorted by offset

`group.sort_by_key(|b| b.offset)` on shape `i`'s pointers (`ptrs`), in the group's buffer at `160(%rsp)`: from 2 to 20
of them `insertion_sort_shift_left<&LeafBlock>` (2249, `InsertionBlocksSpec`), from 21 on `driftsort_main<&LeafBlock>`
(2254, `DriftsortBlocksSpec`). The code reaches `driftsort_main` only past its guard `21 ≤ len` (1849, 1871), so the
slice is not empty, as `driftsort_main` needs (it divides by the length). After either (2250, 2255) the buffer holds
the pointers stably sorted by their blocks' `offset`s (`OffSorted`), which the sort did not write; then 1884
(`Q1884`).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Contract.Sort (ElemsAt SortPre SortPost OffsetsAt)
open ProverAsm.Model.Sort (stableSort)

@[expose] public section

/-- Pointers in memory are one list. -/
theorem elems_usize_eq {d : DataMem} {b : BitVec 64} {xs ys : List Nat} (hx : ElemsAt UsizeAt 8 d b xs)
    (hy : ElemsAt UsizeAt 8 d b ys) (hl : xs.length = ys.length) : xs = ys :=
  List.ext_getElem hl fun i h1 h2 => usize_unique (hx i h1) (hy i h2)

/-- Two regions apart, each a callee's region. -/
theorem regions_pair [Kraken.Labels] {σ : RtState} {d : MachineData} {S : Nat} {r1 r2 : BitVec 64 × Nat}
    (h1 : Regions σ d S [r1]) (h2 : Regions σ d S [r2]) (hap : Apart r1.1 r1.2 r2.1 r2.2) :
    Regions σ d S [r1, r2] := by
  refine ⟨fun r hr => ?_, List.pairwise_pair.mpr hap⟩
  rcases List.mem_pair.mp hr with rfl | rfl
  · exact h1.1 _ List.mem_cons_self
  · exact h2.1 _ List.mem_cons_self

/-- Shape `i`'s blocks sorted by offset where the blocks' bytes are kept, the ghosts as they were. -/
theorem Q1884.keep {σ : RtState} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d d' : MachineData}
    (hq : Q1884 σ L g d) (hk : ∀ q, InBlk L q → d'.dmem.get? q = d.dmem.get? q) : Q1884 σ L g d' := by
  obtain ⟨w, i, Ln, ns, p, ks, cap, xs, ⟨hV, h12, h76⟩, key, hkey, hs⟩ := hq
  have hin := hV.arr
  have hnw := hV.nw
  unfold NoWrap at hnw
  refine ⟨w, i, Ln, ns, p, ks, cap, xs, ⟨hV.keep (fun _ _ => rfl) hk, h12, h76⟩, key, fun q hq => ?_, hs⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  have hj' := List.mem_range.mp (List.mem_filter.mp hj).1
  obtain ⟨x, hx, h1, h2⟩ := hin
  refine UsizeAt.of_eq (hkey _ hq) fun t ht => hk _ ⟨x, hx, ?_, ?_⟩ <;>
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, off_off, off_add_ofNat, ← off, off_toNat (by omega)] <;> omega

/-- The call to a sort by offset, returning at `B`. -/
def sortCallG (B : Cut2) : CallB :=
  { B := B, p := 7, res := [], σ := some [], ws := some [⟨0, 0, 8, .retAddr⟩],
    args := [(.rdi, .var 32), (.rsi, .var 31)] }

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **A sort by offset's call** (2249 or 2254) from `QSortG lo hi`, the sort's contract for `n0 ≤ lo` pointers: after
it the pointers sorted at `B` (`Q1884`), or a stop. -/
theorem e_gsort (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) {lo hi n0 : Nat}
    (hn0 : n0 ≤ lo) {l : Label}
    (hsort : ∀ σ ps key, SpecOrStop (Kraken.label! l)
      (fun m ↦ SortPre rt Sr σ UsizeAt 8 n0 ps m ∧ OffsetsAt σ Sr m (reg m .rdi) ps key)
      (SortPost rt Sr σ UsizeAt 8 (· = stableSort key ps) ps))
    {A B : Cut2} (hrsA : A.rs = rsF ++ []) (hlabA : A.labels = labsF) (hrs : B.rs = rsF ++ [])
    (hpos : B.rs.all (0 < ·.2) = true) (hborn : (List.range' 7 (B.rs.length - 7)).all B.born.contains = true)
    (hbd : B.bounds = alignF ++ []) (hal : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (BaseB rt S σ0 m0 a A (QSortG lo hi)) g st)
    {lf : Leaf} (hok : leafOk A (.callTo (sortCallG B)) lf = true) {st1 : MachineState}
    (hl : lf.Holds (A.envAt k g st.data) k st1) (hstop : lf.stop = .call l B.i) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B
      (BaseB rt S σ0 m0 a B Q1884) ((sortCallG B).ghosts A lf.S (A.envAt k g st.data) st2.data) st2 ∨
      AtStop st2) st1 := by
  have hS : fsz ≤ S := by omega
  have hσ := leafOk_call_sigma (c := sortCallG B) rfl hok
  have hws := leafOk_call_ws (c := sortCallG B) rfl hok
  have hm := hl.1
  have hrdi : reg st1.data .rdi = g 32 :=
    hm.regs .rdi _ (leafOk_call_arg hok (r := .rdi) (v := .var 32) (by simp [sortCallG]))
  have hrsi : reg st1.data .rsi = g 31 :=
    hm.regs .rsi _ (leafOk_call_arg hok (r := .rsi) (v := .var 31) (by simp [sortCallG]))
  have h0 : A.rs[0]? = some (17, fsz + 72) := by rw [hrsA, rsF_eq]; rfl
  have hrsp1 := call_rsp hA h0 hm (leafOk_call_low hok).2.2.2
  have hlen7 : A.rs.length = 7 := by rw [hrsA]; rfl
  have hkeep : ∀ σ L, StateB rt σ0 m0 a σ L st1.data → RegOk σ0 S m0 A entryB g L →
      ∀ q, InBlk L q → st1.data.dmem.get? q = st.data.dmem.get? q := fun σ L hs1 hreg =>
    blk_kept h hS hA hreg hs1.2.2.1 hm (leafOk_call_within hok) (limOk_of (leafOk_call_low hok).1)
      (by unfold limOf; rw [hws]; rfl)
  -- the group's pointers at the call
  have hgrp : ∀ σ L, StateB rt σ0 m0 a σ L st1.data → RegOk σ0 S m0 A entryB g L → QSortG lo hi σ L g st.data →
      ∃ w i Ln ns p ks cap, GrpDone L g st1.data w i Ln ns p ks cap (ptrs p (refs ks i ks.length)) ∧
        lo ≤ (refs ks i ks.length).length ∧ (refs ks i ks.length).length < hi ∧
        g 31 = BitVec.ofNat 64 (refs ks i ks.length).length ∧ g 32 = g 1020 := fun σ L hs1 hreg hq => by
    obtain ⟨w, i, Ln, ns, p, ks, cap, ⟨hV, h12, h76⟩, hlo, hhi, h31, h32⟩ := hq
    exact ⟨w, i, Ln, ns, p, ks, cap, ⟨hV.keep (fun _ _ => rfl) (hkeep σ L hs1 hreg), h12, h76⟩, hlo, hhi, h31, h32⟩
  -- the slice: the group's buffer
  have hslice : ∀ σ L, StateB rt σ0 m0 a σ L st1.data → RegOk σ0 S m0 A entryB g L → QSortG lo hi σ L g st.data →
      ∃ cap L1, L = (g 32, 8 * cap) :: L1 ∧ (g 31).toNat ≤ cap ∧ 8 * cap < 2 ^ 63 := fun σ L hs1 hreg hq => by
    obtain ⟨w, i, Ln, ns, p, ks, cap, ⟨⟨L1, hL, -, -, hle, h63, -⟩, -⟩, -, -, h31, h32⟩ := hgrp σ L hs1 hreg hq
    rw [ptrs_length] at hle
    exact ⟨cap, L1, by rw [h32]; exact hL, by rw [h31, toNat_ofNat_lt (by omega)]; exact hle, h63⟩
  have hinB : ∀ σ L, StateB rt σ0 m0 a σ L st1.data → RegOk σ0 S m0 A entryB g L → QSortG lo hi σ L g st.data →
      ∀ q, InRange (g 32) (8 * (g 31).toNat) q → InBlk L q := fun σ L hs1 hreg hq q hin => by
    obtain ⟨cap, L1, hL, hle, -⟩ := hslice σ L hs1 hreg hq
    have hnwB : NoWrap (g 32) (8 * cap) := (hs1.2.2.1.2 _ (hL ▸ List.mem_cons_self)).2.1.2.1
    unfold NoWrap at hnwB
    rw [inRange_iff (by omega)] at hin
    exact ⟨_, hL ▸ List.mem_cons_self, hin.1, by dsimp only; omega⟩
  obtain ⟨-, -, σa, La, hsa, hrega, hqa⟩ := hA.p
  refine call_stepB h hSr hA hrsA hlabA hok hl hstop rfl rfl rfl hrs hpos hborn hbd
    (Pc := fun σ m => ∃ ps key, SortPre rt Sr σ UsizeAt 8 n0 ps m ∧ OffsetsAt σ Sr m (reg m .rdi) ps key)
    (Qc := fun σ m m' => ∃ ps key, (SortPre rt Sr σ UsizeAt 8 n0 ps m ∧ OffsetsAt σ Sr m (reg m .rdi) ps key) ∧
      SortPost rt Sr σ UsizeAt 8 (· = stableSort key ps) ps m m')
    (fun σ m ⟨ps, key, hp⟩ => (hsort σ ps key m hp).mono fun _ h =>
      h.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ps, key, hp, h3⟩) id)
    ?_ (G := fun _ q => InRange (g 32) (8 * (g 31).toNat) q) ?_ ?_ ?_
  · -- the sort's precondition
    intro σ L hs1 hreg hq hpre hdf
    obtain ⟨w, i, Ln, ns, p, ks, cap, ⟨hV, -, -⟩, hlo, -, h31, h32⟩ := hgrp σ L hs1 hreg hq
    obtain ⟨L1, hL1, x, hx, hx1, hx2⟩ := hV.arr1
    have hnwA := hV.nw
    obtain ⟨L1', hL, -, -, hle, h63, -, hel⟩ := hV
    obtain rfl : L1 = L1' := (List.cons.inj (hL1.symm.trans hL)).2
    rw [ptrs_length] at hle
    have hmem : (g 1020, 8 * cap) ∈ L := hL ▸ List.mem_cons_self
    have hxL : x ∈ L := hL ▸ List.mem_cons_of_mem _ hx
    have hend := block_end hs1 hmem
    dsimp only at hend
    have hnwA' := hnwA
    unfold NoWrap at hnwA'
    have hpw := hs1.2.2.1.1
    rw [hL] at hpw
    have hapx : Apart (g 1020) (8 * cap) x.1 x.2 := (List.pairwise_cons.mp hpw).1 x hx
    have hlen := toNat_ofNat_lt (n := (refs ks i ks.length).length) (by omega)
    refine ⟨_, offKey st1.data.dmem, ⟨hpre, by rw [hrdi, h32]; exact hel, by rw [hrsi, h31, hlen, ptrs_length],
      by rw [ptrs_length]; omega, by rw [hrdi, h32, ptrs_length]; omega, by rw [ptrs_length]; omega,
      by rw [hrdi, h32]; exact slice_regions h hSr hrsp1 hs1.2.2.1 hpre hmem (by rw [ptrs_length]; omega), hdf, ?_⟩,
      ptrs_lt hnwA (Nat.le_refl _) ks i,
      fun q hq => ⟨offKey_of hs1.2.2.1 ⟨x, hxL, hx1, hx2⟩ hnwA (Nat.le_refl _) ks i q hq, ?_⟩⟩
    · obtain ⟨hS0, -⟩ := stack_facts h
      have hfz : fsz = 2464 := rfl
      have h16 : (rspOf m0).toNat % 16 = 8 := h.2.1
      rw [hrsp1, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
      omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      have hj' := List.mem_range.mp (List.mem_filter.mp hj).1
      have ea : off (BitVec.ofNat 64 (off p (88 * j)).toNat) 32 = off p (88 * j + 32) := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, off_off]
      have hat := off_toNat (p := p) (o := 88 * j + 32) (by omega)
      rw [hrdi, h32, ea]
      refine regions_pair (slice_regions h hSr hrsp1 hs1.2.2.1 hpre hmem (by rw [ptrs_length]; omega))
        (sub_regions h hSr hrsp1 hs1.2.2.1 hpre hxL (by omega) (by omega)) ?_
      unfold Apart at hapx ⊢
      dsimp only at hapx ⊢
      rw [hat, ptrs_length]
      omega
  · -- the sort's return
    rintro σ L d2 hs1 hreg hq ⟨ps', key, hpre', hpost⟩
    obtain ⟨σ', ys, hrt, hlive, hno, -, -, -, hdf2⟩ := hpost
    have hxl : ps'.length = (g 31).toNat := by rw [← hpre'.1.2.2.1, hrsi]
    have e : ∀ p, InRange (reg st1.data .rdi) (8 * ps'.length) p ↔ InRange (g 32) (8 * (g 31).toNat) p := by
      rw [hrdi, hxl]; exact fun _ => Iff.rfl
    refine ⟨σ', ?_, fun b hb => by rw [hlive]; exact hb, fun q hq' => .inr (hinB σ L hs1 hreg hq q hq'),
      fun q hq' => hno q ((e q).mpr hq'), hdf2⟩
    have := hrt
    rwa [hrdi, hxl] at this
  · -- the slice is none of `A`'s regions
    intro σ r b n hr i hi hG
    exfalso
    have hG' : InRange (g 32) (8 * (g 31).toNat) (b + BitVec.ofNat 64 i) := hG
    have hs1a := StateB.leaf h hS hA hrega hsa hm (leafOk_call_within hok) (limOk_of (leafOk_call_low hok).1)
    have hblk := hinB σa La hs1a hrega hqa _ hG'
    rcases Nat.lt_or_ge r 7 with h7 | h7
    · have hold := old_byte h hS hrega h7 hr i hi
      exact not_src hold.1 hold.2 (blk_byte hsa.2.2.1 hblk).1
    · rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get,
        List.getElem?_eq_none (by omega)] at hr
      cases hr
  · -- at `B`
    rintro st2 σ σ' L hs1 hreg hq ⟨ps', key, hpre', σ'', ys, hrt, -, -, hel, hperm, hsorted, -⟩ hs2
    obtain ⟨w, i, Ln, ns, p, ks, cap, ⟨hV, h12, h76⟩, -, -, h31, h32⟩ := hgrp σ L hs1 hreg hq
    obtain ⟨L1, hL1, x, hx, hx1, hx2⟩ := hV.arr1
    have hnwA := hV.nw
    unfold NoWrap at hnwA
    obtain ⟨L1', hL, hc, h0, hle, h63, hnw, hel0⟩ := hV
    obtain rfl : L1 = L1' := (List.cons.inj (hL1.symm.trans hL)).2
    rw [ptrs_length] at hle h0
    have hxl : ps'.length = (refs ks i ks.length).length := by
      rw [← hpre'.1.2.2.1, hrsi, h31, toNat_ofNat_lt (by omega)]
    have hps : ps' = ptrs p (refs ks i ks.length) :=
      elems_usize_eq (by have := hpre'.1.2.1; rwa [hrdi, h32] at this) hel0 (by rw [hxl, ptrs_length])
    subst hps
    have hyl : ys.length = (refs ks i ks.length).length := by rw [hperm.length_eq, ptrs_length]
    have hB1 := hs1.2.2.1
    rw [hL] at hB1
    have hnwB : NoWrap (g 1020) (8 * cap) := (hB1.2 _ List.mem_cons_self).2.1.2.1
    unfold NoWrap at hnwB
    -- the older blocks kept across the call
    have hk0 : ∀ q, InBlk L1 q → st2.data.dmem.get? q = st1.data.dmem.get? q := fun q hq' => hrt.2.2.2.1 q fun hc' => by
      obtain ⟨hsq, hno, hmq⟩ := blk_byte hB1 (InBlk.cons hq' _)
      rcases hc' with hc' | hc' | hc' | hc'
      · exact hno hc'
      · exact not_src (stack_entry h (scratch_byte h hSr hrsp1 hc').2).1
          (stack_entry h (scratch_byte h hSr hrsp1 hc').2).2 hsq
      · have hc2 : InRange (g 1020) (8 * (ptrs p (refs ks i ks.length)).length) q := by
          have := hc'; rwa [hrdi, h32] at this
        rw [ptrs_length, inRange_iff (by omega)] at hc2
        exact not_head hB1 hq' ⟨hc2.1, by dsimp only; omega⟩
      · rw [Option.isNone_iff_eq_none.mp hc'] at hmq
        cases hmq
    have hg : (sortCallG B).ghosts A lf.S (A.envAt k g st.data) st2.data = g := funext fun j => by
      show gC (sigmaOf A (sortCallG B).B lf.S (exOf (sortCallG B).res (sortCallG B).resM)) (sortCallG B).res
        (sortCallG B).resM _ _ j = _
      rw [hσ]
      rfl
    rw [hg]
    have hlenB : (sortCallG B).B.rs.length = 7 := by show B.rs.length = 7; rw [hrs]; rfl
    have hel' := hel
    rw [hrdi, h32] at hel'
    refine ⟨fun r b n h7 hb => (no_new hlenB h7 hb).elim,
      fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new hlenB h7 hb).elim,
      (fun _ hq' => by rw [show (sortCallG B).B.aliases = [] from hal] at hq'; cases hq'), (fun _ hq' => by cases hq'),
      w, i, Ln, ns, p, ks, cap, ys, ⟨⟨L1, hL, hc.keep (fun _ _ => rfl) hk0, by omega, by omega, h63, hnw, hel'⟩, h12,
        by rw [hyl, ← ptrs_length p]; exact h76⟩, key, fun q hq' => ?_, hsorted⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq'
    have hj' := List.mem_range.mp (List.mem_filter.mp hj).1
    refine UsizeAt.of_eq (hpre'.2.2 _ hq').1 fun t ht => hk0 _ ⟨x, hx, ?_, ?_⟩ <;>
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, off_off, off_add_ofNat, ← off, off_toNat (by omega)] <;> omega

/-- **To 1884** (from 2250 or 2255), after a sort: the jump. -/
theorem e_1884 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A : Cut2} (hrsA : A.rs = rsF ++ [])
    (hlabA : A.labels = labsF) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (BaseB rt S σ0 m0 a A Q1884) g st)
    {lf : Leaf} (hok : leafOk A (.edge c1884 7 (some []) (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st') :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1884 (BaseB rt S σ0 m0 a c1884 Q1884)
      (gOf (sigmaOf A c1884 lf.S) (A.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c1884.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1884.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1884.rs.length - 7)).all c1884.born.contains = true := by decide
  have hbd : c1884.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  have hg : gOf (sigmaOf A c1884 lf.S) (A.envAt k g st.data) = g := funext fun j => by rw [hσ]; rfl
  rw [hg]
  exact ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), hq.keep hk⟩

/-- **`insertion_sort_shift_left<&LeafBlock>`'s call** (`c2249`): the pointers sorted at 2250, or a stop. -/
theorem step_c2249 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
    (hins : ProverAsm.Contract.Sort.InsertionBlocksSpec rt Sr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2249 (BaseB rt S σ0 m0 a c2249 Q2249) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2250
      (BaseB rt S σ0 m0 a c2250 Q1884) g st) ∨ AtStop st) st := by
  have hw := w2249_ok
  rw [w2249] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2249 ⟨?_, trivial⟩ ⟨fun st' hl => ?_, trivial⟩
  · rfl
  refine (e_gsort (lo := 2) (hi := 21) (l := ProverAsm.Contract.Sort.insertionBlocksLabel) (A := c2249) (B := c2250)
      h hSr (Nat.le_refl _) hins (List.append_nil _).symm rfl (List.append_nil _).symm (by decide) (by decide)
      (List.append_nil _).symm rfl hA h1 hl ?_).mono fun _ h => h.imp (fun h => ⟨_, h⟩) id
  rfl

/-- **`driftsort_main<&LeafBlock>`'s call** (`c2254`), past the guard `21 ≤ len`: the pointers sorted at 2255, or a
stop. -/
theorem step_c2254 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
    (hdrift : ProverAsm.Contract.Sort.DriftsortBlocksSpec rt Sr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2254 (BaseB rt S σ0 m0 a c2254 Q2254) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2255
      (BaseB rt S σ0 m0 a c2255 Q1884) g st) ∨ AtStop st) st := by
  have hw := w2254_ok
  rw [w2254] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2254 ⟨?_, trivial⟩ ⟨fun st' hl => ?_, trivial⟩
  · rfl
  refine (e_gsort (lo := 21) (hi := 2 ^ 64) (l := ProverAsm.Contract.Sort.driftsortBlocksLabel) (A := c2254)
      (B := c2255) h hSr (Nat.le_refl _) hdrift (List.append_nil _).symm rfl (List.append_nil _).symm (by decide)
      (by decide) (List.append_nil _).symm rfl hA h1 hl ?_).mono fun _ h => h.imp (fun h => ⟨_, h⟩) id
  rfl

/-- **After `insertion_sort_shift_left`** (`c2250`): 1884. -/
theorem step_c2250 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2250 (BaseB rt S σ0 m0 a c2250 Q1884) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1884
      (BaseB rt S σ0 m0 a c1884 Q1884) g st) st := by
  have hw := w2250_ok
  rw [w2250] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2250 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e_1884 h hS (A := c2250) (List.append_nil _).symm rfl hA h1 hl⟩, trivial⟩

/-- **After `driftsort_main`** (`c2255`): 1884. -/
theorem step_c2255 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2255 (BaseB rt S σ0 m0 a c2255 Q1884) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1884
      (BaseB rt S σ0 m0 a c1884 Q1884) g st) st := by
  have hw := w2255_ok
  rw [w2255] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2255 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e_1884 h hS (A := c2255) (List.append_nil _).symm rfl hA h1 hl⟩, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
