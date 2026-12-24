module

public import ProverAsm.Bus.X64.Balance.Steps.Sorted
public import ProverAsm.Bus.X64.Balance.Steps.Call
public import ProverAsm.Contract.Sort.Specs

/-!
# `prove_balance`'s shapes: the pairs sorted

The code sorts the shapes' buffer in place: `insertion_sort_shift_left` (1707, `InsertionUUSpec`) or `ipnsort`
(1776, `IpnsortUUSpec`). After the call (1708, or 1777 and its jump to 1708) the buffer holds `ys`, the pairs
sorted lexicographically, whose `dedupAdj` is `shapesOf ks` (`QSorted`).

The sorts' contracts need the slice to end strictly below `2 ^ 64`, as every block the function allocated does, a
live block (`block_end`).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Contract.Sort (ElemsAt PairAt SortPre SortPost)
open ProverAsm.Model.Sort (LexLe)

@[expose] public section

/-- **A block the function allocated ends strictly below `2 ^ 64`**, being live (`LiveMapped`). -/
theorem block_end [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 : MachineData} {a : BalanceArgs} {σ : RtState}
    {L : List (BitVec 64 × Nat)} {d : MachineData} (hs : StateB rt σ0 m0 a σ L d) {x : BitVec 64 × Nat}
    (hx : x ∈ L) : x.1.toNat + x.2 < 2 ^ 64 :=
  (hs.1.2.1.1.2.2 x (hs.2.2.1.2 x hx).2.2).2.2.2.2.2

/-- **The pairs sorted** (1708, 1777): the buffer (ghost 1084) of capacity `cap` (1080) holds `ys`, whose
`dedupAdj` is `shapesOf ks`, `len` of them (at least 2) in RBX (31), `len - 2` in R14 (32). -/
def QSorted : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ L0 p ks cap ys, L = (g 1084, 16 * cap) :: L0 ∧ Blks L0 d.dmem p ks ks.length ∧ ys.length ≤ cap ∧
    16 * cap < 2 ^ 63 ∧ 2 ≤ ys.length ∧ PairsAt d.dmem (g 1084) ys ∧
    Model.Bus.Leaves.dedupAdj ys = shapesOf ks ∧ g 1080 = BitVec.ofNat 64 cap ∧ g 31 = BitVec.ofNat 64 ys.length ∧
    g 32 = BitVec.ofNat 64 (ys.length - 2) ∧ BlkG g p ks

/-! ## Pairs -/

/-- `off` of `off`. -/
theorem off_off (b : BitVec 64) (o t : Nat) : off (off b o) t = off b (o + t) := by
  unfold off
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The pairs as the sorts' slice. -/
theorem PairsAt.elems {d : DataMem} {b : BitVec 64} {ys : List (Nat × Nat)} (h : PairsAt d b ys) :
    ElemsAt PairAt 16 d b ys := fun i hi => by
  obtain ⟨h1, h2⟩ := h.2 i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h1 h2
  exact ⟨h1, by rw [off_off]; exact h2⟩

/-- The sorts' slice as pairs. -/
theorem ElemsAt.pairs {d : DataMem} {b : BitVec 64} {ys : List (Nat × Nat)} (h : ElemsAt PairAt 16 d b ys)
    (hnw : NoWrap b (16 * ys.length)) : PairsAt d b ys := by
  refine ⟨hnw, fun j hj => ?_⟩
  obtain ⟨h1, h2⟩ := h j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact ⟨h1, by rw [← off_off]; exact h2⟩

/-- A `usize` in memory is one value. -/
theorem usize_unique {d : DataMem} {a : BitVec 64} {v w : Nat} (h1 : UsizeAt d a v) (h2 : UsizeAt d a w) : v = w := by
  have := congrArg BitVec.toNat ((word_of_usizeAt h1).symm.trans (word_of_usizeAt h2))
  rwa [toNat_ofNat_lt h1.1, toNat_ofNat_lt h2.1] at this

/-- The sorts' slice is the pairs in memory. -/
theorem elems_eq {d : DataMem} {b : BitVec 64} {xs ys : List (Nat × Nat)} (hx : ElemsAt PairAt 16 d b xs)
    (hy : PairsAt d b ys) (hl : xs.length = ys.length) : xs = ys := by
  refine List.ext_getElem hl fun i h1 h2 => ?_
  obtain ⟨u1, u2⟩ := hx i h1
  obtain ⟨v1, v2⟩ := hy.elems i h2
  exact Prod.ext (usize_unique u1 v1) (usize_unique u2 v2)

/-- **Sorted, deduplicated**: a permutation of the chunked pairs, sorted lexicographically, deduplicated, is
`shapesOf`. -/
theorem dedup_sorted {ks ys : List (Nat × Nat)} (hp : ys.Perm (chunk ks)) (hs : ys.Pairwise LexLe) :
    Model.Bus.Leaves.dedupAdj ys = shapesOf ks := by
  rw [shapesOf_eq]
  congr 1
  refine List.Perm.eq_of_pairwise
    (le := fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) = true) (fun a b _ _ h1 h2 => ?_)
    (hs.imp fun h => by simp only [decide_eq_true_eq]; exact h)
    (List.pairwise_mergeSort (fun a b c h1 h2 => ?_) (fun a b => ?_) _)
    (hp.trans (List.mergeSort_perm _ _).symm)
  · simp only [decide_eq_true_eq] at h1 h2
    exact Prod.ext (by omega) (by omega)
  · simp only [decide_eq_true_eq] at h1 h2 ⊢
    omega
  · simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **A range within a block of `L`** as a callee's region: off its stack, none of the runtime's, apart from the GOT
slots. -/
theorem sub_regions (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {σ : RtState} {L : List (BitVec 64 × Nat)}
    (hB : Blocks σ0 m0 σ d L) (hpre : RtPre rt Sr σ d) {x : BitVec 64 × Nat} (hmem : x ∈ L) {b : BitVec 64}
    {n : Nat} (h1 : x.1.toNat ≤ b.toNat) (h2 : b.toNat + n ≤ x.1.toNat + x.2) : Regions σ d Sr [(b, n)] := by
  obtain ⟨-, ⟨-, hnw, -⟩, hlive⟩ := hB.2 _ hmem
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hnw' := hnw
  unfold NoWrap at hnw'
  refine ⟨fun r hr => ?_, List.pairwise_singleton _ _⟩
  rw [List.mem_singleton] at hr
  subst hr
  refine ⟨⟨by unfold NoWrap; dsimp only; omega, ?_⟩, fun i hi => ?_, fun l hl i hi hin => ?_⟩
  · have hstk : ∀ j < Sr + 8, scratchRet m0 S (rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 j) := fun j hj =>
      (callee_stack h hSr hd (by
        unfold scratchRet InRange
        rw [BitVec.add_comm, BitVec.add_sub_cancel, toNat_ofNat_lt (by omega)]
        exact hj)).1
    have hap := blk_apart hB hmem (n := Sr + 8) (by omega) fun j hj => stack_entry h (hstk j hj)
    unfold Apart at hap ⊢
    dsimp only at hap ⊢
    omega
  · refine (blk_byte hB ⟨_, hmem, ?_, ?_⟩).2.1 <;> dsimp only at hi ⊢ <;> rw [off_toNat (by omega)] <;> omega
  · refine hpre.2.2.2.2.1.2.1 _ hlive l hl i hi ?_
    dsimp only at hin ⊢
    rw [inRange_iff (by omega)] at hin
    rw [inRange_iff (by omega)]
    omega

/-- **A slice of a block of `L`** as a callee's region: off its stack, none of the runtime's, apart from the GOT
slots. -/
theorem slice_regions (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {σ : RtState} {L : List (BitVec 64 × Nat)}
    (hB : Blocks σ0 m0 σ d L) (hpre : RtPre rt Sr σ d) {b : BitVec 64} {cap n : Nat} (hmem : (b, cap) ∈ L)
    (hn : n ≤ cap) : Regions σ d Sr [(b, n)] :=
  sub_regions h hSr hd hB hpre hmem (Nat.le_refl _) (by dsimp only; omega)

/-- The call to a sort, returning at `B`. -/
def sortCall (B : Cut2) : CallB :=
  { B := B, p := 7, res := [], σ := some [(32, .var 34)], ws := some [⟨0, 0, 8, .retAddr⟩],
    args := [(.rdi, .var 33), (.rsi, .var 32)] }

/-- **A sort's call** (1707 or 1776) from `QSort lo hi`, the sort's contract for `n0 ≤ lo` pairs: after it the pairs
sorted at `B`, or a stop. -/
theorem e_sort (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
    {lo hi n0 : Nat} (hn0 : n0 ≤ lo) (h2 : 2 ≤ lo) {l : Label}
    (hsort : ∀ σ xs, SpecOrStop (Kraken.label! l) (SortPre rt Sr σ PairAt 16 n0 xs)
      (SortPost rt Sr σ PairAt 16 (List.Pairwise LexLe) xs))
    {A B : Cut2} (hrsA : A.rs = rsF ++ []) (hlabA : A.labels = labsF) (hrs : B.rs = rsF ++ [])
    (hpos : B.rs.all (0 < ·.2) = true) (hborn : (List.range' 7 (B.rs.length - 7)).all B.born.contains = true)
    (hbd : B.bounds = alignF ++ []) (hal : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (BaseB rt S σ0 m0 a A (QSort lo hi)) g st)
    {lf : Leaf} (hok : leafOk A (.callTo (sortCall B)) lf = true) {st1 : MachineState}
    (hl : lf.Holds (A.envAt k g st.data) k st1) (hstop : lf.stop = .call l B.i) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B
      (BaseB rt S σ0 m0 a B QSorted) ((sortCall B).ghosts A lf.S (A.envAt k g st.data) st2.data) st2 ∨
      AtStop st2) st1 := by
  have hS : fsz ≤ S := by omega
  have hσ := leafOk_call_sigma (c := sortCall B) rfl hok
  have hws := leafOk_call_ws (c := sortCall B) rfl hok
  have hm := hl.1
  have hrdi : reg st1.data .rdi = g 33 :=
    hm.regs .rdi _ (leafOk_call_arg hok (r := .rdi) (v := .var 33) (by simp [sortCall]))
  have hrsi : reg st1.data .rsi = g 32 :=
    hm.regs .rsi _ (leafOk_call_arg hok (r := .rsi) (v := .var 32) (by simp [sortCall]))
  have h0 : A.rs[0]? = some (17, fsz + 72) := by rw [hrsA, rsF_eq]; rfl
  have hrsp1 := call_rsp hA h0 hm (leafOk_call_low hok).2.2.2
  have hlen7 : A.rs.length = 7 := by rw [hrsA]; rfl
  have hkeep : ∀ σ L, StateB rt σ0 m0 a σ L st1.data → RegOk σ0 S m0 A entryB g L →
      ∀ q, InBlk L q → st1.data.dmem.get? q = st.data.dmem.get? q := fun σ L hs1 hreg =>
    blk_kept h hS hA hreg hs1.2.2.1 hm (leafOk_call_within hok) (limOk_of (leafOk_call_low hok).1)
      (by unfold limOf; rw [hws]; rfl)
  -- the pairs at the call
  have hpairs : ∀ σ L, StateB rt σ0 m0 a σ L st1.data → RegOk σ0 S m0 A entryB g L → QSort lo hi σ L g st.data →
      ∃ L0 p ks cap, L = (g 1084, 16 * cap) :: L0 ∧ Blks L0 st1.data.dmem p ks ks.length ∧ lo ≤ (chunk ks).length ∧
        (chunk ks).length ≤ cap ∧ 16 * cap < 2 ^ 63 ∧ PairsAt st1.data.dmem (g 1084) (chunk ks) ∧
        g 1080 = BitVec.ofNat 64 cap ∧ (g 32).toNat = (chunk ks).length ∧ g 31 = BitVec.ofNat 64 (chunk ks).length ∧
        g 33 = g 1084 ∧ g 34 = BitVec.ofNat 64 ((chunk ks).length - 2) ∧ BlkG g p ks := fun σ L hs1 hreg hq => by
    obtain ⟨L0, p, ks, cap, hL, hblks, hlo, -, hc, h63, hpr, h1080, h31, h32, h33, h34, hbg⟩ := hq
    have hk := hkeep σ L hs1 hreg
    have hnwB : NoWrap (g 1084) (16 * cap) := (hs1.2.2.1.2 _ (hL ▸ List.mem_cons_self)).2.1.2.1
    unfold NoWrap at hnwB
    have hk0 : ∀ q, InBlk L0 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
      hk q (hL ▸ InBlk.cons hq _)
    refine ⟨L0, p, ks, cap, hL, ⟨(Scan.keep (i := 0) ⟨hblks.1, hblks.2.1, Nat.zero_le _,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩ hk0).1, hblks.2.1, hblks.2.2⟩, hlo, hc, h63,
      hpr.keep fun o ho => hk _ ?_, h1080, by rw [h32, h31, toNat_ofNat_lt (by omega)], h31, h33, h34, hbg⟩
    refine InL.byte ⟨_, hL ▸ List.mem_cons_self, Nat.le_refl _, ?_⟩ hpr.1 ho
    dsimp only
    omega
  obtain ⟨-, -, σa, La, hsa, hrega, hqa⟩ := hA.p
  refine call_stepB h hSr hA hrsA hlabA hok hl hstop rfl rfl rfl hrs hpos hborn hbd
    (Pc := fun σ m => ∃ xs, SortPre rt Sr σ PairAt 16 n0 xs m)
    (Qc := fun σ m m' => ∃ xs, SortPre rt Sr σ PairAt 16 n0 xs m ∧
      SortPost rt Sr σ PairAt 16 (List.Pairwise LexLe) xs m m')
    (fun σ m ⟨xs, hp⟩ => (hsort σ xs m hp).mono fun _ h => h.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, xs, hp, h3⟩) id)
    ?_ (G := fun _ p => InRange (g 1084) (16 * (g 32).toNat) p) ?_ ?_ ?_
  · -- the sort's precondition
    intro σ L hs1 hreg hq hpre hdf
    obtain ⟨L0, p, ks, cap, hL, -, hlo, hc, h63, hpr, -, hn, -, h33, -⟩ := hpairs σ L hs1 hreg hq
    have hmem : (g 1084, 16 * cap) ∈ L := hL ▸ List.mem_cons_self
    have hend := block_end hs1 hmem
    dsimp only at hend
    refine ⟨chunk ks, hpre, ?_, ?_, by omega, ?_, by omega, ?_, hdf, ?_⟩
    · rw [hrdi, h33]; exact hpr.elems
    · rw [hrsi]; exact hn
    · rw [hrdi, h33]; omega
    · rw [hrdi, h33]; exact slice_regions h hSr hrsp1 hs1.2.2.1 hpre hmem (by omega)
    · obtain ⟨hS0, -⟩ := stack_facts h
      have hfz : fsz = 2464 := rfl
      have h16 : (rspOf m0).toNat % 16 = 8 := h.2.1
      rw [hrsp1, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
      omega
  · -- the sort's return
    rintro σ L d2 hs1 hreg hq ⟨xs, hpre', hpost⟩
    obtain ⟨L0, p, ks, cap, hL, -, hlo, hc, h63, hpr, -, hn, -, h33, -⟩ := hpairs σ L hs1 hreg hq
    obtain ⟨σ', ys, hrt, hlive, hno, -, -, -, hdf2⟩ := hpost
    have hxl : xs.length = (g 32).toNat := by rw [← hpre'.2.2.1, hrsi]
    have hnwB : NoWrap (g 1084) (16 * cap) := (hs1.2.2.1.2 _ (hL ▸ List.mem_cons_self)).2.1.2.1
    unfold NoWrap at hnwB
    have e : ∀ p, InRange (reg st1.data .rdi) (16 * xs.length) p ↔ InRange (g 1084) (16 * (g 32).toNat) p := by
      rw [hrdi, h33, hxl]; exact fun _ => Iff.rfl
    refine ⟨σ', ?_, fun b hb => by rw [hlive]; exact hb, fun q hq => .inr ?_, fun q hq => hno q ((e q).mpr hq), hdf2⟩
    · have := hrt
      rwa [hrdi, h33, hxl] at this
    · have hq' : InRange (g 1084) (16 * (g 32).toNat) q := hq
      rw [inRange_iff (by omega)] at hq'
      exact ⟨_, hL ▸ List.mem_cons_self, hq'.1, by dsimp only; omega⟩
  · -- the slice is none of `A`'s regions
    intro σ r b n hr i hi hG
    exfalso
    have hG' : InRange (g 1084) (16 * (g 32).toNat) (b + BitVec.ofNat 64 i) := hG
    obtain ⟨L0, p, ks, cap, hL, -, hlo, hc, h63, hpr, -, hn, -, h33, -⟩ := hpairs σa La
      (StateB.leaf h hS hA hrega hsa hm (leafOk_call_within hok) (limOk_of (leafOk_call_low hok).1)) hrega hqa
    rcases Nat.lt_or_ge r 7 with h7 | h7
    · have hold := old_byte h hS hrega h7 hr i hi
      have hnwB : NoWrap (g 1084) (16 * cap) := (hsa.2.2.1.2 _ (hL ▸ List.mem_cons_self)).2.1.2.1
      unfold NoWrap at hnwB
      rw [inRange_iff (by omega)] at hG'
      exact not_src hold.1 hold.2 (blk_byte hsa.2.2.1 ⟨_, hL ▸ List.mem_cons_self, hG'.1, by dsimp only; omega⟩).1
    · rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get,
        List.getElem?_eq_none (by omega)] at hr
      cases hr
  · -- at `B`
    rintro st2 σ σ' L hs1 hreg hq ⟨xs, hpre', σ'', ys, hrt, -, -, hel, hperm, hsorted, -⟩ hs2
    obtain ⟨L0, p, ks, cap, hL, hblks, hlo, hc, h63, hpr, h1080, hn, h31, h33, h34, hbg⟩ := hpairs σ L hs1 hreg hq
    have hxl : xs.length = (g 32).toNat := by rw [← hpre'.2.2.1, hrsi]
    have hxs : xs = chunk ks := elems_eq (by have := hpre'.2.1; rwa [hrdi, h33] at this) hpr (by omega)
    subst hxs
    have hyl : ys.length = (chunk ks).length := hperm.length_eq
    have hB1 := hs1.2.2.1
    rw [hL] at hB1
    obtain ⟨hn0, ⟨-, hnwB, -⟩, -⟩ := hB1.2 _ List.mem_cons_self
    unfold NoWrap at hnwB
    dsimp only at hnwB
    -- the older blocks kept across the call
    have hk0 : ∀ q, InBlk L0 q → st2.data.dmem.get? q = st1.data.dmem.get? q := fun q hq => hrt.2.2.2.1 q fun hc' => by
      obtain ⟨hsq, hno, hmq⟩ := blk_byte hB1 (InBlk.cons hq _)
      rcases hc' with hc' | hc' | hc' | hc'
      · exact hno hc'
      · exact not_src (stack_entry h (scratch_byte h hSr hrsp1 hc').2).1 (stack_entry h (scratch_byte h hSr hrsp1 hc').2).2 hsq
      · have hc2 : InRange (g 1084) (16 * (chunk ks).length) q := by
          have := hc'; rwa [hrdi, h33] at this
        rw [inRange_iff (by omega)] at hc2
        exact not_head hB1 hq ⟨hc2.1, by dsimp only; omega⟩
      · rw [Option.isNone_iff_eq_none.mp hc'] at hmq
        cases hmq
    have gv : ∀ j, (sortCall B).ghosts A lf.S (A.envAt k g st.data) st2.data j =
        (sv [(32, .var 34)] j).eval (A.envAt k g st.data) := fun j => by
      show gC (sigmaOf A (sortCall B).B lf.S (exOf (sortCall B).res (sortCall B).resM)) (sortCall B).res
        (sortCall B).resM _ _ j = _
      rw [hσ]
      rfl
    have hel' := hel
    rw [hrdi, h33] at hel'
    have hlenB : (sortCall B).B.rs.length = 7 := by show B.rs.length = 7; rw [hrs]; rfl
    refine ⟨fun r b n h7 hb => (no_new hlenB h7 hb).elim,
      fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new hlenB h7 hb).elim,
      (fun _ hq => by rw [show (sortCall B).B.aliases = [] from hal] at hq; cases hq), (fun _ hq => by cases hq), L0, p, ks, cap, ys,
      by rw [gv]; exact hL,
      ⟨(Scan.keep (i := 0) ⟨hblks.1, hblks.2.1, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩ hk0).1,
        hblks.2.1, hblks.2.2⟩, by omega, h63, by omega, ?_, dedup_sorted hperm hsorted, by rw [gv]; exact h1080, ?_,
      ?_, hbg.keep (by rw [gv]; rfl) (by rw [gv]; rfl)⟩
    · rw [gv]
      exact ElemsAt.pairs hel' (show NoWrap (g 1084) (16 * ys.length) by unfold NoWrap; omega)
    · rw [gv, hyl]
      exact h31
    · rw [gv, hyl]
      exact h34

end

/-- The pairs sorted where the blocks' bytes are kept. -/
theorem QSorted.keep {σ : RtState} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d d' : MachineData}
    (hq : QSorted σ L g d) (hk : ∀ q, InBlk L q → d'.dmem.get? q = d.dmem.get? q) : QSorted σ L g d' := by
  obtain ⟨L0, p, ks, cap, ys, hL, hblks, hc, h63, h2, hpr, hd, h1080, h31, h32, hbg⟩ := hq
  have hnw := hpr.1
  unfold NoWrap at hnw
  refine ⟨L0, p, ks, cap, ys, hL, ⟨(Scan.keep (i := 0) ⟨hblks.1, hblks.2.1, Nat.zero_le _,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩ fun q hq => hk q (hL ▸ InBlk.cons hq _)).1, hblks.2.1, hblks.2.2⟩,
    hc, h63, h2, hpr.keep fun o ho => hk _ (InL.byte ⟨_, hL ▸ List.mem_cons_self, Nat.le_refl _, ?_⟩ hpr.1 ho), hd,
    h1080, h31, h32, hbg⟩
  dsimp only
  omega

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- After `ipnsort` (1777 to 1708): the jump back. -/
theorem e1777_1708 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1777 (BaseB rt S σ0 m0 a c1777 QSorted) g st)
    {lf : Leaf} (hok : leafOk c1777 (.edge c1708 7 (some []) (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1777.envAt k g st.data) k st') :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1708 (BaseB rt S σ0 m0 a c1708 QSorted)
      (gOf (sigmaOf c1777 c1708 lf.S) (c1777.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hrsA : c1777.rs = rsF ++ [] := (List.append_nil _).symm
  have hlabA : c1777.labels = labsF := rfl
  have hrs : c1708.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1708.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1708.rs.length - 7)).all c1708.born.contains = true := by decide
  have hbd : c1708.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [hm]; rfl)
  have hg : gOf (sigmaOf c1777 c1708 lf.S) (c1777.envAt k g st.data) = g := funext fun j => by rw [hσ]; rfl
  rw [hg]
  exact ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), hq.keep hk⟩

/-- **`insertion_sort_shift_left`'s call** (`c1707`): the pairs sorted, or a stop. -/
theorem step_c1707 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
    (hins : ProverAsm.Contract.Sort.InsertionUUSpec rt Sr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1707 (BaseB rt S σ0 m0 a c1707 Q1707) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1708
      (BaseB rt S σ0 m0 a c1708 QSorted) g st) ∨ AtStop st) st := by
  have hw := w1707_ok
  rw [w1707] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1707 ⟨?_, trivial⟩ ⟨fun st' hl => ?_, trivial⟩
  · rfl
  refine (e_sort (lo := 2) (hi := 21) (l := ProverAsm.Contract.Sort.insertionUULabel) (A := c1707) (B := c1708) h hSr (Nat.le_refl _) (Nat.le_refl _) hins
      (List.append_nil _).symm rfl (List.append_nil _).symm (by decide) (by decide) (List.append_nil _).symm rfl hA
      h1 hl ?_).mono fun _ h => h.imp (fun h => ⟨_, h⟩) id
  rfl

/-- **`ipnsort`'s call** (`c1776`): the pairs sorted at 1777, or a stop. -/
theorem step_c1776 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
    (hipn : ProverAsm.Contract.Sort.IpnsortUUSpec rt Sr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1776 (BaseB rt S σ0 m0 a c1776 Q1776) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1777
      (BaseB rt S σ0 m0 a c1777 QSorted) g st) ∨ AtStop st) st := by
  have hw := w1776_ok
  rw [w1776] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1776 ⟨?_, trivial⟩ ⟨fun st' hl => ?_, trivial⟩
  · rfl
  refine (e_sort (lo := 21) (hi := 2 ^ 64) (l := ProverAsm.Contract.Sort.ipnsortUULabel) (A := c1776) (B := c1777) h hSr (Nat.le_refl _) (by decide) hipn
      (List.append_nil _).symm rfl (List.append_nil _).symm (by decide) (by decide) (List.append_nil _).symm rfl hA
      h1 hl ?_).mono fun _ h => h.imp (fun h => ⟨_, h⟩) id
  rfl

/-- **After `ipnsort`** (`c1777`): the pairs sorted at 1708. -/
theorem step_c1777 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1777 (BaseB rt S σ0 m0 a c1777 QSorted) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1708
      (BaseB rt S σ0 m0 a c1708 QSorted) g st) st := by
  have hw := w1777_ok
  rw [w1777] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1777 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e1777_1708 h hS hA h1 hl⟩, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
