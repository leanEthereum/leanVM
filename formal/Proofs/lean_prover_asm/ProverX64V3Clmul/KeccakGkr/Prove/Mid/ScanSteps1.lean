module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanSteps0B
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanWalks1

/-!
# `Witness::prove`'s scan of table `1` (`block_weights`): phase `a` (x86-64)

Table `1`'s phase `a` (`c457`, `c466`, `c489`) and its first weighted slot's block (`c491`), over the
walks of `ScanWalks1`, with `ScanKit`'s generic steps at `t = 1`. Table `1`'s slots are read bytes of
the output claim (region `9` read only), and table `0` is scanned (`Prior c 1`): its count (ghost
`67`) says whether the groups start at table `0`'s (`c616`) or table `1`'s (`c684`).

- `c457_step`: the slot's bounds check, then the inner loop at offset `0`;
- `c466_step`: the inner loop's six leaves (`c466_616`, `c466_702` out of the table, no weighted slot);
- `c489_step`: `malloc`'s failure, or the block (`c491`);
- `c491_step`: the first push, then the next slot in phase `b` (`c491_507`), or out of the table
  (`c491_616`, `c491_684`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.KeccakGkr (slotsUpto slotW)

public section

variable [Kraken.Labels] {c : Call}

/-- **`GrpDone` at table `1`'s start**, table `0` without a weighted slot: no group yet. -/
theorem grpDone_start1 {g : Nat → BitVec 64} {d : MachineData} (h0 : slotsM c 0 = [])
    (h102 : g 102 = 0) (h72 : g 72 = slotsBuf g 1) : GrpDone c 1 0 [] g d :=
  ⟨Nat.zero_le _, by rw [groupsM_eq]; simp [tblGroups, h0, grps_nil], groupsAt_nil, h102,
    Nat.zero_le _, by rw [h72]; simp⟩

omit [Kraken.Labels] in
/-- The first push's block, `[(69, 32)]`, as table `1`'s `Vec` of capacity `4` at `69`. -/
theorem tblBl1_four {g g' : Nat → BitVec 64} (h105 : g' 105 = g 69)
    (h106 : g' 106 = BitVec.ofNat 64 4) : tblBl g' 1 = [(g 69, 32)] := by
  show capBl (g' 105) (g' 106) 8 = _
  rw [h105, h106, capBl_of_ne (by decide)]
  rfl

/-- **Table `1` scanned with one weighted slot**, its `Vec` the first push's block. -/
theorem tblDone1_one {g g' : Nat → BitVec 64} {d : MachineData} {s : Nat}
    (h1 : slotsM c 1 = [s]) (hu : UsizesAt d.dmem (g 69) [s]) (h70 : g' 70 = 1)
    (h105 : g' 105 = g 69) (h106 : g' 106 = BitVec.ofNat 64 4) : TblDone c 1 g' d :=
  ⟨by rw [h1]; show UsizesAt _ (g' 105) _; rw [h105]; exact hu,
    by rw [h1]; show 1 ≤ (g' 106).toNat; rw [h106]; decide,
    by rw [h1]; exact h70⟩

omit [Kraken.Labels] in
/-- Table `0`'s blocks at ghosts that keep its buffer and capacity: the tables before table `1`. -/
theorem preBl1_congr {g g' : Nat → BitVec 64} (e3 : g' 103 = g 103) (e4 : g' 104 = g 104) :
    preBl g' 1 = preBl g 1 :=
  tblBl0_congr e3 e4

end

public section

variable [Host] {k : Nat} {c : Call}

/-- Where table `1`'s scan leaves: a stop, table `0`'s groups, table `1`'s groups, or the groups
built. -/
abbrev Exit1 (c : Call) (k : Nat) (st : MachineState) : Prop :=
  AtStop st ∨ ∃ g', At2 k c.m0 2008 (Out c) NoH c616 (P616 c) g' st (rtRel (RelC c)) ∨
    At2 k c.m0 2008 (Out c) NoH c684 (P684 c) g' st (rtRel (RelC c)) ∨ At2 k c.m0 2008 (Out c) NoH c702 (P702 c) g' st (rtRel (RelC c))

/-- Table `0` scanned: the test of its count (`67 & 67 = 0`). -/
theorem cnt0_eval {g : Nat → BitVec 64} {d : MachineData}
    (hd : TblDone c 0 g d) {env : Env} (hv : env.vars = g) {b : Bool}
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 67) (.var 67)) (.lit 0)).eval env = b) :
    b = decide ((slotsM c 0).length = 0) :=
  cnt_eq (t := 0) hd rfl hv hc

/-- **From `c457`**, phase `a`'s slot `s` of table `1`: the bound's panic, or the inner loop at
offset `0`. -/
theorem c457_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c457 (P457 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c466 (P466 c) g' st' (rtRel (RelC c)) ∧ g' 64 = g 64 ∧ g' 66 = 0) st := by
  have hP := hA.p
  obtain ⟨r0, wm1⟩ := w457_ok
  refine At2.walk hp hA w457s ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r0 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c457.envAt k g st.data
  have hb0 := region0 hA (A := c457) rfl
  have hs := hm.sameOutside_within hA.wf wm1
  have e64 : ∀ i < 64, gOf [(66, .lit 0)] env i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have eT : TblG (gOf [(66, .lit 0)] env) g := tblG_of (by decide)
  refine .done _ (.inr ⟨gOf [(66, .lit 0)] env, edge_stepX (B := c466) (σ := [(66, .lit 0)]) he hA
    hm hpc (writesWithin_of_edgeOkF e457_466) e457_466 e457_466_cov (by decide) rfl
    (fresh2_none (by decide)) (fun q hq ↦ ?_) rfl (fun q hq ↦ ?_) fun hk _ hdf ↦ ?_,
    gOf_off (by decide), rfl⟩)
  · simp only [c466, scanCut, List.mem_singleton] at hq
    subst hq
    refine reAlias_ok ?_
    refine Env.base_eq (n := 8) ?_
    show (c466.regions _)[8]? = _
    rw [Cut.regions_get]
    show some (gOf [(66, .lit 0)] env 76, 8) = _
    rw [gOf_off (by decide), show env.vars 76 = g 76 from rfl, g76_eq hA rfl rfl]
  · simp only [List.mem_singleton] at hq
    subst hq
    show (BitVec.ofNat 64 0).toNat < 1489
    decide
  · exact ⟨(hP.walk he (by decide) hb0 hk hs hdf).congr e64 eT (gOf_off (by decide))
      (gOf_off (by decide)), 0, by decide, rfl, fun z hz ↦ absurd hz (by omega)⟩

omit [Host] in
/-- The edge from phase `a`'s inner loop of table `1` to its next slot. -/
theorem σnext1_466 : σnext1 w466s.S1 = σslot := by
  obtain ⟨r14, rdx1, -⟩ := w466_regs
  simp only [σnext1, regOf, r14, rdx1, Option.getD_some]
  rfl

omit [Host] in
theorem σj_466 : σj w466s.S4 .rsi = σinner := by
  obtain ⟨-, -, -, -, rsi4⟩ := w466_regs
  simp only [σj, regOf, rsi4, Option.getD_some]
  rfl

/-- **Table `1` without a weighted slot, table `0` with some: table `0`'s groups** (`c466` to
`c616`). -/
theorem c466_616 (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c466 (P466 c) g st (rtRel (RelC c)))
    (hm : Match (c466.envAt k g st.data) w466s.S2 st'.data) (hpc : st'.pc = Host.addrOf (k + c616.i))
    (h1 : slotsM c 1 = []) (hn0 : (slotsM c 0).length ≠ 0) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c616 (P616 c) g' st' (rtRel (RelC c)) := by
  have hP := hA.p
  obtain ⟨-, -, -, -, -, wm2, -, -, -, -, -, -⟩ := w466_ok
  obtain ⟨-, -, r13_2, r14_2, -⟩ := w466_regs
  let env := c466.envAt k g st.data
  have hb0 := region0 hA (A := c466) rfl
  have hs := hm.sameOutside_within hA.wf wm2
  have hPA : PA c 1 g st'.data := hP.toPA.walk he (by decide) hb0 (hm.kept_ro hA.wf) hs hm.df
  have hσ : σ616b w466s.S2 = [(70, .lit 0), (71, .var 67), (72, .var 103), (100, .lit 0),
      (101, .lit 8), (102, .lit 0), (105, .lit 8), (106, .lit 0)] := by
    simp [σ616b, regOf, r13_2, r14_2]
  have hok := e466_616
  have hcv := e466_616_cov
  rw [hσ] at hok hcv
  set g' := gOf [(70, .lit 0), (71, .var 67), (72, .var 103), (100, .lit 0), (101, .lit 8),
    (102, .lit 0), (105, .lit 8), (106, .lit 0)] env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have e3 : g' 103 = g 103 := gOf_off (by decide)
  have e4 : g' 104 = g 104 := gOf_off (by decide)
  have e7 : g' 67 = g 67 := gOf_off (by decide)
  have hd0 : TblDone c 0 g st'.data := hPA.prior 0 (by decide)
  have hgr : grpsBl g' = tblBl g 0 := by
    show tblBl g' 0 ++ capBl (g' 105) (g' 106) 8 ++ capBl (g' 101) (g' 100) 24 = _
    rw [tblBl0_congr e3 e4, show g' 106 = 0 from rfl, show g' 100 = 0 from rfl, capBl_zero,
      capBl_zero]
    simp
  have hX : P616 c g' st'.data :=
    ⟨by rw [hgr]; exact (hPA.sk : ScanK c (tblBl g 0) g st'.data).congr e64,
      prior_two (hd0.congr' (show g' 103 = g 103 from e3) (show g' 104 = g 104 from e4)
        (show g' 67 = g 67 from e7)) (tblDone_empty h1 rfl), 0, [],
      grpDone_start rfl (show g' 72 = slotsBuf g' 0 by rw [show g' 72 = g 103 from rfl]; exact e3.symm),
      Nat.pos_of_ne_zero hn0,
      by rw [show g' 71 = g 67 from rfl, Nat.sub_zero]; exact hd0.cnt⟩
  exact ⟨g', edge_stepX (B := c616) he hA hm hpc (writesWithin_of_edgeOkF hok) hok hcv
    (by decide) rfl (fresh2_none (by decide)) (fun q hq ↦ by cases hq) rfl
    (fun q hq ↦ by cases hq) fun _ _ _ ↦ hX⟩

/-- **Both tables without a weighted slot, to the groups built** (`c466` to `c702`). -/
theorem c466_702 (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c466 (P466 c) g st (rtRel (RelC c)))
    (hm : Match (c466.envAt k g st.data) w466s.S3 st'.data) (hpc : st'.pc = Host.addrOf (k + c702.i))
    (h0 : slotsM c 0 = []) (h1 : slotsM c 1 = []) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c702 (P702 c) g' st' (rtRel (RelC c)) := by
  have hP := hA.p
  obtain ⟨-, -, -, -, -, -, wm3, -, -, -, -, -⟩ := w466_ok
  let env := c466.envAt k g st.data
  have hb0 := region0 hA (A := c466) rfl
  have hs := hm.sameOutside_within hA.wf wm3
  have hPA : PA c 1 g st'.data := hP.toPA.walk he (by decide) hb0 (hm.kept_ro hA.wf) hs hm.df
  set g' := gOf σ702b env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have e3 : g' 103 = g 103 := gOf_off (by decide)
  have e4 : g' 104 = g 104 := gOf_off (by decide)
  have e7 : g' 67 = g 67 := gOf_off (by decide)
  have hgr : grpsBl g' = tblBl g 0 := by
    show tblBl g' 0 ++ capBl (g' 105) (g' 106) 8 ++ capBl (g' 101) (g' 100) 24 = _
    rw [tblBl0_congr e3 e4, show g' 106 = 0 from rfl, show g' 100 = 0 from rfl, capBl_zero,
      capBl_zero]
    simp
  have hg := groupsM_nil h0 h1
  have hk : ScanK c (grpsBl g') g' st'.data := by
    rw [hgr]; exact (hPA.sk : ScanK c (tblBl g 0) g st'.data).congr e64
  have hd0 : TblDone c 0 g' st'.data := (hPA.prior 0 (by decide)).congr'
    (show g' 103 = g 103 from e3) (show g' 104 = g 104 from e4) (show g' 67 = g 67 from e7)
  -- `P702` directly: table `1`'s count (ghost `70`) is not set on this edge
  exact ⟨g', edge_stepX (B := c702) (σ := σ702b) he hA hm hpc (writesWithin_of_edgeOkF e466_702)
    e466_702 e466_702_cov (by decide) rfl (fresh2_none (by decide)) (fun q hq ↦ by cases hq) rfl
    (fun q hq ↦ by cases hq) fun _ _ _ ↦
      ⟨hk.k, by rw [blk702_eq]; exact hk.run, hk.cw, hk.cwLen, hk.bw, hk.bwLen, he.bws,
        ⟨hd0.slots, hd0.le⟩, ⟨by rw [h1]; exact usizesAt_nil, by rw [h1]; exact Nat.zero_le _⟩,
        by rw [hg]; exact groupsAt_nil, by rw [hg]; rfl, by rw [hg]; exact Nat.zero_le _⟩⟩

/-- **From `c466`**, phase `a`'s inner loop of table `1`: the first weighted slot's `malloc`, the
next step, the next slot, or out of the table (no weighted slot): table `0`'s groups or the groups
built. -/
theorem c466_step (hp : Placed WitnessProve.code k) (he : Entry c) (hmal : MallocSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c466 (P466 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ Exit1 c k st' ∨
      (∃ g', At2 k c.m0 2008 (Out c) NoH c489 (P489 c) g' st' (rtRel (RelC c))) ∨
      (∃ g', At2 k c.m0 2008 (Out c) NoH c457 (P457 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g + 1) ∨
      (∃ g', At2 k c.m0 2008 (Out c) NoH c466 (P466 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g ∧
        tOf g' = tOf g + 1)) st := by
  have hP := hA.p
  obtain ⟨r0, rdi0, wl0, wm0, wm1, -, -, wm4, r5, rdi5, wl5, wm5⟩ := w466_ok
  have hv : (c466.envAt k g st.data).vars = g := rfl
  have hlast : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .add .W64 (.var 64) (.lit 1))
      (.bin .shr .W64 (.var 55) (.lit 6))).eval (c466.envAt k g st.data) = b →
      b = decide (sOf g + 1 = nSlots c 1) := fun h ↦ by
    rw [← h]; exact last_eval (t := 1) hP.sk (by decide) hP.lt hv
  have hd0 : TblDone c 0 g st.data := hP.prior 0 (by decide)
  refine At2.walk hp hA w466s ⟨rfl, trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the pair's first weight nonzero: `malloc(32)`
    exact (first_malloc (B := c489) he hmal (by decide) hA rfl rfl rfl rfl rfl rfl hm hpc wl0 wm0 r0
      rdi0 e466_489a e466_489a_cov (PAi.weighted he (by decide) hA rfl (o := 0) (by decide)
        (not_eval_true hc.1))).mono fun _ h ↦ .inr (.inl h)
  · -- the next slot
    obtain ⟨g', hB, hs⟩ := slot_next (B := c457) he (t := 1) (by decide) hA rfl rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (.inr ⟨rfl, by decide, by decide⟩) hm hpc wm1
      (by rw [← σnext1_466]; exact e466_457) (by rw [← σnext1_466]; exact e466_457_cov) hc.1
      (not_eval_false hc.2.2.2.1) hc.2.2.1 hc.2.1
    exact .done _ (.inr (.inr (.inl ⟨g', hB, hs⟩)))
  · -- table `1` done, empty, table `0` not: table `0`'s groups
    have hl : sOf g + 1 = nSlots c 1 := of_decide_eq_true (hlast (not_eval_false hc.2.1)).symm
    have hn0 := of_decide_eq_false (cnt0_eval hd0 hv (not_eval_true hc.1)).symm
    have hw := PAi.zero he (by decide) hA rfl (not_eval_false hc.2.2.2.2.1) hc.2.2.2.1 hc.2.2.1
    obtain ⟨g', h⟩ := c466_616 he hA hm hpc (slotsM_nil hP.none hw hl) hn0
    exact .done _ (.inl (.inr ⟨g', .inl h⟩))
  · -- both tables empty: the groups built
    have hl : sOf g + 1 = nSlots c 1 := of_decide_eq_true (hlast (not_eval_false hc.2.1)).symm
    have h0 := List.eq_nil_of_length_eq_zero (of_decide_eq_true (cnt0_eval hd0 hv (not_eval_false hc.1)).symm)
    have hw := PAi.zero he (by decide) hA rfl (not_eval_false hc.2.2.2.2.1) hc.2.2.2.1 hc.2.2.1
    obtain ⟨g', h⟩ := c466_702 he hA hm hpc h0 (slotsM_nil hP.none hw hl)
    exact .done _ (.inl (.inr ⟨g', .inr (.inr h)⟩))
  · -- the next step of the inner loop
    obtain ⟨g', hB, h1, h2⟩ := inner_next he (t := 1) (by decide) hA rfl rfl rfl hm hpc wm4
      (by rw [← σj_466]; exact e466_466) (by rw [← σj_466]; exact e466_466_cov)
      (not_eval_false hc.2.2.1) hc.2.1 hc.1
    exact .done _ (.inr (.inr (.inr ⟨g', hB, h1, h2⟩)))
  · -- the pair's second weight nonzero: `malloc(32)`
    exact (first_malloc (B := c489) he hmal (by decide) hA rfl rfl rfl rfl rfl rfl hm hpc wl5 wm5 r5
      rdi5 e466_489b e466_489b_cov (PAi.weighted he (by decide) hA rfl (o := 1) (by decide)
        hc.1)).mono fun _ h ↦ .inr (.inl h)

/-- **From `c489`**: a null block stops (`handle_error`); otherwise the block (`c491`). -/
theorem c489_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c489 (P489 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c491 (P491 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g) st := by
  obtain ⟨r0, wm1⟩ := w489_ok
  refine At2.walk hp hA w489s ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r0 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (first_block (B := c491) he (t := 1) (by decide) hA rfl
        rfl rfl rfl rfl rfl rfl rfl hm hpc wm1 e489_491 e489_491_cov hc.1)), trivial⟩

/-- **Table `1` done with one slot, table `0` without a weighted slot: table `1`'s groups**
(`c491` to `c684`). -/
theorem c491_684 (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c491 (P491 c) g st (rtRel (RelC c)))
    (hm : Match (c491.envAt k g st.data) w491s.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + c684.i))
    (hl : sOf g + 1 = nSlots c 1) (h0 : slotsM c 0 = []) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c684 (P684 c) g' st' (rtRel (RelC c)) := by
  have hP := hA.p
  obtain ⟨w0, -, -⟩ := w491_ok
  obtain ⟨f0, -, -⟩ := w491_push
  let env := c491.envAt k g st.data
  have h9 : env.regions[9]? = some (g 69, 32) := regions9 rfl
  have hb9 : env.base 9 = g 69 := Env.base_eq h9
  obtain ⟨hsk1, hpr, hu⟩ := push_first he (t := 1) (by decide) hA rfl hm w0 f0
  have h1 := slotsM_one hP.none hP.w hl
  set g' := gOf σ684a env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have e3 : g' 103 = g 103 := gOf_off (by decide)
  have e4 : g' 104 = g 104 := gOf_off (by decide)
  have e7 : g' 67 = g 67 := gOf_off (by decide)
  have h105 : g' 105 = g 69 := ptr9_eval hb9
  have h72 : g' 72 = g 69 := ptr9_eval hb9
  have h106 : g' 106 = BitVec.ofNat 64 4 := rfl
  have hgr : grpsBl g' = preBl g 1 ++ [(g 69, 32)] := by
    show tblBl g' 0 ++ tblBl g' 1 ++ capBl (g' 101) (g' 100) 24 = tblBl g 0 ++ [(g 69, 32)]
    rw [tblBl0_congr e3 e4, tblBl1_four h105 h106, show g' 100 = 0 from rfl, capBl_zero,
      List.append_nil]
  have hX : P684 c g' st'.data :=
    ⟨by rw [hgr]; exact hsk1.congr e64,
      prior_two ((hpr 0 (by decide)).congr' (show g' 103 = g 103 from e3)
        (show g' 104 = g 104 from e4) (show g' 67 = g 67 from e7)) (tblDone1_one h1 hu rfl h105 h106),
      0, [], grpDone_start1 h0 rfl (by rw [h72]; exact h105.symm), by rw [h1]; exact Nat.one_pos,
      by rw [h1]; rfl⟩
  exact ⟨g', edge_stepD (B := c684) he hA (r := 9) (n := 32) h9 rfl hm hpc e491_684 e491_684_cov
    (by decide) rfl (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (bnds := []) rfl
    (fun _ h ↦ by cases h) (c319_out hA) hX⟩

/-- **Table `1` done with one slot, table `0` with some: table `0`'s groups** (`c491` to `c616`). -/
theorem c491_616 (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c491 (P491 c) g st (rtRel (RelC c)))
    (hm : Match (c491.envAt k g st.data) w491s.S1 st'.data) (hpc : st'.pc = Host.addrOf (k + c616.i))
    (hl : sOf g + 1 = nSlots c 1) (hn0 : (slotsM c 0).length ≠ 0) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c616 (P616 c) g' st' (rtRel (RelC c)) := by
  have hP := hA.p
  obtain ⟨-, w1, -⟩ := w491_ok
  obtain ⟨-, f1, -⟩ := w491_push
  obtain ⟨r13, r14, -, -⟩ := w491_regs
  let env := c491.envAt k g st.data
  have h9 : env.regions[9]? = some (g 69, 32) := regions9 rfl
  have hb9 : env.base 9 = g 69 := Env.base_eq h9
  obtain ⟨hsk1, hpr, hu⟩ := push_first he (t := 1) (by decide) hA rfl hm w1 f1
  have h1 := slotsM_one hP.none hP.w hl
  have hσ : σ616c w491s.S1 = [(70, .lit 1), (71, .var 67), (72, .var 103), (100, .lit 0),
      (101, .lit 8), (102, .lit 0), (105, .ptr 9 0), (106, .lit 4)] := by
    simp [σ616c, regOf, r13, r14]
  have hok := e491_616
  have hcv := e491_616_cov
  rw [hσ] at hok hcv
  set g' := gOf [(70, .lit 1), (71, .var 67), (72, .var 103), (100, .lit 0), (101, .lit 8),
    (102, .lit 0), (105, .ptr 9 0), (106, .lit 4)] env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have e3 : g' 103 = g 103 := gOf_off (by decide)
  have e4 : g' 104 = g 104 := gOf_off (by decide)
  have e7 : g' 67 = g 67 := gOf_off (by decide)
  have h105 : g' 105 = g 69 := ptr9_eval hb9
  have h106 : g' 106 = BitVec.ofNat 64 4 := rfl
  have hd0 : TblDone c 0 g st'.data := hpr 0 (by decide)
  have hgr : grpsBl g' = preBl g 1 ++ [(g 69, 32)] := by
    show tblBl g' 0 ++ tblBl g' 1 ++ capBl (g' 101) (g' 100) 24 = tblBl g 0 ++ [(g 69, 32)]
    rw [tblBl0_congr e3 e4, tblBl1_four h105 h106, show g' 100 = 0 from rfl, capBl_zero,
      List.append_nil]
  have hX : P616 c g' st'.data :=
    ⟨by rw [hgr]; exact hsk1.congr e64,
      prior_two (hd0.congr' (show g' 103 = g 103 from e3) (show g' 104 = g 104 from e4)
        (show g' 67 = g 67 from e7)) (tblDone1_one h1 hu rfl h105 h106), 0, [],
      grpDone_start rfl (show g' 72 = slotsBuf g' 0 by rw [show g' 72 = g 103 from rfl]; exact e3.symm),
      Nat.pos_of_ne_zero hn0,
      by rw [show g' 71 = g 67 from rfl, Nat.sub_zero]; exact hd0.cnt⟩
  exact ⟨g', edge_stepD (B := c616) he hA (r := 9) (n := 32) h9 rfl hm hpc hok hcv
    (by decide) rfl (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (bnds := []) rfl
    (fun _ h ↦ by cases h) (c319_out hA) hX⟩

/-- **Table `1`'s next slot, phase `b`** (`c491` to `c507`): the `Vec` the first push's block. -/
theorem c491_507 (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c491 (P491 c) g st (rtRel (RelC c)))
    (hm : Match (c491.envAt k g st.data) w491s.S2 st'.data) (hpc : st'.pc = Host.addrOf (k + c507.i))
    (hlt : sOf g + 1 < nSlots c 1) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c507 (P507 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g + 1 := by
  have hP := hA.p
  obtain ⟨-, -, w2⟩ := w491_ok
  obtain ⟨-, -, f2⟩ := w491_push
  obtain ⟨-, -, r12_2, rcx2⟩ := w491_regs
  let env := c491.envAt k g st.data
  have h9 : env.regions[9]? = some (g 69, 32) := regions9 rfl
  have hb9 : env.base 9 = g 69 := Env.base_eq h9
  have hv64 : env.vars 64 = BitVec.ofNat 64 (sOf g) := (toNat_ofNat_eq (g 64)).symm
  obtain ⟨hsk1, hpr, hu⟩ := push_first he (t := 1) (by decide) hA rfl hm w2 f2
  set g' := gOf (σslot0 w491s.S2 ++ ([(70, .lit 1), (105, .ptr 9 0), (106, .lit 4)] :
    List (Nat × Sym))) env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have e3 : g' 103 = g 103 := gOf_off (by decide)
  have e4 : g' 104 = g 104 := gOf_off (by decide)
  have e7 : g' 67 = g 67 := gOf_off (by decide)
  have h105 : g' 105 = g 69 := ptr9_eval hb9
  have h106 : g' 106 = BitVec.ofNat 64 4 := rfl
  have h64 : g' 64 = BitVec.ofNat 64 (sOf g + 1) := by
    show (regOf w491s.S2 .r12).eval env = _
    rw [regOf, r12_2, Option.getD_some]
    exact succ_eval hv64
  have hn : nSlots c 1 < 2 ^ 64 := by
    have := (hP.sk.len (t := 1) (by decide)).2; unfold nSlots; omega
  have hsO : sOf g' = sOf g + 1 := by rw [sOf, h64, toNat_ofNat_lt (by omega)]
  have h65 : g' 65 = wBuf g' 1 + BitVec.ofNat 64 (1536 * sOf g') := by
    show (slotSub (regOf w491s.S2 .rcx)).eval env = _
    rw [regOf, rcx2, Option.getD_some, slotRcxB_eval hv64, hsO, show wBuf g' 1 = g' 54 from rfl,
      e64 54 (by decide)]
    rfl
  have hsk : ScanK c (preBl g' 1 ++ tblBl g' 1) g' st'.data := by
    rw [preBl1_congr e3 e4, tblBl1_four h105 h106]
    exact hsk1.congr e64
  have hup : slotsUpto (wM c 1) (sOf g') = [sOf g] := by
    rw [hsO, slotsUpto_first hP.none hP.w]
  have h76 : g' 76 = gotAddr "realloc" := (gOf_off (by decide)).trans (g76_eq hA rfl rfl)
  have hfr : Fresh2 c.m0 st'.data (Out c) c507 g' 8 :=
    fresh_slot he (hA.kept.trans (hm.kept_ro hA.wf)) (regions_pre_of hA rfl rfl rfl e64) rfl
      (by decide) (by decide) (by decide) h76 (by decide) (.inr ⟨rfl, by decide, by decide⟩) h65
      (by rw [hsO]; exact hlt) hsk
  have hvb : VecB c 1 g' st'.data :=
    ⟨by rw [hup]; show UsizesAt _ (g' 105) _; rw [h105]; exact hu, by rw [hup]; rfl,
      by rw [hup]; exact Nat.one_pos, by rw [hup]; show 1 ≤ (g' 106).toNat; rw [h106]; decide,
      by show 4 ≤ (g' 106).toNat; rw [h106]; decide,
      by show (g' 106).toNat < _; rw [h106]; decide⟩
  exact ⟨g', edge_stepD (B := c507) he hA (r := 9) (n := 32) h9 rfl hm hpc e491_507 e491_507_cov
    (by decide) rfl (fun r hr ↦ hfr r (by omega))
    (reAlias_at (show c507.rs = rs0 ++ (76, 8) :: [(65, 1536)] from rfl) h76 rfl
      fun _ h ↦ by cases h) (bnds := []) rfl (fun _ h ↦ by cases h) (c319_out hA)
    ⟨hsk, prior_one ((hpr 0 (by decide)).congr' (show g' 103 = g 103 from e3)
      (show g' 104 = g 104 from e4) (show g' 67 = g 67 from e7)), by rw [hsO]; exact hlt, h65,
      hvb⟩, hsO⟩

/-- **From table `1`'s first weighted slot's block** (`c491`): its push, then table `1`'s next slot
in phase `b` (`c507`), or out of the table: table `0`'s groups (`c616`) or table `1`'s (`c684`,
table `0` without a weighted slot). -/
theorem c491_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c491 (P491 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ Exit1 c k st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c507 (P507 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g + 1) st := by
  have hP := hA.p
  have hv : (c491.envAt k g st.data).vars = g := rfl
  have hlast : ∀ {b : Bool}, (SBool.cmp .ult .W64 (.bin .add .W64 (.var 64) (.lit 1))
      (.bin .shr .W64 (.var 55) (.lit 6))).eval (c491.envAt k g st.data) = b →
      b = decide (sOf g + 1 < nSlots c 1) :=
    fun h ↦ by rw [← h]; exact ultLast_eval (t := 1) hP.sk (by decide) hP.lt hv
  have hd0 : TblDone c 0 g st.data := hP.prior 0 (by decide)
  have hl : ∀ {b}, (SBool.not (.cmp .ult .W64 (.bin .add .W64 (.var 64) (.lit 1))
      (.bin .shr .W64 (.var 55) (.lit 6)))).eval (c491.envAt k g st.data) = b → b = true →
      sOf g + 1 = nSlots c 1 := fun h hb ↦ by
    subst hb
    have := hlast (not_eval_true h)
    have := hP.lt
    simp only [Bool.false_eq, decide_eq_false_iff_not] at *
    omega
  refine At2.walk hp hA w491s ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · obtain ⟨g', h⟩ := c491_684 he hA hm hpc (hl hc.2.1 rfl)
      (List.eq_nil_of_length_eq_zero (of_decide_eq_true (cnt0_eval hd0 hv hc.1).symm))
    exact .done _ (.inl (.inr ⟨g', .inr (.inl h)⟩))
  · obtain ⟨g', h⟩ := c491_616 he hA hm hpc (hl hc.2.1 rfl) (of_decide_eq_false (cnt0_eval hd0 hv hc.1).symm)
    exact .done _ (.inl (.inr ⟨g', .inl h⟩))
  · exact .done _ (.inr (c491_507 he hA hm hpc
      (of_decide_eq_true (hlast (not_eval_false hc.1)).symm)))

end

end ProverX64V3Clmul.KeccakGkr.Prove
