module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanKit
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanWalks0

/-!
# `Witness::prove`'s scan of table `0` (`committed_weights`): the steps (x86-64)

From `slot_weights`' return (`c267`) through table `0`'s scan: each cut's step over the walks of
`ScanWalks0`, with `ScanKit`'s lemmas.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

public section

variable [Host] {k : Nat} {c : Call}

/-- Where table `0`'s scan leaves: a stop, table `1`'s first slot, table `0`'s groups, or the
groups built. -/
def Exit0 (c : Call) (k : Nat) (st : MachineState) : Prop :=
  AtStop st ∨ ∃ g', At2 k c.m0 2008 (Out c) NoH c457 (P457 c) g' st ∨
    At2 k c.m0 2008 (Out c) NoH c616 (P616 c) g' st ∨ At2 k c.m0 2008 (Out c) NoH c702 (P702 c) g' st

/-- **From `c289`**, phase `a`'s slot `s`: the bound's panic, or the inner loop at offset `0`. -/
theorem c289_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c289 (P289 c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c298 (P298 c) g' st' ∧ g' 64 = g 64 ∧ g' 66 = 0) st := by
  have hP := hA.p
  obtain ⟨r0, wm1⟩ := w289_ok
  refine At2.walk hp hA w289s ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r0 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c289.envAt k g st.data
  have hb0 := region0 hA (A := c289) rfl
  have hs := hm.sameOutside_within hA.wf wm1
  have e64 : ∀ i < 64, gOf [(66, .lit 0)] env i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have eT : TblG (gOf [(66, .lit 0)] env) g := tblG_of (by decide)
  refine .done _ (.inr ⟨gOf [(66, .lit 0)] env, edge_stepX (B := c298) (σ := [(66, .lit 0)]) he hA
    hm hpc (writesWithin_of_edgeOkF e289_298) e289_298 e289_298_cov (by decide) rfl
    (fresh2_none (by decide)) (fun q hq ↦ ?_) rfl (fun q hq ↦ ?_) fun hk _ hdf ↦ ?_,
    gOf_off (by decide), rfl⟩)
  · simp only [c298, scanCut, List.mem_singleton] at hq
    subst hq
    refine reAlias_ok ?_
    refine Env.base_eq (n := 8) ?_
    show (c298.regions _)[8]? = _
    rw [Cut.regions_get]
    show some (gOf [(66, .lit 0)] env 76, 8) = _
    rw [gOf_off (by decide), show env.vars 76 = g 76 from rfl, g76_eq hA rfl rfl]
  · simp only [List.mem_singleton] at hq
    subst hq
    show (gOf [(66, .lit 0)] env 66).toNat < 1489
    show (BitVec.ofNat 64 0).toNat < 1489
    decide
  · exact ⟨(hP.walk he (by decide) hb0 hk hs hdf).congr e64 eT (gOf_off (by decide))
      (gOf_off (by decide)), 0, by decide, rfl, fun z hz ↦ absurd hz (by omega)⟩

omit [Host] in
/-- The edge from phase `a`'s inner loop to the next slot. -/
theorem σnext_298 : σnext w298s.S1 .rdx = σslot := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, r12, rdx1, -, -⟩ := w298_ok
  simp only [σnext, regOf, r12, rdx1, Option.getD_some]
  rfl

omit [Host] in
theorem σj_298 : σj w298s.S4 .rsi = σinner := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, rsi4, -⟩ := w298_ok
  simp only [σj, regOf, rsi4, Option.getD_some]
  rfl

/-- **Table `0` without a weighted slot, into table `1`'s first slot** (`c298` to `c457`). -/
theorem c298_457 (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c298 (P298 c) g st)
    (hm : Match (c298.envAt k g st.data) w298s.S2 st'.data) (hpc : st'.pc = Host.addrOf (k + c457.i))
    (h0 : slotsM c 0 = []) (hne : nSlots c 1 ≠ 0) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c457 (P457 c) g' st' := by
  have hP := hA.p
  obtain ⟨-, -, -, -, -, wm2, -, -, -, -, -, -, -, -, -, rdx2⟩ := w298_ok
  let env := c298.envAt k g st.data
  have hb0 := region0 hA (A := c298) rfl
  have hs := hm.sameOutside_within hA.wf wm2
  have hk1 := hm.kept_ro hA.wf
  let σ := σ457b w298s.S2 (.lit 0) (.lit 8) (.lit 0)
  set g' := gOf σ env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have h64 : g' 64 = 0 := rfl
  have h65 : g' 65 = g 54 := by
    show (slotSub (regOf w298s.S2 .rdx)).eval env = _
    rw [regOf, rdx2, Option.getD_some, slotSub_add40]
    rfl
  have h67 : g' 67 = 0 := rfl
  have h104 : g' 104 = 0 := rfl
  have h76 : g' 76 = gotAddr "realloc" := (gOf_off (by decide)).trans (g76_eq hA rfl rfl)
  have hsk0 : ScanK c [] g st'.data :=
    hP.sk.write he hk1 hs (fun _ ↦ limMu_stack he hb0) (agree_muWalk he hb0 hs)
      (hm.df.trans hP.sk.k.df)
  have hpre : preBl g' 1 = [] := by show capBl (g' 103) (g' 104) 8 = []; rw [h104, capBl_zero]
  have hsk : ScanK c (preBl g' 1) g' st'.data := by rw [hpre]; exact hsk0.congr e64
  have hsO : sOf g' = 0 := by rw [sOf, h64]; rfl
  have hbase : g' 65 = wBuf g' 1 + BitVec.ofNat 64 (1536 * sOf g') := by
    rw [hsO, h65, show wBuf g' 1 = g' 54 from rfl, e64 54 (by decide)]
    simp
  have hlt : sOf g' < nSlots c 1 := by omega
  have hfr : Fresh2 c.m0 st'.data (Out c) c457 g' 8 :=
    fresh_slot he (hA.kept.trans hk1) (regions_pre_of hA rfl rfl rfl e64) rfl (by decide)
      (by decide) (by decide) h76 (by decide) (.inr ⟨rfl, by decide, by decide⟩) hbase hlt hsk
  exact ⟨g', edge_stepX (B := c457) (σ := σ) he hA hm hpc (writesWithin_of_edgeOkF e298_457)
    e298_457 e298_457_cov (by decide) rfl (fun r hr ↦ hfr r (by omega))
    (reAlias_at (show c457.rs = rs0 ++ (76, 8) :: [(65, 1536)] from rfl) h76 rfl
      fun _ h ↦ by cases h) rfl (fun q hq ↦ by cases hq)
    fun _ _ _ ↦ ⟨hsk, prior_one (tblDone_empty h0 h67), hlt, hbase, by rw [hsO]; rfl⟩⟩

/-- **Both tables without a weighted slot, to the groups built** (`c298` to `c702`). -/
theorem c298_702 (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c298 (P298 c) g st)
    (hm : Match (c298.envAt k g st.data) w298s.S3 st'.data) (hpc : st'.pc = Host.addrOf (k + c702.i))
    (h0 : slotsM c 0 = []) (h1 : slotsM c 1 = []) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH c702 (P702 c) g' st' := by
  have hP := hA.p
  obtain ⟨-, -, -, -, -, -, wm3, -, -, -, -, -, -, -, -, -⟩ := w298_ok
  let env := c298.envAt k g st.data
  have hb0 := region0 hA (A := c298) rfl
  have hs := hm.sameOutside_within hA.wf wm3
  have hk1 := hm.kept_ro hA.wf
  set g' := gOf σ702a env
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have hsk : ScanK c [] g' st'.data :=
    (hP.sk.write he hk1 hs (fun _ ↦ limMu_stack he hb0) (agree_muWalk he hb0 hs)
      (hm.df.trans hP.sk.k.df)).congr e64
  exact ⟨g', edge_stepX (B := c702) (σ := σ702a) he hA hm hpc (writesWithin_of_edgeOkF e298_702)
    e298_702 e298_702_cov (by decide) rfl (fresh2_none (by decide)) (fun q hq ↦ by cases hq) rfl
    (fun q hq ↦ by cases hq) fun _ _ _ ↦ P702.of_empty hsk h0 h1 rfl rfl rfl rfl⟩

/-- **From `c298`**, phase `a`'s inner loop of table `0`: the first weighted slot's `malloc`, the
next step, the next slot, or out of the table (no weighted slot): table `1`'s first slot or the
groups built. -/
theorem c298_step (hp : Placed WitnessProve.code k) (he : Entry c) (hmal : MallocSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c298 (P298 c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ Exit0 c k st' ∨
      (∃ g', At2 k c.m0 2008 (Out c) NoH c317 (P317 c) g' st') ∨
      (∃ g', At2 k c.m0 2008 (Out c) NoH c289 (P289 c) g' st' ∧ sOf g' = sOf g + 1) ∨
      (∃ g', At2 k c.m0 2008 (Out c) NoH c298 (P298 c) g' st' ∧ sOf g' = sOf g ∧
        tOf g' = tOf g + 1)) st := by
  have hP := hA.p
  obtain ⟨r0, rdi0, wl0, wm0, -, -, -, wm4, r5, rdi5, wl5, wm5, -, -, -, -⟩ := w298_ok
  have hv : (c298.envAt k g st.data).vars = g := rfl
  have hlast : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .add .W64 (.var 64) (.lit 1))
      (.bin .shr .W64 (.var 62) (.lit 6))).eval (c298.envAt k g st.data) = b →
      b = decide (sOf g + 1 = nSlots c 0) := fun h ↦ by
    rw [← h]; exact last_eval (t := 0) hP.sk (by decide) hP.lt hv
  have hemp : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .shr .W64 (.var 55) (.lit 6))
      (.lit 0)).eval (c298.envAt k g st.data) = b → b = decide (nSlots c 1 = 0) := fun h ↦ by
    rw [← h]; exact empty_eval (t := 1) hP.sk (by decide) hv
  refine At2.walk hp hA w298s ⟨rfl, trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the pair's first weight nonzero: `malloc(32)`
    exact (first_malloc (B := c317) he hmal (by decide) hA rfl rfl rfl rfl rfl rfl hm hpc wl0 wm0 r0 rdi0
      e298_317a e298_317a_cov (PAi.weighted he (by decide) hA rfl (o := 0) (by decide)
        (not_eval_true hc.1))).mono fun _ h ↦ .inr (.inl h)
  · -- the next slot
    obtain ⟨g', hB, hs⟩ := slot_next (B := c289) he (t := 0) (by decide) hA rfl rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (.inl ⟨rfl, by decide⟩) hm hpc w298_ok.2.2.2.2.1
      (by rw [← σnext_298]; exact e298_289) (by rw [← σnext_298]; exact e298_289_cov) hc.1
      (not_eval_false hc.2.2.2.1) hc.2.2.1 hc.2.1
    exact .done _ (.inr (.inr (.inl ⟨g', hB, hs⟩)))
  · -- table `0` done, empty; table `1`'s first slot
    have hl : sOf g + 1 = nSlots c 0 := of_decide_eq_true (hlast (not_eval_false hc.2.1)).symm
    have he1 : nSlots c 1 ≠ 0 := of_decide_eq_false (hemp (not_eval_true hc.1)).symm
    have hw := PAi.zero he (by decide) hA rfl (not_eval_false hc.2.2.2.2.1) hc.2.2.2.1 hc.2.2.1
    obtain ⟨g', h⟩ := c298_457 he hA hm hpc (slotsM_nil hP.none hw hl) he1
    exact .done _ (.inl (.inr ⟨g', .inl h⟩))
  · -- both tables empty: the groups built
    have hl : sOf g + 1 = nSlots c 0 := of_decide_eq_true (hlast (not_eval_false hc.2.1)).symm
    have he1 : nSlots c 1 = 0 := of_decide_eq_true (hemp (not_eval_false hc.1)).symm
    have hw := PAi.zero he (by decide) hA rfl (not_eval_false hc.2.2.2.2.1) hc.2.2.2.1 hc.2.2.1
    obtain ⟨g', h⟩ := c298_702 he hA hm hpc (slotsM_nil hP.none hw hl) (slotsM_nil0 he1)
    exact .done _ (.inl (.inr ⟨g', .inr (.inr h)⟩))
  · -- the next step of the inner loop
    obtain ⟨g', hB, h1, h2⟩ := inner_next he (t := 0) (by decide) hA rfl rfl rfl hm hpc wm4
      (by rw [← σj_298]; exact e298_298) (by rw [← σj_298]; exact e298_298_cov)
      (not_eval_false hc.2.2.1) hc.2.1 hc.1
    exact .done _ (.inr (.inr (.inr ⟨g', hB, h1, h2⟩)))
  · -- the pair's second weight nonzero: `malloc(32)`
    exact (first_malloc (B := c317) he hmal (by decide) hA rfl rfl rfl rfl rfl rfl hm hpc wl5 wm5 r5 rdi5
      e298_317b e298_317b_cov (PAi.weighted he (by decide) hA rfl (o := 1) (by decide)
        hc.1)).mono fun _ h ↦ .inr (.inl h)

/-- **From `c317`**: a null block stops (`handle_error`); otherwise the block (`c319`). -/
theorem c317_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c317 (P317 c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c319 (P319 c) g' st' ∧ sOf g' = sOf g) st := by
  obtain ⟨r0, wm1⟩ := w317_ok
  refine At2.walk hp hA w317s ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r0 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (first_block (B := c319) he (t := 0) (by decide) hA rfl
        rfl rfl rfl rfl rfl rfl rfl hm hpc wm1 e317_319 e317_319_cov hc.1)), trivial⟩

/-- The facts after the first slot's push (`c319`'s leaves): `ScanK` with the block, the slot at
its start. -/
theorem push_first (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c319 (P319 c) g st) {S : SState}
    (hm : Match (c319.envAt k g st.data) S st'.data)
    (hW : writesWithin S (limMu ++ [(9, 0, 32)]) = true)
    (hw : ∀ t < 8, findWrite 9 (0 + t) S.mem = some (.var 64, t)) :
    ScanK c [(g 69, 32)] g st'.data ∧ UsizesAt st'.data.dmem (g 69) [sOf g] := by
  have hP := hA.p
  let env := c319.envAt k g st.data
  have hb0 := region0 hA (A := c319) rfl
  have hs := hm.sameOutside_within hA.wf hW
  have hk1 := hm.kept_ro hA.wf
  have h9 : env.regions[9]? = some (g 69, 32) := regions9 rfl
  have hsk0 : ScanK c ([] ++ [(g 69, 32)]) g st.data := hP.sk
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hsk0.run
  have hnw : (g 69).toNat + 32 ≤ 2 ^ 64 :=
    hr.blockNw (ex_scanBl (g 69, 32) (by simp))
  have hW' : ∀ p, InLim env (limMu ++ [(9, 0, 32)]) p →
      InLim env limMu p ∨ ∃ x ∈ [(g 69, 32)], InRange x.1 x.2 p := fun p hp ↦ by
    rcases inLim_append.mp hp with h | h
    · exact .inl h
    · exact .inr ⟨_, List.mem_singleton_self _, inLim_region h9 le_rfl hnw h⟩
  refine ⟨hsk0.walkEx he hk1 hb0 hs hW' (hm.df.trans hP.sk.k.df),
    usizesAt_one ?_ (by omega)⟩
  have := leaf_usize hm h9 (off := 0) (by decide) hw
  simp only [show (BitVec.ofNat 64 0 : BitVec 64) = 0 from rfl, add_zero] at this
  exact this

end

end ProverX64V3Clmul.KeccakGkr.Prove
