module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanPushG

/-!
# `Witness::prove`'s groups: from a push on (x86-64)

From a group's push (`c605`, `c673`, `PGp`) the walk stores the entry and the groups' length, then
goes to the next group (`c616`, `c684`), to table `1`'s groups (`c684`) or to the groups built
(`c702`, `P702`). The target cut drops the entry's region (`8`), a byte of the groups' buffer, so
the step is `At2.nextFO` (`edge_stepO`).

- `edge_stepO`: a leaf from a push's cut to a cut over the entry's regions;
- `scan_congr`: the scans' facts with the groups' length and start changed;
- `push_next`, `push_switch`, `push_done`: the three kinds of leaf.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.KeccakGkr (grpSize grpSize_le grpSize_pos)

public section

variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d : MachineData}

/-- **The scans' facts with other ghosts**, the same below `64`, for the tables and the groups'
`Vec`. -/
theorem scan_congr (e1 : ∀ i < 64, g' i = g i)
    (e2 : ∀ i ∈ [67, 70, 100, 101, 103, 104, 105, 106], g' i = g i)
    (hk : ScanK c (grpsBl g) g d) (hp : Prior c 2 g d) :
    ScanK c (grpsBl g') g' d ∧ Prior c 2 g' d := by
  have hb : grpsBl g' = grpsBl g := by
    simp only [grpsBl, grpBl, tblBl_congr (fun i hi ↦ e2 i (by simp at hi ⊢; omega)),
      e2 100 (by simp), e2 101 (by simp)]
  exact ⟨by rw [hb]; exact hk.congr e1, hp.congr fun i hi ↦ e2 i (by simp at hi ⊢; omega)⟩

/-- `102 + 1`, the groups' length one more. -/
theorem inc102 {env : Env} {n : Nat} (h : env.vars 102 = BitVec.ofNat 64 n) :
    (Sym.bin .add .W64 (.var 102) (.lit 1)).eval env = BitVec.ofNat 64 (n + 1) := by
  show BinOp.apply .add .W64 (env.vars 102) (BitVec.ofNat 64 1) = _
  simp only [BinOp.apply, low_W64, ext_W64, h, ← BitVec.ofNat_add]

/-- `72 + 8 · 73`, the slots left after the group. -/
theorem next72 {env : Env} {b : BitVec 64} {j s : Nat}
    (h72 : env.vars 72 = b + BitVec.ofNat 64 (8 * j)) (h73 : (env.vars 73).toNat = s) :
    (Sym.bin .add .W64 (.var 72) (.bin .mul .W64 (.var 73) (.lit 8))).eval env =
      b + BitVec.ofNat 64 (8 * (j + s)) := by
  show BinOp.apply .add .W64 (env.vars 72)
    (BinOp.apply .mul .W64 (env.vars 73) (BitVec.ofNat 64 8)) = _
  have e73 : env.vars 73 = BitVec.ofNat 64 s := by rw [← h73, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [BinOp.apply, low_W64, ext_W64, h72, e73, ← BitVec.ofNat_mul, BitVec.add_assoc,
    ← BitVec.ofNat_add]
  congr 2
  ring

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **A leaf from a push's cut** (regions `rs0`, the entry `8`) to a cut over the entry's regions:
`At2.nextFO`, the entry's bytes (a block of the run) outer memory or unmapped at the entry. -/
theorem edge_stepO (he : Entry c) {A B : Cut2} {PA PB : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A PA g st (rtRel (RelC c))) (hArs : A.rs = rs0 ++ [(74, 24)])
    (hAd : A.dirty = [(0, 0, 2008), (3, 0, 288), (8, 0, 24)])
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    (hok : edgeOkF 18 σ A B 8 S (lim0 ++ [(8, 0, 24)]) = true)
    (hcv : ([(0, 0, 2008), (3, 0, 288)] ++ lim0).all (covered σ [] A B) = true)
    (h17 : ∀ q ∈ σ, q.1 ≠ 17) (hB0 : B.rs[0]? = some (17, 2016)) (hBlen : B.rs.length ≤ 8)
    (hBal : B.aliases = []) (hBbd : B.bounds = [alignFact 0 16])
    (h8 : ∀ i < 24, Out c (g 74 + BitVec.ofNat 64 i) ∨ Unm c.m0 (g 74 + BitVec.ofNat 64 i))
    (hP : PB (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 2008 (Out c) NoH B PB (gOf σ (A.envAt k g st.data)) st' (rtRel (RelC c)) := by
  let env := A.envAt k g st.data
  have hb8 : env.regions[8]? = some (g 74, 24) := by
    show (A.regions g)[8]? = _
    rw [Cut.regions_get, hArs]
    simp [rs0_eq]
  refine At2.nextFO (H' := NoH) hA hm hpc hok (fresh2_none hBlen)
    (fun q hq ↦ by rw [hBal] at hq; cases hq) (fun q hq ↦ ?_) (fun a ha ↦ ?_) hP
  · rw [hBbd, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (B.regions (gOf σ env))[0]? = _
    rw [Cut.regions_get, hB0]
    show some (gOf σ env 17, 2016) = _
    rw [gOf_keep h17]
    show some (g 17, 2016) = _
    rw [hA.fixed.base_eq]
  · rcases ha with ⟨q, hq, b, sz, hb, h1, h2⟩ | ha
    · by_cases hq8 : q = (8, 0, 24)
      · subst hq8
        rw [hb8] at hb
        cases hb
        obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange (n := 24) (by
          rw [ProverX64V3Clmul.Runtime.inRange_iff (hA.wf.noWrap 8 _ _ hb8)]
          exact ⟨by simpa using h1, h2⟩)
        exact .inr (.inr (h8 i hi))
      · have hq' : q ∈ [(0, 0, 2008), (3, 0, 288)] ++ lim0 := by
          rw [hAd] at hq
          simp only [lim0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
          tauto
        exact ((covered_cov (fun _ _ ↦ rfl) hcv (H := fun _ ↦ False) (H' := fun _ ↦ False)
          (fun _ h ↦ h) a (.inl ⟨q, hq', b, sz, hb, h1, h2⟩)).elim .inl False.elim)
    · exact ha.elim

end

/-! ## The push's leaves -/

public section

variable [Kraken.Labels] {c : Call}

/-- A ghost an edge sets. -/
theorem gOf_get {σ : List (Nat × Sym)} {env : Env} {j : Nat} {x : Sym} (h : σ.lookup j = some x) :
    gOf σ env j = x.eval env := by
  simp [gOf, sv, h]

omit [Kraken.Labels] in
theorem regOf_eq {S : SState} {r : Reg64} {x : Sym} (h : S.reg r = some x) : regOf S r = x := by
  simp [regOf, h]

/-- A condition `x & x == 0` on a ghost holding `a`. -/
theorem zcond {env : Env} {j a : Nat} (h : env.vars j = BitVec.ofNat 64 a) (ha : a < 2 ^ 64)
    {b : Bool} (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env = b) :
    b = decide (a = 0) := by
  rw [← hc]
  exact zero_cond h ha

/-- The ghosts of the scans' facts an edge that sets only `σ`'s, all at `71` or above but none of
the tables' or the groups' `Vec`'s, keeps. -/
theorem keep_of {σ : List (Nat × Sym)} {env : Env}
    (hσ : ∀ q ∈ σ, q.1 ∈ [71, 72, 102]) :
    (∀ i < 64, gOf σ env i = env.vars i) ∧
      ∀ i ∈ [67, 70, 100, 101, 103, 104, 105, 106], gOf σ env i = env.vars i := by
  refine ⟨fun i hi ↦ gOf_keep fun q hq h ↦ ?_, fun i hi ↦ gOf_keep fun q hq h ↦ ?_⟩
  · have := hσ q hq; simp at this; omega
  · have := hσ q hq; simp at this hi; omega

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **A push's leaf's groups**, the length `102 + 1` from `σ`, `72` set to the slots after the
group (`Function.update`): `push_mem`'s `GrpDone`. -/
theorem push_grp {t j : Nat} {gs : List (Nat × List Nat)} {g : Nat → BitVec 64} {d : MachineData}
    {σ : List (Nat × Sym)} {env : Env} (henv : env.vars = g)
    (hσ : ∀ q ∈ σ, q.1 ∈ [71, 72, 102])
    (h102σ : σ.lookup 102 = some (.bin .add .W64 (.var 102) (.lit 1)))
    (h102 : g 102 = BitVec.ofNat 64 gs.length)
    (hpush : ∀ g' : Nat → BitVec 64, (∀ i ∈ [100, 101, 103, 105], g' i = g i) →
        g' 102 = BitVec.ofNat 64 (gs.length + 1) →
        g' 72 = slotsBuf g t + BitVec.ofNat 64 (8 * (j + grpSize ((slotsM c t).length - j))) →
        GrpDone c t (j + grpSize ((slotsM c t).length - j))
          (gs ++ [(t, ((slotsM c t).drop j).take (grpSize ((slotsM c t).length - j)))]) g' d) :
    GrpDone c t (j + grpSize ((slotsM c t).length - j))
      (gs ++ [(t, ((slotsM c t).drop j).take (grpSize ((slotsM c t).length - j)))])
      (Function.update (gOf σ env) 72
        (slotsBuf g t + BitVec.ofNat 64 (8 * (j + grpSize ((slotsM c t).length - j))))) d := by
  have hk := keep_of (env := env) hσ
  refine hpush _ (fun i hi ↦ ?_) ?_ (by simp)
  · rw [Function.update_of_ne (by simp at hi; omega), hk.2 i (by simp at hi ⊢; omega), henv]
  · rw [Function.update_of_ne (by decide), gOf_get h102σ]
    exact inc102 (by rw [henv]; exact h102)

/-- The slots left after the group: none, or some. -/
theorem left_eq {n j s : Nat} {env : Env} (h71 : env.vars 71 = BitVec.ofNat 64 (n - j - s))
    (hn : n < 2 ^ 64) {b : Bool}
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 71) (.var 71)) (.lit 0)).eval env = b) :
    b = decide (n - j - s = 0) :=
  zcond h71 (by omega) hc

/-- Table `t`'s count of weighted slots: none, or some. -/
theorem cnt_eq {t : Nat} {g : Nat → BitVec 64} {d : MachineData} (hd : TblDone c t g d)
    (hj : slotsCnt g t = g (if t = 0 then 67 else 70)) {env : Env} (henv : env.vars = g)
    {b : Bool} (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.var (if t = 0 then 67 else 70))
      (.var (if t = 0 then 67 else 70))) (.lit 0)).eval env = b) :
    b = decide ((slotsM c t).length = 0) :=
  zcond (by rw [henv, ← hj]; exact hd.cnt)
    (Nat.lt_of_le_of_lt hd.le (slotsCap g t).isLt) hc

/-- **From table `0`'s push** (`c605`): the next group (`c616`), table `1`'s groups (`c684`), or the
groups built (`c702`, table `1` without a weighted slot). -/
theorem c605_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c605 (P605 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k c.m0 2008 (Out c) NoH c702 (P702 c) g' st' (rtRel (RelC c))) ∨
      (∃ g', At2 k c.m0 2008 (Out c) NoH c684 (P684 c) g' st' (rtRel (RelC c))) ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c616 (P616 c) g' st' (rtRel (RelC c)) ∧ g' 71 = g 71) st := by
  obtain ⟨w0, w1, w2, p0, p1, p2⟩ := w605_ok
  obtain ⟨r0, r1a, r1b, r2a, r2b⟩ := w605_regs
  have henv : (c605.envAt k g st.data).vars = g := rfl
  have hlen0 : (slotsM c 0).length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (hA.p.prior 0 (by decide)).le (slotsCap g 0).isLt
  refine At2.walk hp hA w605s ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- table `0`'s groups done, table `1` without a weighted slot: the groups built
    obtain ⟨j, gs, hj, h71, h102, hcap1, h72, h73, hk', hp', hdf', h8, hpush⟩ :=
      push_mem he (t := 0) (by decide) hA rfl rfl hm w0 p0
    have hσ : ∀ q ∈ [(102, regOf w605s.S0 .r14)], q.1 ∈ [71, 72, 102] := by simp
    have h1 : slotsM c 1 = [] := List.eq_nil_of_length_eq_zero (by
      simpa using cnt_eq (hp' 1 (by decide)) rfl henv hc.1)
    have h0 := of_decide_eq_true (left_eq h71 hlen0 hc.2.1).symm
    have hsle := grpSize_le (n := (slotsM c 0).length - j) (by omega)
    have hgd := push_grp (env := c605.envAt k g st.data) henv hσ
      (by rw [regOf_eq r0]; rfl) h102 hpush
    rw [show j + grpSize ((slotsM c 0).length - j) = (slotsM c 0).length by omega] at hgd
    have hall := hgd.all fun _ ↦ h1
    obtain ⟨hk2, hp2⟩ := scan_congr (keep_of (env := c605.envAt k g st.data) hσ).1 (keep_of (env := c605.envAt k g st.data) hσ).2 hk' hp'
    have hX : P702 c (gOf [(102, regOf w605s.S0 .r14)] (c605.envAt k g st.data)) st'.data := by
      have hgrp := hgd.grp
      have hl := hgd.len
      have hcp := hgd.cap
      rw [hall] at hgrp hl hcp
      simp only [Function.update_of_ne (show (101 : Nat) ≠ 72 by decide),
        Function.update_of_ne (show (102 : Nat) ≠ 72 by decide),
        Function.update_of_ne (show (100 : Nat) ≠ 72 by decide)] at hgrp hl hcp
      have hsb : slotsBuf (Function.update (gOf [(102, regOf w605s.S0 .r14)]
          (c605.envAt k g st.data)) 72 (slotsBuf g 0 +
            BitVec.ofNat 64 (8 * (slotsM c 0).length))) =
          slotsBuf (gOf [(102, regOf w605s.S0 .r14)] (c605.envAt k g st.data)) := by
        funext t; simp [slotsBuf]
      rw [hsb] at hgrp
      exact P702.of_grps hk2 hp2 hgrp hl hcp he.bws
    refine .done _ (.inl ⟨_, edge_stepO (B := c702) (PB := P702 c) he hA rfl rfl hm hpc e605_702 e605_702_cov (by simp) rfl
      (by decide) rfl rfl h8 hX⟩)
  · -- table `0`'s groups done, to table `1`'s
    obtain ⟨j, gs, hj, h71, h102, hcap1, h72, h73, hk', hp', hdf', h8, hpush⟩ :=
      push_mem he (t := 0) (by decide) hA rfl rfl hm w1 p1
    have hσ : ∀ q ∈ [(102, regOf w605s.S0 .r14), (71, regOf w605s.S1 .r15),
        (72, regOf w605s.S1 .r13)], q.1 ∈ [71, 72, 102] := by simp
    have h1 : (slotsM c 1).length ≠ 0 := by
      simpa using cnt_eq (hp' 1 (by decide)) rfl henv hc.1
    have h0 := of_decide_eq_true (left_eq h71 hlen0 hc.2.1).symm
    have hsle := grpSize_le (n := (slotsM c 0).length - j) (by omega)
    have hgd := push_grp (env := c605.envAt k g st.data) henv hσ
      (by rw [regOf_eq r0]; rfl) h102 hpush
    rw [show j + grpSize ((slotsM c 0).length - j) = (slotsM c 0).length by omega] at hgd
    set g' := gOf [(102, regOf w605s.S0 .r14), (71, regOf w605s.S1 .r15),
      (72, regOf w605s.S1 .r13)] (c605.envAt k g st.data) with hg'
    have h105 : g' 105 = g 105 := (keep_of hσ).2 105 (by simp)
    have hgd1 := hgd.switch (g' := g') (fun i hi ↦ by
        rw [Function.update_of_ne (by simp at hi; omega)])
      (by rw [h105, hg', gOf_get (by rw [regOf_eq r1b]; rfl)]; rfl)
    obtain ⟨hk2, hp2⟩ := scan_congr (keep_of (env := c605.envAt k g st.data) hσ).1 (keep_of (env := c605.envAt k g st.data) hσ).2 hk' hp'
    refine .done _ (.inr (.inl ⟨_, edge_stepO (B := c684) (PB := P684 c) he hA rfl rfl hm hpc e605_684 e605_684_cov
      (by simp) rfl (by decide) rfl rfl h8 ⟨hk2, hp2, 0, _, hgd1, by omega, ?_⟩⟩))
    rw [gOf_get (by rw [regOf_eq r1a]; rfl), Nat.sub_zero]
    exact (hp' 1 (by decide)).cnt
  · -- the next group of table `0`
    obtain ⟨j, gs, hj, h71, h102, hcap1, h72, h73, hk', hp', hdf', h8, hpush⟩ :=
      push_mem he (t := 0) (by decide) hA rfl rfl hm w2 p2
    have hσ : ∀ q ∈ [(102, regOf w605s.S2 .r12), (72, regOf w605s.S2 .r14)],
        q.1 ∈ [71, 72, 102] := by simp
    have h0 := of_decide_eq_false (left_eq h71 hlen0 hc.1).symm
    set g' := gOf [(102, regOf w605s.S2 .r12), (72, regOf w605s.S2 .r14)]
      (c605.envAt k g st.data) with hg'
    have h72' : g' 72 = slotsBuf g 0 +
        BitVec.ofNat 64 (8 * (j + grpSize ((slotsM c 0).length - j))) := by
      rw [hg', gOf_get (by rw [regOf_eq r2b]; rfl)]
      exact next72 h72 h73
    have hgd := push_grp (env := c605.envAt k g st.data) henv hσ
      (by rw [regOf_eq r2a]; rfl) h102 hpush
    rw [← h72', Function.update_eq_self] at hgd
    obtain ⟨hk2, hp2⟩ := scan_congr (keep_of (env := c605.envAt k g st.data) hσ).1 (keep_of (env := c605.envAt k g st.data) hσ).2 hk' hp'
    refine .done _ (.inr (.inr ⟨_, edge_stepO (B := c616) (PB := P616 c) he hA rfl rfl hm hpc e605_616 e605_616_cov
      (by simp) rfl (by decide) rfl rfl h8 ⟨hk2, hp2, _, _, hgd, by omega, ?_⟩, gOf_keep (by simp)⟩))
    rw [gOf_keep (by simp)]
    show g 71 = _
    rw [h71, Nat.sub_sub]

/-- **From table `1`'s push** (`c673`): the next group (`c684`) or the groups built (`c702`). -/
theorem c673_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c673 (P673 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k c.m0 2008 (Out c) NoH c702 (P702 c) g' st' (rtRel (RelC c))) ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c684 (P684 c) g' st' (rtRel (RelC c)) ∧ g' 71 = g 71) st := by
  obtain ⟨w0, p0⟩ := w673_ok
  obtain ⟨r0a, r0b⟩ := w673_regs
  have henv : (c673.envAt k g st.data).vars = g := rfl
  have hlen1 : (slotsM c 1).length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (hA.p.prior 1 (by decide)).le (slotsCap g 1).isLt
  refine At2.walk hp hA w673s ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  all_goals
    obtain ⟨j, gs, hj, h71, h102, hcap1, h72, h73, hk', hp', hdf', h8, hpush⟩ :=
      push_mem he (t := 1) (by decide) hA rfl rfl hm w0 p0
  · -- every group done
    have hσ : ∀ q ∈ [(102, regOf w673s.S0 .r14)], q.1 ∈ [71, 72, 102] := by simp
    have h0 := of_decide_eq_true (left_eq h71 hlen1 hc.1).symm
    have hsle := grpSize_le (n := (slotsM c 1).length - j) (by omega)
    have hgd := push_grp (env := c673.envAt k g st.data) henv hσ
      (by rw [regOf_eq r0a]; rfl) h102 hpush
    rw [show j + grpSize ((slotsM c 1).length - j) = (slotsM c 1).length by omega] at hgd
    have hall := hgd.all fun h ↦ absurd h (by decide)
    obtain ⟨hk2, hp2⟩ := scan_congr (keep_of (env := c673.envAt k g st.data) hσ).1 (keep_of (env := c673.envAt k g st.data) hσ).2 hk' hp'
    refine .done _ (.inl ⟨_, edge_stepO (B := c702) (PB := P702 c) he hA rfl rfl hm hpc e673_702 e673_702_cov (by simp) rfl
      (by decide) rfl rfl h8 ?_⟩)
    have hgrp := hgd.grp
    have hl := hgd.len
    have hcp := hgd.cap
    rw [hall] at hgrp hl hcp
    simp only [Function.update_of_ne (show (101 : Nat) ≠ 72 by decide),
      Function.update_of_ne (show (102 : Nat) ≠ 72 by decide),
      Function.update_of_ne (show (100 : Nat) ≠ 72 by decide)] at hgrp hl hcp
    have hsb : slotsBuf (Function.update (gOf [(102, regOf w673s.S0 .r14)]
        (c673.envAt k g st.data)) 72 (slotsBuf g 1 +
          BitVec.ofNat 64 (8 * (slotsM c 1).length))) =
        slotsBuf (gOf [(102, regOf w673s.S0 .r14)] (c673.envAt k g st.data)) := by
      funext t; simp [slotsBuf]
    rw [hsb] at hgrp
    exact P702.of_grps hk2 hp2 hgrp hl hcp he.bws
  · -- the next group of table `1`
    have hσ : ∀ q ∈ [(102, regOf w673s.S0 .r14), (72, regOf w673s.S0 .r13)],
        q.1 ∈ [71, 72, 102] := by simp
    have h0 := of_decide_eq_false (left_eq h71 hlen1 hc.1).symm
    set g' := gOf [(102, regOf w673s.S0 .r14), (72, regOf w673s.S0 .r13)]
      (c673.envAt k g st.data) with hg'
    have h72' : g' 72 = slotsBuf g 1 +
        BitVec.ofNat 64 (8 * (j + grpSize ((slotsM c 1).length - j))) := by
      rw [hg', gOf_get (by rw [regOf_eq r0b]; rfl)]
      exact next72 h72 h73
    have hgd := push_grp (env := c673.envAt k g st.data) henv hσ
      (by rw [regOf_eq r0a]; rfl) h102 hpush
    rw [← h72', Function.update_eq_self] at hgd
    obtain ⟨hk2, hp2⟩ := scan_congr (keep_of (env := c673.envAt k g st.data) hσ).1 (keep_of (env := c673.envAt k g st.data) hσ).2 hk' hp'
    refine .done _ (.inr ⟨_, edge_stepO (B := c684) (PB := P684 c) he hA rfl rfl hm hpc e673_684 e673_684_cov
      (by simp) rfl (by decide) rfl rfl h8 ⟨hk2, hp2, _, _, hgd, by omega, ?_⟩, gOf_keep (by simp)⟩)
    rw [gOf_keep (by simp)]
    show g 71 = _
    rw [h71, Nat.sub_sub]

end

end ProverX64V3Clmul.KeccakGkr.Prove
