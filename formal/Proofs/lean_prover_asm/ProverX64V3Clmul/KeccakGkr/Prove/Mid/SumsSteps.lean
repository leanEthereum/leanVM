module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsState
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsWalks
public import ProverX64V3Clmul.KeccakGkr.Prove.Steps
public import ProverX64V3Clmul.KeccakGkr.Prove.Claim
public import ProverAsm.Heavy

/-!
# `step_sums`' sums buffer: the steps to `memset` (x86-64)

- `c883_step`: from the `BitFold`s built (`c883`), `n` above `isize::MAX / 48` stops
  (`handle_error`); `48 n = 0` is infeasible (`n ≥ 512`); else `malloc(48 n)` (`c903`);
- `c903_step`: a null buffer stops; `n < 2` is infeasible; else `memset`'s GOT slot joins the cut
  (`c910X0`, then `c910`).

`sumsN_eval`, `n48S_eval`, `ult_lit`: the code's `n`, `48 n` and an unsigned comparison.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

/-! ## Values -/

public section

theorem shiftCount64 {j : Nat} (hj : j < 64) : shiftCount .W64 (BitVec.ofNat 64 j) = j := by
  simp only [shiftCount, shiftMask, low]
  rw [show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp [Width.bits]
  omega

theorem one_shl {j : Nat} (hj : j < 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 j) = BitVec.ofNat 64 (2 ^ j) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount64 hj]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem mul48_eval (n : Nat) :
    BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4))
        (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (48 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount64 (show 4 < 64 by decide)]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul, BitVec.toNat_add]
  omega

variable [Kraken.Labels] {c : Call}

/-- The code's `n`, `1 << n_log`. -/
theorem sumsN_eval (he : Entry c) {env : Env} (h31 : env.vars 31 = BitVec.ofNat 64 c.w.shape.nLog) :
    nS.eval env = BitVec.ofNat 64 (nM c) := by
  show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (env.vars 31) = _
  rw [h31, one_shl (by have := he.nLog59; omega)]
  rfl

/-- The code's `48 n`. -/
theorem n48S_eval (he : Entry c) {env : Env} (h31 : env.vars 31 = BitVec.ofNat 64 c.w.shape.nLog) :
    n48S.eval env = BitVec.ofNat 64 (48 * nM c) := by
  show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (nS.eval env) (BitVec.ofNat 64 4))
    (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (nS.eval env) (BitVec.ofNat 64 4))
      (BitVec.ofNat 64 2)) = _
  rw [sumsN_eval he h31, mul48_eval]

omit [Kraken.Labels] in
/-- The code's `x < b`, unsigned. -/
theorem ult_lit [Kraken.Labels] {env : Env} {x : Sym} {a b : Nat}
    (hx : x.eval env = BitVec.ofNat 64 a) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (SBool.cmp .ult .W64 x (.lit b)).eval env = decide (a < b) := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, hx, low_W64]
  rw [Bool.eq_iff_iff]
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]

omit [Kraken.Labels] in
theorem nM_pos' : 0 < nM c := Nat.two_pow_pos _

omit [Kraken.Labels] in
theorem nMax_eq : nMax = 192153584101141162 := rfl

end

/-! ## From the `BitFold`s to `memset` -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **From the `BitFold`s built** (`c883`): `n` above `isize::MAX / 48` stops; else
`malloc(48 n)`, at `c903`. -/
theorem c883_step (hp : Placed WitnessProve.code k) (he : Entry c) (hmal : MallocSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c883 (P883 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c903 (P903 c) g' st' (rtRel (RelC c))) st := by
  have hP := hA.p
  obtain ⟨r1, rdi1, wl1, wm1⟩ := w883_call
  let env := c883.envAt k g st.data
  have hb0 := region0 hA (A := c883) rfl
  have hlt := nM_lt he
  have hn : nS.eval env = BitVec.ofNat 64 (nM c) := sumsN_eval he hP.k.g31
  have h48 : n48S.eval env = BitVec.ofNat 64 (48 * nM c) := n48S_eval he hP.k.g31
  have hbound : ∀ {b : Bool},
      ((SBool.cmp .ult .W64 nS (.lit nMax)).or (SBool.cmp .eq .W64 nS (.lit nMax))).eval env = b →
      b = decide (nM c ≤ nMax) := fun h ↦ by
    rw [← h, le_cond hn (by omega) (by norm_num)]
  obtain ⟨tns, hf, hrun⟩ := hP.foldsT
  refine At2.walk hp hA w883 ⟨trivial, rfl, trivial, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
  · -- `48 n = 0`: infeasible
    rintro st' ⟨-, hc, -⟩
    have hb := hbound hc.2.1
    have hz : (SBool.cmp .eq .W64 (.bin .and .W64 n48S n48S) (.lit 0)).eval env = true := hc.1
    rw [zero_cond h48 (by simp [nMax_eq] at hb; omega)] at hz
    simp only [decide_eq_true_eq] at hz
    exact absurd hz (by have := nM_pos' (c := c); omega)
  · -- `malloc(48 n)`
    rintro st1 ⟨hm, hc, hpc⟩
    have hb := hbound hc.2.1
    simp at hb
    have hb' := hb
    rw [nMax_eq] at hb'
    have hrdi : (reg st1.data .rdi).toNat = 48 * nM c := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rdi1, h48, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ r1]
      show env.base 0 + BitVec.ofInt 64 8 = _
      rw [Env.base_eq hb0]
      exact sub_add_8 _
    have hs1 := hm.sameOutside_within hA.wf wm1
    have hsg : ∀ b ∈ segBl c g, b ∈ blkF c g tns := fun b hb ↦
      List.mem_append_left _ (List.mem_append_left _ (segBl_blk702 b hb))
    refine (malloc_step (B := c903) he hmal hA rfl ⟨rfl, rfl⟩ (hP.k.pv hrun) hsg hm hpc
      wl1 r1 e903 e903_cov rfl (by decide) rfl rfl (by decide)
      (by rw [hrdi]; have := nM_pos' (c := c); omega)
      fun d hdf hagB hagS hres ↦ ?_).mono fun _ h ↦ .inr ⟨_, h⟩
    rw [hrdi] at hres
    set g' := gC [] [(.rax, 82)] [] env d
    have e : ∀ i < 122, i ≠ 82 → g' i = g i := fun i _ h82 ↦
      gC_keep (fun _ h ↦ by cases h) (fun q hq ↦ by
        simp only [List.mem_singleton] at hq; subst hq; exact Ne.symm h82) fun _ h ↦ by cases h
    have hag : AgreeBl (blkF c g tns) st.data.dmem d.dmem := fun b hb i hi ↦ hagB b hb i hi
    have hmu := (agree_muWalk he hb0 hs1).trans (mu_call he hr1 hagS)
    have hrunF : MidRun c (blkF c g tns) d := by
      rcases hres with ⟨-, hpv⟩ | ⟨-, -, hpv⟩
      · exact hpv.midRun
      · exact hpv.midRun.sublist (List.sublist_cons_self _ _)
    refine ⟨(hP.keepF hf hag hrunF hmu hdf).congr e, hb, ?_⟩
    rcases hres with ⟨h0, -⟩ | ⟨hne, hal, hpv⟩
    · exact .inl h0
    · refine .inr ⟨hne, hal, tns, (hf.keep hag).congr e, ?_⟩
      rw [blkF_congr e]
      exact hpv.midRun
  · -- the overflow: `handle_error`
    rintro st' ⟨hm, -, hpc⟩
    exact (stop_leaf hp hA rfl hm w883_stop (by decide) hpc).mono fun _ h ↦ .inl h

omit [Host] in
theorem c910X0_regions [Kraken.Labels] (g : Nat → BitVec 64) :
    c910X0.regions g = c903.regions g ++ [(g 127, 8)] := by
  simp [Cut.regions, c910X0, c903, base, List.map_append]

/-- **From `malloc`'s return** (`c903`): null stops; `n < 2` is infeasible; else at `c910`,
`memset`'s GOT slot (ghost `127`) a region. -/
theorem c903_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c903 (P903 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c910 (PSum c) g' st' (rtRel (RelC c))) st := by
  have hP := hA.p
  obtain ⟨r0, wl1, wm1⟩ := w903_ok
  let env := c903.envAt k g st.data
  have hb0 := region0 hA (A := c903) rfl
  have hlt := nM_lt he
  have hge := nM_ge he
  have hn : nS.eval env = BitVec.ofNat 64 (nM c) := sumsN_eval he hP.p.k.g31
  refine At2.walk hp hA w903 ⟨trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
  · rintro st' ⟨hm, -, hpc⟩
    exact (stop_leaf hp hA rfl hm r0 (by decide) hpc).mono fun _ h ↦ .inl h
  · -- `n < 2`: infeasible
    rintro st' ⟨-, hc, -⟩
    have h2 : (SBool.cmp .ult .W64 nS (.lit 2)).eval env = true := hc.1
    rw [ult_lit hn (by omega) (by decide)] at h2
    simp only [decide_eq_true_eq] at h2
    omega
  · rintro st1 ⟨hm, hc, hpc⟩
    have hne : g 82 ≠ 0 := by
      have h0 := hc.2.1
      simp only at h0
      rw [zero_cond (x := .var 82) (a := (g 82).toNat)
        (by show g 82 = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) (g 82).isLt] at h0
      simp only [decide_eq_false_iff_not] at h0
      exact fun h ↦ h0 (by rw [h]; rfl)
    obtain ⟨-, hal, tns, hf, hrun⟩ := hP.res.resolve_left hne
    set g' := gOf σ910 env
    have hlow : ∀ i < 127, g' i = g i := fun i hi ↦ gOf_keep fun q hq ↦ by
      simp only [σ910, List.mem_singleton] at hq; subst hq; dsimp; omega
    have h127 : g' 127 = gotAddr "memset" := rfl
    have hms : "memset" ∈ runtimeSyms := by simp [runtimeSyms]
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hs1 := hm.sameOutside_within hA.wf wl1
    have hW : ∀ p, InLim env lim0 p → scratchRet c.m0 c.n p := fun p hp ↦ lim0_stack he hb0 hp
    have hag := hrun.agree_stack he hs1 hW
    have hrun1 := hrun.write he hk1 hs1 hW
    have hmu := agree_muWalk he hb0 (hm.sameOutside_within hA.wf wm1)
    have hdf : st1.data.df = false := hm.df.trans hP.p.k.df
    have hPS : PSum c g st1.data :=
      PSum.keepF hP.p hP.nle hne hal hf (hag.of_sub fun b hb ↦ List.mem_cons_of_mem _ hb) hrun1 hmu hdf
    -- `c903`'s regions are the entry's.
    have hlowR : c903.regions g' = entryC.regions (gE c) := by
      rw [← regions_onEntry hA ⟨rfl, rfl⟩]
      show c903.rs.map (fun p ↦ (g' p.1, p.2)) = c903.rs.map (fun p ↦ (g p.1, p.2))
      refine List.map_congr_left fun p hp ↦ ?_
      rw [show c903.rs = rs0 from rfl, rs0_eq] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rw [hlow p.1 (by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    have h0 : At2 k c.m0 2008 (Out c) NoH c910X0 (PSum c) g' st1 (rtRel (RelC c)) := by
      refine At2.nextF (B := c910X0) (H' := NoH) hA hm hpc e910
        (fresh_got he hms (by rw [c910X0_regions, hlowR]; rfl) rfl (by decide)
          (hA.kept.trans hk1))
        (fun q hq ↦ by cases hq) (fun q hq ↦ ?_) (covered_cov (fun _ _ ↦ rfl) e910_cov fun a h ↦ h)
        (hPS.congr fun i hi ↦ hlow i (by omega))
      simp only [c910X0, base, List.mem_singleton] at hq
      subst hq
      refine align0 he ?_
      show (c910X0.regions g')[0]? = _
      rw [Cut.regions_get]
      show some (g' 17, 2016) = _
      rw [hlow 17 (by decide), hA.fixed.base_eq]
    obtain ⟨-, -, -, -, tns', -, ⟨lines, σc, hr⟩, -, -⟩ := h0.p
    have hb8 : (c910X0.envAt k g' st1.data).base 8 = gotAddr "memset" := by
      rw [Env.base_eq (n := 8)]
      show (c910X0.regions g')[8]? = _
      rw [c910X0_regions, hlowR]; rfl
    refine .done _ (.inr ⟨g', At2.relabel h0 (labs := c910X0.labels ++ [(msGot, 8)])
      (ws := c910X0.words ++ [gotWord "memset" 8]) (fun l r hl ↦ ?_) (fun w hw i hi ↦ ?_)⟩)
    · rw [List.lookup_append] at hl
      cases hl0 : c910X0.labels.lookup l with
      | some r0 =>
        rw [hl0] at hl
        cases hl
        exact h0.m.labels l r hl0
      | none =>
        rw [hl0] at hl
        simp only [Option.none_or] at hl
        by_cases hp' : l = msGot
        · subst hp'
          simp at hl
          subst hl
          exact hb8
        · simp [List.lookup, beq_false_of_ne hp'] at hl
    · rcases List.mem_append.mp hw with hw | hw
      · exact h0.m.known w hw i hi
      · simp only [List.mem_singleton] at hw
        subst hw
        show st1.data.dmem.get? ((c910X0.envAt k g' st1.data).base 8 + BitVec.ofNat 64 (0 + i)) = _
        rw [hb8, Nat.zero_add]
        exact got_bytes hms hr hi

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.c883_step
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.c903_step

end ProverX64V3Clmul.KeccakGkr.Prove
