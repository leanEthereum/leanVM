module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanGrowG
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanLoopG
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanKit

/-!
# `Witness::prove`'s groups: the loops (x86-64)

The groups' loops' heads (`c616` for table `0`, `c684` for table `1`) and the loops themselves:

- `grow_push`: after `grow_one` (`c632`, `c699`), the push's cut (`c605`, `c673`);
- `c616_step`, `c684_step`: from the head to the push's cut, directly or through `grow_one`, the
  slots left (ghost `71`) fewer;
- `G1`: table `1`'s loop, to the groups built (`c702`);
- `G0`: table `0`'s loop, to table `1`'s (`c684`) or the groups built.

Each loop ends by an induction on the slots left.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.RawVec (GrowOneSpecFor)
open ProverAsm.Model.KeccakGkr (grpSize grpSize_le)

public section

variable [Kraken.Labels]

/-- The code's `102 == 100` taken. -/
theorem var_eq_of_cond {env : Env} {a b : Nat}
    (h : (SBool.cmp .eq .W64 (.var a) (.var b)).eval env = true) : env.vars a = env.vars b := by
  simpa [SBool.eval, CmpOp.apply, low_W64, Sym.eval] using h

/-- The code's `102 == 100` not taken. -/
theorem var_ne_of_cond {env : Env} {a b : Nat}
    (h : (SBool.cmp .eq .W64 (.var a) (.var b)).eval env = false) : env.vars a ≠ env.vars b :=
  fun he ↦ by simp [SBool.eval, CmpOp.apply, low_W64, Sym.eval, he] at h

omit [Kraken.Labels] in
theorem grpSize_pos (n : Nat) : 0 < grpSize n :=
  Nat.lt_min.mpr ⟨by decide, Nat.two_pow_pos _⟩

/-- **A group's size and the slots left after it** at a leaf of the groups' loop: RBP the size,
`r` the slots left, by the code's branch on `size < 8`. -/
theorem grp_sz {env : Env} {S : SState} {r : Reg64} {rbp rr : Sym} (hb : S.reg .rbp = some rbp)
    (hr : S.reg r = some rr)
    (hbr : (rbp = sizeS ∧ rr = .bin .sub .W64 (.var 71) sizeS ∧
        (SBool.cmp .ult .W64 sizeS (.lit 8)).eval env = true) ∨
      (rbp = .lit 8 ∧ rr = .bin .sub .W64 (.var 71) (.lit 8) ∧
        (SBool.cmp .ult .W64 sizeS (.lit 8)).eval env = false)) :
    ∀ n, env.vars 71 = BitVec.ofNat 64 n → 0 < n → n < 2 ^ 64 →
      (regOf S .rbp).eval env = BitVec.ofNat 64 (grpSize n) ∧
      (regOf S r).eval env = BitVec.ofNat 64 (n - grpSize n) := fun n h71 hn hn64 ↦ by
  rw [regOf_eq hb, regOf_eq hr]
  exact push_size h71 hn hn64 hbr

omit [Kraken.Labels] in
/-- **Fewer slots left** after a group: `n - grpSize n < n`. -/
theorem left_lt {a b : BitVec 64} {n : Nat} (ha : a = BitVec.ofNat 64 n) (hn : 0 < n)
    (hn64 : n < 2 ^ 64) (hb : b = BitVec.ofNat 64 (n - grpSize n)) : b.toNat < a.toNat := by
  have := grpSize_pos n
  rw [ha, hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64,
    Nat.mod_eq_of_lt (by omega)]
  omega

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **After `grow_one`** (`c632`, `c699`), the push's cut (`c605`, `c673`): `PGp` kept, the entry
`101 + 24 · 102` (ghost `74`). -/
theorem grow_push (he : Entry c) {t : Nat} {A B : Cut2} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A (PGp c t) g st (rtRel (RelC c))) (hE : OnEntry A)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i))
    (hW : writesWithin S lim0 = true) (hWm : writesWithin S limMu = true)
    (hok : edgeOkF 18 [(74, grpAt)] A B 8 S lim0 = true)
    (hcv : (A.dirty ++ lim0).all (covered [(74, grpAt)] [] A B) = true)
    (hBrs : B.rs = rs0 ++ [(74, 24)]) (hBal : B.aliases = [(grpAt, 8, 0)])
    (hBbd : B.bounds = [alignFact 0 16]) (hBborn : B.born = [8]) :
    At2 k c.m0 2008 (Out c) NoH B (PGp c t) (gOf [(74, grpAt)] (A.envAt k g st.data)) st' (rtRel (RelC c)) := by
  obtain ⟨hk, hp, j, gs, hgd, hj, h73, h71, hcap⟩ := hA.p
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hk.run
  set env := A.envAt k g st.data
  have hkeep : ∀ i, i ≠ 74 → gOf [(74, grpAt)] env i = g i := fun i hi ↦
    gOf_keep fun q hq h ↦ by
      simp only [List.mem_singleton] at hq
      subst hq
      exact hi h.symm
  have e : GrpKeep g (gOf [(74, grpAt)] env) :=
    ⟨fun i hi ↦ hkeep i (by omega), fun i hi ↦ hkeep i (by simp at hi; omega)⟩
  have hgs64 : gs.length < 2 ^ 64 := Nat.lt_of_le_of_lt hgd.cap (g 100).isLt
  have h102 : (g 102).toNat = gs.length := by
    rw [hgd.len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgs64]
  have hne : g 100 ≠ 0 := fun h0 ↦ by rw [h0] at hcap; simp at hcap
  have hblk : (g 101, 24 * (g 100).toNat) ∈ scanBl c g (grpsBl g) :=
    ex_scanBl _ (grpBl_sub_grps _ (by rw [grpBl, capBl_of_ne hne]; exact List.mem_singleton_self _))
  have hb0 := region0 hA (A := A) (by rw [hE.rs]; rfl)
  refine grp_edge he hA hE hm hpc hW hWm hok hcv (by simp) (by simp [gOf, sv, List.lookup])
    hBrs hBal hBbd hBborn hr hblk (by rw [h102]; exact hcap) fun hK hs hdf ↦ ?_
  obtain ⟨hk1, hp1, hgd1⟩ := grp_congr e hk hp hgd
  obtain ⟨hk2, hp2, hgd2⟩ := grp_write he hk1 hp1 hgd1 hK hs (fun p ↦ limMu_stack he hb0)
    (agree_muWalk he hb0 hs) (hdf.trans hk.k.df)
  exact ⟨hk2, hp2, j, gs, hgd2, hj, by rw [hkeep 73 (by decide)]; exact h73,
    by rw [hkeep 71 (by decide)]; exact h71, by rw [hkeep 100 (by decide)]; exact hcap⟩

/-- **From table `0`'s groups' loop** (`c616`): the slice's bounds' panic, or the push's cut
(`c605`), directly or through `grow_one` (`c632`), the slots left fewer. -/
theorem c616_step (hp : Placed WitnessProve.code k) (he : Entry c)
    (hgo : GrowOneSpecFor ProverAsm.Runtime.X64.GrowOneKg.growOneSym 24 8 c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c616 (P616 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c605 (P605 c) g' st' (rtRel (RelC c)) ∧ (g' 71).toNat < (g 71).toNat) st := by
  obtain ⟨r0, r3, wm1, w1, wm4, w4, rsp2, rdi2, wm2, -, rsp5, rdi5, wm5, -⟩ := w616_ok
  obtain ⟨b1, s1, b2, s2, b4, s4, b5, s5, n2, n5⟩ := w616_regs
  have hE : OnEntry c616 := ⟨rfl, rfl⟩
  obtain ⟨-, hpr, j, gs, -, hj, h71⟩ := hA.p
  have hn64 : (slotsM c 0).length - j < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.lt_of_le_of_lt (hpr 0 (by decide)).le (slotsCap g 0).isLt)
  -- The slots left after the group, from the leaf's register `r`.
  have hdec : ∀ {S : SState} {r : Reg64},
      (∀ n, g 71 = BitVec.ofNat 64 n → 0 < n → n < 2 ^ 64 →
        (regOf S .rbp).eval (c616.envAt k g st.data) = BitVec.ofNat 64 (grpSize n) ∧
        (regOf S r).eval (c616.envAt k g st.data) = BitVec.ofNat 64 (n - grpSize n)) →
      ((regOf S r).eval (c616.envAt k g st.data)).toNat < (g 71).toNat := fun hsz ↦
    left_lt h71 (by omega) hn64 (hsz _ h71 (by omega) hn64).2
  have h71S : ∀ {S : SState} {r : Reg64} {env : Env},
      (gOf (σgrp S r) env 71) = (regOf S r).eval env := gOf_get (by simp [σgrp])
  -- After `grow_one`: the push's cut, the slots left as at the call.
  have hgrow : ∀ {S : SState} {r : Reg64} {st1 : MachineState}, Match (c616.envAt k g st.data) S
      st1.data → Stop.Ok (c616.envAt k g st.data) k st1
        (.call ProverAsm.Runtime.X64.GrowOneKg.growOneSym c632.i) →
      writesWithin S limMu = true → S.reg .rsp = some (.ptr 0 8) →
      S.reg .rdi = some (.ptr 0 104) → (∀ t < 16, findWrite 0 (104 + t) S.mem = none) →
      callOk2 (σgrow S r) [] [(0, 104, 100), (0, 112, 101)] c616 c632 8 S lim0
        [cstk, (0, 104, 120)] [] = true →
      (c616.dirty ++ lim0 ++ [cstk, (0, 104, 120)]).all
        (covered (σgrow S r) (exOf [] [(0, 104, 100), (0, 112, 101)]) c616 c632) = true →
      (∀ n, g 71 = BitVec.ofNat 64 n → 0 < n → n < 2 ^ 64 →
        (regOf S .rbp).eval (c616.envAt k g st.data) = BitVec.ofNat 64 (grpSize n) ∧
        (regOf S r).eval (c616.envAt k g st.data) = BitVec.ofNat 64 (n - grpSize n)) →
      g 102 = g 100 →
      Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
        ∃ g', At2 k c.m0 2008 (Out c) NoH c605 (P605 c) g' st' (rtRel (RelC c)) ∧ (g' 71).toNat < (g 71).toNat)
        st1 := by
    intro S r st1 hm hpc hWm hrsp hrdi hnw hok hcv hsz hfull
    refine (grow_step (B := c632) he hgo (t := 0) (by decide) hA hE (by decide) (by decide) hm hpc
      hWm hrsp hrdi hnw hok hcv rfl rfl rfl hsz hfull).bind fun st2 h ↦ ?_
    rcases h with ⟨g', hB, h71'⟩ | h
    · obtain ⟨w0, w0'⟩ := w632_ok
      refine At2.walk hp hB w632s ⟨trivial, trivial⟩
        ⟨fun st' ⟨hm', _, hpc'⟩ ↦ .done _ (.inr ⟨_, grow_push (B := c605) he hB ⟨rfl, rfl⟩ hm' hpc' w0' w0
          e632_605 e632_605_cov rfl rfl rfl rfl, ?_⟩), trivial⟩
      rw [gOf_keep (by simp)]
      show (g' 71).toNat < _
      rw [h71']
      exact hdec hsz
    · exact .done _ (.inl h)
  refine At2.walk hp hA w616s ⟨trivial, trivial, rfl, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r0 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r3 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hsz := grp_sz (env := c616.envAt k g st.data) b1 s1 (.inl ⟨rfl, rfl, hc.2.2.1⟩)
    exact .done _ (.inr ⟨_, loop_push (B := c605) he (t := 0) (by decide) hA hE hm hpc w1 wm1 e616_605S1
      e616_605S1_cov rfl rfl rfl rfl hsz (var_ne_of_cond (not_eval_true hc.1)),
      by rw [h71S]; exact hdec hsz⟩)
  · exact hgrow hm hpc wm2 rsp2 rdi2 n2 e616_632S2 e616_632S2_cov
      (grp_sz (env := c616.envAt k g st.data) b2 s2 (.inl ⟨rfl, rfl, hc.2.2.1⟩))
      (var_eq_of_cond (not_eval_false hc.1))
  · have hsz := grp_sz (env := c616.envAt k g st.data) b4 s4 (.inr ⟨rfl, rfl, hc.2.2.1⟩)
    exact .done _ (.inr ⟨_, loop_push (B := c605) he (t := 0) (by decide) hA hE hm hpc w4 wm4 e616_605S4
      e616_605S4_cov rfl rfl rfl rfl hsz (var_ne_of_cond (not_eval_true hc.1)),
      by rw [h71S]; exact hdec hsz⟩)
  · exact hgrow hm hpc wm5 rsp5 rdi5 n5 e616_632S5 e616_632S5_cov
      (grp_sz (env := c616.envAt k g st.data) b5 s5 (.inr ⟨rfl, rfl, hc.2.2.1⟩))
      (var_eq_of_cond (not_eval_false hc.1))

/-- **From table `1`'s groups' loop** (`c684`): the slice's bounds' panic, or the push's cut
(`c673`), directly or through `grow_one` (`c699`), the slots left fewer. -/
theorem c684_step (hp : Placed WitnessProve.code k) (he : Entry c)
    (hgo : GrowOneSpecFor ProverAsm.Runtime.X64.GrowOneKg.growOneSym 24 8 c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c684 (P684 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c673 (P673 c) g' st' (rtRel (RelC c)) ∧ (g' 71).toNat < (g 71).toNat) st := by
  obtain ⟨r0, r3, wm1, w1, wm4, w4, rsp2, rdi2, wm2, -, rsp5, rdi5, wm5, -⟩ := w684_ok
  obtain ⟨b1, s1, b2, s2, b4, s4, b5, s5, n2, n5⟩ := w684_regs
  have hE : OnEntry c684 := ⟨rfl, rfl⟩
  obtain ⟨-, hpr, j, gs, -, hj, h71⟩ := hA.p
  have hn64 : (slotsM c 1).length - j < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.lt_of_le_of_lt (hpr 1 (by decide)).le (slotsCap g 1).isLt)
  have hdec : ∀ {S : SState} {r : Reg64},
      (∀ n, g 71 = BitVec.ofNat 64 n → 0 < n → n < 2 ^ 64 →
        (regOf S .rbp).eval (c684.envAt k g st.data) = BitVec.ofNat 64 (grpSize n) ∧
        (regOf S r).eval (c684.envAt k g st.data) = BitVec.ofNat 64 (n - grpSize n)) →
      ((regOf S r).eval (c684.envAt k g st.data)).toNat < (g 71).toNat := fun hsz ↦
    left_lt h71 (by omega) hn64 (hsz _ h71 (by omega) hn64).2
  have h71S : ∀ {S : SState} {r : Reg64} {env : Env},
      (gOf (σgrp S r) env 71) = (regOf S r).eval env := gOf_get (by simp [σgrp])
  have hgrow : ∀ {S : SState} {r : Reg64} {st1 : MachineState}, Match (c684.envAt k g st.data) S
      st1.data → Stop.Ok (c684.envAt k g st.data) k st1
        (.call ProverAsm.Runtime.X64.GrowOneKg.growOneSym c699.i) →
      writesWithin S limMu = true → S.reg .rsp = some (.ptr 0 8) →
      S.reg .rdi = some (.ptr 0 104) → (∀ t < 16, findWrite 0 (104 + t) S.mem = none) →
      callOk2 (σgrow S r) [] [(0, 104, 100), (0, 112, 101)] c684 c699 8 S lim0
        [cstk, (0, 104, 120)] [] = true →
      (c684.dirty ++ lim0 ++ [cstk, (0, 104, 120)]).all
        (covered (σgrow S r) (exOf [] [(0, 104, 100), (0, 112, 101)]) c684 c699) = true →
      (∀ n, g 71 = BitVec.ofNat 64 n → 0 < n → n < 2 ^ 64 →
        (regOf S .rbp).eval (c684.envAt k g st.data) = BitVec.ofNat 64 (grpSize n) ∧
        (regOf S r).eval (c684.envAt k g st.data) = BitVec.ofNat 64 (n - grpSize n)) →
      g 102 = g 100 →
      Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
        ∃ g', At2 k c.m0 2008 (Out c) NoH c673 (P673 c) g' st' (rtRel (RelC c)) ∧ (g' 71).toNat < (g 71).toNat)
        st1 := by
    intro S r st1 hm hpc hWm hrsp hrdi hnw hok hcv hsz hfull
    refine (grow_step (B := c699) he hgo (t := 1) (by decide) hA hE (by decide) (by decide) hm hpc
      hWm hrsp hrdi hnw hok hcv rfl rfl rfl hsz hfull).bind fun st2 h ↦ ?_
    rcases h with ⟨g', hB, h71'⟩ | h
    · obtain ⟨w0, w0'⟩ := w699_ok
      refine At2.walk hp hB w699s ⟨trivial, trivial⟩
        ⟨fun st' ⟨hm', _, hpc'⟩ ↦ .done _ (.inr ⟨_, grow_push (B := c673) he hB ⟨rfl, rfl⟩ hm'
          hpc' w0' w0 e699_673 e699_673_cov rfl rfl rfl rfl, ?_⟩), trivial⟩
      rw [gOf_keep (by simp)]
      show (g' 71).toNat < _
      rw [h71']
      exact hdec hsz
    · exact .done _ (.inl h)
  refine At2.walk hp hA w684s ⟨trivial, trivial, rfl, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r0 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r3 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hsz := grp_sz (env := c684.envAt k g st.data) b1 s1 (.inl ⟨rfl, rfl, hc.2.2.1⟩)
    exact .done _ (.inr ⟨_, loop_push (B := c673) he (t := 1) (by decide) hA hE hm hpc w1 wm1
      e684_673S1 e684_673S1_cov rfl rfl rfl rfl hsz (var_ne_of_cond (not_eval_true hc.1)),
      by rw [h71S]; exact hdec hsz⟩)
  · exact hgrow hm hpc wm2 rsp2 rdi2 n2 e684_699S2 e684_699S2_cov
      (grp_sz (env := c684.envAt k g st.data) b2 s2 (.inl ⟨rfl, rfl, hc.2.2.1⟩))
      (var_eq_of_cond (not_eval_false hc.1))
  · have hsz := grp_sz (env := c684.envAt k g st.data) b4 s4 (.inr ⟨rfl, rfl, hc.2.2.1⟩)
    exact .done _ (.inr ⟨_, loop_push (B := c673) he (t := 1) (by decide) hA hE hm hpc w4 wm4
      e684_673S4 e684_673S4_cov rfl rfl rfl rfl hsz (var_ne_of_cond (not_eval_true hc.1)),
      by rw [h71S]; exact hdec hsz⟩)
  · exact hgrow hm hpc wm5 rsp5 rdi5 n5 e684_699S5 e684_699S5_cov
      (grp_sz (env := c684.envAt k g st.data) b5 s5 (.inr ⟨rfl, rfl, hc.2.2.1⟩))
      (var_eq_of_cond (not_eval_false hc.1))

/-- Where the groups' loops lead: a stop, or the groups built. -/
abbrev ExitG (c : Call) (k : Nat) (st : MachineState) : Prop :=
  AtStop st ∨ ∃ g', At2 k c.m0 2008 (Out c) NoH c702 (P702 c) g' st (rtRel (RelC c))

/-- **Table `1`'s groups' loop** (`c684`), the slots left (ghost `71`) at most `n`. -/
theorem G1_le (hp : Placed WitnessProve.code k) (he : Entry c)
    (hgo : GrowOneSpecFor ProverAsm.Runtime.X64.GrowOneKg.growOneSym 24 8 c.rt c.S) (n : Nat) :
    ∀ {g : Nat → BitVec 64} {st : MachineState}, (g 71).toNat ≤ n →
      At2 k c.m0 2008 (Out c) NoH c684 (P684 c) g st (rtRel (RelC c)) →
      Eventually (step1 Host.exe) (ExitG c k) st := by
  induction n with
  | zero =>
    intro g st hn hA
    obtain ⟨-, -, j, gs, -, hj, h71⟩ := hA.p
    have hlt := (hA.p.prior 1 (by decide)).le
    have : (slotsM c 1).length - j < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.lt_of_le_of_lt hlt (slotsCap g 1).isLt)
    rw [h71, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this] at hn
    omega
  | succ n ih =>
    intro g st hn hA
    refine (c684_step hp he hgo hA).bind fun st1 h ↦ ?_
    rcases h with h | ⟨g1, hB, hlt⟩
    · exact .done _ (.inl h)
    refine (c673_step hp he hB).bind fun st2 h ↦ ?_
    rcases h with h | ⟨g2, hC, h71⟩
    · exact .done _ (.inr h)
    exact ih (by rw [h71]; omega) hC

/-- **Table `1`'s groups' loop** (`c684`): a stop, or the groups built (`c702`). -/
theorem G1 (hp : Placed WitnessProve.code k) (he : Entry c)
    (hgo : GrowOneSpecFor ProverAsm.Runtime.X64.GrowOneKg.growOneSym 24 8 c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c684 (P684 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (ExitG c k) st :=
  G1_le hp he hgo _ le_rfl hA

/-- **Table `0`'s groups' loop** (`c616`), the slots left at most `n`. -/
theorem G0_le (hp : Placed WitnessProve.code k) (he : Entry c)
    (hgo : GrowOneSpecFor ProverAsm.Runtime.X64.GrowOneKg.growOneSym 24 8 c.rt c.S) (n : Nat) :
    ∀ {g : Nat → BitVec 64} {st : MachineState}, (g 71).toNat ≤ n →
      At2 k c.m0 2008 (Out c) NoH c616 (P616 c) g st (rtRel (RelC c)) →
      Eventually (step1 Host.exe) (ExitG c k) st := by
  induction n with
  | zero =>
    intro g st hn hA
    obtain ⟨-, -, j, gs, -, hj, h71⟩ := hA.p
    have hlt := (hA.p.prior 0 (by decide)).le
    have : (slotsM c 0).length - j < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.lt_of_le_of_lt hlt (slotsCap g 0).isLt)
    rw [h71, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this] at hn
    omega
  | succ n ih =>
    intro g st hn hA
    refine (c616_step hp he hgo hA).bind fun st1 h ↦ ?_
    rcases h with h | ⟨g1, hB, hlt⟩
    · exact .done _ (.inl h)
    refine (c605_step hp he hB).bind fun st2 h ↦ ?_
    rcases h with h | ⟨g2, hC⟩ | ⟨g2, hC, h71⟩
    · exact .done _ (.inr h)
    · exact G1 hp he hgo hC
    exact ih (by rw [h71]; omega) hC

/-- **Table `0`'s groups' loop** (`c616`): a stop, or the groups built (`c702`), through table
`1`'s. -/
theorem G0 (hp : Placed WitnessProve.code k) (he : Entry c)
    (hgo : GrowOneSpecFor ProverAsm.Runtime.X64.GrowOneKg.growOneSym 24 8 c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c616 (P616 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (ExitG c k) st :=
  G0_le hp he hgo _ le_rfl hA

end

end ProverX64V3Clmul.KeccakGkr.Prove
