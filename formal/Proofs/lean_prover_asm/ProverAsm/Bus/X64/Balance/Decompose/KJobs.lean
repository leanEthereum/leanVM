module

public import ProverAsm.Bus.X64.Balance.Decompose.KFree
public import ProverAsm.Bus.X64.Balance.Decompose.BkEdge
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Stops

/-!
# `prove_balance`'s blocks loop: its head's walk, into the jobs loop

At the blocks loop's head (`cH s`) after block `b`, the walk (`cH_walk`) reaches: the side's end with no jobs and none
allocated (`cS_done`) or with the jobs' buffer freed (`cS_free`); a panic, the next index past `owners[s]`; the next
block (`cBk_next`); or, at the blocks' end with jobs, the jobs loop's first job (`cJb_first`).

`PJ0 s b`, at the jobs loop's first job (`cJb s`): the blocks loop's facts at its last block `b` (`PH s b`, the
blocks' count `b + 1`) and jobs left (ghost 83 nonzero). Ghost 143 is the job's address, the jobs' buffer; region 7
the job's 16 bytes, read-only and born.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverX64V3Clmul.Bus.LeafProveBalance

@[expose] public section

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)

/-- **At the jobs loop's first job** (`cJb s`): the blocks loop done at its last block `b`, jobs left. -/
def PJ0 (s b : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PH rt S σ0 m0 a s b g d ∧ b + 1 = (sideBlks a s).length ∧ g 83 ≠ 0

end

theorem cJb_rs (s : Nat) : (cJb s).rs = c0.rs ++ [(143, 16)] := rfl
theorem cJb_aliases (s : Nat) : (cJb s).aliases = [] := rfl
theorem cJb_bounds (s : Nat) : (cJb s).bounds = alignD := rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- The blocks' end test of `cH s`'s walk: the next block's address the side's blocks' end. -/
abbrev hEnd (s : Nat) : SBool :=
  .cmp .eq .W64 (addS (.lit 40) (.var 85))
    (addS (Balance.sv s 57) (mulS (addS (Balance.sv s 58) (mulS (Balance.sv s 58) (.lit 4))) (.lit 8)))

/-- **The blocks' end**, from `cH s`'s test: `b + 1` the blocks' count. -/
theorem hEnd_done (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s b : Nat} (hs : s < 3) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a s b) g st)
    (hend : (hEnd s).eval ((cH s).envAt k g st.data) = true) : b + 1 = (sideBlks a s).length := by
  have hv : ((cH s).envAt k g st.data).vars = g := rfl
  have hend' := cond_true hend
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Balance.sv, hv] at hend'
  exact blocks_done h hs hA.p hend'

/-- **The jobs loop's first job**: from `cH s` at the blocks' end with jobs (ghost 83 nonzero) to `cJb s`, ghost 143
the jobs' buffer, region 7 the first job; `PH s b` to `PJ0 s b`. -/
theorem cJb_first (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a s b) g st) {Sy : SState}
    (hm : Match ((cH s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cJb s).i))
    (hok : cHJChk s Sy = true)
    (h83 : (SBool.cmp .eq .W64 (.var 83) (.lit 0)).eval ((cH s).envAt k g st.data) = false)
    (hend : (hEnd s).eval ((cH s).envAt k g st.data) = true) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJb s) (PJ0 rt S σ0 m0 a s b)
      (gOf σJ0 ((cH s).envAt k g st.data)) st' := by
  simp only [cHJChk, Bool.and_eq_true] at hok
  obtain ⟨he, hcv⟩ := hok
  have hw : writesWithin Sy limO = true := by
    simp only [edgeOk2, Bool.and_eq_true] at he
    exact he.1.1.2
  set g' := gOf σJ0 ((cH s).envAt k g st.data) with hg'
  have gne : ∀ j, j ≠ 143 → g' j = g j := fun j hj =>
    sv_eval_of (fun q hq he => by simp only [σJ0, List.mem_singleton] at hq; subst hq; exact hj he.symm) _
  have g143 : g' 143 = g 82 := rfl
  have h83' : g 83 ≠ 0 := cond_ne h83
  have hP := hA.p
  have hlen := hEnd_done h hs hA hend
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hP' : PH rt S σ0 m0 a s b g' st'.data :=
    psideO_leaf h hS (by omega) hA (region0 (cH_rs0 s) (base17 hA)) hP hm hw (fun j hj => gne j (by omega))
      (jobsW_ghosts (gne 82 (by decide)) (gne 84 (by decide))) fun _ _ _ _ _ hB hLk hq =>
        blkFacts_keep hs (fun j hj => gne j (by omega)) hB.nw hLk hq
  -- region 7, the first job: 16 bytes of the jobs' block
  obtain ⟨-, σ1, r0, cs0, L0, hB0, -, -, hq0⟩ := PSide.parts hP
  have hJ : JobsAt st.data.dmem g (blocksRun a r0 s cs0 (b + 1)).2 := hq0.2.2.2.2.2.2.2.2.1
  have hpos : 0 < (blocksRun a r0 s cs0 (b + 1)).2.length := by
    have := hJ.1
    have : (g 83).toNat ≠ 0 := fun he => h83' (BitVec.eq_of_toNat_eq he)
    omega
  have hR := heap_region (pool := pool) (wp := wp) (T := T) (sc := sc) h hS hB0 (jobs_blk hJ hpos) (o := 0)
    (m := 16) (by have := hJ.2.1; omega) (by decide)
  have e0 : off (g 82) 0 = g 82 := by simp [off]
  rw [e0] at hR
  have hF : Fresh2 m0 st'.data (Out σ0 S pool wp T sc a m0) (cJb s) g' 7 :=
    fresh_ro (B := cJb s) (n := 8) rfl
      (fun r h2 hr => by
        show r ∈ c0.ro ++ [7]
        rcases Nat.lt_or_ge r 7 with h7 | h7
        · exact List.mem_append_left _ (c0_ro_got r h7 h2)
        · obtain rfl : r = 7 := by omega
          exact List.mem_append_right _ (List.mem_singleton_self _))
      (by rw [Cut.regions_get]; rfl) (by rw [Cut.regions_get]; rfl)
      ((gne 17 (by decide)).trans (base17 hA)) ((gne 5 (by decide)).trans (hA.fixed.regs .rdi))
      fun r hr b' n hb' => by
        have hr7 : r = 7 := by
          rcases Nat.lt_or_ge r 8 with h8 | h8
          · omega
          · rw [Cut.regions_get, List.getElem?_eq_none (by rw [cJb_rs, c0_rs]; simp; omega)] at hb'
            cases hb'
        subst hr7
        rw [Cut.regions_get, cJb_rs, c0_rs] at hb'
        simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        rw [g143]
        exact ⟨fun i hi => hk _ (hR.1 i hi), hR.2.1, hR.2.2.1, hR.2.2.2.1,
          fun hn => absurd (show 7 ∈ (cJb s).born from List.mem_singleton_self 7) hn,
          fun _ => hR.2.2.2.2.2 rfl⟩
  refine hA.next (σ := σJ0) (p := 7) (lim := limO) hm hpc he hF (fun q hq => by rw [cJb_aliases] at hq; cases hq)
    (fun q hq => ?_) (fun x hx => ?_) ⟨hP', hlen, fun he => h83' ((gne 83 (by decide)).symm.trans he)⟩
  · rw [cJb_bounds] at hq
    exact alignD_ok h hS (region0 (c := cJb s) rfl ((gne 17 (by decide)).trans (base17 hA))) q hq
  · rcases hx with hx | hx
    · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcv hx)
    · exact .inr hx

/-- **`cH s`'s walk**: a panic's stop (the next index past `owners[s]`), the side's end (`cS s`, `PDec (s + 1)`: no
jobs, the jobs' buffer freed if any), the next block (`cBk s`, `PBk s (b + 1)`) or the jobs loop's first job
(`cJb s`, `PJ0 s b`). -/
theorem cH_walk (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
    (hfree : FreeSpec rt Sr) {s b : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a s b) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cS s) (PDec rt S σ0 m0 a (s + 1)) g st) ∨
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cBk s) (PBk rt S σ0 m0 a s (b + 1)) g st) ∨
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJb s) (PJ0 rt S σ0 m0 a s b) g st) st := by
  have hS : fsz ≤ S := by omega
  have go : ∀ {S0 S1 S2 S3 S4 : SState}, run code jumpTargets cutsB (cH s).i (cH s).S = some
      [⟨[(.cmp .eq .W64 (.var 84) (.lit 0), true), (.cmp .eq .W64 (.var 83) (.lit 0), true), (hEnd s, true)], S0,
          .at 5314⟩,
       ⟨[(.cmp .eq .W64 (.var 84) (.lit 0), false), (.cmp .eq .W64 (.var 83) (.lit 0), true), (hEnd s, true)], S1,
          .call "free" 5314⟩,
       ⟨[(.cmp .eq .W64 (.var 83) (.lit 0), false), (hEnd s, true)], S2, .at 5257⟩,
       ⟨[(.cmp .eq .W64 (addS (.var 81) (.lit 1)) (.var 89), true), (hEnd s, false)], S3, .at 5380⟩,
       ⟨[(.cmp .eq .W64 (addS (.var 81) (.lit 1)) (.var 89), false), (hEnd s, false)], S4, .at 4882⟩] →
      cHSChk s S0 = true → cHFChk s S1 = true → cHJChk s S2 = true → cHNChk s S3 S4 = true →
      Eventually (step1 Host.exe) (fun st => AtStop st ∨
        (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cS s) (PDec rt S σ0 m0 a (s + 1)) g st) ∨
        (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cBk s) (PBk rt S σ0 m0 a s (b + 1)) g st) ∨
        ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJb s) (PJ0 rt S σ0 m0 a s b) g st) st :=
    fun hw cS0 cF cJ cN => by
      simp only [cHFChk, Bool.and_eq_true] at cF
      simp only [cHNChk, Bool.and_eq_true] at cN
      obtain ⟨⟨cP, cN1⟩, cN2⟩ := cN
      exact At2.walk hp hA hw ⟨trivial, rfl, trivial, trivial, trivial, trivial⟩
        ⟨fun _ ⟨hm, hc, hpc⟩ => .done _ (.inr (.inl ⟨_, cS_done h hS hs hA hm hpc cS0 hc.2.1 hc.1 hc.2.2.1⟩)),
         fun st1 hl => (cS_free h hSr hfree hs hA (leafOk_callTo_conds.trans cF.1) hl rfl cF.2
          (hEnd_done h hs hA hl.2.1.2.2.1) (cond_true hl.2.1.2.1) (cond_ne hl.2.1.1)).mono
            fun _ h => .inr (.inl h),
         fun _ ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (.inr ⟨_, cJb_first h hS hs hA hm hpc cJ hc.1 hc.2.1⟩))),
         fun _ ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm (by simpa [stopChk] using cP) (by decide) hpc).mono
          fun _ h => .inl h,
         fun _ ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (.inl (cBk_of h hs (cBk_next h hS hs hA hm hpc cN1 cN2 hc.1
          hc.2.1))))), trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cH0 w_cH0_S w_cH0_F w_cH0_J w_cH0_N
  · exact go w_cH1 w_cH1_S w_cH1_F w_cH1_J w_cH1_N
  · exact go w_cH2 w_cH2_S w_cH2_F w_cH2_J w_cH2_N

end

end

end ProverAsm.Bus.X64.Balance.Decompose
