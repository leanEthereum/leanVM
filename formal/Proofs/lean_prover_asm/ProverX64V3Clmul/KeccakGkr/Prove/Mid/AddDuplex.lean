module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddFree
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddRun
public import ProverX64V3Clmul.Runtime.Common

/-!
# `add_scalar`'s head: the grind's tag, `duplex` when four scalars wait (x86-64)

From `.LBB220_288` (`c1598`, `P1598`) to `.LBB220_291` (`c1610`, `P1610`):

- a grind's challenge waiting (the tag at the transcript's `0` not zero): the panic (`2424`);
- fewer than four scalars waiting: `c1610` on the sponge after the segment;
- four: `duplex(&out, &transcript)` (`DuplexSpec`), at `c1608` (`P1608`), then `c1610` on the
  `duplexed` sponge, its count `0`.

`add_free`: `AddFreeStmt` (`1590 → 1610`), from `free`'s and `duplex`'s contracts.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement.Transcript (stateSize scalarSize)
open ProverX64V3Clmul.KeccakGkr.WitnessProve
open ProverX64V3Clmul.Runtime (not_inRange_of_apart)

/-! ## Facts -/

public section

/-- A test `x ≠ n` the walk took. -/
theorem ne_of_cmpNot [Kraken.Labels] {env : Env} {x : Sym} {n : Nat}
    (h : (SBool.cmp .eq .W64 x (.lit n)).not.eval env = true) : x.eval env ≠ BitVec.ofNat 64 n := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, Bool.not_eq_eq_eq_not, Bool.not_true,
    beq_eq_false_iff_ne] at h
  exact h

/-- A test `x = n` the walk took. -/
theorem eq_of_cmpNot [Kraken.Labels] {env : Env} {x : Sym} {n : Nat}
    (h : (SBool.cmp .eq .W64 x (.lit n)).not.eval env = false) : x.eval env = BitVec.ofNat 64 n := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, Bool.not_eq_eq_eq_not, Bool.not_false,
    beq_iff_eq] at h
  exact h

/-- At most four scalars wait. -/
theorem fsAt_count_le {d : DataMem} {a : BitVec 64} {s : Sponge} (h : FsAt d a s) :
    s.pending.length ≤ 4 := by
  obtain ⟨B, hB, -⟩ := h
  exact hB.1

/-- Nothing waits after `duplex`. -/
theorem duplexed_pending (s : Sponge) : (duplexed s).pending = [] := rfl

/-- The tables' cuts' regions: the entry's eight, then the table's. -/
theorem tabRs_pre : ∀ r < 8, (rs0 ++ [(93, 16)])[r]? = rs0[r]? := fun r hr ↦
  List.getElem?_append_left (by rw [rs0_eq]; simp only [List.length_cons, List.length_nil]; omega)

variable [Kraken.Labels] {c : Call} {sp : Sponge} {g : Nat → BitVec 64} {d : MachineData}

/-- The transcript's state at `PAcc`. -/
theorem PAcc.fsAt (h : PAcc c sp g d) : FsAt d.dmem (reg c.m0 .rdx) sp := by
  obtain ⟨⟨_, _, hr⟩, -, -⟩ := h.run
  exact hr.ps.1

/-- **`duplex`'s stack fits in the callees'.** -/
theorem dupStack_le (he : Entry c) : duplexStack ≤ c.S := by
  have h1 := he.eqStack
  have h2 := he.hSc
  simp only [SlotWeights.frameBytes, Mle.EqTab.frameSize, Mle.FillTab.stackFor,
    Mle.FillTab.levelBytes] at h1
  simp only [duplexStack]
  omega

/-- **The round constants along the run**: the entry's. -/
theorem RunAt.rcAt (he : Entry c) {lines : Nat → BitVec 64 × Nat} {bl : List Region}
    {σc : RtState} (h : RunAt c lines bl sp σc d) : RcAt d.dmem := fun i hi ↦ by
  have hi' : i < rcSize := by rw [rcBytes_len] at hi; exact hi
  have hp := inRange_of_lt rcAddr hi'
  obtain ⟨hnwL, hstkL, -, hpwL⟩ := he.apartRest
  rw [h.frame.2.2.2.1 _ fun hx ↦ ?_]
  · exact he.rc i hi
  rcases hx with hx | (hx | hx | hx) | hx | hx
  · exact he.outOwn _ (.inr (.inl hp)) hx
  · exact he.notStack_of_apart (hnwL _ (.head _)) (hstkL _ (.head _)) hi' hx
  · exact not_inRange_of_apart ((List.pairwise_cons.mp hpwL).1 _ (.head _)) (hnwL _ (.head _))
      he.apart3.2.1 hx hp
  · exact he.objX _ (.inr (.inl hp)) (.inl hx)
  · exact he.objX _ (.inr (.inl hp)) (ProvePre.oldLine_shared hx)
  · exact not_isNone_of_isSome (by rw [he.rc i hi]; rfl) hx

end

public section

variable [Host] {k : Nat} {c : Call}

/-- The transcript's region at a cut over the entry's regions. -/
theorem base3 {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) (hrs : ∀ r < 8, A.rs[r]? = rs0[r]?)
    (hl : A.labels = entryC.labels) :
    (A.envAt k g st.data).regions[3]? = some (reg c.m0 .rdx, 288) := by
  have h := regions_preTab hA hrs hl (r := 3) (by decide)
  rw [entry_regions] at h
  exact h

/-- **A byte of a table cut's region**: no outer memory, data memory at the entry. -/
theorem regByteTab (he : Entry c) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) (hrs : A.rs = rs0 ++ [(93, 16)])
    (hl : A.labels = entryC.labels) (h93 : g 93 = addrOf redLabel) {p : BitVec 64}
    (hp : InRegs (A.envAt k g st.data) p) : ¬Out c p ∧ (c.m0.dmem.get? p).isSome := by
  obtain ⟨r, b, n, hr, hin⟩ := hp
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
  have hrs' : ∀ r < 8, A.rs[r]? = rs0[r]? := fun r hr ↦ by rw [hrs]; exact tabRs_pre r hr
  by_cases h8 : r < 8
  · rw [show (A.envAt k g st.data).regions = A.regions g from rfl, regions_preTab hA hrs' hl h8] at hr
    obtain ⟨-, hmap, hno⟩ := he.regions_clean hr
    exact ⟨hno i hi, hmap i hi⟩
  · rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hrs,
      rs0_eq] at hr
    rcases (show r = 8 ∨ 9 ≤ r by omega) with rfl | h9
    · simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [h93]
      obtain ⟨hrd, hmap⟩ := red_rd he hi
      exact ⟨fun ho ↦ rd_notOutT he hrd (.inl ho), hmap⟩
    · have hlen : (rs0 ++ [(93, 16)]).length ≤ r := by rw [rs0_eq]; simp only [List.length_cons, List.length_append, List.length_nil]; omega
      rw [← rs0_eq, List.getElem?_eq_none hlen] at hr
      cases hr

/-- The table's alignment at a table cut (`alignFact 8 16`). -/
theorem align8Tab (he : Entry c) {env : Env}
    (h8 : env.regions[8]? = some (addrOf redLabel, 16)) :
    ((alignFact 8 16).1.eval env).toNat < (alignFact 8 16).2 := by
  show (BinOp.apply .and .W64 ((Sym.ptr 8 ((0 : Nat) : Int)).eval env)
    (BitVec.ofNat 64 15)).toNat < 1
  rw [eval_ptr h8 0, BitVec.add_zero]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
  rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    he.t220.2]
  decide

end

/-! ## The states -/

public section

variable [Kraken.Labels]

/-- **After `duplex`** (`c1608`): the accumulators freed, the transcript's sponge `duplexed`, four
scalars having waited, no grind's challenge, region `8` the table. -/
structure P1608 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  pa : PAcc c (duplexed (sp1 c)) g d
  four : (sp1 c).pending.length = 4
  ground : (sp1 c).ground = none
  tab : g 93 = addrOf redLabel

end

/-! ## The steps -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **After `duplex`** (`c1608`): the count reloaded, `0`, at `c1610`. -/
theorem c1608_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1608 (P1608 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1610 (P1610 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨cW, cWm⟩ := w1608_ok
  have hP := hA.p
  have h3 := base3 hA tabRs_pre rfl
  refine At2.walk hp hA w1608 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ ⟨_,
    edge_stepTab (B := c1610) (PB := P1610 c) he hA rfl tabRs_pre rfl hm hpc cW e1610b e1610b_cov
      (by decide) rfl rfl rfl rfl rfl ((gOf_keep (by decide)).trans hP.tab)
      fun hk hs hdf ↦ ?_⟩, trivial⟩
  have hpre : preAbs (sp1 c) = duplexed (sp1 c) := by simp only [preAbs, hP.four, ↓reduceIte]
  have hcount : (c1608.envAt k g st.data).load 3 232 8 = BitVec.ofNat 64 0 := by
    rw [load_count (s := duplexed (sp1 c)) (by rw [Env.base_eq h3]; exact hP.pa.fsAt),
      duplexed_pending]
    rfl
  refine ⟨?_, ?_, ?_, hP.ground, (gOf_keep (by decide)).trans hP.tab⟩
  · rw [hpre]
    refine (hP.pa.keep he hk hs (fun p hp ↦ hp) (mu_walk he hA rfl hm cWm)
      (hdf.trans hP.pa.k.df)).congr fun i hi _ ↦ gOf_keep fun q hq ↦ ?_
    simp only [σCount, List.mem_singleton] at hq
    subst hq
    simp only
    omega
  · show ((regOf w1608.S0 .rdi).eval (c1608.envAt k g st.data)).toNat = _
    rw [w1610_rdi.2, hpre, duplexed_pending]
    exact congrArg BitVec.toNat hcount
  · rw [hpre, duplexed_pending]; decide

/-- **`.LBB220_288`** (`c1598`): a grind's challenge waiting panics; four scalars waiting,
`duplex` (`c1608`, then `c1610`); else `c1610`. -/
theorem c1598_step (hp : Placed WitnessProve.code k) (he : Entry c) (hD : DuplexSpec)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1598 (P1598 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1610 (P1610 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨r16, cWm1, cWm2⟩ := w1598_mu
  obtain ⟨r8, rdi8, rsi8, cW1, cW2⟩ := w1598_ok
  have hP := hA.p
  let env := c1598.envAt k g st.data
  have hb0 := region0 hA rfl
  have hr3 := base3 hA tabRs_pre rfl
  have h3 : env.base 3 = reg c.m0 .rdx := Env.base_eq hr3
  have hfs : FsAt env.mem0 (env.base 3) (sp1 c) := by rw [h3]; exact hP.pa.fsAt
  have hcount : env.load 3 232 8 = BitVec.ofNat 64 (sp1 c).pending.length := load_count hfs
  have hle4 := fsAt_count_le hfs
  refine At2.walk hp hA w1598 ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r16 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- fewer than four scalars waiting
    have h4 := ne_of_cmpNot hc.1
    have h0 := eq_of_cmpNot hc.2.1
    have hgr : (sp1 c).ground = none := ground_none_of_load hfs h0
    have hn4 : (sp1 c).pending.length ≠ 4 := fun he4 ↦ h4 (by
      show env.load 3 232 8 = _; rw [hcount, he4])
    have hpre : preAbs (sp1 c) = sp1 c := by simp only [preAbs, hn4, ↓reduceIte]
    refine .done _ (.inr ⟨_, edge_stepTab (B := c1610) (PB := P1610 c) he hA rfl tabRs_pre rfl hm
      hpc cW1 e1610a e1610a_cov (by decide) rfl rfl rfl rfl rfl ((gOf_keep (by decide)).trans hP.tab)
      fun hk hs hdf ↦ ?_⟩)
    refine ⟨?_, ?_, by rw [hpre]; omega, hgr, (gOf_keep (by decide)).trans hP.tab⟩
    · rw [hpre]
      refine (hP.pa.keep he hk hs (fun p hp ↦ hp) (mu_walk he hA rfl hm cWm1)
        (hdf.trans hP.pa.k.df)).congr fun i hi _ ↦ gOf_keep fun q hq ↦ ?_
      simp only [σCount, List.mem_singleton] at hq
      subst hq
      simp only
      omega
    · show ((regOf w1598.S1 .rdi).eval env).toNat = _
      rw [w1610_rdi.1, hpre]
      show (env.load 3 232 8).toNat = _
      rw [hcount, toNat_ofNat_lt (by omega)]
  · -- four scalars waiting: `duplex`
    have h4 := eq_of_cmpNot hc.1
    have h0 := eq_of_cmpNot hc.2.1
    have hgr : (sp1 c).ground = none := ground_none_of_load hfs h0
    have h4' : (sp1 c).pending.length = 4 := by
      have : env.load 3 232 8 = BitVec.ofNat 64 4 := h4
      rw [hcount] at this
      have := congrArg BitVec.toNat this
      rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by decide)] at this
      exact this
    obtain ⟨h1, h2, h3', h4n, hn, hS⟩ := he.rsp_toNat
    have hS296 : 296 ≤ c.S := dupStack_le he
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk01 : KeptRel (rtRel (RelC c)) c.m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hs1 := hm.sameOutside_within hA.wf cW2
    have hpa1 : PAcc c (sp1 c) g st1.data :=
      hP.pa.keep he hk1 hs1 (fun p hp ↦ lim0_stack he hb0 hp) (mu_walk he hA rfl hm cWm2)
        (hm.df.trans hP.pa.k.df)
    obtain ⟨⟨lines, σc, hrun1⟩, -, -⟩ := hpa1.run
    have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ r8]
      show env.base 0 + BitVec.ofInt 64 8 = _
      rw [Env.base_eq hb0]
      exact sub_add_8 _
    have hrs1 : (rspOf st1.data).toNat = (rspOf c.m0).toNat - 2000 := by
      rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
        BitVec.toNat_ofNat]
    have hrdi : reg st1.data .rdi = c.base + BitVec.ofNat 64 592 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rdi8]
      show env.base 0 + BitVec.ofInt 64 592 = _
      rw [Env.base_eq hb0]
      rfl
    have hrsi : reg st1.data .rsi = reg c.m0 .rdx := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rsi8]
      show env.base 3 + BitVec.ofInt 64 0 = _
      rw [h3]
      exact BitVec.add_zero _
    have hout : (reg st1.data .rdi).toNat = (rspOf c.m0).toNat - 2008 + 592 := by
      rw [hrdi, toNat_add_ofNat _ _ (by omega), h4n]
    obtain ⟨hnwL, hstkL, -, hpwL⟩ := he.apartRest
    obtain ⟨-, nw3, -, a3, -⟩ := he.apart3
    have hrc_nw : NoWrap rcAddr rcSize := hnwL _ (.head _)
    have hrc_st : Apart c.lo (c.n + 8) rcAddr rcSize := hstkL _ (.head _)
    have hrc_ps : Apart rcAddr rcSize (reg c.m0 .rdx) psSize :=
      (List.pairwise_cons.mp hpwL).1 _ (.head _)
    unfold NoWrap at hrc_nw nw3
    unfold Apart at hrc_st hrc_ps a3
    rw [h3'] at hrc_st a3
    have hst : (rspOf st1.data - BitVec.ofNat 64 duplexStack).toNat =
        (rspOf c.m0).toNat - 2296 := by
      have hle : (BitVec.ofNat 64 duplexStack).toNat ≤ (rspOf st1.data).toNat := by
        rw [BitVec.toNat_ofNat, hrs1]; simp only [duplexStack]; omega
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ hle, BitVec.toNat_ofNat, hrs1]
      simp only [duplexStack]
      omega
    have hpre : DuplexPre (sp1 c) st1.data := by
      refine ⟨hm.df.trans hP.pa.k.df,
        ProverX64V3Clmul.Runtime.StackOk.mono (hrun1.rtPre he hr1).1 (dupStack_le he), hrun1.rcAt he,
        by rw [hrsi]; exact hrun1.ps.1, fun i hi ↦ ?_, ?_, ?_⟩
      · rw [hrdi, add_add_ofNat]
        exact hk01.getRt (he.stack_not_rel (he.frame_stack (by simp only [scalarSize] at hi; omega))) (he.stack_mapped (he.frame_stack (by simp only [scalarSize] at hi; omega)))
      · intro r hr
        simp only [stackRegion, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> unfold NoWrap <;> simp only
        · rw [hst]; simp only [duplexStack]; omega
        · omega
        · rw [hrsi]; simp only [stateSize, psSize] at nw3 ⊢; omega
        · rw [hout]; simp only [scalarSize]; omega
      · have hR := h1
        have hn' := hn
        have A12 : Apart (rspOf st1.data - BitVec.ofNat 64 duplexStack) (duplexStack + 8)
            rcAddr rcSize := by
          unfold Apart; rw [hst]; simp only [duplexStack, rcSize] at hrc_st ⊢; omega
        have A13 : Apart (rspOf st1.data - BitVec.ofNat 64 duplexStack) (duplexStack + 8)
            (reg st1.data .rsi) stateSize := by
          unfold Apart; rw [hst, hrsi]; simp only [duplexStack, stateSize, psSize] at a3 ⊢; omega
        have A14 : Apart (rspOf st1.data - BitVec.ofNat 64 duplexStack) (duplexStack + 8)
            (reg st1.data .rdi) scalarSize := by
          unfold Apart; rw [hst, hout]; simp only [duplexStack, scalarSize]; omega
        have A23 : Apart rcAddr rcSize (reg st1.data .rsi) stateSize := by
          unfold Apart; rw [hrsi]; simp only [stateSize, psSize, rcSize] at hrc_ps ⊢; omega
        have A24 : Apart rcAddr rcSize (reg st1.data .rdi) scalarSize := by
          unfold Apart; rw [hout]; simp only [scalarSize, rcSize] at hrc_st ⊢; omega
        have A34 : Apart (reg st1.data .rsi) stateSize (reg st1.data .rdi) scalarSize := by
          unfold Apart; rw [hrsi, hout]; simp only [stateSize, psSize, scalarSize] at a3 ⊢; omega
        refine .cons ?_ (.cons ?_ (.cons ?_ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)))
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · exact A12
          · exact A13
          · exact A14
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact A23
          · exact A24
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          subst hr
          exact A34
    have hk01' := hk01
    refine (At2.call hA hm hpc (hD (sp1 c)) hpre rfl (σ := []) (res := []) (resM := [])
      (p := 9) (lim := lim0) (clim := duplexLim) (cp := []) (Rc := RcOf c env) e1608
      fun st2 hq ↦ ?_).bind fun _ h ↦ (c1608_step hp he h).mono fun _ h ↦ .inr h
    obtain ⟨-, hfs2, hsame, hsv, hdf2⟩ := hq
    rw [hrsi] at hfs2
    have hgg : gC [] [] [] env st2.data = g := rfl
    -- what `duplex` writes
    have hW : ∀ p, (InRange (reg st1.data .rsi) stateSize p ∨
        InRange (reg st1.data .rdi) scalarSize p ∨ scratch st1.data duplexStack p) →
        scratchRet c.m0 c.n p ∨ InRange (reg c.m0 .rdx) stateSize p := fun p hp ↦ by
      rcases hp with hp | hp | hp
      · rw [hrsi] at hp; exact .inr hp
      · left
        rw [inRange_iff (show (reg st1.data .rdi).toNat + scalarSize ≤ 2 ^ 64 by rw [hout]; simp only [scalarSize]; omega), hout] at hp
        rw [he.stack_iff, h3']
        simp only [scalarSize] at hp
        omega
      · left
        rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (show duplexStack ≤ (rspOf st1.data).toNat by rw [hrs1]; simp only [duplexStack]; omega),
          hrs1] at hp
        rw [he.stack_iff, h3']
        simp only [duplexStack] at hp
        omega
    have hmu : AgreeOn st1.data.dmem st2.data.dmem (BitVec.ofNat 64 (fr c 1560)) 384 :=
      AgreeOn.of_get fun i hi ↦ hsame _ fun hx ↦ by
        rw [ofNat_fr, add_add_ofNat] at hx
        have hq : (c.base + BitVec.ofNat 64 (1560 + 16 + i)).toNat =
            (rspOf c.m0).toNat - 2008 + (1576 + i) := by
          rw [toNat_add_ofNat _ _ (by omega), h4n]
        rcases hx with hx | hx | hx
        · rw [hrsi] at hx
          exact not_inRange_of_apart he.frame_apart.2 (by unfold NoWrap; omega) he.apart3.2.1
            (Nat.lt_of_lt_of_le hx (by decide)) (inRange_of_lt _ (by omega))
        · rw [inRange_iff (show (reg st1.data .rdi).toNat + scalarSize ≤ 2 ^ 64 by rw [hout]; simp only [scalarSize]; omega), hout, hq] at hx
          simp only [scalarSize] at hx
          omega
        · rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (show duplexStack ≤ (rspOf st1.data).toNat by rw [hrs1]; simp only [duplexStack]; omega),
            hrs1, hq] at hx
          omega
    refine ⟨callEff_rt he hA rfl hrun1 hr1 List.mem_cons_self
        (Wx := fun p ↦ InRange (reg st1.data .rsi) stateSize p ∨
          InRange (reg st1.data .rdi) scalarSize p) (fun p hp ↦ .inl ?_)
        (fun p hp ↦ .inl (regByteTab he hA rfl rfl hP.tab hp))
        (Gr := fun _ ↦ False) (fun p _ h ↦ hsv.2 p h)
        (hsame.mono fun p hp ↦ ?_) hsv.1 _ _,
      fun q hq ↦ (by cases hq), fresh2_none (by decide), fun q hq ↦ (by cases hq),
      fun q hq ↦ ?_, fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) e1608_cov
        (H' := NoH _) (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h), ?_⟩
    · -- `duplex`'s writes: the transcript's state, the frame's `out`
      rcases hp with hp | hp
      · rw [hrsi, inRange_iff (show (reg c.m0 .rdx).toNat + stateSize ≤ 2 ^ 64 by simp only [stateSize, psSize] at nw3 ⊢; omega)] at hp
        exact ⟨(3, 0, 240), by simp, _, 288, hr3, by simp only; omega,
          by simp only [stateSize] at hp ⊢; omega⟩
      · rw [inRange_iff (show (reg st1.data .rdi).toNat + scalarSize ≤ 2 ^ 64 by rw [hout]; simp only [scalarSize]; omega), hout] at hp
        exact ⟨(0, 592, 616), by simp, c.base, 2016, hb0,
          by simp only; rw [h4n]; simp only [scalarSize] at hp; omega,
          by simp only; rw [h4n]; simp only [scalarSize] at hp; omega⟩
    · rcases hp with hp | hp | hp
      · exact .inr (.inr (.inl (.inl hp)))
      · exact .inr (.inr (.inl (.inr hp)))
      · refine .inr (.inl ?_)
        rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (show duplexStack ≤ (rspOf st1.data).toNat by rw [hrs1]; simp only [duplexStack]; omega)]
          at hp
        rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (show c.S ≤ (rspOf st1.data).toNat by rw [hrs1]; omega)]
        simp only [duplexStack] at hp
        omega
    · simp only [c1608, tableE, base, List.mem_cons, List.not_mem_nil,
        or_false, List.cons_append, List.nil_append] at hq
      rcases hq with rfl | rfl
      · refine align0 he ?_
        show (c1608.regions (gC [] [] [] env st2.data))[0]? = _
        rw [hgg, Cut.regions_get]
        show some (g 17, 2016) = _
        rw [hA.fixed.base_eq]
      · refine align8Tab he ?_
        show (c1608.regions (gC [] [] [] env st2.data))[8]? = _
        rw [hgg, Cut.regions_get, show c1608.rs = rs0 ++ [(93, 16)] from rfl, rs0_eq, ← hP.tab]
        rfl
    · rw [hgg]
      exact ⟨hpa1.state he hsv.2 hsame hW hfs2 hmu hdf2, h4', hgr, hP.tab⟩

/-- **`1590 → 1610`**: the accumulators freed, `duplex` if four scalars wait. -/
theorem add_free {H : Call → Prop} (hH : ∀ c, H c → FreeSpec c.rt c.S ∧ DuplexSpec) :
    AddFreeStmt H := fun hp he hHc hA ↦
  (c1590_step hp he (hH _ hHc).1 hA).bind fun _ ⟨_, h⟩ ↦ c1598_step hp he (hH _ hHc).2 h

end

#guard_axioms add_free

end ProverX64V3Clmul.KeccakGkr.Prove
