module

public import ProverAsm.Layout.FillJob.Jump.RowStepsL

/-!
# `JUMP`'s row loop: the steps at both tables' loads

At a lookup's `cT` both tables' words are loaded; the walk calls `verifier::field::clmul` (`ClmulSpec`) on them and
returns at the lookup's `cM` with their carry-less product in RAX and RDX (`to_M`). The two words lie in `TABLES`'
buffers, off the start's stack (`LkFact .T`), so apart from `clmul`'s stack. The edges' ghosts are the checks
`lk_cT_0` of `Jump.Walks`.
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Contract.Layout.FillJobJump (code frameSize bufOff)
open ProverAsm.Bus.X64.LayoutTables (ClmulSpec clmulLabel)
open ProverAsm.Model.Witness.Tables (Buf)

@[expose] public section

/-- The ghosts after `clmul`'s call, but its results', are the leaf's. -/
theorem gC_clmul [Kraken.Labels] (σ : List (Nat × Sym)) (env : Env) (d : MachineData) {x : Nat} (h0 : x ≠ 100)
    (h2 : x ≠ 102) : gC σ [(.rax, 100), (.rdx, 102)] [] env d x = gOf σ env x := by
  simp [gC, gOf, Ne.symm h0, Ne.symm h2]

theorem slotG_ne (s : Nat) : slotG s ≠ 100 ∧ slotG s ≠ 102 := by
  unfold slotG
  split <;> decide

theorem pendOf_M_ne {i : Nat} {p : Nat × Nat} (hp : p ∈ pendOf i .M) : p.1 ≠ 100 ∧ p.1 ≠ 102 := by
  have h5 : ∀ q ∈ pend5, q.1 ≠ 100 ∧ q.1 ≠ 102 := by decide
  rcases i with _ | i
  · exact h5 p hp
  · simp only [pendOf] at hp
    split at hp
    · exact h5 p hp
    · simp at hp

theorem lkKeep_ne : ∀ x ∈ lkKeep, x ≠ 100 ∧ x ≠ 102 := by decide

section
variable [Host] {k : Nat} {J : Job}

/-- **The buffer after a call** entered at the frame's base with `Sc + 8 ≤ S` bytes of stack: the callee writes
only its stack, below the frame. -/
theorem buf_call (hJ : Start J) {Sc : Nat} (hSc : Sc + 8 ≤ J.S) {d1 d2 : MachineData}
    (hrsp1 : rspOf d1 = Fragment.fragBase J.m0) (hso : SameOutside d1.dmem d2.dmem (scratch d1 Sc)) {buf : Buf 14}
    (hb : J.BufIs d1 buf) : J.BufIs d2 buf := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  have hS := hpre.2.2.2.2.1
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfnw := hJ.frame_noWrap
  intro cc hcc kk hkk u hu
  have hk32 : kk < 32 := hkk
  have hfb := Fragment.fragBase_toNat (m := J.m0) (by have := hS.1; have := hJ.s8; omega)
  rw [hso _ fun h => (scratch_below hrsp1 hSc hS.1 hnw h).2 ?_]
  · exact hb cc hcc kk hkk u hu
  unfold InFrameB
  unfold NoWrap at hfnw hnw
  rw [inRange_iff hfnw, hfb, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [bufOff, frameSize] at hnw ⊢
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have := hS.1
  have := hJ.s8
  omega

/-- **`Common` after a call** entered at the frame's base with `Sc + 8 ≤ S` bytes of stack, writing only its stack
and keeping the direction flag, the ghosts `keepG` kept. -/
theorem common_call (hJ : Start J) {Sc : Nat} (hSc : Sc + 8 ≤ J.S) {d1 d2 : MachineData}
    (hrsp1 : rspOf d1 = Fragment.fragBase J.m0) {g : Nat → BitVec 64} (hC : Common J g d1) (hk : Kept d1.dmem d2.dmem)
    (hso : SameOutside d1.dmem d2.dmem (scratch d1 Sc)) (hdf : d2.df = d1.df) {g' : Nat → BitVec 64}
    (hg : ∀ x ∈ keepG, g' x = g x) : Common J g' d2 := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  have hS := hpre.2.2.2.2.1
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨⟨σ1, hrt⟩, hdf1, hkg⟩ := hC
  refine ⟨⟨σ1, hrt.frame hk hso fun p hp => ?_⟩, hdf.trans hdf1, fun x hx => (hg x hx).trans (hkg x hx)⟩
  obtain ⟨hoff, hsome, hT, hbl⟩ := stack_byte hpre hJ.s8 (scratch_below hrsp1 hSc hS.1 hnw hp).1
  exact ⟨hrt.offRt hoff hsome, hT, hrt.not_blocks hoff hsome hbl, hsome⟩

/-- **`clmul`'s call from a lookup's two tables' load cut** `lkCut i .T` to the cut after it, `lkCut i .M`: RAX and
RDX the carry-less product of the two words, given the ghosts the call keeps (`R`, with `lkKeep`) and the lookups
done, cells read and indices needed after it. -/
theorem to_M {Sc : Nat} (hcl : ClmulSpec Sc) (hSc : Sc + 8 ≤ J.S) (hJ : Start J) {i : Nat}
    (hcA : TCut (lkCut i .T)) (hborn : (lkCut i .T).born = [13, 14]) (hcB : LoopCut (lkCut i .M))
    (hlen : (lkCut i .M).rs.length = 13) (hals : (lkCut i .M).aliases = [(.var 200, 11, 0)])
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k J.m0 8 J.Out H0 (lkCut i .T) (LkAt J i .T) g st)
    {S : SState} (hm : Match ((lkCut i .T).envAt k g st.data) S st1.data)
    (hpc : Stop.Ok ((lkCut i .T).envAt k g st.data) k st1 (.call clmulLabel (lkCut i .M).i))
    (hok : callOk2 (mkσ edgeCap [100, 102] (lkCut i .T) (lkCut i .M) S) [(.rax, 100), (.rdx, 102)] []
      (lkCut i .T) (lkCut i .M) 13 S dirtyAll [] [] = true)
    {R : List (Nat × Nat)} (hR : svIs (mkσ edgeCap [100, 102] (lkCut i .T) (lkCut i .M) S) (ren R) = true)
    (hrdi : S.reg .rdi = some (.load 13 0 8)) (hrsi : S.reg .rsi = some (.load 14 0 8))
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hwb : writesWithin S [(0, 0, bufOff + 8)] = true)
    (hkR : lkKeep.all (fun x => (x, x) ∈ R) = true) {j : Nat} (hRI : RowIn J j g st.data)
    (hF : LkFact J j i .T g st.data)
    (hD : Done J j i (gOf (mkσ edgeCap [100, 102] (lkCut i .T) (lkCut i .M) S) ((lkCut i .T).envAt k g st.data)))
    (hCl : Cells J j (if i < 5 then 1 else 3)
      (gOf (mkσ edgeCap [100, 102] (lkCut i .T) (lkCut i .M) S) ((lkCut i .T).envAt k g st.data)))
    (hPd : Pend J j (pendOf i .M)
      (gOf (mkσ edgeCap [100, 102] (lkCut i .T) (lkCut i .M) S) ((lkCut i .T).envAt k g st.data))) :
    Eventually (step1 Host.exe) (fun st2 => At2 k J.m0 8 J.Out H0 (lkCut i .M) (LkAt J i .M)
      (gC (mkσ edgeCap [100, 102] (lkCut i .T) (lkCut i .M) S) [(.rax, 100), (.rdx, 102)] []
        ((lkCut i .T).envAt k g st.data) st2.data) st2) st1 := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  set σ := mkσ edgeCap [100, 102] (lkCut i .T) (lkCut i .M) S with hσ
  set E := (lkCut i .T).envAt k g st.data with hE
  have hwf : writesWithin S [(0, 0, frameSize + 8)] = true :=
    writesWithin_widen hwb le_rfl (show bufOff + 8 ≤ frameSize + 8 by decide)
  have e : ∀ d x, x ≠ 100 → x ≠ 102 → gC σ [(.rax, 100), (.rdx, 102)] [] E d x = gOf σ E x :=
    fun d x h0 h2 => gC_clmul σ E d h0 h2
  have ek : ∀ d, ∀ x ∈ lkKeep, gC σ [(.rax, 100), (.rdx, 102)] [] E d x = g x := fun d x hx =>
    (e d x (lkKeep_ne x hx).1 (lkKeep_ne x hx).2).trans
      (gOf_ren_at hR (of_decide_eq_true (List.all_eq_true.mp hkR x hx)))
  have hC := hRI.1.1
  have hr0 := Fragment.region0 hA hcA.r0 st.data
  have hfnw := hJ.frame_noWrap
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have hC1 : Common J g st1.data := common_leaf_pre hpre hJ.s8 hA hcA.r0 hC hm hwf fun _ _ => rfl
  have hstk := hpre.2.2.2.2.1
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrsp1 : rspOf st1.data = Fragment.fragBase J.m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hr0]
    exact BitVec.add_zero _
  have hbelow : ∀ p, scratch st1.data Sc p → scratch J.m0 J.S p ∧ ¬ InFrameB J.m0 frameSize p :=
    fun p h => scratch_below hrsp1 hSc hstk.1 hnw h
  obtain ⟨w1, w2, hL1, hL2, hkm, hns⟩ := hF
  -- `clmul`'s tables at the call, as at the start
  have hrd : ∀ q, FillReads .jump J.y J.a q → ¬ T56 q → st1.data.dmem.get? q = J.m0.dmem.get? q := fun q hq hT =>
    (hm.sameOutside_within hA.wf hwf q fun h => not_fillJ_of_frame hpre hJ.s8
      (Fragment.inFrag_of_inLim hr0 hfnw (by decide) h) (fillJ_of_reads hq)).trans
      (reads_same_pre hpre hJ.s8 hA hcA.r0 hcA.r5 hcA.dirty h22 hq hT)
  have hcR : ∀ c ∈ ProverAsm.Statement.Bus.clmulRodata, ∀ j < c.2.length,
      InRegions (fillEnvRegions .jump J.y ++ fillRodata) ((Kraken.label! c.1).toBitVec + BitVec.ofNat 64 j) :=
    fun c hc j hj => clmul_rodata ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, inRange_off _ hj⟩
  have hb : ∀ c ∈ ProverAsm.Statement.Bus.clmulRodata, ∀ j < c.2.length,
      st1.data.dmem.get? ((Kraken.label! c.1).toBitVec + BitVec.ofNat 64 j) =
        J.m0.dmem.get? ((Kraken.label! c.1).toBitVec + BitVec.ofNat 64 j) := fun c hc j hj =>
    hrd _ (.inl (hcR c hc j hj)) (Rd.not_t56 hJ (.inl (hcR c hc j hj)))
  have hR0 : ∀ d, ((lkCut i .M).envAt k (gC σ [(.rax, 100), (.rdx, 102)] [] E d) d).regions[0]? =
      E.regions[0]? := fun d => by
    show ((lkCut i .M).regions _)[0]? = ((lkCut i .T).regions g)[0]?
    rw [Cut.regions_get, Cut.regions_get, hcB.r0, hcA.r0, Option.map_some, Option.map_some, ek d 17 (by decide)]
  have hR5 : ∀ d, ((lkCut i .M).envAt k (gC σ [(.rax, 100), (.rdx, 102)] [] E d) d).regions[5]? =
      E.regions[5]? := fun d => by
    show ((lkCut i .M).regions _)[5]? = ((lkCut i .T).regions g)[5]?
    rw [Cut.regions_get, Cut.regions_get, hcB.r5, hcA.r5, Option.map_some, Option.map_some, ek d 22 (by decide)]
  refine clmulCall_step hcl hSc hstk hnw (tablesAt_of_pre hpre clmulRodata_sub (by decide)) hA hcA.r0 hm hpc hrsp
    rfl hok hb ?_ (fun _ _ => fresh2_none (by rw [hlen])) ?_ ?_ ?_ ?_
  · -- every region of the cut apart from `clmul`'s stack: the two words off the start's stack
    intro r b n hr u hu hs
    rcases (show r = 13 ∨ r = 14 ∨ r ∉ (lkCut i .T).born by rw [hborn]; simp; omega) with rfl | rfl | hnb
    · have h13 : E.regions[13]? = some (g 35, 8) := by
        show ((lkCut i .T).regions g)[13]? = _
        rw [Cut.regions_get, hcA.r13, Option.map_some]
      rw [h13, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact (hns u hu).1 (hbelow _ hs).1
    · have h14 : E.regions[14]? = some (g 36, 8) := by
        show ((lkCut i .T).regions g)[14]? = _
        rw [Cut.regions_get, hcA.r14, Option.map_some]
      rw [h14, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact (hns u hu).2 (hbelow _ hs).1
    · exact hA.outer r b n hr hnb u hu (scratch_outB hrsp1 hSc hstk.1 hnw hs)
  · intro st2 _ q hq
    rw [hals, List.mem_singleton] at hq
    subst hq
    exact alias_keep hA hcA.al hcA.r11 hcB.r11 (ek _ 33 (by decide))
      (by rw [eval_var_envAt, eval_var_envAt, ek _ 200 (by decide)])
  · intro st2 _
    exact bounds_row hA hcA.bounds hcB.bounds hcA.r0 hcB.r0 hcA.r9 hcB.r9 (ek _ 27 (by decide))
      (ek _ 17 (by decide)) (ek _ 26 (by decide))
  · intro d q h
    left
    rw [hcB.dirty]
    rcases h with h | h
    · rw [hcA.dirty] at h
      obtain ⟨r, hr, b, sz, hb, h1, h2⟩ := h
      have hr' : r ∈ dirtyAll := by simpa only [List.append_nil, List.mem_append, or_self] using hr
      refine ⟨r, hr', b, sz, ?_, h1, h2⟩
      simp only [dirtyAll, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · rw [hR0]; exact hb
      · rw [hR5]; exact hb
    · exact h.elim
  · -- the facts after the call
    intro st2 hq
    obtain ⟨hsv, hrax, hrdx, hso, hdf2⟩ := hq
    have hC2 : Common J (gC σ [(.rax, 100), (.rdx, 102)] [] E st2.data) st2.data :=
      common_call hJ hSc hrsp1 hC1 hsv.2 hso hdf2 fun x hx => ek _ x (by simp [lkKeep, hx])
    have hbuf : ∀ buf, J.BufIs st.data buf → J.BufIs st2.data buf := fun buf hb =>
      buf_call hJ hSc hrsp1 hso (buf_leaf0 hJ hcA.toRowCut hA hm hwb hb)
    have er : ∀ x ∈ rowG, gC σ [(.rax, 100), (.rdx, 102)] [] E st2.data x = g x := fun x hx => ek _ x (by
      simp only [lkKeep, List.cons_append, List.mem_cons, List.mem_append]
      exact .inr (.inl (.inr hx)))
    have hdi : reg st1.data .rdi = w1 := (hm.regs .rdi _ hrdi).trans (load13 hcA.r13 hL1)
    have hsi : reg st1.data .rsi = w2 := (hm.regs .rsi _ hrsi).trans
      (load8_of_bytes fun u hu => by rw [base_envAt hcA.r14, Nat.zero_add]; exact hL2 u hu)
    refine ⟨j, rowIn_move hRI er hC2 hbuf,
      fun s hs => (e _ _ (slotG_ne s).1 (slotG_ne s).2).trans (hD s hs),
      ⟨fun h => (e _ 228 (by decide) (by decide)).trans (hCl.1 h),
        fun h => (e _ 227 (by decide) (by decide)).trans (hCl.2.1 h),
        fun h => (e _ 201 (by decide) (by decide)).trans (hCl.2.2 h)⟩,
      fun p hp => (e _ p.1 (pendOf_M_ne hp).1 (pendOf_M_ne hp).2).trans (hPd p hp), w1, w2, ?_, ?_, hkm⟩
    · show reg st2.data .rax = _
      rw [hrax, hdi, hsi]
    · show reg st2.data .rdx = _
      rw [hrdx, hdi, hsi]

/-- The ghost 27 after `clmul`'s call, renamed. -/
theorem gC_27 {σ : List (Nat × Sym)} {R : List (Nat × Nat)} (h : svIs σ (ren R) = true) (h27 : (27, 27) ∈ R)
    {c : Cut2} {kk : Nat} {g : Nat → BitVec 64} {d d' : MachineData} :
    gC σ [(.rax, 100), (.rdx, 102)] [] (c.envAt kk g d) d' 27 = g 27 :=
  (gC_clmul σ _ d' (by decide) (by decide)).trans (gOf_ren_at h h27)

/-- **`cT0`'s step**: `clmul`'s call, to `cM0`. -/
theorem step_cT0 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hcl : ClmulSpec Sc) (hSc : Sc + 8 ≤ J.S) :
    StepOk k J 10 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cT0 (LkAt J 0 .T) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  obtain ⟨r0, rdi, rsi, rsp, w⟩ := lk_cT0_0
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wT0 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact (to_M (i := 0) hcl hSc hJ tc_cT0 rfl loop_cM0 rfl rfl hA hm hpc edge_cT0_cM0_0 r0 rdi rsi rsp w
    (by decide) hRI hF
    (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide))
    (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r0 h) (by decide))
    (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))).mono fun _ h => .inr ⟨11, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gC_27 r0 (by decide)) (by decide)
        (by decide)⟩

/-- **`cT1`'s step**: `clmul`'s call, to `cM1`. -/
theorem step_cT1 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hcl : ClmulSpec Sc) (hSc : Sc + 8 ≤ J.S) :
    StepOk k J 15 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cT1 (LkAt J 1 .T) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  obtain ⟨r0, rdi, rsi, rsp, w⟩ := lk_cT1_0
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wT1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact (to_M (i := 1) hcl hSc hJ tc_cT1 rfl loop_cM1 rfl rfl hA hm hpc edge_cT1_cM1_0 r0 rdi rsi rsp w
    (by decide) hRI hF
    (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide))
    (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r0 h) (by decide))
    (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))).mono fun _ h => .inr ⟨16, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gC_27 r0 (by decide)) (by decide)
        (by decide)⟩

/-- **`cT2`'s step**: `clmul`'s call, to `cM2`. -/
theorem step_cT2 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hcl : ClmulSpec Sc) (hSc : Sc + 8 ≤ J.S) :
    StepOk k J 20 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cT2 (LkAt J 2 .T) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  obtain ⟨r0, rdi, rsi, rsp, w⟩ := lk_cT2_0
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wT2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact (to_M (i := 2) hcl hSc hJ tc_cT2 rfl loop_cM2 rfl rfl hA hm hpc edge_cT2_cM2_0 r0 rdi rsi rsp w
    (by decide) hRI hF
    (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide))
    (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r0 h) (by decide))
    (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))).mono fun _ h => .inr ⟨21, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gC_27 r0 (by decide)) (by decide)
        (by decide)⟩

/-- **`cT3`'s step**: `clmul`'s call, to `cM3`. -/
theorem step_cT3 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hcl : ClmulSpec Sc) (hSc : Sc + 8 ≤ J.S) :
    StepOk k J 25 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cT3 (LkAt J 3 .T) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  obtain ⟨r0, rdi, rsi, rsp, w⟩ := lk_cT3_0
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wT3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact (to_M (i := 3) hcl hSc hJ tc_cT3 rfl loop_cM3 rfl rfl hA hm hpc edge_cT3_cM3_0 r0 rdi rsi rsp w
    (by decide) hRI hF
    (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide))
    (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r0 h) (by decide))
    (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))).mono fun _ h => .inr ⟨26, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gC_27 r0 (by decide)) (by decide)
        (by decide)⟩

/-- **`cT4`'s step**: `clmul`'s call, to `cM4`. -/
theorem step_cT4 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hcl : ClmulSpec Sc) (hSc : Sc + 8 ≤ J.S) :
    StepOk k J 30 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cT4 (LkAt J 4 .T) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  obtain ⟨r0, rdi, rsi, rsp, w⟩ := lk_cT4_0
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wT4 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact (to_M (i := 4) hcl hSc hJ tc_cT4 rfl loop_cM4 rfl rfl hA hm hpc edge_cT4_cM4_0 r0 rdi rsi rsp w
    (by decide) hRI hF
    (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide))
    (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r0 h) (by decide))
    (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))).mono fun _ h => .inr ⟨31, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gC_27 r0 (by decide)) (by decide)
        (by decide)⟩

/-- **`cT5`'s step**: `clmul`'s call, to `cM5`. -/
theorem step_cT5 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hcl : ClmulSpec Sc) (hSc : Sc + 8 ≤ J.S) :
    StepOk k J 35 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cT5 (LkAt J 5 .T) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  obtain ⟨r0, rdi, rsi, rsp, w⟩ := lk_cT5_0
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wT5 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact (to_M (i := 5) hcl hSc hJ tc_cT5 rfl loop_cM5 rfl rfl hA hm hpc edge_cT5_cM5_0 r0 rdi rsi rsp w
    (by decide) hRI hF
    (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide))
    (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r0 h) (by decide))
    (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))).mono fun _ h => .inr ⟨36, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gC_27 r0 (by decide)) (by decide)
        (by decide)⟩

/-- **`cT6`'s step**: `clmul`'s call, to `cM6`. -/
theorem step_cT6 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hcl : ClmulSpec Sc) (hSc : Sc + 8 ≤ J.S) :
    StepOk k J 40 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cT6 (LkAt J 6 .T) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  obtain ⟨r0, rdi, rsi, rsp, w⟩ := lk_cT6_0
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wT6 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact (to_M (i := 6) hcl hSc hJ tc_cT6 rfl loop_cM6 rfl rfl hA hm hpc edge_cT6_cM6_0 r0 rdi rsi rsp w
    (by decide) hRI hF
    (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide))
    (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r0 h) (by decide))
    (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))).mono fun _ h => .inr ⟨41, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gC_27 r0 (by decide)) (by decide)
        (by decide)⟩

/-- **`cT7`'s step**: `clmul`'s call, to `cM7`. -/
theorem step_cT7 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hcl : ClmulSpec Sc) (hSc : Sc + 8 ≤ J.S) :
    StepOk k J 45 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cT7 (LkAt J 7 .T) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  obtain ⟨r0, rdi, rsi, rsp, w⟩ := lk_cT7_0
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wT7 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact (to_M (i := 7) hcl hSc hJ tc_cT7 rfl loop_cM7 rfl rfl hA hm hpc edge_cT7_cM7_0 r0 rdi rsi rsp w
    (by decide) hRI hF
    (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide))
    (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r0 h) (by decide))
    (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))).mono fun _ h => .inr ⟨46, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gC_27 r0 (by decide)) (by decide)
        (by decide)⟩

/-- **`cT8`'s step**: `clmul`'s call, to `cM8`. -/
theorem step_cT8 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hcl : ClmulSpec Sc) (hSc : Sc + 8 ≤ J.S) :
    StepOk k J 50 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cT8 (LkAt J 8 .T) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  obtain ⟨r0, rdi, rsi, rsp, w⟩ := lk_cT8_0
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wT8 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact (to_M (i := 8) hcl hSc hJ tc_cT8 rfl loop_cM8 rfl rfl hA hm hpc edge_cT8_cM8_0 r0 rdi rsi rsp w
    (by decide) hRI hF
    (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide))
    (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r0 h) (by decide))
    (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))).mono fun _ h => .inr ⟨51, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gC_27 r0 (by decide)) (by decide)
        (by decide)⟩

end

end

end ProverAsm.Layout.FillJob.Jump
