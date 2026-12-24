module

public import ProverX64V3Clmul.Ntt.Deep.Regions
public import ProverX64V3Clmul.Runtime.Common
public meta import ProverX64V3Clmul.Ntt.Deep.Walks

/-!
# `DeepPass::in_place`'s closure: the prologue

From the entry to the task loop's head at the claim's first task (`pro_c29`):
- the entry's walk returns at once only with no task, which a claim never has (`wEntry`'s first leaf);
- `to_c16`: `__tls_get_addr` on `SCRATCH`'s `tls_index`, called `160` bytes below the entry's RSP, so its
  scratch stack overlaps the frame's first `48` bytes (`callEff_rt`); the dispatcher's block of thread-local
  storage is ghost `36`, `e` ghost `20`;
- `c16_c17` to `c20_c29`: the regions' chain (the cell, `e`'s words, the captures, their targets), each step
  writing only the frame; at `c29` all the regions' ghosts are set (`Gh`) and the task is the claim's first.

At each cut the claim is at its start (`Run`): the frame's writes are its stack's (`run_stack`), the call's the
runtime's and its stack's (`run_rt0`).
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.DeepDeepPassClosure0
open ProverX64V3Clmul.Runtime (TlsGetAddrSpec.plt)
open ProverX64V3Clmul.Ntt.HandOver (inRange_base inRange_add' load_usize add_ofNat_zero ofNat_toNat')

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

namespace DCtx

variable (x : DCtx)

section
variable [Kraken.Labels]

/-- At `c16`, after `__tls_get_addr`: the first four base ghosts (`e` the fourth), the dispatcher's block of
thread-local storage (ghost `36`), the claim at its start. -/
def P16 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.GhN 4 g ∧ g 36 = x.tbs 0 ∧ x.Run x.c.start d

/-- At `c17`: and the cell (ghost `24`). -/
def P17 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.GhN 4 g ∧ g 36 = x.tbs 0 ∧ g 24 = x.cell0 ∧ x.Run x.c.start d

/-- At `c18`: `clp` and the view. -/
def P18 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.GhN 6 g ∧ g 36 = x.tbs 0 ∧ g 24 = x.cell0 ∧ x.Run x.c.start d

/-- At `c19`: the captures, the cell, the cell's `Vec` (ghost `41`). -/
def P19 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.GhN 8 g ∧ g 41 = x.cell0 + 8#64 ∧ x.Run x.c.start d

/-- At `c20`: the captures' targets. -/
def P20 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.GhN 17 g ∧ g 41 = x.cell0 + 8#64 ∧ x.Run x.c.start d

/-- **At the task loop's head**, task `t` (ghost `35`) of the claim's, the claim before it. -/
def PH (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.Gh g ∧ g 35 = BitVec.ofNat 64 t ∧ x.c.start ≤ t ∧ t < x.c.stop ∧ x.Run t d

end

end DCtx

end

public section

/-- A leaf's writes, from its edge's check. -/
theorem wi_edge {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState} {lim : List (Nat × Nat × Nat)}
    (h : edgeOk2 σ A B p S lim = true) : writesWithin S lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

namespace DCtx

variable [Host] {k : Nat} {x : DCtx}

/-- **The call of `__tls_get_addr`**: from the entry walk's call leaf to `c16`. -/
theorem to_c16 (hx : x.Ok) {tb : BitVec 64} (htls : TlsGetAddrSpec x.rt x.Sc tb) (hplt : PltJmp "__tls_get_addr")
    (htb : x.tbs 0 = tb) {st1 : MachineState}
    (hm : Match (entry.envAt k x.g0 x.m0) wEntry.S1 st1.data)
    (hpc : Stop.Ok (entry.envAt k x.g0 x.m0) k st1 (.call "__tls_get_addr@PLT" 16)) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 k x.m0 208 x.Out NoH c16 x.P16
      (gC [(20, .load 1 0 8)] [(.rax, 36)] [] (entry.envAt k x.g0 x.m0) st2.data) st2) st1 := by
  have hA := entry_at (k := k) hx
  let env := entry.envAt k x.g0 x.m0
  have hk : Kept x.m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hwi : writesWithin wEntry.S1 [(0, 48, 208)] = true := by
    have := wEntry_1
    simp only [callOk2, Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  have hW := hm.sameOutside_within hA.wf hwi
  have hfr : ∀ a, InLim env [(0, 48, 208)] a → InRange x.fb 216 a :=
    fun a h ↦ hx.lim_frame (c := entry) rfl g0_17 (by decide) h
  have hfb := hx.fb_toNat; have := hx.rsp_lt; have := hx.S_le; have := hx.sr; have hsc := hx.sc
  have hrsp : rspOf st1.data = rspOf x.m0 - BitVec.ofNat 64 160 :=
    (hm.regs .rsp _ wEntry_1_regs.1).trans (by
      show env.base 0 + BitVec.ofInt 64 48 = _
      rw [Env.base_eq (env := env) (b := x.g0 17) (n := 216) rfl, g0_17]
      exact fb48 _)
  have hrdi : reg st1.data .rdi = addrOf scratchTlsIndexLabel :=
    (hm.regs .rdi _ wEntry_1_regs.2).trans tlsLbl_eq
  have hE0 := (DArgs.inv_iff.mp hx.inv).1
  have htlsAt : TlsIndexAt x.m0.dmem (addrOf scratchTlsIndexLabel) := hE0.2.2.2.2.1
  -- The walk wrote the frame from its offset `48`: `160` bytes below the entry's RSP.
  have hpush : SameOutside x.m0.dmem st1.data.dmem (InRange (rspOf x.m0 - BitVec.ofNat 64 160) 160) :=
    hW.mono fun a h ↦ by
      have hb := lim_bounds (c := entry) rfl h
      rw [g0_17] at hb
      have e : (rspOf x.m0 - BitVec.ofNat 64 160).toNat = (rspOf x.m0).toNat - 160 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e]
      omega
  have hpre : RtPre x.rt x.Sc x.σ0 st1.data :=
    ProverX64V3Clmul.Runtime.RtPre.of_push (S := x.Sc) (j := 160) (rtPre_mono hx.rtPre (by omega)) hrsp hk hpush
  have hrun1 := hx.run_stack hx.run_start (fun a h ↦ hx.lim_scratch (c := entry) rfl g0_17 (by decide) h) hW hk (hm.df.trans hx.df)
  have hstk : ∀ p, scratch st1.data x.Sc p → scratch x.m0 x.S p ∧
      (rspOf x.m0).toNat - 160 - x.Sc ≤ p.toNat ∧ p.toNat < (rspOf x.m0).toNat - 160 :=
    fun p hp ↦ hx.callee_stk hrsp (by omega) hp
  -- The bytes of the `tls_index` are the job's, unwritten.
  have htls_rs : ∀ i < 8, InRegions x.rs (addrOf scratchTlsIndexLabel + 8#64 + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨(addrOf scratchTlsIndexLabel, 16), by simp [DArgs.rs, tlsIndexRegions], by
      unfold InRange
      rw [BitVec.add_assoc, BitVec.add_comm (addrOf scratchTlsIndexLabel), BitVec.add_sub_cancel, BitVec.toNat_add,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega⟩
  have hoff : wordOf st1.data.dmem (addrOf scratchTlsIndexLabel + 8#64) 8 = 0 :=
    (htlsAt.2.2.of_sameOutside hW fun i hi _ hin ↦ hx.frs (hfr _ hin) (htls_rs i hi)).2
  refine At2.call (Rc := fun a ↦ x.σ0.own a ∨ (scratch st1.data x.Sc a ∧ ¬ InLim env [(0, 0, 48)] a) ∨
      (fun _ ↦ False) a ∨ (st1.data.dmem.get? a).isNone) hA hm hpc (TlsGetAddrSpec.plt htls hplt x.σ0)
    ⟨hpre, by rw [hrdi]; exact fun i hi ↦ hk _ (htlsAt.1 i hi), by rw [hrdi]; exact htlsAt.2.1,
      hm.df.trans hx.df⟩ rfl wEntry_1 fun st2 ⟨⟨σ', hpost, hlive, hrax, hhk⟩, hdf2⟩ ↦ ?_
  -- A byte of the frame below `48` is in the callee's range.
  have hlim : ∀ a, x.fb.toNat ≤ a.toNat → a.toNat < x.fb.toNat + 48 → InLim env [(0, 0, 48)] a :=
    fun a h1 h2 ↦ ⟨(0, 0, 48), List.mem_singleton_self _, x.g0 17, 216, rfl, by rw [g0_17]; exact h1,
      by rw [g0_17]; exact h2⟩
  have hce := callEff_rt (E := env) (Out := x.Out) (B := c16) (p := 3) (clim := [(0, 0, 48)])
    (g' := gC [(20, .load 1 0 8)] [(.rax, 36)] [] env st2.data) hpost hk
    (fun a h ↦ .inl (hx.own_out hrun1.acc h))
    (fun a h hl ↦ by
      obtain ⟨hs, h1, h2⟩ := hstk a h
      refine .inl (hx.stack_out (hx.scratch_ret hs) fun hf ↦ hl (hlim a ?_ (by omega)))
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hf
      exact hf.1)
    (fun _ h ↦ h.elim) (fun r b n hr i hi ↦ hk _ (hA.wf.mapped r b n hr i hi))
    (fun r b n hr i hi h ↦ by
      rcases h with h | h
      · rcases entry_regions (k := k) hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
        · exact hx.own_out hrun1.acc h (.inl (by rw [g0_17]; exact inRange_add' hi))
        · exact hx.own_out hrun1.acc h (.inr (.inr (.inr ⟨_, env_mem (x := x), by
            rw [g0_5, hx.env_eq]; exact inRange_add' hi⟩)))
        · exact hx.own_out hrun1.acc h (.inr (.inl (by rw [g0_18]; exact inRange_add' hi)))
      · exact h)
    (fun r b n hr i hi h ↦ by
      obtain ⟨hs, h1, h2⟩ := hstk _ h
      rcases entry_regions (k := k) hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · rw [g0_17] at h1 h2 ⊢
        have e : (x.fb + BitVec.ofNat 64 i).toNat = x.fb.toNat + i :=
          NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
        exact hlim _ (by omega) (by omega)
      · exact absurd (hx.scratch_ret hs) (hx.rs_stack ⟨_, env_mem (x := x), by rw [g0_5, hx.env_eq]; exact inRange_add' hi⟩)
      · rw [g0_18] at hs
        exact (hx.stack_got (hx.scratch_ret hs) memset_mem hi rfl).elim)
  refine ⟨hce, fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (by decide),
    ?_, fun q hq ↦ by simp [c16, pro] at hq, fun a h ↦ ?_, ?_⟩
  · intro q hq
    rw [show c16.aliases = [] from rfl] at hq
    cases hq
  · rcases covered_cov (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) wEntry_1_cov (fun _ h ↦ h) a h with h | h
    · exact .inl h
    · exact h.elim
  · have e17 : gC [(20, .load 1 0 8)] [(.rax, 36)] [] env st2.data 17 = x.fb := g0_17
    have e5 : gC [(20, .load 1 0 8)] [(.rax, 36)] [] env st2.data 5 = x.env := g0_5.trans hx.env_eq
    have e18 : gC [(20, .load 1 0 8)] [(.rax, 36)] [] env st2.data 18 = gotAddr "memset" := g0_18 (x := x)
    have e20 : gC [(20, .load 1 0 8)] [(.rax, 36)] [] env st2.data 20 = x.e :=
      (load_usize (env := env) (r := 1) (o := 0) (n := x.e.toNat) (by
        rw [Env.base_eq (env := env) (b := x.g0 5) (n := 8) rfl, g0_5, hx.env_eq, add_ofNat_zero]
        exact hE0.1.1)).trans (ofNat_toNat' _)
    have e36 : gC [(20, .load 1 0 8)] [(.rax, 36)] [] env st2.data 36 = x.tbs 0 := by
      show st2.data.regs.get64 .rax = _
      rw [show st2.data.regs.get64 .rax = reg st2.data .rax from rfl, hrax, hrdi, hoff, htb]
      exact BitVec.add_zero _
    exact ⟨(((GhN.zero.succ e17 rfl rfl).succ e5 rfl rfl).succ e18 rfl rfl).succ e20 rfl rfl, e36,
      _, _, _, hx.run_rt0 hrun1 hpost hlive hhk (fun p hp ↦ (hstk p hp).1) hdf2⟩

/-- **`c16` to `c17`**: the cell's address (ghost `24`), `e` a region. -/
theorem c16_c17 (hp : Placed code k) (hx : x.Ok) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 208 x.Out NoH c16 x.P16 g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 208 x.Out NoH c17 x.P17 g' st') st := by
  obtain ⟨hg, g36, G, σ, l, hrun⟩ := hA.p
  refine At2.walk hp hA w16 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c16.envAt k g st.data
  refine .done _ ⟨gOf σ17 env, ?_⟩
  have hk := hm.kept_ro hA.wf
  have hrun' := hx.run_stack hrun (fun a h ↦ (hx.lim_scratch (c := c16) rfl hA.fixed.base_eq
    (by decide) h)) (hm.sameOutside_within hA.wf (wi_edge w16_0)) hk (hm.df.trans hrun.df)
  have e24 : gOf σ17 env 24 = x.cell0 := by
    show g 36 + (Kraken.label! (scratchLbl ++ "@DTPOFF")).toBitVec = _
    rw [g36]
    exact hx.cell_eq
  have hg' : x.GhN 4 (gOf σ17 env) := hg.gOf (by decide) rfl
  refine hA.next (S := w16.S0) (B := c17) (σ := σ17) (p := 3) (lim := []) hm hpc w16_0 (hx.freshJ (hA.kept.trans hk) (fun r b n h ↦ regions_gh (c := c17) (m := 4) rfl hg' h) (by decide) rfl)
    (fun q hq ↦ ?_) (fun q hq ↦ by simp [c17, pro] at hq)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) w16_0_cov (fun _ h ↦ h))
    ⟨hg', (gOf_none (σ := σ17) (j := 36) rfl).trans g36, e24, _, _, _, hrun'⟩
  rw [show c17.aliases = aliasesH.filter (fun a ↦ decide (a.2.1 < 4)) from rfl, List.mem_filter] at hq
  exact aliases_gen (k := k) (c := c17) (g := gOf σ17 env) (d := st'.data) (fun r hr ↦ regions_eq (c := c17) (m := 4) rfl (by decide) hg' hr) hg' (fun h ↦ absurd h (by decide))
    (hx.run_E hrun') q hq.1 (of_decide_eq_true hq.2)

/-- **`c17` to `c18`**: `clp` and the view (ghosts `21`, `22`). -/
theorem c17_c18 (hp : Placed code k) (hx : x.Ok) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 208 x.Out NoH c17 x.P17 g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 208 x.Out NoH c18 x.P18 g' st') st := by
  obtain ⟨hg, g36, g24, G, σ, l, hrun⟩ := hA.p
  refine At2.walk hp hA w17 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c17.envAt k g st.data
  refine .done _ ⟨gOf σ18 env, ?_⟩
  have hk := hm.kept_ro hA.wf
  have hE := hx.run_E hrun
  have hrun' := hx.run_stack hrun (fun a h ↦ (hx.lim_scratch (c := c17) rfl hA.fixed.base_eq
    (by decide) h)) (hm.sameOutside_within hA.wf (wi_edge w17_0)) hk (hm.df.trans hrun.df)
  have b3 : env.base 3 = x.e :=
    (Env.base_eq (env := env) (b := g 20) (n := 16) rfl).trans (hg 3 (by decide) _ _ rfl rfl)
  have e21 : gOf σ18 env 21 = x.clp :=
    (load_usize (env := env) (r := 3) (o := 0) (n := x.clp.toNat) (by
      rw [b3, add_ofNat_zero]; exact hE.1.2.1)).trans (ofNat_toNat' _)
  have e22 : gOf σ18 env 22 = x.view :=
    (load_usize (env := env) (r := 3) (o := 8) (n := x.view.toNat) (by
      rw [b3]; exact hE.1.2.2.1)).trans (ofNat_toNat' _)
  have hg' : x.GhN 6 (gOf σ18 env) := ((hg.gOf (by decide) rfl).succ e21 rfl rfl).succ e22 rfl rfl
  refine hA.next (S := w17.S0) (B := c18) (σ := σ18) (p := 4) (lim := [(0, 56, 64)]) hm hpc w17_0 (hx.freshJ (hA.kept.trans hk) (fun r b n h ↦ regions_gh (c := c18) (m := 6) rfl hg' h) (by decide) rfl)
    (fun q hq ↦ ?_) (fun q hq ↦ by simp [c18, pro] at hq)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) w17_0_cov (fun _ h ↦ h))
    ⟨hg', (gOf_none (σ := σ18) (j := 36) rfl).trans g36, (gOf_none (σ := σ18) (j := 24) rfl).trans g24,
      _, _, _, hrun'⟩
  rw [show c18.aliases = aliasesH.filter (fun a ↦ decide (a.2.1 < 6)) from rfl, List.mem_filter] at hq
  exact aliases_gen (k := k) (c := c18) (g := gOf σ18 env) (d := st'.data) (fun r hr ↦ regions_eq (c := c18) (m := 6) rfl (by decide) hg' hr) hg' (fun h ↦ absurd h (by decide))
    (hx.run_E hrun') q hq.1 (of_decide_eq_true hq.2)

/-- **`c18` to `c19`**: the captures (ghost `23`), the cell and its `Vec` (ghost `41`) regions. -/
theorem c18_c19 (hp : Placed code k) (hx : x.Ok) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 208 x.Out NoH c18 x.P18 g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 208 x.Out NoH c19 x.P19 g' st') st := by
  obtain ⟨hg, g36, g24, G, σ, l, hrun⟩ := hA.p
  refine At2.walk hp hA w18 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c18.envAt k g st.data
  refine .done _ ⟨gOf σ19 env, ?_⟩
  have hk := hm.kept_ro hA.wf
  have hE := hx.run_E hrun
  have hrun' := hx.run_stack hrun (fun a h ↦ (hx.lim_scratch (c := c18) rfl hA.fixed.base_eq
    (by decide) h)) (hm.sameOutside_within hA.wf (wi_edge w18_0)) hk (hm.df.trans hrun.df)
  have b4 : env.base 4 = x.clp :=
    (Env.base_eq (env := env) (b := g 21) (n := 8) rfl).trans (hg 4 (by decide) _ _ rfl rfl)
  have e23 : gOf σ19 env 23 = x.cl :=
    (load_usize (env := env) (r := 4) (o := 0) (n := x.cl.toNat) (by
      rw [b4, add_ofNat_zero]; exact hE.1.2.2.2.1)).trans (ofNat_toNat' _)
  have e24 : gOf σ19 env 24 = x.cell0 := (gOf_none (σ := σ19) (j := 24) rfl).trans g24
  have e41 : gOf σ19 env 41 = x.cell0 + 8#64 := by
    show g 36 + ((Kraken.label! (scratchLbl ++ "@DTPOFF")).toBitVec + BitVec.ofNat 64 8) = _
    rw [← BitVec.add_assoc, g36, hx.cell_eq]
  have hg' : x.GhN 8 (gOf σ19 env) := ((hg.gOf (by decide) rfl).succ e23 rfl rfl).succ e24 rfl rfl
  refine hA.next (S := w18.S0) (B := c19) (σ := σ19) (p := 6) (lim := []) hm hpc w18_0 (hx.freshJ (hA.kept.trans hk) (fun r b n h ↦ regions_gh (c := c19) (m := 8) rfl hg' h) (by decide) rfl)
    (fun q hq ↦ ?_) (fun q hq ↦ by simp [c19, pro] at hq)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) w18_0_cov (fun _ h ↦ h)) ⟨hg', e41, _, _, _, hrun'⟩
  rw [show c19.aliases = aliasesH.filter (fun a ↦ decide (a.2.1 < 8)) from rfl, List.mem_filter] at hq
  exact aliases_gen (k := k) (c := c19) (g := gOf σ19 env) (d := st'.data) (fun r hr ↦ regions_eq (c := c19) (m := 8) rfl (by decide) hg' hr) hg' (fun _ ↦ e41)
    (hx.run_E hrun') q hq.1 (of_decide_eq_true hq.2)

/-- **`c19` to `c20`**: the captures' targets (ghosts `25` to `34`). -/
theorem c19_c20 (hp : Placed code k) (hx : x.Ok) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 208 x.Out NoH c19 x.P19 g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 208 x.Out NoH c20 x.P20 g' st') st := by
  obtain ⟨hg, g41, G, σ, l, hrun⟩ := hA.p
  refine At2.walk hp hA w19 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c19.envAt k g st.data
  refine .done _ ⟨gOf σ20 env, ?_⟩
  have hk := hm.kept_ro hA.wf
  have hcl := (hx.run_E hrun).2.1.1
  have hrun' := hx.run_stack hrun (fun a h ↦ (hx.lim_scratch (c := c19) rfl hA.fixed.base_eq
    (by decide) h)) (hm.sameOutside_within hA.wf (wi_edge w19_0)) hk (hm.df.trans hrun.df)
  have b6 : env.base 6 = x.cl :=
    (Env.base_eq (env := env) (b := g 23) (n := 80) rfl).trans (hg 6 (by decide) _ _ rfl rfl)
  have L : ∀ o (v : BitVec 64), (o, v.toNat) ∈ [(0, x.a0.toNat), (8, x.a1.toNat), (16, x.a2.toNat),
      (24, x.ntt.toNat), (32, x.a4.toNat), (40, x.a5.toNat), (48, x.a6.toNat), (56, x.a7.toNat),
      (64, x.a8.toNat), (72, x.a9.toNat)] → env.load 6 o 8 = v := fun o v hm ↦
    (load_usize (env := env) (r := 6) (o := o) (n := v.toNat) (by rw [b6]; exact hcl _ hm)).trans
      (ofNat_toNat' _)
  have e25 : gOf σ20 env 25 = x.a0 := L 0 x.a0 (by simp)
  have e26 : gOf σ20 env 26 = x.a1 + 80#64 := by
    show env.load 6 8 8 + BitVec.ofNat 64 80 = _
    rw [L 8 x.a1 (by simp)]
  have e27 : gOf σ20 env 27 = x.a2 := L 16 x.a2 (by simp)
  have e29 : gOf σ20 env 29 = x.a4 := L 32 x.a4 (by simp)
  have e30 : gOf σ20 env 30 = x.a5 := L 40 x.a5 (by simp)
  have e31 : gOf σ20 env 31 = x.a6 := L 48 x.a6 (by simp)
  have e32 : gOf σ20 env 32 = x.a7 := L 56 x.a7 (by simp)
  have e33 : gOf σ20 env 33 = x.a8 := L 64 x.a8 (by simp)
  have e34 : gOf σ20 env 34 = x.a9 := L 72 x.a9 (by simp)
  have hg' : x.GhN 17 (gOf σ20 env) :=
    (((((((((hg.gOf (by decide) rfl).succ e25 rfl rfl).succ e26 rfl rfl).succ e27 rfl rfl).succ e29 rfl rfl).succ
      e30 rfl rfl).succ e31 rfl rfl).succ e32 rfl rfl).succ e33 rfl rfl).succ e34 rfl rfl
  have e41 : gOf σ20 env 41 = x.cell0 + 8#64 := (gOf_none (σ := σ20) (j := 41) rfl).trans g41
  refine hA.next (S := w19.S0) (B := c20) (σ := σ20) (p := 8) (lim := [(0, 80, 88)]) hm hpc w19_0 (hx.freshJ (hA.kept.trans hk) (fun r b n h ↦ regions_gh (c := c20) (m := 17) rfl hg' h) (by decide) rfl)
    (fun q hq ↦ ?_) (fun q hq ↦ by simp [c20, pro] at hq)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) w19_0_cov (fun _ h ↦ h)) ⟨hg', e41, _, _, _, hrun'⟩
  rw [show c20.aliases = aliasesH.filter (fun a ↦ decide (a.2.1 < 17)) from rfl, List.mem_filter] at hq
  exact aliases_gen (k := k) (c := c20) (g := gOf σ20 env) (d := st'.data) (fun r hr ↦ regions_eq (c := c20) (m := 17) rfl (by decide) hg' hr) hg' (fun _ ↦ e41)
    (hx.run_E hrun') q hq.1 (of_decide_eq_true hq.2)

/-- **`c20` to the task loop's head**: the claim's first task (ghost `35`, RSI at the entry). -/
theorem c20_c29 (hp : Placed code k) (hx : x.Ok) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 208 x.Out NoH c20 x.P20 g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 208 x.Out NoH c29 (x.PH x.c.start) g' st') st := by
  obtain ⟨hg, g41, G, σ, l, hrun⟩ := hA.p
  refine At2.walk hp hA w20 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c20.envAt k g st.data
  refine .done _ ⟨gOf [(35, .var 4)] env, ?_⟩
  have hk := hm.kept_ro hA.wf
  have hrun' := hx.run_stack hrun (fun a h ↦ (hx.lim_scratch (c := c20) rfl hA.fixed.base_eq
    (by decide) h)) (hm.sameOutside_within hA.wf (wi_edge w20_0)) hk (hm.df.trans hrun.df)
  have hgh : x.Gh (gOf [(35, .var 4)] env) :=
    (hg.gOf (by decide) rfl).gh ((gOf_none (σ := [(35, .var 4)]) (j := 41) rfl).trans g41)
  have e35 : gOf [(35, .var 4)] env 35 = BitVec.ofNat 64 x.c.start := by
    show g 4 = _
    rw [show g 4 = reg x.m0 .rsi from hA.fixed.regs .rsi, ← hx.pre.1.2.1, ofNat_toNat']
  exact hA.next (S := w20.S0) (B := c29) (σ := [(35, .var 4)]) (p := 17) (lim := []) hm hpc w20_0 (fresh2_none (by decide))
    (fun q hq ↦ aliasesH_ok (by decide) hgh (hx.run_E hrun') q hq) (fun q hq ↦ by simp [c29, base] at hq)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) w20_0_cov (fun _ h ↦ h))
    ⟨hgh, e35, le_rfl, hx.claim.1, _, _, _, hrun'⟩

/-- **The prologue**: from the entry to the task loop's head at the claim's first task. -/
theorem pro_c29 (hp : Placed code k) (hx : x.Ok) {tb : BitVec 64} (htls : TlsGetAddrSpec x.rt x.Sc tb)
    (hplt : PltJmp "__tls_get_addr") (htb : x.tbs 0 = tb) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ g, At2 k x.m0 208 x.Out NoH c29 (x.PH x.c.start) g st)
      ⟨x.m0, Host.addrOf k⟩ := by
  refine At2.walk hp (entry_at hx) wEntry ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · -- No task: a claim has one.
    exfalso
    have := hc.1
    simp only [SBool.eval, Sym.eval, Bool.not_eq_true'] at this
    have e : ∀ r : Reg64, r.idx < 18 → (entry.envAt k x.g0 x.m0).vars r.idx = reg x.m0 r :=
      fun r hr ↦ (entryG_low (labs := gotLabs ["memset"]) hr).trans (fixedG_reg x.m0 208 r)
    rw [show (entry.envAt k x.g0 x.m0).vars 4 = reg x.m0 .rsi from e .rsi (by decide),
      show (entry.envAt k x.g0 x.m0).vars 3 = reg x.m0 .rdx from e .rdx (by decide)] at this
    simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_false_iff_not] at this
    exact this (by rw [hx.pre.1.2.1, hx.pre.1.2.2.1]; exact hx.claim.1)
  · exact Eventually.bind (to_c16 hx htls hplt htb hm hpc) fun _ h ↦
      Eventually.bind (c16_c17 hp hx h) fun _ ⟨_, h⟩ ↦ Eventually.bind (c17_c18 hp hx h) fun _ ⟨_, h⟩ ↦
        Eventually.bind (c18_c19 hp hx h) fun _ ⟨_, h⟩ ↦ Eventually.bind (c19_c20 hp hx h) fun _ ⟨_, h⟩ ↦
          c20_c29 hp hx h

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
