module

public import ProverX64V3Clmul.Ntt.Deep.Defer
public import ProverX64V3Clmul.Ntt.Scratch.Borrow
public import ProverX64V3Clmul.Runtime.Register
public import ProverAsm.Runtime.X64.GotSlots
public meta import ProverX64V3Clmul.Ntt.Deep.Walks

/-!
# `DeepPass::in_place`'s closure: the scratch's first use

- `Ok.rtPre_call`: the runtime's precondition at a call whose RSP is `n` bytes below the entry's, from the claim.
- `Ok.run_own`: a step that writes only the claim's own bytes (`Stk`: its stack and worker `0`'s cell) keeps the
  claim, given worker `0`'s scratch after it.
- `c223_c229`: `register`'s call (`RegisterSpec`, which keeps the live blocks).
- `c229_c99`: the state byte set to `0` (alive), to the borrow.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.DeepDeepPassClosure0
open ProverX64V3Clmul.Ntt.HandOver (Acc acc_stack inRange_add' inRange_one)

set_option Elab.async false

public section

theorem cxa_mem : "__cxa_thread_atexit_impl" ∈ runtimeSyms := by decide

namespace DCtx

variable {x : DCtx} [Host] {k : Nat}

/-- **The runtime's precondition at a call** whose RSP is `n` bytes below the entry's, with `S'` bytes of stack
inside the claim's. -/
theorem Ok.rtPre_call (hx : x.Ok) {Em : DataMem} {G : BitVec 64 → Prop} {σ : RtState} {l : BitVec 64 × Nat}
    {d : MachineData} (h : x.RunE Em G σ l d) {n S' : Nat} (hrsp : rspOf d = rspOf x.m0 - BitVec.ofNat 64 n)
    (hn : S' + n ≤ x.S) : RtPre x.rt S' σ d := by
  have hS := hx.S_le; have hrl := hx.rsp_lt
  have hA : (rspOf d).toNat = (rspOf x.m0).toNat - n := by
    rw [hrsp, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hb0 : (rspOf d - BitVec.ofNat 64 S').toNat = (rspOf x.m0).toNat - n - S' := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hA]
  have hstkR : ∀ p, scratchRet d S' p → scratchRet x.m0 x.S p := fun p hp ↦ by
    unfold scratchRet at hp
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hb0]; omega), hb0] at hp
    rw [hx.scratchRet_iff]
    omega
  have acc := h.acc
  exact ⟨⟨by rw [hA]; omega, by rw [hA]; omega, fun j hj ↦ acc.kept _ (hx.stack_safe (hstkR _ (inRange_add' hj))).2.2.1⟩,
    acc.rtAt.1, acc.rtAt.2.1, fun p hp ↦ acc.safe_not_own (hx.stack_safe (hstkR p hp)), acc.rtAt.2.2,
    fun l hl i hi hp ↦ (hx.offRt _ (.inr (hstkR _ hp))).2.1 l hl i hi (inRange_one.mpr rfl)⟩

/-- **A step that writes only the claim's own bytes** (its stack and worker `0`'s cell) keeps the claim, those
bytes now unstated, given worker `0`'s scratch after it. -/
theorem Ok.run_own (hx : x.Ok) {Em : DataMem} {G : BitVec 64 → Prop} {σ : RtState} {l : BitVec 64 × Nat}
    {d d' : MachineData} (h : x.RunE Em G σ l d) {W : BitVec 64 → Prop} (hW : ∀ p, W p → x.Stk p)
    (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = false)
    (hscr : ScratchAt d'.dmem x.cell0 l) : x.RunE Em (fun p ↦ G p ∨ x.Stk p) σ l d' := by
  obtain ⟨acc, hH⟩ := acc_stack h.acc hx.heapReads (fun p hp ↦ hx.stk_safe hp) (fun p hp ↦ hx.stk_got hp)
    (hs.mono fun p hp ↦ hW p hp) hk
  refine ⟨acc, hscr, fun i hi ↦ ?_, (h.wr.trans hs).mono fun p hp ↦ hp.elim id fun hw ↦ .inl (hW p hw), hdf,
    fun b hb ↦ h.lineHeap b (hH ▸ hb), fun hl ↦ (h.lineOld hl).imp_right fun hb ↦ hH ▸ hb⟩
  have hwin := win_mem (x := x) (inRange_add' hi)
  rw [hs _ fun hw ↦ ?_]
  · exact h.win i hi
  · rcases hW _ hw with hsc | hc
    · exact hx.stackJ _ (hx.scratch_ret hsc) (.inl hwin)
    · exact (hx.offRt _ (.inl (.inl hwin))).2.2 0 hx.T_pos (.inl hc)

/-- A byte of worker `0`'s cell in a cut's coordinates (region `7`). -/
theorem cell_lim [Kraken.Labels] (hx : x.Ok) {c : Cut2} (hc : c.rs.take 17 = rsH) {g : Nat → BitVec 64} (hg : x.Gh g)
    {d : MachineData} {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, q.1 = 7 ∧ q.2.2 ≤ 40) {a : BitVec 64}
    (h : InLim (c.envAt k g d) lim a) : InRange x.cell0 scratchCellBytes a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨hq7, hq2⟩ := hl q hq
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  rw [hq7, regions_rsH hc hg (by decide)] at hb'
  simp only [rsJ, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, -⟩ := hb'
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by show x.cell0.toNat + 40 ≤ _; exact hx.cell_nw)]
  exact ⟨by omega, by show _ < x.cell0.toNat + 40; omega⟩

/-- **`register`'s call** (`c223`, the scratch's first use), to `c229`. -/
theorem c223_c229 (hp : Placed code k) (hx : x.Ok) {Srg : Nat}
    (hreg : ProverX64V3Clmul.Runtime.Register.RegisterSpec x.rt Srg) (hrg : Srg + 56 ≤ x.Sc) {t : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 208 x.Out NoH c223 (x.P223 t) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 208 x.Out NoH c229 (x.P229 t) g' st') st := by
  obtain ⟨hpd, g54, G, σ, l, hrun⟩ := hA.p
  have hgh := hpd.1
  let env := c223.envAt k g st.data
  have hfb := hx.fb_toNat; have := hx.rsp_lt; have := hx.S_le; have := hx.sr; have hsc := hx.sc
  have hreg0 : env.regions[0]? = some (x.fb, 216) := by
    rw [show env.regions[0]? = _ from regions_rsH (c := c223) (by decide) hgh (r := 0) (by decide)]; rfl
  refine At2.walk hp hA w223 ⟨trivial, rfl, trivial⟩ ⟨fun _ ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · exact absurd hc.1 (by
      show (!CmpOp.apply .eq .W32 (g 54) (BitVec.ofNat 64 1)) ≠ true
      rw [g54]; decide)
  obtain ⟨rsp0, -⟩ := w223_1_regs
  have hk := hm.kept_ro hA.wf
  have hwi : writesWithin w223.S1 [(0, 48, 56)] = true := by
    have := w223_1
    simp only [callOk2, Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  have hW := hm.sameOutside_within hA.wf hwi
  have hrun1 := hx.run_stack hrun (fun a h ↦ hx.lim_scratch (c := c223) rfl hgh.1 (by decide) h) hW hk
    (hm.df.trans hrun.df)
  have hrsp : rspOf st1.data = rspOf x.m0 - BitVec.ofNat 64 160 := (hm.regs .rsp _ rsp0).trans (by
    show env.base 0 + BitVec.ofInt 64 48 = _
    rw [Env.base_eq hreg0]
    exact fb48 _)
  have hpre := hx.rtPre_call hrun1 hrsp (S' := Srg + 56) (by omega)
  have hstk : ∀ p, scratch st1.data (Srg + 56) p → scratch x.m0 x.S p ∧
      (rspOf x.m0).toNat - 160 - (Srg + 56) ≤ p.toNat ∧ p.toNat < (rspOf x.m0).toNat - 160 :=
    fun p hp ↦ hx.callee_stk hrsp (by omega) hp
  have hlim : ∀ a, x.fb.toNat ≤ a.toNat → a.toNat < x.fb.toNat + 48 → InLim env [(0, 0, 48)] a :=
    fun a h1 h2 ↦ ⟨(0, 0, 48), List.mem_singleton_self _, x.fb, 216, hreg0, by simpa using h1, h2⟩
  have acc := hrun1.acc
  refine (At2.call (H' := NoH) (P' := x.P229 t) (Rc := fun a ↦ σ.own a ∨ (scratch st1.data (Srg + 56) a ∧ ¬ InLim env [(0, 0, 48)] a) ∨
      (fun _ ↦ False) a ∨ (st1.data.dmem.get? a).isNone) hA hm hpc (hreg σ)
    ⟨hpre, hm.df.trans hrun.df, (RtPre.gotAt hpre (List.singleton_sublist.mpr cxa_mem) (areas := [])
      fun _ h ↦ absurd h List.not_mem_nil).1, hx.cxa⟩ rfl w223_1 fun st2 ⟨⟨σ', hpost, hlive, hhk⟩, hdf2⟩ ↦ ?_).mono
    fun _ h ↦ ⟨_, h⟩
  have hce := callEff_rt (E := env) (Out := x.Out) (B := c229) (p := 17) (clim := [(0, 0, 48)])
    (g' := gC [] [] [] env st2.data) hpost (hA.kept.trans hk)
    (fun a h ↦ .inl (hx.own_out acc h))
    (fun a h hl ↦ by
      obtain ⟨hs, h1, h2⟩ := hstk a h
      refine .inl (hx.stack_out (hx.scratch_ret hs) fun hf ↦ hl (hlim a ?_ (by omega)))
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hf
      exact hf.1)
    (fun _ h ↦ h.elim) (fun r b n hr i hi ↦ hk _ (hA.wf.mapped r b n hr i hi))
    (fun r b n hr i hi h ↦ by
      have hlt : r < 17 := lt_of_regions (c := c223) hr
      have hr' : x.rsJ[r]? = some (b, n) := (regions_rsH (c := c223) (by decide) hgh hlt).symm.trans hr
      have hown := cls_own ((hx.rsJ_cls hr').2.2 i hi)
      rcases h with h | h
      · exact hx.own_out acc h hown
      · exact h)
    (fun r b n hr i hi h ↦ by
      obtain ⟨hs, h1, h2⟩ := hstk _ h
      have hlt : r < 17 := lt_of_regions (c := c223) hr
      have hr' : x.rsJ[r]? = some (b, n) := (regions_rsH (c := c223) (by decide) hgh hlt).symm.trans hr
      rcases (hx.rsJ_cls hr').2.2 i hi with ⟨-, hf⟩ | ⟨-, hg⟩ | ⟨-, hc⟩ | ⟨-, -, -, hrs⟩
      · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hf
        exact hlim _ hf.1 (by omega)
      · obtain ⟨e, hj⟩ := ProverX64V3Clmul.Ntt.HandOver.inRange_base hg
        exact (hx.stack_got (hx.scratch_ret hs) memset_mem hj e).elim
      · exact ((hx.offRt _ (.inr (hx.scratch_ret hs))).2.2 0 hx.T_pos (.inl hc)).elim
      · exact absurd (hx.scratch_ret hs) (hx.rs_stack hrs))
  have hgC : ∀ j, gC [] [] [] env st2.data j = g j := fun _ ↦ rfl
  have hpd2 : x.PD t (gC [] [] [] env st2.data) := hpd
  have hrun2 := hx.run_rt0 hrun1 hpost hlive hhk (fun p hp ↦ (hstk p hp).1) hdf2
  refine ⟨hce, fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (by decide), ?_,
    fun q hq ↦ by simp [c229, base] at hq, fun a h ↦ ?_, ⟨hpd2, _, _, _, hrun2⟩⟩
  · exact aliasesD_ok (c := c229) (by decide) rfl hpd2 (hx.run_E hrun2)
  · rcases covered_cov (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) w223_1_cov (fun _ h ↦ h) a h with h | h
    · exact .inl h
    · exact h.elim

/-- **After `register`** (`c229` to `c99`): the state byte set to `0` (alive), the flag `0`: the borrow. -/
theorem c229_c99 (hp : Placed code k) (hx : x.Ok) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 208 x.Out NoH c229 (x.P229 t) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 208 x.Out NoH c99 (x.P99 t) g' st') st := by
  obtain ⟨hpd, G, σ, l, hrun⟩ := hA.p
  have hgh := hpd.1
  let env := c229.envAt k g st.data
  obtain ⟨hf0, -⟩ := cell_vals (k := k) (c := c229) (by decide) hgh hrun.scr
  have hb7 : env.regions[7]? = some (x.cell0, 40) := by
    rw [show env.regions[7]? = _ from regions_rsH (c := c229) (by decide) hgh (r := 7) (by decide)]; rfl
  refine At2.walk hp hA w229 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  rotate_left
  · exact absurd hc.1 (by
      show CmpOp.apply .eq .W64 ((Sym.load 7 0 8).eval env) (BitVec.ofNat 64 0) ≠ false
      rw [hf0]; decide)
  have hk := hm.kept_ro hA.wf
  have hW := hm.sameOutside_within hA.wf (wi_edge w229_0)
  have h32 : ∀ a, InLim env [(7, 32, 33)] a → a = x.cell0 + 32#64 := fun a h ↦ by
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    rw [List.mem_singleton] at hq
    subst hq
    rw [hb7] at hb
    cases hb
    dsimp only at h1 h2
    have := a.isLt
    have := hx.cell_nw
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hb : st'.data.dmem.get? (x.cell0 + 32#64) = some 0 := by
    have h := hm.bytesAt_write hb7 (o := 32) (n := 1) (v := .lit 0) (by decide) fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      exact w229_state.1
    have h0 := h 0 (by simp)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    rw [h0, show (Sym.lit 0).eval env = 0#64 from rfl]
    decide
  have hscr : ScratchAt st'.data.dmem x.cell0 l :=
    ProverX64V3Clmul.Ntt.ScratchAt.setAlive hrun.scr hk (hW.mono fun a h ↦ h32 a h) hb
  have hrun' := hx.run_own hrun (fun a h ↦ .inr (cell_lim hx (c := c229) (by decide) hgh (by decide) h)) hW hk
    (hm.df.trans hrun.df) hscr
  exact .done _ ⟨gOf [] env, hA.next (S := w229.S0) (B := c99) (σ := []) (p := 17) (lim := [(7, 32, 33)]) hm hpc
    w229_0 (fresh2_none (by decide)) (aliasesD_ok (c := c99) (by decide) rfl hpd (hx.run_E hrun'))
    (fun q hq ↦ by simp [c99, base] at hq) (covered_cov (ex := []) (fun _ _ ↦ rfl) w229_0_cov (fun _ h ↦ h))
    ⟨hpd, _, _, _, hrun'⟩⟩

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
