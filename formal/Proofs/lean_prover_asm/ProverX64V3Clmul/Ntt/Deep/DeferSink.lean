module

public import ProverX64V3Clmul.Ntt.Deep.DeferLayers
public meta import ProverX64V3Clmul.Ntt.Deep.Walks

/-!
# `DeepPass::in_place`'s closure: a deferred task's sink and the borrow's release

- `c180_next`: the sink test: with no sink, the task is done (`c22`); with one, its environment and `a8`'s second word.
- `c185_c186`: the sink's vtable, its `call` slot.
- `Ok.sinkPreD`, `Ok.run_sinkF`, `c186_c192`: the sink's call on the task's rows in worker `0`'s line.
- `c192_c22`, `c22_c25`: the borrow released (the flag back to `0`), the task done.
- `task_def`: a deferred task, from its head to the loop's step or a stop.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.DeepDeepPassClosure0
open ProverX64V3Clmul.Ntt (ScratchF)
open ProverX64V3Clmul.Ntt.HandOver (Acc Safe SinkSpecR SinkPost acc_call safe_call isNone_of_kept inRange_add'
  inRange_base inRange_one GotApart.ne load_usize load_byte add_ofNat_zero ofNat_toNat' eval_zext8' shl_ofNat
  sinkSpecR_of_sinkSpec live_not_rtMem)
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)
open ProverAsm.Commit.X64.RunLayers (add64)
open LeanVM.Parameters (K)

set_option Elab.async false

@[expose] public section

namespace DCtx

variable (x : DCtx)

/-- **The deferred sink** (`c185`): the sink's environment (ghost `44`), `a8` (`69`), its second word (`70`), the
line holding the task's rows. -/
def P185 [Kraken.Labels] (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.PD t g ∧ ∃ s, x.sink = some s ∧ g 44 = s.1.data ∧ g 69 = x.a8 ∧ g 70 = x.a8 + 8#64 ∧
    ∃ G σ l len, x.RunF (x.E t) G σ l (2 ^ 64 - 1) len d ∧ KsAt d.dmem l.1 (x.rows (x.E t) t) ∧
      x.chunk ≤ 8 * len ∧ g 52 = l.1

/-- **The deferred sink's call** (`c186`): and the vtable (ghost `45`), its `call` slot (`46`). -/
def P186 [Kraken.Labels] (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.P185 t g d ∧ ∃ s, x.sink = some s ∧ g 45 = s.1.vtable ∧ g 46 = s.1.vtable + BitVec.ofNat 64 vtableCall

/-- **Task `t` done, the scratch still borrowed** (`c192`, `c22`). -/
def P22 [Kraken.Labels] (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.Gh g ∧ g 35 = BitVec.ofNat 64 t ∧ x.c.start ≤ t ∧ t < x.c.stop ∧
    ∃ G σ l len, x.RunF (x.E (t + 1)) G σ l (2 ^ 64 - 1) len d

end DCtx

end

public section

namespace DCtx

variable {x : DCtx} [Host] {k : Nat}

omit [Host] in
/-- Memory unchanged by a step that writes nothing. -/
theorem dmem_eq_of_same {d d' : DataMem} {env : Env} (h : SameOutside d d' (InLim env [])) : d' = d :=
  Std.ExtHashMap.ext_getElem? fun a ↦ by
    rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    exact h a fun ⟨_, hq, _⟩ ↦ by cases hq

omit [Host] in
/-- A deferred task writes no window: its effects' next state is the sink's effect alone. -/
theorem W_defer (hdef : x.defer = true) (t : Nat) (d : DataMem) : x.W t d = d := by
  rw [W_def, hdef]
  rfl

/-- **An edge that writes no memory** keeps the borrowed claim. -/
theorem Ok.runF_edge (hx : x.Ok) {Em : DataMem} {G : BitVec 64 → Prop} {σ : RtState} {l : BitVec 64 × Nat}
    {f len : Nat} {d d' : MachineData} (h : x.RunF Em G σ l f len d) {env : Env}
    (hs : SameOutside d.dmem d'.dmem (InLim env [])) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = false) :
    x.RunF Em (fun p ↦ G p ∨ x.Stk p) σ l f len d' :=
  hx.runF_own h (fun a h ↦ by obtain ⟨q, hq, -⟩ := h; cases hq) hs hk hdf
    (h.scr.of_sameOutside hk hs fun i _ hw ↦ by obtain ⟨q, hq, -⟩ := hw; cases hq)

/-- **After the deferred `run_layers`** (`c180`): with no sink the task is done (`c22`), with one the sink
(`c185`). -/
theorem c180_next (hp : Placed code k) (hx : x.Ok) (hdef : x.defer = true) (hdata : ∀ s ∈ x.sink, s.1.data ≠ 0)
    {t : Nat} {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 208 x.Out NoH c180 (x.P180 t) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 208 x.Out NoH c22 (x.P22 t) g' st') ∨
      ∃ g', At2 k x.m0 208 x.Out NoH c185 (x.P185 t) g' st') st := by
  obtain ⟨hpd, G, σ, l, len, hF, hks, hcl, g52⟩ := hA.p
  have hgh := hpd.1
  have hE := hx.runF_E hF
  let env := c180.envAt k g st.data
  have hb15 : env.base 15 = x.a8 := base_rsJ (c := c180) (by decide) hgh (by decide)
  refine At2.walk hp hA w180 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no sink: the task is done
    have hsC : sinkC.eval env = true := hc.1
    have hs : x.sink = none := by
      cases hss : x.sink with
      | none => rfl
      | some s => exact absurd (hsC.symm.trans (sinkC_some hb15 hE hss (hdata s (by rw [hss]; rfl)))) (by decide)
    have hk := hm.kept_ro hA.wf
    have hrun' := hx.runF_edge hF (hm.sameOutside_within hA.wf (wi_edge w180_0)) hk (hm.df.trans hF.df)
    have hrun'' : x.RunF (x.E (t + 1)) (fun p ↦ G p ∨ x.Stk p) σ l (2 ^ 64 - 1) len st'.data := by
      rw [E_succ_none hpd.2.2.1 hs, W_defer hdef]
      exact hrun'
    have hgh' : x.Gh (gOf [] env) := hgh.gOf (by decide) rfl
    exact .done _ (.inl ⟨gOf [] env, hA.next (S := w180.S0) (B := c22) (σ := []) (p := 17) (lim := []) hm hpc
      w180_0 (fresh2_none (by decide)) (fun q hq ↦ aliasesH_ok (by decide) hgh' (hx.runF_E hrun') q hq)
      (fun q hq ↦ by simp [c22, base] at hq) (covered_cov (ex := []) (fun _ _ ↦ rfl) w180_0_cov (fun _ h ↦ h))
      ⟨hgh', (gOf_none (σ := []) (j := 35) rfl).trans hpd.2.1, hpd.2.2.1, hpd.2.2.2.1, _, _, _, _, hrun''⟩⟩)
  · -- a sink: its environment and `a8`'s second word
    have hsC : sinkC.eval env = false := hc.1
    obtain ⟨s, hs⟩ : ∃ s, x.sink = some s := by
      cases hss : x.sink with
      | none => exact absurd (hsC.symm.trans (sinkC_none hb15 hE hss)) (by decide)
      | some s => exact ⟨s, rfl⟩
    obtain ⟨-, ⟨-, -, -, -, -, -, -, -, ha8, -, -⟩, -⟩ := hE
    have hk := hm.kept_ro hA.wf
    have hrun' := hx.runF_edge hF (hm.sameOutside_within hA.wf (wi_edge w180_1)) hk (hm.df.trans hF.df)
    have g68 : g 68 = x.a8 := hpd.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have e69 : gOf σ185 env 69 = x.a8 := g68
    have e70 : gOf σ185 env 70 = x.a8 + 8#64 := by
      show BinOp.apply .add .W64 (g 68) (BitVec.ofNat 64 8) = _
      rw [g68, add64]
    have e44 : gOf σ185 env 44 = s.1.data := by
      show env.load 15 0 8 = _
      rw [hs] at ha8
      rw [load_usize (env := env) (by rw [hb15, add_ofNat_zero]; exact ha8)]
      exact ofNat_toNat' _
    have hpd' : x.PD t (gOf σ185 env) := hpd.congrσ (σ' := σ185) (by decide) fun i hi ↦ gOf_none (lookup_none' hi)
    have hr17 : (c185.regions (gOf σ185 env))[17]? = some (x.a8 + 8#64, 8) := by
      rw [Cut.regions_get, show c185.rs[17]? = some (70, 8) from rfl, Option.map_some]
      rw [e70]
    have hmem := (DArgs.mem_rs_sink (x := x.toDArgs) (s := s) (by rw [hs]; rfl)).2
    refine .done _ (.inr ⟨gOf σ185 env, hA.next (S := w180.S0) (B := c185) (σ := σ185) (p := 17) (lim := []) hm hpc
      w180_1 (hx.fresh_rs (hA.kept.trans hk) (by decide) hr17 hmem (by decide) (by decide) rfl
        fun r2 b2 n2 hne hb2 hro2 ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ by simp [c185, base] at hq)
      (covered_cov (ex := []) (fun _ _ ↦ rfl) w180_1_cov (fun _ h ↦ h))
      ⟨hpd', s, hs, e44, e69, e70, _, σ, l, len, hrun',
        by rw [dmem_eq_of_same (hm.sameOutside_within hA.wf (wi_edge w180_1))]; exact hks, hcl,
        (gOf_none (σ := σ185) (j := 52) rfl).trans g52⟩⟩)
    · have hlt := lt_of_regions hb2
      have h17 : r2 < 17 := by
        have : c185.rs.length = 18 := by decide
        omega
      refine ⟨(regions_rsH (c := c185) (by decide) hpd'.1 h17).symm.trans hb2, ?_⟩
      revert hro2
      interval_cases r2 <;> decide
    · rcases List.mem_append.mp hq with hq | hq
      · rcases List.mem_append.mp hq with hq | hq
        · simp only [aliasesA, List.mem_cons, List.not_mem_nil, or_false] at hq
          subst hq
          show gOf σ185 env 69 = (c185.envAt k (gOf σ185 env) st'.data).base 17 + BitVec.ofInt 64 (-8)
          rw [e69, Env.base_eq (n := 8) hr17, BitVec.add_assoc, show 8#64 + BitVec.ofInt 64 (-8) = 0#64 from rfl,
            BitVec.add_zero]
        · exact aliasD_ok (c := c185) (by decide) hpd' hq
      · exact aliasesH_ok (by decide) hpd'.1 (hx.runF_E hrun') q hq

/-- **The deferred sink's vtable** (`c185` to `c186`): ghost `45`, its `call` slot region `18`. -/
theorem c185_c186 (hp : Placed code k) (hx : x.Ok) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 208 x.Out NoH c185 (x.P185 t) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 208 x.Out NoH c186 (x.P186 t) g' st') st := by
  obtain ⟨hpd, s, hs, g44, g69, g70, G, σ, l, len, hF, hks, hcl, g52⟩ := hA.p
  have hE := hx.runF_E hF
  obtain ⟨-, ⟨-, -, -, -, -, -, -, -, -, -, hsv⟩, -⟩ := hE
  let env := c185.envAt k g st.data
  have hb17 : env.base 17 = x.a8 + 8#64 := by
    rw [Env.base_eq (env := env) (n := 8) (by
      show (c185.regions g)[17]? = _
      rw [Cut.regions_get, show c185.rs[17]? = some (70, 8) from rfl, Option.map_some]), g70]
  have e45 : gOf σ216 env 45 = s.1.vtable := by
    show env.load 17 0 8 = _
    rw [load_usize (env := env) (by rw [hb17, add_ofNat_zero]; exact hsv s.1 (by rw [hs]; rfl))]
    exact ofNat_toNat' _
  have e46 : gOf σ216 env 46 = s.1.vtable + BitVec.ofNat 64 vtableCall := by
    show BinOp.apply .add .W64 (env.load 17 0 8) (BitVec.ofNat 64 40) = _
    rw [show env.load 17 0 8 = s.1.vtable from e45, add64]
    rfl
  refine At2.walk hp hA w185 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hk := hm.kept_ro hA.wf
  have hso := hm.sameOutside_within hA.wf (wi_edge w185_0)
  have hrun' := hx.runF_edge hF hso hk (hm.df.trans hF.df)
  have hpd' : x.PD t (gOf σ216 env) := hpd.congrσ (σ' := σ216) (by decide) fun i hi ↦ gOf_none (lookup_none' hi)
  have g70' : gOf σ216 env 70 = x.a8 + 8#64 := (gOf_none (σ := σ216) (j := 70) rfl).trans g70
  have g69' : gOf σ216 env 69 = x.a8 := (gOf_none (σ := σ216) (j := 69) rfl).trans g69
  have hr18 : (c186.regions (gOf σ216 env))[18]? = some (s.1.vtable + BitVec.ofNat 64 vtableCall, 8) := by
    rw [Cut.regions_get, show c186.rs[18]? = some (46, 8) from rfl, Option.map_some, e46]
  have hr17 : (c186.regions (gOf σ216 env))[17]? = some (x.a8 + 8#64, 8) := by
    rw [Cut.regions_get, show c186.rs[17]? = some (70, 8) from rfl, Option.map_some, g70']
  have hmem := (DArgs.mem_rs_sink (x := x.toDArgs) (s := s) (by rw [hs]; rfl)).1
  refine .done _ ⟨gOf σ216 env, hA.next (S := w185.S0) (B := c186) (σ := σ216) (p := 18) (lim := []) hm hpc w185_0
    (hx.fresh_rs (hA.kept.trans hk) (by decide) hr18 hmem (by decide) (by decide) rfl
      fun r2 b2 n2 hne hb2 hro2 ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ by simp [c186, base] at hq)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) w185_0_cov (fun _ h ↦ h))
    ⟨⟨hpd', s, hs, (gOf_none (σ := σ216) (j := 44) rfl).trans g44, g69', g70', _, σ, l, len, hrun',
      by rw [dmem_eq_of_same hso]; exact hks, hcl, (gOf_none (σ := σ216) (j := 52) rfl).trans g52⟩, s, hs, e45, e46⟩⟩
  · have hlt := lt_of_regions hb2
    have h17 : r2 < 17 := by
      have : c186.rs.length = 19 := by decide
      rcases Nat.lt_or_ge r2 17 with h | h
      · exact h
      · exfalso
        obtain rfl : r2 = 17 := by omega
        exact hro2 (by decide)
    refine ⟨(regions_rsH (c := c186) (by decide) hpd'.1 h17).symm.trans hb2, ?_⟩
    revert hro2
    interval_cases r2 <;> decide
  · rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · simp only [aliasesS, aliasesA, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hq
        rcases hq with rfl | rfl
        · show gOf σ216 env 69 = (c186.envAt k (gOf σ216 env) st'.data).base 17 + BitVec.ofInt 64 (-8)
          rw [g69', Env.base_eq (n := 8) hr17, BitVec.add_assoc, show 8#64 + BitVec.ofInt 64 (-8) = 0#64 from rfl,
            BitVec.add_zero]
        · show gOf σ216 env 45 = (c186.envAt k (gOf σ216 env) st'.data).base 18 + BitVec.ofInt 64 (-40)
          rw [e45, Env.base_eq (n := 8) hr18, BitVec.add_assoc,
            show BitVec.ofNat 64 vtableCall + BitVec.ofInt 64 (-40) = 0#64 from rfl, BitVec.add_zero]
      · exact aliasD_ok (c := c186) (by decide) hpd' hq
    · exact aliasesH_ok (by decide) hpd'.1 (hx.runF_E hrun') q hq

/-- **The sink's precondition at a deferred task's call**: as `sinkPre`, the task's rows in worker `0`'s line (RDX).
-/
theorem Ok.sinkPreD (hx : x.Ok) (_hdef : x.defer = true) {s : Sink × SinkJob} (hs : x.sink = some s) {t : Nat}
    (hlo : x.c.start ≤ t) (hhi : t < x.c.stop) {G : BitVec 64 → Prop} {σ : RtState} {l : BitVec 64 × Nat}
    {f len : Nat} {d : MachineData} (h : x.RunF (x.E t) G σ l f len d) (hcl : x.chunk ≤ 8 * len)
    (hks : KsAt d.dmem l.1 (x.rows (x.E t) t)) (hrsp : rspOf d = rspOf x.m0 - BitVec.ofNat 64 160)
    (hrdi : reg d .rdi = s.1.data) (hrsi : reg d .rsi = BitVec.ofNat 64 (x.first t))
    (hrdx : reg d .rdx = l.1) (hrcx : reg d .rcx = BitVec.ofNat 64 x.chunk) :
    let xs := x.rows (x.E t) t
    RtPre x.rt x.Ss σ d ∧ reg d .rdi = s.1.data ∧ (reg d .rsi).toNat = x.first t ∧
      (reg d .rcx).toNat = xs.length ∧ KsAt d.dmem (reg d .rdx) xs ∧ s.2.Inv d.dmem ∧
      s.2.Pre (x.first t) xs d.dmem ∧ ¬ s.2.Done d.dmem (x.first t) ∧ s.2.Fits x.lt (x.first t) xs.length d.dmem ∧
      d.df = false ∧ (rspOf d).toNat % 16 = 8 ∧
      (∀ p, scratchRet d x.Ss p → ¬ x.J p) ∧ (∀ p, x.J p → ¬ σ.own p ∧ GotApart p 1) ∧
      (∀ b ∈ x.H d.dmem, b ∈ σ.live) ∧
      OffStack d x.Ss (reg d .rdx) (8 * xs.length) ∧ (∀ i < 8 * xs.length, ¬ σ.own (Commit.off (reg d .rdx) i)) ∧
      GotApart (reg d .rdx) (8 * xs.length) ∧ (∀ i < 8 * xs.length, ¬ x.J (Commit.off (reg d .rdx) i)) ∧
      RowsOffHeap x.H d xs ∧ (∀ p, RtMem σ 0 noLines d.dmem p → s.2.Fresh p) ∧ HeapOffStack x.Ss x.H d := by
  intro xs
  have hS := hx.S_le; have hrl := hx.rsp_lt; have hss := hx.ss; have h16 := hx.rsp16
  have acc := h.acc
  have htk : t < x.held / 2 ^ x.lt := Nat.lt_of_lt_of_le hhi hx.stop_le
  have hch : 2 ^ x.lt * x.p.numNtts = x.chunk := by unfold chunk; rw [Nat.mul_comm]
  have hlen : xs.length = x.chunk := by rw [length_rows, hch]
  have hjs : x.j = s.2 := j_some hs
  have hsome : x.sink.isSome = true := by rw [hs]; rfl
  have hSs : x.Ss < 2 ^ 64 := by omega
  have hA160 : (rspOf x.m0 - BitVec.ofNat 64 160).toNat = (rspOf x.m0).toNat - 160 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 160 < 2 ^ 64)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 160 < 2 ^ 64)]
  have hb0 : (rspOf x.m0 - BitVec.ofNat 64 160 - BitVec.ofNat 64 x.Ss).toNat = (rspOf x.m0).toNat - 160 - x.Ss := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSs, hA160]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSs, hA160]
  have hstkR : ∀ p, scratchRet d x.Ss p → scratchRet x.m0 x.S p := fun p hp ↦ by
    unfold scratchRet at hp
    rw [hrsp, ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb0] at hp
    rw [hx.scratchRet_iff]
    omega
  have hrsp' : (rspOf d).toNat = (rspOf x.m0).toNat - 160 := by rw [hrsp, hA160]
  have hcpos : 0 < x.chunk := Nat.mul_pos hx.nPos (Nat.two_pow_pos x.lt)
  -- the line's first `8 · chunk` bytes
  have hlenl : len ≤ l.2 := h.scr.2.2.2.1.2
  have hlb : ∀ i < 8 * x.chunk, InRange (lineBlock l).1 (lineBlock l).2 (l.1 + BitVec.ofNat 64 i) := fun i hi ↦
    inRange_add' (show i < lineBytes * l.2 by unfold lineBytes; omega)
  have hrmL : ∀ i < 8 * x.chunk, RtMem x.σ0 x.T x.lines x.m0.dmem (l.1 + BitVec.ofNat 64 i) := fun i hi ↦
    (hx.line_rtMem h (hlb i hi)).1
  have hlive := fun i (hi : i < 8 * x.chunk) ↦ (hx.line_rtMem h (hlb i hi)).2.2
  -- the block ready in the effects, moved across the claim's unstated bytes
  obtain ⟨hinv, hb, hwf, -, -⟩ := hx.readyE' hlo (Nat.le_of_lt hhi)
  have hr : x.rows (x.E t) t = x.rows x.m0.dmem t := rows_congr hx fun b hb' ↦
    hwf _ (hx.task_lt htk hb') (by rw [task_byte hb'])
  have htr2 := hx.jtransfer (G := G) (m := d.dmem) (fun p hp ↦ ⟨acc.offJ p hp, fun ⟨b, hb', hin⟩ ↦ acc.offH p hp b hb' hin⟩)
    acc.rel
  obtain ⟨hd0, hf0, hp0⟩ := hb t (Nat.le_refl _) hhi
  rw [hjs] at htr2 hinv hd0 hf0 hp0
  have hjx : ∀ p, x.J p → x.Jx p := fun p hp ↦ ⟨hsome, hp⟩
  have hfirst : x.first t < 2 ^ 64 := by
    unfold first
    have := hx.sub_lt htk
    have h63 : 2 ^ (x.p.logD - x.lt) * 2 ^ x.lt ≤ 2 ^ 63 := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by have := hx.logD; have := hx.ltLe; omega)
    have : (x.k0 + t + 1) * 2 ^ x.lt ≤ 2 ^ (x.p.logD - x.lt) * 2 ^ x.lt := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at this
    omega
  refine ⟨⟨⟨by rw [hrsp']; omega, by rw [hrsp']; omega,
        fun j hj ↦ acc.kept _ (hx.stack_safe (hstkR _ (inRange_add' hj))).2.2.1⟩,
      acc.rtAt.1, acc.rtAt.2.1, fun p hp ↦ acc.safe_not_own (hx.stack_safe (hstkR p hp)), acc.rtAt.2.2,
      fun l hl i hi hp ↦ (hx.offRt _ (.inr (hstkR _ hp))).2.1 l hl i hi (inRange_one.mpr rfl)⟩,
    hrdi, by rw [hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfirst],
    by rw [hrcx, hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x.chunk < 2 ^ 64 from (hx.runF_E h).1.2.2.2.2.2.1.1)], by rw [hrdx]; exact hks,
    htr2.1 hinv, htr2.2.2.2 _ _ (by show s.2.Pre _ (x.rows (x.E t) t) _; rw [hr]; exact hp0), htr2.2.1 _ hd0,
    by rw [length_rows]; exact htr2.2.2.1 _ _ _ hf0, h.df, by rw [hrsp']; omega,
    fun p hp hj ↦ hx.stackJ p (hstkR p hp) (.inr ⟨hsome, hj⟩),
    fun p hj ↦ ⟨(acc.j_ok (fun q hq ↦ hx.jx_rtMem hq) (hjx p hj)).1, (hx.offRt p (.inl (jx_jb (hjx p hj)))).2.1⟩,
    acc.heapLive, ?_, fun i hi ↦ ?_, fun l' hl i hi hin ↦ ?_, fun i hi hj ↦ ?_, fun i hi b hb' hin ↦ ?_,
    fun p hp ↦ hx.fresh p (acc.rtMem_back hp) s (by rw [hs]; rfl),
    fun b hb' p hin hsr ↦ acc.safe_not_heap (hx.stack_safe (hstkR p hsr)) b hb' hin⟩
  · rw [hrdx, hlen]
    refine ⟨by have := hks.1; rwa [hlen] at this, apart_of_ne (by omega) (by omega)
      fun i hi j hj e ↦ (hx.stack_safe (hstkR _ (inRange_add' hj))).not_rtMem (e ▸ hrmL i hi)⟩
  · rw [hlen] at hi
    show ¬ σ.own (reg d .rdx + BitVec.ofNat 64 i)
    rw [hrdx]
    exact (live_not_rtMem acc.rtAt (hlive i hi) (hlb i hi)).1
  · rw [hrdx, hlen] at hin
    obtain ⟨e, hj⟩ := inRange_base hin
    exact GotApart.ne (gotApart_live acc.rtAt (hlive _ hj) (hlb _ hj)) l' hl i hi (by rw [e])
  · rw [hlen] at hi
    change x.J (reg d .rdx + BitVec.ofNat 64 i) at hj
    rw [hrdx] at hj
    exact hx.jx_rtMem (hjx _ hj) (hrmL i hi)
  · rw [hlen] at hi
    change InRange b.1 b.2 (reg d .rdx + BitVec.ofNat 64 i) at hin
    rw [hrdx] at hin
    exact hx.line_heap h (hlb i hi) b hb' hin

/-- **The sink's call of a deferred task keeps the borrowed claim**: as `run_sink`. -/
theorem Ok.run_sinkF (hx : x.Ok) {s : Sink × SinkJob} (hs : x.sink = some s) {t : Nat} (hlo : x.c.start ≤ t)
    (hhi : t < x.c.stop) {G : BitVec 64 → Prop} {σ σ' : RtState} {l : BitVec 64 × Nat} {f len : Nat}
    {d1 d2 : MachineData} (h : x.RunF (x.W t (x.E t)) G σ l f len d1)
    (hrsp : rspOf d1 = rspOf x.m0 - BitVec.ofNat 64 160)
    (hpre : x.j.Pre (x.first t) (x.rows (x.E t) t) d1.dmem)
    (hrel : SinkRel x.j (RtFrame x.Ss σ σ' 0 noLines noLines d1) d2.dmem
      (x.j.eff (x.first t) (x.rows (x.E t) t) d1.dmem))
    (hpost : SinkPost x.rt x.H σ σ' d1.dmem d2.dmem)
    (hfr : SameOutside d1.dmem d2.dmem fun p ↦ x.Jx p ∨ HeapAt x.H d1.dmem p ∨ HeapAt x.H d2.dmem p ∨
      RtFrame x.Ss σ σ' 0 noLines noLines d1 p)
    (hk : Kept d1.dmem d2.dmem) (hhole : HoleKept d1 d2) (hdf : d2.df = false) :
    ∃ G', x.RunF (x.E (t + 1)) G' σ' l f len d2 := by
  have hS := hx.S_le; have hrl := hx.rsp_lt; have hss := hx.ss
  have acc := h.acc
  have hseq : SinkSeq x.j x.Jx x.H (InRange x.win.1 x.win.2) := by
    rw [j_some hs, jx_some hs]; exact (hx.ctx hs).1.seq
  have hstk : ∀ p, scratch d1 x.Ss p → scratch x.m0 x.S p := fun p hp ↦
    (hx.callee_stk hrsp (by omega) hp).1
  have acc' := acc_call hseq acc hpost hpre hrel hk (fun p hp ↦ ⟨.inl (hstk p hp), hx.stack_safe (hx.scratch_ret (hstk p hp))⟩)
    (fun p hp ↦ hx.jx_rtMem hp) hhole
  have hE1 : x.E (t + 1) = x.j.eff (x.first t) (x.rows (x.E t) t) (x.W t (x.E t)) := by
    rw [E_succ hlo, body_W]
  have hkeep : ∀ p, Safe x.σ0 x.T x.lines x.m0 x.Jx x.H p → ¬ scratch d1 x.Ss p → d2.dmem.get? p = d1.dmem.get? p :=
    fun p hsf hns ↦ safe_call acc hpost hfr hsf hns
  obtain ⟨-, -, -, hmap, hoff⟩ := hx.readyE' hlo (Nat.le_of_lt hhi)
  have hHW := hx.H_W hmap hoff t
  refine ⟨fun p ↦ (G p ∧ ¬ NewHeap x.H d1.dmem d2.dmem p) ∨ RtFrame x.Ss σ σ' 0 noLines noLines d1 p, ?_⟩
  rw [hE1]
  refine ⟨acc', h.scr.of_sameOutside hk (R := fun p ↦ ¬ (Safe x.σ0 x.T x.lines x.m0 x.Jx x.H p ∧ ¬ scratch d1 x.Ss p))
      (fun p hp ↦ hkeep p (not_not.mp hp).1 (not_not.mp hp).2) fun i hi hn ↦ hn ⟨hx.cell_safe hx.T_pos
        (inRange_add' hi), fun hsc ↦ (hx.offRt _ (.inr (hx.scratch_ret (hstk _ hsc)))).2.2 0 hx.T_pos (.inl (inRange_add' hi))⟩,
    fun i hi ↦ ?_, (h.wr.trans hfr).mono fun p hp ↦ hp.elim id fun hw ↦ ?_, hdf, fun b hb hn p hin hl ↦ ?_, fun hl ↦ ?_⟩
  · have hwin := win_mem (x := x) (inRange_add' hi)
    rw [hkeep _ (hx.jb_safe hwin) fun hsc ↦ hx.stackJ _ (hx.scratch_ret (hstk _ hsc)) (.inl hwin), h.win i hi,
      (hx.jkeep _ _ _ (inRange_add' hi) fun ⟨b, hb, hin⟩ ↦ hoff i hi b (hHW ▸ hb) hin).1]
  · rcases hw with hj | ⟨b, hb, hin⟩ | ⟨b, hb, hin⟩ | hf
    · exact .inr (.inr (.inl hj))
    · rcases acc.heapOld b hb with h1 | h1 | ⟨i, hi, he, -⟩
      · exact .inr (.inr (.inr (.inl ⟨b, h1, hin⟩)))
      · exact .inr (.inr (.inr (.inr (acc.newMem b (acc.heapLive b hb) h1 p hin))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨i, hi, he ▸ hin⟩)))))
    · rcases hpost.heapOld b hb with h1 | h1
      · rcases acc.heapOld b h1 with h2 | h2 | ⟨i, hi, he, -⟩
        · exact .inr (.inr (.inr (.inl ⟨b, h2, hin⟩)))
        · exact .inr (.inr (.inr (.inr (acc.newMem b (acc.heapLive b h1) h2 p hin))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨i, hi, he ▸ hin⟩)))))
      · rcases hpost.newMem b (hpost.heapLive b hb) h1 p hin with h2 | h2
        · exact .inr (.inr (.inr (.inr (acc.own p h2))))
        · exact .inr (.inr (.inr (.inr (.inr (.inl (isNone_of_kept acc.kept h2))))))
    · rcases hf with hsc | ⟨hr, -⟩
      · exact .inl (.inl (hstk p hsc))
      · exact .inr (.inr (.inr (.inr (acc.rtMem_back hr))))
  · rcases hpost.heapOld b hb with h1 | h1
    · exact h.lineHeap b h1 hn p hin hl
    · have hll : lineBlock l ∈ σ.live := by
        have := acc.linesLive 0 hx.T_pos (by simpa using line_pos hl)
        simpa using this
      exact live_apart hpost.rtAt (hpost.heapLive b hb) (hpost.keeps _ hll) (fun e ↦ h1 (e ▸ hll)) hin hl
  · by_cases h0 : lineBlock (x.lines 0) ∈ σ.live
    · exact (h.lineOld h0).imp_right (hpost.heapMono _)
    · exact .inr (hpost.newHeap _ hl h0)

omit [Host] in
/-- **Words kept** by a change of memory off them. -/
theorem ksAt_of_same {d d' : DataMem} {a : BitVec 64} {xs : List K} {W : BitVec 64 → Prop} (h : KsAt d a xs)
    (hs : SameOutside d d' W) (hW : ∀ i < 8 * xs.length, ¬ W (a + BitVec.ofNat 64 i)) : KsAt d' a xs :=
  ⟨h.1, fun i hi ↦ by
    rw [hs _ (hW i (by rwa [ProverAsm.Contract.Commit.length_flatMap_toBytes] at hi))]
    exact h.2 i hi⟩

omit [Host] in
/-- A word written whole. -/
theorem wordAt_of_write {d : DataMem} {a w : BitVec 64}
    (h : BytesAt d a ((List.range 8).map (Sym.byteOf w))) : WordAt d a 8 w.toNat := by
  refine wordAt_of_digits w.isLt fun i hi ↦ ?_
  have := h i (by simp; exact hi)
  rw [this, List.getElem_map, List.getElem_range, Sym.byteOf, Nat.pow_mul]

/-- **The deferred sink's call** (`c186`, `call *40(%rax)`), to `c192` or a stop: the sink's contract on the task's
rows in worker `0`'s line (`sinkPreD`), the borrowed claim before task `t + 1` after it (`run_sinkF`). -/
theorem c186_c192 (hp : Placed code k) (hx : x.Ok) (hdef : x.defer = true) {t : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 208 x.Out NoH c186 (x.P186 t) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', At2 k x.m0 208 x.Out NoH c192 (x.P22 t) g' st') ∨ AtStop st') st := by
  obtain ⟨⟨hpd, s, hs, g44, g69, g70, G, σ, l, len, hrun, hks, hcl, g52⟩, s', hs', g45, g46⟩ := hA.p
  obtain rfl : s = s' := Option.some.inj (hs.symm.trans hs')
  obtain ⟨hgh, g35, hlo, hhi, g37, g38, g39, g47, -, -, -, -, -, -, -⟩ := hpd
  have htk : t < x.held / 2 ^ x.lt := Nat.lt_of_lt_of_le hhi hx.stop_le
  have hE := hx.runF_E hrun
  obtain ⟨-, ⟨-, -, -, -, -, -, -, -, -, ha9, -⟩, -, -, -, -, hvt⟩ := hE
  have hS := hx.S_le; have hrl := hx.rsp_lt; have hss := hx.ss; have hfb := hx.fb_toNat; have hsr := hx.sr
  have hlt63 : x.lt ≤ 63 := by have := hx.logD; have := hx.ltLe; omega
  have hsome : x.sink.isSome = true := by rw [hs]; rfl
  let env := c186.envAt k g st.data
  have hb16 : env.base 16 = x.a9 := base_rsJ (c := c186) (by decide) hgh (by decide)
  have l16 : env.load 16 0 1 = BitVec.ofNat 64 x.lt :=
    load_byte (by rw [hb16]; exact usize_byte0 ha9) (by omega)
  have hreg17 : env.regions[17]? = some (x.a8 + 8#64, 8) := by
    show (c186.regions g)[17]? = _
    rw [Cut.regions_get, show c186.rs[17]? = some (70, 8) from rfl, Option.map_some, g70]
  have hreg18 : env.regions[18]? = some (s.1.vtable + BitVec.ofNat 64 vtableCall, 8) := by
    show (c186.regions g)[18]? = _
    rw [Cut.regions_get, show c186.rs[18]? = some (46, 8) from rfl, Option.map_some, g46]
  have hent : Int64.ofBitVec ((Sym.load 18 0 8).eval env) = s.1.entry := by
    show Int64.ofBitVec (env.load 18 0 8) = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    show Int64.ofBitVec (BitVec.ofNat 64 (wordOf env.mem0 (env.base 18 + BitVec.ofNat 64 0) 8)) = _
    rw [Env.base_eq hreg18, add_ofNat_zero,
      show wordOf env.mem0 (s.1.vtable + BitVec.ofNat 64 vtableCall) 8 = s.1.entry.toBitVec.toNat from
        (hvt s (by rw [hs]; rfl)).1.2, ofNat_toNat', Int64.ofBitVec_toBitVec]
  have hreg0 : env.regions[0]? = some (x.fb, 216) := by
    rw [show env.regions[0]? = _ from regions_rsH (c := c186) (by decide) hgh (r := 0) (by decide)]; rfl
  refine At2.walk hp hA w186 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨rsp0, rdi0, rsi0, rdx0, rcx0, -⟩ := w186_0_regs
  have hk := hm.kept_ro hA.wf
  have hwi : writesWithin w186.S0 [(0, 48, 56)] = true := by
    have := w186_0
    simp only [callOk2, Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  have hW := hm.sameOutside_within hA.wf hwi
  have hfrW : ∀ a, InLim env [(0, 48, 56)] a → scratch x.m0 x.S a := fun a h ↦
    hx.lim_scratch (c := c186) rfl hgh.1 (by decide) h
  have hrun1 := hx.runF_own hrun (fun a h ↦ .inl (hfrW a h)) hW hk (hm.df.trans hrun.df)
    (hrun.scr.of_sameOutside hk hW fun i hi hw ↦
      (hx.offRt _ (.inr (hx.scratch_ret (hfrW _ hw)))).2.2 0 hx.T_pos (.inl (inRange_add' hi)))
  have hlenl : len ≤ l.2 := hrun.scr.2.2.2.1.2
  have hch : 2 ^ x.lt * x.p.numNtts = x.chunk := by unfold chunk; rw [Nat.mul_comm]
  have hks1 : KsAt st1.data.dmem l.1 (x.rows (x.E t) t) := ksAt_of_same hks hW fun i hi hw ↦
    (hx.stack_safe (hx.scratch_ret (hfrW _ hw))).not_rtMem (hx.line_rtMem hrun (inRange_add'
      (show i < lineBytes * l.2 by rw [length_rows, hch] at hi; unfold lineBytes; omega))).1
  have hrsp : rspOf st1.data = rspOf x.m0 - BitVec.ofNat 64 160 := (hm.regs .rsp _ rsp0).trans (by
    show env.base 0 + BitVec.ofInt 64 48 = _
    rw [Env.base_eq hreg0]
    exact fb48 _)
  have hrdi : reg st1.data .rdi = s.1.data := (hm.regs .rdi _ rdi0).trans g44
  have hrsi : reg st1.data .rsi = BitVec.ofNat 64 (x.first t) := (hm.regs .rsi _ rsi0).trans (by
    show BinOp.apply .shl .W64 (g 39) ((Sym.un (.zext .W8) .W32 (.load 16 0 1)).eval env) = _
    rw [g39, eval_zext8' l16 (by omega), shl_ofNat _ hlt63]
    rfl)
  have hrdx : reg st1.data .rdx = l.1 := (hm.regs .rdx _ rdx0).trans g52
  have hrcx : reg st1.data .rcx = BitVec.ofNat 64 x.chunk := (hm.regs .rcx _ rcx0).trans g47
  have hpre := hx.sinkPreD hdef hs hlo hhi hrun1 hcl hks1 hrsp hrdi hrsi hrdx hrcx
  have hspec := sinkSpecR_of_sinkSpec (hx.ctx hs).1.spec σ x.lt (x.first t) (x.rows (x.E t) t)
  unfold SpecOrStop at hspec
  beta_reduce at hspec
  have acc := hrun1.acc
  have hlim : ∀ a, x.fb.toNat ≤ a.toNat → a.toNat < x.fb.toNat + 48 → InLim env [(0, 0, 48)] a :=
    fun a h1 h2 ↦ ⟨(0, 0, 48), List.mem_singleton_self _, x.fb, 216, hreg0, by simpa using h1, h2⟩
  have notW : ∀ {σ' : RtState} {d2 : DataMem} {a : BitVec 64}, SinkPost x.rt x.H σ σ' st1.data.dmem d2 →
      (x.J a ∨ HeapAt x.H st1.data.dmem a ∨ HeapAt x.H d2 a ∨ RtFrame x.Ss σ σ' 0 noLines noLines st1.data a) →
      ¬ InLim env [(0, 0, 48)] a → x.Out a := by
    intro σ' d2 a hpost hw hl ho
    have hsf := hx.own_safe ho
    rcases hw with hj | ⟨b, hb, hin⟩ | ⟨b, hb, hin⟩ | hf
    · exact hsf.1 ⟨hsome, hj⟩
    · exact acc.safe_not_heap hsf b hb hin
    · rcases hpost.heapOld b hb with h1 | h1
      · exact acc.safe_not_heap hsf b h1 hin
      · rcases hpost.newMem b (hpost.heapLive b hb) h1 a hin with h2 | h2
        · exact acc.safe_not_own hsf h2
        · exact ProverX64V3Clmul.Ntt.HandOver.some_none (acc.kept a hsf.2.2.1) h2
    · rcases hf with hsc | ⟨h1 | h1 | ⟨i, hi, -⟩, -⟩
      · obtain ⟨hs2, h1, h2⟩ := hx.callee_stk hrsp (by omega) hsc
        replace hs2 := hx.scratch_ret hs2
        rcases ho with h | h | h | h
        · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h
          exact hl (hlim a h.1 (by omega))
        · obtain ⟨e, hj⟩ := inRange_base h
          exact hx.stack_got hs2 memset_mem hj e
        · exact (hx.offRt a (.inr hs2)).2.2 0 hx.T_pos (.inl h)
        · exact hx.rs_stack h hs2
      · exact acc.safe_not_own hsf h1
      · exact ProverX64V3Clmul.Ntt.HandOver.some_none (acc.kept a hsf.2.2.1) h1
      · exact absurd hi (Nat.not_lt_zero _)
  refine (callAtS (Stp := AtStop) (Rc := x.Out) (Qc := fun m m' ↦ (∃ σ', SinkRel s.2 (RtFrame x.Ss σ σ' 0 noLines noLines m)
      m'.dmem (s.2.eff (x.first t) (x.rows (x.E t) t) m.dmem) ∧ SinkPost x.rt x.H σ σ' m.dmem m'.dmem ∧
      SameOutside m.dmem m'.dmem (fun p ↦ x.J p ∨ HeapAt x.H m.dmem p ∨ HeapAt x.H m'.dmem p ∨
        RtFrame x.Ss σ σ' 0 noLines noLines m p)) ∧ Saved m m' ∧ m'.df = false ∧ HoleKept m m') hA hm hpc hent hspec
      ?_ rfl w186_0 fun st2 hq ↦ ?_).mono
    fun st' h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  · exact hpre
  obtain ⟨⟨σ', hrel, hpost, hfr⟩, hsv, hdf2, hhole⟩ := hq
  have hgC : ∀ j, gC [] [] [] env st2.data j = g j := fun _ ↦ rfl
  have hgh2 : x.Gh (gC [] [] [] env st2.data) := hgh.congr fun i _ ↦ hgC i
  obtain ⟨G', hrun2⟩ := hx.run_sinkF hs hlo hhi (by rw [W_defer hdef]; exact hrun1) hrsp
    (by rw [j_some hs]; exact hpre.2.2.2.2.2.2.1)
    (by rw [j_some hs]; exact hrel) hpost (hfr.mono fun p h ↦ h.imp_left fun hj ↦ ⟨hsome, hj⟩) hsv.2 hhole hdf2
  refine ⟨⟨hfr.mono fun a h ↦ ?_, fun a h ↦ .inl h, fun r b n hr i hi hout ↦ ?_, hsv.2, hsv.1⟩,
    fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (by decide),
    fun q hq ↦ aliasesH_ok (by decide) hgh2 (hx.runF_E hrun2) q hq,
    fun q hq ↦ by simp [c192, base] at hq, fun a h ↦ ?_,
    ⟨hgh2, (hgC 35).trans g35, hlo, hhi, G', σ', l, len, hrun2⟩⟩
  · by_cases hl : InLim env [(0, 0, 48)] a
    · exact .inl hl
    · exact .inr (.inl (notW hpost h hl))
  · have hlt : r < 19 := lt_of_regions (c := c186) hr
    have hown : x.Own (b + BitVec.ofNat 64 i) := by
      rcases Nat.lt_or_ge r 17 with h17 | h17
      · have hr' : x.rsJ[r]? = some (b, n) := (regions_rsH (c := c186) (by decide) hgh h17).symm.trans hr
        exact cls_own ((hx.rsJ_cls hr').2.2 i hi)
      · have hmem := DArgs.mem_rs_sink (x := x.toDArgs) (s := s) (by rw [hs]; rfl)
        rcases (show r = 17 ∨ r = 18 by omega) with rfl | rfl
        · rw [hreg17] at hr
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
          exact .inr (.inr (.inr ⟨_, hmem.2, inRange_add' hi⟩))
        · rw [hreg18] at hr
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
          exact .inr (.inr (.inr ⟨_, hmem.1, inRange_add' hi⟩))
    exact hout hown
  · rcases covered_cov (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) w186_0_cov (fun _ h ↦ h) a h with h | h
    · exact .inl h
    · exact h.elim

/-- **After the deferred sink's call** (`c192` to `c22`). -/
theorem c192_c22 (hp : Placed code k) (hx : x.Ok) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 208 x.Out NoH c192 (x.P22 t) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 208 x.Out NoH c22 (x.P22 t) g' st') st := by
  obtain ⟨hgh, g35, hlo, hhi, G, σ, l, len, hrun⟩ := hA.p
  let env := c192.envAt k g st.data
  refine At2.walk hp hA w192 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hk := hm.kept_ro hA.wf
  have hrun' := hx.runF_edge hrun (hm.sameOutside_within hA.wf (wi_edge w192_0)) hk (hm.df.trans hrun.df)
  have hgh' : x.Gh (gOf [] env) := hgh.gOf (by decide) rfl
  exact .done _ ⟨gOf [] env, hA.next (S := w192.S0) (B := c22) (σ := []) (p := 17) (lim := []) hm hpc w192_0
    (fresh2_none (by decide)) (fun q hq ↦ aliasesH_ok (by decide) hgh' (hx.runF_E hrun') q hq)
    (fun q hq ↦ by simp [c22, base] at hq) (covered_cov (ex := []) (fun _ _ ↦ rfl) w192_0_cov (fun _ h ↦ h))
    ⟨hgh', (gOf_none (σ := []) (j := 35) rfl).trans g35, hlo, hhi, _, _, _, _, hrun'⟩⟩

/-- **The borrow's release** (`c22` to `c25`): the flag back to `0`, task `t` done. -/
theorem c22_c25 (hp : Placed code k) (hx : x.Ok) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 208 x.Out NoH c22 (x.P22 t) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 208 x.Out NoH c25 (x.P25 t) g' st') st := by
  obtain ⟨hgh, g35, hlo, hhi, G, σ, l, len, hF⟩ := hA.p
  let env := c22.envAt k g st.data
  have hb7 : env.regions[7]? = some (x.cell0, 40) := by
    rw [show env.regions[7]? = _ from regions_rsH (c := c22) (by decide) hgh (r := 7) (by decide)]; rfl
  have hcnw : NoWrap x.cell0 scratchCellBytes := hF.scr.2.2.2.2.2.2.2.2.2
  refine At2.walk hp hA w22 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hk := hm.kept_ro hA.wf
  have hW := hm.sameOutside_within hA.wf (wi_edge w22_0)
  have hload : (Sym.load 7 0 8).eval env = BitVec.ofNat 64 (2 ^ 64 - 1) := by
    show env.load 7 0 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq hb7, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    show BitVec.ofNat 64 (wordOf st.data.dmem x.cell0 8) = _
    rw [show wordOf st.data.dmem x.cell0 8 = 2 ^ 64 - 1 from hF.scr.1.2]
  have hv : (Sym.bin .add .W64 (.load 7 0 8) (.lit 1)).eval env = 0#64 := by
    show BinOp.apply .add .W64 ((Sym.load 7 0 8).eval env) (BitVec.ofNat 64 1) = _
    rw [hload]
    decide
  have hfl : ∀ i < 8, findWrite 7 (0 + i) w22.S0.mem = some (.bin .add .W64 (.load 7 0 8) (.lit 1), i) :=
    fun i hi ↦ by rw [Nat.zero_add]; exact beq_iff_eq.mp (List.all_eq_true.mp w22_flag i (List.mem_range.mpr hi))
  have hflag : WordAt st'.data.dmem x.cell0 8 0 := by
    have h := wordAt_of_write (hm.bytesAt_write hb7 (o := 0) (n := 8) (by decide) hfl)
    rw [hv, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h
  have hF1 : ScratchF st'.data.dmem x.cell0 l 0 len :=
    hF.scr.setFlag hk hW (fun i h8 hi hR ↦ by
      have hi40 : i < 40 := hi
      obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hR
      rw [List.mem_singleton] at hq
      subst hq
      rw [hb7] at hb
      cases hb
      unfold NoWrap scratchCellBytes at hcnw
      rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at h2
      have h2' : x.cell0.toNat + i < x.cell0.toNat + 8 := h2
      omega) hflag
  have hrun' := hx.runF_own hF (fun a h ↦ .inr (cell_lim hx (c := c22) (by decide) hgh (by decide) h)) hW hk
    (hm.df.trans hF.df) hF1
  have hgh' : x.Gh (gOf [] env) := hgh.gOf (by decide) rfl
  exact .done _ ⟨gOf [] env, hA.next (S := w22.S0) (B := c25) (σ := []) (p := 17) (lim := [(7, 0, 8)]) hm hpc w22_0
    (fresh2_none (by decide)) (fun q hq ↦ aliasesH_ok (by decide) hgh' (hx.runF_E hrun') q hq)
    (fun q hq ↦ by simp [c25, base] at hq) (covered_cov (ex := []) (fun _ _ ↦ rfl) w22_0_cov (fun _ h ↦ h))
    ⟨hgh', (gOf_none (σ := []) (j := 35) rfl).trans g35, hlo, hhi, _, _, _, hrun'.toE⟩⟩

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
