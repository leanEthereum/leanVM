module

public import ProverX64V3Clmul.Ntt.Deep.Head
public import ProverX64V3Clmul.Ntt.Deep.Layers
public import ProverX64V3Clmul.Ntt.Deep.Caller
public import ProverAsm.Commit.X64.RunLayers.Kit
public import ProverX64V3Clmul.Ntt.HandOver.Call
public meta import ProverX64V3Clmul.Ntt.Deep.Walks

/-!
# `DeepPass::in_place`'s closure: the non-deferred task, to its `run_layers`

- `sinkC`: the sink test (`test %rdi,%rdi` on `a8`'s word, walks `w210` and `w180`); `sinkC_eval`: it tests the
  word `DeepCapsAt` puts at `a8`, the sink's environment or `0` with no sink. With a sink whose environment is
  null the closure skips the sink's call that `deepTaskEff` makes (`sinkC_null`, a conditional negative test of
  the encoding gap: `DeepInPlaceSpec` does not state `s.data ≠ 0`; the claim's lemmas take it as `hdata`).
- `c69_c194`: from the task's view to the non-deferred task (`defer = false`): the captures (ghost `61`), `a7`
  (ghost `62`) and the task's index in the domain (ghost `39`).
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.DeepDeepPassClosure0
open ProverAsm.Commit.X64.Absorb (eq_apply and_self_apply)
open ProverX64V3Clmul.Ntt.HandOver (load_usize load_byte add_ofNat_zero ofNat_toNat' add_ofNat inRange_add' inRange_base
  inRange_one GotApart.ne getElem?_flatMap_toBytes)
open LeanVM.Parameters (K)
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- **`run_layers`' contract with the direction flag clear at its return** (the held change
`drafts/deep-rldf.diff`: `RunLayersPost` with `m'.df = false`). -/
def RunLayersSpecD [Host] (S : Nat) : Prop :=
  ∀ a, SpecOrStop (Kraken.label! runLayersLabel) (RunLayersPre S a) (fun m m' ↦ RunLayersPost S a m m' ∧ m'.df = false)

/-- **The sink test** (`test %rdi,%rdi` on `a8`'s word): no sink. -/
def sinkC : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 15 0 8) (.load 15 0 8)) (.lit 0)

namespace DCtx

variable (x : DCtx)

/-- **At the non-deferred task** (`c194`), task `t`: its words (ghosts `37`, `38`), its index in the domain
(`39`), the captures (`61`) and `a7` (`62`). -/
def P194 [Kraken.Labels] (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.Gh g ∧ g 35 = BitVec.ofNat 64 t ∧ x.c.start ≤ t ∧ t < x.c.stop ∧ g 37 = x.taddr t ∧
    g 38 = BitVec.ofNat 64 x.chunk ∧ g 39 = BitVec.ofNat 64 (x.k0 + t) ∧ g 61 = x.cl ∧ g 62 = x.a7 ∧ x.Run t d

/-- **After the non-deferred `run_layers`** (`c210`): task `t`'s ghosts, the claim with the window's write of task
`t` in its effects. -/
def P210 [Kraken.Labels] (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.Gh g ∧ g 35 = BitVec.ofNat 64 t ∧ x.c.start ≤ t ∧ t < x.c.stop ∧ g 37 = x.taddr t ∧
    g 38 = BitVec.ofNat 64 x.chunk ∧ g 39 = BitVec.ofNat 64 (x.k0 + t) ∧ g 61 = x.cl ∧ g 62 = x.a7 ∧
    ∃ G σ l, x.RunE (x.W t (x.E t)) G σ l d

/-- `run_layers`' arguments for task `t`, the window's words those of `Em`: the table of `standard(log_d)`, the task's
words in place (no source), the deep layers from `deep_start`, sub-block `k0 + t` of `2^(log_d - lt)`, all rows. -/
def rlArgs (Em : DataMem) (t : Nat) : RunLayersArgs :=
  ⟨x.p.logD, x.p.logD, x.taddr t, x.taskKs Em t, none, x.p.numNtts, x.p.deepStart, x.p.logD - x.lt, x.k0 + t, none⟩

end DCtx

end

public section

namespace DCtx

variable {x : DCtx}

/-- **The sink test reads the word `DeepCapsAt` puts at `a8`**: the sink's environment, `0` with no sink. -/
theorem sinkC_eval [Kraken.Labels] {env : Env} (hb : env.base 15 = x.a8) (hE : x.toDArgs.E env.mem0) :
    sinkC.eval env = decide ((((x.sink.map (·.1)).map (·.data.toNat)).getD 0) = 0) := by
  obtain ⟨-, ⟨-, -, -, -, -, -, -, -, ha8, -, -⟩, -⟩ := hE
  have ld : env.load 15 0 8 = BitVec.ofNat 64 (((x.sink.map (·.1)).map (·.data.toNat)).getD 0) :=
    load_usize (by rw [hb, add_ofNat_zero]; exact ha8)
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 15 0 8) (env.load 15 0 8)) (BitVec.ofNat 64 0) = _
  rw [ld, and_self_apply, eq_apply, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha8.1, Nat.zero_mod]

/-- With no sink, the test skips the call. -/
theorem sinkC_none [Kraken.Labels] {env : Env} (hb : env.base 15 = x.a8) (hE : x.toDArgs.E env.mem0)
    (hs : x.sink = none) : sinkC.eval env = true := by
  rw [sinkC_eval hb hE, hs]; rfl

/-- With a sink whose environment is not null, the test makes the call. -/
theorem sinkC_some [Kraken.Labels] {env : Env} (hb : env.base 15 = x.a8) (hE : x.toDArgs.E env.mem0)
    {s : Sink × SinkJob} (hs : x.sink = some s) (hdata : s.1.data ≠ 0) : sinkC.eval env = false := by
  rw [sinkC_eval hb hE, hs]
  simp only [Option.map_some, Option.getD_some, decide_eq_false_iff_not]
  intro h
  exact hdata (BitVec.eq_of_toNat_eq (by rw [h]; rfl))

/-- **Conditional negative test of the encoding gap** (`DeepInPlaceSpec` without `s.data ≠ 0`, the held
change `drafts/deep-sinkdata.diff`): with a sink whose environment is null, the closure's test skips the sink's
call (`sinkC` true, walks `w210` and `w180` to `c25` and `c22`), while each task's effect (`deepTaskEff`) is the
sink's effect after the window's. It refutes nothing by itself: only a sink job whose effect differs from the
identity on some memory makes the two disagree. -/
theorem sinkC_null [Kraken.Labels] {env : Env} (hb : env.base 15 = x.a8) (hE : x.toDArgs.E env.mem0)
    {s : Sink × SinkJob} (hs : x.sink = some s) (h0 : s.1.data = 0) :
    sinkC.eval env = true ∧ ∀ i d, x.body i d = s.2.eff (x.first i) (x.rows d i) (x.W i d) := by
  refine ⟨?_, fun i d ↦ by rw [body_W, j_some hs]⟩
  rw [sinkC_eval hb hE, hs]
  simp [h0]


section
variable [Host] {k : Nat}

/-- **The claim's blocks are ready before each of its tasks.** -/
theorem Ok.readyE (hx : x.Ok) : ∀ n, x.c.start + n ≤ x.c.stop → x.ReadyE (x.c.start + n)
  | 0, _ => hx.readyE_start
  | n + 1, h => hx.readyE_succ (Nat.le_add_right _ _) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h)
      (hx.readyE n (Nat.le_trans (Nat.le_succ _) h))

theorem Ok.readyE' (hx : x.Ok) {t : Nat} (h1 : x.c.start ≤ t) (h2 : t ≤ x.c.stop) : x.ReadyE t := by
  have := hx.readyE (t - x.c.start) (by omega)
  rwa [Nat.add_sub_cancel' h1] at this

/-- **A byte of the window is outer memory.** -/
theorem Ok.win_out (hx : x.Ok) {p : BitVec 64} (hp : InRange x.w (8 * x.len) p) : x.Out p := by
  have hj : x.Jb p := .inl (win_mem hp)
  rintro (h | h | h | h)
  · exact hx.stackJ p (hx.frame_stack h) hj
  · obtain ⟨e, hl⟩ := inRange_base h
    exact hx.jb_got hj memset_mem hl e
  · exact (hx.offRt p (.inl hj)).2.2 0 hx.T_pos (.inl h)
  · exact hx.winApart p h hp

/-- **A byte of a callee's stack below the frame is outer memory**: the callee runs with RSP the frame's base
or above it. -/
theorem Ok.callee_out (hx : x.Ok) {d : MachineData} {n Sc : Nat} (hrsp : rspOf d = rspOf x.m0 - BitVec.ofNat 64 n)
    (hn : Sc + n ≤ x.S) (h208 : 208 ≤ n) {p : BitVec 64} (hp : scratch d Sc p) : x.Out p := by
  obtain ⟨hs, -, h2⟩ := hx.callee_stk hrsp hn hp
  have hfb := hx.fb_toNat; have := hx.S_le; have := hx.rsp_lt; have := hx.sr
  refine hx.stack_out (hx.scratch_ret hs) fun hf ↦ ?_
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hf
  omega


/-- **The task's view to the non-deferred task** (`defer = false`). -/
theorem c69_c194 (hp : Placed code k) (hx : x.Ok) (hdef : x.defer = false) {t : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 208 x.Out NoH c69 (x.P69 t) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 208 x.Out NoH c194 (x.P194 t) g' st') st := by
  obtain ⟨hgh, g35, hlo, hhi, -, g37, g38, G, σ, l, hrun⟩ := hA.p
  have hE := hx.run_E hrun
  let env := c69.envAt k g st.data
  have hb : ∀ r (hr : r < 17), env.base r = (x.rsJ[r]'(by simp [rsJ]; omega)).1 := fun r hr ↦
    Env.base_eq (n := (x.rsJ[r]'(by simp [rsJ]; omega)).2)
      (by rw [show env.regions[r]? = _ from regions_rsH (c := c69) (by decide) hgh hr, List.getElem?_eq_getElem])
  have hal0 := aliasesH_ok (k := k) (c := c69) (by decide) hgh hE
  obtain ⟨-, ⟨-, ha0, ha1, -, -, -, -, -, -, -, -⟩, -⟩ := hE
  -- the defer byte: `0`
  have ld9 : env.load 9 0 1 = BitVec.ofNat 64 0 := load_byte (by
    rw [hb 9 (by decide)]
    have h1 := ha1
    rw [hdef] at h1
    exact h1) (by decide)
  have hdb : (SBool.cmp .eq .W8 (.load 9 0 1) (.lit 0)).eval env = true := by
    show CmpOp.apply .eq .W8 (env.load 9 0 1) (BitVec.ofNat 64 0) = true
    rw [ld9]; decide
  have ld8 : env.load 8 0 8 = BitVec.ofNat 64 x.k0 :=
    load_usize (by rw [hb 8 (by decide), add_ofNat_zero]; exact ha0)
  refine At2.walk hp hA w69 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ absurd hdb (by rw [hc.2.1]; decide),
      fun _ ⟨_, hc, _⟩ ↦ absurd hdb (by rw [hc.2.2.1]; decide),
      fun _ ⟨_, hc, _⟩ ↦ absurd hdb (by rw [hc.2.2.1]; decide), trivial⟩
  have hk := hm.kept_ro hA.wf
  have hrun' := hx.run_stack hrun (fun a h ↦ by obtain ⟨q, hq, -⟩ := h; cases hq)
    (hm.sameOutside_within hA.wf (wi_edge w69_0)) hk (hm.df.trans hrun.df)
  have hgh' : x.Gh (gOf σ194 env) := hgh.gOf (by decide) rfl
  have hb' : ∀ r (hr : r < 17), (c194.envAt k (gOf σ194 env) st'.data).base r =
      (x.rsJ[r]'(by simp [rsJ]; omega)).1 := fun r hr ↦
    Env.base_eq (n := (x.rsJ[r]'(by simp [rsJ]; omega)).2)
      (by rw [show (c194.envAt k (gOf σ194 env) st'.data).regions[r]? = _ from
        regions_rsH (c := c194) (by decide) hgh' hr, List.getElem?_eq_getElem])
  have e61 : gOf σ194 env 61 = x.cl := by
    show (Sym.load 4 0 8).eval env = _
    rw [hal0 (.load 4 0 8, 6, 0) (by simp [aliasesH]), hb 6 (by decide)]
    exact BitVec.add_zero _
  have e62 : gOf σ194 env 62 = x.a7 := by
    show (Sym.load 6 56 8).eval env = _
    rw [hal0 (.load 6 56 8, 14, 0) (by simp [aliasesH]), hb 14 (by decide)]
    exact BitVec.add_zero _
  have e39 : gOf σ194 env 39 = BitVec.ofNat 64 (x.k0 + t) := by
    show BinOp.apply .add .W64 (g 35) (env.load 8 0 8) = _
    rw [g35, ld8, add_ofNat, Nat.add_comm]
  refine .done _ ⟨gOf σ194 env, hA.next (S := w69.S0) (B := c194) (σ := σ194) (p := 17) (lim := []) hm hpc w69_0
    (fresh2_none (by decide)) (fun q hq ↦ ?_) (fun q hq ↦ by simp [c194, base] at hq)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) w69_0_cov (fun _ h ↦ h))
    ⟨hgh', (gOf_none (σ := σ194) (j := 35) rfl).trans g35, hlo, hhi,
      (gOf_none (σ := σ194) (j := 37) rfl).trans g37, (gOf_none (σ := σ194) (j := 38) rfl).trans g38, e39, e61, e62,
      _, _, _, hrun'⟩⟩
  rcases List.mem_append.mp hq with hq | hq
  · simp only [aliasesT, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show gOf σ194 env 61 = _
      rw [e61, hb' 6 (by decide)]
      exact (BitVec.add_zero _).symm
    · show gOf σ194 env 62 = _
      rw [e62, hb' 14 (by decide)]
      exact (BitVec.add_zero _).symm
  · exact aliasesH_ok (by decide) hgh' (hx.run_E hrun') q hq

/-- **`run_layers`' precondition at the non-deferred call** (`c194`'s leaf): RSP the frame's base, the registers
and the stack words the walk set, the claim before task `t`. `htal` (the tables' alignment) and `hlogD` are the held
conditions `drafts/deep-tablealign.diff` and `drafts/deep-logd.diff`. -/
theorem Ok.layersPre (hx : x.Ok)
    (htal : ∀ t ∈ runLayersTables, (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0)
    (hlogD : 1 ≤ x.p.logD) {t : Nat} (htk : t < x.held / 2 ^ x.lt) (hR : x.ReadyE t) {G : BitVec 64 → Prop}
    {σ : RtState} {l : BitVec 64 × Nat} {d : MachineData} (h : x.RunAt t G σ l d) (hrsp : rspOf d = x.fb)
    (hrdi : reg d .rdi = x.ntt) (hrsi : reg d .rsi = x.taddr t) (hrdx : reg d .rdx = BitVec.ofNat 64 x.chunk)
    (hrcx : reg d .rcx = 0) (hr9 : reg d .r9 = BitVec.ofNat 64 x.p.logD)
    (hw1 : wordOf d.dmem (x.fb + BitVec.ofNat 64 8) 8 = x.p.numNtts)
    (hw2 : wordOf d.dmem (x.fb + BitVec.ofNat 64 16) 8 = x.p.deepStart)
    (hw3 : wordOf d.dmem (x.fb + BitVec.ofNat 64 24) 8 = x.p.logD - x.lt)
    (hw4 : wordOf d.dmem (x.fb + BitVec.ofNat 64 32) 8 = x.k0 + t)
    (hw5 : wordOf d.dmem (x.fb + BitVec.ofNat 64 40) 8 = 0) :
    RunLayersPre x.Sr (x.rlArgs (x.E t) t) d := by
  have hS := hx.S_le; have hrl := hx.rsp_lt; have hsr := hx.sr; have hfb := hx.fb_toNat; have h16 := hx.rsp16
  have hlg := hx.logD; have hge := hx.ltGe; have hle' := hx.ltLe; have hds := hx.dsLe
  have acc := h.acc
  have hE := hx.run_E h
  obtain ⟨hta, hle⟩ := hx.taddr_toNat htk
  have hch : 2 ^ x.lt * x.p.numNtts = x.chunk := by unfold chunk; rw [Nat.mul_comm]
  have hlen : (x.taskKs (x.E t) t).length = x.chunk := by rw [length_taskKs, hch]
  have hD : x.p.logD - (x.p.logD - x.lt) = x.lt := by omega
  have hcpos : 0 < x.chunk := Nat.mul_pos hx.nPos (Nat.two_pow_pos _)
  -- the call's stack and return address are the claim's
  have hb0 : (x.fb - BitVec.ofNat 64 x.Sr).toNat = (rspOf x.m0).toNat - 208 - x.Sr := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hfb]
  have hstk : ∀ p, scratchRet d x.Sr p → scratchRet x.m0 x.S p := fun p hp ↦ by
    unfold scratchRet at hp
    rw [hrsp, ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb0] at hp
    rw [hx.scratchRet_iff]
    omega
  have off : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → 0 < n → (∀ i < n, ¬ scratchRet x.m0 x.S (a + BitVec.ofNat 64 i)) →
      OffStack d x.Sr a n := fun hnw hn hns ↦
    ⟨hnw, apart_of_ne hn (by omega) fun i hi j hj e ↦ hns i hi (e ▸ hstk _ (inRange_add' hj))⟩
  -- task `t`'s words: the window's
  have htw : ∀ i < 8 * x.chunk, InRange x.w (8 * x.len) (x.taddr t + BitVec.ofNat 64 i) := fun i hi ↦
    (hx.task_win htk (inRange_add' hi)).1
  have hwin_stk : ∀ i < 8 * x.chunk, ¬ scratchRet x.m0 x.S (x.taddr t + BitVec.ofNat 64 i) := fun i hi hs ↦
    hx.stackJ _ hs (.inl (win_mem (htw i hi)))
  have hstackOk : StackOk d x.Sr :=
    ⟨by rw [hrsp]; omega, by rw [hrsp]; omega, fun j hj ↦ acc.kept _ (hx.stack_safe (hstk _ (inRange_add' hj))).2.2.1⟩
  have hrtpre : RtPre x.rt x.Sr σ d :=
    ⟨hstackOk, acc.rtAt.1, acc.rtAt.2.1, fun p hp ↦ acc.safe_not_own (hx.stack_safe (hstk p hp)), acc.rtAt.2.2,
      fun l hl i hi hp ↦ (hx.offRt _ (.inr (hstk _ hp))).2.1 l hl i hi (inRange_one.mpr rfl)⟩
  -- the frame's words above the return address
  have hframe : ∀ i < 216, (x.m0.dmem.get? (x.fb + BitVec.ofNat 64 i)).isSome := fun i hi ↦
    (hx.stack_safe (hx.frameByte hi).2).2.2.1
  unfold RunLayersPre
  dsimp only [rlArgs]
  rw [hlen]
  refine ⟨h.df, by rw [hrsp, hfb]; omega, hstackOk, fun tb htb ↦ ?_, fun tb htb ↦ ?_, ?_, ?_, hrsi,
    by rw [hrdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], ?_, off (by unfold NoWrap; omega) (by omega) hwin_stk,
    by rw [hD, hch], hx.nPos, hrcx, by rw [hr9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], ?_, ?_, ?_, ?_, ?_, ?_,
    by show (rspOf d).toNat + (8 + 48) ≤ 2 ^ 64; rw [hrsp]; omega, ?_, by omega, hds, le_rfl, hlg, hx.sub_lt htk⟩
  · -- the tables
    have hrs : ((Kraken.label! tb.1).toBitVec, tb.2.length) ∈ x.rs := by
      unfold DArgs.rs
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
      unfold tableRegions
      exact List.mem_map.mpr ⟨tb, runLayersTables_sub htb, rfl⟩
    have hby : BytesAt d.dmem (Kraken.label! tb.1).toBitVec tb.2 := hE.2.2.2.1 tb (runLayersTables_sub htb)
    have hpos : 0 < tb.2.length := (show ∀ tb ∈ runLayersTables, 0 < tb.2.length by decide) tb htb
    exact ⟨⟨hby, htal tb htb⟩, fun i hi ↦ by rw [hby i hi]; rfl, hx.nw _ (List.mem_append_left _ hrs),
      (off (hx.nw _ (List.mem_append_left _ hrs)) hpos fun i hi ↦ hx.rs_stack ⟨_, hrs, inRange_add' hi⟩).2⟩
  · -- the tables apart from the task's words
    have ha := hx.tables tb htb
    have hwt : 8 * (x.chunk * t) + 8 * x.chunk ≤ 8 * (x.held * x.p.numNtts) := by
      have := hx.task_lt htk (b := 8 * x.chunk - 1) (by omega)
      unfold len at this
      rw [Nat.mul_comm t] at this
      omega
    unfold Apart at ha ⊢
    rw [hta]
    rcases ha with ha | ha
    · exact .inl (by omega)
    · exact .inr (by omega)
  · -- `memcpy`'s GOT slot
    refine (hrtpre.gotAt (syms := ["memcpy"]) (List.singleton_sublist.mpr (by decide))
      (areas := [(x.taddr t, 8 * x.chunk)]) ?_).1
    simp only [List.mem_singleton]
    rintro _ rfl
    refine ⟨by unfold NoWrap; rw [hta]; omega, by omega, fun l hl i hi hin ↦ ?_⟩
    obtain ⟨e, hj⟩ := inRange_base hin
    exact GotApart.ne (hx.offRt _ (.inl (.inl (win_mem (htw _ hj))))).2.1 l hl i hi (by rw [e])
  · -- the table
    refine ⟨x.ev, x.tb, ?_⟩
    rw [hrdi]
    have hmem : ∀ r ∈ nttRegions x.ntt x.ev x.tb x.p.logD, r ∈ x.rs := fun r hr ↦ by
      unfold DArgs.rs
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ hr))))
    have hpos : ∀ r ∈ nttRegions x.ntt x.ev x.tb x.p.logD, 0 < r.2 := by
      intro r hr
      simp only [nttRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
      obtain ⟨n, hn⟩ : ∃ n, x.p.logD = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hlogD).symm⟩
      rcases hr with rfl | rfl | rfl
      · exact Nat.succ_pos 47
      · show 0 < 8 * (nttEvals x.p.logD).length
        rw [hn]
        simp only [nttEvals, List.range_succ_eq_map, List.flatMap_cons, List.length_append, evalRow, List.length_map,
          List.length_range]
        omega
      · show 0 < tableBytes * x.p.logD
        unfold tableBytes; omega
    refine ⟨hE.2.2.1, fun r hr ↦ off (hx.nw _ (List.mem_append_left _ (hmem r hr))) (hpos r hr) fun i hi ↦
      hx.rs_stack ⟨r, hmem r hr, inRange_add' hi⟩, fun r hr ↦ apart_of_ne (hpos r hr) (by omega)
      fun i hi j hj e ↦ hx.winApart _ ⟨r, hmem r hr, inRange_add' hi⟩ (by rw [e]; exact htw j hj)⟩
  · exact hx.ksAt_task h.win hR.2.2.2.1 htk
  · show wordOf d.dmem (rspOf d + BitVec.ofNat 64 (8 * 1)) 8 = _; rw [hrsp]; exact hw1
  · show wordOf d.dmem (rspOf d + BitVec.ofNat 64 (8 * 2)) 8 = _; rw [hrsp]; exact hw2
  · show wordOf d.dmem (rspOf d + BitVec.ofNat 64 (8 * 3)) 8 = _; rw [hrsp]; exact hw3
  · show wordOf d.dmem (rspOf d + BitVec.ofNat 64 (8 * 4)) 8 = _; rw [hrsp]; exact hw4
  · show wordOf d.dmem (rspOf d + BitVec.ofNat 64 (8 * 5)) 8 = _; rw [hrsp]; exact hw5
  · -- the stack arguments: the frame's words `8` to `56`
    intro i hi
    have hi' : i < 48 := hi
    show (d.dmem.get? (rspOf d + BitVec.ofNat 64 8 + BitVec.ofNat 64 i)).isSome
    rw [hrsp, NativeRustcX64.Sym.addr_add]
    exact acc.kept _ (hframe _ (by omega))
  · -- apart from the task's words
    refine apart_of_ne (Nat.succ_pos 47) (by omega) fun i hi j hj e ↦ hwin_stk j hj ?_
    have hi' : i < 48 := hi
    rw [← e]
    show scratchRet x.m0 x.S (rspOf d + BitVec.ofNat 64 8 + BitVec.ofNat 64 i)
    rw [hrsp, NativeRustcX64.Sym.addr_add]
    exact (hx.frameByte (by omega)).2

/-- **`run_layers`' rows as the task's words**: rows `r < 2^lt`, lanes `l < num_ntts` as words `r · num_ntts + l`. -/
theorem Ok.ksAt_of_rows (hx : x.Ok) {d : DataMem} {t : Nat} (htk : t < x.held / 2 ^ x.lt) {xs : List K}
    (hxs : xs.length = 2 ^ x.lt * x.p.numNtts)
    (h : ∀ r < 2 ^ x.lt, ∀ l < x.p.numNtts,
      BytesAt d (Commit.off (x.taddr t) (8 * (r * x.p.numNtts + l))) (xs.getD (r * x.p.numNtts + l) 0).toBytes) :
    KsAt d (x.taddr t) xs := by
  obtain ⟨hta, hle⟩ := hx.taddr_toNat htk
  have hch : 2 ^ x.lt * x.p.numNtts = x.chunk := by unfold chunk; rw [Nat.mul_comm]
  refine ⟨by unfold NoWrap; rw [hta, hxs, hch]; exact hle, fun b hb ↦ ?_⟩
  have hb2 : b < 8 * x.chunk := by
    rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, hxs, hch] at hb; exact hb
  obtain ⟨y, u, hu, rfl⟩ : ∃ y u, u < 8 ∧ b = 8 * y + u :=
    ⟨b / 8, b % 8, Nat.mod_lt _ (by decide), (Nat.div_add_mod b 8).symm⟩
  have hN := hx.nPos
  have hy : y < 2 ^ x.lt * x.p.numNtts := by rw [hch]; omega
  have hr : y / x.p.numNtts < 2 ^ x.lt := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hy)
  have hl : y % x.p.numNtts < x.p.numNtts := Nat.mod_lt _ hN
  have ey : y / x.p.numNtts * x.p.numNtts + y % x.p.numNtts = y := Nat.div_add_mod' y _
  have hbl := h _ hr _ hl
  rw [ey] at hbl
  have hu' : u < (xs.getD y 0).toBytes.length := by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]; omega
  rw [← List.getElem?_eq_getElem, getElem?_flatMap_toBytes _ y u (by rw [hxs]; exact hy) hu,
    List.getElem?_eq_getElem hu', ← hbl u hu']
  unfold Commit.off
  rw [NativeRustcX64.Sym.addr_add]

/-- **The non-deferred `run_layers` call** (`c194`), to `c210` or a stop: its precondition (`layersPre`), its
write the window's of task `t` (`run_write`, `runLayersAt_task`). -/
theorem c194_c210 (hp : Placed code k) (hx : x.Ok) (hrl : RunLayersSpecD x.Sr)
    (htal : ∀ t ∈ runLayersTables, (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0)
    (hlogD : 1 ≤ x.p.logD) (hdef : x.defer = false) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 208 x.Out NoH c194 (x.P194 t) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', At2 k x.m0 208 x.Out NoH c210 (x.P210 t) g' st') ∨ AtStop st') st := by
  obtain ⟨hgh, g35, hlo, hhi, g37, g38, g39, g61, g62, G, σ, l, hrun⟩ := hA.p
  have htk : t < x.held / 2 ^ x.lt := Nat.lt_of_lt_of_le hhi hx.stop_le
  have hR := hx.readyE' hlo (Nat.le_of_lt hhi)
  have hE := hx.run_E hrun
  let env := c194.envAt k g st.data
  have hb : ∀ r (hr : r < 17), env.base r = (x.rsJ[r]'(by simp [rsJ]; omega)).1 := fun r hr ↦
    Env.base_eq (n := (x.rsJ[r]'(by simp [rsJ]; omega)).2)
      (by rw [show env.regions[r]? = _ from regions_rsH (c := c194) (by decide) hgh hr, List.getElem?_eq_getElem])
  obtain ⟨-, ⟨hcl, -, -, -, ha4, ha5, ha6, ha7, -, -, -⟩, -⟩ := hE
  have hfb := hx.fb_toNat; have := hx.rsp_lt; have := hx.S_le; have := hx.sr
  refine At2.walk hp hA w194 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨rsp0, rdi0, rsi0, rdx0, rcx0, r90, mem0⟩ := w194_0_regs
  have hk := hm.kept_ro hA.wf
  have hwi : writesWithin w194.S0 [(0, 0, 48)] = true := by
    have := w194_0
    simp only [callOk2, Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  have hW := hm.sameOutside_within hA.wf hwi
  have hrun1 := hx.run_stack hrun (fun a h ↦ (hx.lim_scratch (c := c194) rfl hgh.1 (by decide) h)) hW hk
    (hm.df.trans hrun.df)
  -- the call's registers and stack words
  have e0 : env.base 0 = x.fb := hb 0 (by decide)
  have hrsp : rspOf st1.data = x.fb := (hm.regs .rsp _ rsp0).trans (by
    show env.base 0 + BitVec.ofInt 64 0 = _; rw [e0]; exact BitVec.add_zero _)
  have hrdi : reg st1.data .rdi = x.ntt := (hm.regs .rdi _ rdi0).trans (by
    show env.load 6 24 8 = _
    rw [load_usize (env := env) (by rw [hb 6 (by decide)]; exact hcl (24, x.ntt.toNat) (by simp)), ofNat_toNat'])
  have hrsi : reg st1.data .rsi = x.taddr t := (hm.regs .rsi _ rsi0).trans g37
  have hrdx : reg st1.data .rdx = BitVec.ofNat 64 x.chunk := (hm.regs .rdx _ rdx0).trans g38
  have hrcx : reg st1.data .rcx = 0 := (hm.regs .rcx _ rcx0).trans rfl
  have hr9 : reg st1.data .r9 = BitVec.ofNat 64 x.p.logD := (hm.regs .r9 _ r90).trans
    (load_usize (env := env) (by rw [hb 11 (by decide), add_ofNat_zero]; exact ha4))
  have hreg0 : env.regions[0]? = some (x.fb, 216) := by
    rw [show env.regions[0]? = _ from regions_rsH (c := c194) (by decide) hgh (r := 0) (by decide)]; rfl
  have word : ∀ (o : Nat) (v : Sym), o + 8 ≤ 216 → (∀ u < 8, findWrite 0 (o + u) w194.S0.mem = some (v, u)) →
      wordOf st1.data.dmem (x.fb + BitVec.ofNat 64 o) 8 = (v.eval env).toNat := fun o v ho hw ↦
    ProverAsm.Commit.X64.RunLayers.word_write hm hreg0 ho hw
  have fw : ∀ (o : Nat) (v : Sym), ⟨0, o, 8, v⟩ ∈ w194.S0.mem → o ∈ [8, 16, 24, 32, 40] →
      ∀ u < 8, findWrite 0 (o + u) w194.S0.mem = some (v, u) := by
    intro o v hmem ho u hu
    rw [mem0] at hmem ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    simp only [List.mem_cons, List.not_mem_nil, or_false, Write.mk.injEq] at hmem
    rcases ho with rfl | rfl | rfl | rfl | rfl <;>
      rcases hmem with ⟨-, h, -, rfl⟩ | ⟨-, h, -, rfl⟩ | ⟨-, h, -, rfl⟩ | ⟨-, h, -, rfl⟩ | ⟨-, h, -, rfl⟩ |
        ⟨-, h, -, rfl⟩ <;> (try omega) <;> interval_cases u <;> rfl
  have usz : ∀ {a : BitVec 64} {n : Nat}, UsizeAt st.data.dmem a n → (BitVec.ofNat 64 n).toNat = n := fun hu ↦ by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu.1]
  have hw1 := word 8 (.load 12 0 8) (by decide) (fw 8 _ (by rw [mem0]; simp) (by simp))
  have hw2 := word 16 (.load 13 0 8) (by decide) (fw 16 _ (by rw [mem0]; simp) (by simp))
  have hw3 := word 24 (.load 14 0 8) (by decide) (fw 24 _ (by rw [mem0]; simp) (by simp))
  have hw4 := word 32 (.var 39) (by decide) (fw 32 _ (by rw [mem0]; simp) (by simp))
  have hw5 := word 40 (.lit 0) (by decide) (fw 40 _ (by rw [mem0]; simp) (by simp))
  have l12 : (Sym.load 12 0 8).eval env = BitVec.ofNat 64 x.p.numNtts :=
    load_usize (env := env) (by rw [hb 12 (by decide), add_ofNat_zero]; exact ha5)
  have l13 : (Sym.load 13 0 8).eval env = BitVec.ofNat 64 x.p.deepStart :=
    load_usize (env := env) (by rw [hb 13 (by decide), add_ofNat_zero]; exact ha6)
  have l14 : (Sym.load 14 0 8).eval env = BitVec.ofNat 64 (x.p.logD - x.lt) :=
    load_usize (env := env) (by rw [hb 14 (by decide), add_ofNat_zero]; exact ha7)
  have hk0 : x.k0 + t < 2 ^ 64 := by
    have := hx.sub_lt htk; have := hx.logD
    have : 2 ^ (x.p.logD - x.lt) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [l12, usz ha5] at hw1
  rw [l13, usz ha6] at hw2
  rw [l14, usz ha7] at hw3
  rw [show (Sym.var 39).eval env = g 39 from rfl, g39, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk0] at hw4
  have hpre := hx.layersPre htal hlogD htk hR hrun1 hrsp hrdi hrsi hrdx hrcx hr9 hw1 hw2 hw3 hw4 hw5
  have hlen : (x.taskKs (x.E t) t).length = x.chunk := by
    rw [length_taskKs]; unfold chunk; rw [Nat.mul_comm]
  have hrsp' : rspOf st1.data = rspOf x.m0 - BitVec.ofNat 64 208 := hrsp
  have rcOut : ∀ a, (InRange (x.taddr t) (8 * x.chunk) a ∨ scratch st1.data x.Sr a) → x.Out a := fun a h ↦
    h.elim (fun h ↦ hx.win_out (hx.task_win htk h).1) fun h ↦ hx.callee_out hrsp' (by omega) le_rfl h
  have hspec := hrl (x.rlArgs (x.E t) t)
  unfold runLayersLabel SpecOrStop at hspec
  beta_reduce at hspec
  refine (At2.callS (Stp := AtStop) (Qc := fun m m' ↦ RunLayersPost x.Sr (x.rlArgs (x.E t) t) m m' ∧ m'.df = false)
    hA hm hpc hspec hpre rfl w194_0
    (Rc := fun a ↦ InRange (x.taddr t) (8 * x.chunk) a ∨ scratch st1.data x.Sr a) fun st2 hq ↦ ?_).mono
    fun st' h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  obtain ⟨⟨hrows, hso, hsv⟩, hdf2⟩ := hq
  have hso' : SameOutside st1.data.dmem st2.data.dmem
      (fun p ↦ InRange (x.taddr t) (8 * x.chunk) p ∨ scratch st1.data x.Sr p) :=
    hso.mono fun p hp ↦ hp.imp_left fun h ↦ by
      have h' : InRange (x.taddr t) (8 * (x.taskKs (x.E t) t).length) p := h
      rwa [hlen] at h'
  have hks : KsAt st2.data.dmem (x.taddr t) (x.rows (x.E t) t) :=
    hx.ksAt_of_rows htk (length_rows _ _) fun r hr l hl ↦ by
      have := hrows r (by
        show r ∈ List.range (2 ^ (x.p.logD - (x.p.logD - x.lt)))
        rw [List.mem_range, show x.p.logD - (x.p.logD - x.lt) = x.lt by have := hx.ltLe; omega]; exact hr) l hl
      change BytesAt st2.data.dmem (Commit.off (x.taddr t) (8 * (r * x.p.numNtts + l)))
        (runLayersAt x.p.logD x.p.logD x.p.numNtts x.p.deepStart (x.p.logD - x.lt) (x.k0 + t) (x.taskKs (x.E t) t)
          r l).toBytes at this
      rw [hx.runLayersAt_task htk hr hl] at this
      exact this
  have hrunW := hx.run_write hrun1 hdef htk hR hso' (fun p hp ↦ (hx.callee_stk hrsp' (by omega) hp).1) hsv.2 hks hdf2
  have hgC : ∀ j, gC [] [] [] env st2.data j = g j := fun _ ↦ rfl
  have hgh2 : x.Gh (gC [] [] [] env st2.data) := hgh.congr fun i _ ↦ hgC i
  refine ⟨⟨hso'.mono fun a h ↦ .inr (.inl h), fun a h ↦ .inl (rcOut a h), fun r b n hr i hi hrc ↦ ?_, hsv.2, hsv.1⟩,
    fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq ↦ ?_,
    fun q hq ↦ by simp [c210, base] at hq, fun a h ↦ ?_,
    ⟨hgh2, (hgC 35).trans g35, hlo, hhi, (hgC 37).trans g37, (hgC 38).trans g38, (hgC 39).trans g39,
      (hgC 61).trans g61, (hgC 62).trans g62, _, _, _, hrunW⟩⟩
  · have hlt : r < 17 := lt_of_regions (c := c194) hr
    have hr' : x.rsJ[r]? = some (b, n) := (regions_rsH (c := c194) (by decide) hgh hlt).symm.trans hr
    exact rcOut _ hrc (cls_own ((hx.rsJ_cls hr').2.2 i hi))
  · have hb2 : ∀ r (hr : r < 17), (c210.envAt k (gC [] [] [] env st2.data) st2.data).base r =
        (x.rsJ[r]'(by simp [rsJ]; omega)).1 := fun r hr ↦
      Env.base_eq (n := (x.rsJ[r]'(by simp [rsJ]; omega)).2)
        (by rw [show (c210.envAt k (gC [] [] [] env st2.data) st2.data).regions[r]? = _ from
          regions_rsH (c := c210) (by decide) hgh2 hr, List.getElem?_eq_getElem])
    rcases List.mem_append.mp hq with hq | hq
    · simp only [aliasesT, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show gC [] [] [] env st2.data 61 = _
        rw [hgC, g61, hb2 6 (by decide)]
        exact (BitVec.add_zero _).symm
      · show gC [] [] [] env st2.data 62 = _
        rw [hgC, g62, hb2 14 (by decide)]
        exact (BitVec.add_zero _).symm
    · exact aliasesH_ok (by decide) hgh2 (hx.run_E hrunW) q hq
  · rcases covered_cov (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) w194_0_cov (fun _ h ↦ h) a h with h | h
    · exact .inl h
    · exact h.elim

end

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
