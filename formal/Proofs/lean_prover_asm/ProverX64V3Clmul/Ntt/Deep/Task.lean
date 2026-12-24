module

public import ProverX64V3Clmul.Ntt.Deep.Head
public import ProverX64V3Clmul.Ntt.Deep.Layers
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
open ProverX64V3Clmul.Ntt.HandOver (load_usize load_byte add_ofNat_zero ofNat_toNat' add_ofNat)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- **The sink test** (`test %rdi,%rdi` on `a8`'s word): no sink. -/
def sinkC : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 15 0 8) (.load 15 0 8)) (.lit 0)

namespace DCtx

variable (x : DCtx)

/-- **At the non-deferred task** (`c194`), task `t`: its words (ghosts `37`, `38`), its index in the domain
(`39`), the captures (`61`) and `a7` (`62`). -/
def P194 [Kraken.Labels] (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.Gh g ∧ g 35 = BitVec.ofNat 64 t ∧ x.c.start ≤ t ∧ t < x.c.stop ∧ g 37 = x.taddr t ∧
    g 38 = BitVec.ofNat 64 x.chunk ∧ g 39 = BitVec.ofNat 64 (x.k0 + t) ∧ g 61 = x.cl ∧ g 62 = x.a7 ∧ x.Run t d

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

end

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
