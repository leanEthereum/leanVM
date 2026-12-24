module

public import ProverAsm.Commit.X64.RunLayers.Driver.CallLone
public import ProverAsm.Commit.X64.RunLayers.Driver.StepBlk
public import ProverAsm.Commit.X64.RunLayers.Driver.SweepLone

/-!
# `run_layers`' driver: the lone-layer sweep over every block

`c275_step`: at `c275` (`AllP 1`, block `j` in ghost `26`) the code calls the lone-layer closure on block `j`
(`blk_call`); its contract (`LoneSpec`, a hypothesis) sweeps the block (`LonePost.toSweep`). `c279_step`: after the
call, on to the next block, the next head or the return.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.RunLayers (LoneArgs LonePre LonePost LoneSpec)
open ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers

set_option Elab.async false

@[expose] public section

/-- The lone-layer closure's label. -/
abbrev s2Label : Label :=
  "_RNCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6layersNtNtB6_8twiddles14AdditiveNttF6410run_layerss2_0B8_"

section
variable [Host] {k S Sc : Nat} {a : RunLayersArgs} {m0 : MachineData}

/-- **The lone-layer closure** in a sweep from `g 20` of radix `2^1`. -/
theorem lone_clo (h : RunLayersPre S a m0) (hSc : Sc + 224 ≤ S) (hlone : LoneSpec s2Label Sc)
    {done : (Nat → BitVec 64) → Nat → Bool}
    {g : Nat → BitVec 64} {d : MachineData} (hSw : SwP 1 done S a m0 g d) : CloOk S Sc a m0 1 capsL s2Label g := by
  obtain ⟨-, -, hfL, hLN, hrad, h21c, -⟩ := hSw
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ho, -, hN, -⟩ := pre_main h
  have h3 : 1 ≤ a.N - (g 20).toNat := hrad ▸ radixLayers_le _
  have src_or : g 21 = 0 ∨ ∃ xs, a.src = some (g 21, xs) := h21c.imp id fun h => h.2
  have hR8 : 2 * 2 ^ (a.N - (g 20).toNat - 1) = 2 ^ (a.N - (g 20).toNat) := by
    rw [← Nat.pow_succ']; congr 1; omega
  refine ⟨fun b => LonePre Sc (loneA a m0 (g 20).toNat b (g 21)),
    fun b => LonePost Sc (loneA a m0 (g 20).toNat b (g 21)),
    fun b => hlone _, fun b hb d hd hb' hk hF hC hrdi hrsi =>
      lone_pre h hSc hd hb' hk (le_trans ho hfL) (by omega) hb src_or hF hC hrdi hrsi,
    fun b d d' hPc hq => ⟨?_, hq.2.2.1, hq.2.2.2, fun r l hrj hl => ?_⟩⟩
  · have hso := hq.2.1
    rwa [loneA_blk (by omega), loneA_be (by omega)] at hso
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hgb, -⟩ := hPc
    refine (LonePost.toSweep hq (logD := a.N) (outer := a.outer) (pre_dim h).2 (pre_dim h).1
      (le_trans ho hfL) hLN hrad rfl rfl hgb
      (p := r) (l := l) (by show r / (2 * 2 ^ (a.N - (g 20).toNat - 1)) = _; rw [hR8]; exact hrj) hl).trans ?_
    show sweep (AdditiveNtt.standard a.dim) a.N a.outer a.sub (g 20).toNat
      (bufAt d.dmem (((srcOf a (g 21)).map (·.1)).getD a.bufPtr) a.numNtts) r l = _
    rw [srcOf_inP]

/-- **From `c275`**: the lone-layer closure on block `g 26`, to `c279`. -/
theorem c275_step (hp : Placed code k) (h : RunLayersPre S a m0) (hSc : Sc + 224 ≤ S) (hlone : LoneSpec s2Label Sc)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 224 (Out S a m0) NoH c275 (AllP 1 S a m0) g st) :
    Eventually (step1 Host.exe)
      (fun s ↦ (∃ g', At2 k m0 224 (Out S a m0) NoH c279 (RetP 1 S a m0) g' s ∧ μRet a g' < μAll a g) ∨ AtStop s)
      st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w275 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨rsp, rdi, rsi⟩ := r275
  exact blk_call h hSc rfl rfl rfl rfl (caps := capsL) (by decide)
    (lone_clo h hSc hlone hA.p.1) hA hm hpc e275 c275c rsp rdi rsi k275

/-- **From `c279`**: the next block, the next head or the return. -/
theorem c279_step (hp : Placed code k) (h : RunLayersPre S a m0) (hS : 224 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 224 (Out S a m0) NoH c279 (RetP 1 S a m0) g st) :
    Eventually (step1 Host.exe) (AfterRet k S a m0 c275 1 g) st := by
  obtain ⟨v9, v20, v26, v22, hnb, hLN, hN⟩ := end_vals h hA
  have hall : ∀ {b}, (SBool.not (SBool.cmp .eq .W64 (.var 22) (.var 26))).eval (c279.envAt k g st.data) = b →
      b = false → (g 26).toNat = 2 ^ ((g 20).toNat - a.outer) := fun hc hb => by
    have := cond_ne v22 v26 hnb (g 26).isLt hc
    rw [hb] at this
    exact (of_decide_eq_true this).symm
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w279 ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (end_blk rfl rfl rfl hA hm hpc e279a v279a fun he => by
      have := cond_ne v22 v26 hnb (g 26).isLt hc.1; simp [he] at this),
    fun st' ⟨hm, hc, hpc⟩ => .done _ (end_retR h hS rfl hA hm hpc x279 (hall hc.2.1 rfl)
      (of_decide_eq_true (cond_next1 v20 v9 (by omega) (by omega) hc.1))),
    fun st' ⟨hm, hc, hpc⟩ => .done _ (end_head h hS rfl hA hm hpc e279b v279b (hall hc.2.1 rfl)
      (by have := of_decide_eq_false (cond_next1 v20 v9 (by omega) (by omega) hc.1); omega)
      (by decide)), trivial⟩

end

end

end ProverAsm.Commit.X64.RunLayers.Driver
