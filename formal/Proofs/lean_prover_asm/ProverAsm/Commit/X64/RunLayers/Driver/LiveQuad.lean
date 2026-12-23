module

public import ProverAsm.Commit.X64.RunLayers.Driver.LiveStep
public import ProverAsm.Commit.X64.RunLayers.Driver.StepQuad

/-!
# `run_layers`' driver: the radix-4 sweep's live loop

`c173_step` from a run's first row, `c180_step` within a run, `c171_step` after a run's call: the generic steps
(`LiveStep`) on this sweep's walks, with the radix-4 closure's contract (`QuadSpec`, a hypothesis). The panic block
`295`, `split_at`'s check that a run fits in the rows left, is unreachable: a run is shorter than the rows left
(`RunP`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.RunLayers (QuadSpec)
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers

set_option Elab.async false

@[expose] public section

section
variable [Host] {k S Sc : Nat} {a : RunLayersArgs} {m0 : MachineData}

/-- **From `c173`**, a run's first row: its call when it is the last row, else into the run. -/
theorem c173_step (hp : Placed code k) (h : RunLayersPre S a m0) (hSc : Sc + 224 ≤ S) (hquad : QuadSpec s1Label Sc)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 224 (Out S a m0) NoH c173 (LvP 2 S a m0) g st) :
    Eventually (step1 Host.exe) (fun s ↦
      (∃ g', At2 k m0 224 (Out S a m0) NoH c171 (EndP 2 S a m0) g' s ∧ μEnd a g' < μLv a g) ∨
      (∃ g', At2 k m0 224 (Out S a m0) NoH c180 (RunP 2 S a m0) g' s ∧ μRun a g' < μLv a g) ∨ AtStop s) st := by
  obtain ⟨rsp, rdi, rsi⟩ := r173
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w173 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (lv_one (A := c173) (B := c171) (lbl := s1Label) h hSc rfl rfl rfl rfl (caps := capsQ) (by decide) (quad_clo h hSc hquad hA.p.1) hA hm hpc e173a c173c
      rsp rdi rsi k173 hc.1).mono fun _ hs => hs.imp_right .inr
  · exact .done _ (.inr (.inl (lv_edge h (by omega) rfl rfl rfl rfl rfl rfl hA hm hpc e173b v173b hc.1)))

/-- **From `c180`**, within a run: the run's call at its end or its last row, or the next row. -/
theorem c180_step (hp : Placed code k) (h : RunLayersPre S a m0) (hSc : Sc + 224 ≤ S) (hquad : QuadSpec s1Label Sc)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 224 (Out S a m0) NoH c180 (RunP 2 S a m0) g st) :
    Eventually (step1 Host.exe) (fun s ↦
      (∃ g', At2 k m0 224 (Out S a m0) NoH c171 (EndP 2 S a m0) g' s ∧ μEnd a g' < μRun a g) ∨
      (∃ g', At2 k m0 224 (Out S a m0) NoH c180 (RunP 2 S a m0) g' s ∧ μRun a g' < μRun a g) ∨ AtStop s) st := by
  obtain ⟨rspa, rdia, rsia⟩ := r180a
  obtain ⟨rspc, rdic, rsic⟩ := r180c
  have hclo := quad_clo h hSc hquad hA.p.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w180 ⟨trivial, rfl, trivial, rfl, trivial⟩ ?_
  refine ⟨fun _ ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · obtain ⟨-, -, -, -, -, -, -, h29l, -⟩ := hA.p
    exact absurd (cond_above (x := .var 29) (y := .var 28) (ofNat_of_toNat rfl) (ofNat_of_toNat rfl)
      (by exact (g 29).isLt) (by exact (g 28).isLt) hc.1) (Nat.lt_asymm h29l)
  · exact (run_end (A := c180) (B := c171) (lbl := s1Label) h hSc rfl rfl rfl rfl (caps := capsQ) (by decide) hclo hA hm hpc e180a c180a rspa rdia rsia k180a
      hc.2.1).mono fun _ hs => hs.imp_right .inr
  · exact .done _ (.inr (.inl (run_next h (by omega) rfl rfl rfl rfl rfl hA hm hpc e180b v180b hc.1 hc.2.1)))
  · exact (run_last (A := c180) (B := c171) (lbl := s1Label) h hSc rfl rfl rfl rfl (caps := capsQ) (by decide) hclo hA hm hpc e180c c180c rspc rdic rsic k180c
      hc.1 hc.2.1).mono fun _ hs => hs.imp_right .inr

/-- **From `c171`**, after a run's call: the next run, or, no row left, the next head or the return. -/
theorem c171_step (hp : Placed code k) (h : RunLayersPre S a m0) (hS : 224 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 224 (Out S a m0) NoH c171 (EndP 2 S a m0) g st) :
    Eventually (step1 Host.exe) (fun s ↦ Fin S a m0 s ∨
      (∃ g', At2 k m0 224 (Out S a m0) NoH c44 (Inv44 S a m0) g' s ∧ μHead a g' < μEnd a g) ∨
      (∃ g', At2 k m0 224 (Out S a m0) NoH c173 (LvP 2 S a m0) g' s ∧ μLv a g' < μEnd a g)) st := by
  obtain ⟨hSw, p, rs, i, hlv, hlen, -⟩ := hA.p
  obtain ⟨v9, v20, -, hLN, hN, -⟩ := sw_vals' h hA hSw
  have he : ∀ {b}, (SBool.cmp .eq .W64 (.var 28) (.var 29)).eval (c171.envAt k g st.data) = b →
      decide ((g 28).toNat = (g 29).toNat) = b := fun hb =>
    cond_eqS (x := .var 28) (y := .var 29) (u := (g 28).toNat) (v := (g 29).toNat) (ofNat_of_toNat rfl) (ofNat_of_toNat rfl) (g 28).isLt (g 29).isLt hb
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w171 ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (.inl ?_), fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr (.inl ?_)),
    fun st' ⟨hm, hc, hpc⟩ =>
      .done _ (.inr (.inr (end_lv h hS rfl rfl rfl rfl rfl hA hm hpc e171b v171b hc.1))),
    trivial⟩
  · exact sw_ret h hS rfl hA hSw (doneR_all hlv (by omega) (of_decide_eq_true (he hc.2.1))) hm hpc x171
      (of_decide_eq_true (cond_next v20 v9 (r := 2) (by omega) (by omega) hc.1))
  · obtain ⟨g', hA', hμ⟩ := sw_head h hS rfl hA hSw (doneR_all hlv (by omega) (of_decide_eq_true (he hc.2.1))) hm hpc
      e171a v171a (by have := of_decide_eq_false (cond_next v20 v9 (r := 2) (by omega) (by omega) hc.1); omega)
      (by decide)
    exact ⟨g', hA', hμ.trans_le (Nat.le_add_right _ _)⟩

end

end

end ProverAsm.Commit.X64.RunLayers.Driver
