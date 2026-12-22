module

public import NativeRustcVmX64.Ring.Coeff.Entry

/-! The coefficient routine copies `g` once. Each of its eight rows multiplies the current
working array by `f[p]`, then replaces that array with its eighth Frobenius powers. -/
namespace NativeRustcVmX64.Ring.Coeff

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVm.Ring NativeRustcVmX64.Vm.RingCoefficients
open NativeVm.Model

set_option Elab.async false

variable [Host] {m : MachineData} {k : Nat}

private theorem finish (h : RingCoefficientsPre m) (hp : Placed code k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b19Offset)) (hc : Ctx m 8 st.data) (hr : Rows m 8 0 st.data) :
    Eventually (step1 Host.exe) (fun fin ↦ fin.pc = retOf m ∧ rspOf fin.data = rspOf m + 8#64 ∧
      RingCoefficientsPost m fin.data) st := by
  have hwf := bareWF (ret := 0) h hc.frame.kept
  have hin : Match (frameEnv m st.data 304 []) plain st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hc.frame.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b19_in_code (by simp [b19]) hp) run_b19 hwf nofun hpc hin fun fin hm hf ↦ ?_
  obtain ⟨hsv, hsp⟩ := hc.frame.epilogue hwf hm (by decide +kernel)
  have hs : SameOutside st.data.dmem fin.data.dmem (fun _ ↦ False) := by
    intro q _
    exact hm.get?_mem0 hwf (by rintro ⟨w, hw, _⟩; cases hw)
  have hw := NativeRustcVm.BytesAt.of_sameOutside hr.1 hs nofun
  have hmodel : (rc m 8).1 = ringCoefficients (arr m (f m) ringWidth) (arr m (g m) ringWidth) := by
    have hl : (NativeRustcVm.ewsOf m.dmem (f m) 8).length = 8 := by simp
    calc
      (rc m 8).1 = (rc m (NativeRustcVm.ewsOf m.dmem (f m) 8).length).1 :=
        congrArg (fun p ↦ (rc m p).1) hl.symm
      _ = _ := rcAt_length _ _
  rw [hmodel] at hw
  refine .done _ ⟨hf.trans (hc.frame.load_ret h.1 frameLe), hsp, hw, ?_, hsv⟩
  exact fun q hq ↦ (hs q nofun).trans (hc.same q hq)

private theorem turns (h : RingCoefficientsPre m) (hp : Placed code k) (hmul : MulSpec) (hsq : SqSpec) :
    ∀ n p, p + n = 7 → ∀ {st : MachineState}, st.pc = Host.addrOf (k + b2Offset) → Ctx m 8 st.data →
      Bases m p st.data → WorkG m p 0 st.data → Rows m p 0 st.data →
      Eventually (step1 Host.exe) (fun fin ↦ fin.pc = retOf m ∧ rspOf fin.data = rspOf m + 8#64 ∧
        RingCoefficientsPost m fin.data) st := by
  intro n
  induction n with
  | zero =>
    intro p hp7 st hpc hc hb hg hr
    have he : p = 7 := by omega
    subst p
    refine turn h hp hmul hsq (by decide) hpc hc hb hg hr fun fin hf hc _ _ hr ↦ ?_
    exact finish h hp (by simpa only [ite_eq_right (by decide : ¬7 < 7)] using hf) hc hr
  | succ n ih =>
    intro p hp7 st hpc hc hb hg hr
    refine turn h hp hmul hsq (by omega) hpc hc hb hg hr fun fin hf hc hb hg hr ↦ ?_
    have hp' : p < 7 := by omega
    exact ih (p + 1) (by omega) (by simpa only [ite_eq_left hp'] using hf) hc hb hg hr

/-- `ring_coefficients` writes the exact 64 cubic-field coefficients. -/
public theorem ringCoefficients_spec (hp : Placed code k) (hmul : MulSpec) (hsq : SqSpec) (hmcpy : CopySpec) :
    Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.RingCoefficients.entryLabel) RingCoefficientsPre RingCoefficientsPost := by
  intro m h
  exact enter h hp hmcpy fun fin hpc hc hb hg hr ↦ turns h hp hmul hsq 7 0 rfl hpc hc hb hg hr

end NativeRustcVmX64.Ring.Coeff
