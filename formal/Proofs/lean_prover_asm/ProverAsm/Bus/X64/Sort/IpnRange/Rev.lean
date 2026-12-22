module

public import ProverAsm.Bus.X64.Sort.IpnRange.Walks
public import ProverAsm.Bus.X64.Sort.IpnKey.Scan

/-!
# `ipnsort<Range<usize>>`: a run over the whole slice

`fin_step`: a non-descending run returns, the slice sorted as it is; a strictly descending one starts the reverse
(`Ipn16`), by `start`: `Lt`.
-/

namespace ProverAsm.Bus.X64.Sort.IpnRange

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey ProverAsm.Bus.X64.Sort.Ipn16
open ProverX64V3Clmul.Bus.Closure10Closure2Closure0

set_option Elab.async false

@[expose] public section

/-- The run's strict order: by `start`. -/
abbrev Lt (x y : Nat × Nat) : Prop := x.1 < y.1

theorem le_trans' : ∀ a b c : Nat × Nat, elem.Le a b → elem.Le b c → elem.Le a c :=
  fun _ _ _ h1 h2 => Nat.le_trans h1 h2

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List (Nat × Nat)} {m0 : MachineData}

/-- **From `fin`**: a non-descending run returns; a strictly descending one starts the reverse. -/
theorem fin_step (hp : Placed code k) (hpre : Pre elem rt S σ xs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP 16 k S xs m0 fin (PFin elem rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (fun st' => DoneP elem rt S σ xs m0 st' ∨
      ∃ g', AtP 16 k S xs m0 rv (PRv Lt rt σ xs m0) g' st') st := by
  obtain ⟨hb, h18, h19, hdesc, -⟩ := hA.p
  have hv := hb.2.2
  have hn := hpre.2.2.2.1
  have hlb := slice_end hpre
  have h59 := len59 hpre
  have k0 := kb_toNat hv (show 0 < xs.length by omega)
  have k1 := kb_toNat hv (show 1 < xs.length by omega)
  have e5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have e4 : g 4 = BitVec.ofNat 64 xs.length := (hA.fixed.regs .rsi).trans (rsi_eq hpre)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wFin ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (fin_ret hpre hA hm hpc okFinRet wwFin0 hc.1))
  · have hc1 : (SBool.not (.cmp .ult .W64 (.var 19) (.var 18))).eval (fin.envAt k g st.data) = false := hc.1
    simp only [ev_not, ev_ult, ev_var, Coarsen.envAt_vars, h18, h19, k0, k1, Bool.not_eq_false',
      decide_eq_true_eq] at hc1
    have hb' := base_leaf hpre hA rfl hb hm wwFin1
    let E := fin.envAt k g st.data
    have hend : endS.eval E = reg m0 .rdi + BitVec.ofNat 64 (16 * xs.length) := ev_endS e5 e4 (by omega)
    refine .done _ (.inr ⟨_, to_rv (R := frame) hpre (Nat.zero_le S) hA rfl rfl hm hpc okFinRv (fun a h => absurd h (noLim (by decide))) rfl
      ⟨hb'.1, hb'.2.1, hdesc hc1, 0, by omega, by rw [Nat.mul_zero, revK_zero]; exact hb'.2.2, rfl, hend, ?_, ?_,
        ?_, ?_, ?_⟩⟩)
    · show BinOp.apply .and .W64 (BitVec.ofNat 64 288230376151711742)
        (BinOp.apply .shr .W64 (g 4) (BitVec.ofNat 64 1)) = _
      rw [e4]; exact cnt_eq _ h59
    · show g 5 = _
      rw [e5]; exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (endS.eval E) = _
      rw [hend, ev_add', BitVec.add_comm, add_neg_lit _ (c := 32) (by decide) (by omega)]
      congr 2; omega
    · show BinOp.apply .add .W64 (g 5) (BitVec.ofNat 64 16) = _
      rw [ev_add', e5]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600) (endS.eval E) = _
      rw [hend, ev_add', BitVec.add_comm, add_neg_lit _ (c := 16) (by decide) (by omega)]
      congr 2; omega

end

end

end ProverAsm.Bus.X64.Sort.IpnRange
