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
abbrev Lt (x y : Nat × Nat) : Prop := ¬elem.Le y x

theorem lt_le {a b : Nat × Nat} (h : Lt a b) : elem.Le a b := Nat.le_of_lt (Nat.lt_of_not_le h)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List (Nat × Nat)} {m0 : MachineData}

/-- **From `fin`**: a non-descending run returns; a strictly descending one starts the reverse. -/
theorem fin_step (hp : Placed code k) (hpre : Pre elem rt S σ xs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP elem k S xs m0 (fin elem.H) (PFin elem rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (fun st' => DoneP elem rt S σ xs m0 st' ∨
      ∃ g', AtP elem k S xs m0 rv (PRv Lt rt σ xs m0) g' st') st := by
  have hb := hA.p.1
  have e5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have e4 : g 4 = BitVec.ofNat 64 xs.length := (hA.fixed.regs .rsi).trans (rsi_eq hpre)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wFin ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (fin_ret hpre (Nat.zero_le S) hA hm hpc okFinRet wwFin0 hc.1))
  · have hb' := base_leaf hpre (Nat.zero_le S) hA rfl hb hm wwFin1 rfl
    exact .done _ (.inr ⟨_, to_rv (R := frame) hpre (Nat.zero_le S) hA rfl rfl hm hpc okFinRv
      (fun a h => absurd h (noLim (by decide))) rfl
      (rv_init hpre e5 e4 hb'.1 hb'.2.1 (fin_desc hpre hA hc.1) hb'.2.2)⟩)

end

end

end ProverAsm.Bus.X64.Sort.IpnRange
