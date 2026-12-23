module

public import Elf.X64.Sym.Walk
public import Elf.X64.Frame
public import Bridge.ProverAsm.Statement.Runtime.Basic
public import Elf.X64.Sym.Cfg.Rt

/-!
# A walk's leaves with the direction flag

`walk_df`: a walk's leaves, the direction flag kept (`DfKept`). A call of a stop entry from a
walk's cut is `Elf.X64.Sym.Cfg.Rt`'s `stop_call`, from `stopS`.
-/

namespace ProverX64V3Clmul

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

public section

variable [Host] {k : Nat} {code : List Directive}

/-- **A walk's leaves**, with the direction flag kept. -/
theorem walk_df {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k) (hdk : DfKept)
    {i : Nat} {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv) {env : Env}
    (hwf : env.WFRo) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st' ∧ st'.data.df = st.data.df) st :=
  ((walk_cases hp hw hwf hret hpc hm (R := fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st')
    fun lf hlf _ h ↦ .done _ ⟨lf, hlf, h⟩).dfKept hdk).mono fun _ ⟨⟨lf, hlf, h⟩, hdf⟩ ↦
      ⟨lf, hlf, h, hdf⟩

end

end ProverX64V3Clmul
