module

public import ProverAsm.Commit.X64.Keep.Inv
public import ProverAsm.Commit.X64.Keep.Stops
public import ProverAsm.Commit.X64.Keep.Walks
public meta import ProverAsm.Commit.X64.Keep.Walks

/-!
# `commit_keeping` from its start to `MerkleBuilder::new`'s return (`c0` to `cN`)
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {m0 : MachineData}

/-- The facts at `c0`: the direction flag clear, the runtime at `σ0`'s successors. -/
def P0 (rt : Runtime) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (_ : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ, RtK rt σ0 T sc m0 σ d

theorem c0_step (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) c0 (P0 rt σ0 T sc m0) g st)
    {R : MachineState → Prop} (hR : ∀ st, AtStop st → R st)
    (hnew : ∀ st1 : MachineState, Match (c0.envAt k g st.data) w0.S5 st1.data →
      st1.pc = Kraken.Labels.label! newLabel → retOf st1.data = Host.addrOf (k + 3314) →
      Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe) R st := by
  have hrs : c0.rs[0]? = some (17, 2896) := rfl
  refine At2.walk (cuts := cuts) (jt := jt) hp hA w0 ⟨trivial, trivial, trivial, trivial, trivial, rfl, trivial⟩ ?_
  obtain ⟨r0, r1, r2, r3, r4⟩ := w0_stop_rsp
  refine ⟨fun s h => (stop_leaf hp hA hrs h.1 r0 (by decide) h.2.2).mono fun _ h => hR _ h,
    fun s h => (stop_leaf hp hA hrs h.1 r1 (by decide) h.2.2).mono fun _ h => hR _ h,
    fun s h => (stop_leaf hp hA hrs h.1 r2 (by decide) h.2.2).mono fun _ h => hR _ h,
    fun s h => (stop_leaf hp hA hrs h.1 r3 (by decide) h.2.2).mono fun _ h => hR _ h,
    fun s h => (stop_leaf hp hA hrs h.1 r4 (by decide) h.2.2).mono fun _ h => hR _ h,
    fun s h => hnew s h.1 h.2.2.1 h.2.2.2, trivial⟩

end

end

end ProverAsm.Commit.X64.Keep
