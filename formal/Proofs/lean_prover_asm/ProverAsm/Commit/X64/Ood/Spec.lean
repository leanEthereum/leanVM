module

public import ProverAsm.Commit.X64.Ood.Append
public import ProverAsm.Commit.X64.Ood.Join
public import ProverAsm.Heavy
public meta import ProverAsm.Commit.X64.Ood.Walks

/-!
# `ood_sample`'s contract (`OodSpec`)

The fragment's cuts chained: from the start (`start_at`) `sample_vec` (`sv_call`), `mle_eval_par` (`me_call`), the
grind check and `duplex` (`cM_step`), the store (`cJ_step`), `do_reserve_and_handle` when the proof is full
(`res_call`, `cR_step`), the append to the stop (`cW_step`). The callees' contracts are hypotheses, each with its
stack budget `Sr + 8 ≤ S`.
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (SampleVecSpec DuplexSpec ReserveSpec duplexStack)
open ProverAsm.Contract.Commit.MleEvalPar
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

public section

/-- **`ood_sample`'s contract** at `prove_execution`'s site (`proveOodLoc`), from directive 3677 to 3748 of the code
placed at `k`, under the contracts of its callees `sample_vec`, `mle_eval_par`, `duplex` and
`do_reserve_and_handle`, each called with `Sr + 8 ≤ S` bytes of stack (`duplex` with its own). -/
theorem ood_spec [Host] {k : Nat} (hp : Placed code k) {rt : Runtime} {S Sr : Nat} {cell tb : BitVec 64} {off : Nat}
    {tlsIndex dtpoff : BitVec 64} (hS8 : 8 ≤ S) (hSr : Sr + 8 ≤ S) (hDS : duplexStack + 8 ≤ S)
    (hsv : SampleVecSpec rt Sr) (hmle : MleEvalParSpec rt Sr cell tb off tlsIndex dtpoff) (hDup : DuplexSpec)
    (hRS : ReserveSpec rt Sr) :
    OodSpec rt S cell tb off tlsIndex dtpoff (Host.addrOf (k + 3677)) (Host.addrOf (k + 3748)) proveOodLoc := by
  intro σ0 T pool wp sc sponge proof buf cap0 stack htb hoff m0 h
  subst htb hoff
  have hR : ∀ st, AtStop st → (fun st ↦ (st.pc = Host.addrOf (k + 3748) ∧
      OodPost rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0 st.data) ∨ AtStop st) st :=
    fun _ h => .inr h
  have hW : ∀ g' st', At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) cW
      (PW rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0) g' st' →
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3748) ∧
        OodPost rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0 st.data) ∨ AtStop st) st' :=
    fun _ _ hA => (cW_step h hS8 hp hA).mono fun _ h => .inl h
  have hJ : ∀ g' st', At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) cJ
      (PJ rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0) g' st' →
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3748) ∧
        OodPost rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0 st.data) ∨ AtStop st) st' :=
    fun _ _ hA => cJ_step hp h hS8 hA hR (fun _ _ hlf hm hpc hret => (res_call h hS8 hSr hRS hA hlf hm hpc hret).bind
      fun _ h2 => h2.elim (fun hA2 => cR_step h hS8 hp hA2 hW) fun h2 => .done _ (.inr h2)) hW
  have hA0 := start_at (k := k) (P := P0 m0) (H := fun _ _ => False) h hS8
    (fun _ hp => outO_not (S := S) (σ0 := σ0) (pool := pool) (wp := wp) (T := T) (sc := sc) (buf := buf)
      (cap0 := cap0) hp) rfl
  refine c0_step hp hA0 fun st1 hm hpc hret => (sv_call h hSr hsv hA0 hm hpc hret).bind fun _ h2 => ?_
  rcases h2 with hS | h2
  · refine cS_step hp hS fun st3 hm3 hpc3 hret3 => (me_call h hS8 hSr hmle hS hm3 hpc3 hret3).bind fun _ h4 => ?_
    rcases h4 with hM | h4
    · exact cM_step hp h hS8 hM hDS hDup hR hJ
    · exact .done _ (.inr h4)
  · exact .done _ (.inr h2)

#guard_axioms ood_spec

end

end ProverAsm.Commit.X64.Ood
