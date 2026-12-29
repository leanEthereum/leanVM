module

public import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Entry.Env
public meta import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Cuts

/-!
# `Vec<F192>::extend_trusted`: the entry's leaf into `fin`

No triples.
-/

namespace ProverX64V3Clmul.Shim.Start.ExtendLimbs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Runtime.LibcWitness (wordOf_lt)
open ProverAsm.Bus.X64.LayoutTables.Extend (nS nS_eval gt_test eqv_test slotS slotS_eval)
open ProverX64V3Clmul.Prove.DecodeClosure7Map

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {vs : List UInt8}
  {m0 : MachineData}

/-- **The entry's leaf into `fin`**: no triples. -/
theorem entry_fin (F : Facts rt S σ vs m0) {st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 48 (OutE σ S m0 vs) NoH entry (fun _ d ↦ d.df = false) (g0 48 m0) ⟨m0, Host.addrOf k⟩)
    (hm : Match (envE k m0) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + fin.i))
    (hok : edgeOk2 [(24, .load 1 16 8)] entry fin 2 Sy [(0, 0, 48)] = true) (h0 : vs.length = 0) :
    ∃ g', At2 k m0 48 (OutE σ S m0 vs) NoH fin (PE rt σ vs m0) g' st1 := by
  have hlim : writesWithin Sy [(0, 0, 48)] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hn : nOf vs = 0 := by show vs.length / 24 = 0; rw [h0]
  refine ⟨_, into_fin F hA hm hpc hok (fun a h ↦ entry_cov F h) ⟨?_, ?_⟩⟩
  · exact com_step F hA hm hlim (com0 F) (fun a h ↦ entry_cov F h)
      fun i hi ↦ absurd hi (by rw [hn]; simp)
  · -- `Nat.add_zero` by `rw`, not by defeq: the kernel would unfold the word to check `x + 0 = x`.
    rw [hn, Nat.add_zero]
    exact envE_load (j := 2)

end

end

end ProverX64V3Clmul.Shim.Start.ExtendLimbs
