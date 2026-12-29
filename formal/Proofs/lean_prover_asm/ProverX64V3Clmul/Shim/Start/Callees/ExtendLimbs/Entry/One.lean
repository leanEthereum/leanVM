module

public import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Entry.Env
public meta import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Cuts

/-!
# `Vec<F192>::extend_trusted`: the entry's leaf into `one`

Before element `0`.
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

/-- **The entry's leaf into `one`**, before element `0`. -/
theorem entry_one (F : Facts rt S σ vs m0) {st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 48 (OutE σ S m0 vs) NoH entry (fun _ d ↦ d.df = false) (g0 48 m0) ⟨m0, Host.addrOf k⟩)
    (hm : Match (envE k m0) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + one.i))
    (hok : edgeOk2 [(20, .load 1 8 8), (21, nS), (24, .load 1 16 8), (25, .lit 0),
      (22, elemAt (.var 4) (.lit 0)), (23, elemAt (.load 1 8 8) (.load 1 16 8))] entry one 2 Sy
      [(0, 0, 48)] = true)
    (hN : vs.length ≠ 0) : ∃ g', At2 k m0 48 (OutE σ S m0 vs) NoH one (PO rt σ vs m0 0) g' st1 := by
  have hlim : writesWithin Sy [(0, 0, 48)] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  refine ⟨_, into_one F hA hm hpc hok (fun a h ↦ entry_cov F h) ⟨?_, F.n_pos hN, rfl, ?_, nS_val F,
    ?_, rfl, ?_, ?_⟩⟩
  · exact com_step F hA hm hlim (com0 F) (fun a h ↦ entry_cov F h) fun i hi ↦ absurd hi (by simp)
  · exact envE_load (j := 1)
  · -- `Nat.add_zero` by `rw`, not by defeq: the kernel would unfold the word to check `x + 0 = x`.
    rw [Nat.add_zero]
    exact envE_load (j := 2)
  · show (elemAt (.var 4) (.lit 0)).eval (envE k m0) = _
    rw [elemAt_eval]
    show (envE k m0).vars 4 + BitVec.ofNat 64 0 * _ = _
    rw [envE_rsi, src_elem]
  · show (elemAt (.load 1 8 8) (.load 1 16 8)).eval (envE k m0) = _
    rw [elemAt_eval]
    show (envE k m0).load 1 (8 * 1) 8 + (envE k m0).load 1 (8 * 2) 8 * _ = _
    rw [envE_load, envE_load]
    have h := dst_elem m0 0
    rw [Nat.add_zero] at h
    exact h

end

end

end ProverX64V3Clmul.Shim.Start.ExtendLimbs
