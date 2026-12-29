module

public import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Entry.Env
public meta import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Cuts

/-!
# `Vec<F192>::extend_trusted`: the entry's leaf into `four`

Before quadruple `0` of `R = n & mask4`.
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

/-- **The entry's leaf into `four`**, before quadruple `0` of `R = n & mask4`. -/
theorem entry_four (F : Facts rt S σ vs m0) {st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 48 (OutE σ S m0 vs) NoH entry (fun _ d ↦ d.df = false) (g0 48 m0) ⟨m0, Host.addrOf k⟩)
    (hm : Match (envE k m0) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + four.i))
    (hok : edgeOk2 [(20, .load 1 8 8), (21, nS), (26, .lit 0), (27, slotS), (28, RS), (25, RS),
      (24, .bin .add .W64 RS (.load 1 16 8)), (22, .bin .add .W64 (.var 4) (.lit 0)),
      (23, .bin .add .W64 slotS (.lit 0))] entry four 2 Sy [(0, 0, 48)] = true)
    (h8 : 192 ≤ vs.length) :
    ∃ R g', At2 k m0 48 (OutE σ S m0 vs) NoH four (PF rt σ vs m0 R 0) g' st1 := by
  have hlim : writesWithin Sy [(0, 0, 48)] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hN := F.N_eq
  have hn8 : 8 ≤ nOf vs := by show 8 ≤ vs.length / 24; omega
  have hlt := F.n_lt
  have hn : nOf vs = vs.length / 24 := rfl
  obtain ⟨hR1, hR2, hR3⟩ := mask4_props hn8 (by omega)
  have hlen : 24 * lenN m0 < 2 ^ 64 := by have := F.room; have := F.cap; omega
  have hRv : RS.eval (envE k m0) = BitVec.ofNat 64 (mask4 &&& nOf vs) := by
    show BinOp.apply .and .W64 (BitVec.ofNat 64 mask4) (nS.eval (envE k m0)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [nS_val F, BitVec.ofNat_and]
  have hdst : slotS.eval (envE k m0) = dstB m0 :=
    slotS_eval (envE_load (j := 1)) (envE_load (j := 2)) hlen
  refine ⟨mask4 &&& nOf vs, _, into_four F hA hm hpc hok (fun a h ↦ entry_cov F h)
    ⟨?_, by omega, hR1, hR2, envE_load (j := 1), nS_val F, hRv, ?_, rfl, hdst, ?_, ?_, ?_⟩⟩
  · exact com_step F hA hm hlim (com0 F) (fun a h ↦ entry_cov F h) fun i hi ↦ absurd hi (by simp)
  · show BinOp.apply .add .W64 (RS.eval (envE k m0)) ((envE k m0).load 1 (8 * 2) 8) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hRv, envE_load, ← ofNat_add', Nat.add_comm]
  · rw [Nat.mul_zero, Nat.sub_zero]
    exact hRv
  · show BinOp.apply .add .W64 ((envE k m0).vars 4) (BitVec.ofNat 64 0) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [envE_rsi]
  · show BinOp.apply .add .W64 (slotS.eval (envE k m0)) (BitVec.ofNat 64 0) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hdst]

end

end

end ProverX64V3Clmul.Shim.Start.ExtendLimbs
