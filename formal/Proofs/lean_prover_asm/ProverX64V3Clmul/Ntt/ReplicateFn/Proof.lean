module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Ntt.ReplicateFn.Pool

/-!
# `source::replicate`'s contract from its parts (x86-64)

`replicateFn_spec`: the entry (`entry`: the frame, `replicas = len / msg_len`, the closure's captures,
`__tls_get_addr`), `IN_TASK` and the split (`task_spec`), the inline copy loop (`inline_path`) or the pool's
path (`pool_path`: the lock, the wake loop, `drain`, the join), each ending at `IN_TASK`'s clear, and the
return (`done_spec`), which gives `ReplicateFnPost` (`RInv.post`).
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.SourceReplicate (code)
open ProverX64V3Clmul.Ntt.Replicate (ReplSpec replStack)

public section

variable [Host] {k : Nat}

/-- **`source::replicate`'s contract**, under its callees' contracts: `__tls_get_addr` with `St` bytes of
stack, `memcpy` with `Smc` (the inline loop's copies) and the task closure's (`ReplSpec`, the pool's claims),
the pool's `drain` with the closure's stack, and the futex wake with `Sw`, each below `replicate`'s
`176`-byte frame in its `S` bytes. -/
theorem replicateFn_spec (hp : Placed code k) {rt : Runtime} {S : Nat} {cell tb : BitVec 64} {off : Nat}
    {St Smc Sw : Nat} (htls : TlsGetAddrSpec rt St tb) (hplt : PltJmp "__tls_get_addr") (hSt : St + 176 ≤ S)
    (hmc : MemcpySpec Smc) (hSmc : Smc + 176 ≤ S) (hrepl : ReplSpec Smc)
    (hd : DrainSpecRaceFree rt (replStack Smc) cell off) (hSd : replStack Smc + drainFrame + 176 ≤ S)
    (hwake : FutexWakeSpec Sw) (hSw : Sw + 176 ≤ S) : ReplicateFnSpec rt S cell tb off := by
  intro σ T pool wp sc numNtts firstRow held msgRows msgW htb hoff m hpre
  subst htb hoff
  let X : RX := ⟨S, σ, T, pool, wp, cell, sc, numNtts, held, msgRows, msgW, m⟩
  have h : X.Pre rt := hpre
  have hS : 176 ≤ X.S := by show 176 ≤ S; omega
  have done : ∀ σ' lc st, AtDone k rt X σ' lc st → Eventually (step1 Host.exe) (Goal rt X firstRow) st :=
    fun _ _ _ hD ↦ done_spec hp h hS hD firstRow
  exact entry (X := X) hp h htls hplt hSt fun σ1 st hA ↦
    task_spec hp h hS hA
      (fun st' hG ↦ Eventually.bind (inline_path hp h hS hmc hSmc hG) fun st'' hD ↦ done σ1 _ st'' hD)
      fun st' hT hN hG ↦ Eventually.bind (pool_path hp h hS hT hN hrepl hd hSd hwake hSw hG) fun st'' hD ↦
        hD.elim (fun ⟨σ', lc, hD⟩ ↦ done σ' lc st'' hD) fun hstop ↦ .done _ (.inr hstop)

end

#guard_axioms ProverX64V3Clmul.Ntt.ReplicateFn.replicateFn_spec

end ProverX64V3Clmul.Ntt.ReplicateFn
