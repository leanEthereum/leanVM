module

public import ProverAsm.Commit.X64.Merkle.EdgeE
public import ProverAsm.Commit.X64.Merkle.EdgeA
public import ProverAsm.Commit.X64.Merkle.EdgeK
public import ProverAsm.Commit.X64.Merkle.EdgeMB
public import ProverAsm.Commit.X64.Merkle.EdgeB
public import ProverAsm.Commit.X64.Merkle.EdgeL
public import ProverAsm.Commit.X64.Merkle.EdgeC2
public import ProverAsm.Commit.X64.Merkle.EdgeC1
public import ProverAsm.Heavy

/-!
# `MerkleBuilder::new`'s contract

`new_spec`: on a host that places the pinned code at `k`, with `new`'s label there, `new` meets `NewSpec`,
given the callees' contracts (`malloc`, `calloc` with the direction flag, `keccak_f`) and a stack of the frame
and the callees'. The run goes through the cuts by `Cfg.spec2`, each step one edge module's.
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul.Commit.MerkleBuilderNew

public section

/-- **`MerkleBuilder::new` meets its contract.** -/
theorem new_spec [Host] {k : Nat} (hp : Placed code k) (hent : Kraken.label! newLabel = Host.addrOf k)
    {rt : Runtime} {S Srt lanes : Nat} (hS : 608 + Sc Srt ≤ S) (hmal : MallocSpec rt Srt)
    (hcal : CallocSpec rt Srt) (hkf : ProverAsm.Statement.Keccak.KeccakFSpec) : NewSpec rt S lanes := by
  intro σ0 nl rw dw lw m0 hpre
  rw [hent]
  refine Cfg.spec2 node (fun _ => Hp Srt σ0 m0) (fact rt σ0 m0 nl rw dw lw) μ
    (Q := Done rt S lanes nl rw dw lw σ0 m0) (fun j g st h => ?_) (j := 0) (rel := rtRel σ0.own)
      (entry_at (k := k) hpre hS).toRel
  match j, h with
  | 0, h => exact step0 hp hpre hS hmal h
  | 1, h => exact step1 hp hpre hS hkf h
  | 2, h => exact stepK hp hpre hS hkf h
  | 3, h => exact stepM hp hpre hS hmal h
  | 4, h => exact stepB hp hpre hS hcal h
  | 5, h => exact stepL hp hpre hS hcal h
  | 6, h => exact stepC2 hp hpre hS hcal h
  | _ + 7, h => exact (stepC1 hp hpre hS h).mono fun _ h => .inl h

end

#guard_axioms new_spec

end ProverAsm.Commit.X64.Merkle
