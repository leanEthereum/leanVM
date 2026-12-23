module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitSites
public import ProverAsm.Witness.Commit
public import ProverAsm.Witness.TranscriptTier

/-!
# The dispatch kit's vtable premise is satisfiable

`proveVt_sat`: with every label at `0`, a memory of `48` zero bytes holds site 1's vtable
(`ProveVt`). Apart from `DispKitSites`: `ProverAsm.Witness.Commit` declares a global
`Kraken.Labels` instance, which a site importing it would elaborate against instead of the host's.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

/-! ## The vtable's premise -/

/-- Every label at `0`. -/
@[instance_reducible] def zLabels : Kraken.Labels where
  label? _ := some 0

/-- The vtable at `0`: `48` zero bytes, the `call` slot (`40`) the trampoline's address `0`. -/
def vtMem : DataMem := ProverAsm.Witness.Commit.storeAll {} [(0#64, 48, List.replicate 48 0)]

/-- **`ProveVt` is satisfiable**: with every label at `0`, `vtMem` holds site 1's vtable. -/
theorem proveVt_sat : @ProveVt zLabels (fun _ ↦ True) vtMem kitK1.vt kitK1.tramp := by
  let _ := zLabels
  have hh := ProverAsm.Witness.Commit.holdsAt_storeAll [(0#64, 48, List.replicate 48 0)] {}
    (by decide) (by decide) _ List.mem_cons_self
  have hw : WordAt vtMem (0#64 + BitVec.ofNat 64 40) 8 0 :=
    ⟨ProverAsm.Witness.Commit.mapped_at hh 40 8 (by decide),
      (ProverAsm.Witness.Commit.wordOf_at hh 40 8 (by decide)).trans (by decide)⟩
  exact ⟨⟨hw, ProverAsm.Witness.Commit.noWrap_of (by decide)⟩,
    ProverAsm.Witness.Commit.noWrap_of (by decide), fun _ _ ↦ trivial⟩

#guard_axioms proveVt_sat

end ProverX64V3Clmul.KeccakGkr.Prove
