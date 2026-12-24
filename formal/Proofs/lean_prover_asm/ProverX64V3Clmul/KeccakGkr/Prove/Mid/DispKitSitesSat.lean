module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitSites
public import ProverAsm.Witness.Commit
public import ProverAsm.Witness.TranscriptTier
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# The dispatch kit's premises are satisfiable

`kitD1` and `kitI1` (`DispKitSites`) are the kit's hypotheses on the code; `proveVt_sat` is a memory
with the job's vtable (`ProveVt`); the run's blocks may be none (`∀ b ∈ [], 0 < b.2`). Apart from
`DispKitSites`: `ProverAsm.Witness.Commit` declares a global `Kraken.Labels` instance, which sites
importing `DispKitSites` must not see.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 ProverAsm.Runtime

public section

/-! ## The vtable's premise -/

/-- Every label at `0`. -/
@[instance_reducible] def zLabels : Kraken.Labels where
  label? _ := some 0

/-- The vtable at `0`: `48` zero bytes, the `call` slot (`40`) the trampoline's address `0`. -/
def vtMem : DataMem := ProverAsm.Witness.Commit.storeAll {} [(0#64, 48, List.replicate 48 0)]

/-- **`ProveVt` is satisfiable**: with every label at `0`, `vtMem` holds every vtable, so all of
`ProvePre`'s (`vt`, `vtS`, `vtV`) at once. -/
theorem proveVt_sat (l tramp : Label) : @ProveVt zLabels (fun _ ↦ True) vtMem l tramp := by
  let _ := zLabels
  have ha : addrOf l = 0#64 := rfl
  have ht : Kraken.label! tramp = 0 := rfl
  show ProveVt _ _ _ _
  unfold ProveVt
  rw [ha, ht]
  have hh := ProverAsm.Witness.Commit.holdsAt_storeAll [(0#64, 48, List.replicate 48 0)] {}
    (by decide) (by decide) _ List.mem_cons_self
  have hw : WordAt vtMem (0#64 + BitVec.ofNat 64 40) 8 0 :=
    ⟨ProverAsm.Witness.Commit.mapped_at hh 40 8 (by decide),
      (ProverAsm.Witness.Commit.wordOf_at hh 40 8 (by decide)).trans (by decide)⟩
  exact ⟨⟨hw, ProverAsm.Witness.Commit.noWrap_of (by decide)⟩,
    ProverAsm.Witness.Commit.noWrap_of (by decide), fun _ _ ↦ trivial⟩

#guard_axioms proveVt_sat

end

end ProverX64V3Clmul.KeccakGkr.Prove
