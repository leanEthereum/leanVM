module

public import NativeRustcVmArm.KeccakGkr.VerifyLayer.Model
public import NativeRustcVmArm.Bus.GkrModel

/-! Model lemmas for the unrolled `verify_layer` calls. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6

open NativeVm.Model LeanVM.Parameters LeanVM.Protocol.Verifier

@[expose] public section

/-- The suffix of the twelve layers, starting at `j`. -/
def layersFrom (logSteps j : Nat) (c : KeccakClaimW) : VM KeccakClaimW :=
  (List.range' j (keccakDepth - j)).foldlM (fun c step ↦ verifyKeccakLayer logSteps step c) c

end

public section

theorem keccakLayers_eq (logSteps : Nat) (c : KeccakClaimW) :
    NativeVm.Model.keccakLayers logSteps c = layersFrom logSteps 0 c := by
  rw [NativeVm.Model.keccakLayers, layersFrom, List.range_eq_range']
  rfl

theorem layersFrom_succ (logSteps : Nat) {j : Nat} (hj : j < keccakDepth) (c : KeccakClaimW) :
    layersFrom logSteps j c = verifyKeccakLayer logSteps j c >>= layersFrom logSteps (j + 1) := by
  rw [layersFrom, show keccakDepth - j = (keccakDepth - (j + 1)) + 1 by omega, List.range'_succ,
    List.foldlM_cons]
  rfl

theorem layersFrom_end (logSteps : Nat) (c : KeccakClaimW) :
    layersFrom logSteps keccakDepth c = pure c := by
  rw [layersFrom, Nat.sub_self]
  rfl

theorem run_bind_some {α β : Type} {x : VM α} {f : α → VM β} {s s' : TState} {a : α}
    (h : x.run s = some (a, s')) : (x >>= f).run s = (f a).run s' := by
  simp only [StateT.run_bind, h]
  rfl

theorem run_bind_none {α β : Type} {x : VM α} {f : α → VM β} {s : TState}
    (h : x.run s = none) : (x >>= f).run s = none := by
  simp only [StateT.run_bind, h]
  rfl

/-- A successful layer keeps the point's size and constructs sixteen instance weights. -/
theorem layer_sizes {logSteps step : Nat} {c c' : KeccakClaimW} {s s' : TState}
    (h : (verifyKeccakLayer logSteps step c).run s = some (c', s')) :
    c'.point.size = c.point.size ∧ c'.mu.size = 16 := by
  rw [VerifyLayer.run_eq] at h
  cases h1 : (readScalars productBits).run s with
  | none => rw [h1] at h; cases h
  | some p =>
    rw [h1, Option.bind_some] at h
    split at h
    · cases h2 : (grind (grindingBits (productBits - 1))).run p.2 with
      | none => rw [h2] at h; cases h
      | some q =>
        rw [h2, Option.bind_some] at h
        cases h3 : (sumcheck (polyEval p.1 (VerifyLayer.sqS q.2).1) 3 (c.point.map some)).run
          (VerifyLayer.sqS q.2).2 with
        | none => rw [h3] at h; cases h
        | some r =>
          rw [h3, Option.bind_some] at h
          cases h4 : (sumcheckPlain r.1.2 4 keccakLocalBits).run r.2 with
          | none => rw [h4] at h; cases h
          | some u =>
            rw [h4, Option.bind_some] at h
            cases h5 : (readScalars 3).run u.2 with
            | none => rw [h5] at h; cases h
            | some v =>
              rw [h5, Option.bind_some] at h
              split at h
              · cases h6 : (grind (grindingBits 2)).run v.2 with
                | none => rw [h6] at h; cases h
                | some w =>
                  rw [h6, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
                  rw [← h.1]
                  constructor
                  · show r.1.1.size = _
                    obtain ⟨⟨xs, cv⟩, s3⟩ := r
                    rw [← NativeRustcVm.Sumcheck.sumcheckFn_getElem?] at h3
                    simpa using Bus.Gkr.sumcheckFn_size _ _ _ _ h3
                  · have hsize : rmfeEmbedW.size = 16 := by decide +kernel
                    change (NativeVm.Model.keccakInstanceWeights _).size = 16
                    simp only [NativeVm.Model.keccakInstanceWeights, Array.size_map, hsize]
              · cases h
    · cases h

end

end NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6
