module

public import NativeRustcArm.SphincsVerify.Core
public import NativeRustcArm.SphincsVerify.Tail

/-!
# After `wots_leaf`: the codeword test and the fold

`Run.layerRest`: from the state after layer `l`'s `wots_leaf` (its output at `10520`): the block
testing the output's first byte (a layer without a codeword returns 0), then the block calling
`tree_fold` whose output the rest of the layers continue from.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym

public section

/-- The registers the layers keep as frame pointers. -/
@[expose] def knL : List (XReg × Nat) :=
  [(.X24, 92), (.X19, 10520), (.X21, 22544), (.X22, 10520), (.X23, 21248)]

/-- The registers known at the first layer's block. -/
@[expose] def knW0 : List (XReg × Nat) :=
  [(.X19, 10520), (.X21, 22544), (.X22, 10520), (.X23, 21248)]

/-- The registers known at the last layer's blocks. -/
@[expose] def knL2 : List (XReg × Nat) := knL ++ [(.X20, 92)]

theorem saved_refl (m : MachineData) : Saved m m := ⟨fun _ _ ↦ rfl, rfl, fun _ h ↦ h⟩

variable [NativeRustcArm.Host]

set_option linter.constructorNameAsVariable false in
/-- **After `wots_leaf` of layer `l`**: the test of the output's first byte (block `dsC`, a
branch to `b113`), then the block `dsF` calling `tree_fold`. -/
theorem Run.layerRest (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : LayerCallees) {l : Nat} (hl : l < 3) {kn kn' : List (XReg × Nat)} {s : List UInt8} {m : MachineData}
    (hK : Keep r m) (hk : KnownOK r m (ptrList kn))
    (hLeaf : LeafOut r.seed (r.key l) s (r.layerSig l).counter (r.layerSig l).wots m.dmem
      (r.off 10520))
    (hkey : keyOfMem m.dmem (r.off 22544) = r.key l)
    {dsC : List Directive} {jC jF : Nat} (hbC : dsC.IsInfixAt Sphincs.SphincsVerify.code jC)
    (hjC : jC + dsC.length = jF) (hneC : dsC ≠ []) {SC : SState} {lC : Label}
    (hxC : exec dsC (frameS (ptrList kn)) =
      some (SC, .cond (.cmp .eq .W32 (.load 0 10520 1) (.lit 0)) lC)) (hokC : keepOK SC = true)
    (hnwC : Run.noWriteIn SC 10520 91 = true) (hnwK : Run.noWriteIn SC 22544 24 = true)
    (hl55 : Labels.label lC = r.pc Sphincs.SphincsVerify.b113Offset)
    (hregC : PtrRegs SC kn)
    {dsF : List Directive} {jN : Nat} (hbF : dsF.IsInfixAt Sphincs.SphincsVerify.code jF)
    (hjF : jF + dsF.length = jN) {SF : SState}
    (hxF : exec dsF (frameS (ptrList kn)) =
      some (SF, .call NativeRustcArm.Sphincs.TreeFold.entryLabel)) (hokF : keepOK SF = true)
    {sp n : Nat} (h0 : SF.reg .X0 = some (.ptr 0 10520)) (h1 : SF.reg .X1 = some (.ptr 0 56))
    (h2 : SF.reg .X2 = some (.ptr 0 22544)) (h3 : SF.reg .X3 = some (.ptr 0 21248))
    (h4 : SF.reg .X4 = some (.ptr 0 (9536 + 18 * sp))) (h5 : SF.reg .X5 = some (.lit n))
    (hn1 : 1 ≤ n) (hn2 : n ≤ 10) (hsp : sp + n ≤ 26)
    (hpath : (r.sig.paths.drop sp).take n = r.sig.path l)
    (hmem : SF.mem = [⟨0, 21264, 2, .load 0 10609 2⟩, ⟨0, 21256, 8, .load 0 10601 8⟩,
      ⟨0, 21248, 8, .load 0 10593 8⟩]) (hnwF : Run.noWriteIn SF 22544 24 = true)
    (hregF : PtrRegs SF kn')
    (hnext : ∀ leaf, (∃ xs, wotsLeaf r.seed (r.key l) s (r.layerSig l).counter
        (r.layerSig l).wots = some (xs, leaf)) →
      ∀ m', Keep r m' → KnownOK r m' (ptrList kn') →
        BytesAt m'.dmem (r.off 10520) (treeFold r.seed (r.key l) leaf (r.sig.path l)) →
        Eventually (step1 NativeRustcArm.Host.exe) (r.Done (r.resultFrom l s))
          ⟨m', r.pc jN⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) (r.Done (r.resultFrom l s)) ⟨m, r.pc jC⟩ := by
  refine Run.condStep r hp hpre hbC hjC hneC hxC hokC hK hk fun m₁ hm₁ hK₁ hkb ↦ ?_
  rcases hW : wotsLeaf r.seed (r.key l) s (r.layerSig l).counter (r.layerSig l).wots with _ | ⟨xs, leaf⟩
  · -- no codeword
    have hb0 : BytesAt m.dmem (r.off 10520) [0] := by
      exact hLeaf.none hW
    have e := r.load_byte (vars := fun _ ↦ 0) hb0
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [hl55]
      exact Eventually.mono (fail_return r hp hpre m₁ hK₁.1) fun st hst ↦ by
        rwa [r.resultFrom_none hl hW]
    · exfalso
      sym_simp at h
      rw [e] at h
      simp at h
  · -- a codeword
    have hb1 : BytesAt m.dmem (r.off 10520) (1 :: (xs ++ leaf)) := by
      exact hLeaf.some hW
    have e := r.load_byte (vars := fun _ ↦ 0) (b := 1) (by simpa using bytesAt_take hb1 1)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exfalso
      sym_simp at h
      rw [e] at h
      simp at h
    · have hk₁ : KnownOK r m₁ (ptrList kn) := knownOK_of_call hm₁ (saved_refl m₁) hregC
      obtain ⟨hxl, hleafl⟩ := wotsLeaf_lengths hW
      have hlen : (1 :: (xs ++ leaf)).length = 91 := by simp [hxl, hleafl]
      have hout₁ : BytesAt m₁.dmem (r.off 10520) (1 :: (xs ++ leaf)) :=
        hkb 10520 _ (by omega) (by rw [hlen]; exact hnwC) hb1
      have hkey₁ : keyOfMem m₁.dmem (r.off 22544) = r.key l := by
        rw [r.keyKept hpre hK.1 (m' := m₁) (fun bs hl' hb' ↦ hkb 22544 bs (by omega)
          (by rw [hl']; exact hnwK) hb'), hkey]
      exact r.foldStep hp hpre hc hbF hjF hxF hokF hK₁ hk₁ h0 h1 h2 h3 h4 h5 hn1 hn2 hsp hpath hmem
        hnwF hW hout₁ hkey₁ hregF fun m₂ hK₂ hk₂ hFold _ ↦ hnext leaf ⟨xs, hW⟩ m₂ hK₂ hk₂ hFold

end

end NativeRustcArm.SphincsVerifyProof
