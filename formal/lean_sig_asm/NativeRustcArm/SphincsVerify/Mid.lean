module

public import NativeRustcArm.SphincsVerify.Core

/-!
# After `wots_leaf`: the codeword test and the fold

`Run.layerRest`: from the state after layer `l`'s `wots_leaf` (its output at `6464`): the block
testing the output's first byte (a layer without a codeword returns 0), then the block calling
`tree_fold` whose output the rest of the layers continue from.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym

public section

theorem saved_refl (m : MachineData) : Saved m m := ⟨fun _ _ ↦ rfl, rfl, fun _ h ↦ h⟩

variable [NativeRustcArm.Host]

set_option linter.constructorNameAsVariable false in
/-- **After `wots_leaf` of layer `l`**: the test of the output's first byte (block `dsC`, a
branch to `b99`), then the block `dsF` calling `tree_fold`. -/
theorem Run.layerRest (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : LayerCallees) {l : Nat} (hl : l < 3) {kn : RegVals} {s : List UInt8} {m : MachineData}
    (hK : Keep r m) (hk : KnownOK r m kn) (hst : ∀ p ∈ kn, Stable p.2)
    (hLeaf : LeafOut r.seed (r.key l) s (r.layerSig l).counter (r.layerSig l).wots m.dmem
      (r.off 6464))
    (hkey : keyOfMem m.dmem (r.off 13520) = r.key l)
    {dsC : List Directive} {jC jF : Nat} (hbC : dsC.IsInfixAt Sphincs.SphincsVerify.code jC)
    (hjC : jC + dsC.length = jF) (hneC : dsC ≠ []) {SC : SState} {lC : Label}
    (hxC : exec dsC (frameS kn) =
      some (SC, .cond (.cmp .eq .W32 (.load 0 6464 1) (.lit 0)) lC)) (hokC : keepOK SC = true)
    (hnwC : Run.noWriteIn SC 6464 55 = true) (hnwK : Run.noWriteIn SC 13520 24 = true)
    (hl99 : Labels.label lC = r.pc Sphincs.SphincsVerify.b99Offset) (hregC : SymRegs SC kn)
    {dsF : List Directive} {jN : Nat} (hbF : dsF.IsInfixAt Sphincs.SphincsVerify.code jF)
    (hjF : jF + dsF.length = jN) {SF : SState}
    (hxF : exec dsF (frameS kn) =
      some (SF, .call NativeRustcArm.Sphincs.TreeFold.entryLabel)) (hokF : keepOK SF = true)
    {sp n : Nat} (h0 : SF.reg .X0 = some (.ptr 0 6464)) (h1 : SF.reg .X1 = some (.ptr 0 248))
    (h2 : SF.reg .X2 = some (.ptr 0 13520)) (h3 : SF.reg .X3 = some (.ptr 0 12872))
    (h4 : SF.reg .X4 = some (.ptr 0 (3456 + 18 * sp))) (h5 : SF.reg .X5 = some (.lit n))
    (hn1 : 1 ≤ n) (hn2 : n ≤ 18) (hsp : sp + n ≤ 28)
    (hpath : (r.sig.paths.drop sp).take n = r.sig.path l)
    (hmem : SF.mem = [⟨0, 12888, 2, .load 0 6517 2⟩, ⟨0, 12880, 8, .load 0 6509 8⟩,
      ⟨0, 12872, 8, .load 0 6501 8⟩]) (hnwF : Run.noWriteIn SF 13520 24 = true)
    {kn' : RegVals} (hregF : SymRegs SF kn') (hst' : ∀ p ∈ kn', Stable p.2)
    (hnext : ∀ leaf, (∃ xs, wotsLeaf r.seed (r.key l) s (r.layerSig l).counter
        (r.layerSig l).wots = some (xs, leaf)) →
      ∀ m', Keep r m' → KnownOK r m' kn' →
        BytesAt m'.dmem (r.off 6464) (treeFold r.seed (r.key l) leaf (r.sig.path l)) →
        Eventually (step1 NativeRustcArm.Host.exe) (r.Done (r.resultFrom l s))
          ⟨m', r.pc jN⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) (r.Done (r.resultFrom l s)) ⟨m, r.pc jC⟩ := by
  refine Run.condStep r hp hpre hbC hjC hneC hxC hokC hK hk fun m₁ hm₁ hK₁ hkb ↦ ?_
  rcases hW : wotsLeaf r.seed (r.key l) s (r.layerSig l).counter (r.layerSig l).wots with _ | ⟨xs, leaf⟩
  · -- no codeword
    have hb0 : BytesAt m.dmem (r.off 6464) [0] := hLeaf.none hW
    have e := r.load_byte (vars := fun _ ↦ 0) hb0
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [hl99]
      exact Eventually.mono (fail_return r hp hpre m₁ hK₁.1) fun st hst ↦ by
        rwa [r.resultFrom_none hl hW]
    · exfalso
      sym_simp at h
      rw [e] at h
      simp at h
  · -- a codeword
    have hb1 : BytesAt m.dmem (r.off 6464) (1 :: (xs ++ leaf)) := hLeaf.some hW
    have e := r.load_byte (vars := fun _ ↦ 0) (b := 1) (by simpa using bytesAt_take hb1 1)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exfalso
      sym_simp at h
      rw [e] at h
      simp at h
    · have hk₁ : KnownOK r m₁ kn := knownOK_of_call hm₁ (saved_refl m₁) hK hK₁ hst hregC
      obtain ⟨hxl, hleafl⟩ := wotsLeaf_lengths hW
      have hlen : (1 :: (xs ++ leaf)).length = 55 := by simp [hxl, hleafl]
      have hout₁ : BytesAt m₁.dmem (r.off 6464) (1 :: (xs ++ leaf)) :=
        hkb 6464 _ (by omega) (by rw [hlen]; exact hnwC) hb1
      have hkey₁ : keyOfMem m₁.dmem (r.off 13520) = r.key l := by
        rw [r.keyKept hpre hK.1 (m' := m₁) (fun bs hl' hb' ↦ hkb 13520 bs (by omega)
          (by rw [hl']; exact hnwK) hb'), hkey]
      exact r.foldStep hp hpre hc hbF hjF hxF hokF hK₁ hk₁ h0 h1 h2 h3 h4 h5 hn1 hn2 hsp hpath hmem
        hnwF hW hout₁ hkey₁ hregF hst' fun m₂ hK₂ hk₂ hFold _ ↦
          hnext leaf ⟨xs, hW⟩ m₂ hK₂ hk₂ hFold

end

end NativeRustcArm.SphincsVerifyProof
