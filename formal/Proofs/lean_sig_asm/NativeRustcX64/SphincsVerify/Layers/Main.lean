module

public import NativeRustcX64.SphincsVerify.Layers.Final
public import NativeRustcX64.SphincsVerify.Compose

/-!
# The layers: `layers_spec : LayersSpec`

From `AtLayers` at `b76`: layer 0 (`wots0`, `tree0`), layer 1 (`wots1`, `tree1`), layer 2 (`wots2`,
`tree2`), the comparison with `PK.root` (`final_cmp`); a layer without a codeword returns `0`. The
model's `layersFrom` unfolds along the same path (`rf_none`, `rf_some`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash

public section

theorem range'_cons {l : Nat} (hl : l < 3) :
    List.range' l (3 - l) = l :: List.range' (l + 1) (3 - (l + 1)) := by
  rw [show 3 - l = (3 - (l + 1)) + 1 by omega]
  rfl

theorem layersFrom_cons_eq (r : Run) (l : Nat) (rest : List Nat) (s : List UInt8) :
    layersFrom r.seed r.idx r.sig (l :: rest) s =
      (wotsLeaf r.seed (r.key l) s (ctrOf r l) (chainsOf r l)).bind fun leaf ↦
        layersFrom r.seed r.idx r.sig rest (treeFold r.seed (r.key l) leaf.2 (r.sig.path l)) := rfl

/-- A layer without a codeword: verification is `false`. -/
theorem rf_none (r : Run) {l : Nat} (hl : l < 3) {s : List UInt8}
    (h : wotsLeaf r.seed (r.key l) s (ctrOf r l) (chainsOf r l) = none) : r.resultFrom l s = false := by
  unfold Run.resultFrom
  rw [range'_cons hl, layersFrom_cons_eq, h]
  rfl

/-- A layer with a codeword: verification goes on from its root. -/
theorem rf_some (r : Run) {l : Nat} (hl : l < 3) {s x leaf : List UInt8}
    (h : wotsLeaf r.seed (r.key l) s (ctrOf r l) (chainsOf r l) = some (x, leaf)) :
    r.resultFrom l s = r.resultFrom (l + 1) (treeFold r.seed (r.key l) leaf (r.sig.path l)) := by
  unfold Run.resultFrom
  rw [range'_cons hl, layersFrom_cons_eq, h]
  rfl

theorem rf_three (r : Run) (s : List UInt8) : r.resultFrom 3 s = (s == r.pkB.drop 20) := rfl

variable [Host]

/-- **The layers**: from `AtLayers` at `b76`, the machine returns what verification gives from the
layers on. -/
theorem layers_spec : LayersSpec := by
  intro r hp _hc hl _hk hpre m hm
  obtain ⟨hF, hIn, h14, hbx, hmsg, hbits⟩ := hm
  refine Eventually.bind (wots0 r hp hpre hl ⟨hF, hIn, hbits⟩ h14 hbx hmsg) fun st h0 ↦ ?_
  rcases h0 with ⟨hnone, hd⟩ | ⟨x0, leaf0, hres0, hpc0, hLI0, hkey0, hleaf0, hlen0, h120⟩
  · exact .done _ (by rw [rf_none r (l := 0) (by native_decide) hnone]; exact hd)
  obtain ⟨m0, pc0⟩ := st
  simp only at hpc0 hLI0 hkey0 hleaf0 h120
  subst hpc0
  refine Eventually.bind (tree0 r hp hpre hl hLI0 h120 hleaf0 hlen0 hkey0) fun st h1 ↦ ?_
  obtain ⟨hpc1, hLI1, hroot1, hlen1, hbx1, h141, h151, h121⟩ := h1
  obtain ⟨m1, pc1⟩ := st
  simp only at hpc1 hLI1 hroot1 hbx1 h141 h151 h121
  subst hpc1
  refine Eventually.bind (wots1 r hp hpre hl hLI1 hlen1 hroot1 hbx1 h141 h151 h121) fun st h2 ↦ ?_
  have e1 : r.resultFrom 0 r.forsPk = r.resultFrom 1 (treeFold r.seed (r.key 0) leaf0 (r.sig.path 0)) :=
    rf_some r (l := 0) (by native_decide) hres0
  rcases h2 with ⟨hnone, hd⟩ | ⟨x1, leaf1, hres1, hpc2, hLI2, hkey1, hleaf1, hlen2, h152, h122⟩
  · exact .done _ (by rw [e1, rf_none r (l := 1) (by native_decide) hnone]; exact hd)
  obtain ⟨m2, pc2⟩ := st
  simp only at hpc2 hLI2 hkey1 hleaf1 h152 h122
  subst hpc2
  refine Eventually.bind (tree1 r hp hpre hl hLI2 h152 h122 hleaf1 hlen2 hkey1) fun st h3 ↦ ?_
  obtain ⟨hpc3, hLI3, hroot3, hlen3, hbx3, h143, h153, h123⟩ := h3
  obtain ⟨m3, pc3⟩ := st
  simp only at hpc3 hLI3 hroot3 hbx3 h143 h153 h123
  subst hpc3
  refine Eventually.bind (wots2 r hp hpre hl hLI3 hlen3 hroot3 hbx3 h143 h153 h123) fun st h4 ↦ ?_
  have e2 : r.resultFrom 1 (treeFold r.seed (r.key 0) leaf0 (r.sig.path 0)) =
      r.resultFrom 2 (treeFold r.seed (r.key 1) leaf1 (r.sig.path 1)) :=
    rf_some r (l := 1) (by native_decide) hres1
  rcases h4 with ⟨hnone, hd⟩ | ⟨x2, leaf2, hres2, hpc4, hLI4, hkey2, hleaf2, hlen4, h154⟩
  · exact .done _ (by rw [e1, e2, rf_none r (l := 2) (by native_decide) hnone]; exact hd)
  obtain ⟨m4, pc4⟩ := st
  simp only at hpc4 hLI4 hkey2 hleaf2 h154
  subst hpc4
  refine Eventually.bind (tree2 r hp hpre hl hLI4 h154 hleaf2 hlen4 hkey2) fun st h5 ↦ ?_
  obtain ⟨hpc5, hLI5, hroot5, hlen5, -⟩ := h5
  obtain ⟨m5, pc5⟩ := st
  simp only at hpc5 hLI5 hroot5
  subst hpc5
  have e3 : r.resultFrom 2 (treeFold r.seed (r.key 1) leaf1 (r.sig.path 1)) =
      r.resultFrom 3 (treeFold r.seed (r.key 2) leaf2 (r.sig.path 2)) :=
    rf_some r (l := 2) (by native_decide) hres2
  rw [e1, e2, e3, rf_three]
  exact final_cmp r hp hpre hlen5 hLI5.1 hroot5 hLI5.2.1.1

end

end NativeRustcX64.SphincsVerifyProof.Layers
