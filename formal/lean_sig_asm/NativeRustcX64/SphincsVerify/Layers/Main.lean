module

public import NativeRustcX64.SphincsVerify.Layers.Final
public import NativeRustcX64.SphincsVerify.Compose

/-!
# The layers: `layers_spec : LayersSpec`

From `AtLayers` at `b86`: layer 0 (`wots0`, `tree0`), layer 1 (`wots1`, `tree1`), layer 2 (`wots2`,
`tree2`), the comparison with `PK.root` (`final_cmp`); a layer without a codeword returns `0`. The
model's `layersFrom` unfolds along the same path (`rf_none`, `rf_some`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustc.Sphincs.ParseMem NativeRustcX64.Sym
  NativeRustcX64.SphincsVerifyProof.Parse NativeRustcX64.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash

public section

theorem length_lbytesB {sb : List UInt8} (hsb : sb.length = 9930) {l : Nat} (hl : l < 3) :
    (lbytesB sb l).length = 1300 := by
  have hle : sigLayerOff l + 4 + 1296 ≤ 9930 := by interval_cases l <;> decide
  simp only [lbytesB, List.length_append, List.length_reverse]
  rw [length_slice (by omega), length_slice (by omega)]

theorem length_sigImage (r : Run) : (sigImage r.sig).length = 9930 := by
  show (sigImage (sigOfBytes r.sigB)).length = 9930
  rw [sigImage_eq_bytes r.hsig]
  simp only [List.length_append]
  rw [length_openingsB r.hsig le_rfl, length_lbytesB r.hsig (by decide : 0 < 3),
    length_lbytesB r.hsig (by decide : 1 < 3), length_lbytesB r.hsig (by decide : 2 < 3),
    length_pbytesB r.hsig, length_slice (by rw [r.hsig]; decide)]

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

theorem rf_three (r : Run) (s : List UInt8) : r.resultFrom 3 s = (s == r.pkB.drop 18) := rfl

variable [Host]

/-- **The layers**: from `AtLayers` at `b86`, the machine returns what verification gives from the
layers on. -/
theorem layers_spec : LayersSpec := by
  intro r hp _hc hl hpre m hm
  obtain ⟨hF, ⟨hpk, hsig⟩, hbx, h15, h72, e160, e152, e144, w, e136, hbits⟩ := hm
  have hL : Facts r m.dmem (LF r w r.forsPk) :=
    (facts_append r _ _ _).2 ⟨⟨⟨r.hpk, hpk⟩, ⟨length_sigImage r, hsig⟩, ⟨length_wordBytes _, e160⟩,
      ⟨length_wordBytes _, e152⟩, ⟨length_wordBytes _, e144⟩, ⟨length_wordBytes _, e136⟩, trivial⟩,
      ⟨length_forsPk r, h72⟩, trivial⟩
  refine Eventually.bind (wots0 r hp hpre hl hF hL hbx h15) fun st h0 ↦ ?_
  rcases h0 with ⟨hnone, hd⟩ | ⟨x0, leaf0, hres0, hpc0, hF0, hL0, hbx0, h120⟩
  · exact .done _ (by rw [rf_none r (l := 0) (by decide) hnone]; exact hd)
  obtain ⟨m0, pc0⟩ := st
  simp only at hpc0 hF0 hL0 hbx0 h120
  subst hpc0
  refine Eventually.bind (tree0 r hp hpre hl hres0 hF0 h120 hL0) fun st h1 ↦ ?_
  obtain ⟨hpc1, hTS1⟩ := h1
  obtain ⟨m1, pc1⟩ := st
  simp only at hpc1 hTS1
  subst hpc1
  obtain ⟨hF1, hL1, hbx1, h141, h151, h121⟩ := hTS1
  refine Eventually.bind (wots1 r hp hpre hl hF1 hL1 hbx1 h141 h151 h121) fun st h2 ↦ ?_
  rcases h2 with ⟨hnone, hd⟩ | ⟨x1, leaf1, hres1, hpc2, hF2, hL2, hbx2, h142, h152, h122⟩
  · have e1 : r.resultFrom 0 r.forsPk =
        r.resultFrom 1 (treeFold r.seed (r.key 0) leaf0 (r.sig.path 0)) :=
      rf_some r (l := 0) (by decide) hres0
    exact .done _ (by rw [e1, rf_none r (l := 1) (by decide) hnone]; exact hd)
  obtain ⟨m2, pc2⟩ := st
  simp only at hpc2 hF2 hL2 hbx2 h142 h152 h122
  subst hpc2
  refine Eventually.bind (tree1 r hp hpre hl hres1 hF2 h152 h122 hL2) fun st h3 ↦ ?_
  obtain ⟨hpc3, hTS3⟩ := h3
  obtain ⟨m3, pc3⟩ := st
  simp only at hpc3 hTS3
  subst hpc3
  obtain ⟨hF3, hL3, hbx3, h143, h153, h123⟩ := hTS3
  refine Eventually.bind (wots2 r hp hpre hl hbits hF3 hL3 hbx3 h143 h153 h123) fun st h4 ↦ ?_
  have e1 : r.resultFrom 0 r.forsPk = r.resultFrom 1 (treeFold r.seed (r.key 0) leaf0 (r.sig.path 0)) :=
    rf_some r (l := 0) (by decide) hres0
  have e2 : r.resultFrom 1 (treeFold r.seed (r.key 0) leaf0 (r.sig.path 0)) =
      r.resultFrom 2 (treeFold r.seed (r.key 1) leaf1 (r.sig.path 1)) :=
    rf_some r (l := 1) (by decide) hres1
  rcases h4 with ⟨hnone, hd⟩ | ⟨x2, leaf2, hres2, hpc4, hF4, hL4, hbx4, h144, h154, h124⟩
  · exact .done _ (by rw [e1, e2, rf_none r (l := 2) (by decide) hnone]; exact hd)
  obtain ⟨m4, pc4⟩ := st
  simp only at hpc4 hF4 hL4 hbx4 h144 h154 h124
  subst hpc4
  refine Eventually.bind (tree2 r hp hpre hl hres2 hF4 hbx4 h144 h154 h124 hL4) fun st h5 ↦ ?_
  obtain ⟨hpc5, hTS5⟩ := h5
  obtain ⟨m5, pc5⟩ := st
  simp only at hpc5 hTS5
  subst hpc5
  obtain ⟨hF5, hL5, -, -, -, -⟩ := hTS5
  have e3 : r.resultFrom 2 (treeFold r.seed (r.key 1) leaf1 (r.sig.path 1)) =
      r.resultFrom 3 (treeFold r.seed (r.key 2) leaf2 (r.sig.path 2)) :=
    rf_some r (l := 2) (by decide) hres2
  rw [e1, e2, e3, rf_three]
  exact final_cmp r hp hpre hF5 hL5

end

end NativeRustcX64.SphincsVerifyProof.Layers
