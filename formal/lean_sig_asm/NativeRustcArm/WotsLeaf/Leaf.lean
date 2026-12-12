module

public import NativeRustcArm.WotsLeaf.Leaf5

/-!
# `wots_leaf`'s leaf region

`leaf_spec`: from `b35` with the chain ends, the machine reaches the epilogue `b33` with the output
holding the tag, the digits and the leaf (`LeafSpec`).
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

public section

variable [Host]

/-- **The leaf region is proved.** -/
theorem leaf_spec : LeafSpec := by
  intro k hp hc m0 m E hpre hin
  have hL := hin.lf
  refine Eventually.bind (stage35 hp hc hpre hL hin.len hin.ends) fun st1 ⟨pc1, L1, E1⟩ ↦ ?_
  rcases st1 with ⟨d1, p1⟩
  dsimp only at pc1
  subst pc1
  refine Eventually.bind (stage36 hp hc hpre L1 hin.len E1) fun st2 ⟨pc2, L2, x19, ad, E2, hh⟩ ↦ ?_
  rcases st2 with ⟨d2, p2⟩
  dsimp only at pc2
  subst pc2
  have H2 : LH m0 d2 E [] := ⟨L2, hin.len, x19, ad, E2, hh⟩
  refine Eventually.bind (stage37 hp hc hpre H2) fun st3 ⟨pc3, H3⟩ ↦ ?_
  rcases st3 with ⟨d3, p3⟩
  dsimp only at pc3
  subst pc3
  refine Eventually.bind (stage38 hp hc hpre H3) fun st4 ⟨pc4, H4⟩ ↦ ?_
  rcases st4 with ⟨d4, p4⟩
  dsimp only at pc4
  subst pc4
  refine Eventually.bind (stage39 hp hc hpre H4) fun st5 ⟨pc5, H5⟩ ↦ ?_
  rcases st5 with ⟨d5, p5⟩
  dsimp only at pc5
  subst pc5
  refine Eventually.bind (stage40 hp hc hpre H5) fun st6 ⟨pc6, L6, x6, D6⟩ ↦ ?_
  rcases st6 with ⟨d6, p6⟩
  dsimp only at pc6
  subst pc6
  have hDl : (Keccak.hashBytes (([] ++ bytesOf m0.dmem (seedA m0) 18 ++
      (keyOfMem m0.dmem (keyA m0)).adrs 1 0 0) ++ E)).length = 32 := length_hashBytes _
  refine Eventually.mono (stage41 hp hpre L6 x6 D6 hDl) fun st ⟨pc, ep, out⟩ ↦ ⟨pc, ep, ?_⟩
  have e : ([] ++ bytesOf m0.dmem (seedA m0) 18 ++ (keyOfMem m0.dmem (keyA m0)).adrs 1 0 0) ++ E =
      bytesOf m0.dmem (seedA m0) 18 ++ (keyOfMem m0.dmem (keyA m0)).adrs 1 0 0 ++ E := by simp
  rw [e] at out
  exact out

end

end NativeRustcArm.WotsLeaf
