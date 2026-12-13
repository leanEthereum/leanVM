module

public import NativeRustcArm.SphincsVerify.Mid
public import NativeRustcArm.SphincsVerify.KeyVals
public import NativeRustcArm.SphincsVerify.Tail
public meta import NativeRustcArm.SphincsVerify.Step
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part2
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part3

/-!
# The three layers

Each layer is a block calling `wots_leaf` (`Run.wotsStep`), the codeword test and the block calling
`tree_fold` (`Run.layerRest`); the last layer's fold leads to the comparison (`Run.tail`).
`layer2`, `layer1`, `layer0` run the layers from the last; `layers_spec` is `LayersSpec`.

The callee-saved registers the layers rely on: X19 and X25 the output `6464`, X22 `9632`, X23 the
key `13520`, then X21 the signature's `288` and X20 the index word `208` (`kn0`), which the second
layer's fold replaces by `288` (`kn1`).
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify

/-- The registers known at the first layer's block. -/
@[expose] public def kA : RegVals :=
  [(.X19, .ptr 0 6464), (.X22, .ptr 0 9632), (.X23, .ptr 0 13520), (.X25, .ptr 0 6464)]

/-- The registers known from the first layer's call to `wots_leaf` to the second's fold. -/
@[expose] public def kn0 : RegVals :=
  [(.X19, .ptr 0 6464), (.X20, .load 0 208 8), (.X21, .ptr 0 288), (.X22, .ptr 0 9632),
    (.X23, .ptr 0 13520), (.X25, .ptr 0 6464)]

/-- The registers known from the second layer's fold on. -/
@[expose] public def kn1 : RegVals :=
  [(.X19, .ptr 0 6464), (.X20, .ptr 0 288), (.X21, .ptr 0 288), (.X22, .ptr 0 9632),
    (.X23, .ptr 0 13520), (.X25, .ptr 0 6464)]

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_block run_b69 := exec b69 (frameS kA)
sym_block run_b70 := exec b70 (frameS kn0)
sym_block run_b71 := exec b71 (frameS kn0)
sym_block run_b72 := exec b72 (frameS kn0)
sym_block run_b73 := exec b73 (frameS kn0)
sym_block run_b74 := exec b74 (frameS kn0)
sym_block run_b75 := exec b75 (frameS kn1)
sym_block run_b76 := exec b76 (frameS kn1)
sym_block run_b77 := exec b77 (frameS kn1)

public section

theorem stable_kn0 : ∀ p ∈ kn0, Stable p.2 := by
  intro p hp
  simp only [kn0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨6464, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨288, rfl⟩
  · exact Or.inr ⟨9632, rfl⟩
  · exact Or.inr ⟨13520, rfl⟩
  · exact Or.inr ⟨6464, rfl⟩

theorem stable_kn1 : ∀ p ∈ kn1, Stable p.2 := by
  intro p hp
  simp only [kn1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨6464, rfl⟩
  · exact Or.inr ⟨288, rfl⟩
  · exact Or.inr ⟨288, rfl⟩
  · exact Or.inr ⟨9632, rfl⟩
  · exact Or.inr ⟨13520, rfl⟩
  · exact Or.inr ⟨6464, rfl⟩

theorem stable_kA : ∀ p ∈ kA, Stable p.2 := by
  intro p hp
  simp only [kA, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Or.inr ⟨6464, rfl⟩
  · exact Or.inr ⟨9632, rfl⟩
  · exact Or.inr ⟨13520, rfl⟩
  · exact Or.inr ⟨6464, rfl⟩

variable [NativeRustcArm.Host]

/-- **The last layer**: from the previous root `s` at `6464`. -/
theorem Run.layer2 (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : LayerCallees) {s : List UInt8} (hs : s.length = 18) {m : MachineData} (hK : Keep r m)
    (hk : KnownOK r m kn1) (hbs : BytesAt m.dmem (r.off 6464) s) :
    Eventually (step1 NativeRustcArm.Host.exe) (r.Done (r.resultFrom 2 s))
      ⟨m, r.pc Sphincs.SphincsVerify.b75Offset⟩ := by
  refine r.wotsStep hp hpre hc (l := 2) (by decide) Sphincs.SphincsVerify.b75_in_code
    Sphincs.SphincsVerify.b75_next run_b75 (by decide) hK hk (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hs (fun m₁ hm₁ ↦ ?_) (fun m₁ hm₁ _ ↦ ?_) (by decide)
    stable_kn1 fun m₂ hK₂ hk₂ hLeaf hkey₂ hmsg₂ ↦ ?_
  · rw [r.key_of_writes hm₁ (v0 := .lit 2) (v1 := .lit 0)
      (v2 := .un (.ubfm 10 31) .W32 (.load 0 192 8)) (by decide) (by decide) (by decide)]
    exact r.key2_eq hK.2.2.1
  · exact r.copy18 hm₁ (o := 14456) (a := 6464) (by omega) (by decide) (by decide) (by decide) hs hbs
  · have hl99 : Labels.label ".LSphincsVerify_47" = r.pc Sphincs.SphincsVerify.b99Offset :=
      r.label_of_block hp Sphincs.SphincsVerify.b99_in_code rfl
    refine r.layerRest hp hpre hc (l := 2) (kn := kn1) (kn' := kn1) (by decide) hK₂ hk₂ stable_kn1
      hLeaf hkey₂ Sphincs.SphincsVerify.b76_in_code Sphincs.SphincsVerify.b76_next
      (List.cons_ne_nil _ _) run_b76 (by decide) (by decide) (by decide) hl99 (by decide)
      Sphincs.SphincsVerify.b77_in_code Sphincs.SphincsVerify.b77_next run_b77 (by decide)
      (sp := 10) (n := 18) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) rfl (by decide) (by decide) (by decide) stable_kn1 ?_
    intro leaf ⟨xs, hW⟩ m' hK' hk' hFold
    have hlen := treeFold_length r.seed (r.key 2) leaf (r.sig.path 2) (wotsLeaf_lengths hW).2
    rw [r.resultFrom_some (by decide) hW, r.resultFrom_three]
    refine r.tail hp hpre hlen hK' hFold ?_
    exact hk'.2.2.2.2.1.trans (eval_ptr0 (r := r) m' (fun _ ↦ 0) 13520)

/-- **The middle layer**: from the previous root `s` at `6464`. -/
theorem Run.layer1 (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : LayerCallees) {s : List UInt8} (hs : s.length = 18) {m : MachineData} (hK : Keep r m)
    (hk : KnownOK r m kn0) (hbs : BytesAt m.dmem (r.off 6464) s) :
    Eventually (step1 NativeRustcArm.Host.exe) (r.Done (r.resultFrom 1 s))
      ⟨m, r.pc Sphincs.SphincsVerify.b72Offset⟩ := by
  refine r.wotsStep hp hpre hc (l := 1) (by decide) Sphincs.SphincsVerify.b72_in_code
    Sphincs.SphincsVerify.b72_next run_b72 (by decide) hK hk (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hs (fun m₁ hm₁ ↦ ?_) (fun m₁ hm₁ _ ↦ ?_) (by decide)
    stable_kn0 fun m₂ hK₂ hk₂ hLeaf hkey₂ hmsg₂ ↦ ?_
  · rw [r.key_of_writes hm₁ (v0 := .lit 1) (v1 := .un (.ubfm 5 63) .W64 (.load 0 208 8))
      (v2 := .bin .and .W32 (.load 0 208 8) (.lit 31)) (by decide) (by decide) (by decide)]
    exact r.key1_eq hK.2.2.2.2
  · exact r.copy18 hm₁ (o := 14456) (a := 6464) (by omega) (by decide) (by decide) (by decide) hs hbs
  · have hl99 : Labels.label ".LSphincsVerify_47" = r.pc Sphincs.SphincsVerify.b99Offset :=
      r.label_of_block hp Sphincs.SphincsVerify.b99_in_code rfl
    refine r.layerRest hp hpre hc (l := 1) (kn := kn0) (kn' := kn1) (by decide) hK₂ hk₂ stable_kn0
      hLeaf hkey₂ Sphincs.SphincsVerify.b73_in_code Sphincs.SphincsVerify.b73_next
      (List.cons_ne_nil _ _) run_b73 (by decide) (by decide) (by decide) hl99 (by decide)
      Sphincs.SphincsVerify.b74_in_code Sphincs.SphincsVerify.b74_next run_b74 (by decide)
      (sp := 5) (n := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) rfl (by decide) (by decide) (by decide) stable_kn1 ?_
    intro leaf ⟨xs, hW⟩ m' hK' hk' hFold
    have hlen := treeFold_length r.seed (r.key 1) leaf (r.sig.path 1) (wotsLeaf_lengths hW).2
    rw [r.resultFrom_some (by decide) hW]
    exact r.layer2 hp hpre hc hlen hK' hk' hFold

/-- **The first layer**: from the FORS key `s` at `14456`. -/
theorem Run.layer0 (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : LayerCallees) {s : List UInt8} (hs : s.length = 18) {m : MachineData} (hK : Keep r m)
    (hk : KnownOK r m kA) (hbs : BytesAt m.dmem (r.off 14456) s) :
    Eventually (step1 NativeRustcArm.Host.exe) (r.Done (r.resultFrom 0 s))
      ⟨m, r.pc Sphincs.SphincsVerify.b69Offset⟩ := by
  refine r.wotsStep hp hpre hc (l := 0) (by decide) Sphincs.SphincsVerify.b69_in_code
    Sphincs.SphincsVerify.b69_next run_b69 (by decide) hK hk (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hs (fun m₁ hm₁ ↦ ?_) (fun m₁ hm₁ hkb ↦ ?_) (by decide)
    stable_kn0 fun m₂ hK₂ hk₂ hLeaf hkey₂ hmsg₂ ↦ ?_
  · rw [r.key_of_writes hm₁ (v0 := .lit 0) (v1 := .load 0 208 8) (v2 := .load 0 200 8)
      (by decide) (by decide) (by decide)]
    exact r.key0_eq hK.2.2.2.2 hK.2.2.2.1
  · exact hkb 14456 s (by omega) (by rw [hs]; decide) hbs
  · have hl99 : Labels.label ".LSphincsVerify_47" = r.pc Sphincs.SphincsVerify.b99Offset :=
      r.label_of_block hp Sphincs.SphincsVerify.b99_in_code rfl
    refine r.layerRest hp hpre hc (l := 0) (kn := kn0) (kn' := kn0) (by decide) hK₂ hk₂ stable_kn0
      hLeaf hkey₂ Sphincs.SphincsVerify.b70_in_code Sphincs.SphincsVerify.b70_next
      (List.cons_ne_nil _ _) run_b70 (by decide) (by decide) (by decide) hl99 (by decide)
      Sphincs.SphincsVerify.b71_in_code Sphincs.SphincsVerify.b71_next run_b71 (by decide)
      (sp := 0) (n := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) rfl (by decide) (by decide) (by decide) stable_kn0 ?_
    intro leaf ⟨xs, hW⟩ m' hK' hk' hFold
    have hlen := treeFold_length r.seed (r.key 0) leaf (r.sig.path 0) (wotsLeaf_lengths hW).2
    rw [r.resultFrom_some (by decide) hW]
    exact r.layer1 hp hpre hc hlen hK' hk' hFold

/-- **`LayersSpec`**: from the FORS key, the three layers and the comparison return what
verification gives. -/
theorem layers_spec : LayersSpec := by
  intro r hp hc hpre m hm
  obtain ⟨hF, hI, hW, hs, h19, h22, h23, h25⟩ := hm
  exact r.layer0 hp hpre hc.2 r.forsPk_length ⟨hF, hI, hW⟩
    (knownOK_ptr h19 (knownOK_ptr h22 (knownOK_ptr h23 (knownOK_ptr h25 (knownOK_nil m))))) hs

end

end NativeRustcArm.SphincsVerifyProof
