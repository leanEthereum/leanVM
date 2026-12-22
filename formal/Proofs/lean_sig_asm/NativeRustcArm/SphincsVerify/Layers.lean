module

public import NativeRustcArm.SphincsVerify.Mid
public import NativeRustcArm.SphincsVerify.KeyVals
public import NativeRustcArm.SphincsVerify.Tail
public meta import NativeRustcArm.SphincsVerify.Step
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part2
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part3
public meta import NativeRustcArm.SphincsVerify.Core

/-!
# The three layers

Each layer is a block calling `wots_leaf` (`Run.wotsStep`), the codeword test and the block calling
`tree_fold` (`Run.layerRest`); the last layer's fold leads to the comparison (`Run.tail`).
`layer2`, `layer1`, `layer0` run the layers from the last; `layers_spec` is `LayersSpec`.

The callee-saved registers the layers rely on: X19 the output `7512` and X21 the key `15256`
(`kA`), X23 the signature's `112` from the first layer's call (`kn0`), X22 the output `7512` from
the first layer's codeword test (`knC0`), and X20 the signature's `112` from the first layer's
fold (`kn1`).
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify

/-- The registers known at the first layer's block. -/
@[expose] public def kA : RegVals :=
  [(.X19, .ptr 0 7512), (.X21, .ptr 0 15256)]

/-- The registers known from the first layer's call to `wots_leaf` to its codeword test. -/
@[expose] public def kn0 : RegVals :=
  [(.X19, .ptr 0 7512), (.X21, .ptr 0 15256), (.X23, .ptr 0 112)]

/-- The registers known from the first layer's codeword test to its fold. -/
@[expose] public def knC0 : RegVals :=
  [(.X19, .ptr 0 7512), (.X21, .ptr 0 15256), (.X22, .ptr 0 7512), (.X23, .ptr 0 112)]

/-- The registers known from the first layer's fold on. -/
@[expose] public def kn1 : RegVals :=
  [(.X19, .ptr 0 7512), (.X20, .ptr 0 112), (.X21, .ptr 0 15256), (.X22, .ptr 0 7512),
    (.X23, .ptr 0 112)]

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_block run_b70 := exec b71 (frameS kA)
sym_block run_b71 := exec b72 (frameS kn0)
sym_block run_b72 := exec b73 (frameS knC0)
sym_block run_b73 := exec b74 (frameS kn1)
sym_block run_b74 := exec b75 (frameS kn1)
sym_block run_b75 := exec b76 (frameS kn1)
sym_block run_b76 := exec b77 (frameS kn1)
sym_block run_b77 := exec b78 (frameS kn1)
sym_block run_b78 := exec b79 (frameS kn1)

public section

theorem stable_kn0 : ∀ p ∈ kn0, Stable p.2 := by
  intro p hp
  simp only [kn0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Or.inr ⟨7512, rfl⟩
  · exact Or.inr ⟨15256, rfl⟩
  · exact Or.inr ⟨112, rfl⟩

theorem stable_knC0 : ∀ p ∈ knC0, Stable p.2 := by
  intro p hp
  simp only [knC0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Or.inr ⟨7512, rfl⟩
  · exact Or.inr ⟨15256, rfl⟩
  · exact Or.inr ⟨7512, rfl⟩
  · exact Or.inr ⟨112, rfl⟩

theorem stable_kn1 : ∀ p ∈ kn1, Stable p.2 := by
  intro p hp
  simp only [kn1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨7512, rfl⟩
  · exact Or.inr ⟨112, rfl⟩
  · exact Or.inr ⟨15256, rfl⟩
  · exact Or.inr ⟨7512, rfl⟩
  · exact Or.inr ⟨112, rfl⟩

variable [NativeRustcArm.Host]

/-- **The last layer**: from the previous root `s` at `7512`. -/
theorem Run.layer2 (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : LayerCallees) {s : List UInt8} (hs : s.length = 20) {m : MachineData} (hK : Keep r m)
    (hk : KnownOK r m kn1) (hbs : BytesAt m.dmem (r.off 7512) s) :
    Eventually (step1 NativeRustcArm.Host.exe) (r.Done (r.resultFrom 2 s))
      ⟨m, r.pc Sphincs.SphincsVerify.b77Offset⟩ := by
  refine r.wotsStep hp hpre hc (l := 2) (by native_decide) Sphincs.SphincsVerify.b77_in_code
    Sphincs.SphincsVerify.b77_next run_b76 (by native_decide) hK hk (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) hs (fun m₁ hm₁ ↦ ?_) (fun m₁ hm₁ _ ↦ ?_) (by native_decide)
    stable_kn1 fun m₂ hK₂ hk₂ hLeaf hkey₂ hmsg₂ ↦ ?_
  · rw [r.key_of_writes hm₁ (v0 := .lit 2) (v1 := .lit 0)
      (v2 := .un (.ubfm 5 31) .W32 (.load 0 12 4)) (by native_decide) (by native_decide) (by native_decide)]
    exact r.key2_eq hK.2.2.2.2.1
  · exact r.copy20 hm₁ (o := 16056) (a := 7512) (by omega) (by native_decide) (by native_decide) (by native_decide) hs hbs
  · have hl99 : Labels.label ".LSphincsVerify_49" = r.pc Sphincs.SphincsVerify.b103Offset :=
      r.label_of_block hp Sphincs.SphincsVerify.b103_in_code rfl
    refine r.layerRest hp hpre hc (l := 2) (kn := kn1) (knC := kn1) (kn' := kn1) (by native_decide) hK₂ hk₂ stable_kn1
      hLeaf hkey₂ Sphincs.SphincsVerify.b78_in_code Sphincs.SphincsVerify.b78_next
      (List.cons_ne_nil _ _) run_b77 (by native_decide) (by native_decide) (by native_decide) hl99 (by native_decide)
      Sphincs.SphincsVerify.b79_in_code Sphincs.SphincsVerify.b79_next run_b78 (by native_decide)
      (sp := 10) (n := 20) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
      (by omega) (by omega) (by omega) rfl (by native_decide) (by native_decide) (by native_decide) stable_kn1 ?_
    intro leaf ⟨xs, hW⟩ m' hK' hk' hFold
    have hlen := treeFold_length r.seed (r.key 2) leaf (r.sig.path 2) (wotsLeaf_lengths hW).2
    rw [r.resultFrom_some (by native_decide) hW, r.resultFrom_three]
    refine r.tail hp hpre hlen hK' hFold ?_
    exact hk'.2.2.1.trans (eval_ptr0 (r := r) m' (fun _ ↦ 0) 15256)

/-- **The middle layer**: from the previous root `s` at `7512`. -/
theorem Run.layer1 (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : LayerCallees) {s : List UInt8} (hs : s.length = 20) {m : MachineData} (hK : Keep r m)
    (hk : KnownOK r m kn1) (hbs : BytesAt m.dmem (r.off 7512) s) :
    Eventually (step1 NativeRustcArm.Host.exe) (r.Done (r.resultFrom 1 s))
      ⟨m, r.pc Sphincs.SphincsVerify.b74Offset⟩ := by
  refine r.wotsStep hp hpre hc (l := 1) (by native_decide) Sphincs.SphincsVerify.b74_in_code
    Sphincs.SphincsVerify.b74_next run_b73 (by native_decide) hK hk (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) hs (fun m₁ hm₁ ↦ ?_) (fun m₁ hm₁ _ ↦ ?_) (by native_decide)
    stable_kn1 fun m₂ hK₂ hk₂ hLeaf hkey₂ hmsg₂ ↦ ?_
  · rw [r.key_of_writes hm₁ (v0 := .lit 1) (v1 := .un (.ubfm 10 63) .W64 (.load 0 16 8))
      (v2 := .un (.ubfm 5 9) .W32 (.load 0 16 8)) (by native_decide) (by native_decide) (by native_decide)]
    exact r.key1_eq hK.2.2.1
  · exact r.copy20 hm₁ (o := 16056) (a := 7512) (by omega) (by native_decide) (by native_decide) (by native_decide) hs hbs
  · have hl99 : Labels.label ".LSphincsVerify_49" = r.pc Sphincs.SphincsVerify.b103Offset :=
      r.label_of_block hp Sphincs.SphincsVerify.b103_in_code rfl
    refine r.layerRest hp hpre hc (l := 1) (kn := kn1) (knC := kn1) (kn' := kn1) (by native_decide) hK₂ hk₂ stable_kn1
      hLeaf hkey₂ Sphincs.SphincsVerify.b75_in_code Sphincs.SphincsVerify.b75_next
      (List.cons_ne_nil _ _) run_b74 (by native_decide) (by native_decide) (by native_decide) hl99 (by native_decide)
      Sphincs.SphincsVerify.b76_in_code Sphincs.SphincsVerify.b76_next run_b75 (by native_decide)
      (sp := 5) (n := 5) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
      (by omega) (by omega) (by omega) rfl (by native_decide) (by native_decide) (by native_decide) stable_kn1 ?_
    intro leaf ⟨xs, hW⟩ m' hK' hk' hFold
    have hlen := treeFold_length r.seed (r.key 1) leaf (r.sig.path 1) (wotsLeaf_lengths hW).2
    rw [r.resultFrom_some (by native_decide) hW]
    exact r.layer2 hp hpre hc hlen hK' hk' hFold

/-- **The first layer**: from the FORS key `s` at `16056`. -/
theorem Run.layer0 (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : LayerCallees) {s : List UInt8} (hs : s.length = 20) {m : MachineData} (hK : Keep r m)
    (hk : KnownOK r m kA) (hbs : BytesAt m.dmem (r.off 16056) s) :
    Eventually (step1 NativeRustcArm.Host.exe) (r.Done (r.resultFrom 0 s))
      ⟨m, r.pc Sphincs.SphincsVerify.b71Offset⟩ := by
  refine r.wotsStep hp hpre hc (l := 0) (by native_decide) Sphincs.SphincsVerify.b71_in_code
    Sphincs.SphincsVerify.b71_next run_b70 (by native_decide) hK hk (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) hs (fun m₁ hm₁ ↦ ?_) (fun m₁ hm₁ hkb ↦ ?_) (by native_decide)
    stable_kn0 fun m₂ hK₂ hk₂ hLeaf hkey₂ hmsg₂ ↦ ?_
  · rw [r.key_of_writes hm₁ (v0 := .lit 0) (v1 := .load 0 24 8) (v2 := .load 0 36 4)
      (by native_decide) (by native_decide) (by native_decide)]
    exact r.key0_eq hK.2.2.2.1 hK.2.2.2.2.2
  · exact hkb 16056 s (by omega) (by rw [hs]; native_decide) hbs
  · have hl99 : Labels.label ".LSphincsVerify_49" = r.pc Sphincs.SphincsVerify.b103Offset :=
      r.label_of_block hp Sphincs.SphincsVerify.b103_in_code rfl
    refine r.layerRest hp hpre hc (l := 0) (kn := kn0) (knC := knC0) (kn' := kn1) (by native_decide) hK₂ hk₂
      stable_knC0
      hLeaf hkey₂ Sphincs.SphincsVerify.b72_in_code Sphincs.SphincsVerify.b72_next
      (List.cons_ne_nil _ _) run_b71 (by native_decide) (by native_decide) (by native_decide) hl99 (by native_decide)
      Sphincs.SphincsVerify.b73_in_code Sphincs.SphincsVerify.b73_next run_b72 (by native_decide)
      (sp := 0) (n := 5) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
      (by omega) (by omega) (by omega) rfl (by native_decide) (by native_decide) (by native_decide) stable_kn1 ?_
    intro leaf ⟨xs, hW⟩ m' hK' hk' hFold
    have hlen := treeFold_length r.seed (r.key 0) leaf (r.sig.path 0) (wotsLeaf_lengths hW).2
    rw [r.resultFrom_some (by native_decide) hW]
    exact r.layer1 hp hpre hc hlen hK' hk' hFold

/-- **`LayersSpec`**: from the FORS key, the three layers and the comparison return what
verification gives. -/
theorem layers_spec : LayersSpec := by
  intro r hp hc hpre m hm
  obtain ⟨hF, hI, hW, hs, h19, h21⟩ := hm
  exact r.layer0 hp hpre hc.2 r.forsPk_length ⟨hF, hI, hW⟩
    (knownOK_ptr h19 (knownOK_ptr h21 (knownOK_nil m))) hs

end

end NativeRustcArm.SphincsVerifyProof
