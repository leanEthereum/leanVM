module

public import NativeRustcArm.SphincsVerify.Mid
public import NativeRustcArm.SphincsVerify.KeyVals
public meta import NativeRustcArm.SphincsVerify.Step
public meta import NativeRustcArm.SphincsVerify.Core
public meta import NativeRustcArm.SphincsVerify.Mid
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part2

/-!
# The three layers

Each layer is a block calling `wots_leaf` (`Run.wotsStep`), the codeword test and the block calling
`tree_fold` (`Run.layerRest`); the last layer's fold leads to the comparison (`Run.tail`).
`layer2`, `layer1`, `layer0` run the layers from the last; `layers_spec` is `LayersSpec`.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_block run_b83 := exec b83 (frameS (ptrList knW0))
sym_block run_b84 := exec b84 (frameS (ptrList knL))
sym_block run_b85 := exec b85 (frameS (ptrList knL))
sym_block run_b86 := exec b86 (frameS (ptrList knL))
sym_block run_b87 := exec b87 (frameS (ptrList knL))
sym_block run_b88 := exec b88 (frameS (ptrList knL))
sym_block run_b89 := exec b89 (frameS (ptrList knL2))
sym_block run_b90 := exec b90 (frameS (ptrList knL2))
sym_block run_b91 := exec b91 (frameS (ptrList knL2))

public section

variable [NativeRustcArm.Host]

/-- **The last layer**: from the previous root `s` at `10520`. -/
theorem Run.layer2 (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : LayerCallees) {s : List UInt8} (hs : s.length = 18) {m : MachineData} (hK : Keep r m)
    (hk : KnownOK r m (ptrList knL2)) (hbs : BytesAt m.dmem (r.off 10520) s) :
    Eventually (step1 NativeRustcArm.Host.exe) (r.Done (r.resultFrom 2 s))
      ⟨m, r.pc Sphincs.SphincsVerify.b89Offset⟩ := by
  refine r.wotsStep hp hpre hc (l := 2) (by decide) Sphincs.SphincsVerify.b89_in_code
    Sphincs.SphincsVerify.b89_next run_b89 (by decide) hK hk (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hs (fun m₁ hm₁ ↦ ?_) (fun m₁ hm₁ hkb ↦ ?_) (kn := knL2)
    (by decide) fun m₂ hK₂ hk₂ hLeaf hkey₂ hmsg₂ ↦ ?_
  · rw [r.key_of_writes hm₁ (v0 := .lit 2) (v1 := .lit 0)
      (v2 := .un (.ubfm 16 25) .W32 (.load 0 0 8)) (by decide) (by decide) (by decide)]
    exact r.key2_eq hK.2.2.1
  · exact r.copy18' hm₁ (o := 25640) (a := 10520) (by omega) (by decide) (by decide) (by decide)
      hs hbs
  · have hl55 : Labels.label ".LSphincsVerify_55" = r.pc Sphincs.SphincsVerify.b113Offset :=
      r.label_of_block hp Sphincs.SphincsVerify.b113_in_code rfl
    refine r.layerRest hp hpre hc (l := 2) (kn := knL2) (kn' := knL2) (by decide) hK₂ hk₂ hLeaf hkey₂
      Sphincs.SphincsVerify.b90_in_code Sphincs.SphincsVerify.b90_next (List.cons_ne_nil _ _) run_b90
      (by decide) (by decide) (by decide) hl55 (by decide)
      Sphincs.SphincsVerify.b91_in_code Sphincs.SphincsVerify.b91_next run_b91 (by decide)
      (sp := 16) (n := 10) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) rfl (by decide) (by decide) (by decide) ?_
    intro leaf ⟨xs, hW⟩ m' hK' hk' hFold
    have hlen := treeFold_length r.seed (r.key 2) leaf (r.sig.path 2) (wotsLeaf_lengths hW).2
    rw [r.resultFrom_some (by decide) hW, r.resultFrom_three]
    refine r.tail hp hpre hlen hK' hFold ?_ ?_
    · have := hk'.2.2.1
      unfold Run.RegIs
      rw [this, eval_ptr0]
    · have := hk'.2.2.2.1
      unfold Run.RegIs
      rw [this, eval_ptr0]

/-- **The middle layer**: from the previous root `s` at `10520`. -/
theorem Run.layer1 (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : LayerCallees) {s : List UInt8} (hs : s.length = 18) {m : MachineData} (hK : Keep r m)
    (hk : KnownOK r m (ptrList knL)) (hbs : BytesAt m.dmem (r.off 10520) s) :
    Eventually (step1 NativeRustcArm.Host.exe) (r.Done (r.resultFrom 1 s))
      ⟨m, r.pc Sphincs.SphincsVerify.b86Offset⟩ := by
  refine r.wotsStep hp hpre hc (l := 1) (by decide) Sphincs.SphincsVerify.b86_in_code
    Sphincs.SphincsVerify.b86_next run_b86 (by decide) hK hk (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hs (fun m₁ hm₁ ↦ ?_) (fun m₁ hm₁ hkb ↦ ?_) (kn := knL)
    (by decide) fun m₂ hK₂ hk₂ hLeaf hkey₂ hmsg₂ ↦ ?_
  · rw [r.key_of_writes hm₁ (v0 := .lit 1) (v1 := .un (.ubfm 16 63) .W64 (.load 0 8 8))
      (v2 := .un (.ubfm 8 15) .W32 (.load 0 8 8)) (by decide) (by decide) (by decide)]
    exact r.key1_eq hK.2.2.2.1
  · exact r.copy18' hm₁ (o := 25640) (a := 10520) (by omega) (by decide) (by decide) (by decide)
      hs hbs
  · have hl55 : Labels.label ".LSphincsVerify_55" = r.pc Sphincs.SphincsVerify.b113Offset :=
      r.label_of_block hp Sphincs.SphincsVerify.b113_in_code rfl
    refine r.layerRest hp hpre hc (l := 1) (kn := knL) (kn' := knL2) (by decide) hK₂ hk₂ hLeaf hkey₂
      Sphincs.SphincsVerify.b87_in_code Sphincs.SphincsVerify.b87_next (List.cons_ne_nil _ _) run_b87
      (by decide) (by decide) (by decide) hl55 (by decide)
      Sphincs.SphincsVerify.b88_in_code Sphincs.SphincsVerify.b88_next run_b88 (by decide)
      (sp := 8) (n := 8) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) rfl (by decide) (by decide) (by decide) ?_
    intro leaf ⟨xs, hW⟩ m' hK' hk' hFold
    have hlen := treeFold_length r.seed (r.key 1) leaf (r.sig.path 1) (wotsLeaf_lengths hW).2
    rw [r.resultFrom_some (by decide) hW]
    exact r.layer2 hp hpre hc hlen hK' hk' hFold

/-- **The first layer**: from the FORS key `s` at `25640`. -/
theorem Run.layer0 (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : LayerCallees) {s : List UInt8} (hs : s.length = 18) {m : MachineData} (hK : Keep r m)
    (hk : KnownOK r m (ptrList knW0)) (hbs : BytesAt m.dmem (r.off 25640) s) :
    Eventually (step1 NativeRustcArm.Host.exe) (r.Done (r.resultFrom 0 s))
      ⟨m, r.pc Sphincs.SphincsVerify.b83Offset⟩ := by
  refine r.wotsStep hp hpre hc (l := 0) (by decide) Sphincs.SphincsVerify.b83_in_code
    Sphincs.SphincsVerify.b83_next run_b83 (by decide) hK hk (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hs (fun m₁ hm₁ ↦ ?_) (fun m₁ hm₁ hkb ↦ ?_) (kn := knL)
    (by decide) fun m₂ hK₂ hk₂ hLeaf hkey₂ hmsg₂ ↦ ?_
  · rw [r.key_of_writes hm₁ (v0 := .lit 0) (v1 := .load 0 16 8) (v2 := .load 0 24 8)
      (by decide) (by decide) (by decide)]
    exact r.key0_eq hK.2.2.2.2.1 hK.2.2.2.2.2
  · exact hkb 25640 s (by omega) (by rw [hs]; decide) hbs
  · have hl55 : Labels.label ".LSphincsVerify_55" = r.pc Sphincs.SphincsVerify.b113Offset :=
      r.label_of_block hp Sphincs.SphincsVerify.b113_in_code rfl
    refine r.layerRest hp hpre hc (l := 0) (kn := knL) (kn' := knL) (by decide) hK₂ hk₂ hLeaf hkey₂
      Sphincs.SphincsVerify.b84_in_code Sphincs.SphincsVerify.b84_next (List.cons_ne_nil _ _) run_b84
      (by decide) (by decide) (by decide) hl55 (by decide)
      Sphincs.SphincsVerify.b85_in_code Sphincs.SphincsVerify.b85_next run_b85 (by decide)
      (sp := 0) (n := 8) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) rfl (by decide) (by decide) (by decide) ?_
    intro leaf ⟨xs, hW⟩ m' hK' hk' hFold
    have hlen := treeFold_length r.seed (r.key 0) leaf (r.sig.path 0) (wotsLeaf_lengths hW).2
    rw [r.resultFrom_some (by decide) hW]
    exact r.layer1 hp hpre hc hlen hK' hk' hFold

/-- **`LayersSpec`**: from the FORS key, the three layers and the comparison return what
verification gives. -/
theorem layers_spec : LayersSpec := by
  intro r hp hc hpre m hm
  obtain ⟨hF, hI, hW, hs, h19, h22, h21, h23⟩ := hm
  have hk : KnownOK r m (ptrList knW0) := by
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · show (m.regs.getXReg .X19).toBitVec = (Sym.ptr 0 ((10520 : Nat) : Int)).eval (r.env m)
      rw [eval_ptr0]; exact h19
    · show (m.regs.getXReg .X21).toBitVec = (Sym.ptr 0 ((22544 : Nat) : Int)).eval (r.env m)
      rw [eval_ptr0]; exact h21
    · show (m.regs.getXReg .X22).toBitVec = (Sym.ptr 0 ((10520 : Nat) : Int)).eval (r.env m)
      rw [eval_ptr0]; exact h22
    · show (m.regs.getXReg .X23).toBitVec = (Sym.ptr 0 ((21248 : Nat) : Int)).eval (r.env m)
      rw [eval_ptr0]; exact h23
  exact r.layer0 hp hpre hc.2 r.forsPk_length ⟨hF, hI, hW⟩ hk hs

end

end NativeRustcArm.SphincsVerifyProof
