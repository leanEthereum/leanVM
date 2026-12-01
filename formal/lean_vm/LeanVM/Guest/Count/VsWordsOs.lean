/-
  LeanVM.Guest.Count.VsWordsOs

  `verify_sub`'s callees' words with `open_stacked`'s at the deployed frame sizes
  (`VsWordsOs Deployed.fs`): `vsWords` and `open_stacked`'s arms' callees from the words certificates
  (`Count/VsOsAll`).
-/

module

public import LeanVM.Guest.Count.VsWords
public import LeanVM.Guest.Count.VsBoundBase
public import LeanVM.Guest.Count.VsOsAll
public import LeanVM.Guest.B1.VerifySub.BoundsB

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest

@[expose] public section

/-- Every deployed frame is below `2^32`: the compiler's sizes, by the kernel, and `main`'s. -/
theorem fs_lt (f : String) : Deployed.fs f < 2 ^ 32 := by
  have hall : Deployed.Data.frameSizes.all (fun x ↦ decide (x < 2 ^ 32)) = true := by decide +kernel
  have hat : ∀ j, Deployed.fsAt j < 2 ^ 32 := fun j ↦ by
    unfold Deployed.fsAt
    rw [List.getD_eq_getElem?_getD]
    cases hj : Deployed.Data.frameSizes[j]? with
    | none => simp
    | some x =>
      simpa using of_decide_eq_true (List.all_eq_true.mp hall x (List.mem_of_getElem? hj))
  have hN : ∀ j, Deployed.fsN j < 2 ^ 32 := fun j ↦ by
    unfold Deployed.fsN
    cases Nat.beq j 1
    · exact max_lt (by norm_num) (hat _)
    · unfold Deployed.mainFrame; norm_num
  unfold Deployed.fs
  split
  · unfold Deployed.mainFrame; norm_num
  · exact max_lt (by norm_num) (hat _)
  · rcases Deployed.tailFs_le f with h | ⟨i, -, h⟩
    · rw [h]; norm_num
    · exact lt_of_le_of_lt h (hN _)

/-- Every deployed frame is below `2^32`. -/
theorem fs_lt (f : FnId) : B2C.fs f < 2 ^ 32 :=
  lt_of_lt_of_le (B2C.fs_lt f) (by norm_num)

/-- **`verify_sub`'s callees' words with `open_stacked`'s, at `B2C.fs`.** -/
noncomputable def vsWordsOs : B1.VerifySub.VsWordsOs B2C.fs where
  toVsWords := vsWords
  Bnd := wSBos
  hleaf := osLeafBounds
  hfs := fs_lt
  htl := Deployed.fs_tailKey_le

end
end LeanVM.Guest.Count
