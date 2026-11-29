/-
  LeanVM.Guest.CoreMode.CoreResG

  A heap certificate's residuals of families: the generic families' (`CoreRes.lean`), and each function's own
  (`FnReg.fams`, `FnReg.gwFams`).
-/

module

public import LeanVM.Guest.CoreMode.CoreRes
public import LeanVM.Guest.CoreMode.Gen.FnFams
meta import LeanVM.Guest.CoreRef

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **The function's own families**, ghost-free (`FnReg.fams` under its name): selected once a check, so a residual
tries its function's families alone. -/
noncomputable def ownFams (fn : Fn) : List (String × (Fn → CRes → Bool)) := FnReg.fams.filter fun p ↦ fn.name == p.1

/-- **A residual of a function's own family**, ghost-free (`ownFams`). -/
noncomputable def ownFam (fn : Fn) (r : CRes) : Bool := (ownFams fn).any fun p ↦ p.2 fn r

/-- **The function's own families over its own parameter words as ghosts** (`FnReg.gwFams` under its name). -/
noncomputable def gwFams (fn : Fn) : List (String × (Fn → List (CCell × ℕ) → CRes → Bool)) :=
  FnReg.gwFams.filter fun p ↦ fn.name == p.1

/-- **A residual of a function's own family over its own parameter words as ghosts** (`gwFams`), its ghost slots `gw`
some. -/
noncomputable def gwFam (fn : Fn) (gw : List (CCell × ℕ)) (r : CRes) : Bool :=
  !gw.isEmpty && (gwFams fn).any fun p ↦ p.2 fn gw r

theorem gwFam_nil (fn : Fn) (r : CRes) : gwFam fn [] r = false := rfl

/-- **A residual of a family**, ghost-free (`resFam`, `resQ`, `rcPts`, `rcTab`, the function's own `ownFam`, its values
below `GB`), or of a ghost family (`ml`, `st`, `cm`, the function's own over its own parameter words `gwFam`). -/
noncomputable def resFamG (fn : Fn) (xc : List ℕ) (gw : List (CCell × ℕ)) (r : CRes) : Bool :=
  ((resFam fn xc r || resQ fn r || rcPts fn r || rcTab fn r || ownFam fn r) && r.vals.all (Nat.blt · GB)) ||
    mlSub fn r || stSub fn r || cmSub fn r || gwFam fn gw r

/-- **Every residual of the function's heap certificate of a family.** -/
noncomputable def resOk (Cf : CFun) : Bool := Cf.H.res.all (resFamG Cf.fn Cf.xc Cf.H.sig.gw)

/-- **The ghost family's links** (`ml`): its caller's cells as its function's data says (`mlK`: the entries table
its one ghost slot, the bound its parameter `limit`); it names no ghost value. -/
noncomputable def mlGl (Cf : CFun) : Bool :=
  (mlK Cf.fn).any (fun p ↦ decide (Cf.gl = p.2.2.2.2.2)) && Nat.beq Cf.H.sig.ghosts 1 && ngB Cf.fn

/-- **A loop callee of `anyLink`'s links**: its caller's cell `2` its entries parameter, cell `5` its bound parameter
times `g` (`anyLink`'s), its caller's frame address its one ghost slot, after its parameters; it names no ghost
value. -/
noncomputable def alGl (Cf : CFun) : Bool :=
  Res.anyLink.fams.any (fun F ↦ Cf.fn.name == F.1 &&
    decide (Cf.gl = [(2, F.2.1, 0), (5, F.2.2, 1), (0, Cf.fn.params.length, 0)])) &&
    Nat.beq Cf.H.sig.ghosts 1 && ngB Cf.fn && Cf.H.sig.gw.isEmpty

/-- **Own parameter words as the ghost slots** (`HSig.gw`): ghost `j` the word at the `j`-th cell, one per ghost, over
values below `GB`, and the function naming no ghost value (`ngB`). -/
def gwSlots (Cf : CFun) : Bool :=
  Nat.beq Cf.H.sig.ghosts Cf.H.sig.gw.length && decide (Cf.H.sig.gw.map (·.2) = List.range Cf.H.sig.gw.length) &&
    (Cf.H.sig.gw.all fun x ↦ x.1.bases.all fun b ↦ Nat.blt b.1 GB) && ngB Cf.fn

/-- **An instance's ghost words, its own parameter words** (`gwSlots`): ghost `j` the reference's word at the `j`-th
cell's address at `σ` (`setG`), `GwR`. -/
theorem gwR_setG {κ : ℕ} {img : MemoryImage κ} {Cf : CFun} {σ : Val} (h : gwSlots Cf = true) :
    GwR img Cf.H.sig (setG σ (Cf.H.sig.gw.map fun x ↦ (img.read (x.1.addrW (vw σ))).getD 0)) := by
  intro c j hc
  simp only [gwSlots, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq, List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨hgh, hix⟩, hlt⟩, -⟩ := h
  obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hc
  have hij : j = i := by
    have h1 := congrArg (·[i]?) hix
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, hci, Option.map_some] at h1
    rw [List.getElem?_range hi] at h1
    exact Option.some.inj h1
  subst hij
  have haddr : c.addrW (vw (setG σ (Cf.H.sig.gw.map fun x ↦ (img.read (x.1.addrW (vw σ))).getD 0))) =
      c.addrW (vw σ) := by
    unfold CCell.addrW
    rw [valW_congr fun b hb ↦ ?_]
    exact setG_eq (show (V.n b.1).idx < GB from hlt (c, j) hc b hb)
  rw [haddr]
  have hO := ownG_setG (G := Cf.H.sig) (σ := σ)
    (gw := Cf.H.sig.gw.map fun x ↦ (img.read (x.1.addrW (vw σ))).getD 0) (by rw [List.length_map, hgh])
  have hj : j < Cf.H.sig.ghosts := by rw [hgh]; exact hi
  have h2 := congrArg (·[j]?) hO
  simp only [ownG, List.getElem?_map, List.getElem?_range hj, Option.map_some, List.getElem?_eq_getElem hi,
    hci] at h2
  exact Option.some.inj h2

/-- **`glOk` of a function no ghost family names** (`cmK`, `stK`, `mlK` none): no linked cell, or `anyLink`'s, with
no ghost; or its own parameter words as its ghost slots (`gwSlots`); or a loop callee of `anyLink` (`alGl`). -/
noncomputable def glTail (Cf : CFun) : Bool :=
  ((Cf.gl.isEmpty || Res.anyLink.fams.any fun F ↦ Cf.fn.name == F.1 && decide (Cf.gl = [(2, F.2.1, 0), (5, F.2.2, 1)]))
    && Nat.beq Cf.H.sig.ghosts 0 && Cf.H.sig.gw.isEmpty) || (Cf.gl.isEmpty && gwSlots Cf) || alGl Cf

/-- **The caller's cells linked** (`CFun.gl`), of a family: none, or those of a callee of `anyLink` (a read of
its caller's entries table, `Fam/LinkDefs.lean`): the caller's cell `2` its entries parameter, cell `5` its bound
parameter times `g`, with no ghost slot, or for a loop the same and its caller's frame address its one ghost slot
(`alGl`); for a ghost family specialization its function's (`mlGl`); for a stream-cursor loop its caller's
stream and frame (`stGl`); for a frame loop over its caller's table its caller's entries, bound and frame (`cmGl`); or
none, the ghost slots own parameter words (`gwSlots`). -/
noncomputable def glOk (Cf : CFun) : Bool :=
  bif (cmK Cf.fn).isSome then cmGl Cf && Cf.H.sig.gw.isEmpty else
  bif (stK Cf.fn).isSome then stGl Cf && Cf.H.sig.gw.isEmpty else
  bif (mlK Cf.fn).isSome then mlGl Cf && Cf.H.sig.gw.isEmpty else glTail Cf

/-! ## A function no ghost family names, by its index -/

/-- **A function at an index of `is` has the name `n`** (`coreOf`, indices from `1`). -/
noncomputable def idxIn (is : List ℕ) (n : String) : Bool :=
  is.any fun i ↦ Nat.ble 1 i && Nat.ble i coreProgram.length && (coreOf i).name == n

/-- **The indices `is` hold every function a ghost family names** (`cmLoops`, `stLoops`, `mlLoops`). -/
noncomputable def glIdxOk (is : List ℕ) : Bool :=
  (FnReg.cmLoops.all fun p ↦ idxIn is p.1) && (stLoops.all fun p ↦ idxIn is p.1) &&
    FnReg.mlLoops.all fun p ↦ idxIn is p.1

/-- **`glOk` of function `j`** (`coreOf j`): at an index outside `is` (`glIdxOk`), a function of no ghost family, so
`glTail` alone, its name never read: the kernel encodes a name it compares, once a declaration. -/
noncomputable def glByIdx (is : List ℕ) (j : ℕ) (Cf : CFun) : Bool :=
  bif Nat.ble 1 j && Nat.ble j core_count% && !is.contains j then glTail Cf else glOk Cf

end

public section

private theorem led_getElem {α : Type} : ∀ (l : List α) (n : ℕ) (d : α) (h : n < l.length),
    listElementOrDefault l n d = l[n]
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: l, n + 1, d, h => led_getElem l n d (by simp at h; omega)

/-- **Functions of one name have one index.** -/
theorem coreOf_name_inj {i j : ℕ} (hi : 1 ≤ i ∧ i ≤ coreProgram.length) (hj : 1 ≤ j ∧ j ≤ coreProgram.length)
    (h : (coreOf i).name = (coreOf j).name) : i = j := by
  unfold coreOf at h
  rw [led_getElem _ _ _ (by omega), led_getElem _ _ _ (by omega)] at h
  have := (List.Nodup.getElem_inj_iff coreProgram_names_nodup (i := i - 1) (j := j - 1)
    (hi := by simp; omega) (hj := by simp; omega)).mp (by simpa using h)
  omega

theorem lookup_none_of_idx {β : Type} {is : List ℕ} {j : ℕ} (hj : 1 ≤ j ∧ j ≤ coreProgram.length)
    (hn : is.contains j = false) :
    ∀ {L : List (String × β)}, (L.all fun p ↦ idxIn is p.1) = true → L.lookup (coreOf j).name = none
  | [], _ => rfl
  | (k, b) :: L, hs => by
    rw [List.all_cons, Bool.and_eq_true] at hs
    have hne : (coreOf j).name ≠ k := by
      rintro rfl
      obtain ⟨i, hi, hc⟩ := List.any_eq_true.mp hs.1
      simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hc
      obtain rfl := coreOf_name_inj ⟨hc.1.1, hc.1.2⟩ hj hc.2
      rw [List.contains_iff_mem.mpr hi] at hn
      exact Bool.noConfusion hn
    simp only [List.lookup, beq_eq_false_iff_ne.mpr hne]
    exact lookup_none_of_idx hj hn hs.2

theorem glOk_of_idx {is : List ℕ} (hs : glIdxOk is = true) {j : ℕ} {Cf : CFun} (hj : coreOf j = Cf.fn)
    (h : glByIdx is j Cf = true) : glOk Cf = true := by
  unfold glByIdx at h
  cases hc : (Nat.ble 1 j && Nat.ble j core_count% && !is.contains j)
  · rw [hc] at h
    exact h
  · rw [hc] at h
    simp only [Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true'] at hc
    have hv : 1 ≤ j ∧ j ≤ coreProgram.length := ⟨hc.1.1, by rw [coreProgram_length]; exact hc.1.2⟩
    simp only [glIdxOk, Bool.and_eq_true] at hs
    have hcm : cmK Cf.fn = none := by rw [← hj]; exact lookup_none_of_idx hv hc.2 hs.1.1
    have hst : stK Cf.fn = none := by rw [← hj]; exact lookup_none_of_idx hv hc.2 hs.1.2
    have hml : mlK Cf.fn = none := by rw [← hj]; exact lookup_none_of_idx hv hc.2 hs.2
    unfold glOk
    rw [hcm, hst, hml]
    exact h

end

end LeanVM.Guest.CoreMode
