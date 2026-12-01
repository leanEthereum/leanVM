module

public import X86.Pilot.NewCall0AdTask
public import X86.Pilot.NewCall0AdWitX
public import X86.Pilot.NewCall0AdWitS

/-!
# `New_call`'s adapter: the signer models pinned by functions of the elements' bytes

`WitOk F` is not vacuous: the arms' models `lxHs` and `lsHs` read only the element's bytes and `g_pow`'s tables
(`NewCall0AdWitX.lxHs_eq`, `NewCall0AdWitS.lsHs_eq`), which the loaded image fixes (`NewCall0AdCongr.cnt_eq`), so they
are functions of the element's bytes (`witXc`, `witSc`: the model over any memory holding them with the image loaded,
`none` where no such memory exists). `witOk_of`: a model `F` with `F.witX = witXc` and `F.witS = witSc` meets `WitOk`.
-/

namespace X86.Pilot.NewCall0AdWit

open X86 X86.Alloc X86.Pilot.ADCallees X86.Pilot.NodeAggModel X86.Pilot.NewCall0AdCongr X86.Pilot.NewCall0AdTask

@[expose] public section

section
variable [XHostV]

open Classical in
/-- `lean_xmss_hints` of an element's 2468 bytes: the arm's model over a memory holding them with the image loaded. -/
noncomputable def witXc (b : List UInt8) : Option (List Strm) :=
  if h : ∃ p : MachineData × BitVec 64,
      X86.Code.ImageLoaded p.1 ∧ Mapped p.1.dmem p.2 2468 ∧ bytesAt p.1.dmem p.2 2468 = b
  then NewCall0XModel.lxHs h.choose.1.dmem h.choose.2 else none

open Classical in
/-- `lean_sphincs_hints` of an element's 7804 bytes: the arm's model over a memory holding them with the image
loaded. -/
noncomputable def witSc (b : List UInt8) : Option (List Strm) :=
  if h : ∃ p : MachineData × BitVec 64,
      X86.Code.ImageLoaded p.1 ∧ Mapped p.1.dmem p.2 7804 ∧ bytesAt p.1.dmem p.2 7804 = b
  then NewCall0SModel.lsHs h.choose.1.dmem h.choose.2 else none

theorem witXc_eq {m : MachineData} {T : BitVec 64} (hi : X86.Code.ImageLoaded m) (hM : Mapped m.dmem T 2468) :
    witXc (bytesAt m.dmem T 2468) = NewCall0XModel.lxHs m.dmem T := by
  have he : ∃ p : MachineData × BitVec 64,
      X86.Code.ImageLoaded p.1 ∧ Mapped p.1.dmem p.2 2468 ∧ bytesAt p.1.dmem p.2 2468 = bytesAt m.dmem T 2468 :=
    ⟨(m, T), hi, hM, rfl⟩
  unfold witXc
  rw [dite_eq_left_of_eq_true (eq_true he)]
  obtain ⟨h1, h2, h3⟩ := he.choose_spec
  exact NewCall0AdWitX.lxHs_eq (ag_of h2 hM h3) (cnt_eq h1 hi)

theorem witSc_eq {m : MachineData} {T : BitVec 64} (hi : X86.Code.ImageLoaded m) (hM : Mapped m.dmem T 7804) :
    witSc (bytesAt m.dmem T 7804) = NewCall0SModel.lsHs m.dmem T := by
  have he : ∃ p : MachineData × BitVec 64,
      X86.Code.ImageLoaded p.1 ∧ Mapped p.1.dmem p.2 7804 ∧ bytesAt p.1.dmem p.2 7804 = bytesAt m.dmem T 7804 :=
    ⟨(m, T), hi, hM, rfl⟩
  unfold witSc
  rw [dite_eq_left_of_eq_true (eq_true he)]
  obtain ⟨h1, h2, h3⟩ := he.choose_spec
  exact NewCall0AdWitS.lsHs_eq (ag_of h2 hM h3) (cnt_eq h1 hi)

/-- **The signer models pinned** for a model whose signer tasks are `witXc` and `witSc`. -/
theorem witOk_of {F : Fns} (hx : F.witX = witXc) (hs : F.witS = witSc) : WitOk F :=
  ⟨fun _ _ hi hM => hx ▸ witXc_eq hi hM, fun _ _ hi hM => hs ▸ witSc_eq hi hM⟩

end

end

end X86.Pilot.NewCall0AdWit
