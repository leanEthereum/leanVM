module

public import X86.Auto.Align
public import X86.Auto.Frame

/-!
# `At2H.callNV`: `At2H.callN` back at a cut with region aliases

`callOkN` asks the cut after the call to have no alias; a cut keeping caller regions by their ghosts (`Skel.regions`)
has the aliases `var j ↦ (r, 0)`, which hold in any environment (`aliases_var`). Same proof as `At2H.callN`.
-/

namespace X86.Auto

open X86 X86.Sym X86.Cfg

@[expose] public section

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}

/-- `callOkN` with `B`'s aliases the regions' ghosts (`aliasVarOk`), the callee's results `res`. -/
def callOkNV (fsz : Nat) (A B : Cut2H) (S : SState) (clim : List (Nat × Nat × Nat))
    (res : List (Reg64 × Nat) := []) : Bool :=
  callOk2H [] res [] A B (relinE [] A.toCut B.toCut S) (limOf S) clim && A.rs[0]? == some (17, fsz + 8) &&
    decide (B.heap.length ≤ A.heap.length) && aliasVarOk B && footIn A fsz A.dirty && footIn A fsz (limOf S)

/-- **`At2H.callN` back at a cut whose aliases are its regions' ghosts**, with results `res`. -/
theorem At2H.callNV (hA : At2H k m0 fsz O A P g st) {l : Label} {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} (hspec : Spec (Labels.label l) Pc Qc) {clim : List (Nat × Nat × Nat)}
    {i : Nat} {cs : List (SBool × Bool)} {res : List (Reg64 × Nat)} (hok : callOkNV fsz A B S clim res = true)
    (hi : B.i = i)
    (hPc : ∀ st1 : MachineState, Match (A.envAt k g st.data) S st1.data → Kept m0.dmem st1.data.dmem →
      SameOutside m0.dmem st1.data.dmem (Foot m0 fsz O (A.H k g st.data)) → st1.data.df = m0.df → Pc st1.data)
    (hB : ∀ st1 st2 : MachineState, Match (A.envAt k g st.data) S st1.data →
      SameOutside m0.dmem st1.data.dmem (Foot m0 fsz O (A.H k g st.data)) → Qc st1.data st2.data →
      SameOutside st1.data.dmem st2.data.dmem (fun a => InLim (A.envAt k g st.data) clim a ∨ InOuter O a) ∧
      Saved st1.data st2.data ∧
      P' (gCH [] res [] A B (relinE [] A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data) :
    ∀ st1, Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call l i⟩ st1 →
      Eventually (stepX) (fun st2 => At2H k m0 fsz O B P'
        (gCH [] res [] A B (relinE [] A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [callOkNV, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hcall, hr0⟩, hhl⟩, hal⟩, hfd⟩, hfl⟩ := hok
  intro st1 ⟨hm, _, hpc⟩
  have hk1 := hm.kept hA.wf
  have hfoot := At2H.footLeaf hA hr0 hfd hm (writesWithin_limOf S) hfl
  refine At2H.call hA (relinE_match [] A.toCut B.toCut hm) hpc hspec
    (hPc st1 hm (hA.kept.trans hk1) hfoot (hm.df.trans hA.df)) hi hcall fun st2 hq => ?_
  obtain ⟨hf, hs, hP⟩ := hB st1 st2 hm hfoot hq
  refine ⟨?_, aliases_var hal _ _ _, hP⟩
  rw [List.drop_eq_nil_of_le hhl]
  exact CallEffH.nil hf hs

end

end

end X86.Auto
