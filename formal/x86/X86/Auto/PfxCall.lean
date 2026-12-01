module

public import X86.Auto.Outer
public import X86.Auto.Align
public import X86.Auto.Kit

/-!
# A call at any RSP of the frame, by `LeafFoot`

`At2H.callN` (a callee writing only the frame, its dirty ranges in the frame or an element) and `At2H.callO` (RSP at
the frame's base, an allocating callee) neither fit a frame with the callee's return slot at offset 8 (a 16-byte
aligned base, `Skel.align`) whose callee writes a caller's block. `At2H.callL` is `callN` with the leaf's footprint
`LeafFoot` (dirty caller regions included) in place of `Foot`, a callee that does not allocate.
-/

namespace X86.Auto

open X86 X86.Sym X86.Cfg

@[expose] public section

/-- A call leaf of a callee writing only `clim` and the outer ranges: the edge, no new heap range, aliases by base
ghosts. -/
def callOkL (fsz : Nat) (A B : Cut2H) (S : SState) (clim : List (Nat × Nat × Nat)) : Bool :=
  callOk2H [] [] [] A B (relinE [] A.toCut B.toCut S) (limOf S) clim && A.rs[0]? == some (17, fsz + 8) &&
    decide (B.heap.length ≤ A.heap.length) && aliasVarOk B

section
variable [XHost] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}

/-- **A call of a callee writing only `clim` and the outer ranges** (no allocation), at any RSP of the frame: its
precondition and effect see the caller's frame as `LeafFoot`. -/
theorem At2H.callL (hA : At2H k m0 fsz O A P g st) {l : Label} {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} (hspec : Spec (Labels.label l) Pc Qc) {clim : List (Nat × Nat × Nat)}
    {i : Nat} {cs : List (SBool × Bool)} (hok : callOkL fsz A B S clim = true) (hi : B.i = i)
    (hPc : ∀ st1 : MachineState, Match (A.envAt k g st.data) S st1.data → Kept m0.dmem st1.data.dmem →
      SameOutside m0.dmem st1.data.dmem (LeafFoot A k g st.data O S) → st1.data.df = m0.df → Pc st1.data)
    (hB : ∀ st1 st2 : MachineState, Match (A.envAt k g st.data) S st1.data →
      SameOutside m0.dmem st1.data.dmem (LeafFoot A k g st.data O S) → Qc st1.data st2.data →
      SameOutside st1.data.dmem st2.data.dmem (fun a => InLim (A.envAt k g st.data) clim a ∨ InOuter O a) ∧
      Saved st1.data st2.data ∧
      P' (gCH [] [] [] A B (relinE [] A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data) :
    ∀ st1, Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call l i⟩ st1 →
      Eventually (stepX) (fun st2 => At2H k m0 fsz O B P'
        (gCH [] [] [] A B (relinE [] A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [callOkL, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hcall, hr0⟩, hhl⟩, hal⟩ := hok
  intro st1 ⟨hm, _, hpc⟩
  have hk1 := hm.kept hA.wf
  have hfoot := At2H.leafFoot hA hm
  refine At2H.call hA (relinE_match [] A.toCut B.toCut hm) hpc hspec
    (hPc st1 hm (hA.kept.trans hk1) hfoot (hm.df.trans hA.df)) hi hcall fun st2 hq => ?_
  obtain ⟨hf, hs, hP⟩ := hB st1 st2 hm hfoot hq
  refine ⟨?_, aliases_var hal _ _ _, hP⟩
  rw [List.drop_eq_nil_of_le hhl]
  exact CallEffH.nil hf hs

end

end

end X86.Auto
