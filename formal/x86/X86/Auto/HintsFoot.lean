module

public import X86.Auto.HintsVMov
public import X86.Auto.RgPieces

/-!
# The hints are outside a call leaf's footprint

At a hints pusher's call leaf, the header and the hints' cells must be in the outer ranges (`inJ_of_frame`): in none
of the leaf's written or dirty pieces (`InLim`) nor its heap ranges. `At2H.notFoot`: so when every piece lies in a
cell `C` of the cut (`limCells`, decided: `(r, j, n)` the first `n` bytes of region `r`, base ghost `j`) each inside
owned cells other than the header's, and every heap range is an owned cell other than the header's. `cellIn` gives a
cell that is one owned cell. `HintsV.cut`: an owned cell cut in two (a stack cell at the callees' return slot, so a
callee's window and an argument above it are distinct cells for `HintsPush.preOf`).
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Pilot
open X86.Pilot.ADCallees (Strm)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {d : DataMem}
  {own ro : List Rng} {v : BitVec 64} {hs : List Strm} {iH : Nat}

/-- Every byte of `[x, x + n)` in an owned cell other than the header's. -/
def OwnOut (own : List Rng) (iH : Nat) (x : BitVec 64) (n : Nat) : Prop :=
  ∀ a, InRange x n a → ∃ i c, own[i]? = some c ∧ i ≠ iH ∧ In c a

omit [XHostV] [AllocModel] in
/-- **A cut's cell that is (the start of) owned cell `i`**. -/
theorem cellIn {i : Nat} {c : Rng} (hi : own[i]? = some c) (hne : i ≠ iH) {x : BitVec 64} {n : Nat} (hx : x = c.1)
    (hn : n ≤ c.2) : OwnOut own iH x n := fun a h => by
  refine ⟨i, c, hi, hne, ?_⟩
  subst hx
  unfold InRange at h
  show InRange c.1 c.2 a
  unfold InRange
  omega

omit [XHostV] in
/-- **An owned cell cut in two** at offset `o`. -/
theorem HintsV.cut {pre post : List Rng} {x : BitVec 64} {n o : Nat} (hV : HintsV d (pre ++ (x, n) :: post) ro v hs)
    (ho : o < n) : HintsV d (pre ++ (x, o) :: (x + BitVec.ofNat 64 o, n - o) :: post) ro v hs := by
  have hS := hV.sep
  rw [List.append_assoc, List.cons_append] at hS
  have hc := Sep.cut hS ho
  exact ⟨by simpa using hc, hV.hat⟩

/-- **The header and the hints miss the leaf's pieces and heap ranges.** -/
theorem At2H.notFoot (hA : At2H k m0 fsz O A P g st) (hV : HintsV d own ro v hs) (hH : own[iH]? = some (v, 24))
    {C L : List (Nat × Nat × Nat)} (hok : limCells A.toCut C L = true)
    (hC : ∀ c ∈ C, OwnOut own iH (g c.2.1) c.2.2)
    (hO : ∀ o ∈ A.H k g st.data, ∃ i, own[i]? = some o ∧ i ≠ iH) {a : BitVec 64}
    (ha : In (v, 24) a ∨ InHints d v hs a) :
    ¬ (InLim (A.envAt k g st.data) L a ∨ InOuter (A.H k g st.data) a) := by
  rintro (h | ⟨o, ho, hin⟩)
  · obtain ⟨c, hc, hin⟩ := At2H.inCells hA hok h
    obtain ⟨i, x, hx, hne, hin'⟩ := hC c hc a hin
    exact hV.outX hH (.inl ⟨i, hx, hne⟩) hin' ha
  · obtain ⟨i, hi, hne⟩ := hO o ho
    exact hV.outX hH (.inl ⟨i, hi, hne⟩) hin ha

end

end

end X86.Auto.V
