module

public import Zkvm.Extraction.AgreementSet.Fast.Keys
public import Zkvm.Extraction.AgreementSet.TopC
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# The first forward answers, in the dictionary

`fwdIndex` (`AgreementSet/TopC.lean`) on the dictionary's table `tagFwd`: a forward query's input, packed,
holds its answer's number plus one, unless it holds one already. Read back by `fwdD`, it answers
as `fwdF (fwdIndex qs)` (**`fwdD_fwdIndexD`**), from any dictionary whose table is empty, and the
other tables are kept (`keeps_fwdIndexD`).
-/

namespace LeanVM.Extraction.AgreementSet.Direct

open LeanVM.Semantics LeanVM.Protocol LeanVM.Ram Common Snark Cost.Ram

@[expose] public section

/-- One query: a forward query's answer kept unless its input has one. -/
def fwdStepD (d : Dict) : PermutationQuery KeccakState × KeccakState → Dict
  | (.forward x, y) =>
    if d.get (tagKey tagFwd (packState x)) = 0 then
      d.set (tagKey tagFwd (packState x)) (packState y + 1)
    else d
  | (.inverse _, _) => d

/-- **The transcript's first forward answers**, into table `tagFwd`. -/
def fwdIndexD : List (PermutationQuery KeccakState × KeccakState) → Dict → Dict
  | [], d => d
  | q :: qs, d => fwdIndexD qs (fwdStepD d q)

/-- The permutation table `tagFwd` answers. -/
def fwdD (d : Dict) (x : KeccakState) : Option KeccakState :=
  let v := d.get (tagKey tagFwd (packState x))
  if v = 0 then none else some (unpackState (v - 1))

theorem fwdD_set (d : Dict) (x x' y : KeccakState) :
    fwdD (d.set (tagKey tagFwd (packState x)) (packState y + 1)) x' =
      if x = x' then some y else fwdD d x' := by
  unfold fwdD
  rw [get_set_tagKey d (by decide) (by decide)]
  by_cases h : x = x'
  · subst h
    simp [unpackState_packState]
  · simp [packState_inj, Ne.symm h, h]

theorem fwdD_fwdIndexD_or (qs : List (PermutationQuery KeccakState × KeccakState)) (d : Dict)
    (x : KeccakState) : fwdD (fwdIndexD qs d) x = (fwdD d x).or (Rpm.firstForward qs x) := by
  induction qs generalizing d with
  | nil => simp [fwdIndexD, Rpm.firstForward]
  | cons q qs ih =>
    rw [fwdIndexD, ih]
    obtain ⟨q, y⟩ := q
    cases q with
    | inverse z => simp [fwdStepD, Rpm.firstForward]
    | forward z =>
      simp only [fwdStepD, Rpm.firstForward, List.find?_cons]
      by_cases hd : d.get (tagKey tagFwd (packState z)) = 0
      · simp only [hd, ↓reduceIte, fwdD_set]
        by_cases hx : z = x
        · subst hx
          have hn : fwdD d z = none := by simp [fwdD, hd]
          simp [hn]
        · simp [hx]
      · simp only [hd, ↓reduceIte]
        by_cases hx : z = x
        · subst hx
          obtain ⟨v, hv⟩ : ∃ v, fwdD d z = some v := ⟨_, by simp [fwdD, hd]; rfl⟩
          simp [hv]
        · simp [hx]

/-- **The table answers as the index of first forward answers**, from an empty table. -/
theorem fwdD_fwdIndexD (qs : List (PermutationQuery KeccakState × KeccakState)) {d : Dict}
    (hd : Fresh d tagFwd) : fwdD (fwdIndexD qs d) = fwdF (fwdIndex qs) := by
  funext x
  rw [fwdF_fwdIndex, fwdD_fwdIndexD_or]
  simp [fwdD, hd _]

theorem keeps_fwdIndexD (qs : List (PermutationQuery KeccakState × KeccakState)) (d : Dict) :
    Keeps [tagFwd] d (fwdIndexD qs d) := by
  induction qs generalizing d with
  | nil => exact Keeps.refl _ _
  | cons q qs ih =>
    refine Keeps.trans ?_ (ih _)
    obtain ⟨q, y⟩ := q
    cases q with
    | inverse z => exact Keeps.refl _ _
    | forward z =>
      by_cases hd : d.get (tagKey tagFwd (packState z)) = 0
      · simp only [fwdStepD, hd, ↓reduceIte]
        exact Keeps.set (t := tagFwd) (by decide) List.mem_cons_self _ _ _
      · simp only [fwdStepD, hd, ↓reduceIte]
        exact Keeps.refl _ _

end

end LeanVM.Extraction.AgreementSet.Direct
