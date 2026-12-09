/-
  LeanVM.Protocol.EndToEnd.Complete.KeccakPhase

  The honest run of the Keccak phase of the verifier program: the check on the virtual claims
  passes, the shift sumcheck and the Keccak reduction, run by their honest provers on the honest
  stack's `q_keccak`, return the claims on no virtual column and true slices of `q_keccak`.
-/

module

public import LeanVM.Protocol.EndToEnd.Complete.KeccakVirt
public import LeanVM.Protocol.Keccak.ShiftComplete
public import LeanVM.Protocol.Keccak.Complete
import LeanVM.Protocol.Keccak.Phase

/-!
# Completeness of the Keccak phase

Step 6 of `verify_execution` (`keccakPhaseClaims`, `crates/verifier/src/lib.rs`): the virtual
claims leave the batch, the program checks them (`virtOk_honest`), runs the shift sumcheck
(`verifyShift`) on their values and the Keccak reduction (`verifyKeccak`) on the claims it returns,
whose point and slices go to ring switching.

On the honest stack the virtual claims at the point `z` are the shift sumcheck's claims
(`shiftClaims_honest`): a virtual column's claim is the extension over the steps of the stack's
words (`Front.virtHolds_iff`), the output words `outH` (twelve rounds from the committed middle
state), the previous row's, the input words `inH`. The shift sumcheck's honest prover
(`KeccakGkr.hShift`) returns true output and input claims (`KeccakGkr.follows_shift`), which are
with every step's committed middle state twelve rounds of its input (`regionValid_honest`) the
Keccak reduction's output and middle claims (`KeccakGkr.keccakPre_of_valid`), and its honest prover (`KeccakGkr.hKeccak`) returns true slices
(`KeccakGkr.follows_keccak`).

`follows_keccakPhase`: the honest prover (`hKeccakPhase`) follows `keccakPhaseClaims`, the claims
it returns are true claims on no virtual column, and its slices true slices of `q_keccak`.
-/

namespace LeanVM.Protocol.EndToEnd.Complete

open LeanVM.Prover (Script)

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Complete Finset

@[expose] public section

variable (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s))

/-! ## The honest stack's words -/

/-- The honest stack's output word `w` at step `x`: twelve rounds from its committed middle
state. -/
def outH (x w : ℕ) : K :=
  KeccakGkr.outWord (KeccakGkr.roundsFrom 12 12 (KeccakGkr.inState (s.τ 5) (qkH prog s q) 1 x)) w

/-- The honest stack's input word `v` at step `x`. -/
def inH (x v : ℕ) : K := KeccakGkr.inWord (s.τ 5) (qkH prog s q) x v

/-- **On a stack satisfying `M3Holds`, every step's committed middle state is twelve rounds of its
input.** -/
theorem regionValid_honest {input : PublicInput} (hq : M3Holds (inst prog s) input q) :
    KeccakGkr.RegionValid (s.τ 5) (qkH prog s q) := by
  have h := (aux_iff_regionValid prog s (fromI prog s q)).mp (by rw [toI_fromI]; exact hq.2.2.2.2)
  rwa [qkOf_fromI] at h

/-- The honest virtual claims' values: virtual column `j`'s extension over the steps. -/
theorem honestVirt_value (z : Vector E (s.τ 5)) {j : ℕ} (hj : j < 104) :
    ((honestVirt prog s q z).map (·.value)).getD j 0 =
      KeccakGkr.stepMle (s.τ 5) z.toList (virtCell prog s (fromI prog s q) j) := by
  have hget : ((honestVirt prog s q z).map (·.value)).getD j 0 =
      colEval prog s q (derivedCol ⟨j, hj⟩) z := by
    simp [honestVirt, List.getD_eq_getElem?_getD, hj]
    rfl
  rw [hget]
  have hw := (wireHolds_iff prog s (derivedCol ⟨j, hj⟩) z (colEval prog s q (derivedCol ⟨j, hj⟩) z)
    (fromI prog s q)).mpr (by rw [toI_fromI]; rfl)
  rw [refCol_derivedCol] at hw
  exact ((virtHolds_iff prog s (fromI prog s q) ⟨j, hj⟩ z.toList (by simp) _).mp hw).symm

theorem keccakInw_out : keccakInw - keccakOut = 65 := by decide +kernel

theorem keccakPrev_out : keccakPrev - keccakOut = 35 := by decide +kernel

/-- **The honest virtual claims are the shift sumcheck's claims** at their point. -/
theorem shiftClaims_honest (z : Vector E (s.τ 5)) :
    KeccakGkr.ShiftClaims (s.τ 5) (outH prog s q) (inH prog s q) z.toList
      ((List.range keccakOutputWords).map fun w ↦ ((honestVirt prog s q z).map (·.value)).getD w 0)
      ((List.range keccakInputWords).map fun v ↦
        ((honestVirt prog s q z).map (·.value)).getD (keccakInw - keccakOut + v) 0)
      ((List.range keccakPrevWords.length).map fun p ↦
        ((honestVirt prog s q z).map (·.value)).getD (keccakPrev - keccakOut + p) 0) := by
  have hq := qkOf_fromI prog s q
  have hm : ∀ {n : ℕ} (f : ℕ → E) {i : ℕ}, i < n → ((List.range n).map f).getD i 0 = f i :=
    fun f i hi ↦ by simp [List.getD_eq_getElem?_getD, hi]
  refine ⟨fun w hw ↦ ?_, fun v hv ↦ ?_, fun p hp ↦ ?_⟩
  · have hw' : w < 35 := hw
    rw [hm _ hw, honestVirt_value prog s q z (by omega)]
    congr 1
    funext x
    simp only [virtCell, hw', ↓reduceIte, outQ, hq, outH]
  · have hv' : v < 39 := hv
    rw [hm _ hv, keccakInw_out, honestVirt_value prog s q z (by omega)]
    congr 1
    funext x
    simp only [virtCell, show ¬ 65 + v < 35 by omega, show ¬ 65 + v < 64 by omega,
      show 65 + v ≠ 64 by omega, ↓reduceIte, hq, inH, Nat.add_sub_cancel_left]
  · have hp' : p < 29 := hp
    rw [hm _ hp, keccakPrev_out, honestVirt_value prog s q z (by omega)]
    congr 1
    funext x
    have hO : outQ prog s (fromI prog s q) = outH prog s q := by
      funext x w
      rw [outQ, hq]
      rfl
    simp only [virtCell, show ¬ 35 + p < 35 by omega, show 35 + p < 64 by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, hO]

/-! ## The phase -/

/-- **The honest prover of the Keccak phase**: nothing for the check, then the shift sumcheck's
honest prover on the honest stack's words at the virtual claims' point, then the Keccak
reduction's on its `q_keccak` at the claims the shift returns; it returns what the program
returns. -/
noncomputable def hKeccakPhase (claims : List Verifier.ColumnClaim) :
    Script (List Verifier.ColumnClaim × List E × List E) :=
  (Script.ret ()).bind fun _ ↦
    (KeccakGkr.hShift (s.τ 5) (outH prog s q) (inH prog s q)
        ((virtOf claims).headD default).point).bind fun r ↦
      (KeccakGkr.hKeccak (s.τ 5 - 4) (qkH prog s q) r.1 r.2.1 r.2.2).bind fun r' ↦
        Script.ret (claims.filter (fun c ↦ c.column ∉ keccakVirtualColumns), r'.1, r'.2)

/-- `keccakPhaseClaims`, step by step. -/
theorem keccakPhaseClaims_split (layout : Verifier.Layout) (claims : List Verifier.ColumnClaim) :
    keccakPhaseClaims layout claims = (do
      VerifierProgram.require ((virtOf claims).map (·.column) = keccakVirtualColumns ∧
        ∀ c ∈ virtOf claims, c.point = ((virtOf claims).headD default).point)
      let r ← verifyShift ((virtOf claims).headD default).point
        ((List.range keccakOutputWords).map fun w ↦ ((virtOf claims).map (·.value)).getD w 0)
        ((List.range keccakInputWords).map fun v ↦
          ((virtOf claims).map (·.value)).getD (keccakInw - keccakOut + v) 0)
        ((List.range keccakPrevWords.length).map fun p ↦
          ((virtOf claims).map (·.value)).getD (keccakPrev - keccakOut + p) 0)
      let r' ← verifyKeccak (layout.tableLogHeights.getD opKeccak 0) r.1 r.2.1 r.2.2
      return (claims.filter fun c ↦ c.column ∉ keccakVirtualColumns, r'.1, r'.2)) := by
  simp only [keccakPhaseClaims, virtOf, VerifierProgram.bind_eq]
  rfl

/-- **Completeness of the Keccak phase.** On a stack satisfying `M3Holds`, from true claims whose
virtual claims are the honest table claims, the honest prover follows `keccakPhaseClaims` at the
verifier's layout: the check passes, the claims returned are true and on no virtual column, and
the slices are true slices of the honest stack's `q_keccak`. -/
theorem follows_keccakPhase {input : PublicInput} (hq : M3Holds (inst prog s) input q)
    {claims : List Verifier.ColumnClaim} (htrue : TrueClaims prog s q claims)
    (z : Vector E (s.τ 5)) (hl : virtOf claims = honestVirt prog s q z) (cs : Commits) :
    Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧
        (∀ c ∈ b.1, TrueClaim prog s q c ∧ c.column ∉ keccakVirtualColumns) ∧
        KeccakGkr.slicesTrue (s.τ 5) (qkH prog s q) b.2.1 b.2.2 ∧ b.1.length ≤ claims.length)
      (hKeccakPhase prog s q claims) (keccakPhaseClaims (verifierLayout prog s) claims) cs := by
  have hP : s.τ 5 - 4 + 4 = s.τ 5 := by
    have := s.minSteps_le
    simp only [keccakMinStepsLog] at this
    omega
  have hok := virtOk_honest prog s q z
  rw [← hl] at hok
  have hpt : ((virtOf claims).headD default).point = z.toList := by
    rw [hl, honestVirt_point]
  rw [keccakPhaseClaims_split, Front.tableLogHeights_keccak]
  unfold hKeccakPhase
  refine Follows.bind (fun cs₁ _ _ h₁ ↦ ?_) _ _ _
    (Follows.ret_require (R := fun cs' _ _ ↦ cs' = cs) hok rfl)
  subst h₁
  rw [hpt, hl]
  refine Follows.bind (fun cs₂ r r' h₂ ↦ ?_) _ _ _
    (KeccakGkr.follows_shift (s.τ 5) (outH prog s q) (inH prog s q) (by simp) (by simp)
      (by simp) (by simp) (shiftClaims_honest prog s q z) cs₁)
  obtain ⟨rfl, rfl, hlen, ⟨words, hwords, hout⟩, hin⟩ := h₂
  have hi : r.1.length = s.τ 5 - 4 + 4 := by rw [hP]; exact hlen
  have hw : r.2.1.1.length = 1600 := by
    rw [hwords]; exact KeccakGkr.keccakOutputWeights_length words
  have hpre := KeccakGkr.keccakPre_of_valid (s.τ 5) (qkH prog s q) hwords hout
    (regionValid_honest prog s q hq)
  have ho : KeccakGkr.OutTrue (s.τ 5 - 4 + 4) (qkH prog s q) r.1 r.2.1 := by
    rw [hP]; exact hpre.1
  have hm : KeccakGkr.MidTrue (s.τ 5 - 4 + 4) (qkH prog s q) r.1 r.2.1.1 := by
    rw [hP]; exact hpre.2
  have hn : KeccakGkr.InTrue (s.τ 5 - 4 + 4) (qkH prog s q) r.1 r.2.2 := by
    rw [hP]
    exact hin
  have hv : verifyKeccak (s.τ 5) = verifyKeccak (s.τ 5 - 4 + 4) := by rw [hP]
  rw [hv]
  refine Follows.bind (fun cs₃ a b h₃ ↦ ?_) _ _ _
    (KeccakGkr.follows_keccak (s.τ 5 - 4) (qkH prog s q) hi hw ho hm hn cs₂)
  obtain ⟨rfl, rfl, hsl⟩ := h₃
  refine ⟨rfl, rfl, fun c hc ↦ ?_, by rw [hP] at hsl; exact hsl, List.length_filter_le _ _⟩
  obtain ⟨hmem, hnot⟩ := List.mem_filter.mp hc
  exact ⟨htrue c hmem, by simpa using hnot⟩

end
end LeanVM.Protocol.EndToEnd.Complete
