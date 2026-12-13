/-
  Zkvm.EndToEnd.Complete.KeccakPhase

  The honest run of the Keccak phase of the verifier program: the check on the virtual claims
  passes, the batch of the table's claims and the Keccak reduction, run by their honest provers on
  the honest stack's `q_keccak`, return the claims on no virtual column and true slices of
  `q_keccak`.
-/

module

public import Zkvm.EndToEnd.Complete.KeccakVirt
public import Zkvm.Piop.Keccak.Complete
public import Zkvm.FiatShamir.RunWithHash
public import Zkvm.Piop.Keccak.Phase

/-!
# Completeness of the Keccak phase

Step 6 of `verify_execution` (`keccakPhaseClaims`, `crates/verifier/src/lib.rs`): the virtual
claims leave the batch, the program checks them (`virtOk_honest`), batches their values at their
point (`keccakClaims`) and runs the Keccak reduction (`verifyKeccak`) there, whose point and slices
go to ring switching.

On the honest stack the virtual claims at the point `z` are the stack's output and input words'
extensions there (`claimsTrue_honest`): a virtual column's claim is the extension over the steps of
the stack's words (`Front.virtHolds_iff`), the output words `outH` (twelve rounds from the
committed middle state), the input words `inH`. The batch's honest prover (`hClaims`, its
challenges only) returns the reduction's output, middle and input claims (`follows_keccakClaims`),
the middle claim from every step's committed middle state being twelve rounds of its input
(`regionValid_honest`), and the reduction's honest prover (`KeccakGkr.hKeccak`) returns true
slices (`KeccakGkr.follows_keccak`).

`follows_keccakPhase`: the honest prover (`hKeccakPhase`) follows `keccakPhaseClaims`, the claims
it returns are true claims on no virtual column, and its slices true slices of `q_keccak`.
-/

open Iop Snark

namespace LeanVM.Protocol.EndToEnd.Complete

open Common

open Iop.Prover (Script)

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open Iop.Prover (Commits Follows)
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

/-! ## The batch of the table's claims -/

section Batch

open KeccakGkr

variable (n : ℕ)

/-- **The honest batch of the table's claims**: its challenges, then what the verifier
returns. -/
noncomputable def hClaims (out input : List E) : Script ((List E × E) × (List E × E)) :=
  Script.sampleN keccakWordBits >>= fun a ↦
    Script.ret ((keccakOutputWeights (outWeights a), dot (outWeights a) out),
      (inWeights a, dot (inWeights a) input))

/-- The reduction's precondition at `tau`, of the batch's two claims. -/
def ClaimsTrueAt (col : ℕ → K) (tau : List E) (r : (List E × E) × (List E × E)) : Prop :=
  r.1.1.length = 1600 ∧ OutTrue n col tau r.1 ∧ MidTrue n col tau r.1.1 ∧ InTrue n col tau r.2

/-- **The batch's claims are true**: on true output and input words' claims at `tau` and a column
whose committed middle state is twelve rounds of its input, the claims the batch returns at the
challenges `a` are the reduction's precondition. -/
theorem claimsTrueAt_of (col : ℕ → K) {tau out input a : List E}
    (hout : out.length = keccakOutputWords) (hin : input.length = keccakInputWords)
    (ho : outClaimsTrueMid n col tau out) (hi : inClaimsTrue n col tau input)
    (hreg : RegionValid n col) (ha : a.length = keccakWordBits) :
    ClaimsTrueAt n col tau ((keccakOutputWeights (outWeights a), dot (outWeights a) out),
      (inWeights a, dot (inWeights a) input)) := by
  obtain ⟨-, -, c3, c4⟩ := claims_consts
  dsimp only [ClaimsTrueAt]
  refine ⟨keccakOutputWeights_length (outWeights a), ?_, ?_, ?_⟩
  · unfold OutTrue
    dsimp only
    rw [wSum_outputWeights, dot_window ha (by omega) hout]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [getD_window ha (by omega) (Finset.mem_range.1 hw), ← ho w (Finset.mem_range.1 hw)]
    rfl
  · unfold MidTrue wSum
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hreg x (Finset.mem_range.1 hx)]
    rfl
  · unfold InTrue InComb
    dsimp only
    rw [dot_window ha (by omega) hin]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [getD_window ha (by omega) (Finset.mem_range.1 hv), ← hi v (Finset.mem_range.1 hv)]

/-- **Completeness of the batch**: on true output and input words' claims at `tau` and a column
whose committed middle state is twelve rounds of its input, the honest prover follows
`keccakClaims`, and the claims it returns are the reduction's precondition at `tau`. -/
theorem follows_keccakClaims (col : ℕ → K) {tau out input : List E}
    (hout : out.length = keccakOutputWords) (hin : input.length = keccakInputWords)
    (ho : outClaimsTrueMid n col tau out) (hi : inClaimsTrue n col tau input)
    (hreg : RegionValid n col) (cs : Commits) :
    Follows (fun cs' x r ↦ cs' = cs ∧ x = r ∧ ClaimsTrueAt n col tau r)
      (hClaims out input) (keccakClaims out input) cs := by
  rw [keccakClaims_eq]
  unfold hClaims
  refine Follows.bind_of (Follows.sampleN_sampleN cs keccakWordBits) fun cs₁ a a' h₁ ↦ ?_
  obtain ⟨rfl, rfl, ha⟩ := h₁
  exact ⟨rfl, rfl, claimsTrueAt_of n col hout hin ho hi hreg ha⟩

end Batch

variable (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s))

/-! ## The honest stack's words -/

/-- **On a stack satisfying `Holds`, every step's committed middle state is twelve rounds of its
input.** -/
theorem regionValid_honest {input : PublicInput} (hq : (inst prog s).toOracle.Holds input q) :
    KeccakGkr.RegionValid (s.τ 5) (qkH prog s q) := by
  have h := (aux_iff_regionValid prog s (fromI prog s q)).mp (by rw [toI_fromI]; exact hq.2.2.2.2)
  rwa [qkOf_fromI] at h

/-- The honest virtual claims' values: virtual column `j`'s extension over the steps. -/
theorem honestVirt_value (z : Vector E (s.τ 5)) {j : ℕ} (hj : j < 56) :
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

/-- The honest claims are all on virtual columns. -/
theorem virtOf_honestVirt (z : Vector E (s.τ 5)) :
    KeccakGkr.virtOf (honestVirt prog s q z) = honestVirt prog s q z :=
  List.filter_eq_self.mpr fun c hc ↦ by
    rw [decide_eq_true_eq, ← honestVirt_columns prog s q z]
    exact List.mem_map_of_mem hc

/-- **The honest virtual claims are true claims on the output and input words** at their
point. -/

theorem claimsTrue_honest (z : Vector E (s.τ 5)) :
    KeccakGkr.outClaimsTrueMid (s.τ 5) (qkH prog s q) z.toList
        (KeccakGkr.outOf (honestVirt prog s q z)) ∧
      KeccakGkr.inClaimsTrue (s.τ 5) (qkH prog s q) z.toList
        (KeccakGkr.inOf (honestVirt prog s q z)) := by
  have hq := qkOf_fromI prog s q
  have hv := virtOf_honestVirt prog s q z
  have hm : ∀ {n : ℕ} (f : ℕ → E) {i : ℕ}, i < n → ((List.range n).map f).getD i 0 = f i :=
    fun f i hi ↦ by simp [List.getD_eq_getElem?_getD, hi]
  refine ⟨fun w hw ↦ ?_, fun v hv' ↦ ?_⟩
  · have hw' : w < 35 := hw
    rw [KeccakGkr.outOf, hm _ hw, hv, honestVirt_value prog s q z (by omega)]
    refine congrArg (KeccakGkr.stepMle (s.τ 5) z.toList) (funext fun x ↦ ?_)
    simp only [virtCell, hw', ↓reduceIte, outQ, hq]
  · have hv21 : v < 21 := hv'
    rw [KeccakGkr.inOf, hm _ hv', hv, KeccakGkr.keccakInw_sub,
      honestVirt_value prog s q z (by omega)]
    refine congrArg (KeccakGkr.stepMle (s.τ 5) z.toList) (funext fun x ↦ ?_)
    simp only [virtCell, show ¬ 35 + v < 35 by omega, ↓reduceIte, hq, Nat.add_sub_cancel_left]

/-! ## The phase -/

/-- **The honest prover of the Keccak phase**: nothing for the check, then the batch's honest
prover on the virtual claims' values, then the Keccak reduction's on the honest stack's
`q_keccak` at the virtual claims' point; it returns what the program returns. -/
noncomputable def hKeccakPhase (claims : List Verifier.ColumnClaim) :
    Script (List Verifier.ColumnClaim × List E × List E) :=
  (Script.ret ()).bind fun _ ↦
    (hClaims (KeccakGkr.outOf claims) (KeccakGkr.inOf claims)).bind fun r ↦
      (KeccakGkr.hKeccak (s.τ 5 - 4) (qkH prog s q) ((virtOf claims).headD default).point r.1
          r.2).bind fun r' ↦
        Script.ret (claims.filter (fun c ↦ c.column ∉ keccakVirtualColumns), r'.1, r'.2)

/-- **Completeness of the Keccak phase.** On a stack satisfying `Holds`, from true claims whose
output lanes are the honest table lanes, the honest prover follows `keccakPhase` at the verifier's
layout: the check passes, the claims returned are true and on no output lane, and the slices are
the true slices of the honest stack's `q_keccak`. -/
theorem follows_keccakPhase {input : PublicInput} (hq : (inst prog s).toOracle.Holds input q)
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
  have hk : KeccakGkr.virtOf claims = virtOf claims := rfl
  rw [KeccakGkr.keccakPhaseClaims_split, Front.tableLogHeights_keccak]
  unfold hKeccakPhase
  refine Follows.bind (fun cs₁ _ _ h₁ ↦ ?_) _ _ _
    (Follows.ret_require (R := fun cs' _ _ ↦ cs' = cs) hok rfl)
  subst h₁
  obtain ⟨hco, hci⟩ := claimsTrue_honest prog s q z
  have hvv : KeccakGkr.outOf claims = KeccakGkr.outOf (honestVirt prog s q z) ∧
      KeccakGkr.inOf claims = KeccakGkr.inOf (honestVirt prog s q z) := by
    have e : KeccakGkr.virtOf claims = KeccakGkr.virtOf (honestVirt prog s q z) :=
      hk.trans (hl.trans (virtOf_honestVirt prog s q z).symm)
    unfold KeccakGkr.outOf KeccakGkr.inOf
    rw [e]
    exact ⟨rfl, rfl⟩
  rw [hvv.1, hvv.2]
  refine Follows.bind (fun cs₂ r r' h₂ ↦ ?_) _ _ _
    (follows_keccakClaims (s.τ 5) (qkH prog s q) (by simp) (by simp) hco hci
      (regionValid_honest prog s q hq) cs₁)
  obtain ⟨rfl, rfl, hw, ho, hm, hn⟩ := h₂
  rw [hk, hpt]
  have hi : z.toList.length = s.τ 5 - 4 + 4 := by rw [hP]; simp
  have hv : verifyKeccak (s.τ 5) = verifyKeccak (s.τ 5 - 4 + 4) := by rw [hP]
  rw [hv]
  have ho' : KeccakGkr.OutTrue (s.τ 5 - 4 + 4) (qkH prog s q) z.toList r.1 := by rw [hP]; exact ho
  have hm' : KeccakGkr.MidTrue (s.τ 5 - 4 + 4) (qkH prog s q) z.toList r.1.1 := by rw [hP]; exact hm
  have hn' : KeccakGkr.InTrue (s.τ 5 - 4 + 4) (qkH prog s q) z.toList r.2 := by rw [hP]; exact hn
  refine Follows.bind (fun cs₃ a b h₃ ↦ ?_) _ _ _
    (KeccakGkr.follows_keccak (s.τ 5 - 4) (qkH prog s q) hi hw ho' hm' hn' cs₂)
  obtain ⟨rfl, rfl, hsl⟩ := h₃
  refine ⟨rfl, rfl, fun c hc ↦ ?_, by rw [hP] at hsl; exact hsl, List.length_filter_le _ _⟩
  obtain ⟨hmem, hnot⟩ := List.mem_filter.mp hc
  exact ⟨htrue c hmem, by simpa using hnot⟩

end
end LeanVM.Protocol.EndToEnd.Complete
