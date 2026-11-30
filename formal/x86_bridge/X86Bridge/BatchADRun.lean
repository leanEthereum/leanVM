module

public import X86Bridge.BatchADTables
public import X86.Pilot.ADCallees

/-!
# `aggregate_deferred_claims`: the x86 contract's model is `formal/`'s `aggregateDeferredClaims`

`ADDefs.Post` states the binary's result as `ADModel.run gS I n` at the least passing batching nonce `n`, `I` the
input read at the entry. `InAt I table children sums` says that input holds `formal/`'s arguments: the children's
public inputs and claims (`ChildrenAt`), the count's element `g^npi`, the label's Keccak-256 lanes, the table's words,
the claims' sums, and the shapes the contract's precondition fixes. Then (`aggregateDeferredClaims_eq`)
`FvEntry.Batch.aggregateDeferredClaims table children sums` returns the hints `⟨nonce, messages, value⟩` and the claim
`⟨challenges, value⟩` of the model's run: the pushed messages, read as `E`, are the nonce and then each round's two
words, the challenges and the value the model's.
-/

@[expose] public section

namespace X86Bridge.BatchAD

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.FvEntry.Batch (aggregateDeferredClaims block blockVars sample bytecodeRows)
open LeanVM.Node (ChildClaims DeferredBytecodeClaim batchingLabel)
open X86.Model (V)
open X86.Pilot.ADModel (In run f1 IsNonce lamBits grindS lowW rowsV weights roundsM eqT)

/-- `G_SPILL`'s value (`ADCallees.gS`). -/
local notation "gS" => X86Bridge.Field.gSpill

theorem gS_eq : X86.Pilot.ADCallees.gS = X86Bridge.Field.gSpill := rfl

/-! ## Arrays of registers -/

/-- The registers as an array of `E`. -/
abbrev arrE (L : List V) : Array E := (L.map vE).toArray

theorem arrE_rel (L : List V) : ARel (arrE L) L := rfl

theorem ARel.eq {a : Array E} {L : List V} (h : ARel a L) : a = arrE L := by
  apply Array.toList_inj.mp
  rw [h]

/-- The low weights as an array. -/
theorem lowWeights_eq {I : In} (lam : V) (hlen : I.sums.length = 1024 * I.nc)
    (hpt : ∀ i < I.nc, 10 ≤ (I.pt i).length) (g : Array E → DeferredBytecodeClaim × E → Array E)
    (hg : ∀ a p, g a p = a ++ ((eqKernel (p.1.bytecodePoint.take blockVars)).map (p.2 * ·)).toArray) :
    (((List.range I.nc).map (claimOf I)).zip
      (powers (vE lam) ((List.range I.nc).map (claimOf I)).length)).foldl g #[] = arrE (lowW gS I lam) :=
  (lowWeights_rel lam hlen hpt g hg).eq

/-- The rows as an array. -/
theorem rows_eq {I : In} {table : Array K} (hs : table.size = I.nW)
    (htw : ∀ j < I.nW, table.getD j 0 = BF64.ofBitVec (I.tw j)) (L : List V)
    (F : Nat → E) (hF : ∀ r, F r = if 3 * (I.nW / 2 ^ 14) ≤ r ∧ r < 16 * (I.nW / 2 ^ 14) then
      (Array.range block).foldl (fun acc low => acc + ofK (table.getD (r * block + low) 0) * (arrE L).getD low 0) 0
      else 0) :
    (Array.range (I.nW / block)).map F = arrE (rowsV I L) := by
  have h := rows_rel hs htw (arrE_rel L) F fun r => by rw [hs]; exact hF r
  rw [hs] at h
  exact h.eq

/-- The weights as an array. -/
theorem weights_eq {I : In} {vars : Nat} (hpow : I.nW = 2 ^ vars) (hv : 10 ≤ vars)
    (hpt : ∀ i < I.nc, (I.pt i).length = vars) (LW : List V) (hlen : LW.length = I.nc)
    (g : Array E → DeferredBytecodeClaim × E → Array E)
    (hg : ∀ a p, g a p = (a.zip (eqKernel (p.1.bytecodePoint.drop blockVars)).toArray).map fun q => q.1 + p.2 * q.2) :
    (((List.range I.nc).map (claimOf I)).zip (arrE LW).toList).foldl g (Array.replicate (I.nW / block) 0) =
      arrE (weights gS I LW) :=
  (weights_rel hpow hv hpt (arrE_rel LW) hlen g hg).eq

/-! ## The batching -/

/-- The model's low rounds. -/
def rlOf (g : V) (I : In) (n : Nat) : List V × List V × X86.Pilot.SampleVecModel.Fs × List V × List V :=
  roundsM g 10 (grindS (f1 I) n).1 I.sums (lowW g I (grindS (f1 I) n).2)

/-- The model's high rounds. -/
def rhOf (g : V) (I : In) (n : Nat) : List V × List V × X86.Pilot.SampleVecModel.Fs × List V × List V :=
  roundsM g (Nat.log2 I.nW - 10) (rlOf g I n).2.2.1 (rowsV I (eqT g (rlOf g I n).2.1))
    (weights g I (rlOf g I n).2.2.2.2)

theorem run_eq (g : V) (I : In) (n : Nat) : run g I n =
    ⟨X86.Pilot.ADModel.ofW (BitVec.ofNat 64 n) :: (rlOf g I n).1 ++ (rhOf g I n).1,
      (rlOf g I n).2.1 ++ (rhOf g I n).2.1, (rhOf g I n).2.2.2.1.getD 0 0⟩ := rfl

/-- **The x86 input holds `formal/`'s arguments**: the children (`ChildrenAt`), two claims each; the count's element
`g^npi`; the label's lanes; the table's words; the claims' sums, `1024` each; a table of `2^vars` words, `10 ≤ vars`,
and every point of `vars` coordinates. -/
structure InAt (I : In) (table : Array K) (children : List ChildClaims) (sums : List (Array E)) : Prop where
  children : ChildrenAt I children
  nc : I.nc = 2 * I.npi
  cnt : vE I.cnt = gpow I.npi
  label : ∀ j < 4, I.h j = (X86.Model.Keccak.lane (X86.Pilot.HasherModel.keccak256L batchingLabel) j).toBitVec
  size : table.size = I.nW
  table : ∀ j < I.nW, table.getD j 0 = BF64.ofBitVec (I.tw j)
  sums : ARel (sums.foldl (· ++ ·) #[]) I.sums
  sumsLen : I.sums.length = 1024 * I.nc
  pow2 : I.nW = 2 ^ Nat.log2 I.nW
  v10 : 10 ≤ Nat.log2 I.nW
  ptLen : ∀ i < I.nc, (I.pt i).length = Nat.log2 I.nW

/-- **`aggregate_deferred_claims`' model is `formal/`'s `aggregateDeferredClaims`**: at the least passing nonce `n`
(below `u64::MAX`), `formal/` returns the hints with the nonce, some messages and the model's value, and the claim of
the model's challenges and value; the model's pushed messages, as `E`, are the nonce and then each message's two
words. -/
theorem aggregateDeferredClaims_eq {I : In} {table : Array K} {children : List ChildClaims}
    {sums : List (Array E)} (hI : InAt I table children sums) {n : Nat} (hN : IsNonce (f1 I) lamBits n)
    (hn : n + 1 < 2 ^ 64) :
    ∃ msgs : List (E × E),
      aggregateDeferredClaims table children sums =
        some (⟨LeanVM.Prover.nonceOf n, msgs, vE (run X86.Pilot.ADCallees.gS I n).value⟩,
          ⟨(run X86.Pilot.ADCallees.gS I n).chs.map vE, vE (run X86.Pilot.ADCallees.gS I n).value⟩) ∧
      (run X86.Pilot.ADCallees.gS I n).msgs.map vE = LeanVM.Prover.nonceOf n :: msgs.flatMap fun g => [g.1, g.2] := by
  obtain ⟨hc, h2, hcnt, hh, hs, htw, hsu, hsl, hpow, hv, hpt⟩ := hI
  rw [gS_eq]
  -- The transcript up to the challenge.
  have hf0 := obsAll_rel (X86.Pilot.ADModel.cells I) (fsNew_label I.h hh)
    (show (LeanVM.FvEntry.Batch.fromLabel batchingLabel).pending.length ≤ 4 from Nat.zero_le _)
  rw [cells_eq hc hcnt] at hf0
  change X86Bridge.Hash.FsRel (f1 I) _ ∧ _ at hf0
  obtain ⟨sp1, hgr, hf1, hl1, hlam⟩ := grind_lam hf0.1 hf0.2 hN hn
  -- The low rounds.
  have hpt10 : ∀ i < I.nc, 10 ≤ (I.pt i).length := fun i hi => by rw [hpt i hi]; exact hv
  have hr1 : RRel (roundsM gS 10 (grindS (f1 I) n).1 I.sums (lowW gS I (grindS (f1 I) n).2))
      (roundsF blockVars (sample sp1).2 (arrE I.sums) (arrE (lowW gS I (grindS (f1 I) n).2))) :=
    rounds_rel 10 hf1 hl1 (arrE_rel _) (arrE_rel _)
  have hlw : (roundsM gS 10 (grindS (f1 I) n).1 I.sums (lowW gS I (grindS (f1 I) n).2)).2.2.2.2.length = I.nc := by
    rw [roundsM_m_length]
    unfold lowW
    rw [List.length_map, List.length_range, hsl]
    simp
  -- The high rounds.
  have hr2 : RRel (rhOf gS I n) (roundsF (Nat.log2 I.nW - blockVars)
      (roundsF blockVars (sample sp1).2 (arrE I.sums) (arrE (lowW gS I (grindS (f1 I) n).2))).2.2.1
      (arrE (rowsV I (eqT gS (rlOf gS I n).2.1))) (arrE (weights gS I (rlOf gS I n).2.2.2.2))) :=
    rounds_rel _ hr1.fs hr1.pend (arrE_rel _) (arrE_rel _)
  -- `formal/`'s run, piece by piece.
  unfold aggregateDeferredClaims
  simp only [hgr, sumcheckRounds_eq, Option.bind_eq_bind, Option.bind_some, bytecodeRows_eq,
    batchedClaims_eq hc h2, ← hlam, hsu.eq, hs]
  rw [lowWeights_eq _ hsl hpt10 _ ?hg1, ← hr1.chs, hr1.m.eq, ← eqT_map, rows_eq hs htw _ _ ?hF,
    weights_eq hpow hv hpt _ hlw _ ?hg2]
  case hg1 => exact fun _ _ => rfl
  case hF => exact fun _ => rfl
  case hg2 => exact fun _ _ => rfl
  rw [show roundsM gS 10 (grindS (f1 I) n).1 I.sums (lowW gS I (grindS (f1 I) n).2) = rlOf gS I n from rfl] at hr1 ⊢
  generalize roundsF blockVars (sample sp1).2 (arrE I.sums) (arrE (lowW gS I (grindS (f1 I) n).2)) = R1 at hr1 hr2 ⊢
  generalize roundsF (I.nW.log2 - blockVars) R1.2.2.1 (arrE (rowsV I (eqT gS (rlOf gS I n).2.1)))
    (arrE (weights gS I (rlOf gS I n).2.2.2.2)) = R2 at hr2 ⊢
  rw [run_eq]
  refine ⟨R1.1 ++ R2.1, ?_, ?_⟩
  · rw [hr2.u.getD, List.map_append, hr2.chs]
    rfl
  · rw [List.map_append, List.map_cons, hr1.msgs, hr2.msgs, vE_ofW, ← nonceOf_eq, List.flatMap_append,
      List.cons_append]

end X86Bridge.BatchAD

end
