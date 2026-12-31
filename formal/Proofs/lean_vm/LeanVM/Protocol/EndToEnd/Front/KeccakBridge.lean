/-
  LeanVM.Protocol.EndToEnd.Front.KeccakBridge

  The table seam read as the public-input phase's doom, and the Keccak phase of the verifier
  program (`keccakPhaseClaims`) specified from the public-input phase's doom to the doom ring
  switching starts from, by the phase's specification (`KeccakGkr.keccakPhaseSpec`) on the
  instance's reading.
-/

module

public import LeanVM.Protocol.Verifier.Claims
public import LeanVM.Protocol.EndToEnd.Front.TablePhase
import LeanVM.Protocol.EndToEnd.Front.TableFidLeanIsaBus
public import LeanVM.Protocol.EndToEnd.Front.LayoutBridgeB
public import LeanVM.Protocol.EndToEnd.Front.KeccakLayout
public import LeanVM.Protocol.EndToEnd.Front.KeccakVirtual
public import LeanVM.Protocol.EndToEnd.Sound.Returns
public import LeanVM.Protocol.EndToEnd.Sound.Frame
public import LeanVM.Protocol.Keccak.Phase
import LeanVM.Protocol.LeanIsa.Read
import LeanVM.Protocol.Whir.Complete.Tables
import LeanVM.Protocol.EndToEnd.Front.LayoutArith
import LeanVM.Facts.LayoutNumbers

/-!
# The Keccak phase on doom

Step 6 of `verify_execution` (`keccakPhaseClaims`): the table's claims on the `KECCAK`
virtual columns (the output words, the input words), all at one point, leave the batch; seven
challenges batch them into a claim on the output and one on the input words at that point
(`keccakClaims`), and the Keccak reduction leaves a point and `64` bit-slice claims of `q_keccak`
for ring switching (`KeccakGkr.keccakPhaseSpec`, over any reading of the claims).

**The reading.** A candidate's claims are read by `WireHolds`: a virtual column's claim on the
instance's derived column, every other claim on the stack. `virtualReading` is the phase's
`VirtualReading` of it: a virtual claim is the extension of the candidate's cells over the steps
(`virtHolds_iff`, `Front/KeccakVirtual.lean`). The instance's Keccak predicate at the table
sumcheck's point `pt` (`M3Instance.auxAt`) is the phase's `midAgree` at `pt`'s low `τ_KECCAK`
coordinates (`auxAt_iff_midAgree`).

**The doom carried in.** After the table sumcheck and the public input, no candidate satisfies the
program's claims read on it and the Keccak predicate at the table sumcheck's point, the
virtual claims being at that point's low `τ_KECCAK` coordinates (`VirtAt`). `tablePost_pubPre`
reads the table seam so, and the phase's precondition `PhasePre` is that doom (`keccakPre_of`).
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa CompPoly CMlPolynomialEval
open LeanVM.Protocol.EndToEnd.Sound (RetOK RetOK.ret RetOK.bind RetOK.bind_true)
open LeanVM.Protocol.TableSumcheck (Data tableOut)
open Finset
open scoped NNReal ENNReal

@[expose] public section

/-! ## The reading -/

section Reading

variable (prog : LeanIsaProgram) (s : Sizes)

/-- **The phase's reading of the instance's claims.** -/
theorem virtualReading :
    KeccakGkr.VirtualReading (s.τ 5) (fun q c ↦ WireHolds prog s c q)
      (qkOf (verifierLayout prog s)) where
  out q pt v j hl hj hv := by
    have hj' : j < lit% keccakOutputWords := hj
    rw [KeccakGkr.vcol_lt]
    refine (virtHolds_iff prog s q ⟨j, by omega⟩ pt hl v).mpr ?_
    rw [← hv]
    unfold virtCell
    simp only [hj', ↓reduceIte]
    rfl
  inw q pt v' v hl hv hv' := by
    have hv21 : v < lit% keccakInputWords := by
      rw [show (lit% keccakInputWords : ℕ) = keccakInputWords by decide +kernel]; exact hv
    rw [KeccakGkr.vcol_lt]
    refine (virtHolds_iff prog s q ⟨lit% keccakOutputWords + v, by omega⟩ pt hl v').mpr ?_
    rw [← hv']
    unfold virtCell
    simp only [show ¬ lit% keccakOutputWords + v < lit% keccakOutputWords by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]

end Reading

/-! ## The table seam as the public input's doom -/

section TablePub

variable (prog : LeanIsaProgram) (s : Sizes)

/-- The program's claims hold claims on every virtual column at the low `τ_KECCAK`
coordinates of the point `pt`. -/
def VirtAt (claims : List Verifier.ColumnClaim) (pt : List E) : Prop :=
  ∀ j < lit% nVirtualCols,
    ∃ v, (⟨KeccakGkr.vcol j, pt.take (s.τ 5), v⟩ : Verifier.ColumnClaim) ∈ claims

/-- The `KECCAK` table is a sumcheck table. -/
theorem keccak_sumcheckTable : (leanIsaInstance prog s).SumcheckTable (opIdx 5) :=
  sumcheckTable_opIdx (fl := some (keccakRegion prog s)) prog s 5

/-- The table sumcheck's output holds a claim on every derived column at the point's low
`τ_KECCAK` coordinates. -/
theorem derived_mem_tableOut (st : SumcheckRound.Stmt (Data (leanIsaInstance prog s)) E
      (leanIsaInstance prog s).τmax)
    (v : Vector E (leanIsaInstance prog s).tableColumns) (k : Fin lit% nVirtualCols) :
    ∃ c ∈ (tableOut (leanIsaInstance prog s) st v).2.columns.toList,
      refCol c.col = lit% keccakOutAt + k.val ∧ c.point.toList = st.2.1.reverse.toList.take (s.τ 5) := by
  let j : (leanIsaInstance prog s).SumcheckTables := ⟨opIdx 5, keccak_sumcheckTable prog s⟩
  let i : Fin ((leanIsaInstance prog s).width j.1) := (derivedCol k).2
  let m := TableSumcheck.columnPos (leanIsaInstance prog s) ⟨j, i⟩
  have hk : (TableSumcheck.finalClaims (leanIsaInstance prog s) st.2.1.reverse v)[m] =
      TableSumcheck.finalClaim (leanIsaInstance prog s) st.2.1.reverse v m := by
    simp [TableSumcheck.finalClaims]
  refine ⟨(TableSumcheck.finalClaims (leanIsaInstance prog s) st.2.1.reverse v)[m], ?_, ?_, ?_⟩
  · simp only [tableOut, Vector.toList_append, List.mem_append]
    exact Or.inr (Vector.mem_toList_iff.mpr (Vector.getElem_mem _))
  · rw [hk, ← refCol_derivedCol k]
    simp only [TableSumcheck.finalClaim, m]
    rw [Equiv.symm_apply_apply]
    rfl
  · rw [hk]
    simp only [TableSumcheck.finalClaim, m, Equiv.symm_apply_apply, M3Instance.lowPoint,
      Vector.toList_cast, Vector.toList_take]
    rfl

/-- **The table seam on the wire is the public-input phase's doom**: at the verifier's layout,
if the table seam holds of no candidate at the protocol's output, then at the table sumcheck's
point `pt` no candidate of `C` satisfies the program's claims read on it (`WireHolds`), the public
lines and the Keccak predicate at `pt`, `C` being read off the same commitment; and the program's
claims hold claims on every virtual column at `pt`'s low `τ_KECCAK` coordinates. -/
theorem tablePost_pubPre (cands' : Word → Set (∀ i, TheOracle (leanIsaInstance prog s) i))
    (input' : PublicInput) (C : List Ev → Set (Column (verifierLayout prog s).stackLog))
    (hC : ∀ h q, q ∈ C h → ∀ W, firstWord h = some W → (fun _ ↦ toI prog s q) ∈ cands' W)
    (claims : List Verifier.ColumnClaim) (h : List Ev)
    (hpost : TablePost (leanIsaInstance prog s) cands' input' refCol claims h) :
    ∃ pt : Vector E (leanIsaInstance prog s).τmax, VirtAt s claims pt.toList ∧
      PubPre prog s (verifierLayout prog s) C (toI prog s) (WireHolds prog s) claims input' pt h := by
  obtain ⟨W, tout, hW, hR, hin, hcl, st, v, rfl⟩ := hpost
  refine ⟨st.2.1.reverse, fun j hj ↦ ?_, ?_⟩
  · obtain ⟨c, hc, hcol, hpt⟩ := derived_mem_tableOut prog s st v ⟨j, hj⟩
    refine ⟨c.value, ?_⟩
    have := hcl c hc
    rw [hcol, hpt] at this
    rwa [KeccakGkr.vcol_lt]
  · rintro q hq ⟨hcols, hpl, haux⟩
    refine hR _ (hC h q hq W hW) ⟨fun c hc ↦ ?_, by rw [hin]; exact hpl, haux⟩
    exact (wireHolds_iff prog s c.col c.point c.value q).mp (hcols _ (hcl c hc))

end TablePub

/-! ## The Keccak phase -/

section Phase

variable (prog : LeanIsaProgram) (s : Sizes) (C : List Ev → Set (Column (verifierLayout prog
    s).stackLog))

/-- **The Keccak phase's precondition**, the phase's `PhasePre` on the instance's reading. -/
abbrev KeccakPre (claims : List Verifier.ColumnClaim) (h : List Ev) : Prop :=
  KeccakGkr.PhasePre (s.τ 5) (C := C) (fun q c ↦ WireHolds prog s c q)
    (qkOf (verifierLayout prog s)) claims h

/-- **The Keccak phase's postcondition**, ring switching's precondition: the point has
`τ_KECCAK + 6` coordinates and there are 64 slices, and no candidate satisfies the claims left on
the stack and the slices of its `q_keccak`. -/
def KeccakOut (r : List Verifier.ColumnClaim × List E × List E) (h : List Ev) : Prop :=
  (r.2.1.length = s.τ 5 + 6 ∧ r.2.2.length = 64) ∧
    Doomed C (fun q ↦ ColumnClaimsHold (verifierLayout prog s) r.1 q ∧
      KeccakGkr.slicesTrue (s.τ 5) (qkOf (verifierLayout prog s) q) r.2.1 r.2.2) h

/-- **The instance's Keccak predicate at a point is the phase's `midAgree`** at the point's low
`τ_KECCAK` coordinates: every output word of the middle state's mismatch has a zero extension
there. -/
theorem auxAt_iff_midAgree (q : Column (verifierLayout prog s).stackLog) {pt : List E}
    (hpt : (leanIsaInstance prog s).τmax ≤ pt.length) :
    (leanIsaInstance prog s).auxAt pt (toI prog s q) ↔
      KeccakGkr.midAgree (s.τ 5) (qkOf (verifierLayout prog s) q) (pt.take (s.τ 5)) := by
  have hτ : s.τ 5 ≤ (leanIsaInstance prog s).τmax :=
    (leanIsaInstance prog s).τ_le_τmax ⟨opIdx 5, keccak_sumcheckTable prog s⟩
  have hm : min (keccakRegion prog s).logSteps (leanIsaInstance prog s).τmax = s.τ 5 :=
    min_eq_left hτ
  have hlen : (pt.take (s.τ 5)).length = (keccakRegion prog s).logSteps := by
    simp only [List.length_take]; exact min_eq_left (by omega)
  have key : ∀ w : Fin keccakOutputWords,
      KeccakZero.ZeroOnHi ((keccakRegion prog s).delta ((leanIsaInstance prog s).keccakColumn
        (keccakRegion prog s) (toI prog s q)) w) (pt.take (s.τ 5)) (keccakRegion prog s).logSteps ↔
      KeccakGkr.stepMle (s.τ 5) (pt.take (s.τ 5)) (fun x ↦ KeccakGkr.outWord (KeccakGkr.roundsFrom 0 12
          (KeccakGkr.inState (s.τ 5) (qkOf (verifierLayout prog s) q) 0 x)) w) =
        KeccakGkr.stepMle (s.τ 5) (pt.take (s.τ 5)) (fun x ↦ KeccakGkr.outWord
          (KeccakGkr.inState (s.τ 5) (qkOf (verifierLayout prog s) q) 1 x) w) := fun w ↦ by
    rw [KeccakZero.zeroOnHi_full _ hlen]
    refine (Eq.congr_left ?_).trans sub_eq_zero
    unfold KeccakGkr.stepMle
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [zeroEqAt_eq, delta_eq prog s q w (Finset.mem_range.1 hx), mul_sub]
  unfold M3Instance.auxAt
  show (∀ r ∈ some (keccakRegion prog s), r.HoldsOn ((leanIsaInstance prog s).keccakColumn r
    (toI prog s q)) (pt.take (min r.logSteps (leanIsaInstance prog s).τmax))) ↔ _
  simp only [Option.mem_def, Option.some.injEq, forall_eq', hm, KeccakRegion.HoldsOn]
  exact ⟨fun h w hw ↦ (key ⟨w, hw⟩).mp (h ⟨w, hw⟩), fun h w ↦ (key w).mpr (h w.val w.isLt)⟩

/-- **The doom the public input leaves is the phase's precondition**: no candidate satisfies the
claims with the instance's Keccak predicate at the point, the virtual claims at the point's low
coordinates. -/
theorem keccakPre_of {claims : List Verifier.ColumnClaim} {pt : List E}
    (hpt : (leanIsaInstance prog s).τmax ≤ pt.length) (hv : VirtAt s claims pt) {h : List Ev}
    (hd : Doomed C (fun q ↦ ClaimsHoldBy (WireHolds prog s) claims q ∧
      (leanIsaInstance prog s).auxAt pt (toI prog s q)) h) :
    KeccakPre prog s C claims h := by
  have hτ : s.τ 5 ≤ (leanIsaInstance prog s).τmax :=
    (leanIsaInstance prog s).τ_le_τmax ⟨opIdx 5, keccak_sumcheckTable prog s⟩
  refine ⟨pt.take (s.τ 5), by simp; omega, hv, fun q hq ⟨hcl, hk⟩ ↦ hd q hq ⟨hcl, ?_⟩⟩
  exact (auxAt_iff_midAgree prog s q hpt).mpr hk

/-- The Keccak phase returns the claims it receives off the virtual columns. -/
theorem retOK_keccakPhase_filter (layout : Verifier.Layout) (claims : List Verifier.ColumnClaim) :
    RetOK (fun r : List Verifier.ColumnClaim × List E × List E ↦
      r.1 = claims.filter fun c ↦ c.column ∉ keccakVirtualColumns)
      (keccakPhaseClaims layout claims) := by
  rw [KeccakGkr.keccakPhaseClaims_split]
  exact RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.ret rfl

/-- The Keccak phase returns no more claims than it receives. -/
theorem retOK_keccakPhase (layout : Verifier.Layout) (claims : List Verifier.ColumnClaim) :
    RetOK (fun r : List Verifier.ColumnClaim × List E × List E ↦
      r.1.length ≤ claims.length) (keccakPhaseClaims layout claims) :=
  (retOK_keccakPhase_filter layout claims).mono fun _ hr ↦ hr ▸ List.length_filter_le _ _

/-- The Keccak phase's returned claims are off the virtual columns. -/
theorem retOK_keccakPhase_columns (layout : Verifier.Layout) (claims : List Verifier.ColumnClaim) :
    RetOK (fun r : List Verifier.ColumnClaim × List E × List E ↦
      ∀ c ∈ r.1, c.column ∉ keccakVirtualColumns) (keccakPhaseClaims layout claims) :=
  (retOK_keccakPhase_filter layout claims).mono fun r hr c hc ↦ by
    rw [hr] at hc
    simpa using (List.mem_filter.1 hc).2

open Classical in
/-- **The Keccak phase's specification** on the instance's reading: from `KeccakPre` to
`KeccakOut`, by `KeccakGkr.keccakPhaseSpec` (lead `L₀·102/|E|`: the batch's challenge,
`L₀·101/|E|`, and the segment challenge; the evaluation points `L₀·92/|E|` (`h92`), every other
group at most `L₀·3/|E|`). -/
noncomputable def keccakPhaseSpec (hst : Stable C) {L₀ : ℕ} (hcard : ∀ h, (C h).ncard ≤ L₀)
    {εmax T : ℝ≥0∞} (hT : T ≤ εmax)
    (h92 : (L₀ : ℝ≥0∞) * KeccakGkr.errE 92 ≤ εmax)
    (h3 : (L₀ : ℝ≥0∞) * KeccakGkr.errE 3 ≤ εmax)
    (h2 : (L₀ : ℝ≥0∞) * KeccakGkr.errE 2 + (L₀ : ℝ≥0∞) * KeccakGkr.errE 2 ≤ εmax)
    (claims : List Verifier.ColumnClaim) :
    Spec (keccakPhaseClaims (verifierLayout prog s) claims) (KeccakPre prog s C claims)
      (KeccakOut prog s C) εmax ((L₀ : ℝ≥0∞) * KeccakGkr.errE 102) T :=
  haveI := finite_column (verifierLayout prog s).stackLog
  have hP : s.τ 5 - 4 + 4 = s.τ 5 := by
    have := s.minSteps_le
    simp only [keccakMinStepsLog] at this
    omega
  have hτ : (verifierLayout prog s).tableLogHeights.getD opKeccak 0 = s.τ 5 - 4 + 4 := by
    rw [tableLogHeights_keccak, hP]
  have hW : KeccakGkr.VirtualReading (s.τ 5 - 4 + 4) (fun q c ↦ WireHolds prog s c q)
      (qkOf (verifierLayout prog s)) := by
    rw [hP]; exact virtualReading prog s
  (Sound.Spec.retInv ((KeccakGkr.keccakPhaseSpec hst hcard (fun q c ↦ WireHolds prog s c q)
      (qkOf (verifierLayout prog s)) (s.τ 5 - 4) hW (verifierLayout prog s) hτ hT h92 h3 h2
      claims).mono (Pre' := KeccakPre prog s C claims) (fun _ hp ↦ by rw [hP]; exact hp)
      (fun _ _ hq ↦ hq) le_rfl le_rfl le_rfl)
    (fun r ↦ ∀ c ∈ r.1, c.column ∉ keccakVirtualColumns)
    (retOK_keccakPhase_columns _ claims)).mono (fun _ hp ↦ hp)
    (fun r _ ⟨⟨⟨hpl, hsl⟩, hD⟩, hcol⟩ ↦ by
      rw [hP] at hpl
      refine ⟨⟨hpl, hsl⟩, fun q hq ⟨hcl, hsq⟩ ↦ hD q hq ⟨fun c hc ↦ ?_, by rw [hP]; exact hsq⟩⟩
      exact (wireHolds_of_not_mem prog s (hcol c hc) q).mpr (hcl c hc))
    le_rfl le_rfl le_rfl

end Phase

end
end LeanVM.Protocol.EndToEnd.Front
