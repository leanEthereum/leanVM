/-
  Zkvm.EndToEnd.Sound.FrontSpec

  The front phases' specification at the leanISA instance: the bus's depth and the table
  sumcheck's sizes, the errors at one candidate, and the public input and the Keccak phase
  composed from the table seam to ring switching's precondition.
-/

module

public import Zkvm.EndToEnd.Complete.BusLayout
import Zkvm.EndToEnd.Front.LayoutStack
public import Zkvm.EndToEnd.Sound.Assemble
public import Zkvm.EndToEnd.Front.TableFidLeanIsa
public import Zkvm.EndToEnd.Front.KeccakBridge
public import Zkvm.EndToEnd.Front.PubPhase
public import Zkvm.EndToEnd.Complete.Public
import Zkvm.Verifier.Claims
import Zkvm.EndToEnd.Sound.Runs
import Pcs.Whir.Params.Opening
public import Zkvm.EndToEnd.Front.LayoutSizes
import Pcs.Whir.Complete.Opening
public import Zkvm.Verifier.Cost
public import Zkvm.FiatShamir.WithHash
import Zkvm.Extraction.Defs
import Snark.Sponge.Prover
import Zkvm.EndToEnd.Complete.Flushes
import Zkvm.EndToEnd.Complete.KeccakVirt

-- LeanVM/Protocol/EndToEnd/Sound/BusDepth.lean
open Iop Pcs Snark
open Pcs.Whir.Sound (discount_le div_card_lt_one)

section

/-!
# The bus depth and the table sumcheck's sizes of the leanISA instance

The bus and table phases' specification (`Snark.M3.Generic.busTableSpec`) is stated over an abstract
instance and a verifier layout, and asks size facts of them. For the leanISA instance
`leanIsaInstance prog s`, at every size:

* `pushLeaves_leanIsa`: the push side's leaves are the three seeds' (state, memory and bytecode,
  of log-heights `0`, `log_mem` and the program's) and each opcode table's push flushes, which are
  Clean's (`length_pySide_push`, through `refFlush_eval`).
* `B_leanIsa`: the sumcheck tables have two constraints, `JUMP`'s.

No hypothesis on the sizes is needed: the facts hold of the instance as built.
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete

@[expose] public section

/-! ## The push side's leaves -/

/-- Each opcode table pushes as often in the verifier's tables as in the instance. -/
theorem length_pySide_push (t : Fin 6) :
    (refSide t .push).length =
      ((LeanIsa.flushes (opIdx t)).filter fun f ↦ decide (f.1 = Side.push)).length := by
  have h := congrArg List.length (refFlush_eval t .push fun _ ↦ 0)
  simpa only [List.length_map] using h

/-- The instance's push leaves: the three seeds' (state, memory, bytecode), then each opcode
table's push flushes. -/
theorem pushLeaves_leanIsa (prog : LeanIsaProgram) (s : Sizes) :
    (leanIsaInstance prog s).pushLeaves = (1 + 2 ^ s.logMem + 2 ^ prog.logSize) +
      ∑ t : Fin 6, ((LeanIsa.flushes (opIdx t)).filter fun f ↦ decide (f.1 = Side.push)).length *
        2 ^ s.τ t := by
  rw [M3.Generic.Instance.pushLeaves, ← List.ofFn_eq_map, List.sum_ofFn]
  congr 1
  · show (((boundary prog s).filter fun b ↦ decide (b.side = .push)).map fun b ↦ 2 ^ b.κ).sum = _
    simp only [boundary, List.filter_cons, List.filter_nil, decide_true, decide_false,
      reduceCtorEq, ite_true, ite_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      pow_zero]
    omega
  · show ∑ j : Fin 9, ((LeanIsa.flushes j).filter fun f ↦ decide (f.1 = Side.push)).length *
        2 ^ height prog s j = _
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0 : LeanIsa.flushes (0 : Fin 9) = [] := rfl
    have h1 : LeanIsa.flushes (Fin.succ 0 : Fin 9) = [] := rfl
    have h2 : LeanIsa.flushes ((Fin.succ 0).succ : Fin 9) = [] := rfl
    simp only [h0, h1, h2, List.filter_nil, List.length_nil, zero_mul, zero_add]
    rfl

/-! ## The constraint count -/

/-- The instance's constraint counts: `JUMP` (table `7`) has two, the others none. -/
theorem length_constraints : ∀ j : Fin 9,
    (LeanIsa.constraints j).length = if j = opIdx 4 then 2 else 0 := by
  decide +kernel

/-- The sumcheck tables have two constraints, `JUMP`'s. -/
theorem B_leanIsa (prog : LeanIsaProgram) (s : Sizes) :
    (leanIsaInstance prog s).B = 2 := by
  let I := leanIsaInstance prog s
  have hsub : I.B = ∑ j ∈ Finset.univ.filter I.SumcheckTable, (I.constraints j).length :=
    (Finset.sum_subtype _ (by simp) (fun j ↦ (I.constraints j).length)).symm
  have hfil : ∑ j ∈ Finset.univ.filter I.SumcheckTable, (I.constraints j).length =
      ∑ j : Fin 9, (LeanIsa.constraints j).length :=
    Finset.sum_filter_of_ne fun _ _ hj ↦
      Or.inl (List.ne_nil_of_length_pos (Nat.pos_of_ne_zero hj))
  rw [show (leanIsaInstance prog s).B = I.B from rfl, hsub, hfil,
    Finset.sum_congr rfl fun j _ ↦ length_constraints j, Finset.sum_ite_eq']
  simp

end
end LeanVM.Protocol.EndToEnd.Sound

end

-- LeanVM/Protocol/EndToEnd/Sound/Front.lean
section

/-!
# The front phases

The M3 front, which `Zkvm/Piop/Reductions.lean` reads as a claim reduction (the generic core at `leanVmW`, `m3Front_prog`), is the generic M3 core (`Snark.M3.Generic.core_sound`) at leanVM's wire, at one candidate stack (`L₀ = 1`). Its leanVM parts here: the errors at `L₀ = 1` (`frontErrors`), and the public input then the Keccak phase at the table sumcheck's point (`pubPart`: `pubPhaseSpec`, then `keccakPhaseSpec`, ending in ring switching's precondition `KeccakOut`), from the table seam on the wire read by `tablePost_pubPre`. `Zkvm/Piop/Reductions.lean` reads `pubPart` as leanVM's derived columns' reduction (`pubKeccak`).

The public input's challenge and the Keccak phase's eight first challenges are one group. Its error
is `8/|E|`, not their sum (`pubPart`): if the candidate meets the claims so far and the Keccak
predicate at the point, only the public challenge can save it (`1/|E|`), and the Keccak phase holds
its invalid state (`keccakHeld`); otherwise the public challenge cannot, and the Keccak phase's
entry error is `8/|E|` (`keccakPart`). The table sumcheck's final values are read before the group
(`TableFid.rows`), so it is the bus and table phases' continuation error alone. Every other group's error, at `L₀ = 1`, is at
most `8/|E| = 2^-125` after its grind (`frontErrors`); the bus's fingerprint group, of error
`2^μ_bus/|E|`, is ground by `μ_bus − 3` bits, and is the entry error when it grinds none.
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Common Common.Parameters
open LeanVM.Protocol.Verifier Pcs.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front Snark.Gadgets
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Snark.M3.Generic (abError xiError)
open scoped ENNReal NNReal

@[expose] public section

/-! ## The errors at `L₀ = 1` -/

/-- `c/|E|` in `ℝ≥0∞`, from `ℝ≥0` over `Nat.card`. -/
theorem coe_div_natCard_E (c : ℕ) :
    ((((c : ℝ≥0) / (Nat.card E : ℝ≥0) : ℝ≥0)) : ℝ≥0∞) = (c : ℝ≥0∞) / Fintype.card E := by
  rw [Nat.card_eq_fintype_card, ENNReal.coe_div (by simp [Common.Parameters.card_E]), ENNReal.coe_natCast,
    ENNReal.coe_natCast]

/-- `c/|E|` in `ℝ≥0∞`. -/
theorem coe_overE_E (c : ℕ) : ((overE c : ℝ≥0) : ℝ≥0∞) = (c : ℝ≥0∞) / Fintype.card E := by
  rw [overE, ENNReal.coe_div (by simp [Common.Parameters.card_E]), ENNReal.coe_natCast, ENNReal.coe_natCast]

theorem div_E_add_div_E (a b : ℕ) :
    (a : ℝ≥0∞) / Fintype.card E + (b : ℝ≥0∞) / Fintype.card E =
      ((a + b : ℕ) : ℝ≥0∞) / Fintype.card E := by
  rw [ENNReal.div_add_div_same, Nat.cast_add]

/-- An error `N/|E|` with `N ≤ 8` needs no grind. -/
theorem le_εmsg {x : ℝ≥0∞} {N : ℕ} (hx : x = (N : ℝ≥0∞) / Fintype.card E) (hN : N ≤ 8) :
    x ≤ εmsg := by
  have := discount_le 0 N hN
  rwa [pow_zero, one_mul, ← hx] at this

theorem roundError_one (d : ℕ) : roundError 1 d = (d : ℝ≥0∞) / Fintype.card E := by
  rw [roundError, coe_div_natCard_E, Nat.cast_one, one_mul]

theorem lambdaError_one : lambdaError 1 = ((2 : ℕ) : ℝ≥0∞) / Fintype.card E := by
  rw [lambdaError, coe_div_natCard_E, Nat.cast_one, one_mul]

theorem unitError_one : unitError 1 = ((1 : ℕ) : ℝ≥0∞) / Fintype.card E := by
  rw [unitError, Nat.cast_one, one_mul, ENNReal.div_eq_inv_mul, mul_one]

theorem mul_errE_one (d : ℕ) :
    ((1 : ℕ) : ℝ≥0∞) * KeccakGkr.errE d = (d : ℝ≥0∞) / Fintype.card E := by
  rw [KeccakGkr.errE, Nat.cast_one, one_mul, ENNReal.div_eq_inv_mul, mul_comm]

/-- The Keccak phase's entry error at `L₀ = 1`: the batching challenges and the segment
challenge. -/
noncomputable abbrev keccakEntry : ℝ≥0∞ := ((1 : ℕ) : ℝ≥0∞) * KeccakGkr.errE 8

/-- The public input's entry error at `L₀ = 1`: the Keccak phase's, which covers the public
challenge's (`pubPart`). -/
noncomputable abbrev pubEntry : ℝ≥0∞ := keccakEntry

theorem pubEntry_eq : pubEntry = ((8 : ℕ) : ℝ≥0∞) / Fintype.card E := by
  rw [pubEntry, keccakEntry, mul_errE_one]

/-- The public challenge's error is within the Keccak phase's entry error. -/
theorem pubChallenge_le : ((1 : ℕ) : ℝ≥0∞) * ((overE 1 : ℝ≥0) : ℝ≥0∞) + 0 ≤ keccakEntry := by
  rw [add_zero, keccakEntry, mul_errE_one, coe_overE_E, Nat.cast_one, one_mul]
  gcongr
  norm_num

/-! ## The bus's depth -/

/-- **The bus's depth at admissible sizes is at most `41`**: the push side's leaves are the three
framework seeds and every opcode table's push flushes, each at most `2^30` rows. -/
theorem μBus_le_of_admissible {prog : LeanIsaProgram} {s : Sizes} (hs : s.Admissible prog) :
    (leanIsaInstance prog s).μBus ≤ 41 := by
  have hτ : ∀ t, s.τ t ≤ 30 := fun t ↦
    max_le (Nat.clog_le_of_le_pow (hs.2.2.1 t))
      (by fin_cases t <;> decide +kernel)
  have hc : ∀ t : Fin 6,
      ((LeanIsa.flushes (opIdx t)).filter fun f ↦ decide (f.1 = Side.push)).length ≤ 64 := by
    decide +kernel
  have hsum : ∑ t : Fin 6, ((LeanIsa.flushes (opIdx t)).filter fun f ↦
      decide (f.1 = Side.push)).length * 2 ^ s.τ t ≤ ∑ _t : Fin 6, 64 * 2 ^ 30 :=
    Finset.sum_le_sum fun t _ ↦
      Nat.mul_le_mul (hc t) (Nat.pow_le_pow_right (by norm_num) (hτ t))
  have hm : 2 ^ s.logMem ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hs.2.1
  have hb : 2 ^ prog.logSize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) prog.logSize_le
  have hp : (leanIsaInstance prog s).pushLeaves ≤ 2 ^ 41 := by
    rw [pushLeaves_leanIsa]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    norm_num at hsum hm hb ⊢
    omega
  exact Nat.clog_le_of_le_pow hp

/-! ## The front phases -/

section Front

variable (prog : LeanIsaProgram) (input : PublicInput) (s : Sizes)
  (S : Set (Column (verifierLayout prog s).stackLog))

/-- The candidates on the stack, whatever the history. -/
abbrev CS : List Ev → Set (Column (verifierLayout prog s).stackLog) := fun _ ↦ S

variable {prog s S}

/-- **The Keccak phase, to ring switching's precondition**, on at most one candidate. -/
noncomputable def keccakPart (hS1 : S.ncard ≤ 1) (claims : List Verifier.ColumnClaim) :
    Spec (keccakPhaseClaims (verifierLayout prog s) claims) (KeccakPre prog s (CS prog s S) claims)
      (KeccakOut prog s (CS prog s S)) εmsg keccakEntry 0 :=
  keccakPhaseSpec prog s (CS prog s S) (fun _ _ _ ↦ rfl) (L₀ := 1) (fun _ ↦ hS1) zero_le
    (by
      rw [KeccakGkr.grindingBits_product, mul_errE_one]
      exact discount_le 3 46 (by norm_num))
    (le_εmsg (mul_errE_one 3) (by norm_num))
    (le_εmsg (by rw [mul_errE_one, ENNReal.div_add_div_same]; norm_num) (N := 4) (by norm_num))
    claims

/-- The public input's claims are on the memory columns, so on no virtual column. -/
theorem pub_not_virtual (layout : Verifier.Layout) (publicInput : Digest256) :
    RetOK (fun pc : List Verifier.ColumnClaim ↦ ∀ c ∈ pc, c.column ∉ keccakVirtualColumns)
      (publicInputPhase layout publicInput) :=
  fun l a h c hc hm ↦ by
    have := Complete.retOK_publicColumns _ _ l a h c hc
    have hv : ∀ v ∈ keccakVirtualColumns, 107 ≤ v := by decide +kernel
    exact absurd (hv _ hm) (by omega)

/-- **The Keccak phase on a held invalid state**: when no candidate meets the public claims `pc`,
which the phase keeps, no challenge of it escapes, and it ends in ring switching's precondition. -/
noncomputable def keccakHeld (cl pc : List Verifier.ColumnClaim)
    (hpc : ∀ c ∈ pc, c.column ∉ keccakVirtualColumns) :
    Spec (keccakPhaseClaims (verifierLayout prog s) (cl ++ pc))
      (fun _ ↦ ∀ q ∈ S, ¬ ClaimsHoldBy (WireHolds prog s) pc q) (KeccakOut prog s (CS prog s S))
      εmsg 0 0 :=
  have hk : (verifierLayout prog s).tableLogHeights.getD opKeccak 0 = s.τ 5 :=
    tableLogHeights_keccak prog s
  have hret : RetOK (fun r : List Verifier.ColumnClaim × List E × List E ↦
      r.1 = (cl ++ pc).filter (fun c ↦ c.column ∉ keccakVirtualColumns) ∧
        r.2.1.length = s.τ 5 + 6 ∧ r.2.2.length = 64)
      (keccakPhaseClaims (verifierLayout prog s) (cl ++ pc)) := by
    rw [KeccakGkr.keccakPhaseClaims_split, hk]
    exact RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦
      (KeccakGkr.retOK_verifyKeccak _ _ _ _).bind fun r hr ↦ RetOK.ret ⟨rfl, hr⟩
  (Spec.retInv (Spec.hold (Inv := ∀ q ∈ S, ¬ ClaimsHoldBy (WireHolds prog s) pc q)
      (Post := fun _ _ ↦ ∀ q ∈ S, ¬ ClaimsHoldBy (WireHolds prog s) pc q)
      (fun h _ _ ↦ h) zero_le) _ hret).mono (fun _ h ↦ h)
    (fun r _ ⟨hinv, hr1, hl1, hl2⟩ ↦ ⟨⟨hl1, hl2⟩, fun q hq hG ↦ hinv q hq fun c hc ↦ by
      have hm : c ∈ r.1 := by
        rw [hr1]
        exact List.mem_filter.mpr ⟨List.mem_append_right _ hc, by simpa using hpc c hc⟩
      exact (wireHolds_of_not_mem prog s (hpc c hc) q).mpr (hG.1 c hm)⟩)
    le_rfl le_rfl le_rfl

open Classical in
/-- **The public input, then the Keccak phase**, holding the virtual claims at the low coordinates
of the table sumcheck's point `pt`. Entry error `8/|E|`, for at most one candidate of `S`: if it
meets the claims so far and the Keccak predicate at `pt`, only the public challenge can save it
(`1/|E|`), and the Keccak phase holds its invalid state (`keccakHeld`); otherwise the public
challenge cannot, the public phase holds its invalid state, and the Keccak phase's entry error is
`8/|E|` (`keccakPart`). -/
noncomputable def pubPart (hS : S.Finite) (hS1 : S.ncard ≤ 1) (cl : List Verifier.ColumnClaim)
    (pt : Vector E (leanIsaInstance prog s).τmax) :
    Spec ((Verifier.publicInputPhase (verifierLayout prog s) (publicInputDigest input)).bind
        fun pc ↦ keccakPhaseClaims (verifierLayout prog s) (cl ++ pc))
      (fun h ↦ VirtAt s cl pt.toList ∧
        PubPre prog s (verifierLayout prog s) (CS prog s S) (toI prog s) (WireHolds prog s) cl
          input pt h)
      (KeccakOut prog s (CS prog s S)) εmsg pubEntry 0 :=
  if hv : VirtAt s cl pt.toList then
    if hg : ∃ q ∈ S, ClaimsHoldBy (WireHolds prog s) cl q ∧
        (leanIsaInstance prog s).auxAt pt.toList (toI prog s q) then
      ((Spec.retInv (pubPhaseSpec prog s (verifierLayout prog s) (CS prog s S) (toI prog s)
          (WireHolds prog s) cl input pt (pubLayoutHyp_verifierLayout prog s)
          (Complete.digestScalars_publicDigest input) (fun _ _ _ ↦ rfl) (L₀ := 1) (fun _ ↦ hS1)
          (εmax := εmsg) (T := 0))
        _ (pub_not_virtual _ _)).mono
        (Pre' := fun h ↦ VirtAt s cl pt.toList ∧
          PubPre prog s (verifierLayout prog s) (CS prog s S) (toI prog s) (WireHolds prog s) cl
            input pt h)
        (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl pubChallenge_le le_rfl).bind' fun pc ↦
        if hpc : ∀ c ∈ pc, c.column ∉ keccakVirtualColumns then
          (keccakHeld cl pc hpc).mono (fun _ hp q hq hpcq ↦ by
            obtain ⟨q₀, hq₀, hcl₀, haux₀⟩ := hg
            obtain rfl : q = q₀ := (Set.ncard_le_one hS).mp hS1 q hq q₀ hq₀
            exact hp.1 q hq ⟨fun c hc ↦ (List.mem_append.mp hc).elim (hcl₀ c) (hpcq c), haux₀⟩)
            (fun _ _ h ↦ h) le_rfl zero_le le_rfl
        else Spec.dead.mono (fun _ hp ↦ hpc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else
      ((Spec.retInv (Spec.hold (p := Verifier.publicInputPhase (verifierLayout prog s)
            (publicInputDigest input))
          (Inv := ∀ q ∈ S, ¬ (ClaimsHoldBy (WireHolds prog s) cl q ∧
            (leanIsaInstance prog s).auxAt pt.toList (toI prog s q)))
          (Post := fun pc h ↦ PubPost prog s (verifierLayout prog s) (CS prog s S) (toI prog s)
            (WireHolds prog s) cl pt pc h)
          (fun hi _ _ q hq ⟨hc, ha⟩ ↦ hi q hq ⟨fun c hc' ↦ hc c (List.mem_append_left _ hc'), ha⟩)
          (le_εmsg pubEntry_eq le_rfl) (T := keccakEntry))
        _ (pub_not_virtual _ _)).mono
        (Pre' := fun h ↦ VirtAt s cl pt.toList ∧
          PubPre prog s (verifierLayout prog s) (CS prog s S) (toI prog s) (WireHolds prog s) cl
            input pt h)
        (fun _ _ q hq hqg ↦ hg ⟨q, hq, hqg⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun pc ↦
        if hpc : ∀ c ∈ pc, c.column ∉ keccakVirtualColumns then
          (keccakPart hS1 (cl ++ pc)).mono
            (fun _ hp ↦ keccakPre_of prog s (CS prog s S) (by simp)
              (fun j hj ↦ (hv j hj).imp fun _ h ↦ List.mem_append_left _ h) hp.1)
            (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
        else Spec.dead.mono (fun _ hp ↦ hpc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hv hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **The front phases' errors at `L₀ = 1`**, each at most `2^-125` after its grind. -/
theorem frontErrors (hs : s.Admissible prog) :
    abError (leanIsaInstance prog s) 1 < 1 ∧
    (2 : ℝ≥0∞)⁻¹ ^ busGrindingBits (leanIsaInstance prog s).μBus *
      (abError (leanIsaInstance prog s) 1 + 0) ≤ εmsg ∧
    roundError 1 4 ≤ εmsg ∧ interpEntry 1 2 (lambdaError 1) ≤ εmsg ∧
    lambdaError 1 + 0 ≤ εmsg ∧ roundError 1 2 + 0 ≤ εmsg ∧ roundError 1 3 ≤ εmsg ∧
    pubEntry ≤ εmsg ∧
    (2 : ℝ≥0∞)⁻¹ ^ xiGrindBits * (xiError (leanIsaInstance prog s) 1 + sumcheckEntry
      (List.replicate ((verifierLayout prog s).tableLogHeights.foldl max 0) none) pubEntry) ≤
        εmsg := by
  have hab : abError (leanIsaInstance prog s) 1 =
      ((2 ^ (leanIsaInstance prog s).μBus : ℕ) : ℝ≥0∞) / Fintype.card E := by
    rw [abError, coe_overE_E, Nat.cast_one, one_mul]
  refine ⟨?_, ?_, le_εmsg (roundError_one 4) (by norm_num), ?_, ?_, ?_,
    le_εmsg (roundError_one 3) (by norm_num), le_εmsg pubEntry_eq (by norm_num), ?_⟩
  · rw [hab]
    exact div_card_lt_one (Nat.pow_le_pow_right (by norm_num)
      ((μBus_le_of_admissible hs).trans (by norm_num)))
  · rw [add_zero, hab]
    exact discount_le _ _ (le_two_pow_grindingBits _)
  · show unitError 1 + (unitError 1 + lambdaError 1) ≤ εmsg
    rw [unitError_one, lambdaError_one, div_E_add_div_E, div_E_add_div_E]
    exact le_εmsg rfl (by norm_num)
  · rw [add_zero]; exact le_εmsg lambdaError_one (by norm_num)
  · rw [add_zero]; exact le_εmsg (roundError_one 2) (by norm_num)
  · have hn : (verifierLayout prog s).tableLogHeights.foldl max 0 ≠ 0 := by
      rw [rounds_leanIsa prog s (fl := some (keccakRegion prog s))]
      show (leanIsaInstance prog s).τmax ≠ 0
      have : s.τ 5 ≤ (leanIsaInstance prog s).τmax :=
        (leanIsaInstance prog s).τ_le_τmax ⟨opIdx 5, keccak_sumcheckTable prog s⟩
      have h9 := s.minSteps_le
      simp only [keccakMinStepsLog] at h9
      omega
    obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [hn', List.replicate_succ]
    simp only [sumcheckEntry]
    rw [add_zero, show xiGrindBits = 0 by decide +kernel, pow_zero, one_mul, xiError,
      coe_div_natCard_E, Nat.cast_one, one_mul]
    refine le_εmsg rfl ?_
    have : (leanIsaInstance prog s).toOracle.B = 2 := B_leanIsa prog s
    omega

end Front

end
end LeanVM.Protocol.EndToEnd.Sound

end
