module

import LeanVM.Protocol.EndToEnd.Front.LayoutStack
public import LeanVM.Protocol.EndToEnd.Sound.Assemble
public import LeanVM.Protocol.EndToEnd.Front.TableFidLeanIsa
public import LeanVM.Protocol.EndToEnd.Front.KeccakBridge
public import LeanVM.Protocol.EndToEnd.Front.PubPhase
public import LeanVM.Protocol.EndToEnd.Complete.Public
import LeanVM.Protocol.Verifier.Claims
import LeanVM.Protocol.EndToEnd.Sound.Runs
public import LeanVM.Protocol.EndToEnd.Front.LayoutSizes
import LeanVM.Protocol.Whir.Complete.Opening
public import LeanVM.Protocol.Verifier.Cost
public import LeanVM.Protocol.WithHash
import LeanVM.Protocol.EndToEnd.Complete.Flushes
import LeanVM.Protocol.EndToEnd.Complete.KeccakVirt

/-!
# Knowledge soundness of the leanVM verifier in the random-oracle model

The doom certificate of the verifier program, its bound and the extractor, for the leanISA
instance. In order:

* the size facts the bus and table phases' specification asks of the leanISA instance, which
  hold at every size;
* the front phases composed on one candidate (`frontIface`), with their errors (`frontErrors`);
* the theorem: the certificate, its bound and the step from an accepted proof without a witness to
  doom.
-/

namespace LeanVM.Protocol.EndToEnd.Sound

@[expose] public section

/-!
## The bus depth of the leanISA instance

The bus phase's specification (`Front.busTableSpec`) is stated over an abstract instance and a
verifier layout, and asks size facts of them. For the leanISA instance `leanIsaInstance prog s`,
at every size, `pushLeaves_leanIsa`: the push side's leaves are the three seeds' (state, memory
and bytecode, of log-heights `0`, `log_mem` and the program's) and each opcode table's push
flushes. No hypothesis on the sizes is needed: the fact holds of the instance as
built.
-/

section

open LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete

/-- The instance's push leaves: the three seeds' (state, memory, bytecode), then each opcode
table's push flushes. -/
theorem pushLeaves_leanIsa (prog : LeanIsaProgram) (s : Sizes) :
    (leanIsaInstance prog s).pushLeaves = (1 + 2 ^ s.logMem + 2 ^ prog.logSize) +
      ∑ t : Fin 6, ((LeanIsa.flushes (opIdx t)).filter fun f ↦ decide (f.1 = Side.push)).length *
        2 ^ s.τ t := by
  rw [M3Instance.pushLeaves, ← List.ofFn_eq_map, List.sum_ofFn]
  refine congrArg₂ (· + ·) ?_ ?_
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

end

/-!
## The front phases

`frontIface prog input : FrontIface computedBytecodeValue prog input (publicInputDigest input)`
composes W3's phase specifications on a constant candidate set `S` of at most one stack (`L₀ = 1`):

1. the bus phase and the table sumcheck (`busTableSpec_leanIsa`), from the commitment's doom read
   on the candidates `toI '' S` (`HDoom`) to the table seam (`TablePost`);
2. at the table sumcheck's point (`tablePost_pubPre`), the public input (`pubPhaseSpec`);
3. the Keccak reduction (`keccakPhaseSpec`), ending in `KeccakOut`: no candidate meets the claims
   left with true slices, which is `FrontPost`.

The public input's challenge, the Keccak phase's seven batching challenges and the reduction's
segment challenge are one group, read after the table sumcheck's final values (`TableFid.rows`):
the bus and table phases' follower lead. It is `8/|E|`, not `9/|E|`: the one candidate either
fails a claim the public challenge can fix, the earlier claims and the Keccak predicate at the
table's point holding, and then the Keccak phase can fix nothing (`Spec.hold`), or it fails one
the public challenge cannot fix, and then the public phase holds its doom (`pubPart`). Every other group's error, at `L₀ = 1`, is at most
`8/|E| = 2^-125` after its grind (`frontErrors`); the bus's fingerprint group, of error
`2^μ_bus/|E|`, is ground by `μ_bus − 3` bits, and is the lead when it grinds none.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open scoped ENNReal NNReal

/-! ### The errors at `L₀ = 1` -/

/-- `c/|E|` in `ℝ≥0∞`, from `ℝ≥0` over `Nat.card`. -/
theorem coe_div_natCard_E (c : ℕ) :
    ((((c : ℝ≥0) / (Nat.card E : ℝ≥0) : ℝ≥0)) : ℝ≥0∞) = (c : ℝ≥0∞) / Fintype.card E := by
  rw [Nat.card_eq_fintype_card, ENNReal.coe_div (by simp [Protocol.card_E]), ENNReal.coe_natCast,
    ENNReal.coe_natCast]

/-- `c/|E|` in `ℝ≥0∞`. -/
theorem coe_overE_E (c : ℕ) : ((overE c : ℝ≥0) : ℝ≥0∞) = (c : ℝ≥0∞) / Fintype.card E := by
  rw [overE, ENNReal.coe_div (by simp [Protocol.card_E]), ENNReal.coe_natCast, ENNReal.coe_natCast]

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

/-- The Keccak phase's lead at `L₀ = 1`: the batching challenges and the segment challenge. -/
noncomputable abbrev keccakLead : ℝ≥0∞ := ((1 : ℕ) : ℝ≥0∞) * KeccakGkr.errE 8

/-- The public input's lead at `L₀ = 1`: the Keccak phase's, which covers the public challenge's
(`pubPart`). -/
noncomputable abbrev pubLead : ℝ≥0∞ := keccakLead

theorem pubLead_eq : pubLead = ((8 : ℕ) : ℝ≥0∞) / Fintype.card E := by
  rw [pubLead, keccakLead, mul_errE_one]

/-- The public challenge's error is within the Keccak phase's lead. -/
theorem pubChallenge_le : ((1 : ℕ) : ℝ≥0∞) * ((overE 1 : ℝ≥0) : ℝ≥0∞) + 0 ≤ keccakLead := by
  rw [add_zero, keccakLead, mul_errE_one, coe_overE_E, Nat.cast_one, one_mul]
  gcongr
  norm_num

/-! ### The bus's depth -/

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

/-! ### The front phases -/

section Front

variable (prog : LeanIsaProgram) (input : PublicInput) (s : Sizes)
  (S : Set (Column (verifierLayout prog s).stackLog))

/-- The candidates as oracles of the instance, whatever the word. -/
def candsS : Word → Set (∀ i, TheOracle (leanIsaInstance prog s) i) :=
  fun _ ↦ (fun q ↦ fun _ ↦ toI prog s q) '' S

/-- The candidates on the stack, whatever the history. -/
abbrev CS : List Ev → Set (Column (verifierLayout prog s).stackLog) := fun _ ↦ S

variable {prog s S}

theorem candsS_finite (hS : S.Finite) (W : Word) : (candsS prog s S W).Finite := hS.image _

theorem candsS_ncard (hS : S.Finite) (h1 : S.ncard ≤ 1) (W : Word) :
    (candsS prog s S W).ncard ≤ 1 :=
  (Set.ncard_image_le hS).trans h1

/-- **The Keccak phase, to `FrontPost`**, for at most `211` claims. -/
noncomputable def keccakPart (hS1 : S.ncard ≤ 1)
    (claims : List Verifier.ColumnClaim) (hcl : claims.length ≤ 211) :
    Spec (keccakPhaseClaims (verifierLayout prog s) claims) (KeccakPre prog s (CS prog s S) claims)
      (FrontPost prog s S) εmsg keccakLead 0 :=
  (Spec.retInv (keccakPhaseSpec prog s (CS prog s S) (fun _ _ _ ↦ rfl) (L₀ := 1) (fun _ ↦ hS1)
      zero_le
      (by
        rw [KeccakGkr.grindingBits_product, mul_errE_one]
        exact discount_le 3 46 (by norm_num))
      (le_εmsg (mul_errE_one 3) (by norm_num))
      (le_εmsg (by rw [mul_errE_one, ENNReal.div_add_div_same]; norm_num) (N := 4) (by norm_num))
      claims)
    (fun r ↦ r.1.length ≤ claims.length) (retOK_keccakPhase _ claims)).mono (fun _ h ↦ h)
    (fun r h ⟨⟨⟨hpl, hsl⟩, hD⟩, hlen⟩ ↦ by
      refine ⟨hpl, hsl, by simp only [maxStackedClaims]; omega, fun q hq hG ↦ hD q hq ⟨hG.1, ?_⟩⟩
      refine ⟨hpl, hsl, fun i hi ↦ ?_⟩
      have := (hG.2 ⟨i, hi⟩).symm
      rw [qkOf_eq_qkAt, placement_qkeccak]
      exact this)
    le_rfl le_rfl le_rfl

/-- The public input's claims are on the memory columns, so on no virtual column. -/
theorem pub_not_virtual (layout : Verifier.Layout) (publicInput : Digest256) :
    RetOK (fun pc : List Verifier.ColumnClaim ↦ pc.length ≤ 2 ∧
      ∀ c ∈ pc, c.column ∉ keccakVirtualColumns) (publicInputPhase layout publicInput) :=
  fun l a h ↦ ⟨retOK_publicInputPhase _ _ l a h, fun c hc hm ↦ by
    have := Complete.retOK_publicColumns _ _ l a h c hc
    have hv : ∀ v ∈ keccakVirtualColumns, 107 ≤ v := by decide +kernel
    exact absurd (hv _ hm) (by omega)⟩

/-- **The Keccak phase on a held doom**: when no candidate meets the public claims `pc`, which
the phase keeps, no challenge of it escapes, and it ends in `FrontPost`. -/
noncomputable def keccakHeld (cl pc : List Verifier.ColumnClaim) (hcl : cl.length ≤ 193)
    (hpc : pc.length ≤ 2 ∧ ∀ c ∈ pc, c.column ∉ keccakVirtualColumns) :
    Spec (keccakPhaseClaims (verifierLayout prog s) (cl ++ pc))
      (fun _ ↦ ∀ q ∈ S, ¬ ClaimsHoldBy (WireHolds prog s) pc q) (FrontPost prog s S) εmsg 0 0 :=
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
    (fun r _ ⟨hinv, hr1, hl1, hl2⟩ ↦ by
      refine ⟨hl1, hl2, ?_, fun q hq hG ↦ hinv q hq fun c hc ↦ ?_⟩
      · rw [hr1]
        have := List.length_filter_le (fun c ↦ decide (c.column ∉ keccakVirtualColumns)) (cl ++ pc)
        rw [List.length_append] at this
        simp only [maxStackedClaims]
        omega
      · have hm : c ∈ r.1 := by
          rw [hr1]
          exact List.mem_filter.mpr ⟨List.mem_append_right _ hc, by simpa using hpc.2 c hc⟩
        exact (wireHolds_of_not_mem prog s (hpc.2 c hc) q).mpr (hG.1 c hm))
    le_rfl le_rfl le_rfl

open Classical in
/-- **The public input, then the Keccak phase**, after at most `193` claims of the table phase,
holding the virtual claims at the low coordinates of the point `pt`. Lead `8/|E|`, for the one
candidate of `S`: if it meets the claims so far and the Keccak predicate at `pt`, only the public
challenge can save it (`1/|E|`), and the Keccak phase holds its doom (`keccakHeld`); otherwise
the public challenge cannot, the public phase holds its doom, and the Keccak phase's lead is
`8/|E|`. -/
noncomputable def pubPart (hS : S.Finite) (hS1 : S.ncard ≤ 1)
    (cl : List Verifier.ColumnClaim) (hcl : cl.length ≤ 193)
    (pt : Vector E (leanIsaInstance prog s).τmax) :
    Spec ((Verifier.publicInputPhase (verifierLayout prog s) (publicInputDigest input)).bind
        fun pc ↦ keccakPhaseClaims (verifierLayout prog s) (cl ++ pc))
      (fun h ↦ VirtAt s cl pt.toList ∧
        PubPre prog s (verifierLayout prog s) (CS prog s S) (toI prog s) (WireHolds prog s) cl
          input pt h)
      (FrontPost prog s S) εmsg pubLead 0 :=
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
        if hpc : pc.length ≤ 2 ∧ ∀ c ∈ pc, c.column ∉ keccakVirtualColumns then
          (keccakHeld cl pc hcl hpc).mono (fun _ hp q hq hpcq ↦ by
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
          (le_εmsg pubLead_eq le_rfl) (T := keccakLead))
        _ (pub_not_virtual _ _)).mono
        (Pre' := fun h ↦ VirtAt s cl pt.toList ∧
          PubPre prog s (verifierLayout prog s) (CS prog s S) (toI prog s) (WireHolds prog s) cl
            input pt h)
        (fun _ _ q hq hqg ↦ hg ⟨q, hq, hqg⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun pc ↦
        if hpc : pc.length ≤ 2 ∧ ∀ c ∈ pc, c.column ∉ keccakVirtualColumns then
          (keccakPart hS1 (cl ++ pc) (by rw [List.length_append]; have := hpc.1; omega)).mono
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
    roundError 1 4 ≤ εmsg ∧ interpLead 1 2 (lambdaError 1) ≤ εmsg ∧
    lambdaError 1 + 0 ≤ εmsg ∧ roundError 1 2 + 0 ≤ εmsg ∧ roundError 1 3 ≤ εmsg ∧
    pubLead ≤ εmsg ∧
    (2 : ℝ≥0∞)⁻¹ ^ xiGrindBits * (xiError (leanIsaInstance prog s) 1 + sumcheckLead
      (List.replicate ((verifierLayout prog s).tableLogHeights.foldl max 0) none) pubLead) ≤
        εmsg := by
  have hab : abError (leanIsaInstance prog s) 1 =
      ((2 ^ (leanIsaInstance prog s).μBus : ℕ) : ℝ≥0∞) / Fintype.card E := by
    rw [abError, coe_overE_E, Nat.cast_one, one_mul]
  refine ⟨?_, ?_, le_εmsg (roundError_one 4) (by norm_num), ?_, ?_, ?_,
    le_εmsg (roundError_one 3) (by norm_num), le_εmsg pubLead_eq (by norm_num), ?_⟩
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
    simp only [sumcheckLead]
    rw [add_zero, show xiGrindBits = 0 by decide +kernel, xiError, coe_div_natCard_E, Nat.cast_one,
      one_mul, show (leanIsaInstance prog s).B = 2 from sumcheckB_leanIsa prog s]
    exact discount_le 0 _ (by norm_num)

open Classical in
/-- **The front phases**, from the commitment's doom on `S` to `FrontPost`. -/
noncomputable def frontSpecAt (hs : s.Admissible prog) (hS : S.Finite) (hS1 : S.ncard ≤ 1) :
    Spec (frontProg computedBytecodeValue (verifierLayout prog s) (publicInputDigest input))
      (fun h ↦ (∃ W, firstWord h = some W) ∧
        ∀ q ∈ S, ¬ M3Holds (leanIsaInstance prog s) input (toI prog s q))
      (FrontPost prog s S) εmsg εmsg 0 :=
  have he := frontErrors (prog := prog) (s := s) hs
  Spec.congr (by simp only [frontProg, VerifierProgram.bind_eq, VerifierProgram.bind_assoc]) <|
    ((Spec.retInv (busTableSpec_leanIsa prog s input (fl := some (keccakRegion prog s))
        (candsS prog s S) (candsS_finite hS) (candsS_ncard hS hS1) he.1 he.2.1 he.2.2.1
        he.2.2.2.1 he.2.2.2.2.1 he.2.2.2.2.2.1 he.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.1
        he.2.2.2.2.2.2.2.2)
      (fun cl ↦ cl.length ≤ 193) (fun l a h ↦ retOK_busTable _ _ l a h)).mono
      (Pre' := fun h ↦ (∃ W, firstWord h = some W) ∧
        ∀ q ∈ S, ¬ M3Holds (leanIsaInstance prog s) input (toI prog s q))
      (fun _ hp ↦ by
        obtain ⟨⟨W, hW⟩, hd⟩ := hp
        exact ⟨W, hW, by rintro _ ⟨q, hq, rfl⟩ hin; exact hd q hq hin⟩)
      (fun _ _ h ↦ h) le_rfl (grindLead_le_of_discount he.2.1) le_rfl).bind' fun cl ↦
    if hcl : cl.length ≤ 193 then
      (Spec.exPre fun pt ↦ pubPart input hS hS1 cl hcl pt).mono
        (fun h hp ↦ tablePost_pubPre prog s (candsS prog s S) input (CS prog s S)
          (fun _ q hq _ _ ↦ ⟨q, hq, rfl⟩) cl h hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hcl hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Front

/-- **The front phases' interface**, built. -/
noncomputable def frontIface (prog : LeanIsaProgram) (input : PublicInput) :
    FrontIface computedBytecodeValue prog input (publicInputDigest input) where
  frontSpec _ _ hs _ _ hS hS1 := frontSpecAt input hs hS hS1

end

/-!
## Knowledge soundness of the leanVM verifier in the random-oracle model

For one statement, `P = leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)` the
verifier program and `σ = leanVmSeed …` its Fiat-Shamir seed: the doom certificate and its bound,
the extractor, and the step from an accepted proof without a witness to doom. The probability
statements, for an adversary that chooses the statement, are in
`LeanVM.Protocol.EndToEnd.Sound.Statements`. Everything is stated against the stacked opening's
interface `O : OpeningIface` (`Sound.Assemble`); the front phases' is built (`frontIface`).

* `stmtCert_bound`: every escape bound of `stmtCert O prog input` (`leanVmCert` with the front
  phases of `frontIface`), discounted by the proof of work before its group, is at most
  `2^-125`.
* `extractStack O prog input c π`: **the extractor**. It reads the extracted history of `π` under
  the cache `c`, the announced sizes `(s, ρ)` (the value `readAnnouncedSizes` returned along it; a
  classical choice, unique by `announced_eq`) and the stack's committed word `W₀` (the first
  commitment), and returns a candidate of `W₀` at level 0's threshold `O.thr₀` satisfying
  `M3Holds (leanIsaInstance prog s) input`, if one exists (a classical choice; the extractor is a
  specification of what is extracted, not an algorithm).
* `doomed_of_not_extracted`: a proof accepted while the extractor finds no good candidate has a
  doomed boundary prefix: right after the stack's root the certificate's doom is `RootDoom`
  (`leanVmSpec_D_commit`), "level 0's shape and no good candidate"; the shape is the opening's
  (`OpeningIface.shape_commitStack`), on the run's well-shaped commitment.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open OracleComp OracleSpec
open scoped ENNReal

/- The enumeration of `Digest256` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest

variable (O : OpeningIface) (prog : LeanIsaProgram) (input : PublicInput)

/-! ### The certificate of a statement -/

/-- **A statement's good runs**: `GoodRun` of its verifier program. -/
abbrev stmtG : List Ev → Prop :=
  GoodRun O (prog := prog) (input := input) (bytecodeWords prog) (publicInputDigest input)

/-- **The doom certificate of a statement's verifier program**: `leanVmCert` with the front
phases built, accepting from doom only good runs. -/
noncomputable abbrev stmtCert :
    CertG (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
      (stmtG O prog input) :=
  leanVmCert O (frontIface prog input) (bytecodeWords prog)

/-- **The certificate's bound**: every escape bound, discounted by the proof of work before its
group, is at most `2^-125`. -/
theorem stmtCert_bound (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (stmtCert O prog input).ε h ≤ εmsg :=
  leanVmCert_bound O (frontIface prog input) (bytecodeWords prog) h

/-- Some boundary prefix of the extracted history of the seeded verifier's run of `P` on `π`,
under the answers of the cache `c` to both oracles, is doomed. -/
def DoomedRun {P : VerifierProgram Bool} {G : List Ev → Prop} (C : CertG P G) (σ : Seed) (π : Proof)
    (c : KeccakCalls.QueryCache) : Prop :=
  ∃ h₀, h₀ <+: extractedHistory (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s)) σ P π ∧
    Boundary h₀ ∧ C.D h₀

/-! ### The announced sizes -/

/-- What the announced value is on a run: the verifier's layout at admissible sizes, and an
admissible WHIR shape. -/
def Good (a : Verifier.Layout × ℕ) (s : Sizes) : Prop :=
  a.1 = verifierLayout prog s ∧ s.Admissible prog ∧ Whir.Admissible a.1.stackLog a.2

variable {prog} in
/-- **The announced value of a run is good**, after reads only. -/
theorem good_of_readSizes {l : List Ev} {a : Verifier.Layout × ℕ}
    (h : (readAnnouncedSizes (bytecodeWords prog)).after l = some (.ret a)) :
    ∃ s, Good prog a s ∧ l = (announce s a.2).map Ev.read := by
  obtain ⟨s, hs, -, hl, hreads⟩ := readSizes_ret_sizes prog h
  obtain ⟨xs, -, -, -, hρ1, hρ2, -, -, hμ1, hμ2⟩ := readSizes_ret h
  exact ⟨s, ⟨hl, hs, ⟨hμ1, hμ2, hρ1, hρ2⟩⟩, hreads⟩

/-- The commitments of reads. -/
theorem commits_map_read (xs : List E) : commits (xs.map Ev.read) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [commits] using ih

/-! ### The doom after the stack's root -/

/-- The commitment's OOD sample starts with its grind: it does not return without an event. -/
theorem readOod_bind_ne_ret {β : Type} (μ : ℕ) (f : StackClaim → VerifierProgram β) (b : β) :
    (readOod μ).bind f ≠ .ret b := by
  intro h
  obtain ⟨c, hc, -⟩ := bind_eq_ret_iff h
  simp [readOod, VerifierProgram.grindProofOfWork, Whir.oodGrindingBits, VerifierProgram.bind] at hc

/-- The doom of `verify_execution` after the announced sizes, right after the stack's root: the
root's postcondition. -/
theorem realSpec_D {s : Sizes} {ρ : ℕ} (hs : s.Admissible prog)
    (hadm : Whir.Admissible (μs prog s) ρ) {h₀ : List Ev} {e : Ev}
    (hce : (commitStack (μs prog s) ρ (verifierLayout prog s).stackLanes).after [e] =
      some (.ret ()))
    (hpost : RootDoom O prog s ρ (commits (h₀ ++ [e]))) :
    (realSpec O (frontIface prog input) moves_computedBytecodeValue hs hadm).D h₀ [e] := by
  refine (Spec.bindD_some (VerifierProgram.retSplit_self hce)).2
    ⟨fun _ ↦ ?_, Spec.start_D _ _ hpost⟩
  obtain ⟨q₀, rest, hc, -⟩ := Whir.Complete.exists_ladder hadm
  exact (commitSpec_D _ _ hc h₀ e).2 hpost

/-- **After the stack's root, the certificate's doom is the root's**: along a history where
`readAnnouncedSizes` returned the layout of admissible sizes `s` and the root was committed by `e`,
the doom holds if the commitments have level 0's shape. -/
theorem leanVmSpec_D_commit {l₁ : List Ev} {s : Sizes} {ρ : ℕ}
    (hl₁ : (readAnnouncedSizes (bytecodeWords prog)).after l₁ =
      some (.ret (verifierLayout prog s, ρ)))
    (hg : Good prog (verifierLayout prog s, ρ) s) {e : Ev}
    (hce : (commitStack (μs prog s) ρ (verifierLayout prog s).stackLanes).after [e] =
      some (.ret ()))
    (hpost : RootDoom O prog s ρ (commits (l₁ ++ [e]))) :
    (leanVmSpec O (frontIface prog input) (bytecodeWords prog)).D [] (l₁ ++ [e]) := by
  -- After the root, the ghost body is at its OOD sample, which does not return at once.
  set pd := publicInputDigest input
  have hbody : ∀ {γ : Type} (g : Whir.Sound.WhirTrace → VerifierProgram γ),
      ∃ q, ((veBodyG computedBytecodeValue pd (verifierLayout prog s) ρ).bind g).after [e] =
        some q ∧ ∀ c, q ≠ .ret c := by
    intro γ g
    simp only [veBodyG, VerifierProgram.bind_eq, VerifierProgram.bind_assoc]
    rw [show [e] = [e] ++ [] from rfl, VerifierProgram.after_bind_append _ hce]
    exact ⟨_, rfl, fun c hc ↦ readOod_bind_ne_ret _ _ c hc⟩
  have hveG : ∀ {γ : Type} (g : (Verifier.Layout × ℕ) × Whir.Sound.WhirTrace → VerifierProgram γ),
      ∃ q, ((verifyExecutionClaimsG computedBytecodeValue (bytecodeWords prog) pd).bind g).after
        (l₁ ++ [e]) = some q ∧ ∀ c, q ≠ .ret c := by
    intro γ g
    obtain ⟨q, hq, hne⟩ := hbody (γ := γ) fun tr ↦ g ((verifierLayout prog s, ρ), tr)
    refine ⟨q, ?_, hne⟩
    simp only [verifyExecutionClaimsG, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
    rw [VerifierProgram.after_bind_append _ hl₁]
    exact hq
  obtain ⟨q₀, hq₀, hne₀⟩ := hveG (γ := Bool × (Verifier.Layout × ℕ) × Whir.Sound.WhirTrace)
    fun d ↦ VerifierProgram.ret (true, d)
  have hs₀ := retSplit_eq_none_of_after hq₀ hne₀
  obtain ⟨q₁, hq₁, hne₁⟩ := hveG (γ := (Verifier.Layout × ℕ) × Whir.Sound.WhirTrace)
    VerifierProgram.ret
  rw [VerifierProgram.bind_ret] at hq₁
  have hs₁ := retSplit_eq_none_of_after hq₁ hne₁
  obtain ⟨q₂, hq₂, hne₂⟩ := hbody (γ := Whir.Sound.WhirTrace) VerifierProgram.ret
  rw [VerifierProgram.bind_ret] at hq₂
  have hs₂ := retSplit_eq_none_of_after hq₂ hne₂
  rw [leanVmSpec]
  erw [Spec.congr_D, Spec.bindNeverRet_D, Spec.congr_D]
  refine Or.inl ((Spec.bindD_none hs₀).2 ⟨?_, rfl⟩)
  refine (Spec.bindD_none hs₁).2 ?_
  rw [veSpec]
  refine (Spec.bindD_after (VerifierProgram.retSplit_of_after _ l₁ [e] hl₁)
    (List.cons_ne_nil _ _)).2 ?_
  apply (Spec.bindD_none hs₂).2
  have hex : AdmAt prog (verifierLayout prog s, ρ) := ⟨s, rfl, hg.2.1, hg.2.2⟩
  have hs' : hex.choose = s := verifierLayout_injective prog hex.choose_spec.1.symm
  rw [bodySpec_D O (frontIface prog input) moves_computedBytecodeValue _ hex]
  refine realSpec_D O prog input _ _ ?_ ?_
  · rw [hs']; exact hce
  · rw [hs', List.nil_append]; exact hpost

/-! ### The extractor -/

open Classical in
/-- The sizes and rate a history announced: the value `(verifierLayout prog s, ρ)` that
`readAnnouncedSizes` returned along a prefix of it (a classical choice; unique, `announced_eq`). -/
noncomputable def announced (hist : List Ev) : Option (Sizes × ℕ) :=
  if h : ∃ p : Sizes × ℕ, ∃ l₁, l₁ <+: hist ∧
      (readAnnouncedSizes (bytecodeWords prog)).after l₁ = some (.ret (verifierLayout prog p.1,
          p.2)) then
    some h.choose
  else none

/-- A program returns along at most one prefix of a history. -/
theorem ret_prefix_unique {α : Type} {p : VerifierProgram α} {l l' hist : List Ev} {a a' : α}
    (h1 : l <+: hist) (h2 : l' <+: hist) (ha : p.after l = some (.ret a))
    (ha' : p.after l' = some (.ret a')) : l = l' := by
  rcases le_total l.length l'.length with hlen | hlen
  · obtain ⟨t, rfl⟩ := List.prefix_of_prefix_length_le h1 h2 hlen
    have ht : t = [] := eq_of_after_ret ha (by rw [ha']; rfl)
    rw [ht, List.append_nil]
  · obtain ⟨t, rfl⟩ := List.prefix_of_prefix_length_le h2 h1 hlen
    have ht : t = [] := eq_of_after_ret ha' (by rw [ha]; rfl)
    rw [ht, List.append_nil]

/-- **The announced sizes are the sizes the run announced.** -/
theorem announced_eq {hist l₁ : List Ev} {a : Verifier.Layout × ℕ} {s : Sizes}
    (hpre : l₁ <+: hist) (hl₁ : (readAnnouncedSizes (bytecodeWords prog)).after l₁ = some (.ret a))
    (ha : a.1 = verifierLayout prog s) : announced prog hist = some (s, a.2) := by
  have hex : ∃ p : Sizes × ℕ, ∃ l₁, l₁ <+: hist ∧
      (readAnnouncedSizes (bytecodeWords prog)).after l₁ = some (.ret (verifierLayout prog p.1,
          p.2)) :=
    ⟨(s, a.2), l₁, hpre, by rw [hl₁, ← ha]⟩
  simp only [announced, hex, ↓reduceDIte, Option.some.injEq]
  obtain ⟨l', hl'pre, hl'⟩ := hex.choose_spec
  obtain rfl := ret_prefix_unique hl'pre hpre hl' hl₁
  rw [hl₁] at hl'
  simp only [Option.some.injEq, VerifierProgram.ret.injEq] at hl'
  have h1 : verifierLayout prog hex.choose.1 = verifierLayout prog s := by rw [← ha, hl']
  have h2 := verifierLayout_injective prog h1
  exact Prod.ext h2 (by rw [hl'])

open Classical in
/-- **The extractor.** From the cache `c` and the proof `π`: the extracted history of the
verifier's run, the sizes `s` and rate `ρ` it announced, and the stack's committed word `W₀`
(its first commitment); a candidate of `W₀` at level 0's threshold satisfying
`M3Holds (leanIsaInstance prog s) input`, if one exists. The candidate is a classical choice:
the extractor specifies what is extracted, with no claim of efficiency. -/
noncomputable def extractStack (c : KeccakCalls.QueryCache) (π : Proof) :
    Option (Σ s : Sizes, Column (leanIsaμ prog s)) :=
  let hist := extractedHistory (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s))
    (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
    (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π
  match announced prog hist, firstWord hist with
  | some (s, ρ), some W =>
    if hq : ∃ q ∈ Candidates (leanIsaμ prog s) ρ (O.thr₀ (leanIsaμ prog s) ρ) W,
        M3Holds (leanIsaInstance prog s) input q then
      some ⟨s, hq.choose⟩
    else none
  | _, _ => none

/-- **The extractor succeeds**: it returns admissible sizes and a stack satisfying the leanISA
relation. -/
def Extracted (c : KeccakCalls.QueryCache) (π : Proof) : Prop :=
  ∃ (s : Sizes) (q : Column (leanIsaμ prog s)), extractStack O prog input c π = some ⟨s, q⟩ ∧
    s.Admissible prog ∧ M3Holds (leanIsaInstance prog s) input q

/-! ### Accepted without extraction is doomed -/

/-- A stack read on equal variables is a candidate exactly when it is one. -/
theorem mem_candidates_castColumn {a b : ℕ} (e : a = b) (R : ℕ) (A : ℕ → ℕ → ℕ) (W : Word)
    (q : Column a) : castColumn e q ∈ Candidates b R (A b R) W ↔ q ∈ Candidates a R (A a R) W := by
  subst e
  simp [castColumn]

/-- **A good run's announced sizes and good candidate**: on a history along which the verifier
accepts and which is a good run, the sizes announced are admissible and some candidate of the
stack's word at level 0's threshold satisfies the relation. -/
theorem goodRun_cand {hist : List Ev}
    (hafter : (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).after hist =
      some (.ret true))
    (hG : stmtG O prog input hist) :
    ∃ s ρ W, s.Admissible prog ∧ announced prog hist = some (s, ρ) ∧ firstWord hist = some W ∧
      ∃ q ∈ Candidates (leanIsaμ prog s) ρ (O.thr₀ (leanIsaμ prog s) ρ) W,
        M3Holds (leanIsaInstance prog s) input q := by
  obtain ⟨r, m, m', rfl, hg, hret⟩ := after_bind_ret (leanVmProgramG_ret hafter)
  obtain ⟨rfl, hr1⟩ := after_ret_eq hret
  rw [List.append_nil] at hG ⊢
  -- The ghost's data: the announced value and the trace.
  have hg' := hg
  unfold leanVmProgramG at hg'
  obtain ⟨d, m₁, m₂, rfl, hd, hretd⟩ := after_bind_ret hg'
  obtain ⟨rfl, hrd⟩ := after_ret_eq hretd
  rw [verifyExecutionClaimsG] at hd
  obtain ⟨a, l₁, l₂, rfl, hl₁, hbody⟩ := after_bind_ret hd
  obtain ⟨tr, l₃, l₄, rfl, -, hrt⟩ := after_bind_ret hbody
  obtain ⟨rfl, hdt⟩ := after_ret_eq hrt
  have hrt' : r = (true, (a, tr)) := by rw [← hrd, ← hdt]
  obtain ⟨hadm, hT⟩ := hG (a, tr) (by rw [← hrt']; exact hg)
  obtain ⟨hlay, hs, hwadm⟩ := hadm.choose_spec
  have hwadm' : Whir.Admissible (μs prog hadm.choose) a.2 := by rw [μs, ← hlay]; exact hwadm
  obtain ⟨W, hW, q, hq, hnb⟩ := O.traceGood_cands hwadm' _ tr _ hT
  refine ⟨hadm.choose, a.2, W, hs,
    announced_eq prog (by rw [List.append_assoc]; exact List.prefix_append _ _) hl₁ hlay, hW,
    toI prog hadm.choose q, ?_, not_not.mp hnb⟩
  exact (mem_candidates_castColumn (stackLog_verifierLayout prog hadm.choose) a.2 O.thr₀ W q).2 hq

/-- **A good run is extracted**: on an accepted proof whose extracted history is a good run, the
announced sizes are admissible and a candidate of the stack's word satisfies the relation. -/
theorem extracted_of_goodRun {c : KeccakCalls.QueryCache} {π : Proof}
    (hv : Rom.verify (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s))
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π = some true)
    (hG : stmtG O prog input (extractedHistory (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s))
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π)) :
    Extracted O prog input c π := by
  obtain ⟨hafter, -⟩ := after_extractedHistory (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s)) hv
  obtain ⟨s, ρ, W, hs, hann, hfw, hq'⟩ := goodRun_cand O prog input hafter hG
  refine ⟨s, hq'.choose, ?_, hs, hq'.choose_spec.2⟩
  simp only [extractStack, hann, hfw, hq', ↓reduceDIte]

/-- **An accepted proof is doomed at the stack's root**: the prefix of the extracted history up to
the stack's root is a boundary at which the certificate's doom holds. -/
theorem doomedRun_of_verify {c : KeccakCalls.QueryCache} {π : Proof}
    (hv : Rom.verify (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s))
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π = some true) :
    DoomedRun (stmtCert O prog input) (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      π c := by
  set hist := extractedHistory (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s))
    (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
    (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π with hhist
  obtain ⟨hafter, hws⟩ := after_extractedHistory (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s)) hv
  rw [← hhist] at hafter hws
  -- The ghost's run: the announced sizes, the root, the rest.
  obtain ⟨u, m, m', hm, hve, -⟩ := after_bind_ret (leanVmProgramG_ret hafter)
  rw [leanVmProgramG] at hve
  obtain ⟨d, m₁, m₂, rfl, hve, -⟩ := after_bind_ret hve
  rw [verifyExecutionClaimsG] at hve
  obtain ⟨a, l₁, r, rfl, hl₁, hbody⟩ := after_bind_ret hve
  obtain ⟨tr, r₀, r₃, rfl, hbody, -⟩ := after_bind_ret hbody
  obtain ⟨lay, ρ⟩ := a
  obtain ⟨s, hg, hreads⟩ := good_of_readSizes hl₁
  obtain ⟨hlay, hs, hadm⟩ := hg
  simp only at hlay hadm
  subst hlay
  simp only [veBodyG, VerifierProgram.bind_eq] at hbody
  obtain ⟨v, r₁, r₂, rfl, hce, -⟩ := after_bind_ret hbody
  obtain ⟨level, rest, W', -, rfl⟩ := commitStack_after_ret hce
  set e := Ev.commit (levelHeight (verifierLayout prog s).stackLog level)
    (2 ^ level.fold) W' with he
  have hce' : (commitStack (μs prog s) ρ (verifierLayout prog s).stackLanes).after [e] =
      some (.ret ()) := by cases v; exact hce
  have hpre : l₁ ++ [e] <+: hist := by
    rw [hm]
    exact ⟨r₂ ++ r₃ ++ m₂ ++ m', by simp⟩
  -- The root's shape and word.
  have hcomm : commits (l₁ ++ [e]) = commits [e] := by
    rw [Compile.commits_append, hreads, commits_map_read, List.nil_append]
  have hwell : ∀ ht w W, e = Ev.commit ht w W → WellShaped w W := by
    intro ht w W hw
    refine hws ht w W ?_
    rw [hm, ← hw]
    simp
  have hshape : O.ShapeOK₀ (μs prog s) ρ (commits (l₁ ++ [e])) := by
    rw [hcomm]; exact O.shape_commitStack hadm hwell hce'
  have hdoom : RootDoom O prog s ρ (commits (l₁ ++ [e])) :=
    ⟨hshape, O.word₀ (commits (l₁ ++ [e])), O.shape_word hshape⟩
  exact ⟨l₁ ++ [e], hpre, by rw [he]; exact boundary_append_commit _ _ _ _,
    leanVmSpec_D_commit O prog input hl₁ ⟨rfl, hs, hadm⟩ hce' hdoom⟩


/-- **Accepted, and the extractor fails, is doomed and not a good run**: the prefix of the
extracted history up to the stack's root is a boundary at which the certificate's doom holds
(`doomedRun_of_verify`), and the extracted history is not a good run (`extracted_of_goodRun`). -/
theorem doomed_of_not_extracted {c : KeccakCalls.QueryCache} {π : Proof}
    (hv : Rom.verify (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s))
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π = some true)
    (hne : ¬ Extracted O prog input c π) :
    DoomedRun (stmtCert O prog input) (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      π c ∧
    ¬ stmtG O prog input (extractedHistory (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s))
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π) :=
  ⟨doomedRun_of_verify O prog input hv, fun hG ↦ hne (extracted_of_goodRun O prog input hv hG)⟩

end

end

end LeanVM.Protocol.EndToEnd.Sound
