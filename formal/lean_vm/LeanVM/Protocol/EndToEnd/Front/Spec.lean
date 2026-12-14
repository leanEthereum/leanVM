/-
  LeanVM.Protocol.EndToEnd.Front.Spec

  The front phases composed: the bus, the table sumcheck, the public input and the Keccak
  reduction, from the commitment's doom on a candidate set of at most `L ≤ 2^12` stacks to
  `FrontPost`, every group within `2^-128`; the root's OOD sample's error within `2^-128`.
-/

module

public import LeanVM.Protocol.EndToEnd.Front.TableFidLeanIsa
public import LeanVM.Protocol.EndToEnd.Front.KeccakBridge
public import LeanVM.Protocol.EndToEnd.Front.PubPhase
public import LeanVM.Protocol.EndToEnd.Front.RingFidelity
public import LeanVM.Protocol.EndToEnd.Front.CommitDoom
public import LeanVM.Protocol.EndToEnd.Sound.Returns
public import LeanVM.Protocol.Compile.SpecRules.Grind

/-!
# The front phases

The program after the stack's root and before ring switching is `frontProg`: the bus phase with its
bytecode check, the table sumcheck, the public input and the Keccak reduction, returning the column
claims left and `q_keccak`'s point and slices. The root's out-of-domain sample before it leaves at
most one candidate of the root's list (`OodBind`, its error within `2^-128` by `oodError_le`);
`frontSpecAt` holds for any candidate set `S` of at most `L ≤ 2^12` stacks (level 0's list bound),
so for that one. It composes the phases' specifications on `S`, each group charged per
candidate:

1. the bus phase and the table sumcheck (`busTableSpec_leanIsa`), from the commitment's doom read
   on the candidates `toI '' S` to the table seam (`TablePost`); the lead is the fingerprint
   challenges' `L · 2^μ_bus / |E|`;
2. at the table sumcheck's point (`tablePost_pubPre`), the public input (`pubPhaseSpec`), whose
   challenge is one group with the Keccak phase's batching challenges and segment challenge
   (`pubLead L = 9L/|E|`);
3. the Keccak reduction (`keccakPhaseSpec`), ending in `KeccakOut`: no candidate meets the claims
   left with true slices, which is `FrontPost`. Its slices are followed by ring switching's group,
   the follower's lead `T`.

Every group's error is `N/|E|` with `N ≤ 2^64` (`div_card_le_εmsg`): the fingerprint challenges'
`N = L · 2^μ_bus ≤ 2^12 · 2^41` (`μBus_le_of_admissible`) is the largest (`frontErrors`).
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd.Sound (RetOK retOK_busTable retOK_publicInputPhase)
open scoped ENNReal NNReal

@[expose] public section

/-! ## The program and its postcondition -/

/-- The front phases after the stack's root: the bus, the table sumcheck, the public input and the
Keccak reduction, returning the column claims left, and the point and slices of `q_keccak`. -/
def frontProg (ev : List K → List E → E → VerifierProgram Unit) (layout : Verifier.Layout)
    (publicInput : Digest256) : VerifierProgram (List Verifier.ColumnClaim × List E × List E) := do
  let bus ← verifyBusBalanceEv ev layout
  let claims ← tablePhaseClaims layout bus
  let publicClaims ← publicInputPhase layout publicInput
  keccakPhaseClaims layout (claims ++ publicClaims)

section Sizes

variable (prog : LeanIsaProgram) (s : Sizes)

/-- `q_keccak`'s offset on the verifier's layout. -/
abbrev qkOff : ℕ := (blocks prog s).offset (keccakBlock prog s)

/-- **After the front phases**: the point and slices have their lengths, the claims fit the
opening, and no candidate of `S` meets the column claims with true slices. -/
def FrontPost (S : Set (Column (verifierLayout prog s).stackLog))
    (r : List Verifier.ColumnClaim × List E × List E) (_ : List Ev) : Prop :=
  r.2.1.length = s.τ 5 + 6 ∧ r.2.2.length = 64 ∧ r.1.length ≤ maxStackedClaims - 2 ∧
    ∀ q ∈ S, ¬ (ColumnClaimsHold (verifierLayout prog s) r.1 q ∧
      ∀ i : Fin 64, sliceExt (s.τ 5) (qkAt (qkOff prog s) q) r.2.1 i = r.2.2.getD i 0)

end Sizes

/-! ## Errors within `2^-128` -/

/-- An error `N/|E|` with `N ≤ 2^64` is within `εmsg = 2^-128`. -/
theorem div_card_le_εmsg {N : ℕ} (hN : N ≤ 2 ^ 64) : (N : ℝ≥0∞) / Fintype.card E ≤ εmsg := by
  have hN' : (N : ℝ≥0∞) ≤ 2 ^ 64 := by exact_mod_cast hN
  rw [Protocol.card_E, εmsg, securityBits, Nat.cast_pow, Nat.cast_ofNat, ← ENNReal.inv_pow]
  calc (N : ℝ≥0∞) / 2 ^ 192 ≤ 2 ^ 64 / 2 ^ 192 := by gcongr
    _ = 2 ^ 64 / (2 ^ 64 * 2 ^ 128) := by rw [← pow_add]
    _ = (2 ^ 128)⁻¹ := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp) (by simp), mul_comm ((2 : ℝ≥0∞) ^ 64)⁻¹,
          mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

/-- `εmsg < 1`. -/
theorem εmsg_lt_one : εmsg < 1 := by
  rw [εmsg]
  exact pow_lt_one₀ (by positivity) (ENNReal.inv_lt_one.mpr (by norm_num)) (by decide)

/-- **The root's OOD error is within `2^-128`** on a list of at most `2^12` stacks:
`C(L, 2)·μ ≤ 2^24·30 ≤ 2^64`. -/
theorem oodError_le {L μ : ℕ} (hL : L ≤ 2 ^ 12) (hμ : μ ≤ Whir.maxLogStack) :
    oodError L μ ≤ εmsg := by
  rw [oodError]
  refine div_card_le_εmsg ?_
  calc L.choose 2 * μ ≤ L ^ 2 * Whir.maxLogStack := Nat.mul_le_mul (Nat.choose_le_pow L 2) hμ
    _ ≤ (2 ^ 12) ^ 2 * Whir.maxLogStack := by gcongr
    _ ≤ 2 ^ 64 := by simp only [Whir.maxLogStack]; norm_num

theorem oodError_lt_one {L μ : ℕ} (hL : L ≤ 2 ^ 12) (hμ : μ ≤ Whir.maxLogStack) :
    oodError L μ < 1 :=
  (oodError_le hL hμ).trans_lt εmsg_lt_one

/-- `c/|E|` in `ℝ≥0∞`, from `ℝ≥0` over `Nat.card`. -/
theorem coe_div_natCard_E (c : ℕ) :
    ((((c : ℝ≥0) / (Nat.card E : ℝ≥0) : ℝ≥0)) : ℝ≥0∞) = (c : ℝ≥0∞) / Fintype.card E := by
  rw [Nat.card_eq_fintype_card, ENNReal.coe_div (by simp [Protocol.card_E]), ENNReal.coe_natCast,
    ENNReal.coe_natCast]

/-- `c/|E|` in `ℝ≥0∞`. -/
theorem coe_overE_E (c : ℕ) : ((overE c : ℝ≥0) : ℝ≥0∞) = (c : ℝ≥0∞) / Fintype.card E := by
  rw [overE, ENNReal.coe_div (by simp [Protocol.card_E]), ENNReal.coe_natCast, ENNReal.coe_natCast]

/-- `a · (b/|E|) = (a·b)/|E|`. -/
theorem mul_div_card (a b : ℕ) :
    (a : ℝ≥0∞) * ((b : ℝ≥0∞) / Fintype.card E) = ((a * b : ℕ) : ℝ≥0∞) / Fintype.card E := by
  rw [Nat.cast_mul, mul_div_assoc]

theorem div_card_add (a b : ℕ) :
    (a : ℝ≥0∞) / Fintype.card E + (b : ℝ≥0∞) / Fintype.card E =
      ((a + b : ℕ) : ℝ≥0∞) / Fintype.card E := by
  rw [ENNReal.div_add_div_same, Nat.cast_add]

theorem roundError_eq (L d : ℕ) : roundError L d = ((L * d : ℕ) : ℝ≥0∞) / Fintype.card E := by
  rw [roundError, coe_div_natCard_E, mul_div_card]

theorem lambdaError_eq (L : ℕ) : lambdaError L = ((L * 2 : ℕ) : ℝ≥0∞) / Fintype.card E := by
  rw [lambdaError, coe_div_natCard_E, mul_div_card]

theorem unitError_eq (L : ℕ) : unitError L = (L : ℝ≥0∞) / Fintype.card E := by
  rw [unitError, ENNReal.div_eq_inv_mul, mul_comm]

theorem errE_eq (L d : ℕ) : (L : ℝ≥0∞) * KeccakGkr.errE d = ((L * d : ℕ) : ℝ≥0∞) / Fintype.card E := by
  rw [KeccakGkr.errE, ← div_eq_mul_inv, mul_div_card]

/-- The Keccak phase's lead: the batching challenges and the segment challenge. -/
noncomputable abbrev keccakLead (L : ℕ) : ℝ≥0∞ := (L : ℝ≥0∞) * KeccakGkr.errE 8

/-- The public input's lead: its challenge, then the Keccak phase's lead, one group. -/
noncomputable abbrev pubLead (L : ℕ) : ℝ≥0∞ := (L : ℝ≥0∞) * ((overE 1 : ℝ≥0) : ℝ≥0∞) + keccakLead L

theorem pubLead_eq (L : ℕ) : pubLead L = ((L * 9 : ℕ) : ℝ≥0∞) / Fintype.card E := by
  rw [pubLead, keccakLead, coe_overE_E, mul_div_card, errE_eq, div_card_add]
  congr 2
  ring

/-! ## The bus's depth -/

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

/-! ## The errors -/

section Errors

variable {prog : LeanIsaProgram} {s : Sizes} {L : ℕ}

/-- `x = N/|E|` with `N ≤ 2^64` is within `εmsg`. -/
theorem le_εmsg {x : ℝ≥0∞} {N : ℕ} (hx : x = (N : ℝ≥0∞) / Fintype.card E) (hN : N ≤ 2 ^ 64) :
    x ≤ εmsg :=
  hx ▸ div_card_le_εmsg hN

/-- **The front phases' errors on at most `L ≤ 2^12` candidates**, each within `2^-128`; the
largest, the fingerprint challenges', is `L · 2^μ_bus / |E| ≤ 2^53/|E|`. -/
theorem frontErrors (hs : s.Admissible prog) (hL : L ≤ 2 ^ 12) :
    abError (leanIsaInstance prog s) L < 1 ∧ abError (leanIsaInstance prog s) L + 0 ≤ εmsg ∧
    roundError L 4 ≤ εmsg ∧ interpLead L 2 (lambdaError L) ≤ εmsg ∧
    lambdaError L + 0 ≤ εmsg ∧ roundError 1 2 + 0 ≤ εmsg ∧ roundError L 3 ≤ εmsg ∧
    pubLead L ≤ εmsg ∧
    xiError (leanIsaInstance prog s) L + sumcheckLead
      (List.replicate ((verifierLayout prog s).tableLogHeights.foldl max 0) none) (pubLead L) ≤
        εmsg ∧
    (L : ℝ≥0∞) * KeccakGkr.errE 92 ≤ εmsg ∧ (L : ℝ≥0∞) * KeccakGkr.errE 3 ≤ εmsg ∧
    (L : ℝ≥0∞) * KeccakGkr.errE 2 + (L : ℝ≥0∞) * KeccakGkr.errE 2 ≤ εmsg := by
  have hab : abError (leanIsaInstance prog s) L =
      ((L * 2 ^ (leanIsaInstance prog s).μBus : ℕ) : ℝ≥0∞) / Fintype.card E := by
    rw [abError, coe_overE_E, mul_div_card]
  have hμ : L * 2 ^ (leanIsaInstance prog s).μBus ≤ 2 ^ 64 :=
    (Nat.mul_le_mul hL (Nat.pow_le_pow_right (by norm_num) (μBus_le_of_admissible hs))).trans
      (by norm_num)
  have habε : abError (leanIsaInstance prog s) L ≤ εmsg := le_εmsg hab hμ
  refine ⟨habε.trans_lt εmsg_lt_one, by rwa [add_zero], le_εmsg (roundError_eq L 4) (by omega),
    ?_, ?_, ?_, le_εmsg (roundError_eq L 3) (by omega), le_εmsg (pubLead_eq L) (by omega), ?_,
    le_εmsg (errE_eq L 92) (by omega), le_εmsg (errE_eq L 3) (by omega), ?_⟩
  · rw [interpLead_eq, Nat.cast_two, unitError_eq, lambdaError_eq, ← Nat.cast_two,
      mul_div_card, div_card_add]
    exact le_εmsg rfl (by omega)
  · rw [add_zero]; exact le_εmsg (lambdaError_eq L) (by omega)
  · rw [add_zero]; exact le_εmsg (roundError_eq 1 2) (by norm_num)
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
    rw [add_zero, xiError, coe_div_natCard_E, mul_div_card,
      show (leanIsaInstance prog s).B = 2 from sumcheckB_leanIsa prog s]
    exact le_εmsg rfl (by omega)
  · rw [errE_eq, div_card_add]; exact le_εmsg rfl (by omega)

end Errors

/-! ## The composition -/

section Front

variable {prog : LeanIsaProgram} (input : PublicInput) {s : Sizes}
  {S : Set (Column (verifierLayout prog s).stackLog)} {L : ℕ}

variable (prog s S) in
/-- The candidates as oracles of the instance, whatever the word. -/
def candsS : Word → Set (∀ i, TheOracle (leanIsaInstance prog s) i) :=
  fun _ ↦ (fun q ↦ fun _ ↦ toI prog s q) '' S

variable (prog s S) in
/-- The candidates on the stack, whatever the history. -/
abbrev CS : List Ev → Set (Column (verifierLayout prog s).stackLog) := fun _ ↦ S

theorem candsS_finite (hS : S.Finite) (W : Word) : (candsS prog s S W).Finite := hS.image _

theorem candsS_ncard (hS : S.Finite) (hSL : S.ncard ≤ L) (W : Word) :
    (candsS prog s S W).ncard ≤ L :=
  (Set.ncard_image_le hS).trans hSL

/-- **The Keccak phase, to `FrontPost`**, for at most `203` claims, its slices followed by a group
of lead `T`. -/
noncomputable def keccakPart (hs : s.Admissible prog) (hSL : S.ncard ≤ L) (hL : L ≤ 2 ^ 12)
    {T : ℝ≥0∞} (hT : T ≤ εmsg) (claims : List Verifier.ColumnClaim) (hcl : claims.length ≤ 203) :
    Spec (keccakPhaseClaims (verifierLayout prog s) claims) (KeccakPre prog s (CS prog s S) claims)
      (FrontPost prog s S) εmsg (keccakLead L) T :=
  have he := frontErrors (prog := prog) (s := s) hs hL
  (Sound.Spec.retInv (keccakPhaseSpec prog s (CS prog s S) (fun _ _ _ ↦ rfl) (L₀ := L) (fun _ ↦ hSL) hT
      he.2.2.2.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.2.2.2.2 claims)
    (fun r ↦ r.1.length ≤ claims.length) (retOK_keccakPhase _ claims)).mono (fun _ h ↦ h)
    (fun r h ⟨⟨⟨hpl, hsl⟩, hD⟩, hlen⟩ ↦ by
      refine ⟨hpl, hsl, by simp only [maxStackedClaims]; omega, fun q hq hG ↦ hD q hq ⟨hG.1, ?_⟩⟩
      refine ⟨hpl, hsl, fun i hi ↦ ?_⟩
      have := (hG.2 ⟨i, hi⟩).symm
      rw [qkOf_eq_qkAt, placement_qkeccak]
      exact this)
    le_rfl le_rfl le_rfl

/-- The digest's two halves are the public input's two memory words. -/
theorem digestHalves_publicInputDigest (input : PublicInput) :
    digestHalves (publicInputDigest input) = (input.word0, input.word1) := by
  simp [digestHalves, publicInputDigest, PublicInput.word0, PublicInput.word1, K.ofLane_lane]

/-- The public input's claims are on the memory columns, so on no virtual column. -/
theorem pub_not_virtual (layout : Verifier.Layout) (publicInput : Digest256) :
    RetOK (fun pc : List Verifier.ColumnClaim ↦ pc.length ≤ 3 ∧
      ∀ c ∈ pc, c.column ∉ keccakVirtualColumns) (publicInputPhase layout publicInput) := by
  refine fun l a h ↦ ⟨retOK_publicInputPhase _ _ l a h, ?_⟩
  have hcols : RetOK (fun pc : List Verifier.ColumnClaim ↦
      ∀ c ∈ pc, c.column ∈ [memory0, memory1, memory2]) (publicInputPhase layout publicInput) := by
    rw [publicInputPhase_eq]
    exact Sound.RetOK.bind_true fun _ ↦ Sound.RetOK.ret fun c hc ↦
      Claims.zipWith_columns _ _ _ id c hc
  intro c hc hm
  have hmem := hcols l a h c hc
  have hv : ∀ v ∈ keccakVirtualColumns, 116 ≤ v := by decide +kernel
  simp only [memory0, memory1, memory2, List.mem_cons, List.not_mem_nil, or_false] at hmem
  have := hv _ hm
  omega

open Classical in
/-- **The public input, then the Keccak phase**, after at most `209` claims of the table phase,
holding the virtual claims at the low coordinates of the point `pt`: the public challenge, then
the Keccak phase's batching and segment challenges, one group of lead `pubLead L`. -/
noncomputable def pubPart (hs : s.Admissible prog) (hSL : S.ncard ≤ L) (hL : L ≤ 2 ^ 12)
    {T : ℝ≥0∞} (hT : T ≤ εmsg) (cl : List Verifier.ColumnClaim) (hcl : cl.length ≤ 209)
    (pt : Vector E (leanIsaInstance prog s).τmax) :
    Spec ((Verifier.publicInputPhase (verifierLayout prog s) (publicInputDigest input)).bind
        fun pc ↦ keccakPhaseClaims (verifierLayout prog s) (cl ++ pc))
      (fun h ↦ VirtAt s cl pt.toList ∧
        PubPre prog s (verifierLayout prog s) (CS prog s S) (toI prog s) (WireHolds prog s) cl
          input pt h)
      (FrontPost prog s S) εmsg (pubLead L) T :=
  if hv : VirtAt s cl pt.toList then
    ((Sound.Spec.retInv (pubPhaseSpec prog s (verifierLayout prog s) (CS prog s S) (toI prog s)
        (WireHolds prog s) cl input pt (pubLayoutHyp_verifierLayout prog s)
        (digestHalves_publicInputDigest input) (fun _ _ _ ↦ rfl) (L₀ := L) (fun _ ↦ hSL)
        (εmax := εmsg) (T := keccakLead L))
      _ (pub_not_virtual _ _)).mono
      (Pre' := fun h ↦ VirtAt s cl pt.toList ∧
        PubPre prog s (verifierLayout prog s) (CS prog s S) (toI prog s) (WireHolds prog s) cl
          input pt h)
      (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun pc ↦
      if hpc : pc.length ≤ 3 ∧ ∀ c ∈ pc, c.column ∉ keccakVirtualColumns then
        (keccakPart hs hSL hL hT (cl ++ pc) (by rw [List.length_append]; have := hpc.1; omega)).mono
          (fun _ hp ↦ keccakPre_of prog s (CS prog s S) (by simp)
            (fun j hj ↦ (hv j hj).imp fun _ h ↦ List.mem_append_left _ h) hp.1)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hpc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hv hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **The front phases**, from the commitment's doom on a finite set `S` of at most `L ≤ 2^12`
candidates to `FrontPost`, their last move followed by a group of lead `T ≤ 2^-128` (ring
switching's with the opening's `λ`). The lead is the fingerprint challenges', within
`2^-128`. -/
noncomputable def frontSpecAt (hs : s.Admissible prog) (hS : S.Finite) (hSL : S.ncard ≤ L)
    (hL : L ≤ 2 ^ 12) {T : ℝ≥0∞} (hT : T ≤ εmsg) :
    Spec (frontProg computedBytecodeValue (verifierLayout prog s) (publicInputDigest input))
      (fun h ↦ (∃ W, firstWord h = some W) ∧
        ∀ q ∈ S, ¬ M3Holds (leanIsaInstance prog s) input (toI prog s q))
      (FrontPost prog s S) εmsg εmsg T :=
  have he := frontErrors (prog := prog) (s := s) hs hL
  Spec.congr (by simp only [frontProg, VerifierProgram.bind_eq, VerifierProgram.bind_assoc]) <|
    ((Sound.Spec.retInv (busTableSpec_leanIsa prog s input (fl := some (keccakRegion prog s))
        (candsS prog s S) (candsS_finite hS) (candsS_ncard hS hSL) he.1 he.2.2.1
        he.2.2.2.1 he.2.2.2.2.1 he.2.2.2.2.2.1 he.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.1
        he.2.2.2.2.2.2.2.2.1)
      (fun cl ↦ cl.length ≤ 209) (fun l a h ↦ retOK_busTable _ _ l a h)).mono
      (Pre' := fun h ↦ (∃ W, firstWord h = some W) ∧
        ∀ q ∈ S, ¬ M3Holds (leanIsaInstance prog s) input (toI prog s q))
      (fun _ hp ↦ by
        obtain ⟨⟨W, hW⟩, hd⟩ := hp
        exact ⟨W, hW, by rintro _ ⟨q, hq, rfl⟩ hin; exact hd q hq hin⟩)
      (fun _ _ h ↦ h) le_rfl he.2.1 le_rfl).bind' fun cl ↦
    if hcl : cl.length ≤ 209 then
      (Spec.exPre fun pt ↦ pubPart input hs hSL hL hT cl hcl pt).mono
        (fun h hp ↦ tablePost_pubPre prog s (candsS prog s S) input (CS prog s S)
          (fun _ q hq _ _ ↦ ⟨q, hq, rfl⟩) cl h hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hcl hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Front

end
end LeanVM.Protocol.EndToEnd.Front
