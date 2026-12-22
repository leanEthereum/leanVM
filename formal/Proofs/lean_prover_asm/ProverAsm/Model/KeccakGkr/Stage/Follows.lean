module

public import ProverAsm.Model.KeccakGkr.Open.Open
public import ProverAsm.Script.Agree
public import Spec.Prover.Keccak

/-!
# The Keccak reduction's honest prover follows the verifier until it fails

`followsUpTo_keccakProveRet`: the statement's honest prover of the Keccak reduction, returning its
opening (`keccakProveRet`, `keccakProve` with the opening `openProveRet`), makes the moves
`verifyKeccak` reads until it fails, and where it returns it returns the verifier's opening. No
check of the verifier need pass: only the number of each round's coefficients matters
(`length_packRound`, `length_posRound`, `length_openRound`, `length_gCoeffs`). The pieces:

* `followsUpTo_readScalars`, `followsUpTo_sampleN`: reads beside sends, samples beside samples;
* `followsUpTo_sumcheck`: the verifier's `sumcheck` beside a stateful prover `sumcheckBy` whose
  rounds have `count` coefficients, the challenges the same, an invariant of the state kept;
  `sumcheck_append`: a sumcheck over two runs of rounds is one after the other;
* `followsUpTo_layer`, `followsUpTo_layers`: a layer, the layers, returning the verifier's claim.
-/

namespace ProverAsm.Model.KeccakGkr.Stage

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open LeanVM.Protocol.Compile
open LeanVM.Prover.Script (FollowsUpTo)

@[expose] public section

/-! ## Coefficient counts -/

theorem length_addCoeffs : ∀ a b : List E, (addCoeffs a b).length = max a.length b.length
  | [], b => by simp [addCoeffs]
  | _ :: _, [] => by simp [addCoeffs]
  | _ :: a, _ :: b => by
    simp only [addCoeffs, List.length_cons, length_addCoeffs a b]
    omega

theorem length_sumCoeffs (k n : Nat) (v : Nat → List E) (h : ∀ i, (v i).length ≤ k) :
    (sumCoeffs k n v).length = k := by
  unfold sumCoeffs
  have : ∀ (l : List Nat) (acc : List E), acc.length = k →
      (l.foldl (fun acc i ↦ addCoeffs acc (v i)) acc).length = k := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons i l ih =>
      intro acc hacc
      exact ih _ (by rw [length_addCoeffs, hacc]; have := h i; omega)
  exact this _ _ (List.length_replicate ..)

theorem length_packRound (κ : E) (w : Array E) (st : PackState) : (packRound κ w st).length = 3 :=
  length_sumCoeffs _ _ _ fun _ ↦ by
    simp only [scaleCoeffs, List.length_map]
    rw [length_sumCoeffs _ _ _ fun _ ↦ by simp [chiCoeffs]]

theorem length_posRound (κ : E) (st : PosState) : (posRound κ st).length = 4 :=
  length_sumCoeffs _ _ _ fun _ ↦ by
    simp only [mulLine, length_addCoeffs, scaleCoeffs, List.length_map, List.length_cons,
      chiCoeffs, List.length_nil]
    omega

theorem length_prodRound (st : Array E × Array E) : (prodRound st).length = 3 :=
  length_sumCoeffs _ _ _ fun _ ↦ by simp

theorem length_openRound (st : OpenState) : (openRound st).length = 3 := by
  unfold openRound scaleCoeffs
  rw [List.length_map]
  have : ∀ (l : List (Array E × Array E)) (acc : List E), acc.length = 3 →
      (l.foldl (fun acc p ↦ addCoeffs acc (prodRound p)) acc).length = 3 := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons p l ih =>
      intro acc hacc
      exact ih _ (by rw [length_addCoeffs, hacc, length_prodRound]; rfl)
  exact this _ _ (List.length_replicate ..)

theorem length_gCoeffs (P : Nat) (masks : Array (Array Nat)) (point w : List E) :
    (gCoeffs P masks point w).length = productBits := by
  simp only [gCoeffs, List.length_map, List.length_range]
  rfl

/-! ## Reads and samples -/

/-- **Reads beside the sends of `xs`**, then `k` of what was read beside `S`. -/
theorem followsUpTo_readScalars {β γ : Type} {R : β → γ → Prop} :
    ∀ (xs : List E) {k : List E → VerifierProgram β} {S : Script γ}, FollowsUpTo R (k xs) S →
      FollowsUpTo R ((VerifierProgram.readScalars xs.length).bind k)
        ((Script.sendList xs).bind fun _ ↦ S)
  | [], _, _, h => h
  | x :: xs, k, S, h => by
    show FollowsUpTo R (.read fun y ↦ (((VerifierProgram.readScalars xs.length).bind
      fun ys ↦ .ret (y :: ys)).bind k)) (.send x ((Script.sendList xs).bind fun _ ↦ S))
    refine .read x ?_
    rw [Script.vbind_assoc]
    exact followsUpTo_readScalars xs (k := fun ys ↦ k (x :: ys)) h

/-- **Samples beside samples**, the same challenges. -/
theorem followsUpTo_sampleN : ∀ n : Nat,
    FollowsUpTo (fun a b ↦ b = a) (VerifierProgram.sampleChallenges n) (Script.sampleN n)
  | 0 => .ret rfl
  | n + 1 => by
    show FollowsUpTo _ (.sample fun x ↦ (VerifierProgram.sampleChallenges n).bind
      fun xs ↦ .ret (x :: xs)) (.sample fun x ↦ (Script.sampleN n).bind fun xs ↦ .ret (x :: xs))
    exact .sample fun x ↦ (followsUpTo_sampleN n).bind fun a b h ↦ .ret (by rw [h])

/-- A `require` fails or passes on. -/
theorem followsUpTo_require {β γ : Type} {R : β → γ → Prop} {c : Prop} [Decidable c]
    {k : Unit → VerifierProgram β} {S : Script γ} (h : c → FollowsUpTo R (k ()) S) :
    FollowsUpTo R ((VerifierProgram.require c).bind k) S := by
  unfold VerifierProgram.require
  split
  · exact h ‹c›
  · exact .fail S

/-! ## Sumchecks -/

/-- A round's message beside its wire. -/
theorem followsUpTo_roundPoly {β γ : Type} {R : β → γ → Prop} (count : Nat) (hc : 2 ≤ count)
    (claim : E) (mode : Option E) (c : List E) (hlen : c.length = count)
    {k : List E → VerifierProgram β} {S : Script γ} (h : ∀ msg, FollowsUpTo R (k msg) S) :
    FollowsUpTo R ((sumcheckRoundPoly count claim mode).bind k)
      ((Script.sendList (wire mode c)).bind fun _ ↦ S) := by
  cases mode with
  | none =>
    obtain ⟨c0, c1, rest, rfl⟩ : ∃ c0 c1 rest, c = c0 :: c1 :: rest := by
      match c with
      | [] => simp at hlen; omega
      | [_] => simp at hlen; omega
      | c0 :: c1 :: rest => exact ⟨c0, c1, rest, rfl⟩
    have hrest : rest.length = count - 2 := by simp at hlen; omega
    show FollowsUpTo R (.read fun x ↦ (((VerifierProgram.readScalars (count - 2)).bind
      fun tail ↦ .ret (x :: (claim + sumE tail) :: tail)).bind k))
      (.send c0 ((Script.sendList rest).bind fun _ ↦ S))
    refine .read c0 ?_
    rw [Script.vbind_assoc, ← hrest]
    exact followsUpTo_readScalars rest (h _)
  | some e =>
    have hrest : (c.drop 1).length = count - 1 := by simp [hlen]
    show FollowsUpTo R (((VerifierProgram.readScalars (count - 1)).bind
      fun tail ↦ .ret ((claim + e * sumE tail) :: tail)).bind k)
      ((Script.sendList (c.drop 1)).bind fun _ ↦ S)
    rw [Script.vbind_assoc, ← hrest]
    exact followsUpTo_readScalars _ (h _)

/-- **The verifier's sumcheck beside a stateful prover** whose rounds have `count` coefficients:
the same challenges, and an invariant `I` of the state that every fold keeps. -/
theorem followsUpTo_sumcheck {σ : Type} (round : σ → List E) (fold : σ → E → σ) (count : Nat)
    (hc : 2 ≤ count) (hlen : ∀ st, (round st).length = count) (I : σ → Prop)
    (hI : ∀ st c, I st → I (fold st c)) :
    ∀ (modes : List (Option E)) (claim : E) (st : σ), I st →
      FollowsUpTo (fun a b ↦ b.1 = a.1 ∧ I b.2) (sumcheck claim count modes)
        (sumcheckBy round fold modes st)
  | [], _, _, h => .ret ⟨rfl, h⟩
  | mode :: modes, claim, st, h => by
    show FollowsUpTo _ ((sumcheckRoundPoly count claim mode).bind fun msg ↦
      (VerifierProgram.sample VerifierProgram.ret).bind fun ch ↦
        (sumcheck (polyEval msg ch) count modes).bind fun r ↦ .ret (ch :: r.1, r.2))
      ((Script.sendList (wire mode (round st))).bind fun _ ↦ Script.sampleE.bind fun c ↦
        (sumcheckBy round fold modes (fold st c)).bind fun r ↦ .ret (c :: r.1, r.2))
    refine followsUpTo_roundPoly count hc claim mode _ (hlen st) fun msg ↦ ?_
    refine .sample fun ch ↦ ?_
    exact (followsUpTo_sumcheck round fold count hc hlen I hI modes _ _ (hI st ch h)).bind
      fun a b hab ↦ .ret ⟨by rw [hab.1], hab.2⟩

/-- **A sumcheck over two runs of rounds** is one after the other, the challenges joined. -/
theorem sumcheck_append (count : Nat) :
    ∀ (l₁ l₂ : List (Option E)) (claim : E),
      sumcheck claim count (l₁ ++ l₂) = (sumcheck claim count l₁).bind fun r ↦
        (sumcheck r.2 count l₂).bind fun r' ↦ .ret (r.1 ++ r'.1, r'.2)
  | [], l₂, claim => by
    show _ = (sumcheck claim count l₂).bind fun r' ↦ .ret ([] ++ r'.1, r'.2)
    simp only [List.nil_append]
    exact (Script.vbind_ret _).symm
  | mode :: l₁, l₂, claim => by
    show (sumcheckRoundPoly count claim mode).bind (fun msg ↦
      (VerifierProgram.sample VerifierProgram.ret).bind fun ch ↦
        (sumcheck (polyEval msg ch) count (l₁ ++ l₂)).bind fun r ↦ .ret (ch :: r.1, r.2)) =
      ((sumcheckRoundPoly count claim mode).bind fun msg ↦
        (VerifierProgram.sample VerifierProgram.ret).bind fun ch ↦
          (sumcheck (polyEval msg ch) count l₁).bind fun r ↦ .ret (ch :: r.1, r.2)).bind _
    rw [Script.vbind_assoc]
    refine congrArg _ (funext fun msg ↦ ?_)
    rw [Script.vbind_assoc]
    refine congrArg VerifierProgram.sample (funext fun ch ↦ ?_)
    show (sumcheck (polyEval msg ch) count (l₁ ++ l₂)).bind _ = (((sumcheck (polyEval msg ch)
      count l₁).bind fun r ↦ .ret (ch :: r.1, r.2)).bind _)
    rw [sumcheck_append count l₁ l₂, Script.vbind_assoc, Script.vbind_assoc]
    refine congrArg _ (funext fun r ↦ ?_)
    show _ = (sumcheck r.2 count l₂).bind _
    rw [Script.vbind_assoc]
    refine congrArg _ (funext fun r' ↦ ?_)
    rfl

/-! ## A layer -/

/-- **A layer's honest prover follows the verifier's layer until it fails**, returning the
verifier's next claim. -/
theorem followsUpTo_layer (col : Nat → K) (P d : Nat) (claim : KeccakClaim) :
    FollowsUpTo (fun a b ↦ b = a) (verifyKeccakLayer (P + 4) d claim) (layerProve col P d claim) := by
  unfold verifyKeccakLayer layerProve
  rw [← length_gCoeffs P (layerMasks col P (11 - d)) claim.point claim.weights]
  refine followsUpTo_readScalars _ ?_
  refine followsUpTo_require fun _ ↦ ?_
  refine .sample fun t ↦ ?_
  refine (followsUpTo_sumcheck _ packFold 3 (by decide) (length_packRound _ _) (fun _ ↦ True)
    (fun _ _ _ ↦ trivial) _ _ _ trivial).bind fun a pk hpk ↦ ?_
  obtain ⟨point, value⟩ := a
  obtain ⟨hpk, -⟩ := hpk
  refine (followsUpTo_sumcheck _ posFold 4 (by decide) (length_posRound _) (fun _ ↦ True)
    (fun _ _ _ ↦ trivial) _ _ _ trivial).bind fun a ps hps ↦ ?_
  obtain ⟨localPoint, value'⟩ := a
  obtain ⟨hps, -⟩ := hps
  refine followsUpTo_readScalars [_, _, _] ?_
  refine followsUpTo_require fun _ ↦ ?_
  refine .sample fun beta ↦ .ret ?_
  simp only at hpk hps
  subst hpk hps
  simp only [batchWeights, eqTable_eq, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]

/-- **The honest layers follow the verifier's layers until it fails**, returning its claim. -/
theorem followsUpTo_layers (col : Nat → K) (P : Nat) :
    ∀ (ds : List Nat) (claim : KeccakClaim),
      FollowsUpTo (fun a b ↦ b = a) (keccakLayers (P + 4) ds claim) (layersProve col P ds claim)
  | [], _ => .ret rfl
  | d :: ds, claim => by
    show FollowsUpTo _ ((verifyKeccakLayer (P + 4) d claim).bind fun c ↦ keccakLayers (P + 4) ds c)
      ((layerProve col P d claim).bind fun c ↦ layersProve col P ds c)
    exact (followsUpTo_layer col P d claim).bind fun a b h ↦ h ▸ followsUpTo_layers col P ds a

/-! ## The reduction -/


/-- **`keccakProve` returning its opening**: the same moves, the opening `openProveRet`'s. -/
def keccakProveRet (col : Nat → K) (P : Nat) (inst : List E) (output inputs : List E × E) :
    Script Opening :=
  (Script.sampleN keccakSegmentBits).bind fun segment ↦
  let committedW :=
    slotWeightOf (eqKernel segment) output.1.toArray 1 (keccakSegments - 1)
  let iw := inputSlotWeights inputs.1
  let blockW (o z : Nat) : E := (iw.getD o #[]).getD z 0
  let eq := eqTable inst
  let committedSums := LeanVM.Prover.KeccakGkr.stepSums col (P + 4) committedW
  let committed := sumRange (2 ^ (P + 4)) fun x ↦ eq.getD x 0 * committedSums.getD x 0
  (Script.sendE committed).bind fun _ ↦
  let first := keccakFirstClaim inst segment output committed
  (layersProve col P (List.range' 0 12) first).bind fun claim ↦
  Script.sampleE.bind fun gamma ↦
  openProveRet col P claim eq committedSums committedW blockW gamma

/-- **The Keccak reduction's honest prover follows `verifyKeccak` until it fails**, and where it
returns, it returns the verifier's opening: the step then slot challenges, and the slices. -/
theorem followsUpTo_keccakProveRet (col : Nat → K) (P : Nat) (inst : List E)
    (output inputs : List E × E) :
    FollowsUpTo (fun r o ↦ o = ⟨r.1, r.2⟩) (verifyKeccak (P + 4) inst output inputs)
      (keccakProveRet col P inst output inputs) := by
  unfold verifyKeccak keccakProveRet
  refine (followsUpTo_sampleN _).bind fun seg seg' h ↦ ?_
  subst h
  refine .read _ ?_
  rw [List.range_eq_range']
  refine (followsUpTo_layers col P _ _).bind fun claim claim' h ↦ ?_
  subst h
  refine .sample fun gamma ↦ ?_
  simp only [Script.vret_bind]
  unfold openProveRet
  rw [List.replicate_add, sumcheck_append, Script.vbind_assoc']
  refine (followsUpTo_sumcheck openRound openFold 3 (by decide) length_openRound (fun _ ↦ True)
    (fun _ _ _ ↦ trivial) _ _ _ trivial).bind fun a y hy ↦ ?_
  obtain ⟨hy, -⟩ := hy
  rw [Script.vbind_assoc]
  dsimp only
  refine (followsUpTo_sumcheck openRound openFold 3 (by decide) length_openRound
    (fun st ↦ st.pairs.length = 64) (fun st c h ↦ by simp [openFold, h]) _ _ _
    ?hinit).bind fun a' x hx ↦ ?_
  case hinit => simp
  obtain ⟨hx, hlen⟩ := hx
  simp only [Script.vret_bind]
  have hk : kBits = (x.2.pairs.map fun p ↦ p.2.getD 0 0).length := by
    rw [List.length_map, hlen]; rfl
  show FollowsUpTo _ ((VerifierProgram.readScalars kBits).bind _) _
  rw [hk]
  refine followsUpTo_readScalars _ ?_
  refine followsUpTo_require fun _ ↦ .ret ?_
  rw [hy, hx]

end

end ProverAsm.Model.KeccakGkr.Stage
