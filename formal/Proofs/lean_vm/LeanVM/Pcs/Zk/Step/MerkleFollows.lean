module

public import LeanVM.Pcs.Zk.Step.MerkleWalk
public import LeanVM.Pcs.Complete.Levels
import LeanVM.Prover.Mle

/-!
# The honest prover's script follows the verifier's program until the program ends

`proveWhir_weakFollows`: the script `proveWhir` follows the program `verifyWhir` until the program
returns or fails (`WeakFollows`), whatever the claimed values are. In the random-oracle run the
out-of-domain point that `prove` computes again need not be that of `commit` (the simulated
permutation may answer another way after an inverse call), so the claimed values of an opening
need not be those of the table.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script stackWordFast)
open LeanPcs.Prover

open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Complete LeanVM.Prover

/-! ## A weak simulation that carries its results -/

/-- **The script follows the program until the program fails**, the results related by `R`: the
moves of the two are of one kind, a program that fails ends the obligation, and an opening is at
the rows of the committed matrix. A program that returns needs a script that returns. -/
def WF {α β : Type} (R : α → β → Prop) : Script α → VerifierProgram β → List (ℕ × Word) → Prop
  | _, .fail, _ => True
  | .ret a, .ret b, _ => R a b
  | .send x k, .read k', cs => WF R k (k' x) cs
  | .sample k, .sample k', cs => ∀ c, WF R (k c) (k' c) cs
  | .grind k, .grind _ k', cs => WF R k k' cs
  | .commit W k, .commit height _ _ k', cs => WF R k k' (cs ++ [(height, W)])
  | .query k, .query i ps k', cs => ∀ C, cs[i]? = some C →
    WF R (k (ps.map fun q ↦ C.2 (q % 2 ^ C.1))) (k' (ps.map fun q ↦ C.2 (q % 2 ^ C.1))) cs
  | _, _, _ => False

namespace WF

variable {α β γ δ : Type}

/-- A script that follows a program until it fails follows it until it ends. -/
theorem weak {R : α → β → Prop} : ∀ (S : Script α) (P : VerifierProgram β) (cs : List (ℕ × Word)),
    WF R S P cs → WeakFollows S P cs := by
  intro S
  induction S with
  | ret a => intro P cs h; cases P <;> simp_all [WF, WeakFollows]
  | send x k ih => intro P cs h; cases P <;> simp_all [WF, WeakFollows]
  | sample k ih => intro P cs h; cases P <;> simp_all [WF, WeakFollows]
  | grind k ih => intro P cs h; cases P <;> simp_all [WF, WeakFollows]
  | commit W k ih => intro P cs h; cases P <;> simp_all [WF, WeakFollows]
  | query k ih =>
    intro P cs h
    cases P <;> simp only [WF, WeakFollows] at h ⊢
    exact fun C hC ↦ ih _ _ _ (h C hC)

/-- **Simulations compose along `bind`.** -/
theorem bind {R : α → β → Prop} {R' : γ → δ → Prop} {F : α → Script γ} {G : β → VerifierProgram δ}
    (hk : ∀ a b, R a b → ∀ cs, WF R' (F a) (G b) cs) :
    ∀ (H : Script α) (P : VerifierProgram β) (cs : List (ℕ × Word)), WF R H P cs →
      WF R' (H.bind F) (P.bind G) cs := by
  intro H
  induction H with
  | ret a =>
    intro P cs h
    cases P <;> simp only [WF, VerifierProgram.bind] at h ⊢
    exact hk _ _ h _
  | send x k ih =>
    intro P cs h
    cases P <;> simp only [WF, Script.bind, VerifierProgram.bind] at h ⊢
    exact ih _ _ h
  | sample k ih =>
    intro P cs h
    cases P <;> simp only [WF, Script.bind, VerifierProgram.bind] at h ⊢
    exact fun c ↦ ih c _ _ (h c)
  | grind k ih =>
    intro P cs h
    cases P <;> simp only [WF, Script.bind, VerifierProgram.bind] at h ⊢
    exact ih _ _ h
  | commit W k ih =>
    intro P cs h
    cases P <;> simp only [WF, Script.bind, VerifierProgram.bind] at h ⊢
    exact ih _ _ h
  | query k ih =>
    intro P cs h
    cases P <;> simp only [WF, Script.bind, VerifierProgram.bind] at h ⊢
    exact fun C hC ↦ ih _ _ _ (h C hC)

/-- A weaker result relation. -/
theorem mono {R R' : α → β → Prop} (hR : ∀ a b, R a b → R' a b) (S : Script α)
    (P : VerifierProgram β) (cs : List (ℕ × Word)) (h : WF R S P cs) : WF R' S P cs := by
  have := bind (R := R) (R' := R') (F := Script.ret) (G := VerifierProgram.ret)
    (fun a b hab _ ↦ hR a b hab) S P cs h
  simpa [Script.bind_ret, VerifierProgram.bind_ret] using this

/-- A check that holds is met by stopping, one that fails ends the program. -/
theorem ret_require {R : α → Unit → Prop} {a : α} {c : Prop} [Decidable c] {cs : List (ℕ × Word)}
    (h : c → R a ()) : WF R (Script.ret a) (VerifierProgram.require c) cs := by
  by_cases hc : c <;> simp [VerifierProgram.require, hc, WF, h]

/-- A script that follows what comes after a check follows the check and what comes after. -/
theorem require_bind {R : α → β → Prop} {S : Script α} {c : Prop} [Decidable c]
    {G : Unit → VerifierProgram β} {cs : List (ℕ × Word)} (h : c → WF R S (G ()) cs) :
    WF R S ((VerifierProgram.require c).bind G) cs := by
  by_cases hc : c
  · simpa [VerifierProgram.require, hc] using h hc
  · simp [VerifierProgram.require, hc, VerifierProgram.bind]; cases S <;> simp [WF]

/-! ### The moves -/

/-- Sending a list meets reading as many scalars. -/
theorem sendList_readScalars : ∀ (xs : List E) (cs : List (ℕ × Word)),
    WF (fun _ b ↦ b = xs) (Script.sendList xs) (VerifierProgram.readScalars xs.length) cs
  | [], _ => by simp [WF, Script.sendList, VerifierProgram.readScalars]
  | x :: xs, cs => by
    simp only [Script.sendList, List.length_cons, VerifierProgram.readScalars,
      VerifierProgram.readScalar, VerifierProgram.bind_eq, VerifierProgram.bind, WF]
    rw [← Script.bind_ret (Script.sendList xs)]
    exact bind (fun _ b h _ ↦ by rw [h]; simp [WF]) _ _ _ (sendList_readScalars xs cs)

/-- Receiving a challenge meets sampling it. -/
theorem sampleE_sampleChallenge (cs : List (ℕ × Word)) :
    WF (fun a b ↦ a = b) Script.sampleE VerifierProgram.sampleChallenge cs := by
  simp [WF, Script.sampleE, VerifierProgram.sampleChallenge]

/-- Receiving `n` challenges meets sampling them. -/
theorem sampleN_sampleChallenges (cs : List (ℕ × Word)) :
    ∀ n, WF (fun a b ↦ a = b ∧ b.length = n) (Script.sampleN n)
      (VerifierProgram.sampleChallenges n) cs
  | 0 => by simp [WF, Script.sampleN, VerifierProgram.sampleChallenges]
  | n + 1 => by
    simp only [Script.sampleN, VerifierProgram.sampleChallenges]
    refine bind (fun a b h cs' ↦ ?_) _ _ _ (sampleE_sampleChallenge cs)
    subst h
    refine bind (fun a' b' h' cs'' ↦ ?_) _ _ _ (sampleN_sampleChallenges cs' n)
    simp [WF, h']

/-- Sending a scalar meets reading it. -/
theorem sendE_readScalar (x : E) (cs : List (ℕ × Word)) :
    WF (fun _ _ ↦ True) (Script.sendE x) VerifierProgram.readScalar cs := by
  simp [WF, Script.sendE, VerifierProgram.readScalar]

/-- Passing a proof of work meets checking it, a `0`-bit one being nothing on either side. -/
theorem grindBits_grindProofOfWork (bits : ℕ) (cs : List (ℕ × Word)) :
    WF (fun _ _ ↦ True) (Script.grindBits bits) (VerifierProgram.grindProofOfWork bits) cs := by
  by_cases h : bits = 0 <;> simp [WF, Script.grindBits, VerifierProgram.grindProofOfWork, h]

/-- Committing a matrix meets reading its commitment. -/
theorem commitS_readCommitment (W : Word) (ht w r : ℕ) (cs : List (ℕ × Word)) :
    WF (fun _ _ ↦ True) (Script.commitS W) (VerifierProgram.readCommitment ht w r) cs := by
  simp [WF, Script.commitS, VerifierProgram.readCommitment]

/-- Receiving rows meets an opening. -/
theorem queryS_queryOpenings (i : ℕ) (ps : List ℕ) (cs : List (ℕ × Word)) :
    WF (fun a b ↦ a = b) Script.queryS (VerifierProgram.queryOpenings i ps) cs := by
  simp [WF, Script.queryS, VerifierProgram.queryOpenings]

/-- The script of a program that only samples and grinds follows it. -/
theorem follow_of_samplesOnly [Inhabited β] {Q : β → Prop} :
    ∀ (P : VerifierProgram β), Follows.SamplesOnly Q P → ∀ cs : List (ℕ × Word),
      WF (fun a b ↦ a = b) (Script.follow P) P cs
  | .ret _, _, _ => rfl
  | .sample k, h, cs => fun c ↦ follow_of_samplesOnly (k c) (h c) cs
  | .grind _ k, h, cs => follow_of_samplesOnly k h cs
  | .fail, h, _ | .read _, h, _ | .commit _ _ _ _, h, _ | .query _ _ _, h, _ => h.elim

end WF

/-! ## The fold rounds -/

/-- The query sampler only samples. -/
private theorem samplesOnly_sampleQueriesAux (depth : ℕ) : ∀ (fuel rem : ℕ),
    Follows.SamplesOnly (fun _ : List ℕ ↦ True) (sampleQueriesAux depth fuel rem)
  | 0, rem => by simp [sampleQueriesAux, Follows.SamplesOnly]
  | fuel + 1, rem => by
    by_cases h0 : rem = 0
    · simp [sampleQueriesAux, h0, Follows.SamplesOnly]
    · simp only [sampleQueriesAux, h0, ite_false, VerifierProgram.bind_eq,
        VerifierProgram.pure_eq, VerifierProgram.sampleChallenge, VerifierProgram.bind]
      intro c
      refine Follows.samplesOnly_bind (fun b _ ↦ ?_) _ (samplesOnly_sampleQueriesAux depth fuel _)
      trivial

/-- A round polynomial's message of two scalars meets the verifier's reading of it, whatever the
claim. -/
theorem wf_roundPoly (m : List E) (hm : m.length = 2) (claim : E) (cs : List (ℕ × Word)) :
    WF (fun _ _ ↦ True) (Script.sendList m) (sumcheckRoundPoly 3 claim none) cs := by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hm
  simp [WF, Script.sendList, sumcheckRoundPoly, VerifierProgram.readScalar,
    VerifierProgram.readScalars, VerifierProgram.bind_eq, VerifierProgram.bind]

/-- The two scalars of a round's message. -/
theorem length_wire_prodRound (st : Array E × Array E) : (wire none (prodRound st)).length = 2 := by
  simp [wire, length_prodRound]

theorem size_foldPairsA_half {n M : ℕ} (c : E) (t : Array E) (ht : t.size = 2 ^ (n + 1) * M) :
    (foldPairsA c t).size = 2 ^ n * M := by
  simp only [foldPairsA, Array.size_ofFn, ht, pow_succ]
  rw [mul_comm (2 ^ n) 2, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]

/-- **The fold rounds follow the verifier's until it ends**, from any claim on tables of
`2^n · M` entries: `n` rounds, each with its grind, end at tables of `M` entries. -/
theorem wf_groundFoldRounds (bits : ℕ) : ∀ (n M : ℕ) (w g : Array E) (claim : E),
    w.size = 2 ^ n * M → g.size = 2 ^ n * M → ∀ cs : List (ℕ × Word),
    WF (fun (a : Array E × Array E) (b : List E × E) ↦ a.1.size = M ∧ a.2.size = M ∧
        b.1.length = n)
      (groundFoldRounds bits n w g) (LeanPcs.foldRounds bits n claim) cs
  | 0, M, w, g, claim, hw, hg, cs => by
    simp_all [groundFoldRounds, LeanPcs.foldRounds, WF]
  | n + 1, M, w, g, claim, hw, hg, cs => by
    unfold groundFoldRounds LeanPcs.foldRounds
    simp only [Script.bind_eq, VerifierProgram.bind_eq]
    refine WF.bind (fun _ _ _ cs₁ ↦ ?_) _ _ _
      (wf_roundPoly _ (length_wire_prodRound (w, g)) claim cs)
    refine WF.bind (fun _ _ _ cs₂ ↦ ?_) _ _ _ (WF.grindBits_grindProofOfWork bits cs₁)
    refine WF.bind (fun c c' h cs₃ ↦ ?_) _ _ _ (WF.sampleE_sampleChallenge cs₂)
    subst h
    simp only [prodFold]
    rw [← Script.bind_ret (groundFoldRounds bits n (foldPairsA c w) (foldPairsA c g))]
    refine WF.bind (fun a b h cs₄ ↦ ?_) _ _ _
      (wf_groundFoldRounds bits n M (foldPairsA c w) (foldPairsA c g) _
        (size_foldPairsA_half c w hw) (size_foldPairsA_half c g hg) cs₃)
    obtain ⟨pt, fin⟩ := b
    exact ⟨h.1, h.2.1, by simpa using h.2.2⟩

/-- **The product sumcheck follows the verifier's until it ends**, from any claim on tables of
`2^n · M` entries. -/
theorem wf_prodSumcheck : ∀ (n M : ℕ) (w g : Array E) (claim : E),
    w.size = 2 ^ n * M → g.size = 2 ^ n * M → ∀ cs : List (ℕ × Word),
    WF (fun _ _ ↦ True) (sumcheckBy prodRound prodFold (List.replicate n none) (w, g))
      (sumcheck claim 3 (List.replicate n none)) cs
  | 0, M, w, g, claim, _, _, cs => by simp [sumcheckBy, sumcheck, WF]
  | n + 1, M, w, g, claim, hw, hg, cs => by
    simp only [List.replicate_succ, sumcheckBy, sumcheck, VerifierProgram.bind_eq]
    refine WF.bind (fun _ _ _ cs₁ ↦ ?_) _ _ _
      (wf_roundPoly _ (length_wire_prodRound (w, g)) claim cs)
    refine WF.bind (fun c c' h cs₂ ↦ ?_) _ _ _ (WF.sampleE_sampleChallenge cs₁)
    subst h
    refine WF.bind (fun _ _ _ cs₃ ↦ ?_) _ _ _
      (wf_prodSumcheck n M _ _ _ (size_foldPairsA_half c w hw) (size_foldPairsA_half c g hg) cs₂)
    simp [WF]

/-! ## The levels -/

/-- **The honest levels follow the verifier's until it ends**, from any state of the verifier, on
tables of `2^mu` entries. -/
theorem wf_levels (μ lf : ℕ) (B : List E → E) :
    ∀ (levels : List Level) (index mu : ℕ) (w p : Array E) (sv : WhirState),
      LeanPcs.Complete.ladderOK mu levels = true → w.size = 2 ^ mu → p.size = 2 ^ mu →
      sv.alphas.length + mu = μ → ∀ cs : List (ℕ × Word),
      WF (fun _ _ ↦ True) (LeanPcs.Prover.levelsA mu levels w p) (LeanPcs.whirLevels μ lf B index levels sv) cs
  | [], _, _, _, _, _, hok, _, _, _, _ => by simp [LeanPcs.Complete.ladderOK] at hok
  | ⟨level, bits⟩ :: rest, index, mu, w, p, sv, hok, hw, hp, hlen, cs => by
    obtain ⟨h1, h30⟩ := LeanPcs.Complete.ladderOK_cons hok
    dsimp only at h1 h30
    set κ := mu - level.fold with hκ
    have hsplit : 2 ^ mu = 2 ^ level.fold * 2 ^ κ := by rw [← pow_add, hκ, Nat.add_sub_cancel' h1]
    unfold LeanPcs.Prover.levelsA LeanPcs.whirLevels
    simp only [Script.bind_eq, VerifierProgram.bind_eq]
    refine WF.bind (fun a b h cs₁ ↦ ?_) _ _ _
      (wf_groundFoldRounds bits level.fold (2 ^ κ) w p sv.claim (by rw [hw, hsplit])
        (by rw [hp, hsplit]) cs)
    obtain ⟨w', p'⟩ := a
    obtain ⟨αs, claim'⟩ := b
    obtain ⟨hw', hp', hl⟩ := h
    dsimp only at hw' hp' hl
    have hmu : μ - (sv.alphas ++ αs).length = κ := by simp only [List.length_append]; omega
    simp only [hmu]
    cases rest with
    | nil =>
      dsimp only
      have hplen : p'.toList.length = 2 ^ κ := by simp [hp']
      rw [← hplen]
      refine WF.bind (fun _ _ _ cs₂ ↦ ?_) _ _ _ (WF.sendList_readScalars p'.toList cs₁)
      refine WF.bind (fun _ _ _ cs₃ ↦ ?_) _ _ _ (WF.grindBits_grindProofOfWork _ cs₂)
      refine WF.bind (fun _ _ _ cs₄ ↦ ?_) _ _ _
        (WF.follow_of_samplesOnly _ (samplesOnly_sampleQueriesAux _ _ _) cs₃)
      refine WF.bind (fun _ _ _ cs₅ ↦ ?_) _ _ _ (WF.queryS_queryOpenings _ _ cs₄)
      refine WF.require_bind fun _ ↦ ?_
      simp only [foldRoundsA, Script.bind_assoc, Script.ret_bind]
      refine WF.bind (fun _ b _ cs₆ ↦ ?_) _ _ _
        (wf_prodSumcheck κ 1 w' p' _ (by simp [hw']) (by simp [hp']) cs₅)
      exact WF.require_bind fun _ ↦ trivial
    | cons next rest' =>
      obtain ⟨next, nextBits⟩ := next
      dsimp only
      have hok' : LeanPcs.Complete.ladderOK κ (⟨next, nextBits⟩ :: rest') = true := by
        rw [LeanPcs.Complete.ladderOK] at hok
        simp only [Bool.and_eq_true] at hok
        exact hok.2
      refine WF.bind (fun _ _ _ cs₂ ↦ ?_) _ _ _ (WF.commitS_readCommitment _ _ _ _ cs₁)
      refine WF.bind (fun z z' h cs₃ ↦ ?_) _ _ _ (WF.sampleN_sampleChallenges cs₂ κ)
      obtain ⟨rfl, hz⟩ := h
      refine WF.bind (fun _ _ _ cs₄ ↦ ?_) _ _ _ (WF.sendE_readScalar _ cs₃)
      refine WF.bind (fun _ _ _ cs₅ ↦ ?_) _ _ _ (WF.grindBits_grindProofOfWork _ cs₄)
      refine WF.bind (fun _ _ _ cs₆ ↦ ?_) _ _ _
        (WF.follow_of_samplesOnly _ (samplesOnly_sampleQueriesAux _ _ _) cs₅)
      refine WF.bind (fun _ _ _ cs₇ ↦ ?_) _ _ _ (WF.sampleE_sampleChallenge cs₆)
      refine WF.bind (fun _ _ _ cs₈ ↦ ?_) _ _ _ (WF.queryS_queryOpenings _ _ cs₇)
      have he : (eqTable z).size = 2 ^ κ := by rw [size_eqTable, hz]
      have hT := fun qs ws ↦ size_queryTableA (by omega : κ ≤ 64) qs ws
      refine wf_levels μ lf B _ (index + 1) κ _ _ _ hok' ?_ hp' ?_ cs₈
      · rw [size_glued _ _ _ _ (by rw [hw', he]) (by rw [hw', hT]), hw']
      · rw [glueLevel_eq]; simp only [List.length_append]; omega

/-- **The honest prover's script follows the verifier's program until the program ends**, on a
valid shape, for the claims at points of `n` coordinates, whether their values hold of the table
or not. The matrix committed is the first word of the table. -/
theorem proveWhir_weakFollows {shape : Shape} (hvalid : shape.Valid) {first : Level}
    {rest : List Level} (hl : ladder shape.n shape.logInvRate = some (first :: rest))
    (words : Vector K (2 ^ shape.n)) (point oodPoint : List E) (_hp : point.length = shape.n)
    (_ho : oodPoint.length = shape.n) (value oodValue : E) :
    WeakFollows (proveWhir (first :: rest) shape.n words.toArray point oodPoint)
      (verifyWhir (first :: rest) shape.n point value oodPoint oodValue)
      [(levelHeight shape.n first.whir, stackWordFast shape.n shape.logInvRate words.toArray)] := by
  obtain ⟨first', rest', hl', -, -, hok, -⟩ := LeanPcs.Complete.exists_ladder hvalid
  obtain ⟨rfl, rfl⟩ := List.cons.inj (Option.some.inj (hl.symm.trans hl'))
  refine WF.weak _ _ _ (R := fun _ _ ↦ True) ?_
  unfold proveWhir verifyWhir
  simp only [Script.bind_eq, VerifierProgram.bind_eq]
  refine WF.bind (fun e _ _ cs ↦ ?_) _ _ _ (WF.sampleE_sampleChallenge _)
  refine wf_levels _ _ _ _ 0 shape.n _ _ _ hok ?_ ?_ (by simp) _
  · unfold basisTableA; split <;> simp
  · simp [stackTableA]

end LeanPcs.Zk

end
