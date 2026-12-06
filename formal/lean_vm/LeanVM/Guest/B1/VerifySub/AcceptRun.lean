/-
  LeanVM.Guest.B1.VerifySub.AcceptRun

  From a child's acceptance by the deferring verifier to runs of its prefix and of its stacked
  opening.
-/

module

public import LeanVM.Guest.B1.VerifySub.RunId
public import LeanVM.Guest.B1.Common.Bytes
public import LeanVM.Guest.AcceptableChild
public import LeanVM.Protocol.WithHashBridge
public import LeanVM.Protocol.Verifier.WhirTarget
public import LeanVM.Protocol.Verifier.Claims
public import LeanVM.Protocol.WithHash
public import LeanVM.Guest.B1.Whir.Split
public import LeanVM.Guest.B1.Tables.RunF
public import LeanVM.Guest.B1.VerifySub.Split
public import LeanVM.Protocol.Verifier.KeccakPack

/-!
# Phases without commitments

`NoCommit p`: on every path, `p` has no `commit` and no `query` step (`NoCommitA`,
`Common/Bytes.lean`). It is closed under `bind`
(`NoCommit.bind`), and a carried run of such a program keeps the roots and the openings and runs
on any (`NoCommitA.runT_any`), so a deployed run of it is a run between grounds on the words it
reads (`runsG_of_runId`). Every phase of the deferring verifier before its stacked opening but the
stack's commitment is one: the announced sizes, the out-of-domain sample, the bus's challenges,
its GKR (`Tables.gkrPhase`), the bus's rest, the table sumcheck and the public input
(`Tables.tablesSeg`), the Keccak reduction (`keccakPhaseClaims`) and the ring switch.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **No `commit` and no `query` on any path.** Irreducible: unfolding it on a large program would
evaluate the program. -/
@[irreducible] def NoCommit {α : Type} (p : VerifierProgram α) : Prop := NoCommitA p

theorem noCommit_iff {α : Type} (p : VerifierProgram α) : NoCommit p ↔ NoCommitA p := by
  unfold NoCommit; rfl

theorem NoCommit.bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : NoCommit p) (hf : ∀ a, NoCommit (f a)) : NoCommit (p.bind f) :=
  (noCommit_iff _).2 (NoCommitA.bind ((noCommit_iff _).1 hp) fun a ↦ (noCommit_iff _).1 (hf a))

/-! ## Carried runs without commitments -/

/-- **A carried run without commitments keeps the roots and the openings, and runs on any.** -/
theorem NoCommitA.runT_any {α : Type} (p : VerifierProgram α) : NoCommitA p →
    ∀ (st : Tables.TSt) (a : α) (st' : Tables.TSt), Tables.runT p st = some (a, st') →
      st'.roots = st.roots ∧ st'.openings = st.openings ∧ ∀ O2 R2,
        Tables.runT p { st with openings := O2, roots := R2 } =
          some (a, { st' with openings := O2, roots := R2 }) := by
  induction p with
  | ret b =>
    intro _ st a st' h
    simp only [Tables.runT, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, fun _ _ ↦ rfl⟩
  | fail => intro _ st a st' h; simp [Tables.runT] at h
  | read k ih =>
    intro hp st a st' h
    obtain ⟨s, g, stream, os, R⟩ := st
    match stream, g, h with
    | [], _, h => simp [Tables.runT] at h
    | _ :: _, some _, h => simp [Tables.runT] at h
    | x :: xs, none, h =>
      obtain ⟨h1, h2, h3⟩ := ih x (hp x) ⟨s.absorb x dsObserve, none, xs, os, R⟩ a st' h
      exact ⟨h1, h2, fun O2 R2 ↦ h3 O2 R2⟩
  | sample k ih =>
    intro hp st a st' h
    obtain ⟨s, g, stream, os, R⟩ := st
    cases g with
    | some c =>
      obtain ⟨h1, h2, h3⟩ := ih c (hp c) ⟨s, none, stream, os, R⟩ a st' h
      exact ⟨h1, h2, fun O2 R2 ↦ h3 O2 R2⟩
    | none =>
      obtain ⟨h1, h2, h3⟩ := ih _ (hp _) ⟨s.squeeze.2, none, stream, os, R⟩ a st' h
      exact ⟨h1, h2, fun O2 R2 ↦ h3 O2 R2⟩
  | grind b k ih =>
    intro hp st a st' h
    obtain ⟨s, g, stream, os, R⟩ := st
    match stream, g, h with
    | [], _, h => simp [Tables.runT] at h
    | _ :: _, some _, h => simp [Tables.runT] at h
    | n :: xs, none, h =>
      simp only [Tables.runT] at h ⊢
      split at h
      · rename_i hpow
        simp only [hpow, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := ih hp _ a st' h
        exact ⟨h1, h2, fun O2 R2 ↦ h3 O2 R2⟩
      · simp at h
  | commit _ _ _ _ _ => intro hp; exact hp.elim
  | query _ _ _ _ => intro hp; exact hp.elim

/-- **A deployed run without commitments is a run between grounds** on the words it reads, from
the carried state of the sponge it starts from to the carried state of the one it ends with. -/
theorem runsG_of_runId {α : Type} {p : VerifierProgram α} (hp : NoCommit p) {s : Fs}
    {g : Option E} {sp : Sponge} (hs : Tables.TCar s g sp) {T : List E}
    {O : List (List Opening)} {R : List (Digest256 × ℕ × ℕ × ℕ)} {a : α} {t : TypedState}
    (h : runId p ⟨sp, T, O, R⟩ = some (a, t)) :
    ∃ xs, T = xs ++ t.stream ∧ t.openings = O ∧ t.roots = R ∧
      Tables.RunsG p s g xs a (Tables.fsOfT t.sponge) t.sponge.ground := by
  have hT := Tables.runT_of_runId p ⟨s, g, T, O, R⟩ sp hs a t h
  obtain ⟨hR, hO, hany⟩ := NoCommitA.runT_any p ((noCommit_iff _).1 hp) _ a _ hT
  obtain ⟨pre, opre, hs1, ho1, hf⟩ := Tables.runT_frame p _ a _ hT
  simp only at hR hO hs1 ho1
  have hopre : opre = [] := by
    have := congrArg List.length ho1
    rw [List.length_append, hO] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hopre
  refine ⟨pre, hs1, hO, hR, fun sp2 hs2 rest os roots ↦ ?_⟩
  have e1 := hf rest O
  simp only [List.nil_append] at e1
  obtain ⟨-, -, e2⟩ := NoCommitA.runT_any p ((noCommit_iff _).1 hp) _ a _ e1
  have e3 := e2 os roots
  obtain ⟨sp', hc, hr⟩ := Tables.runId_of_runT p _ sp2 hs2 a _ e3
  exact ⟨sp', hc, hr⟩

/-! ## The primitives -/

theorem noCommit_ret {α : Type} (a : α) : NoCommit (VerifierProgram.ret a) :=
  (noCommit_iff _).2 trivial

theorem noCommit_fail {α : Type} : NoCommit (VerifierProgram.fail : VerifierProgram α) :=
  (noCommit_iff _).2 trivial

theorem noCommit_readE : NoCommit VerifierProgram.readScalar := (noCommit_iff _).2 fun _ ↦ trivial

theorem noCommit_sampleE : NoCommit VerifierProgram.sampleChallenge :=
  (noCommit_iff _).2 fun _ ↦ trivial

theorem noCommit_grind (bits : ℕ) : NoCommit (VerifierProgram.grindProofOfWork bits) := by
  unfold VerifierProgram.grindProofOfWork
  split
  · exact noCommit_ret _
  · exact (noCommit_iff _).2 trivial

theorem noCommit_readN : ∀ n, NoCommit (VerifierProgram.readScalars n)
  | 0 => noCommit_ret _
  | n + 1 => by
    simp only [VerifierProgram.readScalars, VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    refine NoCommit.bind noCommit_readE fun _ ↦ ?_
    refine NoCommit.bind (noCommit_readN n) fun _ ↦ ?_
    exact noCommit_ret _

theorem noCommit_sampleN : ∀ n, NoCommit (VerifierProgram.sampleChallenges n)
  | 0 => noCommit_ret _
  | n + 1 => by
    simp only [VerifierProgram.sampleChallenges, VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    refine NoCommit.bind noCommit_sampleE fun _ ↦ ?_
    refine NoCommit.bind (noCommit_sampleN n) fun _ ↦ ?_
    exact noCommit_ret _

theorem noCommit_require (c : Prop) [Decidable c] : NoCommit (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  split
  · exact noCommit_ret _
  · exact noCommit_fail

theorem noCommit_liftOption {α : Type} (o : Option α) : NoCommit (liftOption o) := by
  cases o
  · exact noCommit_fail
  · exact noCommit_ret _

/-- A search for `NoCommit` through binds, the primitives, matches and `if`s. -/
macro "nc" : tactic => `(tactic| repeat (first
  | (refine NoCommit.bind ?_ fun _ ↦ ?_)
  | exact noCommit_ret _
  | exact noCommit_readE
  | exact noCommit_sampleE
  | exact noCommit_grind _
  | exact noCommit_readN _
  | exact noCommit_sampleN _
  | exact noCommit_require _
  | exact noCommit_liftOption _
  | exact noCommit_fail
  | (simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq])
  | split
  | (intro _)))

theorem noCommit_sumcheckRoundPoly (count : ℕ) (claim : E) (e : Option E) :
    NoCommit (sumcheckRoundPoly count claim e) := by
  cases e <;> (unfold sumcheckRoundPoly; nc)

theorem noCommit_sumcheck (claim : E) (count : ℕ) : ∀ eqs : List (Option E),
    NoCommit (sumcheck claim count eqs) := by
  intro eqs
  induction eqs generalizing claim with
  | nil => exact noCommit_ret _
  | cons e eqs ih =>
    unfold sumcheck
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    refine NoCommit.bind (noCommit_sumcheckRoundPoly _ _ _) fun _ ↦ ?_
    refine NoCommit.bind noCommit_sampleE fun _ ↦ ?_
    exact NoCommit.bind (ih _) fun _ ↦ noCommit_ret _

/-! ## The phases -/

theorem noCommit_readSizes (bytecode : List K) : NoCommit (readAnnouncedSizes bytecode) := by
  unfold readAnnouncedSizes
  nc

theorem noCommit_readOod (μ : ℕ) : NoCommit (readOod μ) := by
  unfold readOod
  nc

theorem noCommit_busChallenges (d : ℕ) : NoCommit (busChallenges d) := by
  unfold busChallenges
  nc

theorem noCommit_gkrStep (step : ℕ) (last : Bool) (s : GkrState) :
    NoCommit (gkrStep step last s) := by
  unfold gkrStep
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  refine NoCommit.bind (noCommit_grind _) fun _ ↦ ?_
  refine NoCommit.bind noCommit_sampleE fun _ ↦ ?_
  refine NoCommit.bind (noCommit_sumcheck _ _ _) fun _ ↦ ?_
  nc

theorem noCommit_gkrLayers : ∀ (n : ℕ) (s : GkrState), NoCommit (gkrLayers n s)
  | 0, _ => noCommit_ret _
  | 1, s => by
    unfold gkrLayers
    simp only [VerifierProgram.bind_eq]
    exact NoCommit.bind (noCommit_gkrStep _ _ _) fun _ ↦ noCommit_gkrLayers 0 _
  | n + 2, s => by
    unfold gkrLayers
    split
    · simp only [VerifierProgram.bind_eq]
      exact NoCommit.bind (noCommit_gkrStep _ _ _) fun _ ↦ noCommit_gkrLayers (n + 1) _
    · simp only [VerifierProgram.bind_eq]
      exact NoCommit.bind (noCommit_gkrStep _ _ _) fun _ ↦ noCommit_gkrLayers n _

theorem noCommit_gkrPhase (depth : ℕ) : NoCommit (Tables.gkrPhase depth) := by
  unfold Tables.gkrPhase verifyGkrGrandProducts
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq, VerifierProgram.bind_assoc]
  refine NoCommit.bind noCommit_readE fun _ ↦ NoCommit.bind noCommit_readE fun _ ↦ ?_
  refine NoCommit.bind (noCommit_gkrLayers _ _) fun _ ↦ ?_
  nc

theorem noCommit_tableTerms (cP fP point : List E) :
    ∀ (rows : List (Table × ℕ × List Form × E)) (cursor : ℕ) (final : E)
      (claims : List ColumnClaim), NoCommit (tableTermsClaims cP fP point rows cursor final claims)
  | [], _, _, _ => noCommit_ret _
  | (table, height, forms, weight) :: rest, cursor, final, claims => by
    unfold tableTermsClaims
    simp only [VerifierProgram.bind_eq]
    exact NoCommit.bind (noCommit_readN _) fun _ ↦ noCommit_tableTerms cP fP point rest _ _ _

theorem noCommit_tablePhase (layout : Layout) (bus : BusResult) :
    NoCommit (tablePhaseClaims layout bus) := by
  unfold tablePhaseClaims tableSumcheckClaims
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq, VerifierProgram.bind_assoc]
  refine NoCommit.bind (noCommit_grind _) fun _ ↦ ?_
  refine NoCommit.bind noCommit_sampleE fun _ ↦ ?_
  refine NoCommit.bind (noCommit_sumcheck _ _ _) fun _ ↦ ?_
  refine NoCommit.bind (noCommit_tableTerms _ _ _ _ _ _ _) fun _ ↦ ?_
  nc

theorem noCommit_bytecodeShare (weights low : List E) : NoCommit (bytecodeShare weights low) := by
  unfold bytecodeShare
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  refine NoCommit.bind noCommit_readE fun _ ↦ ?_
  refine NoCommit.bind (noCommit_sumcheck _ _ _) fun _ ↦ ?_
  nc

theorem noCommit_busRest (L : Layout) (weights : List E) (beta : E) (point tv : List E) :
    NoCommit (Tables.busRest noCheck L weights beta point tv) := by
  unfold Tables.busRest
  simp only [noCheck, VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  refine NoCommit.bind (noCommit_readN _) fun _ ↦ ?_
  refine NoCommit.bind noCommit_readE fun _ ↦ ?_
  refine NoCommit.bind noCommit_readE fun _ ↦ ?_
  refine NoCommit.bind (noCommit_bytecodeShare _ _) fun _ ↦ ?_
  nc

theorem noCommit_publicInputPhase (layout : Layout) (pi : Digest256) :
    NoCommit (publicInputPhase layout pi) := by
  unfold publicInputPhase
  nc

theorem noCommit_tablesSeg (L : Layout) (pi : Digest256) (weights : List E) (beta : E)
    (point tv : List E) : NoCommit (Tables.tablesSeg noCheck L pi weights beta point tv) := by
  unfold Tables.tablesSeg
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  refine NoCommit.bind (noCommit_busRest _ _ _ _ _) fun _ ↦ ?_
  refine NoCommit.bind (noCommit_tablePhase _ _) fun _ ↦ ?_
  refine NoCommit.bind (noCommit_publicInputPhase _ _) fun _ ↦ ?_
  exact noCommit_ret _

theorem noCommit_verifyBusBalance (layout : Layout) : NoCommit (verifyBusBalance layout) := by
  rw [verifyBusBalance_split]
  exact NoCommit.bind (noCommit_require _) fun _ ↦ NoCommit.bind (noCommit_grind _) fun _ ↦
    NoCommit.bind (noCommit_sampleN _) fun _ ↦ NoCommit.bind noCommit_sampleE fun _ ↦
    NoCommit.bind (noCommit_gkrPhase _) fun _ ↦ noCommit_busRest _ _ _ _ _

theorem noCommit_keccakPackRounds : ∀ (rs : List E) (value : E),
    NoCommit (keccakPackRounds rs value)
  | [], _ => noCommit_ret _
  | r :: rs, value => by
    unfold keccakPackRounds
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    refine NoCommit.bind (noCommit_sumcheckRoundPoly _ _ _) fun _ ↦ ?_
    refine NoCommit.bind noCommit_sampleE fun _ ↦ ?_
    exact NoCommit.bind (noCommit_keccakPackRounds rs _) fun _ ↦ noCommit_ret _

theorem noCommit_verifyKeccakLayer (logSteps step : ℕ) (claim : KeccakClaim) :
    NoCommit (verifyKeccakLayer logSteps step claim) := by
  rw [verifyKeccakLayer_packed]
  unfold verifyKeccakLayerPacked
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  refine NoCommit.bind (noCommit_readN _) fun _ ↦ ?_
  refine NoCommit.bind (noCommit_require _) fun _ ↦ ?_
  refine NoCommit.bind (noCommit_grind _) fun _ ↦ ?_
  refine NoCommit.bind noCommit_sampleE fun _ ↦ ?_
  refine NoCommit.bind (noCommit_keccakPackRounds _ _) fun _ ↦ ?_
  refine NoCommit.bind (noCommit_sumcheck _ _ _) fun _ ↦ ?_
  refine NoCommit.bind (noCommit_readN _) fun _ ↦ ?_
  refine NoCommit.bind (noCommit_require _) fun _ ↦ ?_
  refine NoCommit.bind (noCommit_grind _) fun _ ↦ ?_
  refine NoCommit.bind noCommit_sampleE fun _ ↦ ?_
  exact noCommit_ret _

theorem noCommit_keccakLayers (logSteps : ℕ) (steps : List ℕ) :
    ∀ claim : KeccakClaim, NoCommit (keccakLayers logSteps steps claim) := by
  induction steps with
  | nil => intro _; exact noCommit_ret _
  | cons step steps ih =>
    intro claim
    unfold keccakLayers
    simp only [VerifierProgram.bind_eq]
    exact NoCommit.bind (noCommit_verifyKeccakLayer logSteps step claim) fun _ ↦ ih _

theorem noCommit_keccakOpen (logSteps : ℕ) (claim : KeccakClaim) (first count : ℕ) (value : E) :
    NoCommit (keccakOpen logSteps claim first count value) := by
  unfold keccakOpen
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  exact NoCommit.bind (noCommit_sumcheck _ _ _) fun _ ↦ noCommit_ret _

/-- The search `nc` with the recursive phases. -/
macro "nck" : tactic => `(tactic| repeat' (first
    | with_reducible exact noCommit_ret _
    | with_reducible exact noCommit_readE
    | with_reducible exact noCommit_sampleE
    | with_reducible exact noCommit_grind _
    | with_reducible exact noCommit_readN _
    | with_reducible exact noCommit_sampleN _
    | with_reducible exact noCommit_require _
    | with_reducible exact noCommit_sumcheck _ _ _
    | with_reducible exact noCommit_keccakOpen _ _ _ _ _
    | with_reducible (refine NoCommit.bind (noCommit_keccakOpen _ _ _ _ _) fun _ ↦ ?_)
    | with_reducible (refine NoCommit.bind (noCommit_sumcheck _ _ _) fun _ ↦ ?_)
    | with_reducible (refine NoCommit.bind (noCommit_readN _) fun _ ↦ ?_)
    | with_reducible (refine NoCommit.bind noCommit_readE fun _ ↦ ?_)
    | with_reducible (refine NoCommit.bind (noCommit_require _) fun _ ↦ ?_)
    | with_reducible (refine NoCommit.bind (noCommit_ret _) fun _ ↦ ?_)
    | split
    | (intro _)))

theorem noCommit_verifyKeccak (logSteps : ℕ) (inst output : List E) :
    NoCommit (verifyKeccak logSteps inst output) := by
  unfold verifyKeccak
  generalize List.range keccakDepth = steps
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  refine NoCommit.bind (noCommit_grind _) fun _ ↦ ?_
  refine NoCommit.bind (noCommit_sampleN _) fun _ ↦ ?_
  refine NoCommit.bind (noCommit_sampleN _) fun _ ↦ ?_
  refine NoCommit.bind noCommit_readE fun _ ↦ ?_
  refine NoCommit.bind (noCommit_keccakLayers logSteps steps _) fun _ ↦ ?_
  nck

theorem noCommit_keccakPhaseClaims (layout : Layout) (claims : List ColumnClaim) :
    NoCommit (keccakPhaseClaims layout claims) := by
  unfold keccakPhaseClaims
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  refine NoCommit.bind (noCommit_require _) fun _ ↦ ?_
  refine NoCommit.bind (noCommit_verifyKeccak _ _ _) fun _ ↦ ?_
  nc

theorem noCommit_ringSwitch (point s : List E) : NoCommit (ringSwitch point s) := by
  unfold ringSwitch
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  refine NoCommit.bind (noCommit_grind _) fun _ ↦ ?_
  refine NoCommit.bind (noCommit_sampleN _) fun _ ↦ ?_
  exact noCommit_ret _

end
end LeanVM.Guest.B1.VerifySub

/-!
# The deferring verifier's runs, split at the stacked opening

`flatPre bytecode pi`: the deferring verifier up to its stacked opening, grouped as `verify_sub`
runs it (`deferredFlat`); then the opening and the bus's claim (`deferred_pre`).

`accept_deferred`: an accepted run is a run of `flatPre` from the child's start, then of its
stacked opening to the stream's and the openings' end, its bus at the claim. `opening_run`: the
stacked opening is the claims' check, the batching challenge, then `Whir.whirOpen`, then the
terminal's check.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Verifier.Claims

@[expose] public section

/-! ## The prefix -/

/-- **The deferring verifier up to its stacked opening**, grouped as `verify_sub` runs it. -/
def flatPre (bytecode : List K) (pi : Digest256) :
    VerifierProgram ((Layout × ℕ × List StackClaim) × BusResult) :=
  (readAnnouncedSizes bytecode).bind fun ls ↦
  (commitStack ls.1.stackLog ls.2 ls.1.stackLanes).bind fun _ ↦
  (readOod ls.1.stackLog).bind fun ood ↦
  (VerifierProgram.require (busDepth ls.1 < 64)).bind fun _ ↦
  (busChallenges (busDepth ls.1)).bind fun wb ↦
  (Tables.gkrPhase (busDepth ls.1)).bind fun r ↦
  (Tables.tablesSeg noCheck ls.1 pi wb.1 wb.2 r.2.1 r.2.2).bind fun bc ↦
  (keccakPhaseClaims ls.1 bc.2).bind fun kc ↦
  (ringSwitch kc.2.1 kc.2.2).bind fun rs ↦
  VerifierProgram.ret ((ls.1, ls.2, stackClaims ls.1 kc.1 rs.1 rs.2 ood), bc.1)

/-- **The deferring verifier: the prefix, the stacked opening, then the bus's claim.** -/
theorem deferred_pre (c : BytecodeClaim) (bytecode : List K) (pi : Digest256) :
    deferringVerifierProgram c bytecode pi = (flatPre bytecode pi).bind fun q ↦
      (verifyStackedOpening q.1.1.stackLog q.1.2.1 q.1.2.2).bind fun _ ↦
      (claimedBytecodeValue c q.1.1.bytecode q.2.bytecodePoint q.2.bytecodeValue).bind fun _ ↦
        VerifierProgram.ret true := by
  rw [deferred_eq]
  simp only [deferredFlat, flatPre, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

/-! ## The stacked opening -/

/-- The batching's target over the claims at `λ`. -/
def batchTarget (cl : List StackClaim) (lam : E) : E :=
  dot (powers lam cl.length) (cl.map (·.2))

/-- The batching's weight over the claims at `λ`. -/
def batchBasis (cl : List StackClaim) (lam : E) : List E → E :=
  fun point ↦ dot (powers lam cl.length) (cl.map fun c ↦ c.1 point)

theorem verifyStackedOpening_split (μ r : ℕ) (cl : List StackClaim) :
    verifyStackedOpening μ r cl =
      (VerifierProgram.require (StackedOk cl)).bind fun _ ↦
      VerifierProgram.sampleChallenge.bind fun lam ↦
      (Whir.whirOpen μ r (batchTarget cl lam)).bind fun w ↦
        VerifierProgram.require (w.Accepts (batchBasis cl lam)) := by
  rw [verifyStackedOpening_nf]
  simp only [Whir.verifyWhir_split, VerifierProgram.bind_eq]
  rfl

/-! ## From the child's acceptance -/

/-- **A child the deferring verifier accepts**: its run on the proof's bytes, to their end; what it
read is the child's (`Coverage.childRead`); and the typed run on that, to the stream's and the
openings' end, at the same sponge and roots. -/
theorem child_accepts {bytecode : List K} {iv : Digest256} {c : Node.Child}
    (h : verifyDeferred bytecode iv (Node.statementDigest iv c.statement) c.freshClaim c.proof =
      true) :
    ∃ (s : VerifierProgramState) (t : TypedState),
      Compile.runWithHash (m := Id) keccak256 keccakF1600
          (deferringVerifierProgram c.freshClaim bytecode (Node.statementDigest iv c.statement))
          (Coverage.childBytesStart iv c) = some (true, s) ∧
        s.proof = [] ∧ Coverage.childRead bytecode iv c = some s.read ∧
        runId (deferringVerifierProgram c.freshClaim bytecode (Node.statementDigest iv c.statement))
          (Coverage.childVerifierStart bytecode iv c) = some (true, t) ∧
        t.stream = [] ∧ t.openings = [] ∧ t.sponge = s.sponge ∧ t.roots = s.roots := by
  have h' : Id.run (runProofWithHash (m := Id) keccak256 keccakF1600
      (deferringVerifierProgram c.freshClaim bytecode (Node.statementDigest iv c.statement))
      (keccakF1600 (seedInput iv (Node.statementDigest iv c.statement))) c.proof) = true := by
    rw [verifyDeferred_eq_withHash] at h
    exact h
  change (match Compile.runWithHash (m := Id) keccak256 keccakF1600
      (deferringVerifierProgram c.freshClaim bytecode (Node.statementDigest iv c.statement))
      (Coverage.childBytesStart iv c) with
    | some (true, s) => s.proof.isEmpty
    | _ => false) = true at h'
  rcases hr : Compile.runWithHash (m := Id) keccak256 keccakF1600
      (deferringVerifierProgram c.freshClaim bytecode (Node.statementDigest iv c.statement))
      (Coverage.childBytesStart iv c) with _ | ⟨b, s⟩
  · rw [hr] at h'
    exact absurd h' Bool.false_ne_true
  rw [hr] at h'
  cases b
  · exact absurd h' Bool.false_ne_true
  have hp : s.proof = [] := List.isEmpty_iff.mp h'
  have hread : Coverage.childRead bytecode iv c = some s.read := by
    unfold Coverage.childRead
    rw [run_eq_withHash, keccak256With_keccakF1600]
    simp only [Id.run]
    rw [hr]
    simp only [h', ↓reduceIte]
  obtain ⟨xs, os, h1, h2, hrun⟩ := runTyped_of_run keccak256 keccakF1600 _ _ _ hr
  obtain rfl : s.read.scalars = xs := h1
  obtain rfl : s.read.openings = os := h2
  have ht := hrun [] []
  simp only [List.append_nil] at ht
  exact ⟨s, _, rfl, hp, hread, by rw [Coverage.childVerifierStart_of_read hread]; exact ht, rfl,
    rfl, rfl, rfl⟩

/-- The deferring verifier reads a child's proof it accepts. -/
theorem childRead_isSome {bytecode : List K} {iv : Digest256} {c : Node.Child}
    (h : verifyDeferred bytecode iv (Node.statementDigest iv c.statement) c.freshClaim c.proof =
      true) : (Coverage.childRead bytecode iv c).isSome := by
  obtain ⟨s, -, -, -, hread, -⟩ := child_accepts h
  rw [hread]
  rfl

/-- A sample's run. -/
theorem runId_sample_bind {α : Type} (g : E → VerifierProgram α) (st : TypedState) :
    runId (VerifierProgram.sampleChallenge.bind g) st =
      runId (g (Id.run (squeeze keccakF1600 st.sponge)).1)
        { st with sponge := (Id.run (squeeze keccakF1600 st.sponge)).2 } := rfl

/-- A requirement's run. -/
theorem runId_require_bind {α : Type} {c : Prop} [Decidable c] {k : Unit → VerifierProgram α}
    {st : TypedState} {r : α × TypedState}
    (h : runId ((VerifierProgram.require c).bind k) st = some r) : c ∧ runId (k ()) st = some r := by
  unfold VerifierProgram.require at h
  split at h
  · exact ⟨by assumption, h⟩
  · exact absurd h (by rintro ⟨⟩)

/-- **A child the deferring verifier accepts**: a typed run of the prefix and of its stacked opening
on what was read, to the end, the bus at the child's claim. -/
theorem accept_deferred {bytecode : List K} {iv : Digest256} {c : Node.Child}
    (h : verifyDeferred bytecode iv (Node.statementDigest iv c.statement) c.freshClaim c.proof =
      true) :
    ∃ q stq t, runId (flatPre bytecode (Node.statementDigest iv c.statement))
        (Coverage.childVerifierStart bytecode iv c) = some (q, stq) ∧
      runId (verifyStackedOpening q.1.1.stackLog q.1.2.1 q.1.2.2) stq = some ((), t) ∧
      t.stream = [] ∧ t.openings = [] ∧
      q.2.bytecodePoint = c.freshClaim.bytecodePoint ∧
        q.2.bytecodeValue = c.freshClaim.bytecodeValue := by
  obtain ⟨-, t, -, -, -, hrun, ht1, ht2, -, -⟩ := child_accepts h
  rw [deferred_pre] at hrun
  obtain ⟨q, stq, h1, h2⟩ := runId_bind_some hrun
  obtain ⟨u, t', h3, h4⟩ := runId_bind_some h2
  obtain ⟨hc, h5⟩ := runId_require_bind h4
  have e : runId (VerifierProgram.ret true) t' = some (true, t') := rfl
  rw [e, Option.some.injEq, Prod.mk.injEq] at h5
  obtain ⟨-, rfl⟩ := h5
  exact ⟨q, stq, t', h1, h3, ht1, ht2, hc⟩

/-- **The stacked opening**: the claims' check, the batching challenge, then `whirOpen` to an end
passing the terminal's check. -/
theorem opening_run {μ r : ℕ} {cl : List StackClaim} {st t : TypedState} {u : Unit}
    (h : runId (verifyStackedOpening μ r cl) st = some (u, t)) :
    cl.length ≤ maxStackedClaims ∧ ∃ w,
      runId (Whir.whirOpen μ r (batchTarget cl (Id.run (squeeze keccakF1600 st.sponge)).1))
        { st with sponge := (Id.run (squeeze keccakF1600 st.sponge)).2 } = some (w, t) ∧
      w.Accepts (batchBasis cl (Id.run (squeeze keccakF1600 st.sponge)).1) := by
  rw [verifyStackedOpening_split] at h
  obtain ⟨hok, h⟩ := runId_require_bind h
  refine ⟨hok.length_le, ?_⟩
  rw [runId_sample_bind] at h
  obtain ⟨w, st3, h3, h4⟩ := runId_bind_some h
  unfold VerifierProgram.require at h4
  split at h4
  · rename_i hacc
    have e : runId (VerifierProgram.ret ()) st3 = some ((), st3) := rfl
    rw [e, Option.some.injEq, Prod.mk.injEq] at h4
    obtain ⟨-, rfl⟩ := h4
    exact ⟨w, h3, hacc⟩
  · exact absurd h4 (by rintro ⟨⟩)

end
end LeanVM.Guest.B1.VerifySub
