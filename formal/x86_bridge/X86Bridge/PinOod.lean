module

public import X86Bridge.PinProve
public import X86.Model.Pcs.StackOpen

/-!
# P7: the commitment's out-of-domain sample

`pcs::commit` after its root (`StackOpen.ood`): a grind of `OOD_GRINDING_BITS`, `low_point = sample_vec(log_n)`,
`add_scalar(eq_sums(&low_point, &[stack])[0])`, the `Committed` of the point; `formal/`'s `readOod` beside `oodFast`.

`oodMOf O` is that program over `OodDeps` (`w.q`, `eq_sums`' model, `Committed`'s constructor); `Callees.commit`'s
rest is it at `oodDeps C` (`Callees.q`, `Multilinear.eqSums`, `Callees.cmOf`). `ood_match` proves
`ProvePhases.ood` for it, at `cmR := cmRel`, from `eq_sums`' pin (`EqSumsOk`) and the node's facts `OodFacts` (P3:
`mu` is the stack's variables; P4: `formal/`'s stack is `w.q` zero-padded).

`cmRel`, what P12 and P13 read: the commitment is `cmOf` at a point `z` of the stack's variables, the script's sample is
`z` and the stack's multilinear at `z`, the verifier's claim is `eq(z, .)` with that value.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Prover LeanVM.Semantics
open X86.Pilot.NodeAggModel (Guest)
open X86.Pilot.StackOpenModel (Mv)
open X86.Pilot.Prove2Model (Callees)
open X86.Model.LeanVmCore.Prover (Deps)
open X86Bridge.BatchAD (vE)

/-! ## The out-of-domain sample -/

/-- **What `commit`'s out-of-domain sample reads besides `Callees`**: `w.q`, `eq_sums`' model, and `Committed` of the
witness, `log_n`, the rate and the point. -/
structure OodDeps (C : Callees) where
  q : C.Wt → List (BitVec 64)
  eqSums : List X86.Model.V → List (List (BitVec 64)) → List X86.Model.V
  cmOf : C.Wt → Nat → Nat → List X86.Model.V → C.Cm

/-- `commit`'s out-of-domain sample for `O`. -/
def oodMOf {C : Callees} (O : OodDeps C) (w : C.Wt) (mu r : Nat) : Mv C.Cm :=
  X86.Model.Pcs.StackOpen.ood O.eqSums (O.cmOf w mu r) (O.q w) mu

/-- What `Callees.commit` reads: `Callees.q`, `eq_sums`' model, `Callees.cmOf`. -/
def oodDeps (C : Callees) : OodDeps C := ⟨C.q, X86.Model.Primitives.Multilinear.eqSums, C.cmOf⟩

/-- A column's first `2^n` words as `K`, zero past its end. -/
def padK (col : List (BitVec 64)) (n : Nat) : Array K := Array.ofFn (n := 2 ^ n) fun j => BF64.ofBitVec (col.getD j 0)

/-- **`eq_sums`' pin**, one column, on its contract's points (at most 58 coordinates): its sum at `z` is the
multilinear extension at `z` of the column zero-padded. -/
def EqSumsOk (es : List X86.Model.V → List (List (BitVec 64)) → List X86.Model.V) : Prop :=
  ∀ z col, z.length ≤ 58 → vE ((es z [col]).getD 0 0) = mleK (padK col z.length) (z.map vE)

/-- **The node's facts P7 reads**: `mu` is the stack's variables (P3), `formal/`'s stack is `w.q` zero-padded (P4),
and the stack has at most `maxLogStack` variables (`annRet_stackLog` of P5's `annRet`). -/
structure OodFacts {D : Deps} {G : Guest} (O : OodDeps D.C) (En : Env D G) : Prop where
  mu : D.C.mu En.la = En.W.layout.stackLog
  stack : En.W.stack = padK (O.q En.wt) En.W.layout.stackLog
  small : En.W.layout.stackLog ≤ Whir.maxLogStack

/-- **P7's relation** (`cmR`). -/
def cmRel {D : Deps} {G : Guest} (O : OodDeps D.C) (En : Env D G) (cm : D.C.Cm) (ood : StackClaim)
    (oodS : List E × E) : Prop :=
  ∃ z : List X86.Model.V, z.length = En.W.layout.stackLog ∧ cm = O.cmOf En.wt (D.C.mu En.la) En.rate z ∧
    oodS = (z.map vE, mleK En.W.stack (z.map vE)) ∧ ood = (fun x => eqEval (z.map vE) x, oodS.2)

/-! ## The stack has variables -/

theorem placementsOf_stackLog (kappas : List Nat) : Whir.minLogStack ≤ (placementsOf kappas).2 := by
  unfold placementsOf
  dsimp only
  exact Nat.le_max_left _ _

theorem buildLayout_stackLog {b : List K} {m : Nat} {r : List Nat} {L : Verifier.Layout}
    (h : buildLayout b m r = some L) : Whir.minLogStack ≤ L.stackLog := by
  unfold buildLayout at h
  split at h
  · cases h
  · split at h
    · revert h
      dsimp only
      intro h
      cases h
      exact placementsOf_stackLog _
    · cases h

theorem witness_stackLog {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog} {W : Witness}
    (h : witness? prog input t = some W) : Whir.minLogStack ≤ W.layout.stackLog := by
  unfold witness? at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
        exact buildLayout_stackLog hL
      · cases h
    · cases h
  · cases h

/-- The stack has at least one variable. -/
theorem stackLog_pos {D : Deps} {G : Guest} (En : Env D G) : 0 < En.W.layout.stackLog :=
  Nat.lt_of_lt_of_le (by decide) (witness_stackLog En.wit)

/-! ## The announcement bounds the stack -/

theorem readsTo_split {α γ : Type} {k : α → VerifierProgram γ} {a : γ} :
    ∀ (P : VerifierProgram α) (xs : List E),
    ReadsTo (P >>= k) xs a → ∃ ys zs b, xs = ys ++ zs ∧ ReadsTo P ys b ∧ ReadsTo (k b) zs a
  | .ret b, xs, h => ⟨[], xs, b, rfl, rfl, h⟩
  | .fail, xs, h => by cases xs <;> exact absurd h id
  | .read _, [], h => absurd h id
  | .read k', x :: xs, h => by
    obtain ⟨ys, zs, b, e, h1, h2⟩ := readsTo_split (k' x) xs h
    exact ⟨x :: ys, zs, b, by rw [e]; rfl, h1, h2⟩
  | .sample _, xs, h => by cases xs <;> exact absurd h id
  | .grind _ _, xs, h => by cases xs <;> exact absurd h id
  | .commit _ _ _, xs, h => by cases xs <;> exact absurd h id
  | .query _ _ _, xs, h => by cases xs <;> exact absurd h id

theorem require_of_readsTo {c : Prop} [Decidable c] {xs : List E} {b : Unit}
    (h : ReadsTo (VerifierProgram.require c) xs b) : c := by
  unfold VerifierProgram.require at h
  split at h
  · assumption
  · cases xs <;> exact absurd h id

theorem readsTo_ret {γ : Type} {x a : γ} {xs : List E} (h : ReadsTo (VerifierProgram.ret x) xs a) : x = a := by
  cases xs
  · exact h
  · exact absurd h id

/-- **The announced layout's stack has at most `maxLogStack` variables** (`readAnnouncedSizes`' check). -/
theorem annRet_stackLog {bc : List K} {xs : List E} {L : Verifier.Layout} {r : Nat}
    (h : ReadsTo (readAnnouncedSizes bc) xs (L, r)) : L.stackLog ≤ Whir.maxLogStack := by
  unfold readAnnouncedSizes at h
  obtain ⟨_, _, _, _, _, h1⟩ := readsTo_split _ _ h
  obtain ⟨_, _, _, _, _, h2⟩ := readsTo_split _ _ h1
  obtain ⟨_, _, _, _, _, h3⟩ := readsTo_split _ _ h2
  obtain ⟨_, _, lay, _, _, h4⟩ := readsTo_split _ _ h3
  obtain ⟨_, _, _, _, hr, h5⟩ := readsTo_split _ _ h4
  have e := readsTo_ret h5
  rw [Prod.mk.injEq] at e
  rw [← e.1]
  exact (require_of_readsTo hr).2

/-! ## Samples -/

theorem sbind_assoc {α β γ : Type} (S : Script α) (f : α → Script β) (g : β → Script γ) :
    (S.bind f).bind g = S.bind fun a => (f a).bind g := by
  induction S with
  | ret a => rfl
  | send x k ih => simp only [Script.bind, ih]
  | sample k ih => simp only [Script.bind, ih]
  | grind o k ih => simp only [Script.bind, ih]
  | commit w k ih => simp only [Script.bind, ih]
  | query k ih => simp only [Script.bind, ih]

/-- **`sample_vec(n)` beside `n` samples**: each challenge read as `E` on both sides. -/
theorem match_sampleN {α γ β : Type} {Q : α → γ → β → Trees → Prop} {nt : Trees} :
    ∀ (n : Nat) {held : Bool} (kM : List X86.Model.V → Mv α) (kP : List E → VerifierProgram γ)
      (kS : List E → Script β), (held = true → 0 < n) →
      (∀ zs : List X86.Model.V, zs.length = n → Match Q nt false (kM zs) (kP (zs.map vE)) (kS (zs.map vE))) →
      Match Q nt held ((Mv.sampleN n).bind kM) ((VerifierProgram.sampleChallenges n).bind kP)
        ((Script.sampleN n).bind kS)
  | 0, held, kM, kP, kS, hh, h => by
    cases held
    · exact h [] rfl
    · exact absurd (hh rfl) (Nat.lt_irrefl 0)
  | n + 1, held, kM, kP, kS, _, h => by
    have e1 : (Mv.sampleN (n + 1)).bind kM = .sample fun c => (Mv.sampleN n).bind fun xs => kM (c :: xs) := by
      show Mv.sample (fun c => ((Mv.sampleN n).bind fun xs => .ret (c :: xs)).bind kM) = _
      simp only [X86.Pilot.WitPModel.bind_assoc]
      rfl
    have e2 : (VerifierProgram.sampleChallenges (n + 1)).bind kP =
        .sample fun c => (VerifierProgram.sampleChallenges n).bind fun xs => kP (c :: xs) := by
      show VerifierProgram.sample
        (fun c => ((VerifierProgram.sampleChallenges n).bind fun xs => .ret (c :: xs)).bind kP) = _
      simp only [LeanVM.FvEntry.Phases.vbind_assoc]
      rfl
    have e3 : (Script.sampleN (n + 1)).bind kS = .sample fun c => (Script.sampleN n).bind fun xs => kS (c :: xs) := by
      show Script.sample (fun c => ((Script.sampleN n).bind fun xs => .ret (c :: xs)).bind kS) = _
      simp only [sbind_assoc]
      rfl
    rw [e1, e2, e3]
    exact Match.sample fun c => match_sampleN n _ _ _ (fun hf => absurd hf Bool.false_ne_true)
      fun zs hz => h (c :: zs) (by rw [List.length_cons, hz])

/-! ## P7 -/

theorem oodMOf_eq {C : Callees} (O : OodDeps C) (w : C.Wt) (mu r : Nat) :
    oodMOf O w mu r = .grind 15 ((Mv.sampleN mu).bind fun z =>
      .send ((O.eqSums z [O.q w]).getD 0 0) (.ret (O.cmOf w mu r z))) := by
  unfold oodMOf X86.Model.Pcs.StackOpen.ood
  rfl

theorem readOod_eq (n : Nat) : readOod n = .grind 15 ((VerifierProgram.sampleChallenges n).bind fun z =>
    .read fun v => .ret ((fun x => eqEval z x), v)) := rfl

theorem oodFast_eq (n : Nat) (stack : Array K) : oodFast n stack = .grind false ((Script.sampleN n).bind fun z =>
    .send (mleK stack z) (.ret (z, mleK stack z))) := rfl

/-- **P7** (`ProvePhases.ood` at `O := oodDeps D.C`, `cmR := cmRel O`). -/
theorem ood_match {D : Deps} {G : Guest} (O : OodDeps D.C) (hes : EqSumsOk O.eqSums) (En : Env D G)
    (hf : OodFacts O En) :
    Match (fun cm ood oodS nt => cmRel O En cm ood oodS ∧ nt = En.trees0) En.trees0 false
      (oodMOf O En.wt (D.C.mu En.la) En.rate) (readOod En.W.layout.stackLog)
      (oodFast En.W.layout.stackLog En.W.stack) := by
  rw [oodMOf_eq, readOod_eq, oodFast_eq]
  refine Match.grind (by decide) (by decide) ?_
  rw [hf.mu]
  refine match_sampleN _ _ _ _ (fun _ => stackLog_pos En) fun zs hz => ?_
  have he : vE ((O.eqSums zs [O.q En.wt]).getD 0 0) = mleK En.W.stack (zs.map vE) := by
    rw [hes _ _ (by have := hf.small; unfold Whir.maxLogStack at this; omega), hz, hf.stack]
  refine Match.send he (Match.ret ⟨⟨zs, hz, ?_, rfl, rfl⟩, rfl⟩)
  rw [hf.mu]

end X86Bridge.Pin

end
