module

public import LeanVM.Pcs.Zk.Stop.Program
public import LeanVM.Pcs.Zk.Calls
public import LeanVM.Pcs.Zk.Shapes
public import Common.RandomPermutationEager

/-!
# The real world with the stopped opening

The honest prover of the layout, with the opening stopped at the first fold challenge of level
`0` in `K` (`zkProveStopH`), gives the proof the honest prover gives, for every tree hash and
every permutation fixed from the start (`zkProveH_eq_stop`): where a fold challenge is in `K`
both give none. So the real world and the real world with the stopped opening (`zkGameStop`)
have one law against the lazily sampled permutation (`zkGame_pr_eq_stop`), and the transfer
starts from the stopped game (`real_close_romStop`).

* `runFromH_stop_cases`: the prover's run on the stopped program and script is the run on the
  program and script, or its bytes start every proof of that run and the verifier's run of the
  stopped program rejects whatever follows them.
* `runH_stopInK_of_tracks`: where the verifier's run of a program returns a value whose reported
  challenges (`Tracks`) are outside `K`, its run of the stopped program returns the same.
* `simulateQ_fixedPerm_zkGame`: for every permutation fixed from the start, the real game and the
  stopped one are one computation, so they have one law against the lazily sampled permutation
  (`Common.prEvent_runWithRandomPermutation_congr`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The stopped opening -/

section Defs

variable {M : Type → Type} [Monad M] (H : Bytes → M Digest320) (π : KeccakState → M KeccakState)

/-- **`Prover.proveH` with the opening stopped**: the prover's program and the verifier's program
end at the first fold challenge of level `0` in `K`. -/
def proveStopH {shape : Shape} (committed : Committed shape) (point : Vector E shape.n)
    (fuel : Nat) : M (Option Proof) := do
  let some levels := ladder shape.n shape.logInvRate | pure none
  let claim := committed.claimAt point
  let oodPoint ← oodPointWith π shape committed.commitment.root
  let seed ← claimSeedWith π shape committed.commitment claim
  let verifier :=
    verifyWhir levels shape.n point.toList claim.value oodPoint committed.commitment.oodValue
  let prover := proveWhir levels shape.n committed.words.toArray point.toList oodPoint
  runFromH H π fuel (stopInK 1 Whir.initialFold verifier)
    (some (stopScript 1 Whir.initialFold prover)) ⟨seed, [], none⟩
    [(committed.tree, shape.lanes)]

/-- **`Prover.Zk.proveH` with the opening stopped** (`proveStopH`), and the same end: the
verifier's run on the bytes, none if it rejects or if a fold challenge of level `0` is in `K`. -/
def zkProveStopH {n logInvRate : Nat} (committed : Committed ⟨n + 2, logInvRate⟩) (p : Vector E n)
    (fuel : Nat) : M (Option Proof) := do
  if !LeanPcs.Zk.hides p then return none
  let point := LeanPcs.Zk.point p
  let some proof ← proveStopH H π committed point fuel | pure none
  let some folds ← verifyFoldsH H π ⟨n + 2, logInvRate⟩ committed.commitment
    (committed.claimAt point) proof | pure none
  return if (folds.take Whir.initialFold).all fun x ↦ !inK x then some proof else none

/-- **The real world with the stopped opening**, its tree hash and permutation given, as
`realWorldWith`. -/
def realWorldStopWith (lift : ∀ {α : Type}, Rpm.Comp α → M α)
    (distinguisher : ZeroKnowledgeDistinguisher) : M Bool := do
  let choice ← lift distinguisher
  if ZkValid choice.n choice.logInvRate then
    let masks ← lift (Rpm.liftCoins (draws zkAttempts (uniformTable (choice.n + 2))))
    match ← Prover.Zk.commitH H π choice.logInvRate choice.data masks with
    | none => pure false
    | some committed =>
      let (p, decide) ← lift (choice.choosePoint committed.commitment)
      lift (decide (← zkProveStopH H π committed p proverFuel))
  else
    pure false

end Defs

/-- **The real world with the stopped opening and SHAKE256-320 a call**, as `zkGame`. -/
def zkGameStop (distinguisher : ZeroKnowledgeDistinguisher) : OracleComp ZSpec Bool :=
  realWorldStopWith callH callPi liftZ distinguisher

/-- The transfer's adversary for the stopped game, as `zkAdversary`. -/
def zkAdversaryStop (distinguisher : ZeroKnowledgeDistinguisher) : OracleComp RSpec Bool :=
  simulateQ toRSpec (zkGameStop distinguisher)

/-- **Hybrid `H1` with the stopped opening**, as `romWorld`. -/
noncomputable def romStopWorld (distinguisher : ZeroKnowledgeDistinguisher) : ProbComp Bool :=
  Common.romRun2
    (Common.advS2 Common.padding320 Common.KState320.zero (zkAdversaryStop distinguisher))

/-! ## For every permutation, the same proof -/

section Fixed

variable (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState)

/-! ### The stopped script's moves -/

section ScriptMoves

variable {B : Type} [Inhabited B]

theorem stopScript_sample_eq (s n : ℕ) (k : E → Script B) :
    ∃ k', stopScript s n (.sample k) = .sample k' := by
  rcases s with _ | s
  · rcases n with _ | n
    · exact ⟨k, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The scalar the stopped script sends is the script's. -/
theorem msgOf_map_stopScript (s n : ℕ) (S : Option (Script B)) :
    Script.msgOf (S.map (stopScript s n)) = Script.msgOf S := by
  rcases S with _ | S
  · rfl
  · cases S with
    | sample k => obtain ⟨k', hk⟩ := stopScript_sample_eq s n k; simp [hk, Script.msgOf]
    | _ => simp [Script.msgOf, stopScript]

/-- The stopped script after sending is the stopped script after the script. -/
theorem afterSend_map_stopScript (s n : ℕ) (S : Option (Script B)) :
    Script.afterSend (S.map (stopScript s n)) = (Script.afterSend S).map (stopScript s n) := by
  rcases S with _ | S
  · rfl
  · cases S with
    | sample k => obtain ⟨k', hk⟩ := stopScript_sample_eq s n k; simp [hk, Script.afterSend]
    | _ => simp [Script.afterSend, stopScript]

/-- The stopped script after a proof of work. -/
theorem afterGrind_map_stopScript (s n : ℕ) (S : Option (Script B)) :
    Script.afterGrind (S.map (stopScript s n)) = (Script.afterGrind S).map (stopScript s n) := by
  rcases S with _ | S
  · rfl
  · cases S with
    | sample k => obtain ⟨k', hk⟩ := stopScript_sample_eq s n k; simp [hk, Script.afterGrind]
    | _ => simp [Script.afterGrind, stopScript]

/-- The stopped script's committed matrix is the script's. -/
theorem wordOf_map_stopScript (s n : ℕ) (S : Option (Script B)) :
    Script.wordOf (S.map (stopScript s n)) = Script.wordOf S := by
  rcases S with _ | S
  · rfl
  · cases S with
    | sample k => obtain ⟨k', hk⟩ := stopScript_sample_eq s n k; simp [hk, Script.wordOf]
    | _ => simp [Script.wordOf, stopScript]

/-- The stopped script after committing. -/
theorem afterCommit_map_stopScript (s n : ℕ) (S : Option (Script B)) :
    Script.afterCommit (S.map (stopScript s n)) = (Script.afterCommit S).map (stopScript s n) := by
  rcases S with _ | S
  · rfl
  · cases S with
    | sample k => obtain ⟨k', hk⟩ := stopScript_sample_eq s n k; simp [hk, Script.afterCommit]
    | _ => simp [Script.afterCommit, stopScript]

/-- The stopped script after the rows of an opening is the script after them. -/
theorem afterQuery_map_stopScript (s n : ℕ) (rows : List (List K)) (S : Option (Script B)) :
    Script.afterQuery rows (S.map (stopScript s n)) = Script.afterQuery rows S := by
  rcases S with _ | S
  · rfl
  · cases S with
    | sample k => obtain ⟨k', hk⟩ := stopScript_sample_eq s n k; simp [hk, Script.afterQuery]
    | _ => simp [Script.afterQuery, stopScript]

/-- The stopped script after a challenge, before the checked ones. -/
theorem afterSample_map_stopScript_succ (s n : ℕ) (c : E) (S : Option (Script B)) :
    Script.afterSample c (S.map (stopScript (s + 1) n)) =
      (Script.afterSample c S).map (stopScript s n) := by
  rcases S with _ | S
  · rfl
  · cases S <;> simp [Script.afterSample, stopScript]

/-- The stopped script after a checked challenge outside `K`. -/
theorem afterSample_map_stopScript_zero (n : ℕ) (c : E) (hc : inK c = false)
    (S : Option (Script B)) :
    Script.afterSample c (S.map (stopScript 0 (n + 1))) =
      (Script.afterSample c S).map (stopScript 0 n) := by
  rcases S with _ | S
  · rfl
  · cases S <;> simp [Script.afterSample, stopScript, hc]

end ScriptMoves

/-! ### The runs, one step at a time -/

section Steps

variable (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState) (fuel : ℕ) {A B : Type}

theorem runFromH_read_eq (k : E → VerifierProgram A) (S : Option (Script B)) (sp : Sponge)
    (cs : List (Tree × ℕ)) :
    runFromH (M := Id) H π fuel (.read k) S sp cs =
      (runFromH (M := Id) H π fuel (k (Script.msgOf S)) (Script.afterSend S)
        (absorb π sp (Script.msgOf S) dsObserve) cs).map ((Script.msgOf S).toBytes ++ ·) := rfl

theorem runFromH_sample_eq (k : E → VerifierProgram A) (S : Option (Script B)) (sp : Sponge)
    (cs : List (Tree × ℕ)) :
    runFromH (M := Id) H π fuel (.sample k) S sp cs =
      runFromH (M := Id) H π fuel (k (squeeze π sp).1) (Script.afterSample (squeeze π sp).1 S)
        (squeeze π sp).2 cs := rfl

theorem runFromH_grind_eq (bits : ℕ) (k : VerifierProgram A) (S : Option (Script B)) (sp : Sponge)
    (cs : List (Tree × ℕ)) :
    runFromH (M := Id) H π fuel (.grind bits k) S sp cs =
      match LeanVM.Prover.findNonceM π bits sp fuel with
      | none => none
      | some n => (runFromH (M := Id) H π fuel k (Script.afterGrind S)
          (absorbNonce π sp n).2 cs).map (n.toBytes ++ ·) := rfl

theorem runFromH_commit_eq (ht w row : ℕ) (k : VerifierProgram A) (S : Option (Script B))
    (sp : Sponge) (cs : List (Tree × ℕ)) :
    runFromH (M := Id) H π fuel (.commit ht w row k) S sp cs =
      (runFromH (M := Id) H π fuel k (Script.afterCommit S)
        (absorb π (absorb π sp (rootScalars (buildTreeH H ht (Script.wordOf S) : Tree).root).1 dsObserve)
          (rootScalars (buildTreeH H ht (Script.wordOf S) : Tree).root).2 dsObserve)
        (cs ++ [(show Tree from buildTreeH H ht (Script.wordOf S), row)])).map
        ((rootScalars (buildTreeH H ht (Script.wordOf S) : Tree).root).1.toBytes ++
          (rootScalars (buildTreeH H ht (Script.wordOf S) : Tree).root).2.toBytes ++ ·) := rfl

theorem runH_sample_eq (k : E → VerifierProgram A) (s : PcsState) :
    runH (M := Id) H π (.sample k) s =
      runH (M := Id) H π (k (squeeze π s.sponge).1) { s with sponge := (squeeze π s.sponge).2 } :=
  rfl

/-- **The two runs, as a dichotomy**: they are equal, or the first returns bytes that start every
proof of the second and that `T` rejects. -/
def StopDich (X Y : Option Bytes) (T : Bytes → Prop) : Prop :=
  X = Y ∨ ∃ front, X = some front ∧ (∀ proof, Y = some proof → ∃ back, proof = front ++ back) ∧
    T front

theorem StopDich.mono {X Y : Option Bytes} {T T' : Bytes → Prop} (h : StopDich X Y T)
    (hT : ∀ front, T front → T' front) : StopDich X Y T' :=
  h.imp id fun ⟨front, hX, hY, ht⟩ ↦ ⟨front, hX, hY, hT front ht⟩

theorem StopDich.prepend {X Y : Option Bytes} {T T' : Bytes → Prop} (pre : Bytes)
    (h : StopDich X Y T) (hT : ∀ front, T front → T' (pre ++ front)) :
    StopDich (X.map (pre ++ ·)) (Y.map (pre ++ ·)) T' := by
  rcases h with rfl | ⟨front, hX, hY, ht⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨pre ++ front, by rw [hX]; rfl, fun proof hp ↦ ?_, hT front ht⟩
    cases hy : Y with
    | none => simp [hy] at hp
    | some y =>
      obtain ⟨back, rfl⟩ := hY y hy
      simp only [hy, Option.map_some, Option.some.injEq] at hp
      exact ⟨back, by rw [← hp, List.append_assoc]⟩

end Steps

/-- **The prover's run on the stopped program and script.** It is the run on the program and
script; or it returns bytes that start every proof of that run, after which the verifier's run of
the stopped program rejects, whatever the bytes that follow and the roots. -/
theorem runFromH_stop_cases (fuel : ℕ) {A B : Type} [Inhabited B] (P : VerifierProgram A) :
    ∀ (s n : ℕ) (S : Option (Script B)) (sp : Sponge) (cs : List (Tree × ℕ)),
      runFromH (M := Id) H π fuel (stopInK s n P) (S.map (stopScript s n)) sp cs =
          runFromH (M := Id) H π fuel P S sp cs ∨
        ∃ front : Bytes,
          runFromH (M := Id) H π fuel (stopInK s n P) (S.map (stopScript s n)) sp cs =
            some front ∧
          (∀ proof, runFromH (M := Id) H π fuel P S sp cs = some proof →
            ∃ back, proof = front ++ back) ∧
          ∀ (back : Bytes) (roots : List (Digest320 × ℕ × ℕ × ℕ)),
            runH (M := Id) H π (stopInK s n P) ⟨sp, front ++ back, roots⟩ = none := by
  induction P with
  | ret a => intro s n S sp cs; exact Or.inl rfl
  | fail => intro s n S sp cs; exact Or.inl rfl
  | read k ih =>
    intro s n S sp cs
    show StopDich _ _ _
    have h := ih (Script.msgOf S) s n (Script.afterSend S)
      (absorb π sp (Script.msgOf S) dsObserve) cs
    simp only [stopInK, runFromH_read_eq, msgOf_map_stopScript, afterSend_map_stopScript]
    refine StopDich.prepend _ h fun front hf back roots ↦ ?_
    rw [List.append_assoc]
    rcases hg : sp.ground with _ | g
    · simp only [runH, takeScalar_toBytes_append, hg]
      exact hf back roots
    · simp only [runH, takeScalar_toBytes_append, hg]
      rfl
  | sample k ih =>
    intro s n S sp cs
    show StopDich _ _ _
    rcases s with _ | s
    · rcases n with _ | n
      · exact Or.inl (by rw [stopInK_zero, show Option.map (stopScript 0 0) S = S by
          cases S <;> simp [stopScript_zero]])
      · by_cases hc : inK (squeeze π sp).1 = true
        · refine Or.inr ⟨[], ?_, fun proof _ ↦ ⟨proof, rfl⟩, fun back roots ↦ ?_⟩
          · simp only [stopInK, runFromH_sample_eq, hc, ↓reduceIte]
            rfl
          · simp only [stopInK, runH_sample_eq, hc, ↓reduceIte]
            rfl
        · have hc' : inK (squeeze π sp).1 = false := by simpa using hc
          have h := ih (squeeze π sp).1 0 n (Script.afterSample (squeeze π sp).1 S)
            (squeeze π sp).2 cs
          simp only [stopInK, runFromH_sample_eq, hc', afterSample_map_stopScript_zero n _ hc',
            Bool.false_eq_true, ↓reduceIte]
          refine StopDich.mono h fun front hf back roots ↦ ?_
          simp only [runH_sample_eq, hc']
          exact hf back roots
    · have h := ih (squeeze π sp).1 s n (Script.afterSample (squeeze π sp).1 S) (squeeze π sp).2 cs
      simp only [stopInK, runFromH_sample_eq, afterSample_map_stopScript_succ]
      refine StopDich.mono h fun front hf back roots ↦ ?_
      simp only [runH_sample_eq]
      exact hf back roots
  | grind bits k ih =>
    intro s n S sp cs
    show StopDich _ _ _
    simp only [stopInK, runFromH_grind_eq]
    rcases hn : LeanVM.Prover.findNonceM π bits sp fuel with _ | nonce
    · exact Or.inl rfl
    · simp only [afterGrind_map_stopScript]
      refine StopDich.prepend _ (ih s n (Script.afterGrind S) (absorbNonce π sp nonce).2 cs)
        fun front hf back roots ↦ ?_
      rw [List.append_assoc]
      rcases hg : sp.ground with _ | g
      · simp only [runH, takeScalar_toBytes_append, hg]
        by_cases hp : powOk bits (absorbNonce π sp nonce).1 = true
        · simp only [bind, hp, ↓reduceIte]
          exact hf back roots
        · simp only [bind, hp]
          rfl
      · simp only [runH, takeScalar_toBytes_append, hg]
        rfl
  | commit ht w r k ih =>
    intro s n S sp cs
    show StopDich _ _ _
    simp only [stopInK, runFromH_commit_eq, afterCommit_map_stopScript, wordOf_map_stopScript]
    refine StopDich.prepend _ (ih s n (Script.afterCommit S) _ _) fun front hf back roots ↦ ?_
    rw [List.append_assoc]
    rcases hg : sp.ground with _ | g
    · simp only [runH, LeanPcs.Complete.takeRoot_rootScalars, hg]
      exact hf back _
    · simp only [runH, LeanPcs.Complete.takeRoot_rootScalars, hg]
      rfl
  | query i ps k ih =>
    intro s n S sp cs
    left
    simp only [stopInK, runFromH, afterQuery_map_stopScript]

/-- **The verifier's run of the stopped program, where the reported challenges are outside
`K`.** If a program reports its challenges in its values (`Tracks`) and its run returns `a`, some
challenges `cs'` after `cs` are reported with `a`, and if those the stopped program checks are
outside `K` its run returns the same. -/
theorem runH_stopInK_of_tracks {A : Type} {p : ℕ → Prop} {Q : List E → A → Prop}
    (P : VerifierProgram A) :
    ∀ (s n : ℕ) (cs : List E) (st : PcsState) (a : A) (st' : PcsState),
      Tracks p Q cs P → runH (M := Id) H π P st = some (a, st') →
      ∃ cs', Q (cs ++ cs') a ∧ ((∀ x ∈ (cs'.drop s).take n, inK x = false) →
        runH (M := Id) H π (stopInK s n P) st = some (a, st')) := by
  induction P with
  | ret a =>
    intro s n cs st a' st' hT hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
    exact ⟨[], by rw [List.append_nil]; exact hT, fun _ ↦ hr⟩
  | fail => intro s n cs st a' st' hT hr; exact absurd hr (by simp [runH])
  | read k ih =>
    intro s n cs st a' st' hT hr
    rcases htk : takeScalar st.proof with _ | ⟨x, rest⟩
    · simp [runH, htk] at hr
    rcases hg : st.sponge.ground with _ | g
    swap
    · simp [runH, htk, hg] at hr
    simp only [runH, htk, hg] at hr
    obtain ⟨cs', hQ, himp⟩ := ih x s n cs _ a' st' (hT x) hr
    refine ⟨cs', hQ, fun hall ↦ ?_⟩
    simp only [stopInK, runH, htk, hg]
    exact himp hall
  | sample k ih =>
    intro s n cs st a' st' hT hr0
    have hr : runH (M := Id) H π (k (squeeze π st.sponge).1)
        { st with sponge := (squeeze π st.sponge).2 } = some (a', st') := hr0
    rcases s with _ | s
    · rcases n with _ | n
      · obtain ⟨cs', hQ, -⟩ := ih (squeeze π st.sponge).1 0 0 (cs ++ [(squeeze π st.sponge).1])
          _ a' st' (hT _) hr
        exact ⟨(squeeze π st.sponge).1 :: cs', by simpa using hQ, fun _ ↦ hr0⟩
      · obtain ⟨cs', hQ, himp⟩ := ih (squeeze π st.sponge).1 0 n
          (cs ++ [(squeeze π st.sponge).1]) _ a' st' (hT _) hr
        refine ⟨(squeeze π st.sponge).1 :: cs', by simpa using hQ, fun hall ↦ ?_⟩
        have hc : inK (squeeze π st.sponge).1 = false := hall _ (by simp)
        simp only [stopInK, runH_sample_eq, hc]
        exact himp (fun x hx ↦ hall x (by simpa using Or.inr hx))
    · obtain ⟨cs', hQ, himp⟩ := ih (squeeze π st.sponge).1 s n (cs ++ [(squeeze π st.sponge).1])
        _ a' st' (hT _) hr
      refine ⟨(squeeze π st.sponge).1 :: cs', by simpa using hQ, fun hall ↦ ?_⟩
      simp only [stopInK, runH_sample_eq]
      exact himp (by simpa using hall)
  | grind bits k ih =>
    intro s n cs st a' st' hT hr
    rcases htk : takeScalar st.proof with _ | ⟨x, rest⟩
    · simp [runH, htk] at hr
    rcases hg : st.sponge.ground with _ | g
    swap
    · simp [runH, htk, hg] at hr
    simp only [runH, htk, hg] at hr
    by_cases hp : powOk bits (absorbNonce π st.sponge x).1 = true
    · simp only [bind, hp, ↓reduceIte] at hr
      obtain ⟨cs', hQ, himp⟩ := ih s n cs _ a' st' hT hr
      refine ⟨cs', hQ, fun hall ↦ ?_⟩
      simp only [stopInK, runH, htk, hg]
      simp only [bind, hp, ↓reduceIte]
      exact himp hall
    · simp [bind, hp] at hr
  | commit ht w r k ih =>
    intro s n cs st a' st' hT hr0
    rcases htk : takeRoot st.proof with _ | ⟨root, low, high, rest⟩
    · simp [runH, htk] at hr0
    rcases hg : st.sponge.ground with _ | g
    swap
    · simp [runH, htk, hg] at hr0
    have hr : runH (M := Id) H π k
        { sponge := absorb π (absorb π st.sponge low dsObserve) high dsObserve, proof := rest,
          roots := st.roots ++ [(root, ht, w, r)] } = some (a', st') := by
      simp only [runH, htk, hg] at hr0
      exact hr0
    obtain ⟨cs', hQ, himp⟩ := ih s n cs _ a' st' hT.2 hr
    refine ⟨cs', hQ, fun hall ↦ ?_⟩
    simp only [stopInK, runH, htk, hg]
    exact himp hall
  | query i ps k ih =>
    intro s n cs st a' st' hT hr0
    rcases hroot : st.roots[i]? with _ | ⟨root, height, width, row⟩
    · simp [runH, hroot] at hr0
    rcases hop : openH H root height width row ps st.proof with _ | ⟨leaves, rest⟩
    · simp [runH, hroot, hop] at hr0
    have hr : runH (M := Id) H π (k leaves) { st with proof := rest } = some (a', st') := by
      simp only [runH, hroot, hop] at hr0
      exact hr0
    obtain ⟨cs', hQ, -⟩ := ih leaves s n cs _ a' st' (hT leaves) hr
    exact ⟨cs', hQ, fun _ ↦ hr0⟩

/-- **A proof the stopped verifier rejects is not accepted with folds outside `K`.** If the
verifier's run of the program accepts bytes with the folds its reported challenges give, outside
`K`, the stopped program's run accepts them. -/
theorem not_accept_of_stopped {p : ℕ → Prop} (V : VerifierProgram (List E))
    (hT : Tracks p (fun cs a ↦ a.take Whir.initialFold = (cs.drop 1).take Whir.initialFold) [] V)
    (st : PcsState) (folds : List E) (s : PcsState)
    (hb : runH (M := Id) H π (stopInK 1 Whir.initialFold V) st = none)
    (hrun : runH (M := Id) H π V st = some (folds, s))
    (hall : (folds.take Whir.initialFold).all (fun x ↦ !inK x) = true) : False := by
  obtain ⟨cs', hQ, himp⟩ := runH_stopInK_of_tracks H π V 1 Whir.initialFold [] st folds s hT hrun
  rw [List.nil_append] at hQ
  have := himp (by
    rw [← hQ]
    intro x hx
    simpa using List.all_eq_true.1 hall x hx)
  rw [hb] at this
  exact absurd this (by simp)

theorem id_bind_eq {α β : Type} (x : Id α) (f : α → Id β) : x >>= f = f x := rfl

theorem id_pure_eq {α : Type} (x : α) : (pure x : Id α) = x := rfl

/-- The end of the opening in the layout, on the bytes of the opening: the verifier's run of `V`,
and the check that its folds are outside `K`. -/
def endOf (V : VerifierProgram (List E)) (sp : Sponge) (roots : List (Digest320 × ℕ × ℕ × ℕ))
    (proof : Bytes) : Id (Option Bytes) := do
  let some folds ← (do
      let r ← runH (M := Id) H π V ⟨sp, proof, roots⟩
      match r with
      | some (folds, s) => pure (if s.proof.isEmpty then some folds else none)
      | none => pure none) | pure none
  return if (folds.take Whir.initialFold).all fun x ↦ !inK x then some proof else none

/-- **The end of the opening rejects the stopped run's bytes.** -/
theorem endOf_none {p : ℕ → Prop} (V : VerifierProgram (List E))
    (hT : Tracks p (fun cs a ↦ a.take Whir.initialFold = (cs.drop 1).take Whir.initialFold) [] V)
    (sp : Sponge) (roots : List (Digest320 × ℕ × ℕ × ℕ)) (front : Bytes)
    (hb : ∀ (back : Bytes) (roots : List (Digest320 × ℕ × ℕ × ℕ)),
      runH (M := Id) H π (stopInK 1 Whir.initialFold V) ⟨sp, front ++ back, roots⟩ = none)
    (back : Bytes) : endOf H π V sp roots (front ++ back) = pure none := by
  unfold endOf
  rcases hrun : runH (M := Id) H π V ⟨sp, front ++ back, roots⟩ with _ | ⟨folds, s⟩
  · simp only [id_bind_eq, id_pure_eq]
  · by_cases hemp : s.proof.isEmpty = true
    · by_cases hall : (folds.take Whir.initialFold).all (fun x ↦ !inK x) = true
      · exact (not_accept_of_stopped H π V hT _ folds s (hb back roots) hrun hall).elim
      · simp only [id_bind_eq, id_pure_eq, hemp, hall, ↓reduceIte]
        rfl
    · simp only [id_bind_eq, id_pure_eq, hemp]
      rfl

/-- **For every tree hash and every permutation, the honest prover and the stopped one give the
same proof**, on an admitted layout: where no fold challenge of level `0` is in `K` the two runs
are one, and where one is both give none. -/
theorem zkProveH_eq_stop {n logInvRate : ℕ} (hvalid : ZkValid n logInvRate)
    (committed : Committed ⟨n + 2, logInvRate⟩) (p : Vector E n) (fuel : ℕ) :
    Prover.Zk.proveH (M := Id) H π committed p fuel =
      zkProveStopH (M := Id) H π committed p fuel := by
  obtain ⟨first, rest, hl, hfold, -, -, -⟩ := ladder_zkValid hvalid
  unfold Prover.Zk.proveH zkProveStopH
  split
  · rfl
  · simp only [Prover.proveH, proveStopH, verifyFoldsH, hl, id_bind_eq]
    generalize oodPointWith π _ _ = oodPoint
    generalize claimSeedWith π _ _ _ = seed
    have hT := tracks_verifyWhir (p := fun _ ↦ True) (fun _ ↦ trivial) first rest hfold (n + 2)
      (point p).toList (committed.claimAt (point p)).value oodPoint committed.commitment.oodValue
    rcases runFromH_stop_cases H π fuel (verifyWhir (first :: rest) (n + 2) (point p).toList
      (committed.claimAt (point p)).value oodPoint committed.commitment.oodValue) 1 Whir.initialFold
      (some (proveWhir (first :: rest) (n + 2) committed.words.toArray (point p).toList oodPoint))
      ⟨seed, [], none⟩ [(committed.tree, Shape.lanes ⟨n + 2, logInvRate⟩)] with
      h | ⟨front, hf, hp, hb⟩
    · simp only [Option.map_some] at h
      rw [h]
      rfl
    · simp only [Option.map_some] at hf hp
      rw [hf]
      dsimp only
      have e := endOf_none H π (verifyWhir (first :: rest) (n + 2) (point p).toList
        (committed.claimAt (point p)).value oodPoint committed.commitment.oodValue) hT
        ⟨seed, [], none⟩
        [(committed.commitment.root, levelHeight (n + 2) first.whir, Shape.lanes ⟨n + 2, logInvRate⟩,
          Shape.lanes ⟨n + 2, logInvRate⟩)] front (fun back roots ↦ hb back roots)
      have e0 := e []
      rw [List.append_nil] at e0
      split
      · next proof hR1 =>
        obtain ⟨back, rfl⟩ := hp proof hR1
        exact (e back).trans e0.symm
      · exact e0.symm

end Fixed

/-! ## The two real worlds have one law -/

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (H : Bytes → m Digest320) (π : KeccakState → m KeccakState)

include hpure hbind

/-- A monad morphism commutes with the stopped opening. -/
theorem proveStopH_natural {shape : Shape} (committed : Committed shape) (point : Vector E shape.n)
    (fuel : Nat) :
    φ (proveStopH H π committed point fuel) =
      proveStopH (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) committed point fuel := by
  unfold proveStopH
  split
  · simp only [hbind, LeanPcs.Natural.oodPointWith_natural φ hpure hbind,
      LeanPcs.Natural.claimSeedWith_natural φ hpure hbind,
      LeanPcs.Prover.runFromH_natural φ hpure hbind]
  · exact hpure _

/-- A monad morphism commutes with the stopped opening in the layout. -/
theorem zkProveStopH_natural {n' logInvRate : Nat} (committed : Committed ⟨n' + 2, logInvRate⟩)
    (p : Vector E n') (fuel : Nat) :
    φ (zkProveStopH H π committed p fuel) =
      zkProveStopH (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) committed p fuel := by
  unfold zkProveStopH
  split
  · exact hpure _
  · simp only [hbind, proveStopH_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    rcases r with _ | proof
    · exact hpure _
    · simp only [hbind, verifyFoldsH_natural φ hpure hbind]
      refine bind_congr fun r ↦ ?_
      rcases r with _ | folds <;> exact hpure _

/-- **A monad morphism commutes with `realWorldStopWith`.** -/
theorem realWorldStopWith_natural (lift : ∀ {α : Type}, Rpm.Comp α → m α)
    (distinguisher : ZeroKnowledgeDistinguisher) :
    φ (realWorldStopWith H π lift distinguisher) =
      realWorldStopWith (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) (fun c ↦ φ (lift c))
        distinguisher := by
  simp only [realWorldStopWith, hbind]
  refine bind_congr fun choice ↦ ?_
  split
  · simp only [hbind]
    refine bind_congr fun masks ↦ ?_
    simp only [Prover.Zk.commitH_natural φ hpure hbind]
    refine bind_congr fun c ↦ ?_
    rcases c with _ | committed
    · exact hpure _
    · simp only [hbind]
      refine bind_congr fun ⟨p, decide⟩ ↦ ?_
      simp only [zkProveStopH_natural φ hpure hbind]
  · exact hpure _

end Natural

/-- **The real world and the stopped one are one computation** where the honest opening and the
stopped one are, whatever the monad. -/
theorem realWorldWith_eq_stop {m : Type → Type} [Monad m] (H : Bytes → m Digest320)
    (π : KeccakState → m KeccakState) (lift : ∀ {α : Type}, Rpm.Comp α → m α)
    (distinguisher : ZeroKnowledgeDistinguisher)
    (h : ∀ (n logInvRate : ℕ), ZkValid n logInvRate → ∀ (committed : Committed ⟨n + 2, logInvRate⟩)
      (p : Vector E n) (fuel : ℕ),
      Prover.Zk.proveH H π committed p fuel = zkProveStopH H π committed p fuel) :
    realWorldWith H π lift distinguisher = realWorldStopWith H π lift distinguisher := by
  simp only [realWorldWith, realWorldStopWith]
  refine bind_congr fun choice ↦ ?_
  split
  · next hv =>
    refine bind_congr fun masks ↦ ?_
    refine bind_congr fun c ↦ ?_
    rcases c with _ | committed
    · rfl
    · refine bind_congr fun ⟨p, decide⟩ ↦ ?_
      rw [h _ _ hv]
  · rfl

/-- **The real game and the stopped real game are one computation for every permutation fixed
from the start.** -/
theorem simulateQ_fixedPerm_zkGame (σ : Equiv.Perm KeccakState)
    (distinguisher : ZeroKnowledgeDistinguisher) :
    simulateQ (Common.fixedPermutationOracles σ) (simulateQ toModel (zkGame distinguisher)) =
      simulateQ (Common.fixedPermutationOracles σ) (simulateQ toModel (zkGameStop distinguisher)) := by
  let F := Common.fixedPermutationOracles σ
  let π0 : KeccakState → Id KeccakState := fun y ↦ σ y
  let φ : ∀ {α : Type}, OracleComp ZSpec α → ProbComp α :=
    fun c ↦ simulateQ F (simulateQ toModel c)
  have hp : ∀ {α : Type} (a : α), φ (pure a) = pure a := fun _ ↦ by simp [φ]
  have hb : ∀ {α β : Type} (x : OracleComp ZSpec α) (f : α → OracleComp ZSpec β),
      φ (x >>= f) = φ x >>= fun a ↦ φ (f a) := fun _ _ ↦ by simp [φ]
  let φ0 : ∀ {α : Type}, Id α → ProbComp α := fun x ↦ pure x
  have hp0 : ∀ {α : Type} (a : α), φ0 (pure a) = pure a := fun _ ↦ rfl
  have hb0 : ∀ {α β : Type} (x : Id α) (f : α → Id β),
      φ0 (x >>= f) = φ0 x >>= fun a ↦ φ0 (f a) :=
    fun x f ↦ (pure_bind x (fun a ↦ (pure (f a) : ProbComp _))).symm
  have hπ : (fun x ↦ φ (callPi x)) = fun x ↦ φ0 (π0 x) := by
    funext x
    simp [φ, φ0, π0, F, callPi, toModel, Common.fixedPermutationOracles]
  have hH : (fun x ↦ φ (callH x)) = fun x ↦ φ0 (shake256_320With (M := Id) π0 x) := by
    funext x
    have h1 : φ (callH x) = simulateQ F (shake256_320With Common.queryPermutation x) := by
      simp [φ, callH, toModel]
    rw [h1, LeanPcs.Natural.shake256_320With_natural (fun c ↦ simulateQ F c)
      (fun _ ↦ simulateQ_pure _ _) (fun _ _ ↦ simulateQ_bind _ _ _),
      LeanPcs.Natural.shake256_320With_natural φ0 hp0 hb0]
    congr 1
  have e1 := realWorldWith_natural φ hp hb callH callPi liftZ distinguisher
  have e2 := realWorldStopWith_natural φ hp hb callH callPi liftZ distinguisher
  refine e1.trans (Eq.trans ?_ e2.symm)
  rw [hπ, hH]
  refine realWorldWith_eq_stop _ _ _ _ fun n logInvRate hv committed p fuel ↦ ?_
  rw [← Prover.Zk.proveH_natural φ0 hp0 hb0, ← zkProveStopH_natural φ0 hp0 hb0,
    zkProveH_eq_stop _ _ hv]

/-- **The real world and the real world with the stopped opening output `true` with one
probability**, against the lazily sampled permutation. -/
theorem zkGame_pr_eq_stop (distinguisher : ZeroKnowledgeDistinguisher) :
    Pr{let b ← Common.runWithRandomPermutation (simulateQ toModel (zkGame distinguisher))}[
        b = true] =
      Pr{let b ← Common.runWithRandomPermutation (simulateQ toModel (zkGameStop distinguisher))}[
        b = true] :=
  Common.prEvent_runWithRandomPermutation_congr _ _ _ fun σ ↦ by
    rw [simulateQ_fixedPerm_zkGame]

/-! ## The transfer, from the stopped game -/

section Cost

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → Nat}
  {H : Bytes → OracleComp spec Digest320} {F : KeccakState → OracleComp spec KeccakState}
  (hc : Calls.HashCost w H F)

include hc

/-- **The stopped opening** costs at most the opening's. -/
theorem proveStopH_cost {shape : Shape} (hv : shape.Valid) (committed : Committed shape)
    (point : Vector E shape.n) (fuel : Nat) :
    Common.QueryCostAtMost (proveStopH H F committed point fuel) w
      (32 + 8 + (1 + 7 * Calls.levelCost (Calls.proverCosts fuel 192 54 192))) := by
  obtain ⟨first, rest, hl, hcr⟩ := Calls.ladder_crude hv
  simp only [proveStopH, hl]
  have hn := hv.2.1
  unfold LeanPcs.maxVariables at hn
  have hcb := hcr.2
  refine Calls.cost_bind (a := 32)
    (b := 8 + (1 + 7 * Calls.levelCost (Calls.proverCosts fuel 192 54 192)))
    ((Calls.oodPointWith_cost hc _ _).mono hn) (fun _ ↦ ?_) (by omega)
  refine Calls.cost_bind (a := 8) (b := 1 + 7 * Calls.levelCost (Calls.proverCosts fuel 192 54 192))
    ((Calls.claimSeedWith_cost hc _ _ _).mono ?_) (fun _ ↦ ?_) le_rfl
  · have : Calls.blocks (90 + 24 * shape.n) ≤ Calls.blocks (90 + 24 * 32) :=
      Calls.blocks_mono (by omega)
    have h7 : Calls.blocks (90 + 24 * 32) = 7 := by decide
    omega
  refine Calls.runFromH_cost hc fuel 192 54 192 (post := fun _ ↦ True) _ _ _ _ _
    (pCost_stopInK _ _ _ _ ?_)
    (wordsLe_stopScript _ _ _ (Calls.wordsLe_proveWhir _ _ _ _ _ fun l hm ↦ ?_))
  · refine (Calls.verifyWhir_cost (c := Calls.proverCosts fuel 192 54 192) ?_ (fun _ _ _ ↦ le_rfl)
      (le_refl _) (first :: rest) _ _ _ _ _ hn (fun l hm ↦ ⟨(hcb l hm).1, (hcb l hm).2.1⟩)
      (fun l hm ↦ ?_)).mono (fun _ h ↦ h) ?_
    · intro a b hab
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hab)) 2
    · have := (hcb l (List.mem_of_mem_tail hm)).2.2
      show _ ≤ 54
      omega
    · have := hcr.1
      have := Nat.mul_le_mul_right (Calls.levelCost (Calls.proverCosts fuel 192 54 192)) this
      show 1 + _ ≤ _
      omega
  · have := (hcb l (List.mem_of_mem_tail hm)).1
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) this
    omega

/-- **The stopped opening in the layout** costs at most the opening's and the verifier's run's. -/
theorem zkProveStopH_cost' {n logInvRate : Nat} (hv : ZkValid n logInvRate)
    (committed : Committed ⟨n + 2, logInvRate⟩) (p : Vector E n) (fuel : Nat) :
    Common.QueryCostAtMost (zkProveStopH H F committed p fuel) w
      ((32 + 8 + (1 + 7 * Calls.levelCost (Calls.proverCosts fuel 192 54 192))) +
        (32 + 8 + (1 + 7 * Calls.levelCost (Calls.verifierCosts 54 192)))) := by
  unfold zkProveStopH
  split
  · exact Calls.cost_pure _ _
  · refine Calls.cost_bind (proveStopH_cost hc hv.1 _ _ _) (fun r ↦ ?_) (b := 32 + 8 + (1 + 7 *
      Calls.levelCost (Calls.verifierCosts 54 192))) le_rfl
    rcases r with _ | proof
    · exact Calls.cost_pure _ _
    · refine Calls.cost_bind (Calls.verifyFoldsH_cost hc hv.1 _ _ _) (fun r ↦ ?_) (b := 0)
        (by omega)
      rcases r with _ | folds
      · exact Calls.cost_pure _ _
      · exact Calls.cost_pure _ _

end Cost

/-- **The stopped opening** costs at most `2^81` calls, as the honest opening (`HonestCalls`). -/
theorem zkProveStopH_cost {n logInvRate : Nat} (hv : ZkValid n logInvRate)
    (committed : Committed ⟨n + 2, logInvRate⟩) (p : Vector E n) :
    Common.QueryCostAtMost (zkProveStopH callH callPi committed p proverFuel) zCost (2 ^ 81) := by
  refine (zkProveStopH_cost' hashCost_zCost hv committed p proverFuel).mono ?_
  unfold proverFuel
  simp only [Calls.levelCost, Calls.proverCosts, Calls.verifierCosts, Calls.blocks]
  norm_num

/-- **From the real world to `H1` with the stopped opening**, as `RealCloseRom`: the statement's
real world on the left, `romStopWorld` on the right. -/
def RealCloseRomStop : Prop :=
  ∀ (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat), distinguisher.CallsAtMost Q →
    ENNReal.ofReal (Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true)) ≤
        Pr{let b ← romStopWorld distinguisher}[b = true] +
          ((Q + 2 ^ 82 : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508 ∧
      Pr{let b ← romStopWorld distinguisher}[b = true] ≤
        ENNReal.ofReal (Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true)) +
          ((Q + 2 ^ 82 : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508

/-- **The game's permutation calls** on lanes, with the stopped opening: the distinguisher's `Q`
and the honest prover's `2^82`. -/
theorem zkGameStop_cost {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (hD : distinguisher.CallsAtMost Q) :
    Common.QueryCostAtMost (zkGameStop distinguisher) zCost (Q + 2 ^ 82) := by
  have calls : HonestCalls := honestCalls
  unfold zkGameStop realWorldStopWith
  refine liftZ_bind_cost distinguisher Q (2 ^ 82) _ hD _ fun choice rest hrest ↦ ?_
  split
  · next hvalid =>
    refine liftZ_liftCoins_bind_cost _ _ _ fun masks hmasks ↦ ?_
    have hlen : masks.length ≤ zkAttempts :=
      (length_of_mem_support_draws _ _ masks hmasks).le
    refine (cost_bind_of_support (b := rest + 2 ^ 81)
      (calls.commit _ _ hvalid choice.data masks hlen) fun c hc ↦ ?_).mono (by omega)
    rcases c with _ | committed
    · trivial
    · refine liftZ_bind_cost _ rest (2 ^ 81) _ (hrest committed.commitment) _
        fun ⟨p, decide⟩ left hleft ↦ ?_
      refine ((zkProveStopH_cost hvalid committed p).bind
        (b := left) fun proof ↦ liftZ_cost _ _ (hleft proof)).mono (by omega)
  · trivial

/-- **The transfer game of the stopped real world**: nothing before, the whole stopped game as the
adversary, nothing after. -/
def zkStopTransferGame (distinguisher : ZeroKnowledgeDistinguisher) : OracleComp D2Spec Bool :=
  Common.rpmGame2 (pure ()) (fun _ ↦ zkAdversaryStop distinguisher) (fun _ a ↦ pure a)

/-- **The transfer game's permutation calls**, with the stopped opening. -/
theorem zkStopTransferGame_cost {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (hD : distinguisher.CallsAtMost Q) :
    Common.QueryCostAtMost (zkStopTransferGame distinguisher)
      (Common.queryCost2 (Dg := Common.DigestBytes320) Common.padding320) (Q + 2 ^ 82) := by
  have hA : Common.QueryCostAtMost (zkAdversaryStop distinguisher)
      (Common.queryCost (Dg := Common.DigestBytes320) (St := Common.KState320) Common.padding320)
      (Q + 2 ^ 82) :=
    cost_simulateQ toRSpec zCost _ cost_toRSpec (zkGameStop_cost hD)
  have hE := cost_simulateQ Common.advEmbed _ _ cost_advEmbed hA
  simpa [zkStopTransferGame, Common.rpmGame2] using hE

/-- **The stopped real world is the transfer game's real world**, in distribution. -/
theorem realWorldStop_evalDistEq (distinguisher : ZeroKnowledgeDistinguisher) :
    Common.runWithRandomPermutation (simulateQ toModel (zkGameStop distinguisher)) =ᵈ
      Common.realGame2 Common.padding320 Common.KState320.zero
        (zkStopTransferGame distinguisher) := by
  rw [Common.runWithRandomPermutation, realGame2_eq, zkStopTransferGame, Common.rpmGame2,
    ← QueryImpl.simulateQ_compose]
  simp only [simulateQ_pure, pure_bind, bind_pure, zkAdversaryStop, ← QueryImpl.simulateQ_compose]
  have h := (relabel (zkGameStop distinguisher) []).map Prod.fst
  rw [show LeanVM.RpmVcv.logMap state320Equiv.symm [] = [] from rfl] at h
  simp only [Functor.map_map] at h
  simpa [StateT.run'_eq] using h.symm

/-- **From the real world to `H1` with the stopped opening.** -/
theorem real_close_romStop : RealCloseRomStop := by
  intro distinguisher Q hD
  obtain ⟨h1, h2⟩ := Common.transfer2_320 (pure ()) (fun _ ↦ zkAdversaryStop distinguisher)
    (fun _ a ↦ pure a) (fun _ _ ↦ trivial) (Q + 2 ^ 82) (zkStopTransferGame_cost hD) (· = true)
  have hr : ENNReal.ofReal (Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true)) =
      Pr{let b ← (Common.realGame2 Common.padding320 Common.KState320.zero
        (zkStopTransferGame distinguisher))}[b = true] := by
    rw [Rpm.Pr_run, toOracleComp_realWorld, zkGame_pr_eq_stop]
    exact (realWorldStop_evalDistEq distinguisher).prEvent_eq _
  have hi : Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
      Common.advS2 Common.padding320 Common.KState320.zero
        ((fun _ ↦ zkAdversaryStop distinguisher) x) >>= fun a ↦
          (fun _ a ↦ (pure a : OracleComp HFSpec Bool)) x a) =
      romStopWorld distinguisher := by
    simp only [simulateQ_pure, pure_bind, bind_pure, romStopWorld]
  rw [hi] at h1 h2
  rw [hr]
  exact ⟨h1, h2⟩

end LeanPcs.Zk

end
