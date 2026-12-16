module

public import LeanVM.Pcs.Complete.ExpCost

/-!
# The queries of the honest prover's run

`runFromWithHash` (the prover's run beside the verifier's program) over the two calls: at most
`n · proverFactor` queries for a program of cost `n` (`PcsProgram.Costs`), all of them short when
the script commits rows of at most `195` words, and it follows the duplex discipline.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Prover (Script Tree buildTreeWithHash leafDigestsWithHash levelsWithHash findNonceM)
open OracleComp OracleSpec

/-! ## Scripts that commit short rows -/

/-- **The matrices a script commits have rows of at most `B` words.** -/
def ScriptWordsLE {α : Type} (B : ℕ) : Script α → Prop
  | .ret _ => True
  | .send _ k => ScriptWordsLE B k
  | .sample k => ∀ c, ScriptWordsLE B (k c)
  | .grind k => ScriptWordsLE B k
  | .commit W k => (∀ x, (W x).length ≤ B) ∧ ScriptWordsLE B k
  | .query k => ∀ r, ScriptWordsLE B (k r)

/-- The same of an optional script, trivially for none. -/
def OptWordsLE {α : Type} (B : ℕ) : Option (Script α) → Prop
  | none => True
  | some S => ScriptWordsLE B S

namespace ScriptWordsLE

variable {α β : Type} {B : ℕ}

theorem bind {p : Script α} {f : α → Script β} (hp : ScriptWordsLE B p)
    (hf : ∀ a, ScriptWordsLE B (f a)) : ScriptWordsLE B (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | send x k ih => exact ih hp
  | sample k ih => exact fun c ↦ ih c (hp c)
  | grind k ih => exact ih hp
  | commit W k ih => exact ⟨hp.1, ih hp.2⟩
  | query k ih => exact fun r ↦ ih r (hp r)

theorem ret' (a : α) : ScriptWordsLE B (Script.ret a) := trivial

theorem sendList : ∀ l : List E, ScriptWordsLE B (Script.sendList l)
  | [] => trivial
  | _ :: l => sendList l

theorem sendE (x : E) : ScriptWordsLE B (Script.sendE x) := trivial

theorem sampleE : ScriptWordsLE B Script.sampleE := fun _ ↦ trivial

theorem sampleN : ∀ n, ScriptWordsLE B (Script.sampleN n)
  | 0 => trivial
  | n + 1 => bind sampleE fun _ ↦ bind (sampleN n) fun _ ↦ trivial

theorem grindBits (bits : ℕ) : ScriptWordsLE B (Script.grindBits bits) := by
  unfold Script.grindBits
  split <;> exact trivial

theorem queryS : ScriptWordsLE B Script.queryS := fun _ ↦ trivial

theorem follow [Inhabited α] : ∀ p : VerifierProgram α, ScriptWordsLE B (Script.follow p)
  | .ret _ => trivial
  | .sample k => fun c ↦ follow (k c)
  | .grind _ k => follow k
  | .fail => trivial
  | .read _ => trivial
  | .commit .. => trivial
  | .query .. => trivial

theorem sumcheckBy {σ : Type} (round : σ → List E) (fold : σ → E → σ) :
    ∀ (modes : List (Option E)) (st : σ), ScriptWordsLE B (LeanVM.Prover.sumcheckBy round fold modes st)
  | [], _ => trivial
  | _ :: modes, _ =>
    bind (sendList _) fun _ ↦ bind sampleE fun _ ↦ bind (sumcheckBy round fold modes _) fun _ ↦ trivial

theorem foldRoundsA (k : ℕ) (w p : Array E) : ScriptWordsLE B (LeanVM.Prover.foldRoundsA k w p) :=
  bind (sumcheckBy _ _ _ _) fun _ ↦ trivial

end ScriptWordsLE

/-! ## The honest prover's script -/

open LeanPcs.Prover (LaneRandomness SwitchRandomness levelLanes encodeFirst encodeNext proveWhir)

theorem levelLanes_length {A : Type} [Zero A] [Add A] (level : Level) (message : Array A)
    (r : LaneRandomness A) : (levelLanes level message r).length = 2 ^ level.fold := by
  simp [levelLanes, LeanPcs.Prover.messageLanes]

theorem encodeNext_length (level : Level) (lanes : List (List E)) (g : List E) (x : ℕ) :
    (encodeNext level lanes g x).length ≤ 3 * lanes.length + 3 := by
  unfold encodeNext encodeNext.leavesOf
  have key : ∀ l : List (Array E), (l.flatMap fun code ↦ [(code.getD x 0).c0,
      (code.getD x 0).c1, (code.getD x 0).c2]).length = 3 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]; omega
  rw [key]
  simp only [List.length_map, List.length_append]
  split
  · simp
  · simp; omega

theorem encodeFirst_length (level : Level) (lanes : List (List K)) (x : ℕ) :
    (encodeFirst level lanes x).length = lanes.length := by
  simp [encodeFirst, encodeFirst.leavesOf]

theorem wordsLE_sumcheckRounds (B : ℕ) (level : Level) (lanes : List (List E))
    (weightsOf : E → List (List E)) :
    ScriptWordsLE B (LeanPcs.Prover.sumcheckRounds level lanes weightsOf) := by
  unfold LeanPcs.Prover.sumcheckRounds
  exact ScriptWordsLE.bind (ScriptWordsLE.sendE _) fun _ ↦ ScriptWordsLE.bind
    ScriptWordsLE.sampleE fun _ ↦ ScriptWordsLE.foldRoundsA _ _ _

theorem wordsLE_codeSwitch (level next : Level) (folded : Array E × Array E)
    (rnd : SwitchRandomness) (hf : next.fold ≤ 6) :
    ScriptWordsLE 195 (LeanPcs.Prover.codeSwitch level next folded rnd) := by
  unfold LeanPcs.Prover.codeSwitch
  refine ScriptWordsLE.bind ⟨fun x ↦ ?_, trivial⟩ fun _ ↦ ?_
  · refine (encodeNext_length _ _ _ x).trans ?_
    rw [levelLanes_length]
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hf
    omega
  refine ScriptWordsLE.bind (ScriptWordsLE.sampleN _) fun _ ↦ ScriptWordsLE.bind
    (ScriptWordsLE.sampleN _) fun _ ↦ ScriptWordsLE.bind (ScriptWordsLE.sendE _) fun _ ↦
    ScriptWordsLE.bind (ScriptWordsLE.grindBits _) fun _ ↦ ScriptWordsLE.bind
    (ScriptWordsLE.follow _) fun _ ↦ ScriptWordsLE.bind ScriptWordsLE.sampleE fun _ ↦
    ScriptWordsLE.bind ScriptWordsLE.queryS fun _ ↦ trivial

theorem wordsLE_baseCase (level : Level) (folded : Array E × Array E) (g : List E) :
    ScriptWordsLE 195 (LeanPcs.Prover.baseCase level folded g) := by
  unfold LeanPcs.Prover.baseCase
  exact ScriptWordsLE.bind (ScriptWordsLE.sendE _) fun _ ↦ ScriptWordsLE.bind
    ScriptWordsLE.sampleE fun _ ↦ ScriptWordsLE.bind (ScriptWordsLE.sendList _) fun _ ↦
    ScriptWordsLE.bind (ScriptWordsLE.grindBits _) fun _ ↦ ScriptWordsLE.bind
    (ScriptWordsLE.follow _) fun _ ↦ ScriptWordsLE.bind (ScriptWordsLE.foldRoundsA _ _ _)
    fun _ ↦ ScriptWordsLE.bind ScriptWordsLE.queryS fun _ ↦ trivial

theorem wordsLE_whirLevels : ∀ (levels : List Level) (coins : List SwitchRandomness)
    (lanes : List (List E)) (g : List E) (weightsOf : E → List (List E)),
    (∀ l ∈ levels, l.fold ≤ 6) →
    ScriptWordsLE 195 (LeanPcs.Prover.whirLevels levels coins lanes g weightsOf)
  | [], _, _, _, _, _ => by unfold LeanPcs.Prover.whirLevels; trivial
  | [level], _, lanes, g, weightsOf, _ => by
    unfold LeanPcs.Prover.whirLevels
    exact ScriptWordsLE.bind (wordsLE_sumcheckRounds _ _ _ _) fun _ ↦ wordsLE_baseCase _ _ _
  | level :: next :: rest, randomness :: coins, lanes, _, weightsOf, hf => by
    unfold LeanPcs.Prover.whirLevels
    refine ScriptWordsLE.bind (wordsLE_sumcheckRounds _ _ _ _) fun _ ↦
      ScriptWordsLE.bind (wordsLE_codeSwitch _ _ _ _ (hf next (by simp))) fun _ ↦ ?_
    exact wordsLE_whirLevels (next :: rest) coins _ _ _ fun l hl ↦ hf l (List.mem_cons_of_mem _ hl)
  | _ :: _ :: _, [], _, _, _, _ => by unfold LeanPcs.Prover.whirLevels; trivial

theorem wordsLE_proveWhir (levels : List Level) (lanes : List (List K))
    (claims : List (List E × E)) (coins : List SwitchRandomness) (hf : ∀ l ∈ levels, l.fold ≤ 6) :
    ScriptWordsLE 195 (proveWhir levels lanes claims coins) := by
  unfold proveWhir
  split
  · trivial
  · exact wordsLE_whirLevels _ _ _ _ _ hf

/-! ## The script after a move -/

theorem optWordsLE_afterSend {α : Type} {B : ℕ} {S : Option (Script α)} (h : OptWordsLE B S) :
    OptWordsLE B (Script.afterSend S) := by
  rcases S with _ | S <;> try trivial
  cases S <;> trivial

theorem optWordsLE_afterSample {α : Type} {B : ℕ} {S : Option (Script α)} (c : E)
    (h : OptWordsLE B S) : OptWordsLE B (Script.afterSample c S) := by
  rcases S with _ | S <;> try trivial
  cases S <;> first | trivial | exact h c

theorem optWordsLE_afterGrind {α : Type} {B : ℕ} {S : Option (Script α)} (h : OptWordsLE B S) :
    OptWordsLE B (Script.afterGrind S) := by
  rcases S with _ | S <;> try trivial
  cases S <;> trivial

theorem optWordsLE_afterCommit {α : Type} {B : ℕ} {S : Option (Script α)} (h : OptWordsLE B S) :
    OptWordsLE B (Script.afterCommit S) := by
  rcases S with _ | S <;> try trivial
  cases S <;> first | trivial | exact h.2

theorem optWordsLE_afterQuery {α : Type} {B : ℕ} {S : Option (Script α)} (rows : List (List K))
    (h : OptWordsLE B S) : OptWordsLE B (Script.afterQuery rows S) := by
  rcases S with _ | S <;> try trivial
  cases S <;> first | trivial | exact h rows

theorem wordOf_length {α : Type} {B : ℕ} {S : Option (Script α)} (h : OptWordsLE B S) (x : ℕ) :
    (Script.wordOf S x).length ≤ B := by
  rcases S with _ | S
  · simp [Script.wordOf]
  cases S <;> first | exact h.1 x | simp [Script.wordOf]

/-! ## The prover's run -/

theorem allQ_leafDigests (height : ℕ) {word : Word} (hw : ∀ p, (word p).length ≤ 195) :
    AllQueriesSatisfy (leafDigestsWithHash callKeccak256 height word) Short :=
  allQ_arrayMapM _ _ fun i _ ↦ allQ_queryH₀ (by
    rw [flatMap_kBytes_length]
    have := hw i
    omega)

theorem allQ_buildTree (height : ℕ) {word : Word} (hw : ∀ p, (word p).length ≤ 195) :
    AllQueriesSatisfy (buildTreeWithHash callKeccak256 height word) Short := by
  unfold buildTreeWithHash
  exact allQueriesSatisfy_bind (allQ_leafDigests height hw) fun _ ↦
    allQueriesSatisfy_bind (allQ_levelsM _ _) fun _ ↦ allQ_pure _

/-- **Every query of the prover's run is short**, if its script commits short rows. -/
theorem allQ_runFromWithHash (fuel : ℕ) {α β : Type} :
    ∀ (P : PcsProgram α) (S : Option (Script β)) (sp : Sponge) (cs : List (Tree × ℕ)),
      OptWordsLE 195 S →
      AllQueriesSatisfy (runFromWithHash callKeccak256 callKeccakF1600 fuel P S sp cs) Short
  | .ret _, _, _, _, _ => allQ_pure _
  | .fail, _, _, _, _ => allQ_pure _
  | .read k, S, sp, cs, h => by
    simp only [runFromWithHash]
    exact allQueriesSatisfy_bind (allQ_absorb _ _ _) fun sp' ↦
      allQueriesSatisfy_bind (allQ_runFromWithHash fuel _ _ sp' cs (optWordsLE_afterSend h))
        fun _ ↦ allQ_pure _
  | .sample k, S, sp, cs, h => by
    simp only [runFromWithHash]
    exact allQueriesSatisfy_bind (allQ_squeeze _) fun r ↦
      allQ_runFromWithHash fuel _ _ r.2 cs (optWordsLE_afterSample _ h)
  | .grind bits k, S, sp, cs, h => by
    simp only [runFromWithHash]
    refine allQueriesSatisfy_bind (allQ_findNonceM _ _ _) fun o ↦ ?_
    split
    · exact allQ_pure _
    · exact allQueriesSatisfy_bind (allQ_absorbNonce _ _) fun r ↦
        allQueriesSatisfy_bind (allQ_runFromWithHash fuel k _ r.2 cs (optWordsLE_afterGrind h))
          fun _ ↦ allQ_pure _
  | .commit ht w row k, S, sp, cs, h => by
    simp only [runFromWithHash]
    exact allQueriesSatisfy_bind (allQ_buildTree _ (wordOf_length h)) fun tree ↦
      allQueriesSatisfy_bind (allQ_absorb _ _ _) fun _ ↦
        allQueriesSatisfy_bind (allQ_absorb _ _ _) fun _ ↦
          allQueriesSatisfy_bind (allQ_runFromWithHash fuel k _ _ _ (optWordsLE_afterCommit h))
            fun _ ↦ allQ_pure _
  | .query i ps c k, S, sp, cs, h => by
    simp only [runFromWithHash]
    split
    · exact allQ_pure _
    · exact allQueriesSatisfy_bind (allQ_runFromWithHash fuel _ _ sp cs (optWordsLE_afterQuery _ h))
        fun _ ↦ allQ_pure _

/-- **The prover's run makes at most `n · proverFactor` queries** for a program of cost `n`. -/
theorem isTotalQueryBound_runFromWithHash (fuel height : ℕ) {α β : Type} :
    ∀ (P : PcsProgram α) (S : Option (Script β)) (sp : Sponge) (cs : List (Tree × ℕ)) (n : ℕ)
      (Q : α → Prop), PcsProgram.Costs height P n Q →
      IsTotalQueryBound (runFromWithHash callKeccak256 callKeccakF1600 fuel P S sp cs)
        (n * proverFactor height fuel)
  | .ret _, _, _, _, _, _, _ => trivial
  | .fail, _, _, _, _, _, _ => trivial
  | .read k, S, sp, cs, n, Q, hp => by
    simp only [runFromWithHash]
    refine (isTotalQueryBound_absorb_le (n := (n - 1) * proverFactor height fuel + 0) _ _ _
      fun sp' ↦ isTotalQueryBound_bind (isTotalQueryBound_runFromWithHash fuel height _ _ sp' cs
        (n - 1) Q (hp.2 _)) fun _ ↦ isTotalQueryBound_pure' _ 0).mono ?_
    have h1 := hp.1
    have hF := one_le_proverFactor height fuel
    generalize proverFactor height fuel = F at *
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_mul, one_mul]
    omega
  | .sample k, S, sp, cs, n, Q, hp => by
    simp only [runFromWithHash]
    refine (isTotalQueryBound_squeeze_le (n := (n - 4) * proverFactor height fuel) _
      fun r ↦ isTotalQueryBound_runFromWithHash fuel height _ _ r.2 cs (n - 4) Q (hp.2 _)).mono ?_
    have h1 := hp.1
    have hF := one_le_proverFactor height fuel
    generalize proverFactor height fuel = F at *
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 4 := ⟨n - 4, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_mul]
    nlinarith
  | .grind bits k, S, sp, cs, n, Q, hp => by
    simp only [runFromWithHash]
    refine (isTotalQueryBound_bind (isTotalQueryBound_findNonceM bits sp fuel)
      (n₂ := (n - 5) * proverFactor height fuel + 0 + 2) fun o ↦ ?_).mono ?_
    · split
      · trivial
      · exact isTotalQueryBound_absorbNonce_le (c := (n - 5) * proverFactor height fuel + 0) _ _
          fun r ↦ isTotalQueryBound_bind
          (isTotalQueryBound_runFromWithHash fuel height k _ r.2 cs (n - 5) Q hp.2)
            fun _ ↦ isTotalQueryBound_pure' _ 0
    · have h1 := hp.1
      have hF := fuel_le_proverFactor height fuel
      generalize proverFactor height fuel = F at *
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 5 := ⟨n - 5, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_mul]
      nlinarith
  | .commit ht w row k, S, sp, cs, n, Q, hp => by
    simp only [runFromWithHash]
    refine (isTotalQueryBound_bind (isTotalQueryBound_buildTreeM ht (Script.wordOf S))
      (n₂ := (n - 2) * proverFactor height fuel + 0 + 1 + 1) fun tree ↦
        isTotalQueryBound_absorb_le _ _ _ fun sp0 ↦ isTotalQueryBound_absorb_le _ _ _ fun sp1 ↦
          isTotalQueryBound_bind (isTotalQueryBound_runFromWithHash fuel height k _ sp1
            (cs ++ [(tree, row)]) (n - 2) Q hp.2.2.2.2) fun _ ↦
              isTotalQueryBound_pure' _ 0).mono ?_
    have h1 := hp.2.2.2.1
    have h2 : 2 ^ (ht + 1) ≤ 2 ^ (height + 1) := Nat.pow_le_pow_right (by norm_num) (by
      have := hp.1; omega)
    have hF := pow_le_proverFactor height fuel
    generalize proverFactor height fuel = F at *
    generalize 2 ^ (height + 1) = A at *
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_mul]
    omega
  | .query i ps c k, S, sp, cs, n, Q, hp => by
    simp only [runFromWithHash]
    split
    · trivial
    · refine (isTotalQueryBound_bind (isTotalQueryBound_runFromWithHash fuel height _ _ sp cs
        (n - VerifierProgram.openCost height ps.length) Q (hp.2.2 _)) fun _ ↦
          isTotalQueryBound_pure' _ 0).mono ?_
      rw [Nat.add_zero]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

/-- **The prover's run keeps the duplex discipline**, from a sponge whose state is an earlier
answer. -/
theorem duplexP_runFromWithHash (fuel : ℕ) {α β : Type} (P : PcsProgram α) :
    ∀ (S : Option (Script β)) (sp : Sponge) (cs : List (Tree × ℕ)) (h : List KeccakState),
      sp.state ∈ h →
      DuplexP (runFromWithHash callKeccak256 callKeccakF1600 fuel P S sp cs) h fun _ _ ↦ True := by
  induction P with
  | ret a => intro S sp cs h _; trivial
  | fail => intro S sp cs h _; trivial
  | read k ih =>
    intro S sp cs h hs
    simp only [runFromWithHash]
    exact (duplexP_absorb hs _ _).bind fun sp' h' hsp ↦
      (ih _ _ _ _ _ hsp).bind fun _ _ _ ↦ trivial
  | sample k ih =>
    intro S sp cs h hs
    simp only [runFromWithHash]
    exact (duplexP_squeeze hs).bind fun r h' hr ↦ ih _ _ _ _ _ hr
  | grind bits k ih =>
    intro S sp cs h hs
    simp only [runFromWithHash]
    refine (duplexP_findNonceM bits hs fuel).bind fun r h' hr ↦ ?_
    split
    · trivial
    · exact (duplexP_absorbNonce hr _).bind fun r' h'' hr' ↦
        (ih _ _ _ _ hr').bind fun _ _ _ ↦ trivial
  | commit height width row k ih =>
    intro S sp cs h hs
    simp only [runFromWithHash]
    refine ((hOnly_buildTreeM _ _).duplexP h).bind fun tree h' hh ↦ ?_
    subst hh
    exact (duplexP_absorb hs _ _).bind fun sp0 h0 hs0 ↦ (duplexP_absorb hs0 _ _).bind
      fun sp1 h1 hs1 ↦ (ih _ _ _ _ hs1).bind fun _ _ _ ↦ trivial
  | query i ps c k ih =>
    intro S sp cs h hs
    simp only [runFromWithHash]
    split
    · trivial
    · exact (ih _ _ _ _ _ hs).bind fun _ _ _ ↦ trivial

end LeanPcs.Complete

end
