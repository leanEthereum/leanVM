module

public import LeanVM.Pcs.Zk.Stop.Program
public import LeanVM.Pcs.Zk.Step.EverBad
public import LeanVM.Pcs.Zk.Step.LeafOpen
public import LeanVM.Pcs.Zk.Step.RunIdealOpeningCoins

/-!
# The tables' step and the leaves, with the stopped opening

The statements of the tables' step (`LazyCloseFake`) and of the leaves' event (`M1`) for the
strategy whose opening stops at the first fold challenge of level `0` in `K`. A history that ends
at such a challenge is not bad: the two tables' strategies have sent the same messages and both
end there.

* **The challenges a stopped history is within** (`WithinStop`): `Within`, read up to the first
  fold challenge in `K`. `Completes c coins`: `coins` are the challenges `c` of a history
  (`coinsOf`) with its fold challenges from the first in `K` replaced by any; `goodStop`: some
  good challenges complete `c`. `StopView coins c`: `c` are challenges of a stopped history whose
  fresh challenges are `coins`.
* **The stopped strategy** (`tableMovesStop`, `gameStrategyStop`), its bad histories
  (`GBadStop`) and its environment (`openDriverStop`, `gameMoveStop`, `gameEnvStop`).
* **The statements.** `tableMovesStop_add_invisible` (an invisible table does not change the
  stopped moves), `run_le_idealStop` (the run
  against the ideal opening), `exists_good_completion` and `idealOpening_not_goodStop_le` (the
  bound of the ideal event, with no term for a fold challenge in `K`), and the leaves' forms
  `LeafBadStop`, `LeafOpenStop`, `idealOpening_leafOpenStop_le`.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script stackWordFast)
open LeanPcs.Prover
open OracleComp OracleSpec LeanPcs.ZkAlg
open scoped ENNReal

/-! ## The challenges a stopped history is within -/

/-- **A history is within the challenges `coins` up to its first fold challenge of level `0` in
`K`**: its first challenge is `ε`; each of its next six is the fold challenge of `coins`, if it
and those before it are outside `K`; and each opening of the committed matrix `0` it asks is at
positions of `coins.queries`. -/
def WithinStop (coins : Level0Coins) (history : History) : Prop :=
  (∀ c, (challengesOf history)[0]? = some c → c = coins.epsilon) ∧
  (∀ j c, j < Whir.initialFold → (challengesOf history)[j + 1]? = some c →
    (∀ i ≤ j, ∀ c', (challengesOf history)[i + 1]? = some c' → inK c' = false) →
    coins.alphas[j]? = some c) ∧
  ∀ ps : List Nat, (⟨.query, (0, ps)⟩ : (q : Move Word) × q.Answer) ∈ history →
    ∀ x ∈ ps, x ∈ coins.queries

/-- A history within challenges is within them up to its first fold challenge in `K`. -/
theorem Within.withinStop {coins : Level0Coins} {h : History} (hw : Within coins h) :
    WithinStop coins h :=
  ⟨hw.1, fun j c hj hc _ ↦ hw.2.1 j c hj hc, hw.2.2⟩

/-- A history with no fold challenge of level `0` in `K` is within the challenges it is within
up to the first one. -/
theorem WithinStop.within {coins : Level0Coins} {h : History} (hw : WithinStop coins h)
    (hK : ∀ j c, j < Whir.initialFold → (challengesOf h)[j + 1]? = some c → inK c = false) :
    Within coins h :=
  ⟨hw.1, fun j c hj hc ↦ hw.2.1 j c hj hc fun i hi c' hc' ↦ hK i c' (by omega) hc', hw.2.2⟩

/-- **Challenges that a history is within up to its first fold challenge in `K`, its prefixes
are within.** -/
theorem WithinStop.of_prefix {coins : Level0Coins} {h' h : History} (hp : h' <+: h)
    (hw : WithinStop coins h) : WithinStop coins h' := by
  obtain ⟨t, rfl⟩ := hp
  have hc : challengesOf (h' ++ t) = challengesOf h' ++ challengesOf t := by
    rw [challengesOf, challengesOf, challengesOf, List.filterMap_append]
  have hget : ∀ (j : Nat) (c : E), (challengesOf h')[j]? = some c →
      (challengesOf (h' ++ t))[j]? = some c := fun j c hj ↦ by
    rw [hc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]
    exact hj
  have hback : ∀ (i j : Nat) (c c' : E), i ≤ j → (challengesOf h')[j]? = some c →
      (challengesOf (h' ++ t))[i]? = some c' → (challengesOf h')[i]? = some c' :=
    fun i j c c' hij hj hi ↦ by
      have hlt : i < (challengesOf h').length :=
        lt_of_le_of_lt hij (List.getElem?_eq_some_iff.mp hj).1
      rwa [hc, List.getElem?_append_left hlt] at hi
  exact ⟨fun c hj ↦ hw.1 c (hget 0 c hj),
    fun j c hlt hj hK ↦ hw.2.1 j c hlt (hget (j + 1) c hj) fun i hi c' hc' ↦
      hK i hi c' (hback (i + 1) (j + 1) c c' (by omega) hj hc'),
    fun ps hmem ↦ hw.2.2 ps (List.mem_append_left _ hmem)⟩

/-- **The challenges `coins` complete the challenges `c` of a history after its first fold
challenge in `K`**: the same batching challenge and positions, and each fold challenge of `c`
that is outside `K`, with those before it. -/
def Completes (c coins : Level0Coins) : Prop :=
  coins.epsilon = c.epsilon ∧ coins.queries = c.queries ∧
    ∀ (j : Nat) (x : E), c.alphas[j]? = some x →
      (∀ i ≤ j, ∀ x' : E, c.alphas[i]? = some x' → inK x' = false) → coins.alphas[j]? = some x

/-- Challenges complete themselves. -/
theorem Completes.refl (c : Level0Coins) : Completes c c := ⟨rfl, rfl, fun _ _ h _ ↦ h⟩

/-- **A history is within the challenges that complete its own**, up to its first fold challenge
in `K`. -/
theorem withinStop_of_completes {history : History} {coins : Level0Coins}
    (h : Completes (coinsOf history) coins) : WithinStop coins history := by
  obtain ⟨hε, hq, hα⟩ := h
  have hw := within_coinsOf history
  have key : ∀ j c, j < Whir.initialFold →
      ((challengesOf history)[j + 1]? = some c ↔ (coinsOf history).alphas[j]? = some c) :=
    fun j c hj ↦ by
      show _ ↔ (((challengesOf history).drop 1).take Whir.initialFold)[j]? = some c
      rw [List.getElem?_take_of_lt hj, List.getElem?_drop, Nat.add_comm]
  refine ⟨fun c hc ↦ (hw.1 c hc).trans hε.symm, fun j c hj hc hK ↦ ?_, fun ps hmem x hx ↦ ?_⟩
  · exact hα j c ((key j c hj).mp hc) fun i hi x' hx' ↦
      hK i hi x' ((key i x' (by omega)).mpr hx')
  · rw [hq]
    exact hw.2.2 ps hmem x hx

/-- **Some good challenges complete the challenges `c` of a history.** -/
def goodStop (n logInvRate : Nat) (p : Vector E n) (z : List E) (c : Level0Coins) : Prop :=
  ∃ coins, Completes c coins ∧ good n logInvRate p z coins

/-- Good challenges are good as challenges of a history. -/
theorem good.goodStop {n logInvRate : Nat} {p : Vector E n} {z : List E} {c : Level0Coins}
    (h : good n logInvRate p z c) : goodStop n logInvRate p z c :=
  ⟨c, Completes.refl c, h⟩

/-- **The challenges `c` of a stopped history whose fresh challenges are `coins`**: `coins`
itself if none of its fold challenges is in `K`; otherwise the batching challenge and the fold
challenges of `coins` up to the first in `K`, any after it, and no position. -/
def StopView (coins c : Level0Coins) : Prop :=
  match coins.alphas.findIdx? (fun x ↦ inK x) with
  | none => c = coins
  | some j => c.epsilon = coins.epsilon ∧ c.alphas.take (j + 1) = coins.alphas.take (j + 1) ∧
      c.queries = []

/-! ## The stopped strategy -/

/-- **The prover's moves on a table, stopped**: `tableMoves` of the script that returns at the
first fold challenge of level `0` in `K`. -/
def tableMovesStop (levels : List LeanPcs.Level) (m logInvRate : Nat) (point oodPoint : List E)
    (table : Vector K (2 ^ m)) : Rpm.Free (Move Word) Move.Answer Unit :=
  (stopScript 1 Whir.initialFold
    (LeanPcs.Prover.proveWhir levels m table.toArray point oodPoint)).moves id
    [stackWordFast m logInvRate table.toArray]

/-- `openingMoves`, stopped. -/
def openingMovesStop {n : Nat} (pick : Pick n) (logInvRate : Nat)
    (masks : Vector K (2 ^ (n + 2))) :
    Option (Vector E n × E × List E) → Rpm.Free (GMove n) GMove.Answer Unit
  | none => .pure ()
  | some (p, value, oodPoint) =>
    iopMoves (tableMovesStop (zkLevels n logInvRate) (n + 2) logInvRate (Zk.point p).toList
      oodPoint (pick.opened masks oodPoint p value))

/-- `attemptMoves`, stopped. -/
def attemptMovesStop {n : Nat} (pick : Pick n) (logInvRate : Nat)
    (masks : Vector K (2 ^ (n + 2))) (oodPoint : List E) :
    Rpm.Free (GMove n) GMove.Answer Unit :=
  .query (.announce (evalWords (pick.committed masks) oodPoint))
    (openingMovesStop pick logInvRate masks)

/-- **The Merkle-lazy game as a strategy, its opening stopped** (`gameStrategy`). -/
def gameStrategyStop {n : Nat} (pick : Pick n) (logInvRate : Nat) :
    List (Vector K (2 ^ (n + 2))) → Rpm.Free (GMove n) GMove.Answer Unit
  | [] => .pure ()
  | masks :: rest => .query .plant fun z ↦
    if z.2.all fun x ↦ !inK x then attemptMovesStop pick logInvRate masks z.1
    else gameStrategyStop pick logInvRate rest

/-- **A bad history of the stopped game**: `GBad`, the script's moves read up to the first fold
challenge of level `0` in `K` (`WithinStop`). -/
def GBadStop {n : Nat} (logInvRate : Nat) (data : Vector K (2 ^ n)) (history : GHistory n) :
    Prop :=
  (∃ z : List E × List E, (⟨.plant, z⟩ : (q : GMove n) × q.Answer) ∈ history ∧
    (z.1 ≠ z.2 ∨ z.1.length ≠ n + 2)) ∨
  ∃ (o : E) (p : Vector E n) (v : E) (z' : List E),
    (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ history ∧
      (v ≠ evalWords data p.toList ∨
        (∃ z : List E × List E, (⟨.plant, z⟩ : (q : GMove n) × q.Answer) ∈ history ∧
          (z.2.all fun x ↦ !inK x) = true ∧ z.1 ≠ z') ∨
        ¬∃ coins, good n logInvRate p z' coins ∧ WithinStop coins (iopPart history))

/-- A bad history of the stopped game is a bad history of the game. -/
theorem GBadStop.gBad {n logInvRate : Nat} {data : Vector K (2 ^ n)} {history : GHistory n}
    (h : GBadStop logInvRate data history) : GBad logInvRate data history := by
  rcases h with h | ⟨o, p, v, z', hmem, h | h | h⟩
  · exact .inl h
  · exact .inr ⟨o, p, v, z', hmem, .inl h⟩
  · exact .inr ⟨o, p, v, z', hmem, .inr (.inl h)⟩
  · exact .inr ⟨o, p, v, z', hmem, .inr (.inr fun ⟨coins, hg, hw⟩ ↦
      h ⟨coins, hg, hw.withinStop⟩)⟩

/-! ### An invisible table does not change the stopped moves -/

/-- The stopped script of scalars sent, then a continuation: the scalars, then the stopped
continuation. -/
theorem stopScript_sendList_bind {β : Type} [Inhabited β] (s n : Nat) (F : Unit → Script β) :
    ∀ xs : List E, stopScript s n ((Script.sendList xs).bind F) =
      (Script.sendList xs).bind fun u ↦ stopScript s n (F u)
  | [] => rfl
  | x :: xs => congrArg (Script.send x) (stopScript_sendList_bind s n F xs)

/-- The stopped script of a proof of work, then a continuation: the proof of work, then the
stopped continuation. -/
theorem stopScript_grindBits_bind {β : Type} [Inhabited β] (s n bits : Nat)
    (F : Unit → Script β) :
    stopScript s n ((Script.grindBits bits).bind F) =
      (Script.grindBits bits).bind fun u ↦ stopScript s n (F u) := by
  by_cases hb : bits = 0
  · have : Script.grindBits bits = Script.ret () := by simp [Script.grindBits, hb]
    rw [this]
    rfl
  · have : Script.grindBits bits = Script.grind (Script.ret ()) := by
      simp [Script.grindBits, hb]
    rw [this]
    rfl

/-- **Two stopped scripts that ask a checked challenge are followed alike**, if their stopped
continuations are at each challenge outside `K`: at a challenge in `K` both return. -/
theorem same_stop_sample (G₁ G₂ : E → Script Unit) (ws₁ ws₂ : List Word) (k : Nat)
    (P : History → Prop)
    (hk : ∀ c t, P (⟨.sample, c⟩ :: t) → inK c = false →
      Same ((stopScript 0 k (G₁ c)).moves id ws₁) ((stopScript 0 k (G₂ c)).moves id ws₂) t) :
    ∀ h, P h → Same ((stopScript 0 (k + 1) (Script.sampleE.bind G₁)).moves id ws₁)
      ((stopScript 0 (k + 1) (Script.sampleE.bind G₂)).moves id ws₂) h := by
  intro h hh
  refine same_query P (fun c t hP' ↦ ?_) h hh
  change E at c
  show Same ((if inK c then Script.ret default else stopScript 0 k (G₁ c)).moves id ws₁)
    ((if inK c then Script.ret default else stopScript 0 k (G₂ c)).moves id ws₂) t
  by_cases hK : inK c = true
  · rw [ite_eq_left hK, ite_eq_left hK]
    exact ⟨fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩
  · rw [ite_eq_right hK, ite_eq_right hK]
    exact hk c t hP' (by simpa using hK)

/-- **The fold challenges so far are the first of `alphas`**, from the `i`-th, for `k` more, up
to the first in `K`, and the matrix `0` is opened inside `queries`. -/
def LevelPStop (queries : List Nat) (alphas : List E) (i k : Nat) (h : History) : Prop :=
  (∀ j < k, ∀ c, (challengesOf h)[j]? = some c →
    (∀ j' ≤ j, ∀ c', (challengesOf h)[j']? = some c' → inK c' = false) →
    alphas[i + j]? = some c) ∧ Within0 queries h

/-- **The stopped fold rounds of level `0`** on two tables whose folded tables differ by a table
`q` with zero messages and a zero end are followed alike, as `ground_same`. -/
theorem ground_sameStop (bits : Nat) (cont : Array E × Array E → Script Unit)
    (queries : List Nat) (a₁ a₂ : Word) (rest : List Word) (hrows : ∀ x ∈ queries, a₁ x = a₂ x)
    (epsilon : E) (point oodPoint : List E) {m : Nat} (delta : Vector K (2 ^ m))
    (alphas : List E)
    (hr : ∀ i < Whir.initialFold, ∀ x ∈ LeanVM.Prover.wire none (LeanVM.Prover.prodRound
      (level0Fold epsilon point oodPoint delta (alphas.take i))), x = 0)
    (hf : ∀ x ∈ (level0Fold epsilon point oodPoint delta
      (alphas.take Whir.initialFold)).2.toList, x = 0) :
    ∀ (k i : Nat) (w p q p₂ : Array E) (h : History), i + k = Whir.initialFold →
      (w, q) = level0Fold epsilon point oodPoint delta (alphas.take i) → ArrayPlus p₂ p q →
      LevelPStop queries alphas i k h →
      Same ((stopScript 0 k ((LeanPcs.Prover.groundFoldRounds bits k w p).bind cont)).moves id
          (a₁ :: rest))
        ((stopScript 0 k ((LeanPcs.Prover.groundFoldRounds bits k w p₂).bind cont)).moves id
          (a₂ :: rest)) h := by
  intro k
  induction k with
  | zero =>
    intro i w p q p₂ h hik hst hplus hP
    have hi : i = Whir.initialFold := by omega
    subst hi
    have hq : ∀ x ∈ q.toList, x = 0 := by
      have := hf
      rw [← hst] at this
      exact this
    rw [stopScript_zero, stopScript_zero, hplus.eq_of_zero hq]
    exact moves_same queries a₁ a₂ hrows (cont (w, p)) rest h hP.2
  | succ k ih =>
    intro i w p q p₂ h hik hst hplus hP
    have hi6 : i < Whir.initialFold := by omega
    have hmsg := wire_prodRound_plus w hplus.2.2 (by
      have := hr i hi6
      rwa [← hst] at this)
    rw [groundFoldRounds_succ, groundFoldRounds_succ, hmsg]
    simp only [script_bind_assoc]
    rw [stopScript_sendList_bind, stopScript_sendList_bind]
    have hsend : ∀ x r t, LevelPStop queries alphas i (k + 1) (⟨.send x, r⟩ :: t) →
        LevelPStop queries alphas i (k + 1) t := by
      intro x r t hP'
      refine ⟨fun j hj c hc hg ↦ hP'.1 j hj c (by rwa [challengesOf_send]) fun j' hj' c' hc' ↦
        hg j' hj' c' (by rwa [challengesOf_send] at hc'), hP'.2.tail⟩
    have hgrind : ∀ r t, LevelPStop queries alphas i (k + 1) (⟨.grind, r⟩ :: t) →
        LevelPStop queries alphas i (k + 1) t := by
      intro r t hP'
      refine ⟨fun j hj c hc hg ↦ hP'.1 j hj c (by rwa [challengesOf_grind]) fun j' hj' c' hc' ↦
        hg j' hj' c' (by rwa [challengesOf_grind] at hc'), hP'.2.tail⟩
    refine sends_same queries a₁ a₂ rest (LevelPStop queries alphas i (k + 1)) hsend _ _
      (fun h hh ↦ ?_) _ h hP
    rw [stopScript_grindBits_bind, stopScript_grindBits_bind]
    refine grind_same bits a₁ a₂ rest (LevelPStop queries alphas i (k + 1)) hgrind _ _
      (fun h hh ↦ ?_) h hh
    refine same_stop_sample _ _ _ _ k (LevelPStop queries alphas i (k + 1))
      (fun c t hP' hcK ↦ ?_) h hh
    have hc : alphas[i]? = some c :=
      hP'.1 0 (by omega) c (challengesOf_sample_zero c t) fun j' hj' c' hc' ↦ by
        obtain rfl : j' = 0 := by omega
        obtain rfl : c = c' := Option.some.inj ((challengesOf_sample_zero c t).symm.trans hc')
        exact hcK
    have hst' : ((LeanVM.Prover.prodFold (w, p) c).1, (LeanVM.Prover.prodFold (w, q) c).2) =
        level0Fold epsilon point oodPoint delta (alphas.take (i + 1)) := by
      rw [level0Fold_take_succ epsilon point oodPoint delta alphas hc, ← hst]
      rfl
    refine ih (i + 1) (LeanVM.Prover.prodFold (w, p) c).1 (LeanVM.Prover.prodFold (w, p) c).2
      (LeanVM.Prover.prodFold (w, q) c).2 (LeanVM.Prover.prodFold (w, p₂) c).2 t (by omega) hst'
      (hplus.foldPairsA c) ⟨fun j hj c' hc' hg ↦ ?_, hP'.2.tail⟩
    have := hP'.1 (j + 1) (by omega) c' hc' fun j' hj' c'' hc'' ↦ by
      rcases j' with _ | j'
      · obtain rfl : c = c'' :=
          Option.some.inj ((challengesOf_sample_zero c t).symm.trans hc'')
        exact hcK
      · exact hg j' (by omega) c'' hc''
    rwa [show i + (j + 1) = i + 1 + j by omega] at this

/-- **Adding an invisible table keeps the stopped moves** along every history within the
challenges up to its first fold challenge of level `0` in `K`. -/
theorem tableMovesStop_add_invisible {m logInvRate : Nat} (first : LeanPcs.Level)
    (rest : List LeanPcs.Level) (hfold : first.whir.fold = Whir.initialFold)
    (point oodPoint : List E) (coins : Level0Coins) (table delta : Vector K (2 ^ m))
    (hinv : Invisible m logInvRate point oodPoint coins delta) (history : History)
    (hwithin : WithinStop coins history) :
    Same (tableMovesStop (first :: rest) m logInvRate point oodPoint table)
      (tableMovesStop (first :: rest) m logInvRate point oodPoint (addWords table delta))
      history := by
  obtain ⟨level, bits⟩ := first
  obtain ⟨cont, hK⟩ := exists_levelsA_tail m level bits rest
  have hsample : ∀ t : Vector K (2 ^ m),
      tableMovesStop (⟨level, bits⟩ :: rest) m logInvRate point oodPoint t =
        .query .sample fun c ↦ (stopScript 0 Whir.initialFold
          ((LeanPcs.Prover.groundFoldRounds bits level.fold
            (LeanVM.Prover.basisTableA m [1, c] [.ood point 0, .ood oodPoint 0])
            (LeanVM.Prover.stackTableA m t.toArray)).bind cont)).moves id
            [stackWordFast m logInvRate t.toArray] := fun t ↦ by
    unfold tableMovesStop LeanPcs.Prover.proveWhir
    simp only [hK]
    rfl
  have hfold' : level.fold = Whir.initialFold := hfold
  rw [hsample, hsample]
  refine same_query (WithinStop coins) (fun c t hP ↦ ?_) history hwithin
  change E at c
  have hc : c = coins.epsilon := hP.1 c (challengesOf_sample_zero c t)
  subst hc
  rw [hfold']
  refine ground_sameStop bits cont coins.queries _ _ [] (fun x hx ↦
    (stackWordFast_add_eq table delta (hinv.rows x hx)).symm) coins.epsilon point oodPoint delta
    coins.alphas (fun i hi ↦ hinv.rounds i hi) hinv.folded Whir.initialFold 0 _ _ _ _ t
    (by omega) rfl (arrayPlus_stackTableA table delta) ⟨fun j hj c' hc' hg ↦ ?_,
      fun ps hmem x hx ↦ ?_⟩
  · have := hP.2.1 j c' hj hc' fun i hi c'' hc'' ↦ hg i hi c'' hc''
    simpa using this
  · exact hP.2.2 ps (List.mem_cons_of_mem _ hmem) x hx

/-! ## The stopped environment -/

/-- `openDriver` with the verifier's program stopped. -/
def openDriverStop (n logInvRate : Nat) (levels : Array (Array Digest320))
    (commitment : Commitment) (p : Vector E n) (value : E) (oodPoint : List E)
    (seed : KeccakState) : LazyDriver (List E) :=
  ⟨stopInK 1 Whir.initialFold
      (verifyWhir (zkLevels n logInvRate) (n + 2) (Zk.point p).toList value oodPoint
        commitment.oodValue),
    ⟨seed, [], none⟩,
    [(⟨zkHeight n logInvRate, fun _ ↦ [], levels⟩, (⟨n + 2, logInvRate⟩ : Shape).lanes)],
    [], [], [], false, false, false⟩

/-- `gameMove` with the opening's driver from `openDriverStop`. -/
def gameMoveStop (choice : ZeroKnowledgeChoice) :
    (q : GMove choice.n) → StateT (GameState choice.n) (OracleComp LSpec) q.Answer
  | .plant => gameMove choice .plant
  | .announce oodValue => fun g ↦ do
    let commitment : Commitment :=
      ⟨plantedRoot choice.n choice.logInvRate g.levels, oodValue⟩
    let pd ← lazyOps.lift (choice.choosePoint commitment)
    let value := evalWords choice.data pd.1.toList
    if Zk.hides pd.1 then do
      let w ← openStep choice.n choice.logInvRate commitment pd.1 value
      pure (some (pd.1, value, w.1),
        { g with
          commitment := commitment, decide := some pd.2, claim := some (pd.1, value)
          driver :=
            openDriverStop choice.n choice.logInvRate g.levels commitment pd.1 value w.1 w.2 })
    else
      pure (none, { g with commitment := commitment, decide := some pd.2, claim := none })
  | .iop move => gameMove choice (.iop move)

/-- `gameEnv` on `gameMoveStop`. -/
noncomputable def gameEnvStop {κ : Type} (base : RomBase (StateT κ ProbComp))
    (choice : ZeroKnowledgeChoice) (q : GMove choice.n) :
    StateT (GameState choice.n × (RomSim × κ)) ProbComp q.Answer :=
  inRomS base (gameMoveStop choice q)

/-- `runHas` for the stopped strategy in the stopped environment. -/
noncomputable def runHasStop (pick : (n : Nat) → Vector K (2 ^ n) → Pick n)
    (event : (choice : ZeroKnowledgeChoice) → GHistory choice.n → GameState choice.n → Prop)
    (c : ZeroKnowledgeChoice × (RomSim × RomCache)) : ProbComp Prop :=
  if ZkValid c.1.n c.1.logInvRate then
    masksLaw (c.1.n + 2) >>= fun masks ↦
      (fun y ↦ event c.1 y.1.transcript
          (Rpm.Free.Trace.finalState (GameState.start c.1.n, c.2) y.1).1) <$>
        (gameStrategyStop (pick c.1.n c.1.data) c.1.logInvRate masks).runTrace
          (gameEnvStop plainBase c.1) (GameState.start c.1.n, c.2)
  else pure False

/-! ## The run against the ideal opening -/

/-- **The challenges of the opening of a history are in `B`**: an answer to `announce` gives a
point `p` and an out-of-domain point `z'`, and the challenges of level `0` of the script's moves
of the history (`coinsOf`) are in `B p z'`. -/
def OpenedIn {n : Nat} (B : Vector E n → List E → Level0Coins → Prop) (history : GHistory n) :
    Prop :=
  ∃ (o : E) (p : Vector E n) (v : E) (z' : List E),
    (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ history ∧
      B p z' (coinsOf (iopPart history))

/-- An opening all of whose completions are in `B` has its own challenges in `B`. -/
theorem Opened.openedIn {n : Nat} {B : Vector E n → List E → Level0Coins → Prop}
    {history : GHistory n} (h : Opened B history) : OpenedIn B history := by
  obtain ⟨o, p, v, z', hmem, h⟩ := h
  exact ⟨o, p, v, z', hmem, h _ (within_coinsOf _)⟩

/-- The stopped program of a round polynomial read, then a continuation: the read, then the
stopped continuation. -/
theorem stopInK_roundPoly_bind {B : Type} (s n : Nat) (claim : E)
    (G : List E → VerifierProgram B) :
    stopInK s n ((sumcheckRoundPoly 3 claim none).bind G) =
      (sumcheckRoundPoly 3 claim none).bind fun m ↦ stopInK s n (G m) := rfl

/-- The stopped program of a proof of work, then a continuation: the proof of work, then the
stopped continuation. -/
theorem stopInK_grindProofOfWork_bind {B : Type} (s n bits : Nat)
    (G : Unit → VerifierProgram B) :
    stopInK s n ((VerifierProgram.grindProofOfWork bits).bind G) =
      (VerifierProgram.grindProofOfWork bits).bind fun u ↦ stopInK s n (G u) := by
  by_cases hb : bits = 0
  · have : VerifierProgram.grindProofOfWork bits = .ret () := by
      simp [VerifierProgram.grindProofOfWork, hb]
    rw [this]
    rfl
  · have : VerifierProgram.grindProofOfWork bits = .grind bits (.ret ()) := by
      simp [VerifierProgram.grindProofOfWork, hb]
    rw [this]
    rfl

/-- **The stopped fold rounds are worth at most an event after their challenges, drawn
uniformly**, as `walkBound_foldRounds_le`, at the end value of an event: if what follows them is
worth at most the event at each value of the challenges with none in `K`, and the event holds at
each value of the challenges with one in `K` where more challenges after the first such one make
the end event hold. -/
theorem walkBound_stop_foldRounds_le {B : Type} (Ev : List E → List Nat → Prop) (bits : Nat) :
    ∀ (k : Nat) (claim : E) (G : List E × E → VerifierProgram B)
      (φ : B → List Nat → List E → List Nat → ℝ≥0∞) (hts : List Nat) (cs : List E)
      (qs : List Nat) (g : (Fin k → E) → ProbComp Prop),
      (∀ (a : Fin k → E) (final : E), (∀ x ∈ List.ofFn a, inK x = false) →
        walkBound (endValue Ev) φ (G (List.ofFn a, final)) hts (cs ++ List.ofFn a) qs ≤
          Pr{let b ← g a}[b]) →
      (∀ (a : Fin k → E) (j : Nat), (List.ofFn a).findIdx? (fun x ↦ inK x) = some j →
        (∃ cs', Ev (cs ++ (List.ofFn a).take (j + 1) ++ cs') qs) → ∀ b ∈ support (g a), b) →
      walkBound (endValue Ev) φ (stopInK 0 k ((LeanPcs.foldRounds bits k claim).bind G)) hts cs
          qs ≤
        Pr{let b ← ($ᵗ (Fin k → E)) >>= g}[b]
  | 0, claim, G, φ, hts, cs, qs, g, h, _ => by
    have h0 := h Fin.elim0 claim (by simp)
    simp only [List.ofFn_zero, List.append_nil] at h0
    have hloss : Pr{let _ ← ($ᵗ (Fin 0 → E) : ProbComp (Fin 0 → E))}[True] = 1 :=
      (SampleableType.prEvent_uniformSample_eq_one_iff _).mpr fun _ ↦ trivial
    have heq := prEvent_bind_eq_of_forall_eq ($ᵗ (Fin 0 → E) : ProbComp (Fin 0 → E)) hloss g
      (fun b ↦ b) (ε := Pr{let b ← g Fin.elim0}[b]) fun a ↦ by
        rw [Subsingleton.elim a Fin.elim0]
        simp only [id_map']
    simp only [id_map'] at heq
    rw [heq, stopInK_zero]
    exact h0
  | k + 1, claim, G, φ, hts, cs, qs, g, h, hstop => by
    have hcons : ∀ (c : E) (a : Fin k → E),
        List.ofFn (Fin.cons c a : Fin (k + 1) → E) = c :: List.ofFn a := fun c a ↦ by
      rw [List.ofFn_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    unfold LeanPcs.foldRounds
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq, VerifierProgram.bind_assoc]
    rw [stopInK_roundPoly_bind, walkBound_bind]
    refine walkBound_roundPoly_le claim fun m ↦ ?_
    rw [stopInK_grindProofOfWork_bind, walkBound_bind, walkBound_grindProofOfWork,
      prEvent_uniform_finCons]
    show walkBound (endValue Ev) φ (.sample fun c ↦ if inK c then .fail else stopInK 0 k
      ((LeanPcs.foldRounds bits k (polyEval m c)).bind fun r ↦ G (c :: r.1, r.2))) hts cs qs ≤ _
    simp only [walkBound]
    rw [prEvent_bind_eq_sum]
    refine Finset.sum_le_sum fun c _ ↦ mul_le_mul' le_rfl ?_
    cases hc : inK c with
    | true =>
      simp only [↓reduceIte, walkBound]
      refine iSup₂_le fun cs' hE ↦ ?_
      have h1 := prEvent_eq_one_of_forall_mem_support
        (($ᵗ (Fin k → E)) >>= fun a ↦ g (Fin.cons c a)) (fun b ↦ b) fun b hb ↦ by
          rw [mem_support_bind_iff] at hb
          obtain ⟨a, -, hb⟩ := hb
          refine hstop (Fin.cons c a) 0 ?_ ⟨cs', ?_⟩ b hb
          · rw [hcons, List.findIdx?_cons]
            simp only [hc, ↓reduceIte]
          · rw [hcons]
            exact hE
      simp only [id_map'] at h1
      exact h1.ge
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine walkBound_stop_foldRounds_le Ev bits k _ (fun r ↦ G (c :: r.1, r.2)) φ hts _ qs
        (fun a ↦ g (Fin.cons c a)) (fun a final hall ↦ ?_) (fun a j hj hE ↦ ?_)
      · have := h (Fin.cons c a) final (by
          rw [hcons]
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          exacts [hc, hall x hx])
        rw [hcons] at this
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using this
      · refine hstop (Fin.cons c a) (j + 1) ?_ ?_
        · rw [hcons, List.findIdx?_cons, hj]
          simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.map_some]
        · obtain ⟨cs', hE⟩ := hE
          refine ⟨cs', ?_⟩
          rw [hcons]
          simpa only [List.append_assoc, List.cons_append, List.nil_append, List.take_succ_cons]
            using hE

/-- **The bound of the stopped levels**, as `walkBound_whirLevels_le`: the event is at most as
likely as that more challenges make it hold after the fold challenges of the first level, drawn
uniformly, read up to the first in `K`: at the positions of the query sampling if none is, and
with no position after the first that is. -/
theorem walkBound_stop_whirLevels_le (Ev : List E → List Nat → Prop) (logN lf : Nat)
    (basis : List E → E) (level : Whir.Level) (bits : Nat) (rest : List Level)
    (hrest : rest ≠ []) (s : WhirState) (hs : s.alphas = []) (h0 : Nat) (cs : List E) :
    walkBound (endValue Ev) (fun _ _ cs qs ↦ endValue Ev cs qs)
        (stopInK 0 level.fold (LeanPcs.whirLevels logN lf basis 0 (⟨level, bits⟩ :: rest) s))
        [h0] cs [] ≤
      Pr{let b ← ($ᵗ (Fin level.fold → E)) >>= fun a ↦
          sampleRun (sampleQueries (logN - level.fold + level.logInvRate) level.queries) >>=
            fun r ↦ pure (match (List.ofFn a).findIdx? (fun x ↦ inK x) with
              | none => ∃ cs', Ev (cs ++ List.ofFn a ++ cs') ((r.getD []).map (· % 2 ^ h0))
              | some j => ∃ cs', Ev (cs ++ (List.ofFn a).take (j + 1) ++ cs') [])}[b] := by
  unfold LeanPcs.whirLevels
  simp only [VerifierProgram.bind_eq]
  refine walkBound_stop_foldRounds_le Ev bits level.fold s.claim _ _ _ _ _ _
    (fun a final hall ↦ ?_) (fun a j hj hE b hb ↦ ?_)
  · have hnone : (List.ofFn a).findIdx? (fun x ↦ inK x) = none :=
      List.findIdx?_eq_none_iff.mpr hall
    simp only [hnone]
    cases rest with
    | nil => exact absurd rfl hrest
    | cons next rest' =>
      obtain ⟨next, nextBits⟩ := next
      dsimp only
      simp only [hs, List.nil_append, List.length_ofFn]
      rw [walkBound_bind, walkBound_readCommitment, walkBound_bind]
      refine walkBound_sampleChallenges_le _ _ _ _ _ _ fun ood cs₁ ↦ ?_
      rw [walkBound_bind, walkBound_readScalar]
      refine iSup_le fun oodValue ↦ ?_
      rw [walkBound_bind, walkBound_grindProofOfWork, walkBound_bind]
      rw [← bind_pure_comp]
      refine walkBound_le_sampleRun _ _ (onlySamples_sampleQueriesAux _ _ _) fun queries cs₂ ↦ ?_
      rw [walkBound_bind]
      refine walkBound_sample_le fun lam ↦ ?_
      rw [walkBound_bind, walkBound_queryOpenings_zero (height := h0) _ rfl]
      refine iSup_le fun rows ↦ ?_
      refine (walkBound_le_of_noZero _ (endValue_snoc_le Ev) _ _ _ _
        (noZero_whirLevels _ _ _ _ _ _ (by decide))).trans ?_
      refine iSup₂_le fun cs' h ↦ one_le_prEvent_pure ⟨cs₁ ++ cs₂ ++ [lam] ++ cs', ?_⟩
      simpa [List.append_assoc] using h
  · simp only [hj] at hb
    rw [support_map] at hb
    obtain ⟨r, -, rfl⟩ := hb
    exact hE

/-- The state of the stopped opening's run after the batching challenge. -/
theorem sampledDriver_openDriverStop (n logInvRate : Nat) (levels : Array (Array Digest320))
    (commitment : Commitment) (p : Vector E n) (v : E) (z : List E) (seed state : KeccakState)
    (ε : E) :
    sampledDriver (openDriverStop n logInvRate levels commitment p v z seed) ε state =
      ⟨stopInK 0 Whir.initialFold
          (LeanPcs.whirLevels (n + 2) (((zkLevels n logInvRate).head?.map (·.whir.fold)).getD 0)
            (fun x ↦ eqEval (Zk.point p).toList x + ε * eqEval z x) 0 (zkLevels n logInvRate)
            ⟨v + ε * commitment.oodValue, [], []⟩),
        ⟨state, [], none⟩,
        [(⟨zkHeight n logInvRate, fun _ ↦ [], levels⟩, (⟨n + 2, logInvRate⟩ : Shape).lanes)],
        [], [], [⟨.sample, ε⟩], false, false, false⟩ := rfl

/-- **The view of fresh challenges with no fold challenge in `K`** is the challenges. -/
theorem stopView_of_none {coins : Level0Coins}
    (h : coins.alphas.findIdx? (fun x ↦ inK x) = none) : StopView coins coins := by
  simp only [StopView, h]

/-- **A view of fresh challenges with a fold challenge in `K`**: the batching challenge, the
fold challenges up to the first in `K`, and no position. -/
theorem stopView_of_some {coins c : Level0Coins} {j : Nat}
    (h : coins.alphas.findIdx? (fun x ↦ inK x) = some j) (hε : c.epsilon = coins.epsilon)
    (hα : c.alphas.take (j + 1) = coins.alphas.take (j + 1)) (hq : c.queries = []) :
    StopView coins c := by
  simp only [StopView, h]
  exact ⟨hε, hα, hq⟩

/-- **The ideal driver's challenges of level `0`, with the stopped opening**, as
`idealDriver_coins_le_proved`: the challenges of the stopped history are a view (`StopView`) of
six uniform fold challenges and positions of the law `zkQueries`. -/
theorem idealDriver_coins_leStop {choice : ZeroKnowledgeChoice}
    (hvalid : ZkValid choice.n choice.logInvRate) (levels : Array (Array Digest320))
    (commitment : Commitment) (p : Vector E choice.n) (v : E) (z : List E)
    (seed state : KeccakState) (ε : E) (table : Vector K (2 ^ (choice.n + 2)))
    (rest : E → Rpm.Free (Move Word) Move.Answer Unit)
    (hrest : tableMovesStop (zkLevels choice.n choice.logInvRate) (choice.n + 2)
      choice.logInvRate (Zk.point p).toList z table = .query .sample rest)
    (hz : z.length = choice.n + 2) (B : Vector E choice.n → List E → Level0Coins → Prop) :
    Pr{let w ← ((rest ε).interp (driveIdeal fun _ ↦ (0, []))).run
        (sampledDriver (openDriverStop choice.n choice.logInvRate levels commitment p v z seed) ε
          state)}[B p z (coinsOf w.2.heard)] ≤
      Pr{let b ← idealCoins choice.logInvRate
          (fun p z coins ↦ ∃ c, StopView coins c ∧ B p z c) p z ε}[b] := by
  obtain ⟨first, tail, hl, hfold, -, -, htail⟩ := ladder_zkValid hvalid
  obtain ⟨⟨fold, rate, queries⟩, bits⟩ := first
  obtain rfl : fold = Whir.initialFold := hfold
  have hzl : zkLevels choice.n choice.logInvRate =
      ⟨⟨Whir.initialFold, rate, queries⟩, bits⟩ :: tail := by
    simp only [zkLevels, hl, Option.getD_some]
  have hheight : zkHeight choice.n choice.logInvRate =
      levelHeight (choice.n + 2) ⟨Whir.initialFold, rate, queries⟩ := by
    simp only [zkHeight, hzl, List.head?_cons, Option.map_some, Option.getD_some]
  -- the stopped script follows the stopped program
  have hwf : WeakFollows
      (stopScript 1 Whir.initialFold
        (proveWhir (⟨⟨Whir.initialFold, rate, queries⟩, bits⟩ :: tail) (choice.n + 2)
          table.toArray (Zk.point p).toList z))
      (stopInK 1 Whir.initialFold
        (LeanPcs.verifyWhir (⟨⟨Whir.initialFold, rate, queries⟩, bits⟩ :: tail) (choice.n + 2)
          (Zk.point p).toList v z commitment.oodValue))
      [(levelHeight (choice.n + 2) ⟨Whir.initialFold, rate, queries⟩,
        stackWordFast (choice.n + 2) choice.logInvRate table.toArray)] :=
    weakFollows_stopScript _ _ _ _ _
      (proveWhir_weakFollows (shape := ⟨choice.n + 2, choice.logInvRate⟩) hvalid.1 hl table _ _
        (by simp) hz v commitment.oodValue)
  obtain ⟨k0, hk0⟩ : ∃ k0 : E → Script Unit,
      proveWhir (⟨⟨Whir.initialFold, rate, queries⟩, bits⟩ :: tail) (choice.n + 2) table.toArray
        (Zk.point p).toList z = Script.sample k0 := ⟨_, rfl⟩
  have hstopS : stopScript 1 Whir.initialFold (Script.sample k0) =
      Script.sample fun c ↦ stopScript 0 Whir.initialFold (k0 c) := rfl
  rw [hk0, hstopS, verifyWhir_eq_sample] at hwf
  have hwf' : ∀ c : E, WeakFollows (stopScript 0 Whir.initialFold (k0 c))
      (stopInK 0 Whir.initialFold (LeanPcs.whirLevels (choice.n + 2)
        (((⟨⟨Whir.initialFold, rate, queries⟩, bits⟩ :: tail : List Level).head?.map
          (·.whir.fold)).getD 0)
        (fun x ↦ eqEval (Zk.point p).toList x + c * eqEval z x) 0
        (⟨⟨Whir.initialFold, rate, queries⟩, bits⟩ :: tail)
        ⟨v + c * commitment.oodValue, [], []⟩))
      [(levelHeight (choice.n + 2) ⟨Whir.initialFold, rate, queries⟩,
        stackWordFast (choice.n + 2) choice.logInvRate table.toArray)] := hwf
  rw [tableMovesStop, hzl, hk0, hstopS] at hrest
  simp only [Script.moves] at hrest
  injection hrest with _ hrest
  subst hrest
  -- the run is within the bound of the stopped levels
  have key := idealRun_le_walkBound (coinsEvent (B p z)) (endValue (coinsEvent (B p z)))
    (one_le_endValue _) _ (stopScript 0 Whir.initialFold (k0 ε)) _ state [] _ [] []
    [⟨.sample, ε⟩] false (pure none) (hwf' ε) (.inl rfl)
    (show [(levelHeight (choice.n + 2) ⟨Whir.initialFold, rate, queries⟩,
        stackWordFast (choice.n + 2) choice.logInvRate table.toArray)].map (·.1) =
      [((⟨zkHeight choice.n choice.logInvRate, fun _ ↦ [], levels⟩ : Tree),
        (⟨choice.n + 2, choice.logInvRate⟩ : Shape).lanes)].map (·.1.height) by
      simp [hheight])
  rw [pure_bind] at key
  rw [sampledDriver_openDriverStop, hzl]
  refine (key.trans (walkBound_stop_whirLevels_le _ _ _ _ ⟨Whir.initialFold, rate, queries⟩ _ _
    htail _ rfl _ _)).trans ?_
  -- the positions are those of `zkQueries`, and the challenges read are a view
  have hzq : zkQueries choice.n choice.logInvRate =
      (fun r : Option (List Nat) ↦ (r.getD []).map
          (· % 2 ^ levelHeight (choice.n + 2) ⟨Whir.initialFold, rate, queries⟩)) <$>
        sampleRun (sampleQueries (choice.n + 2 - Whir.initialFold + rate) queries) := by
    simp only [zkQueries, hzl, List.head?_cons, hheight]
  rw [idealCoins, hzq]
  simp only [bind_pure_comp, Functor.map_map]
  refine prEvent_bind_mono _ _ _ fun a ↦ prEvent_mono _ _ _ fun r ↦ ?_
  have hc : challengesOf [(⟨.sample, ε⟩ : (q : Move Word) × q.Answer)] = [ε] := rfl
  intro h
  split at h
  · rename_i hfind
    obtain ⟨cs', h⟩ := h
    rw [hc, coinsEvent_append] at h
    exact ⟨_, stopView_of_none hfind, h⟩
  · rename_i j hfind
    obtain ⟨cs', h⟩ := h
    rw [hc] at h
    have hj : j < Whir.initialFold := by
      have := (List.findIdx?_eq_some_iff_findIdx_eq.mp hfind).1
      rwa [List.length_ofFn] at this
    have h' : B p z ⟨ε, ((List.ofFn a).take (j + 1) ++ cs').take Whir.initialFold, []⟩ := h
    refine ⟨⟨ε, ((List.ofFn a).take (j + 1) ++ cs').take Whir.initialFold, []⟩,
      stopView_of_some (coins := ⟨ε, List.ofFn a, _⟩) hfind rfl ?_ rfl, h'⟩
    show (((List.ofFn a).take (j + 1) ++ cs').take Whir.initialFold).take (j + 1) =
      (List.ofFn a).take (j + 1)
    rw [List.take_take, Nat.min_eq_left (by omega)]
    exact List.take_left' (by rw [List.length_take, List.length_ofFn]; omega)

/-! ## The ideal event -/

set_option warningAsError false in
/-- **Challenges whose first `j` fold challenges are outside `K` are completed to good ones**, if
they are not `Bad`: at a point that hides the data and an out-of-domain point of `n + 2`
coordinates, none in `K`, for at most `2^lowBits - 2` positions, some good challenges have the
batching challenge, the positions and the first `j` fold challenges. -/
theorem exists_good_completion {n logInvRate : Nat} (p : Vector E n) (z : List E)
    (c : Level0Coins) (j : Nat) (hp : Zk.hides p = true) (hz : z.length = n + 2)
    (hzK : ∀ x ∈ z, inK x = false) (hα : c.alphas.length = 6)
    (hpre : ∀ x ∈ c.alphas.take j, inK x = false) (hQ : c.queries.length + 2 ≤ 2 ^ lowBits)
    (hbad : ∀ (e : Nat) (h : n = e + 5), ¬Bad (h ▸ p) c.alphas z c.queries) :
    ∃ coins : Level0Coins, good n logInvRate p z coins ∧ coins.epsilon = c.epsilon ∧
      coins.queries = c.queries ∧ coins.alphas.take j = c.alphas.take j := by
  sorry -- TODO(ZK, part 2, WP-A)

/-- **The lane of no position**: for each of the two attempts, the out-of-domain point a zero of
the lane that vanishes on no point, `9 / 2^192`. A history that stops opens no position. -/
noncomputable def noLaneError : ℝ := 18 / 2 ^ 192

set_option warningAsError false in
/-- **No good challenges complete a view of the challenges of the ideal opening** with
probability at most `goodError`, without its term for a fold challenge in `K` (`foldError`), and
the lane of no position. -/
theorem idealOpening_not_goodStop_le {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (choose : List E → Vector E n × E) (hchoose : ∀ z, Zk.hides (choose z).1 = true)
    (queries : ProbComp (List Nat))
    (hqueries : ∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) :
    Pr{let b ← idealOpening
        (fun p z coins ↦ ∃ c, StopView coins c ∧ ¬goodStop n logInvRate p z c) choose
        queries}[b] ≤
      ENNReal.ofReal (goodError - foldError + noLaneError) := by
  sorry -- TODO(ZK, part 2, WP-A)

/-- **A history of the stopped game that turns bad** has a mismatch, or an opening whose
challenges no good ones complete. -/
theorem everBad_gBadStop {n logInvRate : Nat} {data : Vector K (2 ^ n)} {τ : GHistory n}
    (h : Rpm.Free.EverBad (GBadStop logInvRate data) τ) :
    Mismatch data τ ∨ OpenedIn (fun p z' c ↦ ¬goodStop n logInvRate p z' c) τ := by
  obtain ⟨τ', hp, hbad⟩ := h
  rcases hbad with h | ⟨o, p, v, z', hmem, h | h | h⟩
  · exact .inl (Mismatch.of_prefix hp (.inl h))
  · exact .inl (Mismatch.of_prefix hp (.inr ⟨o, p, v, z', hmem, .inl h⟩))
  · exact .inl (Mismatch.of_prefix hp (.inr ⟨o, p, v, z', hmem, .inr h⟩))
  · refine .inr ⟨o, p, v, z', hp.subset hmem, fun ⟨coins, hc, hg⟩ ↦ h ⟨coins, hg, ?_⟩⟩
    exact (withinStop_of_completes hc).of_prefix (iopPart_prefix hp)

/-! ## The leaves -/

/-- **A history of the stopped game along which some leaf that is not opened is not hidden**:
`LeafBad`, the script's moves read up to the first fold challenge of level `0` in `K`. -/
def LeafBadStop {n : Nat} (logInvRate : Nat) (data : Vector K (2 ^ n)) (τ : GHistory n) : Prop :=
  GBadStop logInvRate data τ ∨
  (∃ z : List E × List E, (⟨.plant, z⟩ : (q : GMove n) × q.Answer) ∈ τ ∧
    (z.2.all fun x ↦ !inK x) = true ∧ ∃ leaf < 2 ^ (n - 4 + logInvRate),
      ¬∃ (p : Vector E n) (coins : Level0Coins),
        good n logInvRate p z.1 coins ∧ coins.queries = [leaf]) ∨
  ∃ (o : E) (p : Vector E n) (v : E) (z' : List E),
    (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ τ ∧
      ∃ leaf < 2 ^ (n - 4 + logInvRate), ¬OpenedAt (iopPart τ) leaf ∧
        ¬∃ coins : Level0Coins,
          good n logInvRate p z' { coins with queries := leaf :: coins.queries } ∧
            WithinStop coins (iopPart τ) ∧
              ∀ q ∈ coins.queries, q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ leaf

/-- **The challenges of a stopped history that leave a leaf not hidden**: those that no good
challenges complete, and those of `LeafLane`. -/
def LeafOpenStop (n logInvRate : Nat) (p : Vector E n) (z : List E) (c : Level0Coins) : Prop :=
  ¬goodStop n logInvRate p z c ∨ LeafLane n logInvRate z c.queries

set_option warningAsError false in
/-- **A view of the challenges of the ideal opening leaves a leaf not hidden** with probability
at most the bound of `idealOpening_not_goodStop_le` and `leafError`. -/
theorem idealOpening_leafOpenStop_le {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (choose : List E → Vector E n × E) (hchoose : ∀ z, Zk.hides (choose z).1 = true)
    (queries : ProbComp (List Nat))
    (hqueries : ∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) :
    Pr{let b ← idealOpening
        (fun p z coins ↦ ∃ c, StopView coins c ∧ LeafOpenStop n logInvRate p z c) choose
        queries}[b] ≤
      ENNReal.ofReal (goodError - foldError + noLaneError + leafError) := by
  sorry -- TODO(ZK, part 2, WP-L)

set_option warningAsError false in
/-- **A history of the stopped game that turns bad for a leaf** (`LeafBadStop`) has a mismatch
or an opening whose challenges are in `LeafOpenStop`, if the stopped strategy follows it, each
`announce` in it is answered by a point, and it opens the matrix `0` at leaves only. -/
theorem everBad_leafBadStop {n logInvRate : Nat} {data : Vector K (2 ^ n)} {pick : Pick n}
    {masks : List (Vector K (2 ^ (n + 2)))} {τ : GHistory n}
    (hf : (gameStrategyStop pick logInvRate masks).Follows τ ()) (hann : Announced τ)
    (hrows : RowsBelow (n - 4 + logInvRate) τ)
    (h : Rpm.Free.EverBad (LeafBadStop logInvRate data) τ) :
    Mismatch data τ ∨ OpenedIn (LeafOpenStop n logInvRate) τ := by
  sorry -- TODO(ZK, part 2, WP-L)

end LeanPcs.Zk

end
