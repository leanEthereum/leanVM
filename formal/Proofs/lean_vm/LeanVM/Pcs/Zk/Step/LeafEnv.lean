module

public import LeanVM.Pcs.Zk.Step.LeafOpen
public import LeanVM.Pcs.Zk.Step.M1Env
public import LeanVM.Pcs.Zk.Step.M1Plain

/-!
# The histories of a distinguisher whose point hides the data

A distinguisher's choice is turned into one whose point always hides the data (`hidingChoice`):
the point it chooses, or a fixed point that hides the data. In the environment of such a choice,
from the game's first state, every history of the strategy's run (`hiding_run_ok`)

* answers each `announce` by a point (`Announced`), and
* opens the matrix `0` at leaves of the tree of level `0` only (`RowsBelow`): the run of an
  opening that has not stopped keeps the planted tree first among its trees (`TreeInv`), and a
  `query` reduces its positions to the height of the tree it opens.

Both are facts on the support of each move of the environment (`answerOk_step`), read on the run
over `quietBase` (`Keeps`).
-/

@[expose] public section

namespace Rpm.Free

open OracleComp

variable {Q : Type} {A : Q → Type} {α σ : Type}

/-- **Every answer of a run satisfies `P`**, if from a state with `I` every step the environment
can take keeps `I` and gives an answer with `P`. -/
theorem forall_mem_transcript_of_mem_support (env : (q : Q) → StateT σ ProbComp (A q))
    (I : σ → Prop) (P : (q : Q) → A q → Prop)
    (hstep : ∀ q s, I s → ∀ z ∈ support ((env q).run s), I z.2 ∧ P q z.1) :
    ∀ (c : Free Q A α) (s : σ), I s → ∀ y ∈ support (c.runTrace env s),
      ∀ e ∈ Trace.transcript y.1, P e.1 e.2 := by
  intro c
  induction c with
  | pure a =>
    intro s _ y hy e he
    rw [runTrace_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact absurd he List.not_mem_nil
  | query q k ih =>
    intro s hs y hy e he
    rw [runTrace_query] at hy
    simp only [support_bind, support_map, Set.mem_iUnion, Set.mem_image, exists_prop] at hy
    obtain ⟨z, hz, y', hy', rfl⟩ := hy
    obtain ⟨hI, hP⟩ := hstep q s hs z hz
    have he : e ∈ (⟨q, z.1⟩ : (q : Q) × A q) :: Trace.transcript y'.1 := he
    rcases List.mem_cons.mp he with rfl | he'
    · exact hP
    · exact ih z.1 z.2 hI y' hy' e he'

end Rpm.Free

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script findNonceBelow stackWordFast grindTries)
open LeanPcs.Prover
open OracleComp OracleSpec
open Rpm.Free (Trace)
open scoped ENNReal

/-! ## A point that hides the data -/

/-- An element of `E` outside `K`. -/
def outsideK : E := ⟨0, 1, 0⟩

/-- A point all of whose coordinates are outside `K`. -/
def hidingPoint (n : Nat) : Vector E n := Vector.replicate n outsideK

/-- The point of coordinates outside `K` hides the data, of at least `2^7` words. -/
theorem hides_hidingPoint {n : Nat} (hn : 7 ≤ n) : Zk.hides (hidingPoint n) = true := by
  have h : (!inK outsideK) = true := by decide
  simp only [Zk.hides, hidingPoint, Vector.toList_replicate, List.take_replicate,
    List.filter_replicate, h, ↓reduceIte, List.length_replicate, decide_eq_true_eq]
  omega

/-- A point if it hides the data, and the point of coordinates outside `K` otherwise. -/
def hidePoint {n : Nat} (p : Vector E n) : Vector E n :=
  if Zk.hides p = true then p else hidingPoint n

/-- `hidePoint` gives a point that hides the data, of at least `2^7` words. -/
theorem hides_hidePoint {n : Nat} (hn : 7 ≤ n) (p : Vector E n) :
    Zk.hides (hidePoint p) = true := by
  rw [hidePoint]
  split_ifs with h
  exacts [h, hides_hidingPoint hn]

/-- **A choice whose point hides the data**: the same layout, data and decision, and the point
of the choice read through `hidePoint`. Reducible, so that its layout is the choice's. -/
@[reducible] def hidingChoice (c : ZeroKnowledgeChoice) : ZeroKnowledgeChoice :=
  ⟨c.n, c.logInvRate, c.data,
    fun commitment ↦ c.choosePoint commitment >>= fun pd ↦ pure (hidePoint pd.1, pd.2)⟩

/-- A sequence of the statement's model in the game. -/
theorem lazyOps_lift_bind {α β : Type} (c : Rpm.Comp α) (f : α → Rpm.Comp β) :
    lazyOps.lift (c >>= f) = lazyOps.lift c >>= fun a ↦ lazyOps.lift (f a) := by
  simp only [lazyOps, Rpm.Free.bind_def, Rpm.Free.interp_bind]

/-- A value of the statement's model in the game. -/
theorem lazyOps_lift_pure {α : Type} (a : α) :
    lazyOps.lift (pure a : Rpm.Comp α) = pure a := rfl

/-! ## What a computation of the game returns -/

/-- **A computation of the game returns values with `P`**, from every state of its run over
`quietBase`. -/
def Keeps {α : Type} (x : OracleComp LSpec α) (P : α → Prop) : Prop := Logs x fun a _ ↦ P a

variable {α β : Type}

/-- A returned value with `P`. -/
theorem keeps_pure {P : α → Prop} {a : α} (h : P a) : Keeps (pure a : OracleComp LSpec α) P :=
  (logs_pure a).mono fun _ _ hb ↦ hb.1 ▸ h

/-- A sequence returns values with `P` if its second computation does, after any value of the
first. -/
theorem Keeps.bind {x : OracleComp LSpec α} {f : α → OracleComp LSpec β}
    {R : α → List LazyEvent → Prop} {P : β → Prop} (hx : Logs x R)
    (hf : ∀ a, Keeps (f a) P) : Keeps (x >>= f) P :=
  Logs.bind hx hf fun _ _ _ _ _ h ↦ h

/-- Values with `P` are values with a weaker condition. -/
theorem Keeps.mono {x : OracleComp LSpec α} {P P' : α → Prop} (h : Keeps x P)
    (himp : ∀ a, P a → P' a) : Keeps x P' :=
  Logs.mono h fun a _ ↦ himp a

/-- The value of a computation that returns it without a call has `P`. -/
theorem Keeps.of_pure {P : α → Prop} {a : α} (h : Keeps (pure a : OracleComp LSpec α) P) :
    P a := by
  obtain ⟨w, -, hP⟩ := h quietStart (a, quietStart) (by
    rw [inRom_pure, StateT.run_pure, support_pure]
    exact Set.mem_singleton _)
  exact hP

/-! ## The planted tree stays first -/

/-- **The trees of a run that has not stopped start with a tree of a given height.** -/
def TreeInv {A : Type} (height : Nat) (d : LazyDriver A) : Prop :=
  d.stopped = false → ∃ tree row, d.trees[0]? = some (tree, row) ∧ tree.height = height

/-- A run that has stopped keeps `TreeInv`. -/
theorem TreeInv.of_stopped {A : Type} {height : Nat} {d : LazyDriver A} (h : d.stopped = true) :
    TreeInv height d := fun h' ↦ absurd (h.symm.trans h') (by decide)

/-- A state with the trees and the flag of a state with `TreeInv` has it. -/
theorem TreeInv.congr {A : Type} {height : Nat} {d d' : LazyDriver A} (h : TreeInv height d)
    (hs : d'.stopped = d.stopped) (ht : d'.trees = d.trees) : TreeInv height d' := by
  intro h'
  rw [ht]
  exact h (hs ▸ h')

/-- A state with one more tree after those of a state with `TreeInv`, and its flag, has it. -/
theorem TreeInv.append {A : Type} {height : Nat} {d d' : LazyDriver A} {x : Tree × Nat}
    (h : TreeInv height d) (hs : d'.stopped = d.stopped) (ht : d'.trees = d.trees ++ [x]) :
    TreeInv height d' := by
  intro h'
  obtain ⟨tree, row, htree, hh⟩ := h (hs ▸ h')
  refine ⟨tree, row, ?_, hh⟩
  rw [ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp htree).1]
  exact htree

/-- Steps of a proof that a move of the script keeps `TreeInv`: the returned states, the
sequences and the cases. -/
local macro "tree_steps" hd:term : tactic => `(tactic| repeat' first
  | (with_reducible refine keeps_pure ?_) <;> first
      | exact TreeInv.congr $hd rfl rfl
      | exact TreeInv.of_stopped rfl
      | exact TreeInv.append $hd rfl rfl
  | with_reducible refine Keeps.bind (hashOnly_absorb _ _ _) fun _ ↦ ?_
  | with_reducible refine Keeps.bind (hashOnly_squeeze _) fun _ ↦ ?_
  | with_reducible refine Keeps.bind (hashOnly_absorbNonce _ _) fun _ ↦ ?_
  | with_reducible refine Keeps.bind (hashOnly_findNonceBelow _ _ _) fun _ ↦ ?_
  | with_reducible refine Keeps.bind (hashOnly_buildTreeH _ _) fun _ ↦ ?_
  | split)

/-- **A move of the script keeps the planted tree first.** -/
theorem keeps_driveLazy (fuel : Nat) {A : Type} (height : Nat) (q : Move Word)
    (d : LazyDriver A) (hd : TreeInv height d) :
    Keeps ((driveLazy lazyOps fuel (fun _ ↦ (0, [])) q).run d) fun y ↦ TreeInv height y.2 := by
  cases q with
  | send x => simp only [driveLazy, StateT.run]; tree_steps hd
  | sample => simp only [driveLazy, StateT.run]; tree_steps hd
  | grind => simp only [driveLazy, StateT.run]; tree_steps hd
  | commit word => simp only [driveLazy, StateT.run]; tree_steps hd
  | query => simp only [driveLazy, StateT.run]; tree_steps hd
  | rows opened =>
    simp only [driveLazy, StateT.run]
    split
    · split
      · exact keeps_pure (TreeInv.of_stopped rfl)
      · split
        · exact Keeps.bind (logs_forM _ (fun y ↦ rowBytes y.2) (fun ⟨_, _⟩ ↦ logs_program _ _) _)
            fun _ ↦ keeps_pure (TreeInv.congr hd rfl rfl)
        · exact keeps_pure (TreeInv.congr hd rfl rfl)
    · exact keeps_pure (TreeInv.of_stopped rfl)

/-- The height of the tree of level `0`, on an admitted layout. -/
theorem zkHeight_eq {n logInvRate : Nat} (h : ZkValid n logInvRate) :
    zkHeight n logInvRate = n - 4 + logInvRate := by
  obtain ⟨first, rest, hl, -⟩ := ladder_zkValid h
  rw [← levelHeight_first h hl]
  simp only [zkHeight, zkLevels, hl, Option.getD_some, List.head?_cons, Option.map_some]

/-- The first state of the run of an opening has the planted tree first. -/
theorem treeInv_openDriver {n logInvRate : Nat} (h : ZkValid n logInvRate)
    (levels : Array (Array Digest320)) (commitment : Commitment) (p : Vector E n) (value : E)
    (oodPoint : List E) (seed : KeccakState) :
    TreeInv (n - 4 + logInvRate)
      (openDriver n logInvRate levels commitment p value oodPoint seed) :=
  fun _ ↦ ⟨_, _, rfl, zkHeight_eq h⟩

/-! ## The answers of the environment -/

/-- **What an answer of the environment of a hiding choice satisfies**: an `announce` is answered
by a point, and a `query` answered by the matrix `0` opens leaves of a tree of a height. -/
def AnswerOk {n : Nat} (height : Nat) : (q : GMove n) → q.Answer → Prop
  | .announce _, r => r ≠ none
  | .iop .query, r => ∀ ps : List Nat,
      r = ((0, ps) : Move.Answer (Move.query : Move Word)) → ∀ x ∈ ps, x < 2 ^ height
  | _, _ => True

/-- **An `announce` of a hiding choice is answered by a point**, and starts a run with the
planted tree first. -/
theorem keeps_announce_hiding (c : ZeroKnowledgeChoice) (hvalid : ZkValid c.n c.logInvRate)
    (o : E) (g : GameState c.n) :
    Keeps ((gameMove (hidingChoice c) (.announce o)).run g) fun y ↦
      TreeInv (c.n - 4 + c.logInvRate) y.2.driver ∧ y.1 ≠ none := by
  have hn : 7 ≤ c.n := by
    have := hvalid.2
    simp only [Zk.minVariables] at this
    omega
  rw [gameMove_announce_run]
  show Keeps (lazyOps.lift (c.choosePoint _ >>= fun pd ↦ pure (hidePoint pd.1, pd.2)) >>= _) _
  rw [lazyOps_lift_bind, bind_assoc]
  refine Keeps.bind (hashOnly_lift _) fun pd ↦ ?_
  rw [lazyOps_lift_pure, pure_bind]
  simp only [hides_hidePoint hn pd.1, ↓reduceIte]
  exact Keeps.bind (hashOnly_openStep _ _ _ _ _) fun w ↦
    keeps_pure ⟨treeInv_openDriver hvalid _ _ _ _ _ _, Option.some_ne_none _⟩

/-- **A move of the environment of a hiding choice keeps the planted tree first and gives an
answer with `AnswerOk`.** -/
theorem keeps_gameMove_hiding (c : ZeroKnowledgeChoice) (hvalid : ZkValid c.n c.logInvRate)
    (q : GMove c.n) (g : GameState c.n) (hg : TreeInv (c.n - 4 + c.logInvRate) g.driver) :
    Keeps ((gameMove (hidingChoice c) q).run g) fun y ↦
      TreeInv (c.n - 4 + c.logInvRate) y.2.driver ∧
        AnswerOk (c.n - 4 + c.logInvRate) q y.1 := by
  cases q with
  | plant =>
    rw [gameMove_plant_run]
    exact Keeps.bind (hashOnly_plantStep _ _) fun _ ↦ keeps_pure ⟨hg, trivial⟩
  | announce o => exact keeps_announce_hiding c hvalid o g
  | iop mv =>
    have hk := keeps_driveLazy grindTries (c.n - 4 + c.logInvRate) mv g.driver hg
    cases mv with
    | query =>
      obtain ⟨v, hv, hprop⟩ := driveLazy_query grindTries g.driver
      have hrun : (gameMove (hidingChoice c) (.iop .query)).run g =
          pure (v.1, { g with driver := v.2 }) := by
        show (fun y ↦ (y.1, { g with driver := y.2 })) <$>
          (driveLazy lazyOps grindTries (fun _ ↦ (0, [])) .query).run g.driver = _
        rw [hv]
        rfl
      rw [hv] at hk
      have hT := hk.of_pure
      rw [hrun]
      refine keeps_pure ⟨hT, fun ps hps x hx ↦ ?_⟩
      rcases hprop ps hps with rfl | ⟨hstop, -, ps₀, k, tree, row, -, htree, rfl⟩
      · exact absurd hx List.not_mem_nil
      · obtain ⟨tree', row', htree', hh⟩ := hT hstop
        rw [htree] at htree'
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj htree')
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        rw [← hh]
        exact Nat.mod_lt _ (Nat.two_pow_pos _)
    | send x =>
      exact (logs_gameMove_iop (hidingChoice c) _ g hk).mono fun _ _ ⟨_, ha, h⟩ ↦
        ⟨ha ▸ h, trivial⟩
    | sample =>
      exact (logs_gameMove_iop (hidingChoice c) _ g hk).mono fun _ _ ⟨_, ha, h⟩ ↦
        ⟨ha ▸ h, trivial⟩
    | grind =>
      exact (logs_gameMove_iop (hidingChoice c) _ g hk).mono fun _ _ ⟨_, ha, h⟩ ↦
        ⟨ha ▸ h, trivial⟩
    | commit word =>
      exact (logs_gameMove_iop (hidingChoice c) _ g hk).mono fun _ _ ⟨_, ha, h⟩ ↦
        ⟨ha ▸ h, trivial⟩
    | rows opened =>
      exact (logs_gameMove_iop (hidingChoice c) _ g hk).mono fun _ _ ⟨_, ha, h⟩ ↦
        ⟨ha ▸ h, trivial⟩

/-- **A move of the environment of a hiding choice over `plainBase`** keeps the planted tree
first and gives an answer with `AnswerOk`, on the support of the move. -/
theorem answerOk_step (c : ZeroKnowledgeChoice) (hvalid : ZkValid c.n c.logInvRate)
    (q : GMove c.n) (st : GameState c.n × (RomSim × RomCache))
    (hst : TreeInv (c.n - 4 + c.logInvRate) st.1.driver) :
    ∀ z ∈ support ((gameEnv plainBase (hidingChoice c) q).run st),
      TreeInv (c.n - 4 + c.logInvRate) z.2.1.driver ∧
        AnswerOk (c.n - 4 + c.logInvRate) q z.1 := by
  intro z hz
  have hq := plain_gameEnv (hidingChoice c) q (st.1, (st.2.1, (st.2.2, [])))
  have hst' : (st.1, plainState (st.2.1, ((st.2.2, []) : QState))) = st := rfl
  rw [hst'] at hq
  rw [← hq, support_map] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  obtain ⟨w, -, h⟩ := keeps_gameMove_hiding c hvalid q st.1 hst _ _ (mem_support_gameEnv hz')
  exact h

/-- **The histories of the run of a hiding choice**, on an admitted layout, from the game's
first state: each `announce` is answered by a point, and the matrix `0` is opened at leaves of
the tree of level `0` only. -/
theorem hiding_run_ok (c : ZeroKnowledgeChoice) (hvalid : ZkValid c.n c.logInvRate) {α : Type}
    (strategy : Rpm.Free (GMove c.n) GMove.Answer α) (s : RomSim × RomCache) :
    ∀ y ∈ support (strategy.runTrace (gameEnv plainBase (hidingChoice c))
        (GameState.start c.n, s)),
      Announced (Trace.transcript y.1) ∧
        RowsBelow (c.n - 4 + c.logInvRate) (Trace.transcript y.1) := by
  intro y hy
  have h := Rpm.Free.forall_mem_transcript_of_mem_support (gameEnv plainBase (hidingChoice c))
    (fun st ↦ TreeInv (c.n - 4 + c.logInvRate) st.1.driver)
    (AnswerOk (c.n - 4 + c.logInvRate))
    (fun q st hst ↦ answerOk_step c hvalid q st hst) strategy _ (TreeInv.of_stopped rfl) y hy
  exact ⟨fun o r hmem ↦ h ⟨.announce o, r⟩ hmem,
    fun ps hmem ↦ h ⟨.iop .query, (0, ps)⟩ hmem ps rfl⟩

end LeanPcs.Zk

end
