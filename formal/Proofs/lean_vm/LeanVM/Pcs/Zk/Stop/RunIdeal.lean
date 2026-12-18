module

public import LeanVM.Pcs.Zk.Stop.Tables

/-!
# The stopped run against the ideal opening

`run_le_idealStop`: `run_le_ideal` (`Step/RunIdeal.lean`) for the strategy and the environment
whose opening stops at the first fold challenge of level `0` in `K`. In the Merkle-lazy run of
the stopped strategy on the honest table, after the choice of a distinguisher of at most `Q`
calls, the history has a mismatch, or the challenges of its opening are in a set `B`, or a proof
of work of the opening finds no nonce, with probability at most that of a view (`StopView`) of the
challenges of the ideal opening being in `B`, plus the freshness term and the term of the proofs
of work.

The steps of `run_le_ideal` that name neither the verifier's program nor the prover's script are
used as they are (`choice_step`, `plant_step_proved`, `opening_run_le`, `driverLeIdeal`,
`firstCoeffHit_le`). The others are stated here for the stopped pair:

* **The stopped environment** (`gameEnvStop`) plants a tree and answers the script's moves as the
  environment does (`gameEnvStop_plant`, `runTrace_iopMoves_stop`); its `announce` is that of the
  environment with the program of the opening stopped (`gameEnvStop_announce_run`).
* `announce_stepStop`, `sample_stepStop`: the steps S2 and S3.
* `opening_stepStop`: the step S5, from `opening_le_idealDriverStop` and
  `idealDriver_coins_leStop`.
* `hit_leStop`: the step S4. Up to the opening's first challenge the stopped strategy makes the
  moves of the strategy (`gameStrategyStop_reaches_iff`).
* `attempt_leStop`, `strategy_leStop`, `runHas_leStop`: the attempts and the masks.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Prover (prodRound)
open LeanPcs.Prover
open LeanPcs.Zk.Calls (cost_bind cost_pure)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The stopped environment -/

/-- The stopped environment plants a tree as the environment does. -/
theorem gameEnvStop_plant (choice : ZeroKnowledgeChoice) :
    gameEnvStop plainBase choice .plant = gameEnv plainBase choice .plant := rfl

/-- The stopped environment answers a move of the script as the environment does. -/
theorem gameEnvStop_iop (choice : ZeroKnowledgeChoice) (move : Move Word) :
    gameEnvStop plainBase choice (.iop move) = gameEnv plainBase choice (.iop move) := rfl

/-- **A move of the stopped environment is the run of the game's stopped move in the two random
oracles.** -/
theorem gameEnvStop_run (choice : ZeroKnowledgeChoice) (q : GMove choice.n)
    (st : GState choice.n) :
    (gameEnvStop plainBase choice q).run st =
      (fun r ↦ (r.1.1.1, (r.1.1.2, (r.1.2, r.2)))) <$>
        runS ((gameMoveStop choice q).run st.1) st.2.1 st.2.2 := by
  rw [gameEnvStop, inRomS_run, inRom_run, Functor.map_map]

/-- **The run of a script is the same in the two environments.** -/
theorem runTrace_iopMoves_stop {choice : ZeroKnowledgeChoice} {α : Type}
    (c : Rpm.Free (Move Word) Move.Answer α) (st : GState choice.n) :
    (iopMoves c).runTrace (gameEnvStop plainBase choice) st =
      (iopMoves c).runTrace (gameEnv plainBase choice) st := by
  induction c generalizing st with
  | pure a => rfl
  | query q k ih =>
    rw [iopMoves, Rpm.Free.runTrace_query, Rpm.Free.runTrace_query, gameEnvStop_iop]
    exact bind_congr fun z ↦ by rw [ih]

/-- **What the stopped `announce` makes of the answer and the state of `announce`**: the program
of the opening that starts is stopped. -/
def stopAnnounce {n : Nat} (w : Option (Vector E n × E × List E) × GameState n) :
    Option (Vector E n × E × List E) × GameState n :=
  match w.1 with
  | none => w
  | some _ => (w.1, { w.2 with
      driver := { w.2.driver with
        program := stopInK 1 Whir.initialFold w.2.driver.program } })

/-- **The stopped `announce` is `announce`, the program of the opening stopped.** -/
theorem gameMoveStop_announce_run (choice : ZeroKnowledgeChoice) (oodValue : E)
    (g : GameState choice.n) :
    (gameMoveStop choice (.announce oodValue)).run g =
      stopAnnounce <$> (gameMove choice (.announce oodValue)).run g := by
  rw [gameMove_announce_run, map_bind]
  refine bind_congr fun pd ↦ ?_
  cases hh : Zk.hides pd.1
  · simp only [Bool.false_eq_true, ↓reduceIte, map_pure]
    rfl
  · simp only [↓reduceIte, map_bind, map_pure]
    rfl

/-- **The stopped `announce` in the two random oracles** is `announce`, the program of the
opening stopped. -/
theorem gameEnvStop_announce_run (choice : ZeroKnowledgeChoice) (o : E) (st : GState choice.n) :
    (gameEnvStop plainBase choice (.announce o)).run st =
      (fun w : Option (Vector E choice.n × E × List E) × GState choice.n ↦
        ((stopAnnounce (w.1, w.2.1)).1, ((stopAnnounce (w.1, w.2.1)).2, w.2.2))) <$>
        (gameEnv plainBase choice (.announce o)).run st := by
  rw [gameEnv_run, gameEnvStop_run, gameMoveStop_announce_run, runS_map, Functor.map_map,
    Functor.map_map]

/-- **A stopped move of cost at most `M` takes states of size `N` to states of size `N + M`.** -/
theorem sized_gameEnvStop {choice : ZeroKnowledgeChoice} (q : GMove choice.n)
    (st : GState choice.n) {N M : Nat}
    (hc : Common.QueryCostAtMost ((gameMoveStop choice q).run st.1) callCost M)
    (hs : Sized N st.2.1 st.2.2) :
    ∀ z ∈ support ((gameEnvStop plainBase choice q).run st), Sized (N + M) z.2.2.1 z.2.2.2 := by
  intro z hz
  rw [gameEnvStop_run, support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  exact sized_of_mem_support_runS _ hc hs r hr

/-- **The stopped `announce` costs at most the distinguisher's calls and `openCost`** on an
admitted layout. -/
theorem announceMoveStop_cost {choice : ZeroKnowledgeChoice}
    (hvalid : ZkValid choice.n choice.logInvRate) {Q₂ : Nat}
    (hcalls : ∀ commitment,
      Common.QueryCostAtMost (lazyOps.lift (choice.choosePoint commitment)) callCost Q₂)
    (o : E) (g : GameState choice.n) :
    Common.QueryCostAtMost ((gameMoveStop choice (.announce o)).run g) callCost
      (Q₂ + openCost) := by
  rw [gameMoveStop_announce_run, map_eq_bind_pure_comp]
  exact cost_bind (b := 0) (announceMove_cost hvalid hcalls o g) (fun _ ↦ cost_pure _ 0) le_rfl

/-! ## S2: the announcement -/

/-- **What the stopped `announce` leaves**: `AnnouncePost`, the opening's run starting from
`openDriverStop`. -/
def AnnouncePostStop (choice : ZeroKnowledgeChoice) (N Q₂ : Nat) (st : GState choice.n)
    (z : List E) (o : E) (w : Option (Vector E choice.n × E × List E) × GState choice.n) : Prop :=
  Sized3 (N + Q₂ + openCost) w.2.2.1 w.2.2.2 ∧ SimInv w.2.2.1 w.2.2.2 ∧
    match w.1 with
    | none => w.2.1.driver = st.1.driver
    | some (p, v, z') =>
      v = evalWords choice.data p.toList ∧ Zk.hides p = true ∧ z' = z ∧
        ∃ seed, w.2.1.driver = openDriverStop choice.n choice.logInvRate st.1.levels
            ⟨plantedRoot choice.n choice.logInvRate st.1.levels, o⟩ p v z seed ∧
          SeedAt w.2.2.1 seed

/-- **The stopped announcement**, as `announce_step_proved`: the stopped `announce` leaves what
`AnnouncePostStop` says but with probability `announceErr N Q₂`. -/
theorem announce_stepStop {choice : ZeroKnowledgeChoice}
    (hvalid : ZkValid choice.n choice.logInvRate) {N Q₂ : Nat} (st : GState choice.n)
    (z : List E) (o : E) (hs : Sized3 N st.2.1 st.2.2) (hinv : SimInv st.2.1 st.2.2)
    (hz : PointAt choice.n choice.logInvRate st.2.1
      (plantedRoot choice.n choice.logInvRate st.1.levels) z)
    (hcalls : ∀ commitment,
      Common.QueryCostAtMost (lazyOps.lift (choice.choosePoint commitment)) callCost Q₂) :
    Pr{let w ← (gameEnvStop plainBase choice (.announce o)).run st}[
        ¬AnnouncePostStop choice N Q₂ st z o w] ≤ ENNReal.ofReal (announceErr N Q₂) := by
  rw [gameEnvStop_announce_run, prEvent_map]
  refine (prEvent_mono _ _ _ fun w hw hpost ↦ hw ?_).trans
    (announce_step_proved hvalid st z o hs hinv hz hcalls)
  obtain ⟨r, g, s, c⟩ := w
  obtain ⟨hs', hinv', h⟩ := hpost
  refine ⟨hs', hinv', ?_⟩
  rcases r with _ | ⟨p, v, z'⟩
  · exact h
  · obtain ⟨hv, hh, hz', seed, hd, hseed⟩ := h
    refine ⟨hv, hh, hz', seed, ?_, hseed⟩
    have hd' : g.driver = openDriver choice.n choice.logInvRate st.1.levels
        ⟨plantedRoot choice.n choice.logInvRate st.1.levels, o⟩ p v z seed := hd
    show ({ g.driver with program := stopInK 1 Whir.initialFold g.driver.program } :
      LazyDriver (List E)) = _
    rw [hd']
    rfl

/-! ## S3: the batching challenge -/

/-- **The script's first `sample` at the start of a stopped opening is one call of `π`**, as
`Sample.sample_run`. -/
theorem sample_runStop (choice : ZeroKnowledgeChoice) (g : GameState choice.n)
    {levels : Array (Array Digest320)} {commitment : Commitment} {p : Vector E choice.n} {v : E}
    {z : List E} {seed : KeccakState}
    (hd : g.driver = openDriverStop choice.n choice.logInvRate levels commitment p v z seed) :
    (gameMove choice (.iop .sample)).run g =
      (fun state : KeccakState ↦ ((challengeOf state,
        { g with driver := sampledDriver g.driver (challengeOf state) state }) :
          GMove.Answer (GMove.iop (n := choice.n) .sample) × GameState choice.n)) <$>
        lazyOps.perm (duplexInput ⟨seed, [], none⟩) := by
  obtain ⟨k', hk⟩ : ∃ k', stopInK 1 Whir.initialFold
      (LeanPcs.verifyWhir (zkLevels choice.n choice.logInvRate) (choice.n + 2)
        (Zk.point p).toList v z commitment.oodValue) = VerifierProgram.sample k' := ⟨_, rfl⟩
  show (fun y ↦ (y.1, { g with driver := y.2 })) <$>
    (driveLazy lazyOps proverFuel (fun _ ↦ (0, [])) .sample).run g.driver = _
  rw [hd, openDriverStop, hk, driveLazy_sample]
  simp only [squeeze, duplex, bind_pure_comp, Functor.map_map, sampledDriver]

/-- **The batching challenge of a stopped opening**, as `sample_step_proved`. -/
theorem sample_stepStop {choice : ZeroKnowledgeChoice} {N : Nat} (st : GState choice.n)
    (levels : Array (Array Digest320)) (commitment : Commitment) (p : Vector E choice.n) (v : E)
    (z : List E) (seed : KeccakState)
    (hd : st.1.driver = openDriverStop choice.n choice.logInvRate levels commitment p v z seed)
    (hseed : SeedAt st.2.1 seed) (hs : Sized3 N st.2.1 st.2.2) (hinv : SimInv st.2.1 st.2.2) :
    Pr{let w ← (gameEnvStop plainBase choice (.iop .sample)).run st}[
        ¬SamplePost choice N st w] ≤ ENNReal.ofReal (invErr N 1) := by
  have hcost := sampleMove_cost choice st.1
  have hsz := Announce.sized3_runS _ hcost hs
  have hsim := simInv_kept _ hcost hs hinv
  rw [gameEnvStop_iop, gameEnv_run, prEvent_map]
  refine (prEvent_mono_of_support _ _ _ fun r hr hpost hinv' ↦ hpost ?_).trans hsim
  have hsize := hsz r hr
  rw [sample_runStop choice st.1 hd, runS_map] at hr
  simp only [support_map, Set.mem_image] at hr
  obtain ⟨u, hu, rfl⟩ := hr
  have hu' : u ∈ support (runR (lazyOps.perm (duplexInput ⟨seed, [], none⟩)) st.2.1 st.2.2) := hu
  obtain ⟨hle, -, y, hy, huy⟩ := mem_support_runR_perm hu'
  obtain ⟨xs, hxs, hes⟩ := hseed
  obtain ⟨h0, hfresh⟩ := Sample.samplePost_of_simInv hinv' ⟨xs, hxs, hle _ _ hes⟩ hy
  refine ⟨u.1.1, rfl, ?_, rfl, hsize, hinv', ?_⟩
  · rw [huy]
    exact h0
  · rw [huy]
    exact hfresh

/-! ## S5: the opening -/

/-- The stopped prover's first move on a table is to ask the batching challenge. -/
theorem tableMovesStop_eq_query (levels : List LeanPcs.Level) (m logInvRate : Nat)
    (point oodPoint : List E) (table : Vector K (2 ^ m)) :
    ∃ k, tableMovesStop levels m logInvRate point oodPoint table = .query .sample k :=
  ⟨_, rfl⟩

/-- **The stopped prover's first two moves on a table**, as `tableMoves_eq_sample_send`. -/
theorem tableMovesStop_eq_sample_send {m logInvRate : Nat} (first : LeanPcs.Level)
    (rest : List LeanPcs.Level) (hfold : first.whir.fold = Whir.initialFold)
    (point oodPoint : List E) (table : Vector K (2 ^ m)) :
    ∃ k : E → Unit → Rpm.Free (Move Word) Move.Answer Unit,
      tableMovesStop (first :: rest) m logInvRate point oodPoint table =
        .query .sample fun ε ↦
          .query (.send ((prodRound (level0Fold ε point oodPoint table [])).headD 0)) (k ε) := by
  obtain ⟨⟨fold, rate, queries⟩, bits⟩ := first
  obtain rfl : fold = Whir.initialFold := hfold
  exact ⟨_, rfl⟩

/-- **The stopped opening's run against the ideal driver's**, as `opening_le_idealDriver`: the
stopped program keeps its moves and its budget. -/
theorem opening_le_idealDriverStop {choice : ZeroKnowledgeChoice}
    (hvalid : ZkValid choice.n choice.logInvRate) {N : Nat} (s : RomSim) (cch : RomCache)
    (levels : Array (Array Digest320)) (commitment : Commitment) (p : Vector E choice.n) (v : E)
    (z : List E) (seed state : KeccakState) (ε : E) (table : Vector K (2 ^ (choice.n + 2)))
    (rest : E → Rpm.Free (Move Word) Move.Answer Unit)
    (hrest : tableMovesStop (zkLevels choice.n choice.logInvRate) (choice.n + 2)
      choice.logInvRate (Zk.point p).toList z table = .query .sample rest)
    (hs : Sized3 N s cch)
    (hfresh : FreshStartAt s cch state
      ((prodRound (level0Fold ε (Zk.point p).toList z table [])).headD 0))
    (Ev : History → Prop) :
    Pr{let w ← runS (((rest ε).interp (driveLazy lazyOps proverFuel fun _ ↦ (0, []))).run
          (sampledDriver (openDriverStop choice.n choice.logInvRate levels commitment p v z seed)
            ε state)) s cch}[Ev w.1.1.2.heard ∨ w.1.1.2.failed = true] ≤
      Pr{let w ← ((rest ε).interp (driveIdeal fun _ ↦ (0, []))).run
          (sampledDriver (openDriverStop choice.n choice.logInvRate levels commitment p v z seed)
            ε state)}[Ev w.2.heard] +
        ENNReal.ofReal (openErr N) + ENNReal.ofReal grindError := by
  obtain ⟨first, rest', hl, hfold, -⟩ := ladder_zkValid hvalid
  have hl' : zkLevels choice.n choice.logInvRate = first :: rest' := by
    simp only [zkLevels, hl, Option.getD_some]
  -- the levels' proofs of work and budget
  have hq : ∀ level ∈ first :: rest',
      level.whir.queries ≠ 0 ∧ level.foldGrindingBits ≤ Whir.queryGrindingBits := by
    obtain ⟨f2, r2, hl2, -, -, -, hq2⟩ := LeanPcs.Complete.exists_ladder hvalid.1
    have e : some (first :: rest') = some (f2 :: r2) := hl.symm.trans hl2
    injection e with e
    rw [e]
    exact hq2
  have hcr : Calls.Crude (first :: rest') := by
    obtain ⟨f3, r3, hl3, hcr3⟩ := Calls.ladder_crude hvalid.1
    have e : some (first :: rest') = some (f3 :: r3) := hl.symm.trans hl3
    injection e with e
    rw [e]
    exact hcr3
  have hn : choice.n + 2 ≤ 32 := by
    have := hvalid.1.2.1
    unfold LeanPcs.maxVariables at this
    exact this
  have hM := moves_stopInK _ 1 Whir.initialFold
    (LeanPcs.Complete.moves_verifyWhir (B := Whir.queryGrindingBits) le_rfl
      (first :: rest') hq (choice.n + 2) (Zk.point p).toList v z commitment.oodValue)
  have hC0 : Calls.PCost lazyCosts (fun _ ↦ True)
      (verifyWhir (first :: rest') (choice.n + 2) (Zk.point p).toList v z commitment.oodValue)
      (lazyCosts.sample + (first :: rest').length * Calls.levelCost lazyCosts) := by
    refine Calls.verifyWhir_cost (c := lazyCosts) ?_ (fun _ _ _ ↦ le_rfl) le_rfl
      (first :: rest') _ _ _ _ _ hn (fun l hm ↦ ⟨(hcr.2 l hm).1, (hcr.2 l hm).2.1⟩)
      (fun l hm ↦ ?_)
    · intro a b hab
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by norm_num) hab)) 2
    · have := (hcr.2 l (List.mem_of_mem_tail hm)).2.2
      show _ ≤ 54
      omega
  have hC := pCost_stopInK _ 1 Whir.initialFold _ hC0
  -- the script and the program after the batching challenge: a scalar sent, a scalar read
  obtain ⟨k, hk⟩ := tableMovesStop_eq_sample_send (logInvRate := choice.logInvRate) first rest'
    hfold (Zk.point p).toList z table
  rw [hl', hk] at hrest
  injection hrest with _ hrest'
  obtain ⟨kV, k', hV, hR, hshape⟩ : ∃ (kV k' : E → VerifierProgram (List E)),
      stopInK 1 Whir.initialFold (verifyWhir (first :: rest') (choice.n + 2) (Zk.point p).toList
        v z commitment.oodValue) = .sample kV ∧ kV ε = .read k' ∧
      sampledDriver (openDriverStop choice.n choice.logInvRate levels commitment p v z seed) ε
          state =
        ⟨.read k', ⟨state, [], none⟩,
          [(⟨zkHeight choice.n choice.logInvRate, fun _ ↦ [], levels⟩,
            (⟨choice.n + 2, choice.logInvRate⟩ : Shape).lanes)],
          [], [], [⟨.sample, ε⟩], false, false, false⟩ := by
    unfold openDriverStop
    rw [hl']
    obtain ⟨⟨fold, rate, queries⟩, bits⟩ := first
    obtain rfl : fold = Whir.initialFold := hfold
    exact ⟨_, _, rfl, rfl, rfl⟩
  rw [hV] at hM hC
  have hM2 : LeanVM.Protocol.EndToEnd.Sound.Moves (· ≤ Whir.queryGrindingBits) True
      (fun _ ↦ True) (fun _ ↦ False) (kV ε) := hM ε
  have hC2 := hC.2 ε
  rw [hR] at hM2 hC2
  have hM3 := hM2 ((prodRound (level0Fold ε (Zk.point p).toList z table [])).headD 0)
  have hC3 := hC2.2 ((prodRound (level0Fold ε (Zk.point p).toList z table [])).headD 0)
  have hbudget : lazyCosts.sample + (first :: rest').length * Calls.levelCost lazyCosts -
      lazyCosts.sample - lazyCosts.read ≤ 2 ^ 81 := by
    have h7 := Nat.mul_le_mul_right (Calls.levelCost lazyCosts) hcr.1
    have hb := lazyProve_budget
    omega
  -- the first move of the two drivers, and the comparison from the state after it
  rw [← hrest', hshape]
  beta_reduce
  rw [interp_send_run, driveLazy_send_first, pure_bind, interp_send_run, driveIdeal_send_first,
    pure_bind]
  have h := driverLeIdeal N (2 ^ 81) (k ε ())
    (LazyDriver.hear ⟨k' ((prodRound (level0Fold ε (Zk.point p).toList z table [])).headD 0),
      ⟨state, [((prodRound (level0Fold ε (Zk.point p).toList z table [])).headD 0, dsObserve)],
        none⟩,
      [(⟨zkHeight choice.n choice.logInvRate, fun _ ↦ [], levels⟩,
        (⟨choice.n + 2, choice.logInvRate⟩ : Shape).lanes)],
      [] ++ ((prodRound (level0Fold ε (Zk.point p).toList z table [])).headD 0).toBytes, [],
      [⟨.sample, ε⟩], false, false, false⟩
      (.send ((prodRound (level0Fold ε (Zk.point p).toList z table [])).headD 0)) ())
    (LazyDriver.hear ⟨k' ((prodRound (level0Fold ε (Zk.point p).toList z table [])).headD 0),
      ⟨state, [], none⟩,
      [(⟨zkHeight choice.n choice.logInvRate, fun _ ↦ [], levels⟩,
        (⟨choice.n + 2, choice.logInvRate⟩ : Shape).lanes)],
      [], [], [⟨.sample, ε⟩], false, false, false⟩
      (.send ((prodRound (level0Fold ε (Zk.point p).toList z table [])).headD 0)) ())
    s cch Ev ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (Nat.le_of_ble_eq_true rfl) hs hfresh
    (Or.inr hM3)
    (Or.inr (hC3.mono (fun _ h ↦ h) hbudget))
  refine h.trans ?_
  rw [add_assoc]
  refine add_le_add (le_of_eq rfl) ?_
  rw [← ENNReal.ofReal_add (by unfold openErr; positivity) (by unfold grindError; positivity)]
  exact ENNReal.ofReal_le_ofReal (hybridErr_le N)

/-- **The stopped opening from a fresh start**, as `opening_step_proved`: the challenges of
level `0` of the stopped history are a view (`StopView`) of the ideal ones. -/
theorem opening_stepStop {choice : ZeroKnowledgeChoice}
    (hvalid : ZkValid choice.n choice.logInvRate) {N : Nat} (st : GState choice.n)
    (levels : Array (Array Digest320)) (commitment : Commitment) (p : Vector E choice.n) (v : E)
    (z : List E) (seed state : KeccakState) (ε : E) (table : Vector K (2 ^ (choice.n + 2)))
    (rest : E → Rpm.Free (Move Word) Move.Answer Unit)
    (hrest : tableMovesStop (zkLevels choice.n choice.logInvRate) (choice.n + 2)
      choice.logInvRate (Zk.point p).toList z table = .query .sample rest)
    (hz : z.length = choice.n + 2)
    (hd : st.1.driver = sampledDriver
      (openDriverStop choice.n choice.logInvRate levels commitment p v z seed) ε state)
    (hs : Sized3 N st.2.1 st.2.2)
    (hfresh : FreshStartAt st.2.1 st.2.2 state
      ((prodRound (level0Fold ε (Zk.point p).toList z table [])).headD 0))
    (B : Vector E choice.n → List E → Level0Coins → Prop) :
    Pr{let b ← (fun y ↦ B p z (coinsOf (⟨.sample, ε⟩ :: iopPart y.1.transcript)) ∨
          (Rpm.Free.Trace.finalState st y.1).1.driver.failed = true) <$>
        (iopMoves (rest ε)).runTrace (gameEnvStop plainBase choice) st}[b] ≤
      Pr{let b ← idealCoins choice.logInvRate
          (fun p z coins ↦ ∃ c, StopView coins c ∧ B p z c) p z ε}[b] +
        ENNReal.ofReal (openErr N) + ENNReal.ofReal grindError := by
  have hheard : st.1.driver.heard = [⟨.sample, ε⟩] := by
    rw [hd]
    rfl
  rw [runTrace_iopMoves_stop]
  have h1 := opening_run_le (choice := choice) (rest ε) st
    fun h f ↦ B p z (coinsOf h) ∨ f = true
  rw [hheard, hd] at h1
  have h2 := opening_le_idealDriverStop hvalid st.2.1 st.2.2 levels commitment p v z seed state ε
    table rest hrest hs hfresh fun h ↦ B p z (coinsOf h)
  have h3 := idealDriver_coins_leStop hvalid levels commitment p v z seed state ε table rest
    hrest hz B
  exact h1.trans (h2.trans (add_le_add (add_le_add h3 le_rfl) le_rfl))

/-! ## The histories of the stopped strategy -/

section Shape

variable {n : Nat} {data : Vector K (2 ^ n)} {B : Vector E n → List E → Level0Coins → Prop}

/-- An opening of a history after an answer to `plant`, its challenges in `B`, is one of the
history. -/
theorem openedIn_of_cons_plant {z : List E × List E} {τ : GHistory n}
    (h : OpenedIn B (⟨.plant, z⟩ :: τ)) : OpenedIn B τ := by
  obtain ⟨o, p, v, z', hmem, hB⟩ := h
  rcases List.mem_cons.mp hmem with he | he
  · exact nomatch (Sigma.mk.inj he).1
  · exact ⟨o, p, v, z', he, hB⟩

/-- **A mismatch or an opening whose challenges are in `B`, after an accepted answer to
`plant`**, on a history that the stopped attempt's moves follow, is a bad opening (`EvAtt`). -/
theorem evAtt_of_followsStop (pick : Pick n) (logInvRate : Nat) (m : Vector K (2 ^ (n + 2)))
    (z : List E × List E) (hz : ¬(z.1 ≠ z.2 ∨ z.1.length ≠ n + 2)) (τ : GHistory n) (a : Unit)
    (hf : (attemptMovesStop pick logInvRate m z.1).Follows τ a)
    (h : Mismatch data (⟨.plant, z⟩ :: τ) ∨ OpenedIn B (⟨.plant, z⟩ :: τ)) :
    EvAtt data B z.1 τ := by
  rw [attemptMovesStop] at hf
  cases τ with
  | nil => exact absurd hf Rpm.Free.not_follows_query_nil
  | cons y τ'' =>
    obtain ⟨r, rfl, hr⟩ := Rpm.Free.after_query_cons_iff.mp hf
    have hlift : ∃ hh : History, τ'' = liftHistory hh := by
      rcases r with _ | ⟨p, v, z'⟩
      · rw [openingMovesStop] at hr
        obtain ⟨rfl, -⟩ := Rpm.Free.follows_pure_iff.mp hr
        exact ⟨[], rfl⟩
      · rw [openingMovesStop] at hr
        obtain ⟨hh, rfl, -⟩ := (follows_iopMoves_iff _ _ _).mp hr
        exact ⟨hh, rfl⟩
    obtain ⟨hh, rfl⟩ := hlift
    rcases h with (⟨z₀, hz₀, hb⟩ | ⟨o, p', v', z'', hmem, hv | ⟨z₀, hz₀, hacc₀, hne⟩⟩) |
      ⟨o, p', v', z'', hmem, hB⟩
    · obtain rfl := plant_mem_attempt hz₀
      exact absurd hb hz
    · obtain rfl := announce_mem_attempt hmem
      exact .inl hv
    · obtain rfl := announce_mem_attempt hmem
      obtain rfl := plant_mem_attempt hz₀
      exact .inr (.inl hne)
    · obtain rfl := announce_mem_attempt hmem
      exact .inr (.inr hB)

/-- **A mismatch or an opening whose challenges are in `B`**, on a history that the stopped
strategy follows, is a bad history of the strategy (`EvTail`). -/
theorem evTail_of_followsStop (pick : Pick n) (logInvRate : Nat) :
    ∀ (masks : List (Vector K (2 ^ (n + 2)))) (τ : GHistory n) (a : Unit),
      (gameStrategyStop pick logInvRate masks).Follows τ a → Mismatch data τ ∨ OpenedIn B τ →
        EvTail data B τ
  | [], τ, a, hf, h => by
    rw [gameStrategyStop] at hf
    obtain ⟨rfl, -⟩ := Rpm.Free.follows_pure_iff.mp hf
    rcases h with (⟨z, hz, -⟩ | ⟨o, p, v, z', hmem, -⟩) | ⟨o, p, v, z', hmem, -⟩
    · exact absurd hz List.not_mem_nil
    · exact absurd hmem List.not_mem_nil
    · exact absurd hmem List.not_mem_nil
  | m :: rest, τ, a, hf, h => by
    rw [gameStrategyStop] at hf
    cases τ with
    | nil => exact absurd hf Rpm.Free.not_follows_query_nil
    | cons y τ' =>
      obtain ⟨z, rfl, hz⟩ := Rpm.Free.after_query_cons_iff.mp hf
      obtain ⟨z₁, z₂⟩ := z
      rw [evTail_cons_plant]
      by_cases hbad : z₁ ≠ z₂ ∨ z₁.length ≠ n + 2
      · exact .inl hbad
      · refine .inr ?_
        by_cases hacc : (z₂.all fun x ↦ !inK x) = true
        · rw [ite_eq_left hacc]
          have hz' : (attemptMovesStop pick logInvRate m z₁).Follows τ' a := by
            simp only [hacc, ↓reduceIte] at hz
            exact hz
          exact evAtt_of_followsStop pick logInvRate m (z₁, z₂) hbad τ' a hz' h
        · rw [ite_eq_right hacc]
          have hz' : (gameStrategyStop pick logInvRate rest).Follows τ' a := by
            simp only [hacc, Bool.false_eq_true, ↓reduceIte] at hz
            exact hz
          exact evTail_of_followsStop pick logInvRate rest τ' a hz'
            (h.imp (mismatch_of_cons_refused hbad hacc) openedIn_of_cons_plant)

/-! ### The stopped strategy up to the opening's first challenge -/

/-- **The stopped opening reaches the moves of the opening** after a history with no move of the
script. -/
theorem openingMovesStop_reaches_iff (pick : Pick n) (logInvRate : Nat)
    (masks : Vector K (2 ^ (n + 2))) (r : Option (Vector E n × E × List E)) (τ : GHistory n)
    (hτ : τ.countP isIop = 0) (q : GMove n) :
    (openingMovesStop pick logInvRate masks r).Reaches τ q ↔
      (openingMoves pick logInvRate masks r).Reaches τ q := by
  rcases r with _ | ⟨p, v, z'⟩
  · exact Iff.rfl
  · obtain ⟨k, hk⟩ := tableMovesStop_eq_query (zkLevels n logInvRate) (n + 2) logInvRate
      (Zk.point p).toList z' (pick.opened masks z' p v)
    obtain ⟨k', hk'⟩ := tableMoves_eq_query (zkLevels n logInvRate) (n + 2) logInvRate
      (Zk.point p).toList z' (pick.opened masks z' p v)
    rw [openingMovesStop, openingMoves, hk, hk', iopMoves, iopMoves]
    cases τ with
    | nil => rw [Rpm.Free.reaches_query_nil_iff, Rpm.Free.reaches_query_nil_iff]
    | cons y τ' =>
      obtain ⟨qy, ry⟩ := y
      have hne : qy ≠ .iop .sample := by
        rintro rfl
        rw [List.countP_cons] at hτ
        have e : isIop (⟨GMove.iop .sample, ry⟩ : (q : GMove n) × q.Answer) = true := rfl
        rw [e] at hτ
        simp at hτ
      exact ⟨fun h ↦ absurd h (Rpm.Free.not_reaches_query_cons_of_ne hne),
        fun h ↦ absurd h (Rpm.Free.not_reaches_query_cons_of_ne hne)⟩

/-- The stopped attempt reaches the moves of the attempt after a history with no move of the
script. -/
theorem attemptMovesStop_reaches_iff (pick : Pick n) (logInvRate : Nat)
    (masks : Vector K (2 ^ (n + 2))) (z : List E) (τ : GHistory n) (hτ : τ.countP isIop = 0)
    (q : GMove n) :
    (attemptMovesStop pick logInvRate masks z).Reaches τ q ↔
      (attemptMoves pick logInvRate masks z).Reaches τ q := by
  rw [attemptMovesStop, attemptMoves]
  cases τ with
  | nil => rw [Rpm.Free.reaches_query_nil_iff, Rpm.Free.reaches_query_nil_iff]
  | cons y τ' =>
    obtain ⟨qy, ry⟩ := y
    have hτ' : τ'.countP isIop = 0 := by
      rw [List.countP_cons] at hτ
      omega
    by_cases hq : qy = .announce (evalWords (pick.committed masks) z)
    · subst hq
      rw [Rpm.Free.reaches_query_cons_self_iff, Rpm.Free.reaches_query_cons_self_iff]
      exact openingMovesStop_reaches_iff pick logInvRate masks ry τ' hτ' q
    · exact ⟨fun h ↦ absurd h (Rpm.Free.not_reaches_query_cons_of_ne hq),
        fun h ↦ absurd h (Rpm.Free.not_reaches_query_cons_of_ne hq)⟩

/-- **The stopped strategy reaches the moves of the strategy** after a history with no move of
the script: the two differ after the opening's first challenge only. -/
theorem gameStrategyStop_reaches_iff (pick : Pick n) (logInvRate : Nat) :
    ∀ (l : List (Vector K (2 ^ (n + 2)))) (τ : GHistory n), τ.countP isIop = 0 → ∀ q : GMove n,
      ((gameStrategyStop pick logInvRate l).Reaches τ q ↔
        (gameStrategy pick logInvRate l).Reaches τ q)
  | [], _, _, _ => Iff.rfl
  | m :: rest, τ, hτ, q => by
    rw [gameStrategyStop, gameStrategy]
    cases τ with
    | nil => rw [Rpm.Free.reaches_query_nil_iff, Rpm.Free.reaches_query_nil_iff]
    | cons y τ' =>
      obtain ⟨qy, ry⟩ := y
      have hτ' : τ'.countP isIop = 0 := by
        rw [List.countP_cons] at hτ
        omega
      by_cases hq : qy = .plant
      · subst hq
        rw [Rpm.Free.reaches_query_cons_self_iff, Rpm.Free.reaches_query_cons_self_iff]
        by_cases hacc : (ry.2.all fun x ↦ !inK x) = true
        · rw [ite_eq_left hacc, ite_eq_left hacc]
          exact attemptMovesStop_reaches_iff pick logInvRate m ry.1 τ' hτ' q
        · rw [ite_eq_right hacc, ite_eq_right hacc]
          exact gameStrategyStop_reaches_iff pick logInvRate rest τ' hτ' q
      · exact ⟨fun h ↦ absurd h (Rpm.Free.not_reaches_query_cons_of_ne hq),
          fun h ↦ absurd h (Rpm.Free.not_reaches_query_cons_of_ne hq)⟩

end Shape

/-- **No guess hits the first round message but with probability `1 / |E|`**, given that the
stopped strategy of the honest table reaches the move after the history, as
`firstCoeffHit_le`. -/
theorem firstCoeffHit_leStop {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) (τ : GHistory n) (q : GMove n) (guess : E × E) :
    Pr{let l ← masksLaw (n + 2)}[
        (gameStrategyStop (realPick n data) logInvRate l).Reaches τ q ∧
          FirstCoeffHit data l τ q guess] ≤
      (Fintype.card E : ℝ≥0∞)⁻¹ * Pr{let l ← masksLaw (n + 2)}[
        (gameStrategyStop (realPick n data) logInvRate l).Reaches τ q] := by
  by_cases hτ : τ.countP isIop = 0
  · have e : ∀ l, (gameStrategyStop (realPick n data) logInvRate l).Reaches τ q =
        (gameStrategy (realPick n data) logInvRate l).Reaches τ q := fun l ↦
      propext (gameStrategyStop_reaches_iff (realPick n data) logInvRate l τ hτ q)
    simp only [e]
    exact firstCoeffHit_le hvalid data τ q guess
  · rw [prEvent_eq_zero_of_forall_not _ _ fun l hl ↦
      hτ (counts_of_firstCoeff data guess.1 guess.2 l τ hl.2.2.2.2).1]
    exact zero_le

/-! ## One attempt -/

section Attempt

variable {choice : ZeroKnowledgeChoice} (hvalid : ZkValid choice.n choice.logInvRate)
  (B : Vector E choice.n → List E → Level0Coins → Prop) (G : List E → ProbComp Prop)
  {Nmax Q₂ : Nat}
  (hcalls : ∀ commitment,
    Common.QueryCostAtMost (lazyOps.lift (choice.choosePoint commitment)) callCost Q₂)
  (hmax : ∀ (z : List E) (p : Vector E choice.n) (ε : E), Zk.hides p = true →
    Pr{let b ← idealCoins choice.logInvRate
        (fun p z coins ↦ ∃ c, StopView coins c ∧ B p z c) p z ε}[b] ≤ Pr{let b ← G z}[b])

include hvalid hcalls hmax in
/-- **One stopped attempt against the ideal challenges**, as `attempt_le`, where `G z` bounds
the views of the ideal challenges at `z` that are in `B`. -/
theorem attempt_leStop (m : Vector K (2 ^ (choice.n + 2)))
    (rest : List (Vector K (2 ^ (choice.n + 2)))) (z : List E)
    (hacc : (z.all fun x ↦ !inK x) = true) (st : GState choice.n)
    (hs : Sized3 Nmax st.2.1 st.2.2) (hinv : SimInv st.2.1 st.2.2)
    (hz : PointAt choice.n choice.logInvRate st.2.1
      (plantedRoot choice.n choice.logInvRate st.1.levels) z)
    (hfail : st.1.driver.failed = false) :
    Pr{let b ← (fun y ↦ (EvAtt choice.data B z y.1.transcript ∨
          (Rpm.Free.Trace.finalState st y.1).1.driver.failed = true) ∧
          ¬Rpm.Free.Trace.Any (fun τ ↦ Hit choice.data (m :: rest) (⟨.plant, (z, z)⟩ :: τ)) st
            y.1) <$>
        (attemptMovesStop (realPick choice.n choice.data) choice.logInvRate m z).runTrace
          (gameEnvStop plainBase choice) st}[b] ≤
      Pr{let b ← G z}[b] + attErr Nmax Q₂ := by
  rw [attemptMovesStop, map_runTrace_query]
  refine (prEvent_bind_le_bad _ _
    (fun w ↦ ¬AnnouncePostStop choice Nmax Q₂ st z
      (evalWords ((realPick choice.n choice.data).committed m) z) w)
    (ε := Pr{let b ← G z}[b] + (ENNReal.ofReal (invErr (Nmax + Q₂ + openCost) 1) +
      (ENNReal.ofReal (openErr (Nmax + Q₂ + openCost + 1)) + ENNReal.ofReal grindError)))
    fun w hw hpost ↦ ?_).trans ?_
  · obtain ⟨r, st'⟩ := w
    obtain ⟨hs', hinv', hw1⟩ := not_not.mp hpost
    rcases r with _ | ⟨p, v, z'⟩
    · -- the point does not hide the data: no opening
      have hd : st'.1.driver = st.1.driver := hw1
      refine le_trans (le_of_eq ?_) zero_le
      show Pr{let b ← (fun y ↦ _) <$>
        (Rpm.Free.pure ()).runTrace (gameEnvStop plainBase choice) st'}[b] = 0
      rw [Rpm.Free.runTrace_pure, map_pure]
      refine prEvent_pure_of_not ?_
      rintro ⟨hev | hev, -⟩
      · exact hev
      · have hev' : st'.1.driver.failed = true := hev
        rw [hd, hfail] at hev'
        exact absurd hev' (by simp)
    · -- the opening
      obtain ⟨rfl, hhide, rfl, seed, hdrv, hseed⟩ := hw1
      obtain ⟨R, hR⟩ := tableMovesStop_eq_query (zkLevels choice.n choice.logInvRate)
        (choice.n + 2) choice.logInvRate (Zk.point p).toList z'
        ((realPick choice.n choice.data).opened m z' p (evalWords choice.data p.toList))
      have hmoves : openingMovesStop (realPick choice.n choice.data) choice.logInvRate m
          (some (p, evalWords choice.data p.toList, z')) =
            .query (.iop .sample) fun ε ↦ iopMoves (R ε) := by
        rw [openingMovesStop, hR, iopMoves]
      dsimp only
      rw [hmoves, map_runTrace_query]
      refine (prEvent_bind_le_bad _ _
        (fun w2 ↦ ¬SamplePost choice (Nmax + Q₂ + openCost) st' w2)
        (ε := Pr{let b ← G z'}[b] + ENNReal.ofReal (openErr (Nmax + Q₂ + openCost + 1)) +
          ENNReal.ofReal grindError)
        fun w2 hw2 hpost2 ↦ ?_).trans ?_
      · obtain ⟨ε, st2⟩ := w2
        obtain ⟨state, hε, hε0, hg2, hs2, hinv2, hfreshImp⟩ := not_not.mp hpost2
        dsimp only at hε hε0 hg2 hs2 hinv2 hfreshImp
        by_cases hhit : ∃ e ∈ st2.2.1.edges, headOf e.1 = (prodRound (level0Fold ε
            (Zk.point p).toList z' ((realPick choice.n choice.data).opened m z' p
              (evalWords choice.data p.toList)) [])).headD 0
        · -- an edge holds the first round message: the event does not hold
          obtain ⟨e, he, hhead⟩ := hhit
          refine le_trans (le_of_eq ?_) zero_le
          refine prEvent_eq_zero_of_forall_not _ _ fun y hy ↦ hy.2 ?_
          refine .inr (.inl ⟨ε, rfl, e, he, rfl, not_mismatch_attempt z' hz.1 _ p, hε0, ?_⟩)
          refine (firstCoeff_cons_plant choice.data m rest (z', z') _ ε).trans
            ((ite_eq_left hacc).trans ?_)
          rw [hhead]
          rfl
        · -- a fresh start
          have hfresh := hfreshImp _ fun e he h ↦ hhit ⟨e, he, h⟩
          have hd2 : st2.1.driver = sampledDriver
              (openDriverStop choice.n choice.logInvRate st.1.levels
                ⟨plantedRoot choice.n choice.logInvRate st.1.levels,
                  evalWords ((realPick choice.n choice.data).committed m) z'⟩ p
                (evalWords choice.data p.toList) z' seed) ε state := by
            rw [hg2, hdrv]
          refine (prEvent_mono_of_support _ _ _ fun y _ hy ↦ ?_).trans
            ((opening_stepStop hvalid st2 _ _ p _ z' seed state ε _ R hR hz.1 hd2 hs2 hfresh
              B).trans (add_le_add (add_le_add (hmax z' p ε hhide) le_rfl) le_rfl))
          obtain ⟨hev, -⟩ := hy
          have hev' : (evalWords choice.data p.toList ≠ evalWords choice.data p.toList ∨
              z' ≠ z' ∨ B p z' (coinsOf (⟨.sample, ε⟩ :: iopPart y.1.transcript))) ∨
              (Rpm.Free.Trace.finalState st2 y.1).1.driver.failed = true := hev
          rcases hev' with (h | h | h) | h
          · exact absurd rfl h
          · exact absurd rfl h
          · exact .inl h
          · exact .inr h
      · refine (add_le_add (sample_stepStop st' _ _ p _ z' seed hdrv hseed hs' hinv')
          le_rfl).trans (le_of_eq ?_)
        ring
  · refine (add_le_add (announce_stepStop hvalid st z _ hs hinv hz hcalls) le_rfl).trans
      (le_of_eq ?_)
    rw [attErr]
    ring

end Attempt

/-! ## The attempts in turn -/

section Strategy

variable {choice : ZeroKnowledgeChoice} (hvalid : ZkValid choice.n choice.logInvRate)
  (B : Vector E choice.n → List E → Level0Coins → Prop) (G : List E → ProbComp Prop)
  {Nmax Q₂ : Nat}
  (hcalls : ∀ commitment,
    Common.QueryCostAtMost (lazyOps.lift (choice.choosePoint commitment)) callCost Q₂)
  (hmax : ∀ (z : List E) (p : Vector E choice.n) (ε : E), Zk.hides p = true →
    Pr{let b ← idealCoins choice.logInvRate
        (fun p z coins ↦ ∃ c, StopView coins c ∧ B p z c) p z ε}[b] ≤ Pr{let b ← G z}[b])

/-- The stopped strategy with no masks left has no bad run. -/
theorem strategy_nilStop (st : GState choice.n) (hfail : st.1.driver.failed = false) :
    Pr{let b ← RunBad B [] st <$>
        (gameStrategyStop (realPick choice.n choice.data) choice.logInvRate []).runTrace
          (gameEnvStop plainBase choice) st}[b] = 0 := by
  rw [gameStrategyStop, Rpm.Free.runTrace_pure, map_pure]
  refine prEvent_pure_of_not ?_
  rintro ⟨hev | hev, -⟩
  · exact hev
  · have hev' : st.1.driver.failed = true := hev
    rw [hfail] at hev'
    exact absurd hev' (by simp)

include hvalid hcalls hmax in
/-- **One stopped attempt more**, as `strategy_cons_le`. -/
theorem strategy_cons_leStop (m : Vector K (2 ^ (choice.n + 2)))
    (rest : List (Vector K (2 ^ (choice.n + 2)))) {N : Nat} (st : GState choice.n)
    (hN : N + plantCost ≤ Nmax) (hs : Sized3 N st.2.1 st.2.2) (hinv : SimInv st.2.1 st.2.2)
    (hfail : st.1.driver.failed = false) (Tl : (Fin (choice.n + 2) → E) → ProbComp Prop)
    (R η' : ℝ≥0∞)
    (ih : ∀ st' : GState choice.n, Sized3 (N + plantCost) st'.2.1 st'.2.2 →
      SimInv st'.2.1 st'.2.2 → st'.1.driver.failed = false →
      Pr{let b ← RunBad B rest st' <$>
          (gameStrategyStop (realPick choice.n choice.data) choice.logInvRate rest).runTrace
            (gameEnvStop plainBase choice) st'}[b] ≤ R)
    (hTl : ∀ u, R ≤ Pr{let b ← Tl u}[b] + attErr Nmax Q₂ + η') :
    Pr{let b ← RunBad B (m :: rest) st <$>
        (gameStrategyStop (realPick choice.n choice.data) choice.logInvRate (m :: rest)).runTrace
          (gameEnvStop plainBase choice) st}[b] ≤
      Pr{let b ← ($ᵗ (Fin (choice.n + 2) → E)) >>= fun u ↦
          if ((List.ofFn u).all fun x ↦ !inK x) = true then G (List.ofFn u) else Tl u}[b] +
        attErr Nmax Q₂ +
        Pr{let u ← $ᵗ (Fin (choice.n + 2) → E)}[¬((List.ofFn u).all fun x ↦ !inK x) = true] *
          η' + ENNReal.ofReal (plantErr N) := by
  rw [gameStrategyStop, map_runTrace_query, gameEnvStop_plant]
  refine plant_step_proved hvalid st hs hinv _ _
    (fun u ↦ ((List.ofFn u).all fun x ↦ !inK x) = true) _ η' ?_
  rintro ⟨⟨z1, z2⟩, st'⟩ hw u ⟨h1, h2, hg, hpt, hs', hinv'⟩
  dsimp only at h1 h2 hg hpt hs' hinv'
  subst h1 h2
  have hfail' : st'.1.driver.failed = false := by
    have hd : st'.1.driver = st.1.driver := by rw [hg]
    rw [hd]
    exact hfail
  constructor
  · intro hP
    simp only [hP, ↓reduceIte]
    refine (prEvent_mono_of_support _ _ _ fun y _ hy ↦ ?_).trans
      (attempt_leStop hvalid B G hcalls hmax m rest (List.ofFn u) hP st' (hs'.mono hN) hinv' hpt
        hfail')
    obtain ⟨hev, hnh⟩ := hy
    have hev' : EvTail choice.data B (⟨.plant, (List.ofFn u, List.ofFn u)⟩ :: y.1.transcript) ∨
        (Rpm.Free.Trace.finalState st' y.1).1.driver.failed = true := hev
    rw [evTail_cons_plant, ite_eq_left hP] at hev'
    refine ⟨?_, fun h ↦ hnh (.inr h)⟩
    rcases hev' with ((h | h) | h) | h
    · exact absurd rfl h
    · exact absurd List.length_ofFn h
    · exact .inl h
    · exact .inr h
  · intro hP
    simp only [hP]
    refine (prEvent_mono_of_support _ _ _ fun y _ hy ↦ ?_).trans
      ((ih st' hs' hinv' hfail').trans (hTl u))
    obtain ⟨hev, hnh⟩ := hy
    have hev' : EvTail choice.data B (⟨.plant, (List.ofFn u, List.ofFn u)⟩ :: y.1.transcript) ∨
        (Rpm.Free.Trace.finalState st' y.1).1.driver.failed = true := hev
    rw [evTail_cons_plant, ite_eq_right hP] at hev'
    refine ⟨?_, fun h ↦ hnh (.inr (trace_any_mono y.1
      (hit_cons_refused m rest (List.ofFn u) List.length_ofFn hP) st' h))⟩
    rcases hev' with ((h | h) | h) | h
    · exact absurd rfl h
    · exact absurd List.length_ofFn h
    · exact .inl h
    · exact .inr h

include hvalid hcalls hmax in
/-- **The stopped strategy against the ideal commitment**, as `strategy_le`. -/
theorem strategy_leStop :
    ∀ (masks : List (Vector K (2 ^ (choice.n + 2)))) (N : Nat) (st : GState choice.n),
      N + masks.length * plantCost ≤ Nmax → Sized3 N st.2.1 st.2.2 → SimInv st.2.1 st.2.2 →
      st.1.driver.failed = false →
      Pr{let b ← RunBad B masks st <$>
          (gameStrategyStop (realPick choice.n choice.data) choice.logInvRate masks).runTrace
            (gameEnvStop plainBase choice) st}[b] ≤
        Pr{let b ← idealPoint (choice.n + 2) (masks.length - 1) >>= fun w ↦ G (List.ofFn w)}[b] +
          attErr Nmax Q₂ + pErr choice.n masks.length N
  | [], N, st, _, _, _, hfail => (strategy_nilStop B st hfail).le.trans zero_le
  | [m], N, st, hN, hs, hinv, hfail => by
    have hN' : N + plantCost ≤ Nmax := by simpa using hN
    refine (strategy_cons_leStop hvalid B G hcalls hmax m [] st hN' hs hinv hfail
      (fun u ↦ G (List.ofFn u)) 0 0 (fun st' _ _ hfail' ↦ (strategy_nilStop B st' hfail').le)
      fun u ↦ zero_le).trans (le_of_eq ?_)
    rw [show ([m].length - 1) = 0 from rfl, idealPoint]
    simp only [ite_self]
    show _ = _ + _ + (_ + _ * 0)
    ring
  | m :: m' :: rest, N, st, hN, hs, hinv, hfail => by
    have hN1 : N + plantCost ≤ Nmax := by
      simp only [List.length_cons, Nat.add_mul, one_mul] at hN
      omega
    have hN2 : N + plantCost + (m' :: rest).length * plantCost ≤ Nmax := by
      simp only [List.length_cons, Nat.add_mul, one_mul] at hN ⊢
      omega
    refine (strategy_cons_leStop hvalid B G hcalls hmax m (m' :: rest) st hN1 hs hinv hfail
      (fun _ ↦ idealPoint (choice.n + 2) rest.length >>= fun w ↦ G (List.ofFn w)) _
      (pErr choice.n (m' :: rest).length (N + plantCost))
      (fun st' hs' hinv' hfail' ↦
        strategy_leStop (m' :: rest) (N + plantCost) st' hN2 hs' hinv' hfail')
      fun u ↦ le_rfl).trans (le_of_eq ?_)
    rw [show (m :: m' :: rest).length - 1 = rest.length + 1 from rfl, idealPoint_succ_bind]
    show _ = _ + _ + (_ + _ * _)
    ring

end Strategy

/-! ## S4: no edge holds the first round message -/

open Classical in
/-- **No edge holds the first round message at the stopped opening's first challenge**, the
masks drawn, as `hit_le_proved`. -/
theorem hit_leStop {choice : ZeroKnowledgeChoice}
    (hvalid : ZkValid choice.n choice.logInvRate) {N Q₂ : Nat} (s : RomSim) (c : RomCache)
    (hs : Sized3 N s c)
    (hcalls : ∀ commitment,
      Common.QueryCostAtMost (lazyOps.lift (choice.choosePoint commitment)) callCost Q₂) :
    Pr{let b ← masksLaw (choice.n + 2) >>= fun l ↦
        (fun y ↦ Rpm.Free.Trace.Any (Hit choice.data l) (GameState.start choice.n, (s, c)) y.1) <$>
          (gameStrategyStop (realPick choice.n choice.data) choice.logInvRate l).runTrace
            (gameEnvStop plainBase choice) (GameState.start choice.n, (s, c))}[b] ≤
      ENNReal.ofReal (hitErr N Q₂) := by
  have h := Common.Interactive.prEvent_any_le_potential (masksLaw (choice.n + 2))
    (fun l ↦ gameStrategyStop (realPick choice.n choice.data) choice.logInvRate l)
    (gameEnvStop plainBase choice) (fun l ↦ Hit choice.data l)
    (fun τ q _ r st' ↦ if PreOpen τ ∧ (sampleOf q r).isSome = true then
      (st'.2.1.edges.length : ℝ≥0∞) * (Fintype.card E : ℝ≥0∞)⁻¹ else 0)
    (fun τ st ↦ if PreOpen τ then
      (if Sized (sizeAfter N Q₂ τ) st.2.1 st.2.2 then ENNReal.ofReal (hitErr N Q₂) else ⊤) else 0)
    (fun τ q st r st' ↦ ?_) (fun τ q st z hz ↦ ?_) (GameState.start choice.n, (s, c))
  · refine h.trans (le_of_eq ?_)
    have h0 : PreOpen ([] : GHistory choice.n) := ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
    have hs0 : Sized (sizeAfter N Q₂ ([] : GHistory choice.n)) s c := by
      simpa [sizeAfter] using hs.1
    simp only [h0, hs0, ↓reduceIte]
  · -- a guess hits with probability `1 / |E|`
    by_cases hcond : PreOpen τ ∧ (sampleOf q r).isSome = true
    · rw [ite_eq_left hcond]
      obtain ⟨ε, hε⟩ := Option.isSome_iff_exists.mp hcond.2
      refine (prEvent_mono _ _ (fun l ↦ ∃ guess ∈ st'.2.1.edges.map (fun e ↦ (ε, headOf e.1)),
        (gameStrategyStop (realPick choice.n choice.data) choice.logInvRate l).Reaches τ q ∧
          FirstCoeffHit choice.data l τ q guess) fun l hl ↦ ?_).trans ?_
      · obtain ⟨hr, ε', hε', e, he, hfc⟩ := hl
        obtain rfl : ε' = ε := Option.some.inj (hε'.symm.trans hε)
        exact ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, hr, hfc⟩
      · refine (Common.Interactive.prEvent_exists_mem_list_le _ _ _ fun guess _ ↦
          firstCoeffHit_leStop hvalid choice.data τ q guess).trans (le_of_eq ?_)
        rw [List.length_map, mul_assoc]
    · rw [ite_eq_right hcond, zero_mul]
      refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun l hl hh ↦ hcond ?_)
      obtain ⟨-, ε, hε, e, -, -, -, -, hfc⟩ := hh
      obtain ⟨h1, h2, h3⟩ := counts_of_firstCoeff choice.data ε _ l τ hfc
      rw [length_of_mem_support_masksLaw hl] at h2
      exact ⟨⟨h1, h2, h3⟩, by rw [hε]; rfl⟩
  · -- the potential pays the guesses
    by_cases hpre : PreOpen τ
    swap
    · have hpre' : ¬PreOpen (τ ++ [⟨q, z.1⟩]) := fun h ↦ hpre h.of_snoc
      simp only [hpre, hpre', false_and, ↓reduceIte, add_zero, le_refl]
    by_cases hsz : Sized (sizeAfter N Q₂ τ) st.2.1 st.2.2
    swap
    · simp only [hpre, hsz, ↓reduceIte, le_top]
    simp only [hpre, hsz, ↓reduceIte, true_and]
    obtain ⟨hp1, hp2, hp3⟩ := hpre
    cases q with
    | plant =>
      have hnone : (sampleOf (GMove.plant (n := choice.n)) z.1).isSome = false := rfl
      rw [ite_eq_right (by rw [hnone]; simp), zero_add]
      split_ifs with h1 h2
      · exact le_rfl
      · refine absurd ?_ h2
        have := sized_gameEnvStop .plant st (plantMove_cost hvalid st.1) hsz z hz
        have e : sizeAfter N Q₂ (τ ++ [⟨GMove.plant, z.1⟩]) = sizeAfter N Q₂ τ + plantCost := by
          simp only [sizeAfter, countP_snoc]
          have e1 : isPlant (⟨GMove.plant, z.1⟩ : (q : GMove choice.n) × q.Answer) = true := rfl
          have e2 : isAnnounce (⟨GMove.plant, z.1⟩ : (q : GMove choice.n) × q.Answer) = false :=
            rfl
          simp only [e1, e2, ↓reduceIte, Bool.false_eq_true, Nat.add_mul, one_mul, add_zero]
          omega
        rw [e]
        exact this
      · exact zero_le
    | announce o =>
      have hnone : (sampleOf (GMove.announce (n := choice.n) o) z.1).isSome = false := rfl
      rw [ite_eq_right (by rw [hnone]; simp), zero_add]
      split_ifs with h1 h2
      · exact le_rfl
      · refine absurd ?_ h2
        have := sized_gameEnvStop (.announce o) st (announceMoveStop_cost hvalid hcalls o st.1)
          hsz z hz
        have e : sizeAfter N Q₂ (τ ++ [⟨GMove.announce o, z.1⟩]) =
            sizeAfter N Q₂ τ + (Q₂ + openCost) := by
          simp only [sizeAfter, countP_snoc]
          have e1 : isPlant (⟨GMove.announce o, z.1⟩ : (q : GMove choice.n) × q.Answer) = false :=
            rfl
          have e2 : isAnnounce (⟨GMove.announce o, z.1⟩ : (q : GMove choice.n) × q.Answer) =
              true := rfl
          simp only [e1, e2, ↓reduceIte, Bool.false_eq_true, Nat.add_mul, one_mul, add_zero]
          omega
        rw [e]
        exact this
      · exact zero_le
    | iop mv =>
      have hpost : ¬PreOpen (τ ++ [⟨GMove.iop mv, z.1⟩]) := by
        rintro ⟨h, -, -⟩
        rw [countP_snoc] at h
        have e1 : isIop (⟨GMove.iop mv, z.1⟩ : (q : GMove choice.n) × q.Answer) = true := rfl
        rw [e1] at h
        simp at h
      rw [ite_eq_right hpost, add_zero]
      split_ifs with hsome
      · -- the first challenge: the edges are at most the size
        cases mv with
        | sample =>
          have hsz' := sized_gameEnvStop (.iop .sample) st (sampleMove_cost choice st.1) hsz z hz
          have hedges : z.2.2.1.edges.length ≤ N + Q₂ + 2 ^ 34 := by
            refine hsz'.1.trans ?_
            have hz2 : zkAttempts = 2 := rfl
            simp only [sizeAfter, plantCost, openCost]
            rw [hz2] at hp2
            have a1 := Nat.mul_le_mul_right (2 ^ 32) hp2
            have a2 := Nat.mul_le_mul_right (Q₂ + 2 ^ 10) hp3
            omega
          rw [E.card, ← div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]
          refine (ENNReal.div_le_div_right (Nat.cast_le.mpr hedges) _).trans (le_of_eq ?_)
          rw [natCast_div_two_pow, hitErr]
          exact congrArg ENNReal.ofReal (by push_cast; ring)
        | send x => exact absurd hsome (by simp [sampleOf])
        | grind => exact absurd hsome (by simp [sampleOf])
        | commit shown => exact absurd hsome (by simp [sampleOf])
        | query => exact absurd hsome (by simp [sampleOf])
        | rows opened => exact absurd hsome (by simp [sampleOf])
      · exact zero_le

/-! ## The masks drawn -/

/-- **The stopped run after the distinguisher's choice against the ideal commitment**, as
`runHas_le`: the event of the opening is on the challenges of the history (`OpenedIn`), and `G`
bounds the views of the ideal challenges that are in `B`. -/
theorem runHas_leStop (B : (n : Nat) → Nat → Vector E n → List E → Level0Coins → Prop)
    (c : ZeroKnowledgeChoice × (RomSim × RomCache)) (hvalid : ZkValid c.1.n c.1.logInvRate)
    (G : List E → ProbComp Prop) {Q₁ Q₂ : Nat}
    (hcalls : ∀ commitment,
      Common.QueryCostAtMost (lazyOps.lift (c.1.choosePoint commitment)) callCost Q₂)
    (hmax : ∀ (z : List E) (p : Vector E c.1.n) (ε : E), Zk.hides p = true →
      Pr{let b ← idealCoins c.1.logInvRate
          (fun p z coins ↦ ∃ c', StopView coins c' ∧ B c.1.n c.1.logInvRate p z c') p z ε}[b] ≤
        Pr{let b ← G z}[b])
    (hs : Sized3 Q₁ c.2.1 c.2.2) (hinv : SimInv c.2.1 c.2.2) :
    Pr{let b ← runHasStop realPick (fun choice τ g ↦
        Mismatch choice.data τ ∨ OpenedIn (B choice.n choice.logInvRate) τ ∨
          g.driver.failed = true) c}[b] ≤
      Pr{let b ← idealPoint (c.1.n + 2) (zkAttempts - 1) >>= fun w ↦ G (List.ofFn w)}[b] +
        attErr (Q₁ + zkAttempts * plantCost) Q₂ + pErr c.1.n zkAttempts Q₁ +
        ENNReal.ofReal (hitErr Q₁ Q₂) := by
  rw [runHasStop, ite_eq_left hvalid]
  have key : ∀ l : List (Vector K (2 ^ (c.1.n + 2))),
      Pr{let b ← (fun y ↦ Mismatch c.1.data y.1.transcript ∨
          OpenedIn (B c.1.n c.1.logInvRate) y.1.transcript ∨
            (Rpm.Free.Trace.finalState (GameState.start c.1.n, c.2) y.1).1.driver.failed = true) <$>
        (gameStrategyStop (realPick c.1.n c.1.data) c.1.logInvRate l).runTrace
          (gameEnvStop plainBase c.1) (GameState.start c.1.n, c.2)}[b] ≤
      Pr{let b ← (fun y ↦ Rpm.Free.Trace.Any (Hit c.1.data l) (GameState.start c.1.n, c.2) y.1) <$>
        (gameStrategyStop (realPick c.1.n c.1.data) c.1.logInvRate l).runTrace
          (gameEnvStop plainBase c.1) (GameState.start c.1.n, c.2)}[b] +
      Pr{let b ← RunBad (B c.1.n c.1.logInvRate) l (GameState.start c.1.n, c.2) <$>
        (gameStrategyStop (realPick c.1.n c.1.data) c.1.logInvRate l).runTrace
          (gameEnvStop plainBase c.1) (GameState.start c.1.n, c.2)}[b] := by
    intro l
    refine (prEvent_mono_of_support _ _
      (fun y ↦ Rpm.Free.Trace.Any (Hit c.1.data l) (GameState.start c.1.n, c.2) y.1 ∨
        RunBad (B c.1.n c.1.logInvRate) l (GameState.start c.1.n, c.2) y)
      fun y hy hev ↦ ?_).trans (prEvent_or_le _ _ _)
    by_cases hh : Rpm.Free.Trace.Any (Hit c.1.data l) (GameState.start c.1.n, c.2) y.1
    · exact .inl hh
    · refine .inr ⟨?_, hh⟩
      have hf := follows_of_mem_support_runTrace _ _ _ y hy
      rcases hev with h | h | h
      · exact .inl (evTail_of_followsStop _ _ l _ _ hf (.inl h))
      · exact .inl (evTail_of_followsStop _ _ l _ _ hf (.inr h))
      · exact .inr h
  refine (prEvent_bind_le_add2 _ _ _ _ key).trans ?_
  have h1 := hit_leStop hvalid c.2.1 c.2.2 hs hcalls
  have h2 :
      Pr{let b ← masksLaw (c.1.n + 2) >>= fun l ↦
            RunBad (B c.1.n c.1.logInvRate) l (GameState.start c.1.n, c.2) <$>
              (gameStrategyStop (realPick c.1.n c.1.data) c.1.logInvRate l).runTrace
                (gameEnvStop plainBase c.1) (GameState.start c.1.n, c.2)}[b] ≤
        Pr{let b ← idealPoint (c.1.n + 2) (zkAttempts - 1) >>= fun w ↦ G (List.ofFn w)}[b] +
          attErr (Q₁ + zkAttempts * plantCost) Q₂ + pErr c.1.n zkAttempts Q₁ := by
    refine prEvent_bind_le _ _ fun l hl ↦ ?_
    have hlen := length_of_mem_support_masksLaw hl
    have h := strategy_leStop hvalid (B c.1.n c.1.logInvRate) G hcalls hmax l Q₁
      (GameState.start c.1.n, c.2) (by rw [hlen]) hs hinv rfl
    rw [hlen] at h
    exact h
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  ring

/-! ## The stopped run and the ideal opening -/

set_option exponentiation.threshold 600 in
/-- **The stopped run against the ideal opening**, as `run_le_ideal`. Let `B` be a set of
challenges that a view (`StopView`) of the challenges of the ideal opening meets with
probability at most `δ`. Then in the Merkle-lazy run of the stopped strategy on the honest
table, after the choice of a distinguisher of at most `Q` calls, the history has a mismatch, or
the challenges of its opening are in `B`, or a proof of work of the opening finds no nonce, with
probability at most `δ` plus the freshness term and the term of the proofs of work. -/
theorem run_le_idealStop {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (hD : distinguisher.CallsAtMost Q)
    (B : (n : Nat) → Nat → Vector E n → List E → Level0Coins → Prop) (δ : ℝ≥0∞)
    (hB : ∀ (n logInvRate : Nat), ZkValid n logInvRate →
      ∀ choose : List E → Vector E n × E, (∀ z, Zk.hides (choose z).1 = true) →
      ∀ queries : ProbComp (List Nat),
        (∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) →
        Pr{let b ← idealOpening (fun p z coins ↦ ∃ c, StopView coins c ∧ B n logInvRate p z c)
            choose queries}[b] ≤ δ) :
    Pr{let b ← choiceRun plainBase distinguisher (Common.SimState.init Common.KState320.zero, ∅) >>=
        runHasStop realPick fun choice τ g ↦
          Mismatch choice.data τ ∨ OpenedIn (B choice.n choice.logInvRate) τ ∨
            g.driver.failed = true}[b] ≤
      δ + ENNReal.ofReal (freshError Q) + ENNReal.ofReal grindError := by
  by_cases hsmall : Q + 2 ^ 36 ≤ 2 ^ 191
  swap
  · -- the freshness term is at least one
    have h1 : (1 : ℝ) ≤ freshError Q := by
      have hbig : (2 : ℝ) ^ 191 ≤ (Q : ℝ) + 2 ^ 36 := by exact_mod_cast (not_le.mp hsmall).le
      unfold freshError
      have := (one_le_div (by positivity : (0 : ℝ) < 2 ^ 191)).mpr hbig
      have h20 : (0 : ℝ) ≤ ((Q : ℝ) + 2 ^ 36) / 2 ^ 309 := by positivity
      linarith
    calc _ ≤ (1 : ℝ≥0∞) := prEvent_le_one _
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (freshError Q) := ENNReal.ofReal_le_ofReal h1
      _ ≤ δ + ENNReal.ofReal (freshError Q) + ENNReal.ofReal grindError :=
        le_add_right le_add_self
  · obtain ⟨tail, htail0, hβ0, hterms, htail⟩ := fresh_tail hsmall
    refine (choice_step hD _ (δ + ENNReal.ofReal grindError + ENNReal.ofReal (freshError Q - tail))
      fun c Q₁ Q₂ hQ hs hinv hcalls ↦ ?_).trans (le_of_eq ?_)
    · by_cases hvalid : ZkValid c.1.n c.1.logInvRate
      swap
      · rw [runHasStop, ite_eq_right hvalid]
        exact (prEvent_pure_of_not id).le.trans zero_le
      · -- the best point and batching challenge for each out-of-domain point
        obtain ⟨G, hmax, hJ⟩ : ∃ G : List E → ProbComp Prop,
            (∀ (z : List E) (p : Vector E c.1.n) (ε : E), Zk.hides p = true →
              Pr{let b ← idealCoins c.1.logInvRate
                  (fun p z coins ↦ ∃ c', StopView coins c' ∧ B c.1.n c.1.logInvRate p z c')
                  p z ε}[b] ≤ Pr{let b ← G z}[b]) ∧
            Pr{let b ← idealPoint (c.1.n + 2) (zkAttempts - 1) >>= fun w ↦ G (List.ofFn w)}[b] ≤
              δ := by
          by_cases hex : ∃ p₀ : Vector E c.1.n, Zk.hides p₀ = true
          · have : Finite (Vector E c.1.n) :=
              Finite.of_injective (fun v : Vector E c.1.n ↦ fun i : Fin c.1.n ↦ v[i])
                fun a b h ↦ Vector.ext fun i hi ↦ congrFun h ⟨i, hi⟩
            have hch : ∀ z : List E, ∃ pe : Vector E c.1.n × E, Zk.hides pe.1 = true ∧
                ∀ (p : Vector E c.1.n) (ε : E), Zk.hides p = true →
                  prEvent (idealCoins c.1.logInvRate
                    (fun p z coins ↦ ∃ c', StopView coins c' ∧ B c.1.n c.1.logInvRate p z c')
                    p z ε) ≤
                  prEvent (idealCoins c.1.logInvRate
                    (fun p z coins ↦ ∃ c', StopView coins c' ∧ B c.1.n c.1.logInvRate p z c')
                    pe.1 z pe.2) := by
              intro z
              obtain ⟨p₀, hp₀⟩ := hex
              have : Nonempty {pe : Vector E c.1.n × E // Zk.hides pe.1 = true} :=
                ⟨⟨(p₀, 0), hp₀⟩⟩
              obtain ⟨pe, hpe⟩ := Finite.exists_max
                fun pe : {pe : Vector E c.1.n × E // Zk.hides pe.1 = true} ↦
                  prEvent (idealCoins c.1.logInvRate
                    (fun p z coins ↦ ∃ c', StopView coins c' ∧ B c.1.n c.1.logInvRate p z c')
                    pe.1.1 z pe.1.2)
              exact ⟨pe.1, pe.2, fun p ε hp ↦ hpe ⟨(p, ε), hp⟩⟩
            choose ch hch1 hch2 using hch
            refine ⟨fun z ↦ idealCoins c.1.logInvRate
              (fun p z coins ↦ ∃ c', StopView coins c' ∧ B c.1.n c.1.logInvRate p z c')
              (ch z).1 z (ch z).2, fun z p ε hp ↦ hch2 z p ε hp, ?_⟩
            have h := hB c.1.n c.1.logInvRate hvalid ch hch1 (zkQueries c.1.n c.1.logInvRate)
              (zkQueries_length hvalid)
            rw [idealOpening_eq] at h
            exact h
          · exact ⟨fun _ ↦ pure False, fun z p ε hp ↦ absurd ⟨p, hp⟩ hex,
              (prEvent_bind_le _ _ fun w _ ↦ (prEvent_pure_of_not id).le).trans zero_le⟩
        refine (runHas_leStop B c hvalid G hcalls hmax hs hinv).trans ?_
        -- the terms
        have ha := announceErr_nonneg (Q₁ + zkAttempts * plantCost) Q₂
        have hb := invErr_nonneg (Q₁ + zkAttempts * plantCost + Q₂ + openCost) 1
        have hc := openErr_nonneg (Q₁ + zkAttempts * plantCost + Q₂ + openCost + 1)
        have hd := plantErr_nonneg Q₁
        have he := plantErr_nonneg (Q₁ + plantCost)
        have hh := hitErr_nonneg Q₁ Q₂
        have e1 : attErr (Q₁ + zkAttempts * plantCost) Q₂ =
            ENNReal.ofReal (announceErr (Q₁ + zkAttempts * plantCost) Q₂ +
              invErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost) 1 +
              openErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost + 1)) +
            ENNReal.ofReal grindError := by
          rw [attErr, ENNReal.ofReal_add (add_nonneg ha hb) hc, ENNReal.ofReal_add ha hb]
          ring
        have e2 : pErr c.1.n zkAttempts Q₁ ≤
            ENNReal.ofReal (plantErr Q₁ + 32 / 2 ^ 128 * plantErr (Q₁ + plantCost)) := by
          show ENNReal.ofReal (plantErr Q₁) + _ * (ENNReal.ofReal (plantErr (Q₁ + plantCost)) +
            _ * 0) ≤ _
          rw [mul_zero, add_zero, ENNReal.ofReal_add hd (mul_nonneg (by positivity) he),
            ENNReal.ofReal_mul (by positivity)]
          exact add_le_add le_rfl (mul_le_mul' (prEvent_refused_le hvalid) le_rfl)
        have hterms := hterms Q₁ Q₂ hQ
        calc _ ≤ δ + (ENNReal.ofReal (announceErr (Q₁ + zkAttempts * plantCost) Q₂ +
                invErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost) 1 +
                openErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost + 1)) +
              ENNReal.ofReal grindError) +
              ENNReal.ofReal (plantErr Q₁ + 32 / 2 ^ 128 * plantErr (Q₁ + plantCost)) +
              ENNReal.ofReal (hitErr Q₁ Q₂) := by
              rw [e1]
              exact add_le_add (add_le_add (add_le_add hJ le_rfl) e2) le_rfl
          _ = δ + ENNReal.ofReal grindError + ENNReal.ofReal (hitErr Q₁ Q₂ +
                (announceErr (Q₁ + zkAttempts * plantCost) Q₂ +
                  invErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost) 1 +
                  openErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost + 1)) +
                (plantErr Q₁ + 32 / 2 ^ 128 * plantErr (Q₁ + plantCost))) := by
              rw [ENNReal.ofReal_add (add_nonneg hh (add_nonneg (add_nonneg ha hb) hc))
                  (add_nonneg hd (mul_nonneg (by positivity) he)),
                ENNReal.ofReal_add hh (add_nonneg (add_nonneg ha hb) hc)]
              ring
          _ ≤ δ + ENNReal.ofReal grindError +
                ENNReal.ofReal (freshError Q - tail + (Q₂ : ℝ) / 2 ^ 192) :=
              add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
          _ = δ + ENNReal.ofReal grindError + ENNReal.ofReal (freshError Q - tail) +
                ENNReal.ofReal ((Q₂ : ℝ) / 2 ^ 192) := by
              rw [ENNReal.ofReal_add hβ0 (by positivity)]
              ring
    · rw [← htail, add_assoc, ← ENNReal.ofReal_add hβ0 htail0, sub_add_cancel]
      ring

end LeanPcs.Zk

end
