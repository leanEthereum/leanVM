# Native layer in Lean: design (section 10 of the paper)

Working file for the agents implementing the native layer. Paths are relative to `formal/` unless they start with `doc/`. `Privacy/X.lean` means `formal/Proofs/lean_vm/LeanVM/Privacy/X.lean`. Line numbers are those of branch `zk-for-free-ALMOST-practical` at the time of writing.

## 0. Targets

The open obligation is `ReferenceComparisons g rank ref` (`Privacy/Indistinguishable.lean`), which `reference_reduction` turns into `WitnessIndistinguishable` and `RareFailure`. It has two halves:

- low: `∀ w a, LowComparison g w a (ref false a)` (`Privacy/SlowView.lean`);
- fast: `1/400000 ≤ (Mixed.testLaw (Mixed.criteria rank)).mass true → ∀ w a, Mixed.Comparison (Mixed.criteria rank) permutationLaw (fun π ↦ trial (uniform R) (kept (g.attempt w true π))) (g.readout w true a) (ref true a)` (`Privacy/Mixed.lean:343`).

`ref` must not depend on the child. The native layer proves both halves from explicit algebra and guest hypotheses, with

```lean
ref true a  := step (retry (step Mixed.positions L) (2^26)) (N.complete a)
ref false a := step (joint (passTape g N) Llow) fun z ↦ N.complete a (some z)
```

where `L`, `Llow` are the algebra layer's comparison laws (child-independent), `passTape` is defined natively and is child-independent, and `N.complete` is Definition N.4.3.

### Hypothesis bundle

```lean
structure NativeInputs (g : Wrapper s R) where
  Tape : Type                  -- challenge sequence τ, `{l : List E // l.length ≤ nτ}`
  Alg : Type                   -- algebraic transcript A: proof scalars, opened first-tree rows, G
  [fintypeTape : Fintype Tape] [decTape : DecidableEq Tape]
  [fintypeAlg : Fintype Alg] [decAlg : DecidableEq Alg]
  alg : Child s → R → Tape → Alg                                   -- I-A
  pass : Bool → Tape → Bool                                        -- I-P, route-dependent query test
  pub : Tape → Alg → FsTree                                        -- honest tree, first word replaced by opened rows
  tree_eq : ∀ w r τ, Agrees τ (honestTree g w r) (pub τ (alg w r τ)) (firstWord g w r)
  keep_eq : ∀ b π p, g.keep b π p = keepSpec pass b π p           -- prefix check (tape::read) && pass
  shape : g.FixedShape                                             -- Experiment.lean
  valid : ∀ w r, ValidExecution … (g.execute w r) ∧ committedSize ≤ 2^30   -- premise of I-C

def NativeInputs.complete (N) (a : Observer (2^32)) : Option (N.Tape × N.Alg) → Law Bool  -- N.4.3
```

Unused-word and guessing hypotheses (from sections 31, 40), stated as averages over `uniform R` at a fixed tape, for every deterministic guess (the independent randomness `U` of I-G is averaged out):

- `N.Unused`: I-U (a)-(c): passive words at offsets 0 and 1 uniform and independent; `Leaf0` across two coins `≤ 2^-1344`; equal leaf images at two positions `≤ 2^-1344`; coin space `|R| ≥ 2^1728`.
- `N.OodRank`: I-R (a), (b).
- `N.Guessing ε`: I-G, `∀ τ, pass τ → ∀ y ∉ opened τ, ∀ f : Alg → Image, mean (uniform R) (1[leafAt w r τ y = f (alg w r τ)] ∧ ¬Ω₀) ≤ ε`, and `Pr[Ω₀] ≤ 84/q`.

### End theorems

```lean
theorem fast_reference (N : NativeInputs g) (hu : N.Unused) (hg : N.Guessing ((134/125)*(1/2)^269))
    (L : Positions → Law (Option (N.Tape × N.Alg)))
    (heq : ∀ w i, reject (fastK g N w i) = reject (L i))
    (herr : ∀ w i, tv (fastK g N w i) (L i) ≤
      if Mixed.eligible (Mixed.criteria rank) i then 124/125*(1/2)^137 else 0)
    (hpass : ∀ w i, Mixed.eligible (Mixed.criteria rank) i → 124/125 ≤ 1 - reject (fastK g N w i))
    (w : Child s) (a : Observer (2^32)) :
    1/400000 ≤ (Mixed.testLaw (Mixed.criteria rank)).mass true →
    Mixed.Comparison (Mixed.criteria rank) permutationLaw
      (fun π ↦ trial (uniform R) (kept (g.attempt w true π))) (g.readout w true a)
      (step (retry (step Mixed.positions L) (2^26)) (N.complete a))

theorem low_reference (N) (hu : N.Unused) (hr : N.OodRank) (hg : N.Guessing _)
    (L : N.Tape → Law N.Alg)
    (hret : ∀ w, LowQueries.Retention (passMass g N) (passTape g N) (lowK g N w) L)
    (w : Child s) (a : Observer (2^32)) :
    LowComparison g w a (step (joint (passTape g N) L) fun z ↦ N.complete a (some z))
```

`fastK g N w i` is the law, under the one-attempt tape experiment IND1 given positions `i`, of `if pass τ then some (τ, alg w r τ) else none` (exhaustion included in `none`). `lowK g N w τ := map (fun r ↦ alg w r τ) (uniform R)`. `passMass g N = Pr_IND1[pass]`, `passTape g N` the law of `τ` given `pass`.

## 1. The key abstraction

Two layers, each proved equal to the Spec prover once; everything after reasons on them.

### (a) `FsTree`: the interaction branches only on challenges

`runFrom` (`Spec/Prover/Run.lean:165`) runs a `VerifierProgram` (`Spec/Verifier/Transcript.lean:111`) against a `Script` (`Spec/Prover/Script.lean`). Neither continuation receives a digest or a nonce: `commit`'s continuation gets nothing, `grind`'s nothing, `query`'s the rows of its own word. So `zip P S` is an interaction tree whose nodes are `absorb x`, `sample (E → ·)`, `grind bits`, `commit ht w row word`, `query i ps`, and `runFrom F = (zip P S).run F`. Import I-A is then structural; the algebraic transcript is `FsTree.feed τ`.

### (b) `SQ`: every native call carries its label

A free monad with two native operations:

- `hash (m : Bytes) (k : Digest256 → SQ β)`: its blocks are forward queries labelled `blk m j`;
- `duplex (rate : Fin 16 → UInt64) (advance : Bool) (k : KeccakState → SQ β)`: input `rate ‖ keep(current state)`, label `main j k` (main position `j`, candidate `k`); `advance = false` for a failed grind candidate (the sponge keeps its parent).

Interpretation `SQ.toL : SQ β → KeccakState → LQuerier Label KeccakState β`. Every label determines a block string `s` (Def N.4.1) and the query's input is `ι_rec(s)` by construction, so F1 to F3 and N.4.1 are definitional. Programmed calls are the labels `main j k` with `j ≥ 4`.

### Interface fields for the Spec prover

| field | discharged by | new Lean |
|---|---|---|
| `candidateQ = forget (honestSQ w r).toL` | `prove_eq_run` (`Privacy/Oracle.lean:47`), `Wrapper.candidateQ` (`Oracle.lean:97`); new `runFrom_eq_zip`; sponge (`duplex`, `absorb`, `squeeze`, `absorbNonce`, `Transcript.lean:77-96`) translated to `SQ` | ~350 |
| I-A digest-free | structural (`Script` docstring) | ~0 |
| I-C at every function `F` (memo worlds are functions, not permutations) | `prove_eq_honestComp` (`Prover/EndChild.lean:118`), `runProof_prove` (`Protocol/Compile/Prover.lean:677`, any `H`, any `F`), `Natural.prove_natural` and `leanVmVerifier_natural` (`Privacy/Natural.lean:147,234`) | ~150 |
| N.1.8: calls 1 to 3 public, call 4 holds root 1 | unfold the prefix of `honestScript` (`Spec/Prover/Prove.lean:45`) and of `verifyExecution` (`Spec/Verifier/Lib.lean:113`) | ~150 |
| F5, window block: first grind, ground sample, nine samples of rate 0, then the opening at `decode` | `QueryBits.sample_eq` (`QueryBits.lean:54`), `Grind.findNonceM_eq` (`Grind.lean:359`), `Grind.retained_challenge` (`:385`); new `NoGrind` calculus on `VerifierProgram` modelled on `WidthsLE` (`Protocol/Rpm/Cost.lean:130`) | ~250 |
| F4 (`ι₀` vs pair block: lane 8) | concrete lane facts | ~50 |
| budgets `ProverBudget`, `VerifierBudget`, `KeepBudget` (`Privacy/Stopped.lean:306-316`) | new prover-cost calculus charging a commit by its own height (`2^ht·blocks + 2^ht - 1` calls), modelled on `VerifierProgram.Costs` (`Protocol/Compile/Cost.lean:75`); verifier from `isWeightBound_verifier` (`Protocol/Rpm/Cost.lean:441`) via a simulateQ-to-`Querier.AtMost` lemma | ~550 |

`isWeightBound_romHonest` (`Rpm/Cost.lean:720`) is too crude (about `2^74.6` calls per attempt). `fastCharge_le` (`FastSelection.lean`) needs `T·M₁ + Q ≤ 2^58`, so `M₁ ≈ 2^31.3` (`fast_transitions`).

The duplex discipline `DuplexVm` (`Protocol/Rpm/Duplex.lean:53`) is the OracleComp form of the same chaining; `SQ` makes it structural, so it is not needed.

## 2. Stages

Each stage ends with theorems and no `sorry`; an obligation not proved becomes an explicit hypothesis or a named `Prop`.

### S1 `Privacy/Native/FsTree.lean` (imports `Spec.Prover.Run`)

```lean
inductive FsTree | done | absorb (x : E) (k : FsTree) | sample (k : E → FsTree)
  | grind (bits : ℕ) (k : FsTree) | commit (ht w row : ℕ) (word : Word) (k : FsTree)
  | query (i : ℕ) (ps : List ℕ) (k : FsTree)
def FsTree.zip : VerifierProgram α → Option (Script β) → List (Word × ℕ × ℕ) → FsTree
def FsTree.run (F) (fuel) : FsTree → Sponge → List (Tree × ℕ) → m (Option Bytes)
theorem runFrom_eq_zip : runFrom F fuel P S sp cs = (FsTree.zip P S (words cs)).run F fuel sp cs
def FsTree.feed : FsTree → (ℕ → E) → List Move            -- I-A
```

### S2 `Privacy/Native/Labelled.lean` (imports `Querier`, `Lazy`, `Independent`, `Stopped`)

Generic coupling, no Spec. See section 5 for what was actually built.

### S3 `Privacy/Native/Structured.lean` (imports S2)

```lean
inductive SQ (β) | done (b) | hash (m : Bytes) (k : Digest256 → SQ β)
  | duplex (rate : Fin 16 → UInt64) (advance : Bool) (k : KeccakState → SQ β)
def SQ.toL : SQ β → KeccakState → LQuerier Label KeccakState β
def Cap (rec) : Prop; def Dig (rec) : Prop; def Sep; def Leaf0
theorem unique_chains (h : Cap rec) : input ℓ = input ℓ' → str ℓ = str ℓ'            -- N.3.4
theorem fresh_of_good (hr : RootChain q) : Cap ∧ Dig ∧ Sep ∧ Leaf0 → programmed calls fresh -- N.3.5
```

### S4 `Privacy/Native/SpecAttempt.lean` (imports S1, S3, `Spec.Prover.Prove`, `Privacy.Oracle`)

```lean
def honestSQ (g) (w) (r) : SQ (Option Proof)
theorem candidateQ_eq : g.candidateQ w r = (honestSQ g w r).toL.forget
theorem rootChain (hs : g.FixedShape) : RootChain (honestSQ g w r)                     -- N.1.8
theorem windows (hs) : WindowBlock (honestSQ g w r)                                    -- N.1.8, F5
theorem verify_of_prove (F : KeccakState → KeccakState) :
  prove F … = some p → leanVmVerifier F … p = true                                     -- I-C
```

### S5 `Privacy/Native/Budget.lean`

```lean
theorem g_proverBudget (hs) : g.ProverBudget M₁
theorem g_verifierBudget (hs) : g.VerifierBudget nv                                    -- N.1.9
```

### S6 `Privacy/Native/Collisions.lean`

Generic birthday bounds for fed fresh outputs: `Pr[∃ i < j, f yᵢ = f yⱼ] ≤ n² 2^-b` for `f` with uniform `b`-bit image, and the forced-density version (density `≤ 2^17 a^-6`). Then `cap_bound`, `dig_bound`, `sep_bound`, `marks_bound`, `cross_bound` (N.3.10). `Ex` from `fast_grind`, `low_grind`.

### S7 `Privacy/Native/Tape.lean` (imports S4, `Privacy.Duplex`)

```lean
def IND (g) (w) (P : Label → Bool) : …   -- tapes indexed (attempt, label); window block = Duplex.real nonceLimit
theorem IND_law : … = step Mixed.positions (fun i ↦ …)  -- N.3.6 via Duplex.real_eq_ideal (Duplex.lean:377),
                                                        --   QueryBits.disintegrate (QueryBits.lean:127)
theorem forcing : mass (Y ∧ allIn I) = r * massF Y      -- N.3.9, product change of measure on the window tape
def fastK g N w : Positions → Law (Option (N.Tape × N.Alg)); def lowK; def passMass; def passTape
```

### S8 `Privacy/Native/Hiding.lean` (hardest)

```lean
theorem trie_coupling : tv (W1 …) (trieWorld …) ≤ Pr[¬Cap] + Q·M/2^512 + Q·M/2^1344   -- N.4.2
theorem replace_hidden (hG : N.Guessing εG) (hU : N.Unused) :
  tv (intermediate g w a) (step (joint (passTape g N) (lowK g N w)) fun z ↦ N.complete a (some z)) ≤ ε_rep
                                                                                        -- N.4.4
```

### S9 `Privacy/Native/Fast.lean`

N.5.1 as `fastNativePremise`, then `fast_reference`.

### S10 `Privacy/Native/LowOne.lean`

N.6.1, N.3.8, N.6.5 (`extraPass ≤ LowSelection.extra`, `Relax.lean:149`).

### S11 `Privacy/Native/LowTwo.lean`

N.6.2 (or its named hypothesis), N.6.3, N.6.4 (`AttemptMoments`, `Attempts.lean:101`).

### S12 `Privacy/Native/Reference.lean`

`low_reference`, then `reference_reduction` gives `WitnessIndistinguishable`.

## 3. Decisions

- **Finite types.** `Tape := {l : List E // l.length ≤ nτ}` (pattern of `Querier.Transcript`, `Querier.lean:168`, with its `Fintype`). `Alg` is the algebra layer's. `Option Proof` never indexes a `Law`: attempts return `kept` seeds or `(Tape × Alg)`; the observer reads the proof with `Querier.replay` (`Querier.lean:279`) from the seed and the record.
- **IND caps grinds** at `nonceLimit`, like `Duplex.real`; real and tape worlds then agree on exhaustion, and `Ex` is part of `none`. `fastK`, `lowK` carry the exhaustion mass, which is child-independent (`Grind.geometric`); a 30-line lemma lifts algebra bounds stated given no exhaustion.
- **Tapes are indexed by label**, not by call count. The window block (grind candidates and nine draws) is a separate factor matching `Duplex.real_eq_ideal`, wherever the first grind is. No fixed-position lemma.
- **Forcing.** Exact in IND. In W1 (N.6.3 step 1, N.6.5): first program only the ten window labels (`tv_prog_le_bad` with `P` the window labels, bad = `¬Fresh10`), then force.
- **W1 uses lazy completion for the observer** (`Querier.lazy_bind`, `Lazy.lean:223`), not `memo.indep`, since the low route needs two-sided relative error. `Stopped`'s additive bound suffices only for the fast route.
- **`strict`** is definable: `kept … ∧ S1 to S3 (Querier.transcript π (candidateQ r))` (`Querier.lean:194`).
- **Transfer theorem not used.** `Common.keccak256_transfer2` (`Proofs/common/Common/Keccak.lean:493`, `simulator2` in `SimDefs.lean`) fixes the order honest(H) → adversary → honest(H, F); ours puts F calls first (inverse hits on honest F outputs), and lives in VCVio `ENNReal`. Borrow its chain tracking (`chainOf`, `pathsOf`), not its theorem.

## 4. Risks and fallbacks

1. **Hiding (S8).** Observer chain tracking, en-route and inverse hits, predictable leaf prefixes (lanes 47 to 60) force the trie on strings. Fallback A: named hypothesis `LowHiding : tv m_a (step (joint tape K) complete) ≤ 2^-170` and the fast analogue. Fallback B: forward-only observers first, then the inverse case by a separate `Q·M/2^1344` lemma.
2. **N.6.2 (S11).** Fallback: named hypothesis `ReusedWindow g N X` with `X/p ≤ 2^-147`.
3. **Spec structure facts (S4, S5).** Kernel cost of unfolding `verifyExecution`. Fallback: `SpecShape g` hypotheses (call 4 holds root 1, `WindowBlock`, `ProverBudget g 2^32`) discharged later by compositional calculi; never `decide` over the whole program.

Estimated total 5 to 6k lines; S1 to S7 and S9 routine, S8 and S11 carry the risk.

## 5. S2 as built

Module `LeanVM.Privacy.Native.Labelled` (`Privacy/Native/Labelled.lean`, imports `LeanVM.Privacy.Stopped`), built without `--dev` on h3; axioms `propext`, `Classical.choice`, `Quot.sound` only. Namespace is `LeanVM.Privacy` (beside `Querier`), not `LeanVM.Privacy.Native`.

```lean
inductive LQuerier (L α β : Type u) | done (b) | forward (ℓ : L) (x : α) (next) | inverse (y : α) (next)
instance : Monad (LQuerier L α); instance : LawfulMonad (LQuerier L α)
def LQuerier.forget : LQuerier L α β → Querier α β
theorem LQuerier.forget_bind : (q >>= k).forget = q.forget >>= fun b ↦ (k b).forget

-- independent replies, record kept (pairs, latest first), continuation gets value and record
def Querier.withRecord : Querier α β → List (α × α) → (β → List (α × α) → Law Z) → Law Z
theorem Querier.withRecord_fixed : q.withRecord σ (fun b _ ↦ fixed b) = q.indep

-- programmed world; determined queries answered from the record as `memoAt` does
def LQuerier.world (prog : Bool) (P : L → Bool) :
    LQuerier L α β → List (α × α) → Bool → (β → List (α × α) → Bool → Law Z) → Law Z
theorem LQuerier.world_flag : q.world prog P σ true (fun _ _ b ↦ fixed b) = fixed true
theorem LQuerier.tv_world_le_bad (P) (q) (σ) (bad) (k : β → List (α × α) → Bool → Law Z) :
    tv (q.world false P σ bad k) (q.world true P σ bad k) ≤
      (q.world true P σ bad (fun _ _ b ↦ fixed b)).mass true                 -- N.2.5, N.3.2
theorem LQuerier.flag_world_false : (q.world false P σ bad fixedFlag).mass true =
      (q.world true P σ bad fixedFlag).mass true
theorem LQuerier.world_false (P) (q) (σ) (bad) (k : β → List (α × α) → Law Z) :
    q.world false P σ bad (fun b σ' _ ↦ k b σ') = (q.forget.memoAt σ).withRecord σ k
theorem LQuerier.world_false_fixed : q.world false P [] bad (fun b _ _ ↦ fixed b) = q.forget.memo.indep

def Querier.Distinct (σ : List (α × α)) : Prop := (σ.map Prod.fst).Nodup ∧ (σ.map Prod.snd).Nodup
theorem Querier.distinct_cons, Querier.distinct_nil
def Querier.completeW1 (k : β → Querier α γ) (b : β) (σ) : Law (γ × Bool)
  -- lazy completion of σ tagged `true` if Distinct σ, else lazy from [] tagged `false`
def Querier.W1 (q : Querier α β) (k : β → Querier α γ) : Law (γ × Bool) :=
  q.memo.withRecord [] (completeW1 k)                                          -- N.2.3
theorem Querier.W1_inj_le_perm (q) (k) (c : γ) :
    (W1 q k).mass (c, true) ≤ ((q >>= k).lazy []).mass c                      -- N.2.4 lower
theorem Querier.perm_le_W1 (hq : q.AtMost n) (hN : n ≤ Fintype.card α) (k) (c : γ) :
    ((q >>= k).lazy []).mass c ≤
      (∏ i ∈ Finset.range n, (1 - (i : ℝ) / Fintype.card α)⁻¹) * (W1 q k).mass (c, true)  -- N.2.4 upper
```

Changes to the design that S3, S7, S8 must know:

- **No explicit tape in S2.** The programmed world (`world true`) answers a determined programmed forward query with a fresh uniform state, not recorded; fresh queries are answered and recorded identically in both worlds. There is no `feedProg` over label-indexed tapes and no `memo_indep_eq_prog`; their roles are `world_false`, `world_false_fixed`, `tv_world_le_bad`. Writing IND as iid tapes indexed by programmed labels (needed for the window block and `Duplex.real_eq_ideal`) is S7's lemma, under the hypothesis that each programmed label occurs at most once on every branch (S3 must supply that for `main j k`, with the attempt index in the label).
- **Continuation style.** Worlds take a continuation receiving the value, the final record and the flag. The observer is plugged as a continuation, e.g. `fun b σ _ ↦ Querier.completeW1 k b σ`, so the observer acts on the final table (lazily completed) in both W1 and IND.
- **Chaining perm → W1 → IND.** For `lq` with `lq.forget = q`: `W1 q k = lq.world false P [] false (fun b σ _ ↦ completeW1 k b σ)` by `world_false` (both are `(q.memoAt []).withRecord [] (completeW1 k)`). Then `tv_world_le_bad` moves to `world true P`.
- **Multiplicative comparison is pointwise on outcomes tagged `true`** (record a partial injection). For the low route, events of the joint view `γ` are sums of these masses. The paper's `Inj` event is the tag.
- **Bad probability** may be computed in either world (`flag_world_false`).
- Inverse queries carry no label and are never programmed.

## 5b. S5 as built

Module `LeanVM.Privacy.Native.Budget` (`Privacy/Native/Budget.lean`, imports `Native.FsTree`, `Stopped`, `FastSelection`, `Protocol.Verifier.Cost`, `Protocol.Compile.Prog`, `Protocol.WithHashBridge`, `Protocol.OpenWithHash`, `Common.FieldLaws`), built without `--dev` on h3; axioms `propext`, `Classical.choice`, `Quot.sound` only. Counts are `Querier.AtMost` (every query of a branch, repeats included), not distinct inputs.

```lean
def hashCalls (n) := n / rate + 1;  def leafCalls ht word;  def commitCalls ht word := leafCalls + (2^ht - 1) + 2
noncomputable def FsTree.cost (fuel) : FsTree → ℕ   -- absorb 1, sample 1 + sup over E (Fintype E), grind 2·fuel + 2,
                                                    -- commit commitCalls (exact, from the node's word), query 0
theorem FsTree.run_atMost (fuel t) : ∀ sp cs, (t.run Querier.ask fuel sp cs).AtMost (t.cost fuel)
def seedCalls (bytecode) := hashCalls (versionTag ++ bytes).length + 1;  seedCalls_of_logSize : logSize = 24 → = 15790323
theorem prove_atMost (hW) (hρ) (hM : (honestTree prog input W ρ).cost fuel ≤ M) : (prove ask …).AtMost (seedCalls … + M)
def Wrapper.TreeCost g M := ∀ w r W, witness? … = some W → (honestTree g.program s.input W 4).cost nonceLimit ≤ M
theorem Wrapper.proverBudget_of_treeCost : g.TreeCost M → g.ProverBudget (seedCalls (bytecodeWords g.program) + M)
def WidthsAfter W p := ∀ h ht w r k, p.after h = some (.commit ht w r k) → w ≤ W
theorem runWithHash_atMost : p.Costs height n Q → WidthsAfter 192 p → roots ok → pending ≤ 4 → AtMost (3 (n + pending))
def LeanVmCommitWidths : Prop := ∀ bc pd, WidthsAfter 192 (leanVmVerifierProgram bc pd)     -- NAMED HYPOTHESIS
theorem Wrapper.verifierBudget_of_widths : LeanVmCommitWidths → g.VerifierBudget (seedCalls … + 3 * leanVmCost)
theorem Wrapper.verifierBudget_of_logSize : LeanVmCommitWidths → g.program.logSize = 24 → g.VerifierBudget (2^24)
theorem Wrapper.fast_transitions_le (hk hp hv) (hsum : 2^26 (np+nv+k) + 2^32 ≤ 2^58) (hq : nq ≤ 2^32) (a : Observer nq) :
  (g.publishQ keepQ w true draws >>= fun p ↦ (a p).toQuerier).AtMost (2^26 (np+nv+k) + nq) ∧ fastCharge (…) ≤ fastNative
theorem Wrapper.tv_attempt_observe_memo_le (… same …) : tv (…attempt, observer…) (…).memo.indep ≤ (1/2)^1535
theorem Wrapper.fast_transitions_of_treeCost : TreeCost form of fast_transitions_le (np := seedCalls + M)
```

Open: `Wrapper.TreeCost g M` (no calculus from `FixedShape` yet) and `LeanVmCommitWidths` (true by `RpmVcv.widthsLE_leanVmProgram`, `Protocol/Rpm/Cost.lean`, whose cone does not build in the private root: CompPoly's `ExtDTreeMap` needs `autoImplicit`; discharge = move the "widths of the commitments" section of `Rpm/Cost.lean` to a light module over `EndToEnd.Sound.Moves`, plus a 10-line `WidthsLE W p → WidthsAfter W p`). Grinds are charged two calls per candidate (absorb may permute when four scalars wait), so a grind is `2^26 + 2` at `nonceLimit`, not the paper's `2^25`; the estimate of the honest tree is still about `2^31.4`, inside `2^32 - 64 − seed − nv − k`. `Wrapper.publishQ` is made locally irreducible where the fast cap is a literal (else `List.ofFn` over `2^26` coins is evaluated).

## 5c. S3 as built

Modules `LeanVM.Privacy.Native.Structured` (SQ, labels, interpretation, faithfulness, keys), `Native.Chains` (records, `Cap`, `Dig`, N.3.4, the walk `Reach`, fits by construction) and `Native.Fresh` (good events, N.3.5), namespace `LeanVM.Privacy`. Built without `--dev` on h3; axioms `propext`, `Classical.choice`, `Quot.sound` only.

```lean
abbrev Block := Fin 17 → UInt64;  abbrev Rate := Fin 16 → UInt64
def absorbLanes (y) (b : Block) : KeccakState        -- ι(s·b) with y the output at s
def duplexIn (r : Rate) (y) : KeccakState            -- r over lanes 0..15, lanes 16..24 of y
def duplexBlock (r) (y) : Block                      -- duplexIn ⊕ y on lanes 0..16 (lane 16 = 0)
def blocks (m : List UInt8) : List Block             -- padded blocks, as absorbWith reads them
inductive SQ (β) | done (b) | hash (m : List UInt8) (k : Digest256 → SQ β)
  | duplex (r : Rate) (advance : KeccakState → Bool) (k : KeccakState → SQ β)   -- Monad, LawfulMonad
inductive Label | blk (m : List UInt8) (j : ℕ) | main (att cand : ℕ) (s : List Block)
def Label.str : Label → List Block          -- latest block first; blk m j ↦ ((blocks m).take j).reverse
def Label.programmed : Label → Bool         -- main with 4 ≤ s.length
def Label.key : Label → Option (ℕ × ℕ × ℕ)  -- main a c s ↦ (a, s.length, c)
def hashQ (m) : LQuerier Label KeccakState Digest256
def SQ.toL (a : ℕ) (q : SQ β) : LQuerier Label KeccakState β     -- := q.toLAt a zeroState [] 0
def SQ.interp [Monad m] (π) : SQ β → KeccakState → m β            -- keccak256With π, π (duplexIn r y)
theorem forget_hashQ (m) : (hashQ m).forget = keccak256With Querier.ask m
theorem SQ.forget_toL (a q) : (q.toL a).forget = q.interp Querier.ask zeroState
theorem duplexInput_eq (sp : Sponge) : duplexInput sp = duplexIn (spongeRate sp.pending) sp.state
theorem duplex_ask (sp) : Compile.duplex Querier.ask sp = .forward (duplexIn …) fun z ↦ .done ⟨z, [], sp.ground⟩
theorem seedInput_eq : seedInput iv pi = duplexIn (seedRate iv pi) zeroState
def SQ.Cands : SQ β → List Rate → Prop      -- a duplex rate differs from the failed candidates' since the last advance
def LQuerier.KeysOnce (key) : LQuerier L α β → (κ → Prop) → Prop;  def LQuerier.KeysIn
theorem SQ.keysOnce_toL (a q U) (hU : ∀ k, U k → k.1 ≠ a) : (q.toL a).KeysOnce Label.key U
theorem SQ.keysIn_toL : (q.toL a).KeysIn Label.key (·.1 = a);  theorem LQuerier.KeysOnce.bind

-- Chains
def look σ x; def outAt σ : List Block → KeccakState; def inAt σ; def Done σ; def Eval σ s := Done σ s.tail
def Fits σ s x := s ≠ [] ∧ Eval σ s ∧ x = inAt σ s
def Cap σ := ∀ p ∈ σ, capOf p.2 ≠ 0 ∧ ∀ q ∈ σ, p.1 ≠ q.1 → capOf p.2 ≠ capOf q.2
def Dig σ := ∀ p ∈ σ, ∀ q ∈ σ, p.1 ≠ q.1 → digestOf p.2 ≠ digestOf q.2
theorem unique_chains (hc : Cap σ) : s ≠ [] → s' ≠ [] → Eval σ s → Eval σ s' → inAt σ s = inAt σ s' → s = s'
inductive LQuerier.Reach : LQuerier L α β → List (L × α × α) → L → α → List (L × α × α) → Prop
  -- walk as `world false`: determined forward queries from `pairsOf ρ`, others any reply, recorded with label
inductive LQuerier.Ends; theorem Reach.bind_cases; def Chained ρ := ∀ e ∈ ρ, Fits (pairsOf ρ) e.1.str e.2.1
def LQuerier.Structured q := ∀ ρ₀ ℓ x ρ, q.Reach ρ₀ ℓ x ρ → Fits (pairsOf ρ) ℓ.str x
theorem SQ.toL_fits : (q.toL a).Structured;  theorem SQ.toL_chained (hρ₀ : Chained ρ₀) : Reach … → Chained ρ

-- Fresh
def DigestPath σ left : List (List Block) → Digest256 → Prop   -- top first
theorem digestPath_unique (Cap) (Dig) : same top, same length → equal
def Sep seed ρ := ∀ e ∈ ρ, ∀ m j, e.1 = .blk m j → 4 ≤ j → (blocks m).head? ≠ some seed
def Leaf0 leaf (A : Set ℕ); def RootChain left rootOf d leaf σ a s; def RootChains …; def OwnFresh ρ a s
theorem fresh_of_good (hρ : Chained ρ) (hx : Fits (pairsOf ρ) s x) (h4 : 4 ≤ s.length)
  (hseed : s.getLast? = some seed) (hown : OwnFresh ρ a s) (Cap) (Dig) (Sep seed ρ) (Leaf0 leaf A)
  (hroot : RootChains left rootOf d leaf A ρ a s) : x ∉ (pairsOf ρ).map Prod.fst
theorem SQ.toL_fresh (hq : q.Cands []) (hρ₀ : Chained ρ₀) (h0 : no `main a` entry in ρ₀)
  (h : (q.toL a).Reach ρ₀ ℓ x ρ) (hP : ℓ.programmed) (hseed : ℓ.str.getLast? = some seed)
  (Cap) (Dig) (Sep) (Leaf0) (RootChains … ρ a ℓ.str) : x ∉ (pairsOf ρ).map Prod.fst
```

Changes to the design that later stages must know:

- **`advance : KeccakState → Bool`**, not `Bool`: whether a grind candidate moves the sponge is decided by its own output (`powOk`). Ordinary duplex steps use `fun _ ↦ true`.
- **Labels carry the block string.** `main att cand s`: the main position is `s.length` (the seed has position 1), so programmed means `4 ≤ s.length`. Tapes are indexed by `Label.key` = `(att, pos, cand)`, which occurs once per branch (`keysOnce_toL`; for a sequence of attempts with distinct indices `keysIn_toL` + `KeysOnce.bind`).
- **`Dig` is label-free** (distinct inputs have distinct digests), the strict (S1) form; its bounds are the paper's (`M²/2^257`, N.3.10). `Cap`, `Dig` are predicates of the unlabelled record `pairsOf ρ`.
- **`Sep` is first-block separation from a seed block** (N.3.3 `Sep` with F3, F4): no recorded hash block at position ≥ 4 belongs to a message whose first block is `seed`. S4 must show: every attempt's main string starts with `seed := duplexBlock (seedRate iv pi) zeroState` (`hseed`), and the messages of ≥ 4 blocks are the IV's and the first-tree leaves', so the paper's `Sep` (`pre(IV) ≠ c_TAG`, `pre(IV) ≠ (0,0,0,row[0])`) implies this one.
- **Root chain** is `RootChain left rootOf d leaf σ a s`: the input of call 4 (`s.drop (s.length - 4)`) gives through `rootOf` the top of a `DigestPath` of `d` evaluated strings (leftmost Merkle path, `left` reads a pair message's left digest from its string) ending at `leaf a` (string of the leaf at position 0). S4 proves `RootChains` at every reached record (needs `littleEndianLane`/`digestBytes` round trips for `left`, `rootOf`). `Leaf0` is on these leaf strings; S6 needs padding to separate distinct leaf images of one length (or bounds equal strings directly).
- **Freshness is stated on the walk `Reach`**, which is `world false`'s traversal with a labelled record. S7 must bridge: the first flagged query of `world true P` (P := `Label.programmed`) is a `Reach` configuration with `P ℓ` and `x ∈ dom`, so `toL_fresh` bounds the flag by the probability that a good event fails on the record then, hence (the good events are monotone under adding new pairs) on the final labelled record. A labelled copy of `world` (recording `(ℓ, x, y)`) projecting to `world` by `pairsOf` is the likely route.
- **S4 grind caveat.** `absorbNonce` absorbs then duplexes; if four scalars wait, `absorb` first permutes, and `searchM` repeats that flush from the same sponge for every candidate. An `SQ` cannot restart from the parent after advancing, so S4 must show no flush happens at a grind (one waiting scalar, N.1.8) or emit the flush once before the candidates; `SQ.Cands []` (nonces differ) is also S4's.
- `Reach` does not follow inverse queries (structured queriers have none).

## 5d. S4 as built (stopped at the design stage)

No Lean module was written: `LeanVM/Privacy/Native/SpecAttempt.lean` does not exist. The pass read the Spec prover (`Prover/Run.lean`, `Prove.lean`, `Script.lean`), the sponge (`Verifier/Transcript.lean`), the prefix of `verifyExecution` (`Verifier/Lib.lean`, `commitStack` in `Verifier/Whir.lean`) and S1/S3, and settled the design below. Build note: run `lake-build.py` from the private root `/data/zkr-0c8e-b` (its own `lakefile.toml`), not from `formal/Proofs/lean_vm` (no Mathlib build there; a stray `formal/Proofs/lean_vm/.lake/config` may be left from one aborted attempt, harmless).

### Finding: `candidateQ = (honestSQ …).toL.forget` is false as an equality

Two kinds of repeated identical queries occur in `candidateQ`, and an `SQ` cannot ask either:

1. **The successful candidate is asked twice.** `FsTree.run`/`runFrom` at `.grind` calls `findNonceM` (whose `searchM` asks every candidate's `absorbNonce`, the successful one included) and then `absorbNonce F sp n` again for the nonce found. So the winner's duplex input is queried twice. This is in addition to S3's caveat.
2. **The flush.** If four scalars wait, each candidate's `absorbNonce` first permutes them (`absorb`), from the same sponge, so the flush input is asked once per candidate and once more at the re-call.

Encoding the re-call as a separate `SQ.duplex` step does not work: it breaks `Cands`, it is a programmed label whose input is already in the record, and `world true` would answer it differently from the candidate.

### Decision (grind flush and re-call): equivalence after memoization

Replace the equality by **memo-equivalence**:

```lean
def Querier.MemoEq (q q' : Querier α β) : Prop :=
  ∀ {γ} (k : β → Querier α γ) (σ : List (α × α)), (q >>= k).memoAt σ = (q' >>= k).memoAt σ
theorem candidateQ_memoEq : Querier.MemoEq (g.candidateQ w r) ((honestSQ g w r).toL att).forget
```

That is what every consumer needs: `lazy_memo` gives the same lazy law, and `memo.indep` is the same. `world_false` is `(lq.forget.memoAt σ).withRecord`, and `tv_attempt_observe_memo` applies with `k` the verifier, the tests and the observer. The SQ does the flush once, as an advancing duplex step before the candidates, only when `fuel > 0`. The candidates use rate `spongeRate (p ++ [(nonceOf i, 4)])` with `p = []` after a flush, `advance := powOk bits (lane z 3)`, and the winner continues from its output, so there is no re-call. This is the reading in N.1 and `light.md`.

Generic lemmas needed (in `Stopped`'s namespace, about 120 lines):

- `MemoEqOn P q q'`, the same relation restricted to records `σ` with `P σ`.
- `Known σ x y := (σ.find? (·.1 = x)).map Prod.snd = some y`, which is monotone under `memoAt`'s new pairs.
- `known_skip : Known σ x y → (forward x f >>= k).memoAt σ = (f y >>= k).memoAt σ`.
- Forward congruence: `(∀ y, MemoEqOn (P ∧ Known · x y) (f y) (g y)) → MemoEqOn P (forward x f) (forward x g)`, with `P` monotone.
- `memoAt_bind_congr : (∀ b σ, (h b).memoAt σ = (h' b).memoAt σ) → (q >>= h).memoAt σ = (q >>= h').memoAt σ`, and bind congruence from it.

### `toSQ` design (CPS, so that `interp` needs no bind lemma)

- `FsTree.toSQ fuel : FsTree → List (E × Nat) → Option E → List (Tree × Nat) → (Option Bytes → Option Bytes) → SQ (Option Bytes)`. The arguments are the pending scalars, the ground challenge, the committed trees and the function applied at `done`.
- Helpers:
  - `absorbK x tag pend K`: a duplex with rate `spongeRate pend`, `advance := fun _ ↦ true`, when `pend.length = 4`.
  - `hashesK msg xs K`: in CPS, with `(hashesK msg xs K).interp π y = xs.mapM (keccak256With π ∘ msg) >>= fun ds ↦ (K ds).interp π y`.
  - `levelsK` and `treeK`: they mirror `buildTreeM` through `Array.mapM_eq_mapM_toList` and `Array.toList_range`.
  - `grindK`: the candidates, as above.
- Main induction: `∀ t sp cs f, MemoEq ((toSQ fuel t sp.pending sp.ground cs f).interp ask sp.state) (f <$> t.run ask fuel sp cs)`. Every case is exact except the grind, which induces on the count with `MemoEqOn (Known x0 z0)`.
- `honestSQ g w r : SQ (Option Proof)`:
  - `done none` when `witness? = none`;
  - otherwise `hash (versionTag ++ bytecode bytes) fun iv ↦ duplex (seedRate iv pi) (fun _ ↦ true) fun z ↦ toSQ nonceLimit (honestTree … W 4) [] none [] id`.
  - It is closed by `prove_eq_honestTree`, `seedInput_eq` and `forget_toL`.
- The attempt index is not a parameter of the SQ, which is label-free: it is `toL att`.

### Remaining, with the next step for each

- **Task 1:** write the generic lemmas above, then `toSQ` and `candidateQ_memoEq`. The module is about 450 lines.
- **`Cands []`:** carry `pend.length ≤ 4`. Candidates differ in the nonce lane `4·|p|`, which needs `(K.ofBits n).lane` injective for `n < 2^64`. Ordinary steps are reached only with `rs = []`.
- **Seed start:** every `main` label's string ends with `duplexBlock (seedRate iv pi) zeroState`, where `iv` is the record's digest of the IV hash. `seed` is therefore per record, so `Sep` must be stated at that `iv`.
- **`RootChains`:**
  1. Tree shape: `honestTree = absorb^8 (done ∨ commit ht row word k)`. This holds because `readScalars (2 + tables.length)` then `require`/`liftOption`/`commitStack` are each `fail` or `ret`. The 8 absorbs come from the program alone, whatever the script.
  2. Call 2 is the 5th absorb, call 3 is root half `x0`, and call 4 is the first duplex from pending `[x0, x1]`. Define `SQ.Heads P` (every duplex up to the first advancing one has a rate satisfying `P`) and show that its rate is `spongeRate ([x0, x1] ++ e)`. Then `rootOf x := #v[lane x 0, lane x 1, lane x 4, lane x 5]`, which needs `(K.ofLane d).lane = d`.
  3. Prove a walk lemma for `hashesK`/`treeK`: the record holds the leftmost path, with `left c` given by lanes 0 to 3 of `c`'s block (a round trip through `littleEndianLane`/`digestBytes`).
  4. Prove `Reach.grows`, and that `RootChain` is monotone under `Grows`.
  5. `leaf att` is the string of `(word 0).flatMap K.toBytes` of the first committed word.
- **Window block (N.1.8, F5) and I-C (`verify_of_prove` at every function):** not started. The next step for I-C is to check whether `prove_eq_honestComp` (`Prover/EndChild.lean`) and `runProof_prove` build in the private root. If they do not, state I-C as a named `Prop`.

## 5d. S5b as built (partial)

Built without `--dev` on h3 (`LeanVM.Protocol.Rpm.Widths`, `LeanVM.Privacy.Native.Profile`); axioms `propext`, `Classical.choice`, `Quot.sound` only.

- `Protocol/Rpm/Widths.lean` (new, imports `EndToEnd.Sound.Moves`, `Compile.Prog`, privately `Verifier.Phases`): the "widths of the commitments" section moved out of `Rpm/Cost.lean` unchanged in statement (`WidthsLE`, `ladder_folds`, `maxWidth`, `widthsLE_*`, `widthsLE_leanVmProgram`), plus `WidthsLE.commit_after : WidthsLE W p → ∀ h ht w r k, p.after h = some (.commit ht w r k) → w ≤ W`. `Rpm/Cost.lean` now `public import`s it (section deleted, docstring 128 → 192). Cost.lean's cone does not build in the private root: check it in the main root.
- `Privacy/Native/Profile.lean`: `theorem leanVmCommitWidths : LeanVmCommitWidths`; `theorem Wrapper.verifierBudget (g) (h : g.program.logSize = 24) : g.VerifierBudget (2 ^ 24)`.

Remaining: `Wrapper.TreeCost g M₁` (named Prop in `Budget.lean`), hence `Wrapper.fast_transitions`. Planned route (not started in Lean), which needs no `FixedShape` beyond `logSize = 24`:
1. `Script.RowsLE W` (every committed word's rows ≤ `W` words, every branch) with `bind`, `alongside` of a commit-free program (`Moves g False …`), `follow`, `sumcheckBy`, `levelsA` (tail folds ≤ 4), `openingFast`, `honestScript` at `W = 64` (stack rows 64, level rows `3·2^4 = 48`).
2. `HeavyCosts fuel W P n Q` on `VerifierProgram` (grind `2 fuel + 2`, commit `commitBound W ht := 2^ht · hashCalls (8W) + 2^ht + 1`, other nodes free; `seq`, `of_moves` at `g := fun _ ↦ False`), instances for `commitStack`, `whirLevels` (mirroring `costs_whirLevels`), `verifyExecution`, with `ladderHeavy fuel W μ R ≤ heavyBound` by one `decide +kernel` over the 60 admissible pairs.
3. `FsTree.cost_zip_le : P.Costs h n Q → HeavyCosts fuel W P m Q' → OptRowsLE W S → (zip P S ws).cost fuel ≤ n + m` (induction on `P`), light part from `costs_verifyExecution` via `verifyExecution_claims` (`leanVmCost ≤ 51075`).
Expected `M₁ = leanVmCost + 5·(2^29 − 2^23) + 6 + 6·(2^26 + 2) ≤ 3045115797 ≈ 2^31.50`; then `2^26 (15790323 + M₁ + 2^24 + k) + 2^32 ≤ 2^58` for `k ≤ 2^30` (slack ≈ 2^27). Exact leaf widths (48 not 64 for levels) would save about `2^28`.
