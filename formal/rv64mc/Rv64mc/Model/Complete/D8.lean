module

public import Rv64mc.Model.Complete.Goals

/-!
# Completeness, step 8: the assembly

From the tracks' goals (`TrackGoals`), `walk`'s mirror returns wherever the statement's verifier
accepts: `AssemblyGoal`, which is `ModelComplete` (`Final/Complete.lean`) with `verify` unfolded.

* `stackedStep`: the stacked opening's claims, the ring-switched one, the column claims on the stack
  and the out-of-domain one, related both ways (`StackClaimComp`), so `StackedOpeningCompGoal` applies.
* `compWalkBody`: `walkBodyRust` returns wherever `verifyExecution` runs, from no root, each step's
  `Comp` composed with its `SimR` (`SimRoots.walkBody`'s pieces) and `Returns`.
* `returns_of_runProof`: the converse of `runProof_of_simRoots`: where `runProof` accepts the
  program followed by `return true`, the mirror followed by `finish` returns, from `Transcript::new`.
* `assembly`: `AssemblyGoal`.
-/

namespace Rv64mc.Model

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier

public section

/-- The stacked opening's claims as the walk assembles them, related both ways. -/
theorem stackedStep (hG : TrackGoals) (l : LayoutRust) (L : Layout) (hl : l.Rel L) (hb : LayoutBuilt l)
    (h16 : 16 ≤ l.stackLog) (h30 : l.stackLog ≤ 30) (r : ℕ) (h1 : 1 ≤ r) (h4 : r ≤ 4) (d : Digest)
    (cs : List ColumnClaim) (hcs : ∀ c ∈ cs, ClaimSized l c) (q : PlacementRust)
    (hq : l.committed 4 = some q) (w : RingWeightRust) (f : List E → E) (rt : E)
    (hw : w.point.length = q.variableCount) (hag : ∀ x v, w.evaluate x = some v → v = f x)
    (oz : List E) (ov : E) (hoz : oz.length = l.stackLog) :
    CompRoots (StackRoots l.stackLog r d)
      (verifyStackedOpeningRust (digestBits d) l.stackLog r
        ((.placedRing q w, rt) :: cs.filterMap (onStackRust l) ++ [(.eq oz, ov)]))
      (verifyStackedOpening l.stackLog r
        (ringSwitchClaim L rt f :: cs.filterMap (·.onStack L) ++ [(fun x ↦ eqEval oz x, ov)])) := by
  obtain ⟨len, lm, rows, hrows, hbuilt⟩ := hb
  have hle := placements_le_stackLog hbuilt
  have hs : l.stackLog ≤ 64 := by omega
  refine hG.stackedOpening hG.commit _ _ d _ _ h16 h30 h1 h4 (.cons ?_ (List.rel_append ?_
    (.cons (hG.stackOod _ oz ov hoz) .nil)))
  · exact hG.stackRing _ hs L q (placement_of_committed hl hq).symm
      (hle _ (by unfold LayoutRust.committed at hq; rw [List.getD_eq_getElem?_getD] at hq
                 cases hx : l.placements[4]? with
                 | none => rw [hx] at hq; cases hq
                 | some o => rw [hx] at hq; cases hq; exact List.mem_of_getElem? hx) q rfl)
      w f hw hag rt
  · clear hw hag
    induction cs with
    | nil => exact .nil
    | cons c cs ih =>
      have ih := ih fun c hc ↦ hcs c (by simp [hc])
      have key : (onStackRust l c = none ∧ c.onStack L = none) ∨
          ∃ a b, onStackRust l c = some a ∧ c.onStack L = some b := by
        unfold onStackRust ColumnClaim.onStack
        rw [← hl.placements, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_map]
        cases h : l.placements[c.column]? with
        | none => left; simp
        | some o => cases o with
          | none => left; simp
          | some p => right; exact ⟨_, _, rfl, rfl⟩
      rcases key with ⟨h1, h2⟩ | ⟨a, b, h1, h2⟩
      · simp only [List.filterMap_cons, h1, h2]; exact ih
      · simp only [List.filterMap_cons, h1, h2]
        exact .cons (hG.stackEq l L hl hs hle c (hcs c (by simp)) a b h1 h2) ih

/- `NoCommit` of a statement program unfolds the program to its constructors, which is costly for
the elaborator (`Model/Walk.lean`). -/
attribute [local irreducible] NoCommit

/-- **`walk`'s body returns wherever `verifyExecution` runs**, from a transcript that has read no
root, on a prepared bytecode of the statement's words. -/
theorem compWalkBody (hG : TrackGoals) (words : List K) (bc : BytecodeRust)
    (hbc : BytecodeOk words bc) (hlen : words.length < 2 ^ 64) (d : Digest) :
    CompRoots (fun roots ↦ roots = []) (walkBodyRust bc (digestBits d))
      (verifyExecution computedBytecodeValue words d) := by
  unfold walkBodyRust verifyExecution
  refine CompRoots.bindR (Comp.announced words bc hbc hlen) (SimR.announced words bc hbc hlen)
    (NoCommit.readAnnouncedSizes _) ?_
  rintro ⟨l, rows, rate⟩ ⟨L, r⟩ hab
  have hbuilt : LayoutBuilt l := hab.layoutBuilt
  have hB := hbuilt.bounds
  have hrel : l.Rel L := hab.rel
  have hr : r = rate.toNat := hab.rate
  subst hr
  have h16 : 16 ≤ l.stackLog := hab.stack16
  have h30 : l.stackLog ≤ 30 := hab.stack30
  dsimp only
  rw [← hrel.stackLog, commitStack_eq ⟨hab.stack16, hab.stack30⟩ ⟨hab.rate1, hab.rate4⟩]
  refine CompRoots.commit_bind (hG.commit _ _) fun dd ↦ ?_
  refine CompRoots.bindR (Comp.readOodStack _) (SimR.readOod _) (NoCommit.readOod _) ?_
  rintro ⟨oz, ov⟩ ood ⟨rfl, hoz⟩
  refine CompRoots.bindR (hG.busComp words bc (l, rows, rate) (L, rate.toNat) hbc hlen hab)
    (SimR.and_returns (SimR.verifyBusBalance l L hrel words bc hbc hab.bytecode hB.logMemory
      hB.logBytecode hB.blocks hB.counts) (hG.busReturns l bc hbuilt))
    (NoCommit.verifyBusBalance _) ?_
  rintro bus bus' ⟨hbus, hbsz, ht, hf6, hf3⟩
  refine CompRoots.bindR (hG.tablePhaseComp l L hrel hbuilt bus bus' hbus ht hf6 hf3)
    (SimR.and_returns (Sim.tablePhase l L hrel hB bus bus' hbus) (hG.tableReturns l bus hbuilt))
    (NoCommit.tablePhase _ _) ?_
  rintro evs evs' ⟨hevs, hshape⟩
  subst hevs
  refine CompRoots.bindR (hG.publicInputComp l L hrel hbuilt d)
    (SimR.and_returns (Sim.publicInput l L hrel d) (hG.publicReturns l _ hbuilt))
    (NoCommit.publicInputPhase _ _) ?_
  rintro pcs pcs' ⟨hpcs, hpsz⟩
  subst hpcs
  refine CompRoots.bindR (hG.keccakPhaseComp l L hrel hbuilt evs hshape)
    (SimR.and_returns (SimR.keccakPhase l L hrel evs) (hG.keccakReturns l evs hbuilt hshape))
    (NoCommit.keccakPhase _ _) ?_
  rintro ⟨ko, k0, k1⟩ ko' ⟨hko, hksz, hring⟩
  simp only at hko hksz hring
  subst hko
  dsimp only [KeccakOpenings.toSpec]
  refine CompRoots.bindR (hG.ringSwitchComp _ _) (SimR.ringSwitch_agree _ _)
    (NoCommit.ringSwitch _ _) ?_
  rintro ⟨rt, rw⟩ ⟨rt', rw'⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  subst h1
  obtain ⟨-, -, -, -, q, hq⟩ := hbuilt.shape
  refine CompRoots.ofOption_bind hq ?_
  refine CompRoots.bind_pure (CompRoots.weaken (fun roots h ↦ stackRoots_of h) ?_) _
  have hclaims : bus.claims ++ tableClaimsRust evs ++ pcs ++
      ko.outputs.toList.map (fun pw ↦ (⟨4, pw.1, pw.2⟩ : ColumnClaim)) =
      bus'.claims ++ tableColumnClaims evs ++ pcs ++
        ko.outputs.toList.map (fun pw ↦ (⟨qkeccak, pw.1, pw.2⟩ : ColumnClaim)) := by
    rw [hbus.claims, tableClaimsRust, tableColumnClaims, globalColumnBasesRust_eq]
    rfl
  rw [← hclaims]
  refine stackedStep hG l L hrel hbuilt h16 h30 _ hab.rate1 hab.rate4 dd _ (fun c hc ↦ ?_) q hq
    rw rw' rt (by rw [h2]; exact hring q hq) h3 oz ov hoz
  simp only [List.mem_append] at hc
  rcases hc with ((hc | hc) | hc) | hc
  · exact hbsz c hc
  · exact hG.tableClaimsSized l hbuilt evs hshape c hc
  · exact hpsz c hc
  · exact hksz c hc

/-- **The converse of `runProof_of_simRoots`**: where `runProof` accepts `P` followed by
`return true`, a mirror complete for `P` (and simulating it) from no root, followed by `finish`,
returns from `Transcript::new`. -/
theorem returns_of_runProof {α β : Type} {m : TM α} {P : VerifierProgram β} {r : α → β → Prop}
    (hc : CompRoots (fun roots ↦ roots = []) m P) (hs : SimRoots (fun roots ↦ roots = []) m P r)
    (proof : Proof) (iv publicInput : Digest)
    (hl : ∀ phase ∈ proof.openings, ∀ o ∈ phase, o.leafIndex < 2 ^ 64)
    (h : (runProof (m := Id) keccakF1600 (P >>= fun _ ↦ VerifierProgram.ret true)
      (keccakF1600 (seedInput iv publicInput)) proof : Bool) = true) :
    ∃ a t', (do let a ← m; TM.finish; Pure.pure a : TM α).run
      (TState.new proof iv publicInput true) = some (a, t') := by
  have hi := TState.inv_new proof iv publicInput hl
  unfold runProof at h
  simp only [bind, pure] at h
  change (match runK (P >>= fun _ ↦ VerifierProgram.ret true)
      ⟨⟨keccakF1600 (seedInput iv publicInput), [], none⟩, proof.stream, proof.openings, []⟩ with
    | some (true, s) => s.stream.isEmpty && s.openings.isEmpty
    | _ => false) = true at h
  rw [← TState.toSpec_new proof iv publicInput true, runK_bind] at h
  cases hP : runK P (TState.new proof iv publicInput true).toSpec with
  | none => rw [hP] at h; cases h
  | some p =>
    obtain ⟨b, σ⟩ := p
    obtain ⟨a, t₁, hm⟩ := hc _ b σ hi rfl hP
    obtain ⟨hi₁, b', hb, -⟩ := hs _ a t₁ hi rfl hm
    rw [hP] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hP] at h
    change (t₁.toSpec.stream.isEmpty && t₁.toSpec.openings.isEmpty) = true at h
    simp only [TState.toSpec, Bool.and_eq_true, List.isEmpty_iff, List.drop_eq_nil_iff] at h
    refine ⟨a, t₁, ?_⟩
    rw [StateT.run_bind, hm]
    simp only [Option.bind_eq_bind, Option.bind_some, StateT.run_bind]
    rw [finish_succeeds (t := t₁) (by have := hi₁.2.1; omega) (by have := hi₁.2.2.1; omega)]
    rfl

/-- **Track D**: from the tracks' goals, `main`'s Model verdict accepts every program's bytecode,
public input and proof the statement's verifier accepts. -/
theorem assembly : AssemblyGoal := by
  intro hG program d proof hl hv
  obtain ⟨bc, -, hbc, hlen, heq⟩ := mainVerdictRust_bytecodeWords program (digestBits d) proof
  rw [heq, verifyExecutionRust]
  have ht0 : (⟨proof, SpongeRust.new bc.fiatShamirIv (digestBits d), 0, 0, true, []⟩ : TState) =
      TState.new proof (fiatShamirIv (bytecodeWords program)) d true := by
    rw [TState.new, hbc.iv]
  rw [ht0]
  obtain ⟨a, t', h⟩ := returns_of_runProof (compWalkBody hG _ bc hbc hlen d)
    (SimRoots.walkBody _ bc hbc hlen d) proof (fiatShamirIv (bytecodeWords program)) d hl hv
  rw [walkRust, h]
  rfl

end

/-- info: 'Rv64mc.Model.compWalkBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compWalkBody

/-- info: 'Rv64mc.Model.assembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms assembly

end Rv64mc.Model
