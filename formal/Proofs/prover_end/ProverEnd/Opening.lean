module

public import Bridge.ProverAsm.Statement.Whir.Follows
public import LeanVM.Protocol.Whir.Complete.OpeningProof
public import LeanVM.Protocol.EndToEnd.Complete.Ring
public import LeanVM.Prover.Assemble

/-!
# The opening's `Accepts` guard, from `lean_vm`'s completeness

The WHIR opening's contracts (lane A's C10) state their bytes where the verifier's ring switching
and stacked opening accept along the honest script (`ProverAsm.Statement.Whir.Accepts`,
`Bridge/ProverAsm/Statement/Whir/Follows.lean`). That is the protocol's completeness, which
`lean_vm` proves on its own simulation `Follows` over the commitments' words:

* `follows_of_corr`: a script making another's moves follows what the other follows;
* `accepts_of_follows`: `lean_vm`'s `Follows`, from commitments each a tree's height and word
  (`TreesAgree`), gives `Accepts` from every sponge, by induction on the script;
* `follows_opening`: the executable opening (`ringFast` then `openingFast`) follows the verifier's
  ring switching then stacked opening from the stack's honest commitment, from `corr_ringFast`,
  `follows_ringSwitch`, `openingFast_eq` and `openingComplete`;
* `accepts_opening`: the guard, on trees agreeing with the stack's honest commitment, for true
  slices of `q_keccak`'s block and claims that hold of the stack with multilinear weights;
* `accepts_opening_leanIsa`: the guard on `openingProgram` and `openingScript` at the leanISA
  instance's layout and stack, its claims the table's and the public input's column claims then the
  out-of-domain claim. What `lean_vm`'s completeness gives the honest run of the phases before the
  opening, and the deployed run must give too, is `OpeningInputs`: the true slices of `q_keccak`,
  true column claims on no virtual column, an out-of-domain point of `μ` coordinates, at most
  `maxStackedClaims` claims in all.
-/

namespace ProverEnd

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir.Complete LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.KeccakGkr
open LeanVM.Prover LeanVM.Semantics LeanVM.Protocol.EndToEnd

@[expose] public section

/-! ## A script beside another -/

/-- **A script making another's moves follows what the other follows**, its result related to
the program's through the other's. -/
theorem follows_of_corr {α γ β : Type} {R' : α → γ → Prop} {R : Commits → γ → β → Prop} :
    ∀ (S : Script α) (H : Script γ) (P : VerifierProgram β) (cs : Commits), Corr R' S H →
      Follows R H P cs → Follows (fun cs a b ↦ ∃ h, R' a h ∧ R cs h b) S P cs := by
  intro S
  induction S with
  | ret a =>
    intro H P cs hc hf
    cases H <;> cases P <;> simp only [Corr, Follows] at hc hf ⊢
    exact ⟨_, hc, hf⟩
  | send x k ih =>
    intro H P cs hc hf
    cases H <;> cases P <;> simp only [Corr, Follows] at hc hf ⊢
    obtain ⟨rfl, hc⟩ := hc
    exact ih _ _ _ hc hf
  | sample k ih =>
    intro H P cs hc hf
    cases H <;> cases P <;> simp only [Corr, Follows] at hc hf ⊢
    exact fun c ↦ ih c _ _ _ (hc c) (hf c)
  | grind k ih =>
    intro H P cs hc hf
    cases H <;> cases P <;> simp only [Corr, Follows] at hc hf ⊢
    exact ih _ _ _ hc hf
  | commit w k ih =>
    intro H P cs hc hf
    cases H <;> cases P <;> simp only [Corr, Follows] at hc hf ⊢
    obtain ⟨rfl, hc⟩ := hc
    exact ⟨hf.1, ih _ _ _ hc hf.2⟩
  | query k ih =>
    intro H P cs hc hf
    cases H <;> cases P <;> simp only [Corr, Follows] at hc hf ⊢
    obtain ⟨rows, h1, hr, h2⟩ := hf
    exact ⟨rows, h1, hr, ih rows _ _ _ (hc rows) h2⟩

/-! ## From `lean_vm`'s simulation to `Accepts` -/

/-- **The trees are the commitments**: one tree per commitment, of its height and word. -/
abbrev TreesAgree (cs : Commits) (ts : List (Tree × Nat)) : Prop :=
  List.Forall₂ (fun c t ↦ t.1.height = c.1 ∧ t.1.word = c.2.2) cs ts

theorem treesAgree_getElem? {cs : Commits} {ts : List (Tree × Nat)} (h : TreesAgree cs ts) :
    ∀ {i : Nat} {c : Nat × Nat × Word}, cs[i]? = some c →
      ∃ t : Tree × Nat, ts[i]? = some t ∧ t.1.height = c.1 ∧ t.1.word = c.2.2 := by
  induction h with
  | nil => intro i c hc; simp at hc
  | cons hct _ ih =>
    intro i c hc
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc ⊢
      subst hc
      exact ⟨_, rfl, hct⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hc ⊢
      exact ih hc

/-- The tree `buildTreeM` makes has the height and the word it is given. -/
theorem buildTreeM_height_word (ht : Nat) (W : Word) :
    (Id.run (buildTreeM (m := Id) keccakF1600 ht W)).height = ht ∧
      (Id.run (buildTreeM (m := Id) keccakF1600 ht W)).word = W :=
  ⟨rfl, rfl⟩

/-- **`lean_vm`'s simulation gives `Accepts`**: a script that follows a program over commitments
that the trees agree with is accepted along the run from every sponge. -/
theorem accepts_of_follows {α β : Type} {R : Commits → α → β → Prop} :
    ∀ (H : Script α) (P : VerifierProgram β) (cs : Commits) (ts : List (Tree × Nat))
      (sp : Sponge), Follows R H P cs → TreesAgree cs ts →
      ProverAsm.Statement.Whir.Accepts P (some H) sp ts := by
  intro H
  induction H with
  | ret a =>
    intro P cs ts sp hf _
    cases P <;> simp only [Follows] at hf
    exact ⟨a, rfl⟩
  | send x k ih =>
    intro P cs ts sp hf ha
    cases P <;> simp only [Follows] at hf
    exact ⟨⟨x, k, rfl⟩, ih _ _ _ _ hf ha⟩
  | sample k ih =>
    intro P cs ts sp hf ha
    cases P <;> simp only [Follows] at hf
    exact ⟨⟨k, rfl⟩, ih _ _ _ _ _ (hf _) ha⟩
  | grind k ih =>
    intro P cs ts sp hf ha
    cases P <;> simp only [Follows] at hf
    exact ⟨⟨k, rfl⟩, fun _ _ ↦ ih _ _ _ _ hf ha⟩
  | commit W k ih =>
    intro P cs ts sp hf ha
    cases P with
    | commit ht w row k' =>
      simp only [Follows] at hf
      refine ⟨⟨W, k, rfl⟩, ih _ _ _ _ hf.2 ?_⟩
      exact List.rel_append ha (List.Forall₂.cons (buildTreeM_height_word ht W) List.Forall₂.nil)
    | _ => simp only [Follows] at hf
  | query k ih =>
    intro P cs ts sp hf ha
    cases P with
    | query i ps k' =>
      simp only [Follows] at hf
      obtain ⟨rows, h1, -, h2⟩ := hf
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h1
      obtain ⟨t, ht, hh, hw⟩ := treesAgree_getElem? ha hc
      refine ⟨⟨k, rfl⟩, t, ht, ?_⟩
      rw [hh, hw]
      exact ih _ _ _ _ _ h2 ha
    | _ => simp only [Follows] at hf

/-! ## The opening -/

attribute [local irreducible] Follows ringSwitch verifyStackedOpening honestOpening openingFast ringFast in
/-- **The executable opening follows the verifier's**: `ringFast` then `openingFast` of the ring
claim and `rest`, on the stack's values, follow ring switching then the stacked opening from the
stack's honest commitment, for true slices of `q_keccak`'s block (aligned, inside the stack) and
claims `rest` that hold of the stack with multilinear weights, at most `maxStackedClaims` in all. -/
theorem follows_opening {μ R : Nat} (hadm : Whir.Admissible μ R) {layout : Verifier.Layout}
    {h₅ off : Nat} (hpl : layout.placement qkeccak = { variableCount := h₅ + 6, index := off })
    (hal : 2 ^ (h₅ + 6) ∣ off) (hfit : off + 2 ^ (h₅ + 6) ≤ 2 ^ μ) (q : Column μ)
    (point slices : List E) (hs : slicesTrue h₅ (Front.qkAt off q) point slices)
    (rest : List ClaimDesc) (hlen : rest.length + 1 ≤ maxStackedClaims)
    (hholds : ∀ c ∈ rest, StackClaim.Holds μ c.denote q)
    (hml : ∀ c ∈ rest, IsMultilinearFn μ c.denote.1) :
    Follows (fun _ _ _ ↦ True)
      ((ringFast point slices).bind fun r ↦ openingFast μ R q.values.toArray (r.claim layout :: rest))
      ((ringSwitch point slices).bind fun tw ↦
        verifyStackedOpening μ R (ringSwitchClaim layout tw.1 tw.2 :: rest.map ClaimDesc.denote))
      [stackCommit μ R q] := by
  have hH : Follows (fun _ _ _ ↦ True)
      ((hRing point slices).bind fun b ↦ honestOpening μ R q
        (ringSwitchClaim layout b.1 b.2 :: rest.map ClaimDesc.denote))
      ((ringSwitch point slices).bind fun tw ↦
        verifyStackedOpening μ R (ringSwitchClaim layout tw.1 tw.2 :: rest.map ClaimDesc.denote))
      [stackCommit μ R q] := by
    refine Follows.bind (fun cs a b h ↦ ?_) _ _ _
      (follows_ringSwitch hpl hal hfit (point, slices) hs [stackCommit μ R q])
    obtain ⟨rfl, rfl, hring, hringml⟩ := h
    refine openingComplete hadm q _ (by simpa using hlen) ?_ ?_
    · intro c hc
      simp only [List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | ⟨d, hd, rfl⟩
      · exact hring
      · exact hholds d hd
    · intro c hc
      simp only [List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | ⟨d, hd, rfl⟩
      · exact hringml
      · exact hml d hd
  have hC : Corr (fun _ _ ↦ True)
      ((ringFast point slices).bind fun r ↦ openingFast μ R q.values.toArray (r.claim layout :: rest))
      ((hRing point slices).bind fun b ↦ honestOpening μ R q
        (ringSwitchClaim layout b.1 b.2 :: rest.map ClaimDesc.denote)) := by
    refine Corr.bind (fun a b h ↦ ?_) _ _ (corr_ringFast point slices)
    obtain ⟨rfl, -, -, -⟩ := h
    have e : (a.claim layout).denote = ringSwitchClaim layout a.target
        (fun rPrime ↦ ringWeight a.point rPrime (Protocol.Ring.ringCoefficients a.f a.g)) := by
      rw [← Protocol.Ring.verifier_ringCoefficients]; rfl
    rw [openingFast_eq, List.map_cons, e]
    exact Corr.mono (fun _ _ _ ↦ trivial) _ _ (Corr.refl _)
  exact Follows.mono (fun _ _ _ _ ↦ trivial) _ _ _ (follows_of_corr _ _ _ _ hC hH)

attribute [local irreducible] Follows ringSwitch verifyStackedOpening honestOpening openingFast ringFast in
/-- **The opening's guard**: on trees that agree with the stack's honest commitment, the
verifier's ring switching then stacked opening accept along the executable opening from every
sponge, for true slices of `q_keccak`'s block and claims that hold of the stack with multilinear
weights. -/
theorem accepts_opening {μ R : Nat} (hadm : Whir.Admissible μ R) {layout : Verifier.Layout}
    {h₅ off : Nat} (hpl : layout.placement qkeccak = { variableCount := h₅ + 6, index := off })
    (hal : 2 ^ (h₅ + 6) ∣ off) (hfit : off + 2 ^ (h₅ + 6) ≤ 2 ^ μ) (q : Column μ)
    (point slices : List E) (hs : slicesTrue h₅ (Front.qkAt off q) point slices)
    (rest : List ClaimDesc) (hlen : rest.length + 1 ≤ maxStackedClaims)
    (hholds : ∀ c ∈ rest, StackClaim.Holds μ c.denote q)
    (hml : ∀ c ∈ rest, IsMultilinearFn μ c.denote.1) {ts : List (Tree × Nat)}
    (hts : TreesAgree [stackCommit μ R q] ts) (sp : Sponge) :
    ProverAsm.Statement.Whir.Accepts
      ((ringSwitch point slices).bind fun tw ↦
        verifyStackedOpening μ R (ringSwitchClaim layout tw.1 tw.2 :: rest.map ClaimDesc.denote))
      (some ((ringFast point slices).bind fun r ↦
        openingFast μ R q.values.toArray (r.claim layout :: rest))) sp ts :=
  accepts_of_follows _ _ _ _ sp
    (follows_opening hadm hpl hal hfit q point slices hs rest hlen hholds hml) hts

/-! ## At the leanISA instance -/

open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front

/-- **What the opening receives from the phases before it** (`lean_vm`'s `follows_verifyExecution`
derives each for the honest run, from `Phases.Honest`: `keccak` gives the slices and the claims,
`readOod` the point; the count from the bus's and the tables' claim counts): the true slices of
`q_keccak` at the Keccak reduction's point, true column claims on no virtual column, the
out-of-domain point of the stack's `μ` coordinates, and at most `maxStackedClaims` claims with the
ring claim and the out-of-domain claim. -/
structure OpeningInputs (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s))
    (point slices : List E) (cols : List Verifier.ColumnClaim) (z : List E) : Prop where
  slices : slicesTrue (s.τ 5) (qkH prog s q) point slices
  claims : ∀ c ∈ cols, TrueClaim prog s q c ∧ c.column ∉ keccakVirtualColumns
  ood : z.length = leanIsaμ prog s
  count : cols.length + 2 ≤ maxStackedClaims

/-- The claims the opening receives besides the ring claim: the column claims, then the
out-of-domain claim at `z`. -/
noncomputable def restClaims (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s))
    (cols : List Verifier.ColumnClaim) (z : List E) : List ClaimDesc :=
  cols.map (ClaimDesc.column (verifierLayout prog s)) ++ [ClaimDesc.ood z (oodValue q z)]

/-- **The deployed opening's claims are `restClaims`**: the opening receives the column claims,
then the out-of-domain claim at `z` with the stack's extension off its array as its value
(`ProverAsm.Model.Orch.tail_eq`, `honestScript`'s), which is `oodValue q z` at `z` of the stack's
`μ` coordinates (`mleK_stack`). -/
theorem restClaims_eq (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s))
    (cols : List Verifier.ColumnClaim) {z : List E} (hz : z.length = leanIsaμ prog s) :
    cols.map (ClaimDesc.column (verifierLayout prog s)) ++ [ClaimDesc.ood z (mleK q.values.toArray z)] =
      restClaims prog s q cols z := by
  rw [mleK_stack q z hz]
  rfl

attribute [local irreducible] Follows ringSwitch verifyStackedOpening honestOpening openingFast ringFast in
/-- **The opening's guard at the leanISA instance**: at admissible sizes and a valid rate, on trees
that agree with the stack's honest commitment, the verifier's opening accepts along the executable
opening of the stack's values from every sponge, given `OpeningInputs`. -/
theorem accepts_opening_leanIsa {prog : LeanIsaProgram} {s : Sizes} {ρ : Nat}
    (hs : s.Admissible prog) (hρ : validRate ρ) (q : Column (leanIsaμ prog s))
    {point slices : List E} {cols : List Verifier.ColumnClaim} {z : List E}
    (hin : OpeningInputs prog s q point slices cols z) {ts : List (Tree × Nat)}
    (hts : TreesAgree [stackCommit (leanIsaμ prog s) ρ q] ts) (sp : Sponge) :
    ProverAsm.Statement.Whir.Accepts
      (ProverAsm.Statement.Whir.openingProgram (leanIsaμ prog s) ρ (verifierLayout prog s) point slices
        (restClaims prog s q cols z))
      (some (ProverAsm.Statement.Whir.openingScript (leanIsaμ prog s) ρ q.values.toArray
        (verifierLayout prog s) point slices (restClaims prog s q cols z))) sp ts := by
  have hlay := Front.ringLayoutHyp_verifierLayout prog s
  have hfit := hlay.fits
  rw [Front.stackLog_verifierLayout] at hfit
  unfold ProverAsm.Statement.Whir.openingProgram ProverAsm.Statement.Whir.openingScript
  refine accepts_opening (whirAdmissible prog hs hρ) hlay.placement hlay.aligned hfit q point slices
    hin.slices _ ?_ ?_ ?_ hts sp
  · simp only [restClaims, List.length_append, List.length_map, List.length_singleton]
    have := hin.count
    omega
  · intro c hc
    simp only [restClaims, List.mem_append, List.mem_map, List.mem_singleton] at hc
    rcases hc with ⟨d, hd, rfl⟩ | rfl
    · exact (hin.claims d hd).1.holds (hin.claims d hd).2
    · rfl
  · intro c hc
    simp only [restClaims, List.mem_append, List.mem_map, List.mem_singleton] at hc
    rcases hc with ⟨d, hd, rfl⟩ | rfl
    · exact (hin.claims d hd).1.multilinear (hin.claims d hd).2
    · have := isMultilinearFn_eqEval z
      rwa [hin.ood] at this

end

end ProverEnd
