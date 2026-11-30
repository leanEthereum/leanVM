/-
  Snark.PcsBridge.Game.Sound

  The scheme's knowledge-soundness game (`Snark/PcsBridge/Game/Statement.lean`) from the round-by-round
  contract `Pcs.StackedOpeningSoundWith`, through a doom certificate and the random-oracle
  theorem.
-/

module

public import Snark.PcsBridge.Game.Statement
public import Snark.EndToEnd.Sound.Statements
public import Snark.EndToEnd.Sound.Assemble
public import Snark.EndToEnd.Sound.Moves
public import Pcs.FiatShamir.Compile.SpecRules.Frame
public import Snark.FiatShamir.Compile.SpecRules.Cert
public import Pcs.FiatShamir.Compile.SpecRules.Leaves
public import Snark.Verifier.Cost
import Snark.EndToEnd.Sound.Runs
import Pcs.Whir.Params.Opening
import Pcs.Whir.Complete.Opening
public import Snark.Extraction.Defs
public import Snark.FiatShamir.Compile.Prover

/-!
# Knowledge soundness of the scheme, from the contract

`knowledgeSound_of`: `StackedOpeningSoundWith thr listMax ext` gives
`KnowledgeSound thr (extractorOf ext)`, and so `knowledgeSound_holds`, from
`Whir.Params.stackedOpeningSound_holds`. The random-oracle theorem (`Rom.romSound_of_impG`) takes
one verifier program and one doom certificate for every statement; as for leanVM
(`Snark/EndToEnd/Sound/Statements.lean`):

* **The statements' program** (`anyProgram`): read a tag `0`, the sizes, the claim count and the
  claims as scalars, then run the statement's program. The root of a statement whose program runs
  (`Good`: well formed, at admissible sizes) is its history of reads (`root`); of any other, whose
  program fails at once (`program_fail`), the read of a tag `1`, where `anyProgram` fails. Roots of
  good statements are prefix-free (`eq_of_prefix`): a good statement's program starts with the
  stack's root, a commitment, so no read extends its root.
* **The seeds** (`pcsSeeds`): the statement's seed, told apart by the IV's preimage, the tag and the
  statement's bytes (`statementBytes_injective`).
* **A statement's certificate** (`stmtCert`): the commitment (`EndToEnd.Sound.commitSpec`), creating
  the pooled relation for the bad stacks `Bad x` (those violating a claim, which every bad candidate
  does by definition); the contract's opening from it, at every start history of one event
  (`Spec.exPre`); then the return, whose good runs (`StmtG`) are those on which the contract's
  extractor reads a candidate that satisfies every claim. Every group is within
  `εmsg + batchLead` after its grind: the opening's within `εmsg`, the batching challenge's lead,
  right after the root, within `batchLead` (`lambda_row`).
* **Doom**: an accepted proof's extracted history is doomed right after the stack's root
  (`doomedRun`), where the root has level 0's shape (`Whir.Params.shape_commitStack`); a good run
  gives the game's extractor a good stack (`extracts_of_stmtG`). The verifier makes at most
  `verifierQueries` queries (`isTotalQueryBound_fam`).
-/

namespace LeanVM.Protocol.Pcs.Game

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
  LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd.Front (firstWordC)
open LeanVM.Protocol.EndToEnd.Sound (eBatchOf wordE kNat limb_wordE kNat_ofBits reachable_drop
  after_drop esc_drop boundary_drop boundary_map_read grindBits_map_read commits_map_read
  boundary_append_of reachable_of_after_reads extractedFrom_eq after_bind_ret
  retSplit_eq_none_of_after)
open LeanVM.Protocol.Whir.Sound (IsMultiaffine ShapeOK₀)
open LeanVM.Protocol.Rom (romExperiment)
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumeration of `Digest` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest

/-! ## Good statements -/

/-- A statement whose program runs: well formed, at admissible sizes. -/
def Good (x : Statement) : Prop := x.WellFormed ∧ Whir.Admissible x.μ x.R

theorem program_eq {x : Statement} (h : x.WellFormed) :
    program x = commitStack x.μ x.R >>= fun _ ↦
      verifyStackedOpening x.μ x.R x.stackClaims >>= fun _ ↦ VerifierProgram.ret true := by
  rw [program, VerifierProgram.require, ite_eq_left h]
  rfl

/-- At admissible sizes the stack's root is a commitment. -/
theorem commitStack_commit {μ R : ℕ} (h : Whir.Admissible μ R) :
    ∃ ht w k, commitStack μ R = VerifierProgram.commit ht w k := by
  obtain ⟨q₀, rest, hc, -⟩ := Whir.Complete.exists_ladder h
  rw [commitStack, hc]
  exact ⟨_, _, _, rfl⟩

/-- A good statement's program starts with the stack's root. -/
theorem program_commit {x : Statement} (hx : Good x) :
    ∃ ht w k, program x = VerifierProgram.commit ht w k := by
  obtain ⟨ht, w, k, hk⟩ := commitStack_commit hx.2
  rw [program_eq hx.1, hk]
  exact ⟨_, _, _, rfl⟩

/-- Any other statement's program fails at once. -/
theorem program_fail {x : Statement} (hx : ¬ Good x) : program x = .fail := by
  by_cases hwf : x.WellFormed
  · have hadm : ¬ Whir.Admissible x.μ x.R := fun h ↦ hx ⟨hwf, h⟩
    have hl : Whir.ladder x.μ x.R = none := by simp [Whir.ladder, hadm]
    rw [program_eq hwf, commitStack, hl]
    rfl
  · rw [program, VerifierProgram.require, ite_eq_right hwf]
    rfl

/-! ## The program of every statement -/

/-- A natural number as a scalar: a word in the first limb. -/
def natE (n : ℕ) : E := wordE (K.ofBits n)

/-- Read `n` scalars, then continue with them. -/
def readEs : ℕ → (List E → VerifierProgram Bool) → VerifierProgram Bool
  | 0, k => k []
  | n + 1, k => .read fun e ↦ readEs n fun es ↦ k (e :: es)

/-- Read `n` claims at points of `μ` coordinates, each the point then the value. -/
def readClaims (μ : ℕ) : ℕ → (List EvalClaim → VerifierProgram Bool) → VerifierProgram Bool
  | 0, k => k []
  | n + 1, k => readEs μ fun z ↦ .read fun v ↦ readClaims μ n fun cs ↦ k ((z, v) :: cs)

/-- **The program of every statement**: a tag, `0` for a statement, the sizes, the claim count
and the claims, read as scalars, then the statement's program; on any other tag, reject. -/
def anyProgram : VerifierProgram Bool :=
  .read fun t ↦ if t = 0 then
    .read fun a ↦ .read fun b ↦ .read fun n ↦
      readClaims (kNat (a.limb 0)) (kNat (n.limb 0)) fun cs ↦
        program ⟨kNat (a.limb 0), kNat (b.limb 0), cs⟩
  else .fail

/-- The claims' scalars: each point, then its value. -/
def claimScalars (cs : List EvalClaim) : List E := cs.flatMap fun c ↦ c.1 ++ [c.2]

/-- A statement's scalars. -/
def scalars (x : Statement) : List E :=
  0 :: natE x.μ :: natE x.R :: natE x.claims.length :: claimScalars x.claims

/-- A good statement's root: the history of its reads. -/
def root (x : Statement) : List Ev := (scalars x).map Ev.read

open Classical in
/-- **The root of a statement**: a good statement's reads, the tag `1` for any other. -/
noncomputable def rootOf (x : Statement) : List Ev := if Good x then root x else [Ev.read 1]

theorem after_readEs (k : List E → VerifierProgram Bool) :
    ∀ (es : List E) (rest : List Ev),
      (readEs es.length k).after (es.map Ev.read ++ rest) = (k es).after rest
  | [], _ => rfl
  | e :: es, rest => by
    simp only [List.length_cons, readEs, List.map_cons, List.cons_append, VerifierProgram.after]
    exact after_readEs (fun es' ↦ k (e :: es')) es rest

theorem after_readEs' (k : List E → VerifierProgram Bool) {n : ℕ} (es : List E)
    (hn : es.length = n) (rest : List Ev) :
    (readEs n k).after (es.map Ev.read ++ rest) = (k es).after rest := by
  subst hn
  exact after_readEs k es rest

theorem after_readClaims (μ : ℕ) :
    ∀ (cs : List EvalClaim) (k : List EvalClaim → VerifierProgram Bool),
      (∀ c ∈ cs, c.1.length = μ) → ∀ rest : List Ev,
      (readClaims μ cs.length k).after ((claimScalars cs).map Ev.read ++ rest) = (k cs).after rest
  | [], _, _, _ => rfl
  | c :: cs, k, h, rest => by
    have hc : c.1.length = μ := h c List.mem_cons_self
    have e1 : (claimScalars (c :: cs)).map Ev.read ++ rest =
        c.1.map Ev.read ++ (Ev.read c.2 :: ((claimScalars cs).map Ev.read ++ rest)) := by
      simp [claimScalars]
    rw [e1, List.length_cons, readClaims, after_readEs' _ c.1 hc]
    simp only [VerifierProgram.after]
    exact after_readClaims μ cs (fun cs' ↦ k ((c.1, c.2) :: cs'))
      (fun c' hc' ↦ h c' (List.mem_cons_of_mem _ hc')) rest

theorem lt_of_good {x : Statement} (hx : Good x) :
    x.μ < 2 ^ 64 ∧ x.R < 2 ^ 64 ∧ x.claims.length < 2 ^ 64 :=
  ⟨lt_of_le_of_lt hx.2.2.1 (by decide), lt_of_le_of_lt hx.2.2.2.2 (by decide),
    lt_of_le_of_lt hx.1.1 (by decide)⟩

/-- **The root of a good statement leads to its program.** -/
theorem after_root {x : Statement} (hx : Good x) : anyProgram.after (root x) = some (program x) := by
  obtain ⟨hμ, hR, hn⟩ := lt_of_good hx
  have h := after_readClaims x.μ x.claims (fun cs ↦ program ⟨x.μ, x.R, cs⟩) hx.1.2 []
  simp only [List.append_nil] at h
  simp only [root, scalars, natE, List.map_cons, anyProgram, VerifierProgram.after,
    ↓reduceIte, limb_wordE, kNat_ofBits hμ, kNat_ofBits hR, kNat_ofBits hn]
  rw [h]
  simp only [VerifierProgram.after]

theorem rootOf_good {x : Statement} (hx : Good x) : rootOf x = root x := ite_eq_left hx

/-- The tag `1` leads to rejection. -/
theorem after_bad : anyProgram.after [Ev.read 1] = some .fail := by
  simp [anyProgram, VerifierProgram.after]

/-- **Every statement's root leads to its program.** -/
theorem nodeAt_rootOf (x : Statement) : nodeAt anyProgram (rootOf x) = program x := by
  by_cases hx : Good x
  · simp [nodeAt, rootOf_good hx, after_root hx]
  · rw [program_fail hx, rootOf, ite_eq_right hx]
    simp [nodeAt, anyProgram, VerifierProgram.after]

/-- Every statement's root is a root of `anyProgram`. -/
theorem rootOk_rootOf (x : Statement) : RootOk anyProgram (rootOf x) := by
  by_cases hx : Good x
  · have ha := after_root hx
    rw [rootOf_good hx]
    exact ⟨reachable_of_after_reads _ ha, boundary_map_read (by simp [scalars]),
      grindBits_map_read _, commits_map_read _, by simp [ha]⟩
  · rw [rootOf, ite_eq_right hx]
    exact ⟨reachable_of_after_reads [(1 : E)] after_bad, boundary_map_read (l := [(1 : E)]) (by simp),
      grindBits_map_read [(1 : E)], commits_map_read [(1 : E)], by rw [after_bad]; rfl⟩

/-! ## Roots are prefix-free -/

theorem claimScalars_inj {μ : ℕ} : ∀ {cs cs' : List EvalClaim}, cs.length = cs'.length →
    (∀ c ∈ cs, c.1.length = μ) → (∀ c ∈ cs', c.1.length = μ) →
    claimScalars cs = claimScalars cs' → cs = cs'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | c :: cs, c' :: cs', hl, h, h', he => by
    have hc := h c List.mem_cons_self
    have hc' := h' c' List.mem_cons_self
    simp only [claimScalars, List.flatMap_cons] at he
    obtain ⟨h1, h2⟩ := List.append_inj he (by simp [hc, hc'])
    obtain ⟨h3, h4⟩ := List.append_inj h1 (by simp [hc, hc'])
    rw [List.singleton_inj] at h4
    have := claimScalars_inj (by simpa using hl) (fun c hc ↦ h c (List.mem_cons_of_mem _ hc))
      (fun c hc ↦ h' c (List.mem_cons_of_mem _ hc)) h2
    rw [Prod.ext h3 h4, this]

theorem natE_inj {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : natE a = natE b) : a = b := by
  have := congrArg (fun e : E ↦ kNat (e.limb 0)) h
  simpa [natE, limb_wordE, kNat_ofBits ha, kNat_ofBits hb] using this

/-- Good statements with one root are one. -/
theorem root_injective {x x' : Statement} (hx : Good x) (hx' : Good x') (h : root x = root x') :
    x = x' := by
  have hs : scalars x = scalars x' :=
    List.map_injective_iff.mpr (fun a b h ↦ Ev.read.inj h) h
  simp only [scalars, List.cons.injEq] at hs
  obtain ⟨-, hμ, hR, hn, hc⟩ := hs
  obtain ⟨bμ, bR, bn⟩ := lt_of_good hx
  obtain ⟨bμ', bR', bn'⟩ := lt_of_good hx'
  have e1 := natE_inj bμ bμ' hμ
  have e2 := natE_inj bR bR' hR
  have e3 := natE_inj bn bn' hn
  have e4 : x.claims = x'.claims :=
    claimScalars_inj e3 hx.1.2 (fun c hc ↦ (hx'.1.2 c hc).trans e1.symm) hc
  cases x
  cases x'
  simp only [Statement.mk.injEq]
  exact ⟨e1, e2, e4⟩

/-- No read extends a good statement's root to another's. -/
theorem root_prefix_eq {x x' : Statement} (hx : Good x) (hx' : Good x')
    (hp : root x <+: root x') : root x = root x' := by
  obtain ⟨t, ht⟩ := hp
  rcases t with _ | ⟨e, t'⟩
  · simpa using ht
  · exfalso
    have he : e ∈ root x' := by
      rw [← ht]
      exact List.mem_append_right _ List.mem_cons_self
    simp only [root, List.mem_map] at he
    obtain ⟨v, -, rfl⟩ := he
    have h1 := after_root hx'
    rw [← ht, after_drop (after_root hx)] at h1
    obtain ⟨ht', w, k, hk⟩ := program_commit hx
    rw [hk] at h1
    simp [VerifierProgram.after] at h1

/-- **Roots are prefix-free**: two good roots on one history are one statement's. -/
theorem eq_of_prefix {x x' : Statement} {h : List Ev} (hx : Good x) (hx' : Good x')
    (h1 : root x <+: h) (h2 : root x' <+: h) : x = x' := by
  rcases List.prefix_or_prefix_of_prefix h1 h2 with hp | hp
  · exact root_injective hx hx' (root_prefix_eq hx hx' hp)
  · exact (root_injective hx' hx (root_prefix_eq hx' hx hp)).symm

/-! ## The seeds -/

/-- The statement's bytes name it. -/
theorem statementBytes_injective {x x' : Statement} (h : statementBytes x = statementBytes x') :
    x = x' := by
  have hd : ∀ y : Statement, (statementBytes y).map UInt8.toNat = Nat.digits 256 (code y) := by
    intro y
    rw [statementBytes, List.map_map]
    conv_rhs => rw [← List.map_id (Nat.digits 256 (code y))]
    refine List.map_congr_left fun d hd ↦ ?_
    have : d < 256 := Nat.digits_lt_base (by norm_num) hd
    simp only [Function.comp_apply, id_eq]
    exact UInt8.toNat_ofNat_of_lt' (lt_of_lt_of_eq this rfl)
  have hc : code x = code x' := Nat.digits.injective 256 (by rw [← hd, ← hd, h])
  have he := @Encodable.encode_injective _ (Encodable.ofCountable (ℕ × ℕ × List EvalClaim)) _ _ hc
  cases x
  cases x'
  simp only [Prod.mk.injEq] at he
  simp only [Statement.mk.injEq]
  exact he

/-- **The seeds of the statements**: the statement's seed and root. The IV is the permutation
input's first four lanes, and its preimage names the statement. -/
noncomputable def pcsSeeds : Seeds Statement where
  seed := seed
  root := rootOf
  offs := []
  refs x ds hds i hi := by
    have hl : ds.length = 1 := hds
    have hd0 : ds.getD 0 default = ds[0] := by simp [List.getD_eq_getElem?_getD, hl]
    rw [hl] at hi
    interval_cases i
    left
    show laneDigest (seedInput (ds.getD 0 default) default) = ds[0]
    rw [laneDigest_seedInput, hd0]
  cap0 _ _ := capOf_seedInput _ _
  inj H hH x x' ds ds' ha ha' he := by
    have hl : ds.length = 1 := ha.1
    have hl' : ds'.length = 1 := ha'.1
    have hiv : ds.getD 0 default = ds'.getD 0 default := by
      have := congrArg laneDigest he
      simpa [seed, laneDigest_seedInput] using this
    obtain ⟨f0, hf0, hH0⟩ := ha.2 0 (by omega)
    obtain ⟨f0', hf0', hH0'⟩ := ha'.2 0 (by omega)
    simp only [seed, List.getElem?_cons_zero, Option.some.injEq] at hf0 hf0'
    subst hf0 hf0'
    have e0 : ds[0] = ds'[0] := by
      simpa [List.getD_eq_getElem?_getD, hl, hl'] using hiv
    rw [e0] at hH0
    exact statementBytes_injective (List.append_cancel_left (hH _ _ _ hH0 hH0'))

/-- The family's verifier is the game's. -/
theorem verifierFam_eq (z : Statement × Proof) :
    verifierFam pcsSeeds anyProgram z = verifier z.1 z.2 := by
  simp only [verifierFam, pcsSeeds, nodeAt_rootOf, verifier]

/-! ## The query bound -/

/-- The program's cost: the stack's root and the opening. -/
theorem costLE_program (x : Statement) : (program x).CostLE costHeight (6 + whirBound) :=
  VerifierProgram.Costs.seq (VerifierProgram.Costs.require (n := 0) _) (fun _ _ ↦
    VerifierProgram.Costs.seq (costs_commitStack _ _ fun levels h ↦ (ladder_cost _ _ levels h).2.1)
      (fun _ _ ↦ VerifierProgram.Costs.seq (costs_verifyStackedOpening _ _ _ whirBound
        fun levels h ↦ ⟨(ladder_cost _ _ levels h).1, (ladder_cost _ _ levels h).2.2.1,
          (ladder_cost _ _ levels h).2.2.2⟩) (fun _ _ ↦ trivial) (by omega)) (by omega))
    (Nat.zero_le _)

theorem verifierQueries_eq : verifierQueries = 1 + 1 + (6 + whirBound) / 4 := by decide

/-- **The verifier makes at most `verifierQueries` queries**, on every statement and proof. -/
theorem isTotalQueryBound_fam (z : Statement × Proof) :
    IsTotalQueryBound (verifierFam pcsSeeds anyProgram z) verifierQueries := by
  rw [verifierFam_eq, verifierQueries_eq]
  exact isTotalQueryBound_verifierComp (costLE_program z.1) (seed z.1) z.2

/-! ## The certificate of a statement -/

variable {thr listMax : ℕ → ℕ → ℕ} {ext : OpeningExtractor}

/-- The bad stacks: those violating one of the claims. -/
def Bad (x : Statement) (q : Column x.μ) : Prop := ¬ ∀ c ∈ x.stackClaims, StackClaim.Holds x.μ c q

/-- **The good runs** of a statement: the history is one event, the stack's root, then the
opening, from which the contract's extractor reads a candidate at the threshold that is not bad. -/
def StmtG (thr : ℕ → ℕ → ℕ) (ext : OpeningExtractor) (x : Statement) (h : List Ev) : Prop :=
  ∃ i : List Ev, i.length = 1 ∧ ExtractsGood ext x.μ x.R (thr x.μ x.R) x.stackClaims (Bad x) i h

/-- The doom the stack's root creates: one event, and the pooled relation for the bad stacks. -/
def PostRoot (thr : ℕ → ℕ → ℕ) (x : Statement) (h : List Ev) : Prop :=
  ∃ i : {i : List Ev // i.length = 1}, h = i.1 ∧
    Pooled x.μ x.R (thr x.μ x.R) x.stackClaims (Bad x) (commits h)

/-- The batching challenge's lead is within `batchLead`. -/
theorem eBatch_le (hS : StackedOpeningSoundWith thr listMax ext) {x : Statement} (hx : Good x) :
    eBatchOf x.stackClaims.length (listMax x.μ x.R) ≤ batchLead := by
  unfold eBatchOf batchLead
  have hJ : x.stackClaims.length - 1 ≤ maxStackedClaims + 1 := by
    have := hx.1.1
    simp only [Statement.stackClaims, List.length_map]
    omega
  exact ENNReal.div_le_div_right (by exact_mod_cast
    (Nat.mul_le_mul_right _ hJ).trans (hS.lambda_row hx.2)) _

/-- **The opening**, the contract at every start history of one event. -/
noncomputable def openSpec (hS : StackedOpeningSoundWith thr listMax ext) {x : Statement}
    (hx : Good x) :
    Spec (verifyStackedOpening x.μ x.R x.stackClaims) (PostRoot thr x)
      (fun _ h ↦ StmtG thr ext x h) (εmsg + batchLead)
      (eBatchOf x.stackClaims.length (listMax x.μ x.R)) 0 :=
  Spec.exPre (ι := {i : List Ev // i.length = 1})
    (Pre := fun i h ↦ h = i.1 ∧ Pooled x.μ x.R (thr x.μ x.R) x.stackClaims (Bad x) (commits h))
    fun i ↦ (Classical.choice (hS.opening hx.2 x.stackClaims
      (by simpa [Statement.stackClaims] using hx.1.1)
      (by
        intro c hc
        obtain ⟨c', -, rfl⟩ := List.mem_map.1 hc
        exact EndToEnd.Sound.isMultiaffine_eqEval_any _ _)
      (Bad x) i.1)).mono (fun _ hp ↦ hp) (fun _ _ hp ↦ ⟨i.1, i.2, hp⟩) le_self_add le_rfl le_rfl

/-- **A good statement's program**: the root, the opening, the return. -/
noncomputable def realSpec (hS : StackedOpeningSoundWith thr listMax ext) {x : Statement}
    (hx : Good x) :
    Spec (commitStack x.μ x.R >>= fun _ ↦
        verifyStackedOpening x.μ x.R x.stackClaims >>= fun _ ↦ VerifierProgram.ret true)
      (fun _ ↦ False) (fun b h ↦ b = false ∨ StmtG thr ext x h) (εmsg + batchLead) 0 0 :=
  (EndToEnd.Sound.commitSpec (fun _ h ↦ PostRoot thr x h) x.μ x.R
      ((eBatch_le hS hx).trans le_add_self)).bind' fun _ ↦
    (openSpec hS hx).bind' fun _ ↦
      (Spec.ret (Post := fun b h ↦ b = false ∨ StmtG thr ext x h) (T := 0) true).mono
        (fun _ hp ↦ Or.inr hp) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **A statement's specification**: `realSpec` for a good statement, dead for any other. -/
noncomputable def stmtSpec (hS : StackedOpeningSoundWith thr listMax ext) (x : Statement) :
    Spec (program x) (fun _ ↦ False) (fun b h ↦ b = false ∨ StmtG thr ext x h)
      (εmsg + batchLead) 0 0 :=
  if hx : Good x then (realSpec hS hx).congr (program_eq hx.1).symm else Spec.dead

/-- **A statement's doom certificate.** -/
noncomputable def stmtCert (hS : StackedOpeningSoundWith thr listMax ext) (x : Statement) :
    CertG (program x) (StmtG thr ext x) :=
  (stmtSpec hS x).toCertG

/-- Doom never holds at the start. -/
theorem stmtSpec_D_nil (hS : StackedOpeningSoundWith thr listMax ext) (x : Statement) :
    ¬ (stmtSpec hS x).D [] [] := by
  unfold stmtSpec
  split_ifs with hx
  · erw [EndToEnd.Sound.Spec.congr_D]
    intro hD
    obtain ⟨ht, w, k, hk⟩ := commitStack_commit hx.2
    have hs := retSplit_eq_none_of_after (p := commitStack x.μ x.R) (l := [])
      (q := commitStack x.μ x.R) (by simp only [VerifierProgram.after])
      (fun a h ↦ by rw [hk] at h; cases h)
    have h1 := (Spec.bindD_none hs).1 hD
    obtain ⟨q₀, rest, hc, -⟩ := Whir.Complete.exists_ladder hx.2
    have hs' : (liftOption (Whir.ladder x.μ x.R)).retSplit [] =
        some (⟨laneBits, x.R, q₀⟩ :: rest, [], []) := by
      rw [hc]
      exact VerifierProgram.retSplit_self rfl
    rw [EndToEnd.Sound.commitSpec, Spec.bind_D] at h1
    exact ((Spec.bindD_some hs').1 h1).1 rfl
  · exact id

/-- **Right after the stack's root, the doom is the root's**: the pooled relation on one
event. -/
theorem stmtSpec_D_root (hS : StackedOpeningSoundWith thr listMax ext) {x : Statement}
    (hx : Good x) {e : Ev} (hce : (commitStack x.μ x.R).after [e] = some (.ret ()))
    (hpost : PostRoot thr x [e]) : (stmtSpec hS x).D [] [e] := by
  unfold stmtSpec
  rw [dite_eq_left hx]
  erw [EndToEnd.Sound.Spec.congr_D]
  obtain ⟨q₀, rest, hc, -⟩ := Whir.Complete.exists_ladder hx.2
  exact (Spec.bindD_some (VerifierProgram.retSplit_self hce)).2
    ⟨fun _ ↦ (EndToEnd.Sound.commitSpec_D _ _ hc [] e).2 hpost, Spec.start_D _ _ hpost⟩

/-- The moves of a statement's program: every proof of work of at most `64` bits. -/
theorem moves_program (x : Statement) :
    EndToEnd.Sound.Moves EndToEnd.Sound.G64 True (fun _ ↦ True) (fun _ ↦ False) (program x) :=
  EndToEnd.Sound.Moves.seq' (EndToEnd.Sound.Moves.require _) fun _ _ ↦
    EndToEnd.Sound.Moves.seq' (EndToEnd.Sound.moves_commitStack_le _ _) fun _ _ ↦
      EndToEnd.Sound.Moves.seq' (EndToEnd.Sound.moves_verifyStackedOpening_le (by decide) _ _ _)
        fun _ _ ↦ EndToEnd.Sound.Moves.ret trivial

/-- **The certificate's bound**: every escape bound, discounted by the proof of work before its
group, is at most `εmsg + batchLead`. -/
theorem stmtCert_bound (hS : StackedOpeningSoundWith thr listMax ext) (x : Statement)
    (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (stmtCert hS x).ε h ≤ εmsg + batchLead := by
  by_cases hr : (program x).Reachable h
  · rw [min_eq_left ((moves_program x).grindBits_le hr)]
    exact Spec.toCertG_bound _ (fun hD ↦ absurd hD (stmtSpec_D_nil hS x)) h
  · change (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * Spec.certε _ h ≤ _
    simp only [Spec.certε, hr, false_and, ↓reduceIte, mul_zero, zero_le]

/-! ## The certificate of every statement -/

/-- **Doom for every statement**: past a good statement's root, its certificate's doom on the
rest. -/
def anyD (hS : StackedOpeningSoundWith thr listMax ext) (h : List Ev) : Prop :=
  ∃ x, Good x ∧ root x <+: h ∧ (stmtCert hS x).D (h.drop (root x).length)

open Classical in
/-- The escape bound for every statement: its certificate's past its root, `0` elsewhere. -/
noncomputable def anyε (hS : StackedOpeningSoundWith thr listMax ext) (h : List Ev) : ℝ≥0∞ :=
  if hx : ∃ x, Good x ∧ root x <+: h then
    (stmtCert hS hx.choose).ε (h.drop (root hx.choose).length)
  else 0

theorem anyD_iff (hS : StackedOpeningSoundWith thr listMax ext) {x : Statement} (hx : Good x)
    (h' : List Ev) : anyD hS (root x ++ h') ↔ (stmtCert hS x).D h' := by
  constructor
  · rintro ⟨x', hx', hp, hD⟩
    obtain rfl := eq_of_prefix hx' hx hp (List.prefix_append _ _)
    simpa using hD
  · intro hD
    exact ⟨x, hx, List.prefix_append _ _, by simpa using hD⟩

theorem anyε_eq (hS : StackedOpeningSoundWith thr listMax ext) {x : Statement} (hx : Good x)
    (h' : List Ev) : anyε hS (root x ++ h') = (stmtCert hS x).ε h' := by
  unfold anyε
  split
  · rename_i hc
    rw [eq_of_prefix hc.choose_spec.1 hx hc.choose_spec.2 (List.prefix_append _ _)]
    simp
  · rename_i hc
    exact absurd ⟨x, hx, List.prefix_append _ _⟩ hc

theorem anyD_split (hS : StackedOpeningSoundWith thr listMax ext) {h : List Ev}
    (hD : anyD hS h) : ∃ x h', Good x ∧ h = root x ++ h' ∧ (stmtCert hS x).D h' := by
  obtain ⟨x, hx, ⟨h', rfl⟩, hD⟩ := hD
  exact ⟨x, h', hx, rfl, by simpa using hD⟩

/-- **A good run of some statement**: past a good statement's root, a good run of its program. -/
def anyG (thr : ℕ → ℕ → ℕ) (ext : OpeningExtractor) (h : List Ev) : Prop :=
  ∃ x h', Good x ∧ h = root x ++ h' ∧ StmtG thr ext x h'

/-- **The certificate of every statement.** -/
noncomputable def anyCert (hS : StackedOpeningSoundWith thr listMax ext) :
    CertG anyProgram (anyG thr ext) where
  D := anyD hS
  ε := anyε hS
  read := by
    intro h k e hr ha hD
    obtain ⟨x, h', hx, rfl, hDx⟩ := anyD_split hS hD
    have hax := after_root hx
    rw [List.append_assoc, anyD_iff hS hx]
    exact (stmtCert hS x).read e (reachable_drop hax (commits_map_read _) hr h' rfl)
      (by rwa [after_drop hax] at ha) hDx
  grind := by
    intro h b k hr ha hD
    obtain ⟨x, h', hx, rfl, hDx⟩ := anyD_split hS hD
    have hax := after_root hx
    rw [List.append_assoc, anyD_iff hS hx]
    exact (stmtCert hS x).grind (reachable_drop hax (commits_map_read _) hr h' rfl)
      (by rwa [after_drop hax] at ha) hDx
  commit := by
    intro h ht w k word hr ha hw hD
    obtain ⟨x, h', hx, rfl, hDx⟩ := anyD_split hS hD
    have hax := after_root hx
    rw [List.append_assoc, anyD_iff hS hx]
    exact (stmtCert hS x).commit word (reachable_drop hax (commits_map_read _) hr h' rfl)
      (by rwa [after_drop hax] at ha) hw hDx
  group := by
    intro h p hr hb ha hp hD
    obtain ⟨x, h', hx, rfl, hDx⟩ := anyD_split hS hD
    have hax := after_root hx
    rw [esc_drop (h₀ := root x) (commits_map_read _) (anyD_iff hS hx), anyε_eq hS hx]
    exact (stmtCert hS x).group (reachable_drop hax (commits_map_read _) hr h' rfl)
      (boundary_drop hb) (by rwa [after_drop hax] at ha) hp hDx
  final := by
    intro h hr ha hD
    obtain ⟨x, h', hx, rfl, hDx⟩ := anyD_split hS hD
    have hax := after_root hx
    exact ⟨x, h', hx, rfl, (stmtCert hS x).final
      (reachable_drop hax (commits_map_read _) hr h' rfl) (by rwa [after_drop hax] at ha) hDx⟩

theorem grindBits_root (x : Statement) (h' : List Ev) :
    grindBits (root x ++ h') = grindBits h' := by
  rcases List.eq_nil_or_concat h' with rfl | ⟨h'', e, rfl⟩
  · rw [List.append_nil]
    exact grindBits_map_read _
  · rw [List.concat_eq_append, ← List.append_assoc]
    simp [grindBits]

/-- **The certificate's bound**: every escape bound, discounted by the proof of work before its
group, is at most `εmsg + batchLead`. -/
theorem anyCert_bound (hS : StackedOpeningSoundWith thr listMax ext) (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (anyCert hS).ε h ≤ εmsg + batchLead := by
  by_cases hx : ∃ x, Good x ∧ root x <+: h
  · obtain ⟨x, hgx, h', rfl⟩ := hx
    show _ * anyε hS _ ≤ _
    rw [anyε_eq hS hgx, grindBits_root]
    exact stmtCert_bound hS x h'
  · show _ * anyε hS _ ≤ _
    simp only [anyε, hx, ↓reduceDIte, mul_zero, zero_le]

/-! ## Accepted runs -/

/-- The seeded verifier of a program that fails never accepts. -/
theorem not_verify_fail {H : Bytes → Option Digest} {F : KeccakState → Option KeccakState}
    {σ : Seed} {π : Proof} : Rom.verify H F σ VerifierProgram.fail π ≠ some true := by
  intro hv
  obtain ⟨_, _, _, hx⟩ := xrun_of_verify hv
  simp [xrun] at hx

/-- **An accepted proof is doomed right after the stack's root.** -/
theorem doomedRun (hS : StackedOpeningSoundWith thr listMax ext) {x : Statement} (hx : Good x)
    {H : Bytes → Option Digest} {F : KeccakState → Option KeccakState} {π : Proof}
    (hv : Rom.verify H F (seed x) (program x) π = some true) :
    ∃ h₀, h₀ <+: extractedHistory H F (seed x) (program x) π ∧ Boundary h₀ ∧
      (stmtCert hS x).D h₀ := by
  obtain ⟨hafter, hws⟩ := EndToEnd.Sound.after_extractedHistory H F hv
  have hafter' : (commitStack x.μ x.R >>= fun _ ↦ verifyStackedOpening x.μ x.R x.stackClaims >>=
      fun _ ↦ VerifierProgram.ret true).after (extractedHistory H F (seed x) (program x) π) =
      some (.ret true) := by
    rw [← program_eq hx.1]
    exact hafter
  obtain ⟨u, l₁, l₂, hm, hce, -⟩ := after_bind_ret hafter'
  have hce' : (commitStack x.μ x.R).after l₁ = some (.ret ()) := by cases u; exact hce
  obtain ⟨level, rest, W, -, hl₁⟩ := EndToEnd.Sound.commitStack_after_ret hce'
  set e := Ev.commit (levelShape x.μ level (2 ^ level.fold)).1
    (levelShape x.μ level (2 ^ level.fold)).2 W
  subst hl₁
  have hwell : ∀ ht w W', e = Ev.commit ht w W' → WellShaped w W' := by
    intro ht w W' hw
    refine hws ht w W' ?_
    rw [hm, ← hw]
    simp
  refine ⟨[e], ⟨l₂, hm.symm⟩, boundary_append_commit [] _ _ W, ?_⟩
  refine stmtSpec_D_root hS hx hce' ⟨⟨[e], rfl⟩, rfl, Whir.Params.shape_commitStack hx.2 hwell hce',
    fun _ _ q _ hbad ↦ ?_⟩
  simpa [Bad] using hbad

/-- **A good run gives the game's extractor a good stack.** -/
theorem extracts_of_stmtG {x : Statement} {c : KeccakCalls.QueryCache} {π : Proof}
    (hG : StmtG thr ext x (extractedHistory (fun y ↦ c (.inl y)) (fun s ↦ c (.inr s)) (seed x)
      (program x) π)) :
    ∃ W q, committedWord x c π = some W ∧ extractorOf ext x c π = some q ∧
      q ∈ Candidates x.μ x.R (thr x.μ x.R) W ∧
      ∀ cl ∈ x.claims, StackClaim.Holds x.μ cl.toStackClaim q := by
  obtain ⟨i, hi, l, hl, W, hW, q, hq, hc, hb⟩ := hG
  refine ⟨W, q, hW, ?_, hc, fun cl hcl ↦ ?_⟩
  · simp only [extractorOf]
    rw [hl, List.take_left' hi, List.drop_left' hi]
    exact hq
  · exact (not_not.mp hb) _ (List.mem_map_of_mem hcl)

/-- **A statement's doom is doom for every statement.** -/
theorem doomed_of (hS : StackedOpeningSoundWith thr listMax ext) {z : Statement × Proof}
    {c : KeccakCalls.QueryCache} (hx : Good z.1)
    (hv : Rom.verify (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t)) (seed z.1) (program z.1) z.2 =
      some true) :
    Doomed (anyCert hS) pcsSeeds z c := by
  obtain ⟨h₀, hh₀, hb, hD⟩ := doomedRun hS hx hv
  refine ⟨root z.1 ++ h₀, ?_, ?_, ?_, (anyD_iff hS hx h₀).mpr hD⟩
  · show root z.1 ++ h₀ <+: extractedFrom (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t)) (seed z.1)
      (nodeAt anyProgram (rootOf z.1)) (rootOf z.1) z.2
    rw [nodeAt_rootOf, rootOf_good hx, extractedFrom_eq _ _ _ _ _ _ hv]
    exact (List.prefix_append_right_inj _).mpr hh₀
  · show (rootOf z.1).length ≤ _
    rw [rootOf_good hx, List.length_append]
    omega
  · rcases List.eq_nil_or_concat h₀ with rfl | ⟨h'', e, rfl⟩
    · rw [List.append_nil]
      exact boundary_map_read (by simp [scalars])
    · rw [List.concat_eq_append] at hb ⊢
      rw [← List.append_assoc]
      exact boundary_append_of hb

/-- **A statement's run that is not good is not good for every statement.** -/
theorem not_anyG_of {z : Statement × Proof} {c : KeccakCalls.QueryCache} (hx : Good z.1)
    (hv : Rom.verify (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t)) (seed z.1) (program z.1) z.2 =
      some true)
    (hg : ¬ StmtG thr ext z.1 (extractedHistory (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t))
      (seed z.1) (program z.1) z.2)) :
    ¬ anyG thr ext (extractedFrom (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t)) (seed z.1)
      (nodeAt anyProgram (rootOf z.1)) (rootOf z.1) z.2) := by
  rintro ⟨x', h', hx', he, hG⟩
  rw [nodeAt_rootOf, rootOf_good hx, extractedFrom_eq _ _ _ _ _ _ hv] at he
  obtain rfl := eq_of_prefix hx' hx ⟨_, he.symm⟩ (List.prefix_append _ _)
  rw [List.append_cancel_left he] at hg
  exact hg hG

/-! ## Knowledge soundness -/

/-- **Knowledge soundness of the scheme, from the contract**: the game's extractor reads the
contract's extractor on the extracted history. -/
theorem knowledgeSound_of (hS : StackedOpeningSoundWith thr listMax ext) :
    KnowledgeSound thr (extractorOf ext) := by
  intro A Q hA
  have hfam : verifierFam pcsSeeds anyProgram = fun z ↦ verifier z.1 z.2 :=
    funext verifierFam_eq
  have h := romSound_of_impG anyProgram (anyCert hS) pcsSeeds rootOk_rootOf (εmsg + batchLead)
    (anyCert_bound hS) A Q hA verifierQueries isTotalQueryBound_fam
    (fun z c ↦ ¬ ∃ W q, committedWord z.1 c z.2 = some W ∧ extractorOf ext z.1 c z.2 = some q ∧
      q ∈ Candidates z.1.μ z.1.R (thr z.1.μ z.1.R) W ∧
      ∀ cl ∈ z.1.claims, StackClaim.Holds z.1.μ cl.toStackClaim q)
    (fun z c hv hb ↦ by
      simp only [pcsSeeds, nodeAt_rootOf] at hv
      by_cases hx : Good z.1
      · exact ⟨doomed_of hS hx hv, not_anyG_of hx hv fun hG ↦ hb (extracts_of_stmtG hG)⟩
      · rw [program_fail hx] at hv
        exact absurd hv not_verify_fail)
  rw [hfam] at h
  refine h.trans (le_of_eq ?_)
  unfold soundnessError failBound
  rfl

/-- **The scheme is knowledge sound**: for the contract's threshold and the game's extractor from
the contract's extractor (`Whir.Params.stackedOpeningSound_holds`). -/
theorem knowledgeSound_holds : ∃ (thr : ℕ → ℕ → ℕ) (ext : Extractor), KnowledgeSound thr ext :=
  let ⟨thr, _, ext, hS⟩ := Whir.Params.stackedOpeningSound_holds
  ⟨thr, extractorOf ext, knowledgeSound_of hS⟩

end
end LeanVM.Protocol.Pcs.Game
