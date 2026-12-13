/-
  Snark.Compiler.Bcs.Runs.Statements

  One verifier program for all the statements of a seeding: the statement read as scalars, then
  its program; the statements' seedings for the random-oracle theorem; and one invalid-state
  certificate from a certificate per statement.
-/

module

public import Snark.Compiler.Bcs.Runs.Runs
public import Snark.Compiler.Bcs.Defs
public import Snark.Rom.Sound

/-!
# One program for all statements

The random-oracle theorem (`Rom.romSound_logG`) takes one verifier program with one invalid-state
certificate, and a family of seedings (`Rom.Seeds`) whose roots put the program at the
statement's node.

* **The root of a statement** (`Seeding.stmtHistory`): the reads of its scalars, the length of
  its IV's preimage, the preimage's bytes one per scalar, then its public digest's four lanes
  (`Seeding.stmtScalars`). For a valid seeding (`Seeding.Valid`) the preimage has at most
  `2^37 + 9 < 2^64` bytes, so every scalar holds its number, the first names the length of the
  root, and roots are prefix-free (`Seeding.eq_of_prefix`): the preimage and the digest name the
  statement.
* **The program of every statement** (`Seeding.anyProgram`): read the scalars, then run the
  program of the statement they name, `fail` if none (`Seeding.after_stmtHistory`).
* **The seedings** (`Seeding.toSeeds`): the statement's seeding and root. The one hash answer,
  the IV, is the permutation input's first lanes, the input has zero capacity, and, computed
  through answers without collisions, it names the statement.
* **The certificate** (`Seeding.anyCert`): past a statement's root, the invalid state of the
  statement's certificate on the rest of the history.
-/

namespace Snark

open Common.Parameters Common Common.Transcript Iop Snark.Rom
open Common.KeccakHash
open scoped ENNReal

@[expose] public section

/- The enumeration of `Digest256` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest

/-! ## Natural numbers as scalars -/

/-- A natural number as a scalar: its first limb. -/
def natE (n : ℕ) : E := E.ofLimbs (K.ofBits n) 0

/-- The natural number of a scalar's first limb. -/
def eNat (e : E) : ℕ := (e.limb 0).toBitVec.toNat

theorem eNat_natE {n : ℕ} (hn : n < 2 ^ 64) : eNat (natE n) = n := by
  have h : (natE n).limb 0 = K.ofBits n := by simp [natE]
  rw [eNat, h]
  change (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- Read `n` scalars, then continue with them. -/
def readEs : ℕ → (List E → VerifierProgram Bool) → VerifierProgram Bool
  | 0, k => k []
  | n + 1, k => .read fun e ↦ readEs n fun es ↦ k (e :: es)

theorem after_readEs (k : List E → VerifierProgram Bool) :
    ∀ (es : List E) (rest : List Ev),
      (readEs es.length k).after (es.map Ev.read ++ rest) = (k es).after rest
  | [], rest => rfl
  | e :: es, rest => by
    simp only [List.length_cons, readEs, List.map_cons, List.cons_append, VerifierProgram.after]
    exact after_readEs (fun es' ↦ k (e :: es')) es rest

/-- The bytes of scalars, one per scalar. -/
def bytesOfScalars (es : List E) : Bytes := es.map fun e ↦ UInt8.ofNat (eNat e)

/-- The digest of the first four scalars, one lane per scalar. -/
def digestOfScalars (es : List E) : Digest256 :=
  Vector.ofFn fun i : Fin 4 ↦ UInt64.ofNat (eNat (es.getD i 0))

/-- The scalars of bytes, one per byte. -/
def bytesScalars (b : Bytes) : List E := b.map fun x ↦ natE x.toNat

/-- The scalars of a digest, one per lane. -/
def digestScalars (d : Digest256) : List E := d.toList.map fun u ↦ natE u.toNat

theorem bytesOfScalars_bytesScalars (b : Bytes) : bytesOfScalars (bytesScalars b) = b := by
  simp only [bytesOfScalars, bytesScalars, List.map_map]
  conv_rhs => rw [← List.map_id b]
  refine List.map_congr_left fun x _ ↦ ?_
  simp only [Function.comp_apply, id_eq]
  rw [eNat_natE (lt_trans x.toNat_lt (by norm_num)), UInt8.ofNat_toNat]

theorem length_digestScalars (d : Digest256) : (digestScalars d).length = 4 := by
  simp [digestScalars]

theorem digestOfScalars_digestScalars (d : Digest256) : digestOfScalars (digestScalars d) = d := by
  ext i hi
  have hl : i < d.toList.length := by simpa using hi
  have hget : (digestScalars d).getD i 0 = natE d[i].toNat := by
    rw [digestScalars, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl,
      Option.map_some, Option.getD_some, Vector.getElem_toList]
  rw [digestOfScalars, Vector.getElem_ofFn, hget, eNat_natE (UInt64.toNat_lt _),
    UInt64.ofNat_toNat]

/-! ## The root of a statement -/

variable {X : Type} (σ : Seeding X)

theorem Seeding.length_lt (hσ : σ.Valid) (x : X) : (σ.ivPreimage x).length < 2 ^ 64 :=
  lt_of_le_of_lt (hσ.short x) (by norm_num)

/-- **The scalars of a statement**: its IV's preimage's length, the preimage's bytes, and the
public digest's lanes. -/
def Seeding.stmtScalars (x : X) : List E :=
  natE (σ.ivPreimage x).length ::
    (bytesScalars (σ.ivPreimage x) ++ digestScalars (σ.publicDigest x))

/-- **The root of a statement**: the history of its reads. -/
def Seeding.stmtHistory (x : X) : List Ev := (σ.stmtScalars x).map Ev.read

open Classical in
/-- The program of the statement of IV preimage `b` and public digest `d`; `fail` if none. -/
noncomputable def Seeding.programOf (program : X → VerifierProgram Bool) (b : Bytes)
    (d : Digest256) : VerifierProgram Bool :=
  if h : ∃ x, σ.ivPreimage x = b ∧ σ.publicDigest x = d then program h.choose else .fail

/-- **The verifier program of every statement**: the length of the IV's preimage, its bytes and
the public digest's lanes, read as scalars, then the program of the statement they name. -/
noncomputable def Seeding.anyProgram (program : X → VerifierProgram Bool) : VerifierProgram Bool :=
  .read fun e ↦ readEs (eNat e) fun bs ↦ readEs 4 fun ds ↦
    σ.programOf program (bytesOfScalars bs) (digestOfScalars ds)

variable (program : X → VerifierProgram Bool)

theorem Seeding.programOf_self (hσ : σ.Valid) (x : X) :
    σ.programOf program (σ.ivPreimage x) (σ.publicDigest x) = program x := by
  unfold Seeding.programOf
  split
  · rename_i h
    exact congrArg program (hσ.injective _ _ h.choose_spec.1 h.choose_spec.2)
  · rename_i h
    exact absurd ⟨x, rfl, rfl⟩ h

/-- **The root of a statement leads to the statement's program.** -/
theorem Seeding.after_stmtHistory (hσ : σ.Valid) (x : X) :
    (σ.anyProgram program).after (σ.stmtHistory x) = some (program x) := by
  simp only [Seeding.stmtHistory, Seeding.stmtScalars, List.map_cons, List.map_append,
    Seeding.anyProgram, VerifierProgram.after, eNat_natE (σ.length_lt hσ x)]
  have hb : (σ.ivPreimage x).length = (bytesScalars (σ.ivPreimage x)).length := by
    simp [bytesScalars]
  rw [hb, after_readEs, ← List.append_nil ((digestScalars (σ.publicDigest x)).map Ev.read),
    ← length_digestScalars (σ.publicDigest x), after_readEs, bytesOfScalars_bytesScalars,
    digestOfScalars_digestScalars, σ.programOf_self program hσ x]
  cases program x <;> rfl

theorem Seeding.nodeAt_stmtHistory (hσ : σ.Valid) (x : X) :
    nodeAt (σ.anyProgram program) (σ.stmtHistory x) = program x := by
  simp [nodeAt, σ.after_stmtHistory program hσ x]

theorem Seeding.commits_stmtHistory (x : X) : commits (σ.stmtHistory x) = [] :=
  commits_map_read _

theorem Seeding.stmtHistory_ne_nil (x : X) : σ.stmtHistory x ≠ [] := by
  simp [Seeding.stmtHistory, Seeding.stmtScalars]

/-- A statement's root is a root of `anyProgram`. -/
theorem Seeding.rootOk_stmtHistory (hσ : σ.Valid) (x : X) :
    RootOk (σ.anyProgram program) (σ.stmtHistory x) := by
  have ha := σ.after_stmtHistory program hσ x
  exact ⟨reachable_of_after_reads _ ha, boundary_map_read (by simp [Seeding.stmtScalars]),
    grindBits_map_read _, commits_map_read _, by simp [ha]⟩

theorem Seeding.length_stmtHistory (x : X) :
    (σ.stmtHistory x).length = (σ.ivPreimage x).length + 5 := by
  simp [Seeding.stmtHistory, Seeding.stmtScalars, bytesScalars, length_digestScalars]

/-- **Roots are prefix-free**: two roots on one history are one statement's. -/
theorem Seeding.eq_of_prefix (hσ : σ.Valid) {x x' : X} {h : List Ev}
    (hx : σ.stmtHistory x <+: h) (hx' : σ.stmtHistory x' <+: h) : x = x' := by
  -- The first read gives the preimage's length, so the roots have one length.
  have hhead : ∀ {y y' : X}, σ.stmtHistory y <+: σ.stmtHistory y' →
      (σ.ivPreimage y).length = (σ.ivPreimage y').length := by
    intro y y' hp
    have h0 := hp.getElem (i := 0) (by simp [Seeding.length_stmtHistory])
    simp only [Seeding.stmtHistory, Seeding.stmtScalars, List.map_cons, List.getElem_cons_zero,
      Ev.read.injEq] at h0
    have := congrArg eNat h0
    rwa [eNat_natE (σ.length_lt hσ y), eNat_natE (σ.length_lt hσ y')] at this
  have heq : σ.stmtHistory x = σ.stmtHistory x' := by
    rcases List.prefix_or_prefix_of_prefix hx hx' with hp | hp
    · exact hp.eq_of_length (by rw [σ.length_stmtHistory, σ.length_stmtHistory, hhead hp])
    · exact (hp.eq_of_length (by rw [σ.length_stmtHistory, σ.length_stmtHistory, hhead hp])).symm
  have hs : σ.stmtScalars x = σ.stmtScalars x' :=
    List.map_injective_iff.mpr (fun a b h ↦ Ev.read.inj h) heq
  simp only [Seeding.stmtScalars, List.cons.injEq] at hs
  obtain ⟨-, hs⟩ := hs
  obtain ⟨hb, hd⟩ := List.append_inj hs (by
    simp only [bytesScalars, List.length_map]
    exact hhead ⟨[], by rw [List.append_nil, heq]⟩)
  have hb' := congrArg bytesOfScalars hb
  have hd' := congrArg digestOfScalars hd
  rw [bytesOfScalars_bytesScalars, bytesOfScalars_bytesScalars] at hb'
  rw [digestOfScalars_digestScalars, digestOfScalars_digestScalars] at hd'
  exact hσ.injective x x' hb' hd'

/-! ## The seedings -/

/-- The public digest of a seeding's permutation input: its lanes `4 … 7`. -/
def seedDigest (t : KeccakState) : Digest256 :=
  #v[Keccak.lane t 4, Keccak.lane t 5, Keccak.lane t 6, Keccak.lane t 7]

theorem seedDigest_seedInput (iv pd : Digest256) : seedDigest (seedInput iv pd) = pd := by
  ext i hi
  simp only [seedDigest]
  interval_cases i <;> simp [seedInput, lane_ofFn]

/-- **The seedings of the statements** of a valid seeding: the statement's seeding (the IV, the
hash of its preimage, then the permutation of the IV and the public digest) and root. The IV is
the permutation input's first four lanes. -/
def Seeding.toSeeds (hσ : σ.Valid) : Rom.Seeds X where
  seed := σ.toSeed
  root := σ.stmtHistory
  offs := []
  refs x ds hds i hi := by
    have hds1 : ds.length = 1 := hds
    have hd0 : ds.getD 0 default = ds[0] := by simp [List.getD_eq_getElem?_getD, hds1]
    rw [hds1] at hi
    interval_cases i
    left
    show laneDigest (seedInput (ds.getD 0 default) (σ.publicDigest x)) = ds[0]
    rw [laneDigest_seedInput, hd0]
  cap0 x ds := capOf_seedInput _ _
  inj H hH x x' ds ds' ha ha' he := by
    have hl : ds.length = 1 := ha.1
    have hl' : ds'.length = 1 := ha'.1
    have hiv : ds.getD 0 default = ds'.getD 0 default := by
      have := congrArg laneDigest he
      simpa [Seeding.toSeed, laneDigest_seedInput] using this
    have hpd : σ.publicDigest x = σ.publicDigest x' := by
      have := congrArg seedDigest he
      simpa [Seeding.toSeed, seedDigest_seedInput] using this
    obtain ⟨f0, hf0, hH0⟩ := ha.2 0 (by omega)
    obtain ⟨f0', hf0', hH0'⟩ := ha'.2 0 (by omega)
    simp only [Seeding.toSeed, List.getElem?_cons_zero, Option.some.injEq] at hf0 hf0'
    subst hf0 hf0'
    have e0 : ds[0] = ds'[0] := by
      simpa [List.getD_eq_getElem?_getD, hl, hl'] using hiv
    rw [e0] at hH0
    exact hσ.injective x x' (hH _ _ _ hH0 hH0') hpd

/-- The verifier of the statement and proof `z` is the statement's seeded verifier. -/
theorem Seeding.verifierFam_anyProgram (hσ : σ.Valid) (z : X × Proof) :
    verifierFam (σ.toSeeds hσ) (σ.anyProgram program) z =
      verifierComp (σ.toSeed z.1) (program z.1) z.2 := by
  simp only [verifierFam, Seeding.toSeeds, σ.nodeAt_stmtHistory program hσ]

/-- A read, then programs whose commitments' rows fit, has commitments whose rows fit. -/
theorem rowsFit_read {k : E → VerifierProgram Bool} (hk : ∀ x, RowsFit (k x)) :
    RowsFit (.read k) := by
  intro h ht w r k' ha
  rcases h with _ | ⟨e, h⟩
  · simp [VerifierProgram.after] at ha
  · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    exact hk _ h ht w r k' ha

/-- Failing commits nothing. -/
theorem rowsFit_fail : RowsFit (.fail : VerifierProgram Bool) := by
  intro h ht w r k ha
  rcases h with _ | ⟨e, h⟩ <;> simp [VerifierProgram.after] at ha

/-- Reading scalars, then programs whose commitments' rows fit. -/
theorem rowsFit_readEs : ∀ (n : ℕ) {k : List E → VerifierProgram Bool},
    (∀ es, RowsFit (k es)) → RowsFit (readEs n k)
  | 0, _, hk => hk []
  | n + 1, k, hk => rowsFit_read fun e ↦ rowsFit_readEs n (k := fun es ↦ k (e :: es)) fun _ ↦ hk _

/-- **The rows of every statement's program fit, so do `anyProgram`'s.** -/
theorem Seeding.rowsFit_anyProgram (hfit : ∀ x, RowsFit (program x)) :
    RowsFit (σ.anyProgram program) :=
  rowsFit_read fun _ ↦ rowsFit_readEs _ fun _ ↦ rowsFit_readEs _ fun _ ↦ by
    unfold Seeding.programOf
    split
    exacts [hfit _, rowsFit_fail]

/-! ## The certificate -/

variable {G : X → List Ev → Prop} (C : ∀ x, CertG (program x) (G x))

/-- **The invalid state for every statement**: past a statement's root, its certificate's
invalid state on the rest. -/
def Seeding.anyInvalid (h : List Ev) : Prop :=
  ∃ x, σ.stmtHistory x <+: h ∧ (C x).Invalid (h.drop (σ.stmtHistory x).length)

open Classical in
/-- The escape bound for every statement: its certificate's past its root, `0` elsewhere. -/
noncomputable def Seeding.anyε (h : List Ev) : ℝ≥0∞ :=
  if hx : ∃ x, σ.stmtHistory x <+: h then
    (C hx.choose).ε (h.drop (σ.stmtHistory hx.choose).length)
  else 0

/-- **A good run of some statement**: past a statement's root, a good run of its program. -/
def Seeding.anyG (G : X → List Ev → Prop) (h : List Ev) : Prop :=
  ∃ x h', h = σ.stmtHistory x ++ h' ∧ G x h'

theorem Seeding.anyInvalid_iff (hσ : σ.Valid) (x : X) (h' : List Ev) :
    σ.anyInvalid program C (σ.stmtHistory x ++ h') ↔ (C x).Invalid h' := by
  constructor
  · rintro ⟨x', hx', hD⟩
    obtain rfl := σ.eq_of_prefix hσ hx' (List.prefix_append _ _)
    simpa using hD
  · intro hD
    exact ⟨x, List.prefix_append _ _, by simpa using hD⟩

theorem Seeding.anyε_eq (hσ : σ.Valid) (x : X) (h' : List Ev) :
    σ.anyε program C (σ.stmtHistory x ++ h') = (C x).ε h' := by
  unfold Seeding.anyε
  split
  · rename_i hx
    rw [σ.eq_of_prefix hσ hx.choose_spec (List.prefix_append _ _)]
    simp
  · rename_i hx
    exact absurd ⟨x, List.prefix_append _ _⟩ hx

/-- An invalid history is past a root. -/
theorem Seeding.anyInvalid_split {h : List Ev} (hD : σ.anyInvalid program C h) :
    ∃ x h', h = σ.stmtHistory x ++ h' ∧ (C x).Invalid h' := by
  obtain ⟨x, ⟨h', rfl⟩, hD⟩ := hD
  exact ⟨x, h', rfl, by simpa using hD⟩

/-- **The certificate of every statement**, for a valid seeding. -/
noncomputable def Seeding.anyCert (hσ : σ.Valid) : CertG (σ.anyProgram program) (σ.anyG G) where
  Invalid := σ.anyInvalid program C
  ε := σ.anyε program C
  read := by
    intro h k e hr ha hD
    obtain ⟨x, h', rfl, hDx⟩ := σ.anyInvalid_split program C hD
    have hax := σ.after_stmtHistory program hσ x
    rw [List.append_assoc, σ.anyInvalid_iff program C hσ]
    exact (C x).read e (reachable_drop hax (σ.commits_stmtHistory x) hr h' rfl)
      (by rwa [after_drop hax] at ha) hDx
  grind := by
    intro h b k hr ha hD
    obtain ⟨x, h', rfl, hDx⟩ := σ.anyInvalid_split program C hD
    have hax := σ.after_stmtHistory program hσ x
    rw [List.append_assoc, σ.anyInvalid_iff program C hσ]
    exact (C x).grind (reachable_drop hax (σ.commits_stmtHistory x) hr h' rfl)
      (by rwa [after_drop hax] at ha) hDx
  commit := by
    intro h ht w r k word hr ha hw hD
    obtain ⟨x, h', rfl, hDx⟩ := σ.anyInvalid_split program C hD
    have hax := σ.after_stmtHistory program hσ x
    rw [List.append_assoc, σ.anyInvalid_iff program C hσ]
    exact (C x).commit word (reachable_drop hax (σ.commits_stmtHistory x) hr h' rfl)
      (by rwa [after_drop hax] at ha) hw hDx
  group := by
    intro h p hr hb ha hp hD
    obtain ⟨x, h', rfl, hDx⟩ := σ.anyInvalid_split program C hD
    have hax := σ.after_stmtHistory program hσ x
    rw [esc_drop (h₀ := σ.stmtHistory x) (σ.commits_stmtHistory x) (σ.anyInvalid_iff program C hσ x),
      σ.anyε_eq program C hσ]
    exact (C x).group (reachable_drop hax (σ.commits_stmtHistory x) hr h' rfl)
      (boundary_drop hb) (by rwa [after_drop hax] at ha) hp hDx
  final := by
    intro h hr ha hD
    obtain ⟨x, h', rfl, hDx⟩ := σ.anyInvalid_split program C hD
    have hax := σ.after_stmtHistory program hσ x
    exact ⟨x, h', rfl, (C x).final (reachable_drop hax (σ.commits_stmtHistory x) hr h' rfl)
      (by rwa [after_drop hax] at ha) hDx⟩

theorem Seeding.grindBits_stmt (x : X) (h' : List Ev) :
    grindBits (σ.stmtHistory x ++ h') = grindBits h' := by
  rcases List.eq_nil_or_concat h' with rfl | ⟨h'', e, rfl⟩
  · rw [List.append_nil]; exact grindBits_map_read _
  · rw [List.concat_eq_append, ← List.append_assoc]
    simp [grindBits]

/-- **The certificate's bound**: if every statement's escape bounds, discounted by the proof of
work before their group, are at most `ε`, so are the certificate's. -/
theorem Seeding.anyCert_bound (hσ : σ.Valid) {ε : ℝ≥0∞}
    (hC : ∀ x h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (C x).ε h ≤ ε) (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (σ.anyCert program C hσ).ε h ≤ ε := by
  by_cases hx : ∃ x, σ.stmtHistory x <+: h
  · obtain ⟨x, h', rfl⟩ : ∃ x h', h = σ.stmtHistory x ++ h' := by
      obtain ⟨x, h', he⟩ := hx
      exact ⟨x, h', he.symm⟩
    show _ * σ.anyε program C _ ≤ _
    rw [σ.anyε_eq program C hσ, σ.grindBits_stmt]
    exact hC x h'
  · show _ * σ.anyε program C _ ≤ _
    simp only [Seeding.anyε, hx, ↓reduceDIte, mul_zero, zero_le]

/-! ## From a statement's invalid state to the invalid state for every statement -/

/-- **A statement's invalid state is the invalid state for every statement**: an invalid boundary
prefix of the statement's extracted history is one past its root. -/
theorem Seeding.invalidPrefix_of (hσ : σ.Valid) {x : X} {π : Proof} {c : KeccakCalls.QueryCache}
    (hv : Rom.verify (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t)) (σ.toSeed x) (program x) π =
      some true)
    {h₀ : List Ev}
    (hh₀ : h₀ <+: extractedHistory (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t)) (σ.toSeed x)
      (program x) π)
    (hb : Boundary h₀) (hD : (C x).Invalid h₀) :
    Snark.Rom.InvalidPrefix (σ.anyCert program C hσ) (σ.toSeeds hσ) (x, π) c := by
  refine ⟨σ.stmtHistory x ++ h₀, ?_,
    by show (σ.stmtHistory x).length ≤ _; rw [List.length_append]; omega, ?_,
    (σ.anyInvalid_iff program C hσ x h₀).mpr hD⟩
  · change σ.stmtHistory x ++ h₀ <+: extractedFrom (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t))
      (σ.toSeed x) (nodeAt (σ.anyProgram program) (σ.stmtHistory x)) (σ.stmtHistory x) π
    rw [σ.nodeAt_stmtHistory program hσ, extractedFrom_eq _ _ _ _ _ _ hv]
    exact (List.prefix_append_right_inj _).mpr hh₀
  · rcases List.eq_nil_or_concat h₀ with rfl | ⟨h'', e, rfl⟩
    · rw [List.append_nil]; exact (σ.rootOk_stmtHistory program hσ x).2.1
    · rw [List.concat_eq_append] at hb ⊢
      rw [← List.append_assoc]
      exact boundary_append_of hb

/-- **A statement's run that is not good is not good for every statement.** -/
theorem Seeding.not_anyG_of (hσ : σ.Valid) {x : X} {π : Proof} {c : KeccakCalls.QueryCache}
    (hv : Rom.verify (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t)) (σ.toSeed x) (program x) π =
      some true)
    (hg : ¬ G x (extractedHistory (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t)) (σ.toSeed x)
      (program x) π)) :
    ¬ σ.anyG G (extractedFrom (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t)) (σ.toSeed x)
      (nodeAt (σ.anyProgram program) (σ.stmtHistory x)) (σ.stmtHistory x) π) := by
  rintro ⟨x', h', he, hG⟩
  rw [σ.nodeAt_stmtHistory program hσ, extractedFrom_eq _ _ _ _ _ _ hv] at he
  obtain rfl := σ.eq_of_prefix hσ ⟨_, he.symm⟩ (List.prefix_append _ _)
  rw [List.append_cancel_left he] at hg
  exact hg hG

end
end Snark
