/-
  Zkvm.EndToEnd.Sound.Statements

  Knowledge soundness of the leanVM verifier against an adversary that chooses the statement:
  the program and the public input, together with the proof, after querying the random oracle.
-/

module

public import Zkvm.EndToEnd.Sound.Theorem
public import Zkvm.FiatShamir.WithHash
public import Snark.Rom.Sound
public import Snark.Compiler.Bcs.Runs.Runs
import Zkvm.EndToEnd.Execution
import Snark.Sponge.KeccakHash

/-!
# Soundness for adversarially chosen statements

The deployed verifier seeds its Fiat-Shamir chain with the statement: the bytecode's hash, then
the IV around it, then the public input (`leanVmSeed`), and runs `leanVmProgram bytecode
publicInput` from that seed. The random-oracle theorem (`romSound`) takes a family of seedings
(`Seeds`), one per statement, and a single verifier program with one invalid-state certificate; the
family's seeds put the program at the statement's root history.

* **The program of every statement** (`anyProgram`): read the bytecode's length and words and
  the public input's four lanes, as scalars, then run the leanVM verifier program of that
  bytecode and public input. The root of a statement is its history of reads (`stmtHistory`),
  at which `anyProgram` is the statement's verifier program (`after_stmtHistory`). The reads
  are never absorbed: they only index the statement in the program.
* **The seedings** (`leanVmSeeds`): the statement's seeding and root. Its one hash answer, the
  IV, is carried in the permutation input's first lanes, the permutation input has zero capacity,
  and, computed through answers without collisions, names the statement, because the IV's
  preimage is the version tag then the bytecode's words, which name the program
  (`bytecodeWords_injective`), and the digest names the public input (`publicDigest_injective`).
* **The certificate** (`anyCert`): past a statement's root, the invalid state of `stmtCert` of that
  statement on the rest of the history. Roots are prefix-free (`stmt_eq_of_prefix`), so the
  history names the statement and every obligation is `stmtCert`'s.

`leanVm_knowledge` and `leanVm_execution` state knowledge soundness for an adversary of `QA`
queries that outputs a statement and a proof: with `N = QA + 13776`, the verifier accepts while
the extractor finds no witness of the adversary's statement with probability at most
`N · (2^-125 + 5N / 2^256)`, against the stacked opening's interface `O`.
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open Common

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol Iop Snark Common
  Common.Parameters
open LeanVM.Protocol.Compile _root_.Pcs Snark.Rom LeanVM.Protocol.Verifier Common.Transcript
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front Snark.Gadgets
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest publicDigest_injective)
open Common.KeccakHash Snark.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumeration of `Digest256` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest

/-! ## The statements and their program -/

/-- A statement: a program and a public input. -/
abbrev Statement : Type := LeanIsaProgram × PublicInput

/-- A word as a scalar: its first limb. -/
def wordE (k : K) : E := E.ofLimbs k 0

/-- The value of a word, as a natural number. -/
def kNat (k : K) : ℕ := k.toBitVec.toNat

/-- Read `n` words, one per scalar's first limb, then continue with them. -/
def readWords : ℕ → (List K → VerifierProgram Bool) → VerifierProgram Bool
  | 0, k => k []
  | n + 1, k => .read fun e ↦ readWords n fun ws ↦ k (e.limb 0 :: ws)

/-- **The verifier program of every statement**: the bytecode's length and words and the
public input's four lanes, read as scalars, then the leanVM verifier program of that bytecode and
public input. -/
def anyProgram : VerifierProgram Bool :=
  .read fun n ↦ readWords (kNat (n.limb 0)) fun ws ↦ readWords 4 fun ls ↦
    leanVmVerifierProgram ws (publicInputDigest ⟨fun i ↦ ls.getD i 0⟩)

/-- The scalars of a statement: the bytecode's length and words, and the public input's lanes. -/
def stmtScalars (x : Statement) : List E :=
  wordE (K.ofBits (bytecodeWords x.1).length) ::
    ((bytecodeWords x.1).map wordE ++ (List.ofFn x.2.lanes).map wordE)

/-- **The root of a statement**: the history of its reads. -/
def stmtHistory (x : Statement) : List Ev := (stmtScalars x).map Ev.read

theorem limb_wordE (k : K) : (wordE k).limb 0 = k := by simp [wordE]

theorem after_readWords (k : List K → VerifierProgram Bool) :
    ∀ (ws : List K) (rest : List Ev),
      (readWords ws.length k).after ((ws.map wordE).map Ev.read ++ rest) = (k ws).after rest
  | [], rest => rfl
  | w :: ws, rest => by
    simp only [List.length_cons, readWords, List.map_cons, List.cons_append, VerifierProgram.after]
    rw [limb_wordE]
    exact after_readWords (fun ws' ↦ k (w :: ws')) ws rest

theorem after_readWords' (k : List K → VerifierProgram Bool) {n : ℕ} (ws : List K) (hn :
    ws.length = n)
    (rest : List Ev) :
    (readWords n k).after ((ws.map wordE).map Ev.read ++ rest) = (k ws).after rest := by
  subst hn
  exact after_readWords k ws rest

theorem kNat_ofBits {n : ℕ} (hn : n < 2 ^ 64) : kNat (K.ofBits n) = n := by
  change (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem length_bytecodeWords_lt (prog : LeanIsaProgram) : (bytecodeWords prog).length < 2 ^ 64 := by
  rw [length_bytecodeWords]
  have := prog.logSize_le
  unfold maxLogBytecode at this
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- **The root of a statement leads to the statement's verifier program.** -/
theorem after_stmtHistory (x : Statement) :
    anyProgram.after (stmtHistory x) =
      some (leanVmVerifierProgram (bytecodeWords x.1) (publicInputDigest x.2)) := by
  simp only [stmtHistory, stmtScalars, List.map_cons, anyProgram, VerifierProgram.after, limb_wordE,
    kNat_ofBits (length_bytecodeWords_lt x.1), List.map_append]
  rw [after_readWords]
  rw [← List.append_nil ((List.map Ev.read (List.map wordE (List.ofFn x.2.lanes)))),
    after_readWords' _ _ List.length_ofFn]
  have hpi : (⟨fun i ↦ (List.ofFn x.2.lanes).getD i 0⟩ : PublicInput) = x.2 := by
    obtain ⟨lanes⟩ := x.2
    congr 1
    funext i
    fin_cases i <;> simp
  rw [hpi]
  rfl

theorem nodeAt_stmtHistory (x : Statement) :
    nodeAt anyProgram (stmtHistory x) = leanVmVerifierProgram (bytecodeWords x.1) (publicInputDigest
        x.2) := by
  simp [nodeAt, after_stmtHistory]

theorem commits_stmtHistory (x : Statement) : commits (stmtHistory x) = [] :=
  commits_map_read _

/-- A statement's root is a root of `anyProgram`. -/
theorem rootOk_stmtHistory (x : Statement) : RootOk anyProgram (stmtHistory x) := by
  have ha := after_stmtHistory x
  exact ⟨reachable_of_after_reads _ ha, boundary_map_read (by simp [stmtScalars]),
    grindBits_map_read _, commits_map_read _, by simp [ha]⟩

/-- Reading words, then a program whose commitments carry rows that fit. -/
theorem rows_readWords {Q : Bool → Prop} : ∀ (n : ℕ) (k : List K → VerifierProgram Bool),
    (∀ ws, Pcs.Whir.Sound.Rows Q (k ws)) → Pcs.Whir.Sound.Rows Q (readWords n k)
  | 0, _, h => h []
  | n + 1, _, h => fun _ ↦ rows_readWords n _ fun _ ↦ h _

/-- **The rows of `anyProgram`'s commitments fit their leaves.** -/
theorem rowsFit_anyProgram : RowsFit anyProgram :=
  Pcs.Whir.Sound.Rows.rowsFit (Q := fun _ ↦ True) fun _ ↦ rows_readWords _ _ fun _ ↦ rows_readWords _ _ fun _ ↦
    rows_leanVmProgram _ _

theorem wordE_injective : Function.Injective wordE := fun a b h ↦ by
  rw [← limb_wordE a, ← limb_wordE b, h]

theorem ofBits_injective {n m : ℕ} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64)
    (h : K.ofBits n = K.ofBits m) : n = m := by
  rw [← kNat_ofBits hn, ← kNat_ofBits hm, h]

theorem length_stmtHistory (x : Statement) :
    (stmtHistory x).length = (bytecodeWords x.1).length + 5 := by
  simp [stmtHistory, stmtScalars]

/-- **Roots are prefix-free**: two roots on one history are one statement's. -/
theorem stmt_eq_of_prefix {x x' : Statement} {h : List Ev} (hx : stmtHistory x <+: h)
    (hx' : stmtHistory x' <+: h) : x = x' := by
  -- The first read gives the bytecode's length, so the roots have one length.
  have hhead : ∀ {y y' : Statement}, stmtHistory y <+: stmtHistory y' →
      (bytecodeWords y.1).length = (bytecodeWords y'.1).length := by
    intro y y' hp
    have h0 := hp.getElem (i := 0) (by simp [length_stmtHistory])
    simp only [stmtHistory, stmtScalars, List.map_cons, List.getElem_cons_zero,
      Ev.read.injEq] at h0
    exact ofBits_injective (length_bytecodeWords_lt _) (length_bytecodeWords_lt _)
      (wordE_injective h0)
  have heq : stmtHistory x = stmtHistory x' := by
    rcases List.prefix_or_prefix_of_prefix hx hx' with hp | hp
    · exact hp.eq_of_length (by rw [length_stmtHistory, length_stmtHistory, hhead hp])
    · exact (hp.eq_of_length (by rw [length_stmtHistory, length_stmtHistory, hhead hp])).symm
  have hs : stmtScalars x = stmtScalars x' :=
    List.map_injective_iff.mpr (fun a b h ↦ Ev.read.inj h) heq
  simp only [stmtScalars, List.cons.injEq] at hs
  obtain ⟨hl, hs⟩ := hs
  have hlen : (bytecodeWords x.1).length = (bytecodeWords x'.1).length :=
    ofBits_injective (length_bytecodeWords_lt _) (length_bytecodeWords_lt _) (wordE_injective hl)
  obtain ⟨hw, hp⟩ := List.append_inj hs (by simp [hlen])
  have hw' := List.map_injective_iff.mpr wordE_injective hw
  have hp' := List.map_injective_iff.mpr wordE_injective hp
  obtain ⟨prog, input⟩ := x
  obtain ⟨prog', input'⟩ := x'
  have h1 := bytecodeWords_injective hw'
  have h2 : input = input' := by
    obtain ⟨l⟩ := input
    obtain ⟨l'⟩ := input'
    congr 1
    exact List.ofFn_injective hp'
  exact Prod.ext h1 h2

/-! ## The seedings -/

theorem length_flatMap_kBytes (ws : List K) : (ws.flatMap K.toBytes).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [List.flatMap_cons, kBytes_length, ih]; ring

/-- The public digest of a seeding's permutation input: its lanes `4 … 7`. -/
def pdOf (t : KeccakState) : Digest256 :=
  #v[Keccak.lane t 4, Keccak.lane t 5, Keccak.lane t 6, Keccak.lane t 7]

theorem pdOf_seedInput (iv pd : Digest256) : pdOf (seedInput iv pd) = pd := by
  ext i hi
  simp only [pdOf]
  interval_cases i <;> simp [seedInput, Rom.lane_ofFn]

/-- The leanVM seeding has one hash step, the IV's. -/
theorem length_leanVmSeed_hs (bytecode : List K) (pd : Digest256) :
    (leanVmSeed bytecode pd).hs.length = 1 := rfl

/-- **The seedings of the statements**: the statement's seeding (the IV, the hash of the version
tag and the bytecode, then the permutation of the IV and the public digest) and root. The IV is
the permutation input's first four lanes. -/
def leanVmSeeds : Seeds Statement where
  seed x := leanVmSeed (bytecodeWords x.1) (publicInputDigest x.2)
  root := stmtHistory
  offs := []
  refs x ds hds i hi := by
    rw [length_leanVmSeed_hs] at hds
    have hd0 : ds.getD 0 default = ds[0] := by simp [List.getD_eq_getElem?_getD, hds]
    rw [hds] at hi
    interval_cases i
    left
    show laneDigest (seedInput (ds.getD 0 default) (publicInputDigest x.2)) = ds[0]
    rw [laneDigest_seedInput, hd0]
  cap0 x ds := capOf_seedInput _ _
  inj H hH x x' ds ds' ha ha' he := by
    have hl : ds.length = 1 := ha.1
    have hl' : ds'.length = 1 := ha'.1
    have hiv : ds.getD 0 default = ds'.getD 0 default := by
      have := congrArg laneDigest he
      simpa [leanVmSeed, laneDigest_seedInput] using this
    have hpd : publicInputDigest x.2 = publicInputDigest x'.2 := by
      have := congrArg pdOf he
      simpa [leanVmSeed, pdOf_seedInput] using this
    obtain ⟨f0, hf0, hH0⟩ := ha.2 0 (by omega)
    obtain ⟨f0', hf0', hH0'⟩ := ha'.2 0 (by omega)
    simp only [leanVmSeed, List.getElem?_cons_zero, Option.some.injEq] at hf0 hf0'
    subst hf0 hf0'
    have e0 : ds[0] = ds'[0] := by
      simpa [List.getD_eq_getElem?_getD, hl, hl'] using hiv
    rw [e0] at hH0
    have hb := List.append_cancel_left (hH _ _ _ hH0 hH0')
    have hlen : (bytecodeWords x.1).length = (bytecodeWords x'.1).length := by
      have := congrArg List.length hb
      rw [length_flatMap_kBytes, length_flatMap_kBytes] at this
      omega
    have hw := bytecodeWords_injective (flatMap_kBytes_inj hlen hb)
    exact Prod.ext hw (publicDigest_injective hpd)

/-! ## The certificate -/

variable (O : OpeningIface)

/-- **The invalid state for every statement**: past a statement's root, its certificate's invalid
state on the rest. -/
def anyInvalid (h : List Ev) : Prop :=
  ∃ x, stmtHistory x <+: h ∧ (stmtCert O x.1 x.2).Invalid (h.drop (stmtHistory x).length)

open Classical in
/-- The escape bound for every statement: its certificate's past its root, `0` elsewhere. -/
noncomputable def anyε (h : List Ev) : ℝ≥0∞ :=
  if hx : ∃ x, stmtHistory x <+: h then
    (stmtCert O hx.choose.1 hx.choose.2).ε (h.drop (stmtHistory hx.choose).length)
  else 0

theorem anyInvalid_iff (x : Statement) (h' : List Ev) :
    anyInvalid O (stmtHistory x ++ h') ↔ (stmtCert O x.1 x.2).Invalid h' := by
  constructor
  · rintro ⟨x', hx', hD⟩
    obtain rfl := stmt_eq_of_prefix hx' (List.prefix_append _ _)
    simpa using hD
  · intro hD
    exact ⟨x, List.prefix_append _ _, by simpa using hD⟩

theorem anyε_eq (x : Statement) (h' : List Ev) :
    anyε O (stmtHistory x ++ h') = (stmtCert O x.1 x.2).ε h' := by
  unfold anyε
  split
  · rename_i hx
    rw [stmt_eq_of_prefix hx.choose_spec (List.prefix_append _ _)]
    simp
  · rename_i hx
    exact absurd ⟨x, List.prefix_append _ _⟩ hx

/-- A history in an invalid state is past a root. -/
theorem anyInvalid_split {h : List Ev} (hD : anyInvalid O h) :
    ∃ x h', h = stmtHistory x ++ h' ∧ (stmtCert O x.1 x.2).Invalid h' := by
  obtain ⟨x, ⟨h', rfl⟩, hD⟩ := hD
  exact ⟨x, h', rfl, by simpa using hD⟩

/-- **A good run of some statement**: past a statement's root, a good run of its verifier. -/
def anyG (h : List Ev) : Prop :=
  ∃ x h', h = stmtHistory x ++ h' ∧ stmtG O x.1 x.2 h'

/-- **The certificate of every statement.** -/
noncomputable def anyCert : CertG anyProgram (anyG O) where
  Invalid := anyInvalid O
  ε := anyε O
  read := by
    intro h k e hr ha hD
    obtain ⟨x, h', rfl, hDx⟩ := anyInvalid_split O hD
    have hax := after_stmtHistory x
    rw [List.append_assoc, anyInvalid_iff]
    exact (stmtCert O x.1 x.2).read e
      (reachable_drop hax (commits_stmtHistory x) hr h' rfl) (by rwa [after_drop hax] at ha) hDx
  grind := by
    intro h b k hr ha hD
    obtain ⟨x, h', rfl, hDx⟩ := anyInvalid_split O hD
    have hax := after_stmtHistory x
    rw [List.append_assoc, anyInvalid_iff]
    exact (stmtCert O x.1 x.2).grind
      (reachable_drop hax (commits_stmtHistory x) hr h' rfl) (by rwa [after_drop hax] at ha) hDx
  commit := by
    intro h ht w r k word hr ha hw hD
    obtain ⟨x, h', rfl, hDx⟩ := anyInvalid_split O hD
    have hax := after_stmtHistory x
    rw [List.append_assoc, anyInvalid_iff]
    exact (stmtCert O x.1 x.2).commit word
      (reachable_drop hax (commits_stmtHistory x) hr h' rfl) (by rwa [after_drop hax] at ha) hw hDx
  group := by
    intro h p hr hb ha hp hD
    obtain ⟨x, h', rfl, hDx⟩ := anyInvalid_split O hD
    have hax := after_stmtHistory x
    rw [esc_drop (h₀ := stmtHistory x) (commits_stmtHistory x) (anyInvalid_iff O x), anyε_eq]
    exact (stmtCert O x.1 x.2).group (reachable_drop hax (commits_stmtHistory x) hr h' rfl)
      (boundary_drop hb) (by rwa [after_drop hax] at ha) hp hDx
  final := by
    intro h hr ha hD
    obtain ⟨x, h', rfl, hDx⟩ := anyInvalid_split O hD
    have hax := after_stmtHistory x
    exact ⟨x, h', rfl, (stmtCert O x.1 x.2).final
      (reachable_drop hax (commits_stmtHistory x) hr h' rfl) (by rwa [after_drop hax] at ha) hDx⟩

theorem grindBits_stmt (x : Statement) (h' : List Ev) :
    grindBits (stmtHistory x ++ h') = grindBits h' := by
  rcases List.eq_nil_or_concat h' with rfl | ⟨h'', e, rfl⟩
  · rw [List.append_nil]; exact grindBits_map_read _
  · rw [List.concat_eq_append, ← List.append_assoc]
    simp [grindBits]

/-- **The certificate's bound**: every escape bound, discounted by the proof of work before its
group, is at most `2^-125`. -/
theorem anyCert_bound (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (anyCert O).ε h ≤ εmsg := by
  by_cases hx : ∃ x, stmtHistory x <+: h
  · obtain ⟨x, h', rfl⟩ : ∃ x h', h = stmtHistory x ++ h' := by
      obtain ⟨x, h', he⟩ := hx
      exact ⟨x, h', he.symm⟩
    show _ * anyε O _ ≤ _
    rw [anyε_eq, grindBits_stmt]
    exact stmtCert_bound O x.1 x.2 h'
  · show _ * anyε O _ ≤ _
    simp only [anyε, hx, ↓reduceDIte, mul_zero, zero_le]

/-! ## The verifier of every statement -/

/-- The verifier of the statement and proof `z` is the compiled leanVM verifier. -/
theorem verifierFam_leanVm (z : Statement × Proof) :
    verifierFam leanVmSeeds anyProgram z =
      verifierComp (leanVmSeed (bytecodeWords z.1.1) (publicInputDigest z.1.2))
        (leanVmVerifierProgram (bytecodeWords z.1.1) (publicInputDigest z.1.2)) z.2 := by
  simp only [verifierFam, leanVmSeeds, nodeAt_stmtHistory]

theorem isTotalQueryBound_leanVmFam (z : Statement × Proof) :
    IsTotalQueryBound (verifierFam leanVmSeeds anyProgram z) leanVmQueryBound := by
  rw [verifierFam_leanVm]
  exact isTotalQueryBound_leanVm _ _ _

/-! ## From a statement's invalid state to the invalid state for every statement -/

/-- **A statement's invalid state is the invalid state for every statement.** -/
theorem invalidPrefix_of_invalidPrefixRun {x : Statement} {π : Proof} {c : KeccakCalls.QueryCache}
    (hv : Rom.verify (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t))
      (leanVmSeed (bytecodeWords x.1) (publicInputDigest x.2))
      (leanVmVerifierProgram (bytecodeWords x.1) (publicInputDigest x.2)) π = some true)
    (hd : InvalidPrefixRun (stmtCert O x.1 x.2) (leanVmSeed (bytecodeWords x.1) (publicInputDigest x.2)) π
      c) :
    InvalidPrefix (anyCert O) leanVmSeeds (x, π) c := by
  obtain ⟨h₀, hh₀, hb, hD⟩ := hd
  refine ⟨stmtHistory x ++ h₀, ?_,
    by show (stmtHistory x).length ≤ _; rw [List.length_append]; omega, ?_,
    (anyInvalid_iff O x h₀).mpr hD⟩
  · change stmtHistory x ++ h₀ <+: extractedFrom (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t))
      (leanVmSeed (bytecodeWords x.1) (publicInputDigest x.2)) (nodeAt anyProgram (stmtHistory x))
      (stmtHistory x) π
    rw [nodeAt_stmtHistory, extractedFrom_eq _ _ _ _ _ _ hv]
    exact (List.prefix_append_right_inj _).mpr hh₀
  · rcases List.eq_nil_or_concat h₀ with rfl | ⟨h'', e, rfl⟩
    · rw [List.append_nil]; exact (rootOk_stmtHistory x).2.1
    · rw [List.concat_eq_append] at hb ⊢
      rw [← List.append_assoc]
      exact boundary_append_of hb

/-- **A statement's run that is not good is not good for every statement.** -/
theorem not_anyG_of {x : Statement} {π : Proof} {c : KeccakCalls.QueryCache}
    (hv : Rom.verify (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t))
      (leanVmSeed (bytecodeWords x.1) (publicInputDigest x.2))
      (leanVmVerifierProgram (bytecodeWords x.1) (publicInputDigest x.2)) π = some true)
    (hg : ¬ stmtG O x.1 x.2 (extractedHistory (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t))
      (leanVmSeed (bytecodeWords x.1) (publicInputDigest x.2))
      (leanVmVerifierProgram (bytecodeWords x.1) (publicInputDigest x.2)) π)) :
    ¬ anyG O (extractedFrom (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t))
      (leanVmSeed (bytecodeWords x.1) (publicInputDigest x.2)) (nodeAt anyProgram (stmtHistory x))
      (stmtHistory x) π) := by
  rintro ⟨x', h', he, hG⟩
  rw [nodeAt_stmtHistory, extractedFrom_eq _ _ _ _ _ _ hv] at he
  obtain rfl := stmt_eq_of_prefix ⟨_, he.symm⟩ (List.prefix_append _ _)
  rw [List.append_cancel_left he] at hg
  exact hg hG

/-! ## Knowledge soundness for chosen statements -/

/-- **Knowledge soundness for adversarially chosen statements.** An adversary of `QA` queries
that outputs a statement and a proof makes the deployed verifier, with Keccak-256 and Keccak-f
random oracles,
accept while `extractStack` does not extract admissible sizes `s` and a stack satisfying
`(leanIsaInstance prog s).toOracle.Holds input` for the adversary's statement with
probability at most `(QA + 13776) · (2^-125 + failBound leanVmSeeds (QA + 13776))`. -/
theorem leanVm_knowledge (A : OracleComp KeccakCalls (Statement × Proof)) (QA : ℕ)
    (hA : IsTotalQueryBound A QA) :
    Pr{let z ← romExperiment A (verifierFam leanVmSeeds anyProgram)}[z.1.2 = true ∧
      ¬ Extracted O z.1.1.1.1 z.1.1.1.2 z.2 z.1.1.2] ≤
      ((QA + 13776 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 125 + failBound leanVmSeeds (QA + 13776)) := by
  have h := romSound_of_impG anyProgram (anyCert O) leanVmSeeds (fun x ↦ rootOk_stmtHistory x)
    rowsFit_anyProgram εmsg
    (anyCert_bound O) A QA hA leanVmQueryBound isTotalQueryBound_leanVmFam
    (fun z c ↦ ¬ Extracted O z.1.1 z.1.2 c z.2)
    (fun z c hv hb ↦ by
      simp only [leanVmSeeds, nodeAt_stmtHistory] at hv
      obtain ⟨hd, hg⟩ := invalidPrefix_of_not_extracted O z.1.1 z.1.2 hv hb
      exact ⟨invalidPrefix_of_invalidPrefixRun O hv hd, not_anyG_of O hv hg⟩)
  rwa [leanVmQueryBound_eq] at h

/-- **The extracted witness represents a valid execution, for chosen statements.** An adversary
of `QA` queries that outputs a statement and a proof makes the deployed verifier accept, for a
program with well-formed bytecode, while `extractStack` does not extract sizes `s` and a stack
`q` whose witness represents a valid execution of the adversary's program on its public input,
with probability at most `(QA + 13776) · (2^-125 + failBound leanVmSeeds (QA + 13776))`. -/
theorem leanVm_execution (A : OracleComp KeccakCalls (Statement × Proof)) (QA : ℕ)
    (hA : IsTotalQueryBound A QA) :
    Pr{let z ← romExperiment A (verifierFam leanVmSeeds anyProgram)}[z.1.2 = true ∧
      ¬ ∃ (s : Sizes) (q : Column (leanIsaμ z.1.1.1.1 s)),
        extractStack O z.1.1.1.1 z.1.1.1.2 z.2 z.1.1.2 =
          some (⟨s, q⟩ : Σ s : Sizes, Column (leanIsaμ z.1.1.1.1 s)) ∧
        ∃ t, AssignmentRepresents (witnessOf z.1.1.1.1 s q) t ∧
          ValidExecution z.1.1.1.1 z.1.1.1.2 t] ≤
      ((QA + 13776 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 125 + failBound leanVmSeeds (QA + 13776)) := by
  have h := romSound_of_impG anyProgram (anyCert O) leanVmSeeds (fun x ↦ rootOk_stmtHistory x)
    rowsFit_anyProgram εmsg
    (anyCert_bound O) A QA hA leanVmQueryBound isTotalQueryBound_leanVmFam
    (fun z c ↦ ¬ ∃ (s : Sizes) (q : Column (leanIsaμ z.1.1 s)),
        extractStack O z.1.1 z.1.2 c z.2 = some ⟨s, q⟩ ∧
        ∃ t, AssignmentRepresents (witnessOf z.1.1 s q) t ∧ ValidExecution z.1.1 z.1.2 t)
    (fun z c hv hb ↦ by
      simp only [leanVmSeeds, nodeAt_stmtHistory] at hv
      obtain ⟨hd, hg⟩ := invalidPrefix_of_not_extracted O z.1.1 z.1.2 hv
        fun ⟨s, q, hx, hs, hM⟩ ↦
          hb ⟨s, q, hx, (execution_of_extracted hs hM).imp fun _ h ↦ ⟨h.1, h.2.1⟩⟩
      exact ⟨invalidPrefix_of_invalidPrefixRun O hv hd, not_anyG_of O hv hg⟩)
  rwa [leanVmQueryBound_eq] at h

/-! ## The numbers -/

/-- `2^-k` as `2^(n - k) / 2^n`. -/
theorem inv_pow_eq_div (k n : ℕ) (h : k ≤ n) :
    (2 : ℝ≥0∞)⁻¹ ^ k = ((2 ^ (n - k) : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, ENNReal.div_eq_inv_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, pow_add, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one, ENNReal.inv_pow]

/-- **The numeric bound**: for an adversary of at most `2^64` queries, the bound of the
knowledge statement is at most `2^-60`. -/
theorem leanVm_bound_le {QA : ℕ} (hQ : QA ≤ 2 ^ 64) :
    ((QA + 13776 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 125 + failBound leanVmSeeds (QA + 13776)) ≤
      (2 : ℝ≥0∞)⁻¹ ^ 60 := by
  set N := QA + 13776 with hN
  have hfail : failBound leanVmSeeds N = ((5 * N : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) := by
    rw [failBound, Nat.cast_pow, Nat.cast_ofNat]
    rfl
  rw [hfail, inv_pow_eq_div 125 256 (by norm_num), ENNReal.div_add_div_same, ← mul_div_assoc,
    ← Nat.cast_add, ← Nat.cast_mul, inv_pow_eq_div 60 256 (by norm_num)]
  refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
  have hN' : N ≤ 2 ^ 64 + 13776 := by omega
  rw [show 256 - 125 = 131 from rfl, show 256 - 60 = 196 from rfl]
  calc N * (2 ^ 131 + 5 * N) ≤ (2 ^ 64 + 13776) * (2 ^ 131 + 5 * (2 ^ 64 + 13776)) :=
        Nat.mul_le_mul hN' (Nat.add_le_add_left (Nat.mul_le_mul_left 5 hN') _)
    _ ≤ 2 ^ 196 := by norm_num

end
end LeanVM.Protocol.EndToEnd.Sound
