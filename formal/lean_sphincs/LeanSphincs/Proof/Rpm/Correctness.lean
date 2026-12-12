module

public import LeanSphincs.Proof.Rpm.Bridge
public import LeanSphincs.Proof.Scheme.Correctness

@[expose] public section

/-! The algorithms with the two hashes fixed functions. The algorithms only make forward calls of `π`,
so with a function in the place of `π` they are the library's algorithms at two fixed hash functions
(`fixedHom`, `tableEvalHom`), for which a signature that the signer returns verifies
(`verify_of_sign_fixed`). -/

open OracleComp OracleSpec ENNReal leanSphincs.Model leanSphincs.Transfer
open leanSphincs.Keccak leanSphincs.Model

namespace leanSphincs.Rpm

/-! ## Forward calls of the permutation -/

/-- Forward calls of the permutation, and nothing else. -/
abbrev FwdSpec := KeccakState →ₒ KeccakState

def fwdImpl : QueryImpl FwdSpec (OracleComp RandomPermutationOracles) :=
  fun x ↦ queryPermutation x

def fnImpl (g : KeccakState → KeccakState) : QueryImpl FwdSpec Id := fun x ↦ g x

/-! ## The two hashes over forward calls -/

variable [Params]

def twoHashFwd : QueryImpl TwoHash (OracleComp FwdSpec)
  | .inl m => keccakReading <$> (Digest256.toBytes <$>
      keccak256With (fun x ↦ (liftM (FwdSpec.query x) : OracleComp FwdSpec KeccakState)) m)
  | .inr (m, read) => (fun bytes : Vector UInt8 read.bytes ↦ shakeReading bytes.toList) <$>
      shake256With (fun x ↦ (liftM (FwdSpec.query x) : OracleComp FwdSpec KeccakState)) m
        read.bytes

theorem simulateQ_squeezeWith {ι : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m]
    [LawfulMonad m] (impl : QueryImpl spec m)
    (π : KeccakState → OracleComp spec KeccakState) : ∀ (more : ℕ) (s : KeccakState),
      simulateQ impl (squeezeWith π more s) = squeezeWith (fun x ↦ simulateQ impl (π x)) more s
  | 0, s => rfl
  | more + 1, s => by
    simp only [squeezeWith, simulateQ_bind, simulateQ_pure]
    congr 1
    funext s'
    rw [simulateQ_squeezeWith impl π more s']

theorem twoHashOverPermutation_eq (t : TwoHash.Domain) :
    twoHashOverPermutation keccakReading ShakeRead.bytes (fun _ ↦ shakeReading) t =
      simulateQ fwdImpl (twoHashFwd t) := by
  rcases t with m | ⟨m, read⟩
  · simp only [twoHashOverPermutation, twoHashFwd, keccak256OverPermutation, keccak256With,
      simulateQ_map, simulateQ_bind, simulateQ_pure, Transfer.simulateQ_absorbWith,
      simulateQ_spec_query, fwdImpl]
  · simp only [twoHashOverPermutation, twoHashFwd, shake256OverPermutation, shake256With,
      simulateQ_map, simulateQ_bind, simulateQ_pure, Transfer.simulateQ_absorbWith,
      simulateQ_squeezeWith, simulateQ_spec_query, fwdImpl]

theorem simulateQ_twoHashOverPermutation_eq {α : Type} (Y : OracleComp TwoHash α) :
    simulateQ (twoHashOverPermutation keccakReading ShakeRead.bytes (fun _ ↦ shakeReading)) Y =
      simulateQ fwdImpl (simulateQ twoHashFwd Y) := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  rw [QueryImpl.apply_compose]
  exact twoHashOverPermutation_eq t

/-! ## The two hashes over a function -/

def twoHashFn (g : KeccakState → KeccakState) : QueryImpl TwoHash Id :=
  fun t ↦ simulateQ (fnImpl g) (twoHashFwd t)

theorem length_squeezeWith_id (g : KeccakState → Id KeccakState) : ∀ (more : ℕ) (s : KeccakState),
    (Id.run (squeezeWith g more s)).length = more + 1
  | 0, s => rfl
  | more + 1, s => by
    show (rateBytes s :: Id.run (squeezeWith g more (Id.run (g s)))).length = more + 1 + 1
    rw [List.length_cons, length_squeezeWith_id g more]

theorem squeezeWith_id_prefix (g : KeccakState → Id KeccakState) : ∀ (i j : ℕ) (s : KeccakState),
    i ≤ j → Id.run (squeezeWith g i s) <+: Id.run (squeezeWith g j s)
  | 0, 0, s, _ => List.prefix_refl _
  | 0, j + 1, s, _ => by
    show [rateBytes s] <+: rateBytes s :: Id.run (squeezeWith g j (Id.run (g s)))
    exact ⟨_, rfl⟩
  | i + 1, 0, s, h => absurd h (by omega)
  | i + 1, j + 1, s, h => by
    show rateBytes s :: Id.run (squeezeWith g i (Id.run (g s))) <+:
      rateBytes s :: Id.run (squeezeWith g j (Id.run (g s)))
    exact List.prefix_cons_inj _ |>.mpr (squeezeWith_id_prefix g i j _ (by omega))

theorem length_flatMap_blocks (l : List (Vector UInt8 136)) :
    (l.flatMap Vector.toList).length = 136 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [List.flatMap_cons, ih]; omega

/-- SHAKE256 over a function: the first `L` bytes of a read to `n ≥ L` bytes are the read to `L` bytes. -/
theorem shake256With_id_take (g : KeccakState → Id KeccakState) (m : List UInt8) {L n : ℕ}
    (h : L ≤ n) :
    (Id.run (shake256With g m n)).toList.take L = (Id.run (shake256With g m L)).toList := by
  set s := Id.run (absorbWith g shakePadFirst (m.length / rate) (Vector.replicate 25 0) m) with hs
  have hn : Id.run (shake256With g m n) = Vector.ofFn fun j : Fin n ↦
      ((Id.run (squeezeWith g ((n - 1) / rate) s)).flatMap Vector.toList).getD j.val 0 := rfl
  have hL : Id.run (shake256With g m L) = Vector.ofFn fun j : Fin L ↦
      ((Id.run (squeezeWith g ((L - 1) / rate) s)).flatMap Vector.toList).getD j.val 0 := rfl
  obtain ⟨rest, hrest⟩ := squeezeWith_id_prefix g ((L - 1) / rate) ((n - 1) / rate) s
    (Nat.div_le_div_right (by omega))
  rw [hn, hL, Vector.toList_ofFn, Vector.toList_ofFn]
  refine List.ext_getElem (by simp [h]) fun j h1 h2 ↦ ?_
  have hj : j < L := by simpa using h2
  have hlen : j < ((Id.run (squeezeWith g ((L - 1) / rate) s)).flatMap Vector.toList).length := by
    rw [length_flatMap_blocks, length_squeezeWith_id]
    simp only [rate]
    omega
  simp only [List.getElem_take, List.getElem_ofFn]
  rw [← hrest, List.flatMap_append, List.getD_append _ _ _ _ hlen]

/-- The table of SHAKE256 answers over a function: the output read to the longest read. -/
noncomputable def tableFn (g : KeccakState → KeccakState) (m : List UInt8) : ShakeOutput :=
  shakeXofReading.e₂ (Id.run (shake256With (fun x ↦ (g x : Id KeccakState)) m shakeBytes))

theorem twoHashFn_shake (g : KeccakState → KeccakState) (m : List UInt8) (read : ShakeRead) :
    twoHashFn g (.inr (m, read)) = shakePrefix read (tableFn g m) := by
  have h1 : twoHashFn g (.inr (m, read)) = shakeReading
      (Id.run (shake256With (fun x ↦ (g x : Id KeccakState)) m read.bytes)).toList := by
    simp only [twoHashFn, twoHashFwd, shake256With, simulateQ_map, simulateQ_bind, simulateQ_pure,
      Transfer.simulateQ_absorbWith, simulateQ_squeezeWith, simulateQ_spec_query, fnImpl]
    rfl
  rw [h1, tableFn]
  refine (Eq.trans (shakeXofReading.cut_eq read _) ?_).symm
  exact congrArg shakeReading (shake256With_id_take _ _ read.bytes_le)

/-! ## The algorithms over a function -/

section Fixed

variable (f : QueryImpl HashSpec Id) (T : HashInput → ShakeOutput)

/-- The two hashes as functions: Keccak-256 `f`, a SHAKE256 call the prefix it reads of the table's answer. -/
def fixedHashes : QueryImpl TwoHash Id
  | .inl m => f m
  | .inr (m, read) => shakePrefix read (T m)

@[reducible] def idHash : HasQuery HashSpec Id := ⟨f⟩

@[reducible] def idShake : HasQuery ShakeCallSpec Id := ⟨fun c ↦ shakePrefix c.2 (T c.1)⟩

open Security.Natural in
/-- Evaluating the scheme's hash calls with the two functions. -/
def fixedHom : @SchemeHom _ (OracleComp TwoHash) Id _ _ _ _ (idHash f) (idShake T) :=
  letI := idHash f
  letI := idShake T
  { map := fun x ↦ simulateQ (fixedHashes f T) x
    map_pure := fun a ↦ simulateQ_pure _ a
    map_bind := fun x g ↦ simulateQ_bind _ x g
    map_hash := fun input ↦ simulateQ_spec_query (fixedHashes f T) (.inl input)
    map_shake := fun call ↦ simulateQ_spec_query (fixedHashes f T) (.inr call) }

open Security.Natural in
/-- Evaluating the one-oracle world with `f`, its SHAKE256 calls answered by the table. -/
def tableEvalHom :
    @SchemeHom _ (OracleComp HashSpec) Id _ _ _ (@shakeTableCall _ ⟨T⟩) (idHash f) (idShake T) :=
  letI := idHash f
  letI := idShake T
  letI : ShakeTable := ⟨T⟩
  { map := fun x ↦ simulateQ f x
    map_pure := fun a ↦ simulateQ_pure _ a
    map_bind := fun x g ↦ simulateQ_bind _ x g
    map_hash := fun input ↦ simulateQ_spec_query f input
    map_shake := fun call ↦ by
      show simulateQ f (shakePrefix call.2 <$> tableQuery call.1) =
        shakePrefix call.2 (T call.1)
      simp [tableQuery]
      rfl }

theorem simulateQ_fixed_keccakOnly {β : Type} (X : OracleComp HashSpec β) :
    simulateQ (fixedHashes f T) (simulateQ keccakOnly X) = evalWithAnswerFn f X := by
  rw [← QueryImpl.simulateQ_compose]
  rfl

/-- With the two hashes fixed functions, a signature that the signer returns under the keys of a
seed verifies. -/
theorem verify_of_sign_fixed (seed : MasterSeed) (message : Message) (signature : Signature)
    (h : @Seeded.sign _ Id _ (idHash f) (idShake T)
      (@Seeded.keygenFromSeed _ Id _ (idHash f) (idShake T) seed).2 message = some signature) :
    @Concrete.verify _ Id _ (idHash f)
      (@Seeded.keygenFromSeed _ Id _ (idHash f) (idShake T) seed).1 message signature = true := by
  have hk : evalWithAnswerFn f (@Seeded.keygenFromSeed _ (OracleComp HashSpec) _ _
      (@shakeTableCall _ ⟨T⟩) seed) = @Seeded.keygenFromSeed _ Id _ (idHash f) (idShake T) seed :=
    @Security.Natural.SchemeHom.map_keygenFromSeed _ _ _ _ _ _ (@shakeTableCall _ ⟨T⟩)
      (idHash f) (idShake T) (tableEvalHom f T) seed
  have hs : ∀ sk, evalWithAnswerFn f (@Seeded.sign _ (OracleComp HashSpec) _ _
      (@shakeTableCall _ ⟨T⟩) sk message) = @Seeded.sign _ Id _ (idHash f) (idShake T) sk message :=
    fun sk ↦ @Security.Natural.SchemeHom.map_sign _ _ _ _ _ _ (@shakeTableCall _ ⟨T⟩)
      (idHash f) (idShake T) (tableEvalHom f T) sk message
  have hv : ∀ pk, evalWithAnswerFn f (Concrete.verify pk message signature :
      OracleComp HashSpec Bool) = @Concrete.verify _ Id _ (idHash f) pk message signature :=
    fun pk ↦ @Security.Natural.SchemeHom.map_verify _ _ _ _ _ _ (@shakeTableCall _ ⟨T⟩)
      (idHash f) (idShake T) (tableEvalHom f T) pk message signature
  rw [← hv]
  let _ : ShakeTable := ⟨T⟩
  exact Completeness.correct f seed _ _ message signature hk ((hs _).trans h)

end Fixed

end leanSphincs.Rpm
