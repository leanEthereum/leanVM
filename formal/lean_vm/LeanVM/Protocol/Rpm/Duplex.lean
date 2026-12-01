/-
  LeanVM.Protocol.Rpm.Duplex

  The duplex discipline of the verifier and of the honest prover: every permutation query keeps
  lanes 16 to 24 of the zero state or of an earlier answer. The proofs carry EthLib's
  `DuplexCallsRomP` postcondition.
-/

module

public import LeanVM.Protocol.Verifier.Cost
public import LeanVM.Protocol.Compile.Rom.Complete
public import LeanVM.Protocol.WithHash
public import EthLib.Cryptography.Proofs.Hash.Keccak.Duplex
public import EthLib.Cryptography.Proofs.Hash.Keccak.Lanes
public import EthLib.Cryptography.Proofs.Sponge.Duplex.Rules

open EthLib.Cryptography.Hash.Keccak (State keccakF Lanes4 IsDuplexCall256 DIGEST_LEN_256
  lanes4BytesEquiv)

@[expose] public section

/-!
# The duplex discipline

EthLib's transfer from the two random oracles to the random permutation
(`Hash.Keccak.keccak256_exists_prEvent_duplexVerifierGame_le`) asks of the honest parties' direct
calls of the permutation the duplex discipline (EthLib's `Sponge.DuplexCallsRomP`): every call is a
duplexing call of Keccak-256 (`IsDuplexCall256`), the zero state or an earlier answer with at most
its first 16 lanes overwritten.

leanVM's verifier and honest prover ask its own two calls (`KeccakCalls`). They are EthLib's calls
read through a lens (`romLens`): a message as its byte array, the 32 bytes of a digest as four
lanes. The discipline of a computation `X` of leanVM's is EthLib's, of `X.mapLens romLens`.

leanVM's Fiat-Shamir sponge (`Statement/Verifier/Transcript.lean`) follows it: its seed is
`F (seedInput iv publicInput)`, the zero state with its first 8 lanes overwritten, and each later
call is `F (duplexInput sp)`, the sponge's state with its first 16 lanes overwritten, itself the
seed or a later answer. Hence `duplexVm_verifier` and, for the honest prover,
`duplexVm_romHonestComp`.
-/

namespace LeanVM.Rpm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Prover (Tree buildTreeWithHash parentsWithHash levelsWithHash searchM findNonceM)
open EthLib.Cryptography.Sponge
open OracleComp OracleSpec

/-! ## leanVM's two calls as EthLib's -/

/-- EthLib's two random oracles of a duplex game on Keccak states: Keccak-256 on byte strings, and
the duplexing calls. -/
abbrev EthCalls : OracleSpec (ByteArray ⊕ State) :=
  DuplexOracleSpec ByteArray (Vector UInt8 DIGEST_LEN_256) State

/-- EthLib's two random oracles with coins. -/
abbrev EthRom : OracleSpec (ℕ ⊕ (ByteArray ⊕ State)) :=
  DuplexRomSpec ByteArray (Vector UInt8 DIGEST_LEN_256) State

/-- A message of leanVM's calls as EthLib's: its byte array. -/
def ethQuery : Bytes ⊕ State → ByteArray ⊕ State := Sum.map (fun x ↦ ⟨x.toArray⟩) id

theorem ethQuery_injective : Function.Injective ethQuery :=
  Sum.map_injective.mpr ⟨fun _ _ h ↦ congrArg (fun b : ByteArray ↦ b.data.toList) h,
    Function.injective_id⟩

/-- An answer of EthLib's oracles read as leanVM's: a digest's 32 bytes as four lanes. -/
def ethAnswer : ∀ t : Bytes ⊕ State, EthCalls.Range (ethQuery t) ≃ KeccakCalls.Range t
  | .inl _ => lanes4BytesEquiv.symm
  | .inr _ => Equiv.refl State

/-- **leanVM's two calls as EthLib's**: a hash of `x` asks Keccak-256 of the byte array of `x`
and reads its 32 bytes as four lanes; a permutation call is a duplexing call. -/
def ethLens : PFunctor.Lens KeccakCalls.toPFunctor EthCalls.toPFunctor where
  toFunA := ethQuery
  toFunB t := ethAnswer t

/-- leanVM's two calls as EthLib's, among the oracles with coins. -/
def romLens : PFunctor.Lens KeccakCalls.toPFunctor EthRom.toPFunctor :=
  PFunctor.Lens.comp ⟨Sum.inr, fun _ ↦ id⟩ ethLens

/-! ## EthLib's rules through the lens -/

/-- A computation that queries the hash only. -/
def HOnly {α : Type} : OracleComp KeccakCalls α → Prop
  | .pure _ => True
  | .liftBind (.inr _) _ => False
  | .liftBind _ k => ∀ u, HOnly (k u)

section Rules

variable {α β : Type}

/-- A permutation call keeps the discipline when it is a duplexing call and every continuation
keeps it (EthLib's `duplexCallsRomP_call_bind`, through the lens). -/
theorem duplexP_queryF_bind (x : State) (k : State → OracleComp KeccakCalls α) (h : List State)
    (Q : α → List State → Prop) :
    DuplexCallsRomP IsDuplexCall256 ((callKeccakF1600 x >>= k).mapLens romLens) h Q ↔
      IsDuplexCall256 h x ∧
        ∀ y, DuplexCallsRomP IsDuplexCall256 ((k y).mapLens romLens) (y :: h) Q := by
  rw [mapLens_bind]
  exact Iff.rfl

/-- A bind keeps the discipline (EthLib's `DuplexCallsRomP.bind`, through the lens). -/
theorem duplexP_bind {X : OracleComp KeccakCalls α} {f : α → OracleComp KeccakCalls β}
    {h : List State} {Q : α → List State → Prop} {R : β → List State → Prop}
    (hX : DuplexCallsRomP IsDuplexCall256 (X.mapLens romLens) h Q)
    (hf : ∀ a h', Q a h' → DuplexCallsRomP IsDuplexCall256 ((f a).mapLens romLens) h' R) :
    DuplexCallsRomP IsDuplexCall256 ((X >>= f).mapLens romLens) h R := by
  rw [mapLens_bind]
  exact hX.bind hf

/-- A bind keeps the discipline without a postcondition, for continuations that start afresh
(EthLib's `DuplexCallsRom.bind`, through the lens, with `IsDuplexCall256.of_subset`). -/
theorem duplexVm_bind {X : OracleComp KeccakCalls α} {f : α → OracleComp KeccakCalls β}
    {h : List State} (hX : DuplexCallsRom IsDuplexCall256 (X.mapLens romLens) h)
    (hf : ∀ a, DuplexCallsRom IsDuplexCall256 ((f a).mapLens romLens) []) :
    DuplexCallsRom IsDuplexCall256 ((X >>= f).mapLens romLens) h := by
  rw [mapLens_bind]
  exact hX.bind hf fun _ _ _ hs hx ↦ hx.of_subset hs

theorem hOnly_query_bind (t : KeccakCalls.Domain) (k : KeccakCalls.Range t → OracleComp KeccakCalls α) :
    HOnly (liftM (KeccakCalls.query t) >>= k) ↔
      match t with
      | .inr _ => False
      | .inl _ => ∀ u, HOnly (k u) := by
  rcases t with x | x <;> exact Iff.rfl

/-- A computation that only hashes keeps the discipline, and its answers. -/
theorem HOnly.duplexP {X : OracleComp KeccakCalls α} (hX : HOnly X) (h : List State) :
    DuplexCallsRomP IsDuplexCall256 (X.mapLens romLens) h fun _ h' ↦ h' = h := by
  induction X using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rw [hOnly_query_bind] at hX
    rw [mapLens_bind]
    rcases t with x | x
    · exact fun u ↦ ih _ (hX _)
    · exact hX.elim

theorem hOnly_pure (a : α) : HOnly (pure a : OracleComp KeccakCalls α) := trivial

theorem HOnly.bind {X : OracleComp KeccakCalls α} {f : α → OracleComp KeccakCalls β} (hX : HOnly X)
    (hf : ∀ a, HOnly (f a)) : HOnly (X >>= f) := by
  induction X using OracleComp.inductionOn with
  | pure a => simpa using hf a
  | query_bind t k ih =>
    rw [bind_assoc]
    rw [hOnly_query_bind] at hX ⊢
    rcases t with x | x
    · exact fun u ↦ ih u (hX u)
    · exact hX

theorem hOnly_queryH (x : Bytes) : HOnly (callKeccak256 x) := by
  have : HOnly (callKeccak256 x >>= pure) := (hOnly_query_bind (.inl x) pure).mpr fun _ ↦ trivial
  simpa using this

theorem hOnly_mapM {γ : Type} (f : γ → OracleComp KeccakCalls β) (hf : ∀ c, HOnly (f c)) :
    ∀ l : List γ, HOnly (l.mapM f)
  | [] => trivial
  | c :: l => by
    rw [List.mapM_cons]
    exact (hf c).bind fun _ ↦ (hOnly_mapM f hf l).bind fun _ ↦ trivial

end Rules

/-! ## The sponge -/

/-- A permutation of the sponge keeps lanes 16 to 24 of its state. -/
theorem admissibleVm_duplexInput {h : List State} {sp : Sponge} (hs : sp.state ∈ h) :
    IsDuplexCall256 h (duplexInput sp) :=
  ⟨sp.state, List.mem_cons_of_mem _ hs, 16, le_rfl, _, rfl⟩

theorem duplexP_duplex {h : List State} {sp : Sponge} (hs : sp.state ∈ h) :
    DuplexCallsRomP IsDuplexCall256 ((duplex callKeccakF1600 sp).mapLens romLens) h
      fun sp' h' ↦ sp'.state ∈ h' := by
  simp only [duplex]
  exact (duplexP_queryF_bind _ _ _ _).mpr
    ⟨admissibleVm_duplexInput hs, fun y ↦ List.mem_cons_self⟩

theorem duplexP_absorb {h : List State} {sp : Sponge} (hs : sp.state ∈ h) (x : E) (tag : ℕ) :
    DuplexCallsRomP IsDuplexCall256 ((Compile.absorb callKeccakF1600 sp x tag).mapLens romLens) h
      fun sp' h' ↦ sp'.state ∈ h' := by
  simp only [Compile.absorb]
  split
  · exact duplexP_bind (duplexP_duplex hs) fun sp' h' hsp ↦ hsp
  · exact hs

theorem duplexP_squeeze {h : List State} {sp : Sponge} (hs : sp.state ∈ h) :
    DuplexCallsRomP IsDuplexCall256 ((squeeze callKeccakF1600 sp).mapLens romLens) h
      fun r h' ↦ r.2.state ∈ h' := by
  simp only [squeeze]
  split
  · exact hs
  · exact duplexP_bind (duplexP_duplex hs) fun sp' h' hsp ↦ hsp

/-- A proof of work's nonce: an absorption, then one permutation of the sponge. -/
theorem duplexP_absorbNonce {h : List State} {sp : Sponge} (hs : sp.state ∈ h) (n : E) :
    DuplexCallsRomP IsDuplexCall256 ((absorbNonce callKeccakF1600 sp n).mapLens romLens) h
      fun r h' ↦ r.2.state ∈ h' := by
  simp only [absorbNonce]
  exact duplexP_bind (duplexP_absorb hs _ _) fun sp' h' hsp ↦ duplexP_bind (duplexP_duplex hsp)
    fun sp'' h'' hsp' ↦ hsp'

/-! ## The verifier -/

theorem hOnly_climb : ∀ (node : Lanes4) (q : ℕ) (path : List Lanes4),
    HOnly (climbWithHash callKeccak256 node q path)
  | _, _, [] => trivial
  | node, q, s :: ss => by
    simp only [climbWithHash]
    split <;> exact (hOnly_queryH _).bind fun _ ↦ hOnly_climb _ _ ss

theorem hOnly_openOne (root : Lanes4) (height width q : ℕ) (o : Opening) :
    HOnly (openOneWithHash callKeccak256 root height width q o) := by
  simp only [openOneWithHash]
  split
  · exact (hOnly_queryH _).bind fun _ ↦ (hOnly_climb _ _ _).bind fun _ ↦ trivial
  · trivial

theorem hOnly_openAll (root : Lanes4) (height width : ℕ) :
    ∀ (qs : List ℕ) (os : List Opening), HOnly (openAllWithHash callKeccak256 root height width qs os)
  | [], _ => trivial
  | _ :: _, [] => trivial
  | q :: qs, o :: os => by
    simp only [openAllWithHash]
    refine (hOnly_openOne _ _ _ _ _).bind fun b ↦ ?_
    split
    · exact (hOnly_openAll root height width qs os).bind fun _ ↦ trivial
    · trivial

theorem hOnly_openPhase (root : Lanes4) (height width : ℕ) (ps : List ℕ) (phase : List Opening) :
    HOnly (openPhaseWithHash callKeccak256 root height width ps phase) := by
  unfold openPhaseWithHash
  split
  · exact (hOnly_openAll root height width ps phase).bind fun _ ↦ by split <;> trivial
  · trivial

/-- **The compiled run keeps the discipline**, from a sponge whose state is an earlier answer. -/
theorem duplexP_run {α : Type} (P : VerifierProgram α) :
    ∀ (s : VerifierProgramState) (h : List State), s.sponge.state ∈ h →
      DuplexCallsRomP IsDuplexCall256
        ((Compile.runWithHash callKeccak256 callKeccakF1600 P s).mapLens romLens) h
        fun _ _ ↦ True := by
  induction P with
  | ret a => intro s h _; trivial
  | fail => intro s h _; trivial
  | read k ih =>
    intro s h hs
    simp only [Compile.runWithHash]
    split
    · exact duplexP_bind (duplexP_absorb hs _ _) fun sp h' hsp ↦ ih _ _ _ hsp
    · trivial
  | sample k ih =>
    intro s h hs
    simp only [Compile.runWithHash]
    exact duplexP_bind (duplexP_squeeze hs) fun r h' hr ↦ ih _ _ _ hr
  | grind bits k ih =>
    intro s h hs
    simp only [Compile.runWithHash]
    split
    · refine duplexP_bind (duplexP_absorbNonce hs _) fun r h' hr ↦ ?_
      split
      · exact ih _ _ hr
      · trivial
    · trivial
  | commit height width k ih =>
    intro s h hs
    simp only [Compile.runWithHash]
    split
    · refine duplexP_bind (duplexP_absorb hs _ _) fun sp h' hsp ↦ ?_
      exact duplexP_bind (duplexP_absorb hsp _ _) fun sp' h'' hsp' ↦ ih _ _ hsp'
    · trivial
  | query i ps k ih =>
    intro s h hs
    simp only [Compile.runWithHash]
    split
    · refine duplexP_bind ((hOnly_openPhase _ _ _ _ _).duplexP h) fun r h' hh ↦ ?_
      subst hh
      split
      · exact ih _ _ _ hs
      · trivial
    · trivial

theorem duplexP_runProof (P : VerifierProgram Bool) {seed : State} {h : List State}
    (hs : seed ∈ h) (π : Proof) :
    DuplexCallsRomP IsDuplexCall256
      ((runProofWithHash callKeccak256 callKeccakF1600 P seed π).mapLens romLens) h
      fun _ _ ↦ True := by
  simp only [runProofWithHash]
  refine duplexP_bind (duplexP_run P _ h hs) fun r h' _ ↦ ?_
  split <;> trivial

theorem hOnly_fiatShamirIvWith (bytecode : List K) :
    HOnly (fiatShamirIvWithHash callKeccak256 bytecode) := by
  simp only [fiatShamirIvWithHash]
  exact hOnly_queryH _

/-- The seed's input is zero from lane `8` on. -/
theorem admissibleVm_seedInput (h : List State) (iv publicInput : Lanes4) :
    IsDuplexCall256 h (seedInput iv publicInput) :=
  ⟨State.zero, List.mem_cons_self, 8, by omega, _, rfl⟩

theorem duplexP_seedWith (bytecode : List K) (publicInput : Lanes4) (h : List State) :
    DuplexCallsRomP IsDuplexCall256
      ((seedWithHash callKeccak256 callKeccakF1600 bytecode publicInput).mapLens romLens) h
      fun seed h' ↦ seed ∈ h' := by
  simp only [seedWithHash]
  refine duplexP_bind ((hOnly_fiatShamirIvWith bytecode).duplexP h) fun iv h' hh ↦ ?_
  subst hh
  exact (duplexP_queryF_bind _ _ _ _).mpr
    ⟨admissibleVm_seedInput _ _ _, fun y ↦ List.mem_cons_self⟩

/-- **The verifier follows the duplex discipline.** -/
theorem duplexVm_verifier (prog : LeanIsaProgram) (input : PublicInput) (proof : Proof) :
    DuplexCallsRom IsDuplexCall256
      ((verifierWithHash callKeccak256 callKeccakF1600 prog input proof).mapLens romLens) [] := by
  change DuplexCallsRomP IsDuplexCall256 ((verifyWithHash callKeccak256 callKeccakF1600
    (bytecodeWords prog) (publicInputDigest input) proof).mapLens romLens) [] _
  simp only [verifyWithHash]
  exact duplexP_bind (duplexP_seedWith _ _ []) fun seed h' hs ↦ duplexP_runProof _ hs _

/-! ## The honest prover -/

theorem hOnly_arrayMapM {β γ : Type} (f : γ → OracleComp KeccakCalls β) (hf : ∀ c, HOnly (f c))
    (xs : Array γ) : HOnly (xs.mapM f) := by
  rw [Array.mapM_eq_mapM_toList, map_eq_bind_pure_comp]
  exact (hOnly_mapM f hf _).bind fun _ ↦ trivial

theorem hOnly_parentsM (level : Array Lanes4) (n : ℕ) : HOnly (parentsWithHash callKeccak256 level n) :=
  hOnly_arrayMapM _ (fun _ ↦ hOnly_queryH _) _

theorem hOnly_levelsM : ∀ (k : ℕ) (level : Array Lanes4), HOnly (levelsWithHash callKeccak256 k level)
  | 0, _ => trivial
  | k + 1, _ => (hOnly_parentsM _ _).bind fun _ ↦ (hOnly_levelsM k _).bind fun _ ↦ trivial

theorem hOnly_buildTreeM (height : ℕ) (word : Word) : HOnly (buildTreeWithHash callKeccak256 height word) :=
  (hOnly_arrayMapM _ (fun _ ↦ hOnly_queryH _) _).bind fun _ ↦
    (hOnly_levelsM _ _).bind fun _ ↦ trivial

/-- The nonce search keeps the discipline, and the sponge it searches at. -/
theorem duplexP_searchM (bits : ℕ) (o : Bool) {h : List State} {sp : Sponge}
    (hs : sp.state ∈ h) :
    ∀ (count n : ℕ), DuplexCallsRomP IsDuplexCall256
      ((searchM callKeccakF1600 bits o sp n count).mapLens romLens) h fun _ h' ↦ sp.state ∈ h'
  | 0, _ => hs
  | count + 1, n => by
    simp only [searchM]
    refine duplexP_bind (duplexP_absorbNonce hs _).suffix fun r h' hr ↦ ?_
    split
    · exact hr.2.subset hs
    · exact duplexP_searchM bits o (hr.2.subset hs) count (n + 1)

theorem duplexP_findNonceM (bits : ℕ) (o : Bool) {h : List State} {sp : Sponge}
    (hs : sp.state ∈ h) (fuel : ℕ) :
    DuplexCallsRomP IsDuplexCall256 ((findNonceM callKeccakF1600 bits o sp fuel).mapLens romLens) h
      fun _ h' ↦ sp.state ∈ h' := by
  simp only [findNonceM]
  exact duplexP_searchM bits o hs _ _

/-- **The honest prover keeps the discipline**, from a sponge whose state is an earlier answer. -/
theorem duplexP_proveFromM (S : Strategy) (fuel : ℕ) {α : Type} (P : VerifierProgram α) :
    ∀ (sp : Sponge) (ev : List Ev) (cs : List Tree) (h : List State), sp.state ∈ h →
      DuplexCallsRomP IsDuplexCall256
        ((proveFromM callKeccak256 callKeccakF1600 S fuel P sp ev cs).mapLens romLens) h
        fun _ _ ↦ True := by
  induction P with
  | ret a => intro sp ev cs h _; trivial
  | fail => intro sp ev cs h _; trivial
  | read k ih =>
    intro sp ev cs h hs
    simp only [proveFromM]
    exact duplexP_bind (duplexP_absorb hs _ _) fun sp' h' hsp ↦
      duplexP_bind (ih _ _ _ _ _ hsp) fun _ _ _ ↦ trivial
  | sample k ih =>
    intro sp ev cs h hs
    simp only [proveFromM]
    exact duplexP_bind (duplexP_squeeze hs) fun r h' hr ↦ ih _ _ _ _ _ hr
  | grind bits k ih =>
    intro sp ev cs h hs
    simp only [proveFromM]
    refine duplexP_bind (duplexP_findNonceM bits _ hs fuel) fun r h' hr ↦ ?_
    split
    · trivial
    · exact duplexP_bind (duplexP_absorbNonce hr _) fun r' h'' hr' ↦
        duplexP_bind (ih _ _ _ _ hr') fun _ _ _ ↦ trivial
  | commit height width k ih =>
    intro sp ev cs h hs
    simp only [proveFromM]
    refine duplexP_bind ((hOnly_buildTreeM _ _).duplexP h) fun tree h' hh ↦ ?_
    subst hh
    exact duplexP_bind (duplexP_absorb hs _ _) fun sp0 h0 hs0 ↦
      duplexP_bind (duplexP_absorb hs0 _ _) fun sp1 h1 hs1 ↦
        duplexP_bind (ih _ _ _ _ hs1) fun _ _ _ ↦ trivial
  | query i ps k ih =>
    intro sp ev cs h hs
    simp only [proveFromM]
    split
    · trivial
    · exact duplexP_bind (ih _ _ _ _ _ hs) fun _ _ _ ↦ trivial

/-- **The specification's honest prover of any strategy follows the duplex discipline.** -/
theorem duplexVm_romHonestComp (prog : LeanIsaProgram) (input : PublicInput) (S : Strategy)
    (fuel : ℕ) :
    DuplexCallsRom IsDuplexCall256
      ((Rom.honestComp (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
        (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) S fuel).mapLens
        romLens) [] := by
  simp only [Rom.honestComp, seedRun_leanVmSeed, proveM, bind_assoc]
  exact duplexP_bind (duplexP_seedWith _ _ []) fun seed h' hs ↦
    duplexP_bind (duplexP_proveFromM _ _ _ _ _ _ _ hs) fun _ _ _ ↦ trivial

end LeanVM.Rpm

end
