module

public import LeanVM.Pcs.Sound.VerifierRun

/-!
# What the random-oracle engine asks of leanPCS's verifier

The random-oracle engine (`romSound_logGen_lintegral`, `LeanVM.Protocol.Compile.Rom.SoundG`) is
used at the program of every shape (`pcsAnyProgram`), its certificate (`pcsAnyCert`) and the
seedings `pcsSeeds R O` (`Pcs/Sound/Seedings.lean`), for the event that the verifier accepts while
the final log fails (`Fail pcsRefs`) or is not good for the opening:

* `GoodLog R x ℓ`: the statement's shape is valid, the log `ℓ` answers the out-of-domain point of
  the commitment's root, and the static condition holds at the word under the root (`Static`):
  what `extract_of_static` asks beside the absence of the events.
* `rootOkGen_pcs`: the root histories of the statements are roots of the program.
* `acceptsGen_pcs`: under a log whose entries of 55 bytes hold the table's answers, an accepted
  opening is an accepting run of the program from the statement's root history.
* `doomedGen_pcs`: if moreover the log is not good, the root history is doomed and the extracted
  history fails the static condition of every shape (`pcsAnyG`).
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.RpmVcv LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom

/-! ## The event -/

/-- **The final log is good for a statement** at the rate exponent `R`: the shape is valid, the
log answers the out-of-domain point `o` of the commitment's root, and some candidate of the word
under the root satisfies the claim and the out-of-domain claim (`Static`). -/
def GoodLog (R : ℕ) (x : PcsStatement) (ℓ : Rom.Log 5) : Prop :=
  Shape.Valid ⟨x.n, R⟩ ∧ ∃ o : List E, pointAt ℓ x.n x.commitment.root = o.map some ∧
    Static ⟨x.n, R⟩
      (Rom.extract (kit.hashAt ℓ) x.commitment.root (rootHeight ⟨x.n, R⟩) (2 ^ laneBits))
      x.claim.point.toList o x.claim.value x.commitment.oodValue

/-- **The opening a statement and a proof make** at a rate exponent, with no commit transcript:
what the verifier reads of an `ExtractionInput`. -/
def PcsStatement.input (R : ℕ) (z : PcsStatement × Proof) : ExtractionInput :=
  ⟨⟨z.1.n, R⟩, z.1.commitment, [], z.1.claim, z.2⟩

/-- The statement and the proof of an opening. -/
def ExtractionInput.statement (a : ExtractionInput) : PcsStatement × Proof :=
  (⟨a.shape.n, a.commitment, a.claim⟩, a.proof)

/-- An opening read at the rate exponent `R`. -/
def ExtractionInput.atRate (R : ℕ) (a : ExtractionInput) : ExtractionInput :=
  ⟨⟨a.shape.n, R⟩, a.commitment, a.commitTranscript, a.claim, a.proof⟩

/-! ## The root histories -/

section Roots

variable (R : ℕ) (O : Bytes → Digest320) (x : PcsStatement) (H : Bytes → Option Digest320)

theorem length_pcsRootOf (W₀ : Word) : (pcsRootOf R O x W₀).length = rootLen x.n :=
  length_rootHistory ⟨x.n, R⟩ _ _ _ _ _ (Vector.length_toList ..) (length_oodAt ..)

/-- The statement's roots at a valid shape: the commitment's root. -/
theorem pre_pcsSeeds (hv : Shape.Valid ⟨x.n, R⟩) :
    (pcsSeeds R O).pre x =
      [(x.commitment.root, rootHeight ⟨x.n, R⟩, 2 ^ laneBits, 2 ^ laneBits)] := by
  show (if Shape.Valid ⟨x.n, R⟩ then _ else _) = _
  exact ite_eq_left hv

/-- **The root history of a statement at a valid shape**, under the answers `H`: the scalar of
`n`, then the root history of its claims on the word extracted for the commitment's root. -/
theorem rootH_pcsSeeds (hv : Shape.Valid ⟨x.n, R⟩) :
    (pcsSeeds R O).rootH x H = Ev.read (nScalar x.n) ::
      pcsRootOf R O x (extract H x.commitment.root (rootHeight ⟨x.n, R⟩) (2 ^ laneBits)) := by
  rw [SeedsGen.rootH, pre_pcsSeeds R O x hv]
  rfl

/-- The root history of a statement at a shape that is not valid: the scalar of `n`, and no
root. -/
theorem rootH_pcsSeeds_of_not_valid (hv : ¬ Shape.Valid ⟨x.n, R⟩) :
    (pcsSeeds R O).rootH x H = [Ev.read (nScalar x.n)] ∧ (pcsSeeds R O).pre x = [] := by
  have hp : (pcsSeeds R O).pre x = [] := by
    show (if Shape.Valid ⟨x.n, R⟩ then _ else _) = _
    exact ite_eq_right hv
  rw [SeedsGen.rootH, hp]
  exact ⟨rfl, rfl⟩

/-- **Past the root history of a statement at a valid shape, the program is the opening** of the
statement's claim and out-of-domain claim on the levels of the shape. -/
theorem after_rootH_pcsSeeds (hv : Shape.Valid ⟨x.n, R⟩) :
    (pcsAnyProgram R).after ((pcsSeeds R O).rootH x H) =
      some ((verifyWhirG ((ladder x.n R).getD []) x.n x.claim.point.toList x.claim.value
        (oodAt O x.n x.commitment.root) x.commitment.oodValue).bind fun _ ↦
          VerifierProgram.ret true) := by
  rw [rootH_pcsSeeds R O x H hv]
  show (pcsProgramI (shapeOf R (nScalar x.n))).after _ = _
  rw [shapeOf_nScalar R (n_lt_of_valid hv)]
  exact (rooted_rootHistory (shape := ⟨x.n, R⟩) _ (wellShaped_extract _ _ _ _) _ _ _ _
    (Vector.length_toList ..) (length_oodAt ..)).2.2.2

/-- **The root histories of the statements are roots of the program**, their commitment the word
extracted for the commitment's root. -/
theorem rootOkGen_pcs : RootOkGen (pcsAnyProgram R) (pcsSeeds R O) := by
  intro x H
  by_cases hv : Shape.Valid ⟨x.n, R⟩
  · have ha := after_rootH_pcsSeeds R O x H hv
    have hR := rooted_rootHistory (shape := ⟨x.n, R⟩) _
      (wellShaped_extract H x.commitment.root (rootHeight ⟨x.n, R⟩) (2 ^ laneBits))
      x.claim.point.toList (oodAt O x.n x.commitment.root) x.claim.value x.commitment.oodValue
      (Vector.length_toList ..) (length_oodAt ..)
    rw [rootH_pcsSeeds R O x H hv] at ha ⊢
    rw [pre_pcsSeeds R O x hv]
    refine ⟨⟨?_, ?_, ?_, by rw [ha]; rfl⟩, ?_, ?_⟩
    · refine reachable_read_cons ?_
      rw [shapeOf_nScalar R (n_lt_of_valid hv)]
      exact hR.1
    · rw [pcsRootOf, rootHistory_eq_concat]
      exact boundary_append_read (Ev.read (nScalar x.n) :: _) _
    · rw [pcsRootOf, rootHistory_eq_concat]
      exact grindBits_append_read (Ev.read (nScalar x.n) :: _) _
    · exact commits_rootHistory ..
    · intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact le_rfl
  · obtain ⟨hroot, hpre⟩ := rootH_pcsSeeds_of_not_valid R O x H hv
    rw [hroot, hpre]
    exact ⟨⟨reachable_read_cons .nil, trivial, rfl, by rw [after_read_pcsAnyProgram]; rfl⟩, rfl,
      fun _ hr ↦ absurd hr List.not_mem_nil⟩

end Roots

/-! ## What the engine asks of the verifier -/

section Verifier

variable (R : ℕ) (O : Bytes → Digest320) {ℓ : Rom.Log 5} {x : PcsStatement} {π : Proof}

/-- **An accepted opening has a valid shape, and the log holds the out-of-domain point of its
root**: the table's. -/
theorem point_of_accept (hp : ProgLog pcsRefs.prog O ℓ)
    (h : verifyWithHash (m := Option) (kit.hashAt ℓ) (keccakOf (Rom.lookL ℓ)) (lookF ℓ) ⟨x.n, R⟩
      x.commitment x.claim π = some true) :
    Shape.Valid ⟨x.n, R⟩ ∧
      pointAt ℓ x.n x.commitment.root = (oodAt O x.n x.commitment.root).map some := by
  obtain ⟨first, rest, o, -, -, -, hl, ho, -⟩ := accepts_of_verifyWithHash h
  have h0 : pointAt ℓ x.n x.commitment.root = o.map some := partialPoint_of_oodPoint ho
  rw [← eq_oodAt_of_pointAt hp h0]
  exact ⟨valid_of_ladder hl, h0⟩

/-- **An accepted opening is an accepting run of the program** from the statement's root history,
under a log whose entries of 55 bytes hold the table's answers. -/
theorem acceptsGen_pcs (hp : ProgLog pcsRefs.prog O ℓ)
    (h : verifyWithHash (m := Option) (kit.hashAt ℓ) (keccakOf (Rom.lookL ℓ)) (lookF ℓ) ⟨x.n, R⟩
      x.commitment x.claim π = some true) :
    AcceptsGen Completion.stock (pcsSeeds R O) (pcsAnyProgram R) (kit.hashAt ℓ) (lookF ℓ)
      (x, π) := by
  obtain ⟨first, rest, o, seed, folds, s, hl, ho, hseed, hrun⟩ := accepts_of_verifyWithHash h
  have hv : Shape.Valid ⟨x.n, R⟩ := valid_of_ladder hl
  have h0 : pointAt ℓ x.n x.commitment.root = o.map some := partialPoint_of_oodPoint ho
  obtain rfl := eq_oodAt_of_pointAt hp h0
  obtain ⟨hist, hx⟩ := xrunC_of_verifyWhir hrun ((pcsSeeds R O).rootH x (kit.hashAt ℓ))
  refine ⟨seed, s, (pcsSeeds R O).rootH x (kit.hashAt ℓ) ++ hist,
    (pcsSeed_run _ _ R x).trans hseed, ?_⟩
  have hlev : (ladder x.n R).getD [] = first :: rest := by
    rw [show ladder x.n R = some (first :: rest) from hl]
    rfl
  rw [nodeAt, after_rootH_pcsSeeds R O x _ hv, Option.getD_some, pre_pcsSeeds R O x hv, hlev]
  exact hx

/-- **An accepted opening under a log that is not good is doomed, and its run fails the static
condition**: the statement's root history is a doomed boundary prefix of the extracted history,
which fails `pcsAnyG`, under a log whose entries of 55 bytes hold the table's answers. -/
theorem doomedGen_pcs (hp : ProgLog pcsRefs.prog O ℓ)
    (h : verifyWithHash (m := Option) (kit.hashAt ℓ) (keccakOf (Rom.lookL ℓ)) (lookF ℓ) ⟨x.n, R⟩
      x.commitment x.claim π = some true)
    (hg : ¬ GoodLog R x ℓ) :
    DoomedGen (pcsAnyCert R) Completion.stock (pcsSeeds R O) (kit.hashAt ℓ) (lookF ℓ) (x, π) ∧
      ¬ pcsAnyG R (extractedGen Completion.stock (pcsSeeds R O) (pcsAnyProgram R)
        (kit.hashAt ℓ) (lookF ℓ) (x, π)) := by
  obtain ⟨hv, h0⟩ := point_of_accept R O hp h
  obtain ⟨seed, s, -, hx⟩ := (acceptsGen_pcs R O hp h).xrunC_eq
  have hpre := xrunC_prefix _ _ _ _ _ _ _ hx
  have hroot := rootH_pcsSeeds R O x (kit.hashAt ℓ) hv
  have hW := wellShaped_extract (kit.hashAt ℓ) x.commitment.root (rootHeight ⟨x.n, R⟩)
    (2 ^ laneBits)
  refine ⟨⟨_, hpre, le_rfl, (rootOkGen_pcs R O x (kit.hashAt ℓ)).1.2.1, ?_⟩, fun hG ↦ hg ?_⟩
  · rw [hroot]
    exact (pcsAnyD_nScalar hv _).mpr (pcsCertS_D_root hv _ hW _ _ _ _ (Vector.length_toList ..)
      (length_oodAt ..))
  · rw [hroot] at hpre
    obtain ⟨t, ht⟩ := hpre
    rw [← ht, List.cons_append, pcsAnyG_nScalar hv] at hG
    exact ⟨hv, _, h0, hG.2 _ _ _ _ _ hW (Vector.length_toList ..) (length_oodAt ..)
      (List.take_left' (length_pcsRootOf R O x _))⟩

end Verifier

end LeanPcs

end
