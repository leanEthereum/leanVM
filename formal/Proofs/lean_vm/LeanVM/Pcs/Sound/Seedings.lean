module

public import LeanVM.Pcs.Sound.Engine
import LeanVM.Protocol.Compile.Rom.Encoding
import LeanVM.Pcs.Calls

/-!
# The seedings of leanPCS's openings

The random-oracle engine (`romSound_logGen`, `LeanVM.Protocol.Compile.Rom.SoundG`) reads the
verifier's start as a family of seedings (`SeedsGen`), one per statement. For leanPCS at a rate
exponent:

* `PcsStatement`: what the adversary's opening states, `n`, the commitment and the claim;
* `pcsSeed`: the seeding of `claimSeedWithHash`, one hash step on the claim's bytes
  (`claimBytes`), then the permutation of its answer (`pcsSeed_run`);
* `pcsSeeds root`: the family over `pcsRefs`, the commitment's root given by the statement at a
  shape with levels, for any root histories `root`. The claim's bytes hold the root at offset `2` (`chunkAt_claimBytes`),
  are not of 47 bytes, so not programmed, and name the statement (`claimBytes_inj`): `n` by their
  length, then the commitment, the point and the value.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom

/-- **The statement of an opening** at a rate exponent: `n`, the commitment and the claim. -/
structure PcsStatement where
  n : ℕ
  commitment : Commitment
  claim : PcsClaim n

/-! ## The claim's bytes name the statement -/

/-- The 24 bytes of an element name it. -/
theorem elementBytes_injective : Function.Injective elementBytes := by
  rintro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩ h
  have h' : K.toBytes a0 ++ K.toBytes a1 ++ K.toBytes a2 =
      K.toBytes b0 ++ K.toBytes b1 ++ K.toBytes b2 := List.reverse_injective h
  obtain ⟨h01, h2⟩ := List.append_inj h' (by simp only [List.length_append, kBytes_length])
  obtain ⟨h0, h1⟩ := List.append_inj h01 (by simp only [kBytes_length])
  rw [kBytes_injective h0, kBytes_injective h1, kBytes_injective h2]

/-- **The claim's bytes name the statement**, at a rate exponent. -/
theorem claimBytes_inj (logInvRate : ℕ) {x x' : PcsStatement}
    (h : claimBytes ⟨x.n, logInvRate⟩ x.commitment x.claim =
      claimBytes ⟨x'.n, logInvRate⟩ x'.commitment x'.claim) : x = x' := by
  obtain ⟨n, ⟨root, v₁, v₂⟩, ⟨point, value⟩⟩ := x
  obtain ⟨n', ⟨root', v₁', v₂'⟩, ⟨point', value'⟩⟩ := x'
  have hn : n = n' := by
    have := congrArg List.length h
    rw [Calls.claimBytes_length, Calls.claimBytes_length] at this
    simpa using this
  subst hn
  simp only [claimBytes, Commitment.bytes] at h
  obtain ⟨h, hvalue⟩ := List.append_inj' h (by simp only [Calls.elementBytes_length])
  obtain ⟨h, hpoint⟩ := List.append_inj' h (by
    simp only [Calls.flatMap_elementBytes_length, Vector.length_toList])
  obtain ⟨h, hv₂⟩ := List.append_inj' (List.append_cancel_left h) (by
    simp only [Calls.elementBytes_length])
  obtain ⟨hroot, hv₁⟩ := List.append_inj' h (by simp only [Calls.elementBytes_length])
  have hp : point = point' := Vector.toList_inj.mp (flatMap_inj_of_length Calls.elementBytes_length
    elementBytes_injective (by simp only [Vector.length_toList]) hpoint)
  rw [digestBytes_injective hroot, elementBytes_injective hv₁, elementBytes_injective hv₂, hp,
    elementBytes_injective hvalue]

/-- The claim's bytes hold the commitment's root at offset `2`. -/
theorem chunkAt_claimBytes (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    chunkAt 2 (claimBytes shape commitment claim) = digestBytes commitment.root := by
  simp only [chunkAt, claimBytes, Commitment.bytes, List.append_assoc, List.cons_append,
    List.nil_append, List.drop_succ_cons, List.drop_zero]
  exact List.take_left' (digestBytes_length _)

/-- The offsets `pcsRefs` reads the claim's bytes at: `2`. -/
theorem offsOf_claimBytes (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    pcsRefs.offsOf (claimBytes shape commitment claim) = [2] := by
  have h := Calls.claimBytes_length shape commitment claim
  show (if _ = 64 then _ else if _ = 47 then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ## The seedings -/

/-- **The seeding of an opening**: the hash of the claim's bytes, then the permutation of its
answer with a zero second digest (`claimSeedWithHash`). -/
def pcsSeed (logInvRate : ℕ) (x : PcsStatement) : Seed where
  hs := [fun _ ↦ claimBytes ⟨x.n, logInvRate⟩ x.commitment x.claim]
  fin ds := seedInput (ds.getD 0 default) (Vector.replicate 4 0)

/-- The seeding computes the verifier's seed. -/
theorem pcsSeed_run {m : Type → Type} [Monad m] [LawfulMonad m] (H : Bytes → m Digest256)
    (F : KeccakState → m KeccakState) (logInvRate : ℕ) (x : PcsStatement) :
    (pcsSeed logInvRate x).run H F =
      claimSeedWithHash H F ⟨x.n, logInvRate⟩ x.commitment x.claim := by
  simp only [Seed.run, pcsSeed, Seed.hsRun, List.nil_append, bind_assoc, pure_bind,
    claimSeedWithHash, List.getD_cons_zero]

/-- **The seedings of leanPCS's openings** at a rate exponent, for the root histories `root`:
`pcsRefs`' reading of the hash inputs, the seeding `pcsSeed`, and the commitment's root given by
the statement, a tree of level `0`'s height with leaves and rows of `2^(ℓ_0)` words. A shape
without levels gives no root: no opening is accepted there. -/
def pcsSeeds (logInvRate : ℕ) (root : PcsStatement → List Word → List Ev) :
    SeedsGen PcsStatement where
  toHashRefs := pcsRefs
  seed := pcsSeed logInvRate
  pre x := ((levelZero ⟨x.n, logInvRate⟩).map fun level ↦
    (x.commitment.root, level.logDomain, (⟨x.n, logInvRate⟩ : Shape).lanes,
      (⟨x.n, logInvRate⟩ : Shape).lanes)).toList
  root := root
  refs x ds hds i hi := by
    have hl : ds.length = 1 := hds
    have hd0 : ds.getD 0 default = ds[0] := by simp [List.getD_eq_getElem?_getD, hl]
    rw [hl] at hi
    interval_cases i
    left
    show laneDigest (seedInput (ds.getD 0 default) _) = ds[0]
    rw [laneDigest_seedInput, hd0]
  preRefs x ds _ r hr := by
    rw [Option.mem_toList, Option.map_eq_some_iff] at hr
    obtain ⟨level, -, rfl⟩ := hr
    exact ⟨0, _, rfl, 2, by rw [offsOf_claimBytes]; exact List.mem_singleton_self 2,
      chunkAt_claimBytes _ _ _⟩
  seedOff x f hf ds := by
    obtain rfl := List.mem_singleton.mp hf
    show ¬ (claimBytes _ _ _).length = 47
    rw [Calls.claimBytes_length]
    omega
  cap0 x ds := capOf_seedInput _ _
  inj H hH x x' ds ds' ha ha' he := by
    have hl : ds.length = 1 := ha.1
    have hl' : ds'.length = 1 := ha'.1
    have hiv : ds.getD 0 default = ds'.getD 0 default := by
      have := congrArg laneDigest he
      simpa [pcsSeed, laneDigest_seedInput] using this
    obtain ⟨f0, hf0, hH0⟩ := ha.2 0 (by omega)
    obtain ⟨f0', hf0', hH0'⟩ := ha'.2 0 (by omega)
    simp only [pcsSeed, List.getElem?_cons_zero, Option.some.injEq] at hf0 hf0'
    subst hf0 hf0'
    have e0 : ds[0] = ds'[0] := by
      simpa [List.getD_eq_getElem?_getD, hl, hl'] using hiv
    rw [e0] at hH0
    have h47 : ∀ y : PcsStatement,
        ¬ pcsRefs.prog (claimBytes ⟨y.n, logInvRate⟩ y.commitment y.claim) := fun y ↦ by
      show ¬ (claimBytes _ _ _).length = 47
      rw [Calls.claimBytes_length]
      omega
    exact claimBytes_inj logInvRate (hH _ _ _ (h47 x) (h47 x') hH0 hH0')

instance (logInvRate : ℕ) (root : PcsStatement → List Word → List Ev) :
    DecidablePred (pcsSeeds logInvRate root).prog :=
  inferInstanceAs (DecidablePred pcsRefs.prog)

end LeanPcs

end
