module

public import LeanVM.Pcs.Sound.AnyProgram
public import LeanVM.Pcs.Sound.Extractor
public import LeanVM.Pcs.Sound.Verifier
public import LeanVM.Protocol.Compile.Rom.SoundG
public import LeanVM.Protocol.Compile.Rom.Eager
import LeanVM.Protocol.Compile.Rom.Encoding

/-!
# The seedings of leanPCS's openings

The random-oracle engine (`romSound_logGen_lintegral`, `LeanVM.Protocol.Compile.Rom.SoundG`) reads
the verifier's start as a family of seedings at a hash kit (`SeedsGen kit`), one per statement.
For leanPCS at a rate exponent, at leanPCS's kit (`LeanPcs.kit`):

* `pcsRefs`: leanPCS's reading of the hash oracle's inputs (`HashRefs`). An input of 81 bytes
  holds earlier answers at `0` and `40` (a Merkle node and its suffix byte), an input of 55 bytes
  at `13` (the root in the input of an out-of-domain coordinate), any other at `2` (the root in the
  claim's bytes). The inputs of 55 bytes are programmed. With no extra offset its failure term is
  `N (N + 1) / 2^319` (`failBound_pcsRefs`).
* `PcsStatement`: what an opening states, `n`, the commitment and the claim.
* `pcsSeed`: the seeding of `claimSeedWithHash`, one hash step on the claim's bytes, then the
  permutation of the seed input of its answer (`pcsSeed_run`). The claim's bytes name the
  statement (`claimBytes_inj`).
* `oodAt`, `pcsAnyRoot`: the out-of-domain point of a root read off a table `O` of answers, and
  the root history of a statement: the scalar of its `n` (`nScalar`), then the root history
  (`rootHistory`) of the word under the commitment's root with that point.
* `pcsSeeds R O`: the family. The statement gives the commitment's root, a tree of `rootHeight`
  levels with leaves and rows of `2^6` words, at a valid shape, and no root otherwise.
-/

@[expose] public section

open scoped ENNReal

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom

/-! ## Lengths -/

/-- The bytes of `l` words are `8` a word. -/
theorem length_flatMap_toBytes (l : List K) : (l.flatMap K.toBytes).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, kBytes_length, List.length_cons]
    omega

/-- An element of `E` is `24` bytes. -/
theorem length_elementBytes (x : E) : (elementBytes x).length = 24 := by
  simp only [elementBytes, List.length_reverse, E.toBytes, List.length_append, kBytes_length]

/-- The bytes of `l` elements of `E` are `24` an element. -/
theorem length_flatMap_elementBytes (l : List E) :
    (l.flatMap elementBytes).length = 24 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, length_elementBytes, List.length_cons]
    omega

/-- A claim's bytes: `90 + 24 n`. -/
theorem length_claimBytes (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    (claimBytes shape commitment claim).length = 90 + 24 * shape.n := by
  simp only [claimBytes, Commitment.bytes, List.length_append, length_flatMap_elementBytes,
    Vector.length_toList, length_digestBytes, length_elementBytes, List.length_cons,
    List.length_nil]
  omega

/-- A Merkle node's input in the hash oracle has `81` bytes. -/
theorem length_nodeInput (a b : Digest320) : (nodeBytes a b ++ kit.tag).length = 81 := by
  rw [List.length_append, List.length_append, Merkle.digestBytes_length,
    Merkle.digestBytes_length]
  rfl

/-! ## The reading of the hash inputs -/

/-- **leanPCS's reading of the hash oracle's inputs**: the offsets at which an input holds earlier
answers (`0` and `40` at 81 bytes, `13` at 55 bytes, `2` elsewhere), no extra offset, and the
inputs of 55 bytes, those of the out-of-domain coordinates among them, programmed. -/
def pcsRefs : HashRefs kit where
  offsOf y := if y.length = 81 then [0, 40] else if y.length = 55 then [13] else [2]
  extra := 0
  prog := ofLength 55
  offsOf_le y := by split_ifs <;> simp
  node a b := by
    show 0 ∈ (if (nodeBytes a b ++ kit.tag).length = 81 then [0, 40] else _) ∧
      8 * 5 ∈ (if (nodeBytes a b ++ kit.tag).length = 81 then [0, 40] else _)
    rw [ite_eq_left (length_nodeInput a b)]
    decide
  nodeOff a b := by
    show ¬ (nodeBytes a b ++ kit.tag).length = 55
    rw [length_nodeInput]
    decide
  leafOff leaf := by
    show ¬ (leaf.flatMap K.toBytes ++ kit.tag).length = 55
    rw [List.length_append, length_flatMap_toBytes, show kit.tag.length = 1 from rfl]
    omega

instance : DecidablePred pcsRefs.prog := fun y ↦ inferInstanceAs (Decidable (y.length = 55))

/-- The offsets of an input of 55 bytes: `13`. -/
theorem offsOf_pcsRefs_ood {y : Bytes} (hy : y.length = 55) : pcsRefs.offsOf y = [13] := by
  show (if y.length = 81 then _ else if y.length = 55 then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_left hy]

/-- The root's offset in the input of an out-of-domain coordinate is one of `pcsRefs`'. -/
theorem mem_offsOf_oodInput (n : ℕ) (root : Digest320) (b : ℕ) :
    13 ∈ pcsRefs.offsOf (oodInput n root b ++ [keccakTag]) := by
  rw [offsOf_pcsRefs_ood (by rw [List.length_append, length_oodInput]; rfl)]
  exact List.mem_singleton_self 13

/-- **The failure term of `pcsRefs`**: `N (N + 1) / 2^319`. -/
theorem failBound_pcsRefs (N : ℕ) :
    failBound pcsRefs N = ((N * (N + 1) : ℕ) : ℝ≥0∞) / 2 ^ 319 := by
  show (((4 + 0) * (N * (N + 1)) : ℕ) : ℝ≥0∞) / 2 ^ (64 * 5 + 1) = _
  rw [Nat.add_zero, Nat.cast_mul, Nat.cast_ofNat,
    show (2 : ℝ≥0∞) ^ (64 * 5 + 1) = 4 * 2 ^ 319 by
      rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← pow_add],
    ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]

/-! ## The statement and its bytes -/

/-- **The statement of an opening** at a rate exponent: `n`, the commitment and the claim. -/
structure PcsStatement where
  n : ℕ
  commitment : Commitment
  claim : PcsClaim n

/-- The 24 bytes of an element name it. -/
theorem elementBytes_injective : Function.Injective elementBytes := by
  rintro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩ h
  have h' : K.toBytes a0 ++ K.toBytes a1 ++ K.toBytes a2 =
      K.toBytes b0 ++ K.toBytes b1 ++ K.toBytes b2 := List.reverse_injective h
  obtain ⟨h01, h2⟩ := List.append_inj h' (by simp only [List.length_append, kBytes_length])
  obtain ⟨h0, h1⟩ := List.append_inj h01 (by simp only [kBytes_length])
  rw [kBytes_injective h0, kBytes_injective h1, kBytes_injective h2]

/-- **The claim's bytes name the statement**, at a rate exponent. -/
theorem claimBytes_inj (R : ℕ) {x x' : PcsStatement}
    (h : claimBytes ⟨x.n, R⟩ x.commitment x.claim =
      claimBytes ⟨x'.n, R⟩ x'.commitment x'.claim) : x = x' := by
  obtain ⟨n, ⟨root, v⟩, ⟨point, value⟩⟩ := x
  obtain ⟨n', ⟨root', v'⟩, ⟨point', value'⟩⟩ := x'
  have hn : n = n' := by
    have := congrArg List.length h
    rw [length_claimBytes, length_claimBytes] at this
    dsimp only at this
    omega
  subst hn
  simp only [claimBytes, Commitment.bytes] at h
  obtain ⟨h, hvalue⟩ := List.append_inj' h (by simp only [length_elementBytes])
  obtain ⟨h, hpoint⟩ := List.append_inj' h (by
    simp only [length_flatMap_elementBytes, Vector.length_toList])
  obtain ⟨hroot, hv⟩ := List.append_inj' (List.append_cancel_left h) (by
    simp only [length_elementBytes])
  have hp : point = point' := Vector.toList_inj.mp (flatMap_inj_of_length length_elementBytes
    elementBytes_injective (by simp only [Vector.length_toList]) hpoint)
  rw [digestBytes_injective hroot, elementBytes_injective hv, hp, elementBytes_injective hvalue]

/-- The claim's bytes, with the suffix byte, hold the commitment's root at offset `2`. -/
theorem chunkAt_claimBytes (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    chunkAt 5 2 (claimBytes shape commitment claim ++ kit.tag) =
      Merkle.digestBytes commitment.root := by
  simp only [chunkAt, claimBytes, Commitment.bytes, List.append_assoc, List.cons_append,
    List.nil_append, List.drop_succ_cons, List.drop_zero]
  exact List.take_left' (length_digestBytes _)

/-- The length of the claim's bytes with the suffix byte: `91 + 24 n`. -/
theorem length_claimInput (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    (claimBytes shape commitment claim ++ kit.tag).length = 91 + 24 * shape.n := by
  rw [List.length_append, length_claimBytes, show kit.tag.length = 1 from rfl]
  omega

/-- The offsets `pcsRefs` reads the claim's bytes at: `2`. -/
theorem offsOf_claimBytes (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    pcsRefs.offsOf (claimBytes shape commitment claim ++ kit.tag) = [2] := by
  have h := length_claimInput shape commitment claim
  show (if _ = 81 then _ else if _ = 55 then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The claim's bytes are not programmed. -/
theorem not_prog_claimBytes (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    ¬ pcsRefs.prog (claimBytes shape commitment claim ++ kit.tag) := by
  have h := length_claimInput shape commitment claim
  show ¬ (claimBytes shape commitment claim ++ kit.tag).length = 55
  omega

/-! ## The seeding -/

/-- The input of the permutation that seeds the sponge, from the hash of the claim's bytes: its
five words in the first five lanes. -/
def seedOf (digest : Digest320) : KeccakState :=
  seedInput #v[digest[0], digest[1], digest[2], digest[3]] #v[digest[4], 0, 0, 0]

/-- The first five lanes of the seed's input are the digest. -/
theorem laneDigest_seedOf (digest : Digest320) : laneDigest (seedOf digest) = digest := by
  ext i hi
  simp only [laneDigest, Vector.getElem_ofFn]
  interval_cases i <;> simp [seedOf, seedInput, Rom.lane_ofFn]

/-- **The seeding of an opening**: the hash of the claim's bytes, then the permutation of the seed
input of its answer (`claimSeedWithHash`). -/
def pcsSeed (R : ℕ) (x : PcsStatement) : Seed 5 where
  hs := [fun _ ↦ claimBytes ⟨x.n, R⟩ x.commitment x.claim]
  fin ds := seedOf (ds.getD 0 (Vector.replicate 5 0))

/-- The seeding computes the verifier's seed. -/
theorem pcsSeed_run {m : Type → Type} [Monad m] [LawfulMonad m] (H : Bytes → m Digest320)
    (F : KeccakState → m KeccakState) (R : ℕ) (x : PcsStatement) :
    (pcsSeed R x).run H F = claimSeedWithHash H F ⟨x.n, R⟩ x.commitment x.claim := by
  simp only [Seed.run, pcsSeed, Seed.hsRun, List.nil_append, bind_assoc, pure_bind,
    claimSeedWithHash, List.getD_cons_zero, seedOf]

/-! ## The root histories -/

/-- **The out-of-domain point of a root under the table `O`** of answers of the hash oracle:
coordinate `b` is the one `O`'s answer to its input gives. -/
def oodAt (O : Bytes → Digest320) (n : ℕ) (root : Digest320) : List E :=
  (List.range n).map fun b ↦ coordinateOf (O (oodInput n root b ++ [keccakTag]))

@[simp] theorem length_oodAt (O : Bytes → Digest320) (n : ℕ) (root : Digest320) :
    (oodAt O n root).length = n := by
  rw [oodAt, List.length_map, List.length_range]

/-- **The root history of a statement's claims** at the rate exponent `R`, for the word `W₀` under
the commitment's root: the claim's point, the out-of-domain point of the root under the table `O`,
the claim's value and the commitment's value. -/
def pcsRootOf (R : ℕ) (O : Bytes → Digest320) (x : PcsStatement) (W₀ : Word) : List Ev :=
  rootHistory ⟨x.n, R⟩ W₀ x.claim.point.toList (oodAt O x.n x.commitment.root) x.claim.value
    x.commitment.oodValue

/-- **The root history of a statement** at the rate exponent `R`: the scalar of its `n`, then the
root history of its claims on the word given for the commitment's root. A statement that gives no
root gets no word, and its root history is the scalar. -/
def pcsAnyRoot (R : ℕ) (O : Bytes → Digest320) (x : PcsStatement) : List Word → List Ev
  | W₀ :: _ => Ev.read (nScalar x.n) :: pcsRootOf R O x W₀
  | [] => [Ev.read (nScalar x.n)]

/-! ## The family -/

/-- **The seedings of leanPCS's openings** at a rate exponent, for a table `O` of the programmed
answers: `pcsRefs`' reading of the hash inputs, the seeding `pcsSeed`, the commitment's root given
by the statement at a valid shape, a tree of `rootHeight` levels with leaves and rows of `2^6`
words, and the root histories `pcsAnyRoot`. -/
def pcsSeeds (R : ℕ) (O : Bytes → Digest320) : SeedsGen kit PcsStatement where
  toHashRefs := pcsRefs
  seed := pcsSeed R
  pre x := if Shape.Valid ⟨x.n, R⟩ then
    [(x.commitment.root, rootHeight ⟨x.n, R⟩, 2 ^ laneBits, 2 ^ laneBits)] else []
  root := pcsAnyRoot R O
  refs x ds hds i hi := by
    have hl : ds.length = 1 := hds
    have hd0 : ds.getD 0 (Vector.replicate 5 0) = ds[0] := by
      simp [List.getD_eq_getElem?_getD, hl]
    rw [hl] at hi
    interval_cases i
    left
    show laneDigest (seedOf (ds.getD 0 _)) = ds[0]
    rw [laneDigest_seedOf, hd0]
  preRefs x ds _ r hr := by
    by_cases hv : Shape.Valid ⟨x.n, R⟩
    · rw [ite_eq_left hv, List.mem_singleton] at hr
      subst hr
      exact ⟨0, _, rfl, 2, by rw [offsOf_claimBytes]; exact List.mem_singleton_self 2,
        chunkAt_claimBytes _ _ _⟩
    · rw [ite_eq_right hv] at hr
      exact absurd hr List.not_mem_nil
  seedOff x f hf ds := by
    obtain rfl := List.mem_singleton.mp hf
    exact not_prog_claimBytes _ _ _
  cap0 x ds := capOf_seedInput _ _
  inj H hH x x' ds ds' ha ha' he := by
    have hl : ds.length = 1 := ha.1
    have hl' : ds'.length = 1 := ha'.1
    have hiv : ds.getD 0 (Vector.replicate 5 0) = ds'.getD 0 (Vector.replicate 5 0) := by
      have := congrArg (laneDigest (w := 5)) he
      simpa [pcsSeed, laneDigest_seedOf] using this
    obtain ⟨f0, hf0, hH0⟩ := ha.2 0 (by omega)
    obtain ⟨f0', hf0', hH0'⟩ := ha'.2 0 (by omega)
    simp only [pcsSeed, List.getElem?_cons_zero, Option.some.injEq] at hf0 hf0'
    subst hf0 hf0'
    have e0 : ds[0] = ds'[0] := by
      simpa [List.getD_eq_getElem?_getD, hl, hl'] using hiv
    rw [e0] at hH0
    exact claimBytes_inj R (hH _ _ _ (not_prog_claimBytes _ _ _) (not_prog_claimBytes _ _ _)
      hH0 hH0')

instance (R : ℕ) (O : Bytes → Digest320) : DecidablePred (pcsSeeds R O).prog :=
  inferInstanceAs (DecidablePred pcsRefs.prog)

end LeanPcs

end
