module

public import LeanVM.Pcs.Sound.Extractor
public import LeanVM.Protocol.Compile.Rom.Off

/-!
# Tree safety from the engine's generalized failure condition

The random-oracle engine's general theorem (`romSound_logGen`,
`LeanVM.Protocol.Compile.Rom.SoundG`) is proved with Keccak-256 programmed on the 47-byte inputs,
the out-of-domain inputs. Its failure condition `Fail R` reads a `HashRefs`: each hash input holds
earlier answers at its own offsets (`0` and `32` at 64 bytes, `13` at 47 bytes for leanPCS), and
the answers of the programmed entries are **not read**, as they are not drawn. So a log without
that failure is safe off its 47-byte entries only:

* `TreeSafeOff`: `TreeSafe` of the entries that are not of 47 bytes; the 47-byte inputs still count
  as holders of the root at offset `13`.
* `treeSafeOff_of_not_fail`: a log without failure is `TreeSafeOff`, for a `HashRefs` with
  leanPCS's offsets that programs 47-byte inputs only. It is a fact of the log, the same in the
  lazy experiment and in a programmed one.
* `treeSafe_of_not_fail_gen`: with nothing programmed, the whole of `TreeSafe`.

`TreeSafe` itself does not follow: the answer to a 47-byte input may equal an earlier answer, a
child of a node or a root in an earlier out-of-domain input, and the engine's bound does not
count that event. What the tree's reading needs follows without it, from `¬ Fail R ℓ`, once the
tree is read off the entries that are not of 47 bytes:

* `wordAt_take_eq_of_not_fail`: the word under a root is stable from a prefix on, if the root's
  entries, the 47-byte ones apart, are in the prefix (`HEntriesBeforeOff`), which holds without a
  root hit (`hEntriesBeforeOff_of_not_rootHit`) and before an entry that answers one of the root's
  out-of-domain coordinates (`hEntriesBeforeOff_of_ood`);
* `wordAt_restrictOff`, `answersInj_restrictOff_lookH`: the word is the one read off the answers
  with the 47-byte inputs dropped, and those answers are injective.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Extraction

/-- **No fresh hash answer to an input that is not of 47 bytes predicts a tree**: `TreeSafe` of
the entries whose answers are drawn when Keccak-256 is programmed on the 47-byte inputs. -/
def TreeSafeOff (ℓ : Log) : Prop :=
  ∀ (j : ℕ) (hj : j < ℓ.length) (x : Bytes) (u : Digest256), ℓ[j] = .inl (x, u) →
    x.length ≠ 47 → ¬ PredictsTree (ℓ.take j) u

theorem TreeSafe.off {ℓ : Log} (h : TreeSafe ℓ) : TreeSafeOff ℓ :=
  fun j hj x u he _ ↦ h j hj x u he

/-- **leanPCS's reading of the hash inputs**: a `HashRefs` that programs 47-byte inputs only, with
the offsets `0` and `32` at 64-byte inputs and `13` at 47-byte inputs. -/
structure PcsRefs (R : HashRefs) : Prop where
  /-- Only 47-byte inputs are programmed. -/
  prog : ∀ x, R.prog x → x.length = 47
  /-- A 64-byte input holds earlier answers at `0` and `32`. -/
  node : ∀ y : Bytes, y.length = 64 → 0 ∈ R.offsOf y ∧ 32 ∈ R.offsOf y
  /-- A 47-byte input holds an earlier answer at `13`. -/
  ood : ∀ y : Bytes, y.length = 47 → 13 ∈ R.offsOf y

/-- A tree prediction is a failing answer, for leanPCS's reading of the hash inputs. -/
theorem badH_of_predictsTree {R : HashRefs} (hR : PcsRefs R) {ℓ : Log} (x : Bytes)
    {u : Digest256} (hp : PredictsTree ℓ u) : BadH R ℓ x u := by
  rcases hp with hout | ⟨y, hy, (⟨hl, hc | hc⟩ | ⟨hl, hc⟩)⟩
  · exact Or.inl hout
  · exact Or.inr (Or.inl ⟨y, List.mem_cons_of_mem _ hy, 0, (hR.node y hl).1, hc⟩)
  · exact Or.inr (Or.inl ⟨y, List.mem_cons_of_mem _ hy, 32, (hR.node y hl).2, hc⟩)
  · exact Or.inr (Or.inl ⟨y, List.mem_cons_of_mem _ hy, 13, hR.ood y hl, hc⟩)

/-- **The engine's generalized failure condition gives tree safety off the 47-byte entries.** -/
theorem treeSafeOff_of_not_fail {R : HashRefs} (hR : PcsRefs R) {ℓ : Log} (h : ¬ Fail R ℓ) :
    TreeSafeOff ℓ :=
  fun _ hj x _ he hx hp ↦
    not_badH_of_not_fail h hj he (fun hpx ↦ hx (hR.prog x hpx)) (badH_of_predictsTree hR x hp)

/-- With nothing programmed, the engine's generalized failure condition gives `TreeSafe`. -/
theorem treeSafe_of_not_fail_gen {R : HashRefs} (hR : PcsRefs R) (hprog : ∀ x, ¬ R.prog x)
    {ℓ : Log} (h : ¬ Fail R ℓ) : TreeSafe ℓ :=
  fun _ hj x _ he hp ↦ not_badH_of_not_fail h hj he (hprog x) (badH_of_predictsTree hR x hp)

/-- Without a root hit from `k` on, the root's entries are in the prefix of length `k`. -/
theorem hEntriesBeforeOff_of_not_rootHit {S : Bytes → Prop} {ℓ : Log} {root : Digest256} {k : ℕ}
    (h : ¬ RootHit root k ℓ) : HEntriesBeforeOff S ℓ root k := by
  intro i hi x hei _
  by_contra hik
  exact h ⟨i, hi, by omega, x, hei⟩

/-- Without failure, the root's entries, the programmed ones apart, are in the prefix before an
entry that answers one of its out-of-domain coordinates. -/
theorem hEntriesBeforeOff_of_ood {R : HashRefs} (hR : PcsRefs R) {ℓ : Log} (hf : ¬ Fail R ℓ)
    {j : ℕ} (hj : j < ℓ.length) {shape : Shape} {root : Digest256} {index b : ℕ} {u : Digest256}
    (hej : ℓ[j] = .inl (oodInput shape root index b, u)) : HEntriesBeforeOff R.prog ℓ root j :=
  fun _ hi _ hei hx ↦ lt_of_chunk hf hi hj hei hej
    (hR.ood _ (length_oodInput shape root index b)) (chunkAt_oodInput shape root index b) hx

/-- **The word under a root is stable** from a prefix on, without failure, if the root's entries,
the programmed ones apart, are in the prefix. -/
theorem wordAt_take_eq_of_not_fail {R : HashRefs} {ℓ : Log} (hf : ¬ Fail R ℓ) (j : ℕ)
    (level : Level) (shape : Shape) {root : Digest256}
    (hroot : HEntriesBeforeOff R.prog ℓ root j) :
    wordAt (ℓ.take j) level shape root = wordAt ℓ level shape root :=
  extract_take_eq_off hf hroot level.logDomain shape.lanes

/-- The word under a root is read off the answers that are not programmed. -/
theorem wordAt_restrictOff (R : HashRefs) [DecidablePred R.prog] (ℓ : Log) (level : Level)
    (shape : Shape) (root : Digest256) :
    committedWord (restrictOff R.prog (lookH ℓ)) root level.logDomain shape.lanes =
      wordAt ℓ level shape root :=
  extract_restrictOff R (lookH ℓ) root level.logDomain shape.lanes

/-- Without failure, the answers of a log that are not programmed have no collision. -/
theorem answersInj_restrictOff_lookH {R : HashRefs} [DecidablePred R.prog] {ℓ : Log}
    (hf : ¬ Fail R ℓ) :
    LeanVM.Extraction.MerkleProofs.AnswersInj (restrictOff R.prog (lookH ℓ)) :=
  answersInj_restrictOff (answersInjOff_lookH hf)

end LeanPcs

end
