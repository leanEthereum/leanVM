/-
  LeanVM.Guest.B1.Fs.SpecWords

  The Spec's data words of the guest's Fiat-Shamir permutations, and the template relations whose honest
  constructions write them.
-/

module

public import LeanVM.Guest.B1.Fs.PermKeccak
public import LeanVM.Guest.B1.Digest.Chain
public import LeanVM.Guest.B1.Fs.SqueezesW

/-!
# The Spec's words of the permutations

A `KECCAK` atom writes data words (a challenge cell, a second cell) and a token. On a free reader the template
relations (`PermR`, `MsgR`, `SqueezesR`, `ChainR`) hold of any words, while `KeccakExact` asks the data words to be
the cells of the output of the state the atom continues. This file names those cells as the Spec computes them and
gives the relations whose permutations write them, with their honest constructions on a free reader and their maps
to the template relations. Token words are left to the caller.

* `permWords S m`: the challenge cell and second cell of `fs_perm` over the message words `m` continuing `S`;
  `permWords_perm`: on the carried sponge `s`, `challengeOf s.perm` and `powCell s.perm`;
  `keccakExact_permWords`: `fs_perm`'s atom is exact from its words and its tokens.
* `msgSponges S ps`: the sponges a message's permutations permute (`MsgR`), from `S`: each full block of four with
  more after it, then the rest; `msgLast` the last one, `msgLast_perm` its permutation (the message absorbed).
  `MsgW rd S ps t c d t'`: `MsgR` whose permutations write their sponges' words (`MsgW.toR`); `MsgW.free`: the
  honest message on a free reader.
* Runs of squeezes writing their sponges' words: `SqueezesW`, in `B1.Fs.SqueezesW`.
* `chainFlags_w0`, `chainFlags_w1`: a padded chain (`ChainR`) writes data words only at the last block of a final
  chain, its words `out`, which its caller gives; every other block writes a token alone.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Guest.EndExec

@[expose] public section

/-! ## One permutation -/

/-- **The Spec's data words of `fs_perm`** over the message words `m`, continuing `S`: its output's challenge cell
and second cell. -/
def permWords (S : KeccakState) (m : List E) : E × E :=
  (firstOutputCell (plainOut fsFlags (cells9 m) 0 S), secondOutputCell fsFlags.trunc (plainOut fsFlags (cells9 m) 0 S))

/-- **On the carried sponge** they are its permutation's challenge and second cell. -/
theorem permWords_perm {s : Fs} (hlen : s.pend.length ≤ 4) :
    permWords s.state (permMsgs s.pend) = (challengeOf s.perm, powCell s.perm) := by
  rw [permWords, plainOut_perm hlen, Keccak.challengeOf_eq]
  rfl

/-- `permWords_perm` over the tagged scalars `ps`. -/
theorem permWords_tag {S : KeccakState} {ps : List (E × ℕ)} (hlen : ps.length ≤ 4) :
    permWords S (tagMsgs ps) = (challengeOf (⟨S, ps⟩ : Fs).perm, powCell (⟨S, ps⟩ : Fs).perm) := by
  rw [tagMsgs_eq ps hlen]
  exact permWords_perm (s := ⟨S, ps⟩) hlen

/-- **`fs_perm`'s atom is exact from its words**: its token naming `S`, it writes the Spec's words over its message
words and a token naming its output. -/
theorem keccakExact_permWords {rd : Reader} {σ : Val} {msgs : List V} {tok c d t' : V} {S : KeccakState}
    (ht : rd.TokenOf (σ tok) S) (hw : (σ c, σ d) = permWords S (msgs.map σ))
    (ht' : rd.TokenOf (σ t') (plainOut fsFlags (cells9 (msgs.map σ)) 0 S)) :
    KeccakExact rd σ (.keccak msgs tok [c, d, t'] 0 fsFlags) := by
  obtain ⟨h0, h1⟩ := Prod.mk.inj hw
  exact keccakExact_plain fsFlags_plain (by decide) (fun _ ↦ ht) (fun h ↦ absurd h (by decide)) (fun _ ↦ h0)
    (fun _ ↦ h1) (fun _ ↦ ht')

/-! ## A message -/

/-- **The sponges a message's permutations permute** (`MsgR`), from `S`: each full block of four with more after
it, then the rest. -/
def msgSponges (S : KeccakState) : List (E × ℕ) → List Fs
  | a :: b :: e :: f :: g :: rest => ⟨S, [a, b, e, f]⟩ :: msgSponges (⟨S, [a, b, e, f]⟩ : Fs).perm (g :: rest)
  | ps => [⟨S, ps⟩]

/-- The last sponge a message's permutations permute. -/
def msgLast (S : KeccakState) : List (E × ℕ) → Fs
  | a :: b :: e :: f :: g :: rest => msgLast (⟨S, [a, b, e, f]⟩ : Fs).perm (g :: rest)
  | ps => ⟨S, ps⟩

/-- Each of them takes at most four scalars. -/
theorem msgSponges_pend : ∀ (S : KeccakState) (ps : List (E × ℕ)), ∀ s ∈ msgSponges S ps, s.pend.length ≤ 4
  | S, a :: b :: e :: f :: g :: rest, s, hs => by
    rw [msgSponges, List.mem_cons] at hs
    rcases hs with rfl | hs
    · simp
    · exact msgSponges_pend _ _ s hs
  | _, [], s, hs | _, [_], s, hs | _, [_, _], s, hs | _, [_, _, _], s, hs | _, [_, _, _, _], s, hs => by
    simp only [msgSponges, List.mem_singleton] at hs
    subst hs
    simp

theorem msgLast_block (S : KeccakState) (a b e f g : E × ℕ) (rest : List (E × ℕ)) :
    msgLast S (a :: b :: e :: f :: g :: rest) = msgLast (⟨S, [a, b, e, f]⟩ : Fs).perm (g :: rest) := by
  rw [msgLast]

theorem msgLast_short (S : KeccakState) : ∀ (ps : List (E × ℕ)), ps.length ≤ 4 → msgLast S ps = ⟨S, ps⟩
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ => rfl
  | _ :: _ :: _ :: _ :: _ :: _, h => by simp only [List.length_cons] at h; omega

/-- The last one takes at most four scalars. -/
theorem msgLast_pend : ∀ (S : KeccakState) (ps : List (E × ℕ)), (msgLast S ps).pend.length ≤ 4
  | _, _ :: _ :: _ :: _ :: g :: rest => by rw [msgLast_block]; exact msgLast_pend _ (g :: rest)
  | S, [] | S, [_] | S, [_, _] | S, [_, _, _] | S, [_, _, _, _] => by
    rw [msgLast_short S _ (by simp)]
    simp

/-- A full block with more after it is permuted before the rest is absorbed. -/
theorem absorbPairs_block (S : KeccakState) (a b e f g : E × ℕ) (rest : List (E × ℕ)) :
    (⟨S, []⟩ : Fs).absorbPairs (a :: b :: e :: f :: g :: rest) =
      (⟨(⟨S, [a, b, e, f]⟩ : Fs).perm, []⟩ : Fs).absorbPairs (g :: rest) := by
  have h4 : (⟨S, []⟩ : Fs).absorbPairs [a, b, e, f] = ⟨S, [a, b, e, f]⟩ := by
    rw [Fs.absorbPairs_short _ _ (by simp), List.nil_append]
  rw [show a :: b :: e :: f :: g :: rest = [a, b, e, f] ++ g :: rest from rfl, Fs.absorbPairs, List.foldl_append]
  change ((⟨S, []⟩ : Fs).absorbPairs [a, b, e, f]).absorbPairs (g :: rest) = _
  rw [h4]
  have h5 : (⟨S, [a, b, e, f]⟩ : Fs).absorb g.1 g.2 = (⟨(⟨S, [a, b, e, f]⟩ : Fs).perm, []⟩ : Fs).absorb g.1 g.2 := by
    unfold Fs.absorb
    have e1 : (⟨S, [a, b, e, f]⟩ : Fs).pend.length = rateScalars := rfl
    have e2 : ¬ (⟨(⟨S, [a, b, e, f]⟩ : Fs).perm, []⟩ : Fs).pend.length = rateScalars := by simp [rateScalars]
    simp only [e1, e2, ↓reduceIte]
    rfl
  simp only [Fs.absorbPairs, List.foldl_cons, h5]

/-- **The last sponge's permutation is the message absorbed**, as `MsgR.sound` states it. -/
theorem msgLast_perm : ∀ (S : KeccakState) (ps : List (E × ℕ)),
    (msgLast S ps).perm = ((⟨S, []⟩ : Fs).absorbPairs ps).perm
  | S, a :: b :: e :: f :: g :: rest => by rw [msgLast_block, msgLast_perm, absorbPairs_block]
  | S, [] | S, [_] | S, [_, _] | S, [_, _, _] | S, [_, _, _, _] => by
    rw [msgLast_short S _ (by simp), Fs.absorbPairs_short _ _ (by simp), List.nil_append]

/-- **A message whose permutations write the Spec's words**: `MsgR` from the state `S`, each permutation writing
its sponge's challenge and second cell. -/
def MsgW (rd : Reader) : KeccakState → List (E × ℕ) → E → E → E → E → Prop
  | S, a :: b :: e :: f :: g :: rest, t, c, d, t' => ∃ t1,
      PermR rd t (tagMsgs [a, b, e, f]) (challengeOf (⟨S, [a, b, e, f]⟩ : Fs).perm)
        (powCell (⟨S, [a, b, e, f]⟩ : Fs).perm) t1 ∧ MsgW rd (⟨S, [a, b, e, f]⟩ : Fs).perm (g :: rest) t1 c d t'
  | S, ps, t, c, d, t' => PermR rd t (tagMsgs ps) c d t' ∧ c = challengeOf (⟨S, ps⟩ : Fs).perm ∧
      d = powCell (⟨S, ps⟩ : Fs).perm

/-- `MsgW` is a message's relation. -/
theorem MsgW.toR {rd : Reader} : ∀ {S : KeccakState} {ps : List (E × ℕ)} {t c d t' : E},
    MsgW rd S ps t c d t' → MsgR rd ps t c d t'
  | _, _ :: _ :: _ :: _ :: _ :: _, _, _, _, _, ⟨t1, hp, h⟩ => ⟨_, _, t1, hp, MsgW.toR h⟩
  | _, [], _, _, _, _, h | _, [_], _, _, _, _, h | _, [_, _], _, _, _, _, h | _, [_, _, _], _, _, _, _, h
  | _, [_, _, _, _], _, _, _, _, h => h.1

/-- **The honest message** on a free reader: from any token, every permutation writes its sponge's words, the last
`msgLast`'s, the tokens between them `0`. -/
theorem MsgW.free {rd : Reader} (hf : rd.free = true) : ∀ (S : KeccakState) (ps : List (E × ℕ)) (t t' : E),
    MsgW rd S ps t (challengeOf (msgLast S ps).perm) (powCell (msgLast S ps).perm) t'
  | S, a :: b :: e :: f :: g :: rest, _, t' => by
    rw [msgLast_block]
    exact ⟨0, PermR.free hf _ _ _ _ _, MsgW.free hf _ (g :: rest) 0 t'⟩
  | S, [], _, _ | S, [_], _, _ | S, [_, _], _, _ | S, [_, _, _], _, _ | S, [_, _, _, _], _, _ => by
    rw [msgLast_short S _ (by simp)]
    exact ⟨PermR.free hf _ _ _ _ _, rfl, rfl⟩

/-! ## Padded chains -/

open Digest in
/-- A chain block writes its first data word only as the last block of a final chain. -/
theorem chainFlags_w0 {cont final : Bool} {oc B k : ℕ} (h : (chainFlags cont final oc B k).w0 = true) :
    final = true ∧ k + 1 = B := by
  simpa [chainFlags] using h

open Digest in
/-- A chain block writes its second data word only as the last block of a final chain of two words. -/
theorem chainFlags_w1 {cont final : Bool} {oc B k : ℕ} (h : (chainFlags cont final oc B k).w1 = true) :
    final = true ∧ k + 1 = B ∧ oc = 2 := by
  simpa [chainFlags] using h

end
end LeanVM.Guest.B1
