/-
  LeanVM.Guest.B1.Fs.SqueezesW

  Runs of squeezes whose permutations write the Spec's words, and their honest construction.
-/

module

public import LeanVM.Guest.B1.Fs.Templates

/-!
# Squeezes writing the Spec's words

* `SqueezesW rd k S t rs t'`: `SqueezesR` from the state `S` whose permutations write their sponges' words, the
  `i`-th `((⟨S, []⟩ : Fs).squeezeN i).2.perm`'s (`SqueezesW.toR`); `SqueezesW.free`: the honest squeezes, their
  challenges `Fs.squeezeN`'s, the token returned any word past the first squeeze.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

@[expose] public section

/-- **Squeezes whose permutations write the Spec's words**: `SqueezesR` from the state `S`, nothing waiting, each
permutation writing its sponge's challenge and second cell. -/
def SqueezesW (rd : Reader) : ℕ → KeccakState → E → List E → E → Prop
  | 0, _, t, rs, t' => rs = [] ∧ t' = t
  | k + 1, S, t, rs, t' => ∃ t1 rs', PermR rd t (obsMsgs [] 0) (challengeOf (⟨S, []⟩ : Fs).perm)
      (powCell (⟨S, []⟩ : Fs).perm) t1 ∧ rs = challengeOf (⟨S, []⟩ : Fs).perm :: rs' ∧
      SqueezesW rd k (⟨S, []⟩ : Fs).perm t1 rs' t'

/-- `SqueezesW` is a run of squeezes' relation. -/
theorem SqueezesW.toR {rd : Reader} : ∀ {k : ℕ} {S : KeccakState} {t : E} {rs : List E} {t' : E},
    SqueezesW rd k S t rs t' → SqueezesR rd k t rs t'
  | 0, _, _, _, _, h => h
  | _ + 1, _, _, _, _, ⟨t1, rs', hp, hrs, h⟩ => ⟨_, _, t1, rs', hp, hrs, SqueezesW.toR h⟩

/-- **The honest squeezes** on a free reader: from any token, the challenges `Fs.squeezeN`'s, every permutation
writing its sponge's words, every token after the first `t'`. -/
theorem SqueezesW.free {rd : Reader} (hf : rd.free = true) : ∀ (k : ℕ) (S : KeccakState) (t t' : E),
    (k = 0 → t' = t) → SqueezesW rd k S t ((⟨S, []⟩ : Fs).squeezeN k).1 t'
  | 0, _, _, _, h => ⟨rfl, h rfl⟩
  | k + 1, _, _, t', _ => ⟨t', _, PermR.free hf _ _ _ _ _, rfl, SqueezesW.free hf k _ t' t' fun _ ↦ rfl⟩

/-- **The sponge after `i + 1` squeezes from `S`** is the one after `i` from its first permutation: the `i`-th
permutation of `SqueezesW rd k S` permutes `((⟨S, []⟩ : Fs).squeezeN i).2`. -/
theorem squeezeN_succ_from (S : KeccakState) (i : ℕ) :
    ((⟨S, []⟩ : Fs).squeezeN (i + 1)).2 = ((⟨(⟨S, []⟩ : Fs).perm, []⟩ : Fs).squeezeN i).2 := rfl

end
end LeanVM.Guest.B1
