module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Cuts
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispEnter

/-!
# `map_collect`'s `BitFold`s dispatch: the words back at `c883` (x86-64)

`WordKind`: what each word of `c883` is after the dispatch: the word the dispatch writes in its
`IN_TASK` slot (`itWord`), a word of the head's cut `c746` in the frame off the site's slots, or a
GOT slot. `Disp1Done` checks every word of `c883` is one of them (`c883_words`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

/-- `IN_TASK`'s address at code `32`, the word the dispatch writes in its slot. -/
def itWord : Write := ⟨0, 48, 8, .var 112⟩

/-- **A word of `c883`**: `itWord`; a ghost-only word of `c746` in the frame's region from offset
`16`, off `kitK1`'s slots (`48`–`56`, `64`–`76`); or the GOT slot of a runtime function `l`, region
`r` of `c746`'s labels. -/
def WordKind (w : Write) : Prop :=
  w = itWord ∨
    (w ∈ c746.words ∧ w.v.ghostOnly = true ∧ w.r = 0 ∧ 16 ≤ w.off ∧ w.off + w.n ≤ 2016 ∧
      (w.off + w.n ≤ 48 ∨ 56 ≤ w.off) ∧ (w.off + w.n ≤ 64 ∨ 76 ≤ w.off)) ∨
    ∃ l ∈ gotS, l ∈ runtimeSyms ∧ c746.labels.lookup (gotLabel l) = some w.r ∧ w.off = 0 ∧
      w.n = 8 ∧ w.v = .label l

instance : DecidablePred WordKind := fun w ↦ by unfold WordKind; infer_instance

end


end ProverX64V3Clmul.KeccakGkr.Prove
