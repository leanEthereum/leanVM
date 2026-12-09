/-
  LeanVM.Guest.CoreMode.Fam.RefKeccakSteps

  `KeccakExact` of a plain `KECCAK` atom from the state it continues.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKeccak

/-!
# A plain step

`plainOut flags cells imm S` is the output of a plain `KECCAK` over the message cells `cells` and the immediate
`imm`, continuing `S` under `cont`. `keccakExact_plain`: a plain atom without a stream write, continuing the state
`S` its token names (the zero state when it is fresh), whose written words are its output's cells and whose next
token names its output, is exact. `keccakExact_block` (`RefKeccak.lean`) is its case of a sponge block.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

/-- The output of a plain `KECCAK` over the message cells `cells` and the immediate `imm`, continuing `S` under
`cont`. -/
def plainOut (flags : KeccakFlags) (cells : Fin 9 → E) (imm : ℕ) (S : KeccakState) : KeccakState :=
  keccakF1600 (if flags.cont then addStates (messageState (withImmediate cells (K.ofBits imm)) flags.odd) S
    else messageState (withImmediate cells (K.ofBits imm)) flags.odd)

/-- **A plain step is exact**: a plain atom without a stream write, continuing the state `S` its token names (the
zero state when fresh), its written words its output's cells, its next token naming its output. -/
theorem keccakExact_plain {rd : Reader} {σ : Val} {msgs : List V} {tok : V} {outs : List V} {imm : ℕ}
    {flags : KeccakFlags} {S : KeccakState} (hf : plainFlags flags = true) (hsw : flags.sw = none)
    (hprev : flags.cont = true → rd.TokenOf (σ tok) S) (hfresh : flags.cont = false → S = zeroState)
    (h0 : flags.w0 = true →
      (outs.map σ).getD 0 0 = firstOutputCell (plainOut flags (cells9 (msgs.map σ)) imm S))
    (h1 : flags.w1 = true →
      (outs.map σ).getD 1 0 = secondOutputCell flags.trunc (plainOut flags (cells9 (msgs.map σ)) imm S))
    (hmore : flags.more = true →
      rd.TokenOf ((outs.map σ).getD 2 0) (plainOut flags (cells9 (msgs.map σ)) imm S)) :
    KeccakExact rd σ (.keccak msgs tok outs imm flags) := by
  have hlink : flags.linked = flags.cont := by
    simp only [plainFlags, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hf
    simp [KeccakFlagBits.linked, hf]
  unfold KeccakExact
  refine ⟨S, default, _, ?_, keccakInput_plain hf _ _ _ _, ?_⟩
  · rw [hlink]
    cases hc : flags.cont
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hfresh hc
    · simp only [↓reduceIte]; exact hprev hc
  dsimp only
  rw [cellsOf_plain hf, hsw]
  exact ⟨⟨h0, h1⟩, hmore⟩

end

end LeanVM.Guest.EndExec
