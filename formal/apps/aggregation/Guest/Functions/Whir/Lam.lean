/-
  Guest.Functions.Whir.Lam

  A non-final level's batching challenge `λ` (`osLam`), soundly.
-/

module

import Guest.Functions.Whir.SlowSpec
public import Guest.Data.NameStrings
public import Guest.Functions.Whir.IsZeroDef
public import Guest.Functions.Whir.Commit
import Guest.Functions.FiatShamir.Templates
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The batching challenge

`squeeze`: the query message's last squeeze, a permutation of the carried state (the zero run's
cells for the rate), `λ` its first cell and `μ` constrained by `(λ + is_zero(λ))·μ = 1`.
`osLam_sound`: that is `Fs.squeeze` from the state loaded through the sponge's pointer, the pointer
after it naming its state, and `λ·μ = 1` where `λ ≠ 0`.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {c : OsCfg}

/-- What a non-final level's batching challenge leaves, from the sponge holding `S`: `λ` and the
sponge holding the state of `Fs.squeeze` of the carried sponge (its output run), `λ·μ = 1` where
`λ ≠ 0`; the padding run set. -/
structure LamOut (rd : Reader) (σ : Val) (S : KeccakState) (st st' : OsSt) : Prop where
  lam : σ (.n st'.lam) = (⟨S, []⟩ : Fs).squeeze.1
  sp : SpOf rd σ st' (⟨S, []⟩ : Fs).squeeze.2.state
  pad : PadOk σ st'.pad
  inv : σ (.n st'.lam) ≠ 0 → σ (.n st'.lam) * σ (.n st'.lamInv) = 1
  cur : st'.cur σ = st.cur σ
  mats : st'.mats = st.mats
  co : st'.co = st.co
  claim : st'.claim = st.claim

/-- **A non-final level's batching challenge, soundly.** -/
theorem osLam_sound {st : OsSt} (hp : PadOk σ st.pad) {S : KeccakState}
    (ht : SpOf rd σ st S)
    (hiz : ∀ a r, C fn_idx% «is_zero» a r → MeaningIsZero a r)
    (hok : AllOk C rd σ (osLam st).1) : LamOut rd σ S st (osLam st).2 := by
  unfold osLam at hok ⊢
  simp only [allOk_append] at hok
  obtain ⟨hst, hpd, hok⟩ := hok
  have hz := osPad_ok hp hpd
  obtain ⟨ss, p, j, e⟩ : ∃ ss p j, osPad st.pad (st.k + 5) = (ss, p, j) := ⟨_, _, _, rfl⟩
  simp only [e] at hz hok ⊢
  have hz' : PadRunOk σ (p + 1 - 1) := by simpa using hz
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, stmtOk_call, holds_const, holds_mul,
    holds_add, osCst, osMul, osAdd] at hok
  obtain ⟨hK, one, hiz0, hadd, hinv⟩ := hok
  have rK := osPerm_run (ps := []) rfl (by simp) rfl (by simp) hz' (by omega) (osStIn_cap hst ht) hK
  refine ⟨(runOf_osRun rK 0 (by omega)).trans (cellsOfState_zero _), rK,
    fun _ h ↦ by cases Option.some.inj h; exact hz, ?_, rfl, rfl, rfl, rfl⟩
  show σ (.n j) ≠ 0 → σ (.n j) * σ (.n (j + 16)) = 1
  intro h0
  have hz0 := zeroOf_of_meaning (hiz _ _ (by simpa using hiz0))
  simp only [zeroOf, h0, ↓reduceIte] at hz0
  rw [hz0, add_zero] at hadd
  rw [mul_comm, ← hadd, ← hinv, one]
  exact word_one

end
end LeanVM.Guest.Functions.Whir
