/-
  LeanVM.Guest.B1.Whir.Lam

  A non-final level's batching challenge `λ` (`osLam`), soundly.
-/

module

import LeanVM.Guest.B1.Whir.SlowSpec
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Whir.IsZeroDef
public import LeanVM.Guest.B1.Whir.Commit
import LeanVM.Guest.B1.Fs.Templates
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The batching challenge

`squeeze`: the query message's last squeeze, a permutation of the carried state (the zero run's
cells for the rate), `λ` its first cell and `μ` constrained by `(λ + is_zero(λ))·μ = 1`.
`osLam_sound`: on a table's reader, that is `Fs.squeeze`, the token after it naming its state, and
`λ·μ = 1` where `λ ≠ 0`.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {c : OsCfg}

/-- What a non-final level's batching challenge leaves, from the token naming `S`: `λ`
and the token of `Fs.squeeze` of the carried sponge, `λ·μ = 1` where `λ ≠ 0`. -/
structure LamOut (rd : Reader) (σ : Val) (S : KeccakState) (st st' : OsSt) : Prop where
  lam : σ (.n st'.lam) = (⟨S, []⟩ : Fs).squeeze.1
  tok : rd.TokenOf (σ (.n st'.tok)) (⟨S, []⟩ : Fs).squeeze.2.state
  inv : σ (.n st'.lam) ≠ 0 → σ (.n st'.lam) * σ (.n st'.lamInv) = 1
  cur : st'.cur σ = st.cur σ
  mats : st'.mats = st.mats
  co : st'.co = st.co
  claim : st'.claim = st.claim

/-- **A non-final level's batching challenge, soundly**, on a table's reader. -/
theorem osLam_sound (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) (hz : PadZ σ c)
    {st : OsSt} {S : KeccakState} (ht : rd.TokenOf (σ (.n st.tok)) S)
    (hiz : ∀ a r, C fn_idx% «is_zero» a r → MeaningIsZero a r)
    (hok : AllOk C rd σ (osLam c st).1) : LamOut rd σ S st (osLam c st).2 := by
  unfold osLam at hok ⊢
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, stmtOk_call, holds_const, holds_mul,
    holds_add, osCst, osMul, osAdd] at hok
  obtain ⟨hK, one, hiz0, hadd, hinv⟩ := hok
  rw [stmtOk_osKeccak (osMsg_length _ _), osMsg_tag hz.1 hz.2 (ps := []) rfl (by simp) (by simp)]
    at hK
  obtain ⟨h1, h2, -⟩ := hK.squeeze (s := ⟨S, []⟩) hf hrows (by simp) ht
  refine ⟨h1, h2, ?_, rfl, rfl, rfl, rfl⟩
  show σ (.n st.k) ≠ 0 → σ (.n st.k) * σ (.n (st.k + 6)) = 1
  intro h0
  have hz' := zeroOf_of_meaning (hiz _ _ (by simpa using hiz0))
  simp only [zeroOf, h0, ↓reduceIte] at hz'
  rw [hz', add_zero] at hadd
  rw [mul_comm, ← hadd, ← hinv, one]
  exact word_one

end
end LeanVM.Guest.B1.Whir
