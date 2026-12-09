/-
  LeanVM.Guest.B1.Whir.CLvLam

  A non-final level's batching challenge honestly: the squeeze's permutation, `λ` and `1/(λ + is_zero(λ))`.
-/

module

public import LeanVM.Guest.B1.Whir.SlowSpec
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Whir.CLvMsg
public import LeanVM.Guest.B1.Whir.RoundComplete
public import LeanVM.Guest.B1.Whir.OsSites
import LeanVM.Guest.B1.Whir.RoundSound
import LeanVM.Guest.B1.Whir.CAtoms
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The batching challenge, honestly

`osLam_complete`: the squeeze's permutation `lamS S` of the sponge's state; `λ` its challenge,
its zero flag (`is_zero`) and `μ = 1/(λ + is_zero(λ))` (`lamInvOf`); its one call's values
`[λ, is_zero(λ)]`; the permutation writing its sponge's words (`osLamSite`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {M : Reader → Prop} {H : CallRel → Reader → Prop} {c : OsCfg}

/-- The squeeze's permutation on the state `S`. -/
def lamS (S : KeccakState) : KeccakState := (⟨S, []⟩ : Fs).perm

/-- The values after the squeeze's permutation (`λ` its challenge): one, `λ`'s zero flag, `λ` plus
it and `μ`. -/
def lamVals (S : KeccakState) : List E :=
  [word 1 0, zeroOf (challengeOf S), challengeOf S + zeroOf (challengeOf S), lamInvOf (challengeOf S)]

/-- **The batching challenge, honestly**, from the sponge's state `S`. -/
theorem osLam_complete {st : OsSt} (σ : Val) (hsf : st.Sf c) (hok : ∀ C rd, HM M H C rd → st.Ok c σ)
    (hiz : IsZeroC (HM M H)) (hfr : FreeHM M H) (S : KeccakState) :
    BlkA M H σ st.k (osLam c st).2.k (osLam c st).1 (fun σ' ↦
      OsStep c σ σ' st (osLam c st).2 ∧
      σ' (.n (osLam c st).2.lam) = challengeOf (lamS S) ∧
      σ' (.n (osLam c st).2.lamInv) = lamInvOf (challengeOf (lamS S)) ∧
      (osLam c st).2.cur σ' = st.cur σ ∧ (osLam c st).2.claim = st.claim ∧
      (osLam c st).2.ys = st.ys ∧ (osLam c st).2.sent = st.sent ∧
      cvOf (osLam c st).1 σ' = [[challengeOf (lamS S), zeroOf (challengeOf (lamS S))]] ∧
      σ' (.n (osLam c st).2.tok) = 0 ∧ ∀ d : OsLvSp, d.Q = S → PermD σ' (osLamSite c st d)) := by
  set k := st.k with hk
  set S' := lamS S with hS
  -- the permutation
  have b3 : BlkA M H σ k (k + 3) [osKeccak (osMsg [] (osZ c)) st.tok k]
      (fun σ' ↦ ∀ i < 3, σ' (.n (k + i)) = [challengeOf S', powCell S', 0].getD i 0) :=
    keccak_blk _ (osMsg_length _ _) hfr
  -- `λ`, its zero flag and `μ`
  have b5 := BlkA.seq (M := M) (H := H) (show k ≤ k + 3 by omega) (show k + 3 ≤ k + 3 + 4 by omega) b3
    (B := [osCst (k + 3) (word 1 0), .call fn_idx% «is_zero» [.n k] [.n (k + 4)], osAdd (k + 5) k (k + 4),
      osMul (k + 3) (k + 6) (k + 5)])
    (OutB := fun σ' ↦ ∀ i < 4, σ' (.n (k + 3 + i)) = (lamVals S').getD i 0) fun σ1 ha1 ho1 ↦ by
      refine BlkA.ofHM (lstF (k + 3) (lamVals S')) fun C rd hH σ' ha hr ↦ ?_
      have v : ∀ i < 4, σ' (.n (k + 3 + i)) = (lamVals S').getD i 0 := fun i hi ↦
        lstF_at hr (by simp [lamVals]) i (by simp [lamVals]; omega)
      refine ⟨?_, v⟩
      have e3 := ho1 C rd hH
      have v0 := v 0 (by omega)
      have v1 := v 1 (by omega)
      have v2 := v 2 (by omega)
      have v3 := v 3 (by omega)
      simp only [lamVals, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at v0 v1 v2 v3
      have ej : σ' (.n k) = challengeOf S' := by rw [ha _ (by omega)]; simpa using e3 0 (by omega)
      simp only [osCst, osMul, osAdd, allOk_cons, allOk_nil, and_true, stmtOk_atom, stmtOk_call,
        holds_const, holds_mul, holds_add, List.map_cons, List.map_nil, ej,
        show k + 3 + 1 = k + 4 by omega, show k + 3 + 2 = k + 5 by omega,
        show k + 3 + 3 = k + 6 by omega] at v0 v1 v2 v3 ⊢
      rw [v0, v1, v2, v3, word_one]
      refine ⟨rfl, hiz C rd hH _, rfl, ?_⟩
      exact (lamInvOf_mul _).symm
  have ek : (osLam c st).2.k = k + 3 + 4 := rfl
  rw [ek]
  refine BlkA.congr (BlkA.monoH b5.agree fun C rd hH σ' ha ⟨ho, hag⟩ ↦ ?_) rfl
  obtain ⟨e3, e5⟩ := ho
  have hok' := hok C rd hH
  refine ⟨⟨⟨⟨⟨?_, ?_, ?_, ?_⟩, hsf.co, ?_⟩, matsOk_agree hok'.mats hsf.below.mats fun i hi ↦ hag i hi,
    (hok'.agree hag).pad⟩, by omega, hag⟩, ?_, ?_, ?_, rfl, rfl, rfl, ?_,
    by show σ' (.n (k + 2)) = 0; simpa using e3 2 (by omega), ?_⟩
  · show k + 2 < k + 3 + 4; omega
  · show st.cb < k + 3 + 4; have := hsf.below.cb; omega
  · show st.claim < k + 3 + 4; have := hsf.below.claim; omega
  · intro m hm; obtain ⟨a, b, d⟩ := hsf.below.mats m hm
    exact ⟨by show _ < k + 3 + 4; omega, by show _ < k + 3 + 4; omega, by show _ < k + 3 + 4; omega⟩
  · show osZ c + 2 ≤ k + 3 + 4; have := hsf.k; omega
  · show σ' (.n k) = _
    simpa using e3 0 (by omega)
  · show σ' (.n (k + 6)) = _
    simpa [lamVals] using e5 3 (by omega)
  · show σ' (.n st.cb) * gen ^ st.co = σ (.n st.cb) * gen ^ st.co
    rw [hag _ hsf.below.cb]
  · have hcalls : (osLam c st).1.filterMap callVs = [[.n k, .n (k + 4)]] := rfl
    rw [cvOf_of_calls hcalls]
    have e14 := e5 1 (by omega)
    simp only [lamVals, List.getD_cons_zero, List.getD_cons_succ, show k + 3 + 1 = k + 4 by omega] at e14
    simp only [List.map_cons, List.map_nil, e14]
    simpa using e3 0 (by omega)
  · intro d hQ
    have hz := (hok'.agree hag).pad
    have w0 := e3 0 (by omega); have w1 := e3 1 (by omega)
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at w0 w1
    unfold PermD osLamSite
    dsimp only
    rw [hQ]
    exact ⟨osMsg_tag hz.1 hz.2 (ps := []) rfl (by simp) (by simp), w0, w1⟩

end
end LeanVM.Guest.B1.Whir
