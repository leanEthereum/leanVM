/-
  LeanVM.Guest.B1.Whir.CLvLam

  A non-final level's batching challenge honestly: the squeeze's permutation, `λ` and `1/(λ + is_zero(λ))`.
-/

module

public import LeanVM.Guest.B1.Whir.SlowSpec
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Whir.CLvMsg
import LeanVM.Core.Value.KeccakDuplex
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.B1.Whir.CAtoms
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The batching challenge, honestly

`osLam_complete`: the squeeze's permutation `lamS S` of the state the sponge holds, at its
values; `λ` its challenge (`challenge_from_state`), its zero flag (`is_zero`) and
`μ = 1/(λ + is_zero(λ))` (`lamInvOf`); its one call's values `[λ, is_zero(λ)]`; the sponge then its
output run.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Core.Value.Keccak (cellsOfState)

@[expose] public section

variable {M : Reader → Prop} {H : CallRel → Reader → Prop} {c : OsCfg}

/-- The squeeze's permutation on the state `S`. -/
def lamS (S : KeccakState) : KeccakState := (⟨S, []⟩ : Fs).perm

/-- The values after the squeeze's permutation: `y^2`, `y^2` times the second cell, `λ` its challenge,
one, `λ`'s zero flag, `λ` plus it and `μ`. -/
def lamVals (S : KeccakState) : List E :=
  [word 0 0 1, word 0 0 1 * cellsOfState S false 1, challengeOf S, word 1 0, zeroOf (challengeOf S),
    challengeOf S + zeroOf (challengeOf S), lamInvOf (challengeOf S)]

/-- **The batching challenge, honestly**, from the sponge holding the state `S`: the sponge left
the squeeze's output run. -/
theorem osLam_complete {st : OsSt} (σ : Val) (hsf : st.Sf c) (hok : ∀ C rd, HM M H C rd → st.Ok c σ)
    (hiz : IsZeroC (HM M H)) (S : KeccakState)
    (hsp : ∀ C rd, HM M H C rd → SpHeld rd σ st.run st.sp S) :
    BlkA M H σ st.k (osLam st).2.k (osLam st).1 (fun σ' ↦
      OsStep c σ σ' st (osLam st).2 ∧
      σ' (.n (osLam st).2.lam) = challengeOf (lamS S) ∧
      σ' (.n (osLam st).2.lamInv) = lamInvOf (challengeOf (lamS S)) ∧
      (osLam st).2.cur σ' = st.cur σ ∧ (osLam st).2.claim = st.claim ∧
      (osLam st).2.ys = st.ys ∧
      cvOf (osLam st).1 σ' = [[challengeOf (lamS S), zeroOf (challengeOf (lamS S))]] ∧
      (osLam st).2.run = true ∧ RunOf σ' (osRun (osLam st).2.sp 13) (lamS S)) := by
  refine BlkA.of_ne fun ⟨C0, rd1, hH1⟩ ↦ ?_
  set k := st.k with hk
  set S' := lamS S with hS
  obtain ⟨ss, p, j, e⟩ : ∃ ss p j, osPad st.pad (k + 5) = (ss, p, j) := ⟨_, _, _, rfl⟩
  have hpj : k + 5 ≤ j ∧ p + 5 ≤ j := by
    cases hpad : st.pad with
    | none =>
      rw [hpad] at e
      simp only [osPad, Prod.mk.injEq] at e
      obtain ⟨-, h1, h2⟩ := e
      omega
    | some p0 =>
      have := hsf.below.pad p0 hpad
      rw [hpad] at e
      simp only [osPad, Prod.mk.injEq] at e
      obtain ⟨-, h1, h2⟩ := e
      omega
  -- the five words, the padding run and the permutation
  have b1 := stIn_blk (M := M) (H := H) (σ := σ) (b := k) hsf.below.sp hsf.below.run hsp
  have b2 := BlkA.seq (M := M) (H := H) (show k ≤ k + 5 by omega) (show k + 5 ≤ j by omega) b1
    (B := ss) (OutB := fun σ' ↦ PadRunOk σ' p) fun σ1 ha1 _ ↦ by
      have h := osPad_blk (M := M) (H := H) (σ := σ1) (k := k + 5) (pad := st.pad)
        (fun p0 h ↦ by have := hsf.below.pad p0 h; omega)
        (fun C rd hC ↦ OsSt.padOk_agree hsf.below ha1 (hok C rd hC).pad)
      rw [e] at h
      exact h
  have b3 := BlkA.seq (M := M) (H := H) (show k ≤ j by omega) (show j ≤ j + 13 by omega) b2
    (B := [osPerm 0 [] (p + 1) k j]) (OutB := fun σ' ↦ RunOf σ' (osRun j 13) S') fun σ2 _ ho2 ↦ by
      obtain ⟨hc, hz⟩ := ho2 C0 rd1 hH1
      exact permS_blk (ps := []) rfl (by simp) rfl (fun j hj ↦ by simp at hj)
        (by omega) (by omega) (by simp [pendCells]) (by simpa using hz) (by omega) hc
  -- `λ`, its zero flag and `μ`
  have b4 := BlkA.seq (M := M) (H := H) (show k ≤ j + 13 by omega) (show j + 13 ≤ j + 13 + 7 by omega) b3
    (B := [osCst (j + 13) ySqW, osMul (j + 14) (j + 13) (j + 1), osAdd (j + 15) j (j + 14),
      osCst (j + 16) (word 1 0), .call fn_idx% «is_zero» [.n (j + 15)] [.n (j + 17)],
      osAdd (j + 18) (j + 15) (j + 17), osMul (j + 16) (j + 19) (j + 18)])
    (OutB := fun σ' ↦ ∀ i < 7, σ' (.n (j + 13 + i)) = (lamVals S').getD i 0) fun σ3 ha3 ho3 ↦ by
      refine BlkA.ofHM (lstF (j + 13) (lamVals S')) fun C rd hH σ' ha hr ↦ ?_
      have v : ∀ i < 7, σ' (.n (j + 13 + i)) = (lamVals S').getD i 0 := fun i hi ↦
        lstF_at hr (by simp [lamVals]) i (by simp [lamVals]; omega)
      refine ⟨?_, v⟩
      have e3 := (ho3 C rd hH).2
      have v0 := v 0 (by omega); have v1 := v 1 (by omega); have v2 := v 2 (by omega)
      have v3 := v 3 (by omega); have v4 := v 4 (by omega); have v5 := v 5 (by omega)
      have v6 := v 6 (by omega)
      simp only [lamVals, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at v0 v1 v2 v3 v4 v5 v6
      have ej : σ' (.n j) = cellsOfState S' false 0 := by
        rw [ha _ (by omega)]; exact runOf_osRun e3 0 (by omega)
      have ej1 : σ' (.n (j + 1)) = cellsOfState S' false 1 := by
        rw [ha _ (by omega)]; exact runOf_osRun e3 1 (by omega)
      simp only [osCst, osMul, osAdd, allOk_cons, allOk_nil, and_true, stmtOk_atom, stmtOk_call,
        holds_const, holds_mul, holds_add, List.map_cons, List.map_nil, ej, ej1,
        show j + 13 + 1 = j + 14 by omega, show j + 13 + 2 = j + 15 by omega,
        show j + 13 + 3 = j + 16 by omega, show j + 13 + 4 = j + 17 by omega,
        show j + 13 + 5 = j + 18 by omega, show j + 13 + 6 = j + 19 by omega] at v0 v1 v2 v3 v4 v5 v6 ⊢
      rw [v0, v1, v2, v3, v4, v5, v6, word_one]
      refine ⟨rfl, rfl, ?_, rfl, hiz C rd hH _, rfl, (lamInvOf_mul _).symm⟩
      rw [Keccak.challengeOf_cells, word_y_sq]
  have hst2 : (osLam st).2 =
      { st with k := j + 20, sp := j, run := true, pad := some p, lam := j + 15, lamInv := j + 19 } := by
    have e' : osPad st.pad (st.k + 5) = (ss, p, j) := e
    simp only [osLam, e']
  have hstm : (osLam st).1 = osStIn st.run st.sp k ++ ss ++ [osPerm 0 [] (p + 1) k j] ++
      [osCst (j + 13) ySqW, osMul (j + 14) (j + 13) (j + 1), osAdd (j + 15) j (j + 14),
        osCst (j + 16) (word 1 0), .call fn_idx% «is_zero» [.n (j + 15)] [.n (j + 17)],
        osAdd (j + 18) (j + 15) (j + 17), osMul (j + 16) (j + 19) (j + 18)] := by
    have e' : osPad st.pad (st.k + 5) = (ss, p, j) := e
    simp only [osLam, e', hk, List.append_assoc, List.cons_append, List.nil_append]
  rw [hst2, hstm]
  refine BlkA.congr (BlkA.monoH (b4.agree.mono fun σ' h ↦ h) fun C rd hH σ' ha ⟨ho, hag⟩ ↦ ?_) rfl
  obtain ⟨⟨⟨_, hpad⟩, e3⟩, e5⟩ := ho
  have hok' := hok C rd hH
  refine ⟨⟨⟨⟨⟨?_, fun _ ↦ ?_, ?_, ?_, fun p0 hp0 ↦ ?_, ?_⟩, hsf.co, ?_⟩,
    matsOk_agree hok'.mats hsf.below.mats fun i hi ↦ hag i hi, fun p0 hp0 ↦ ?_⟩, by show k ≤ j + 20; omega,
    hag⟩, ?_, ?_, ?_, rfl, rfl, ?_, rfl, e3⟩
  · show j < j + 20; omega
  · show j + 13 ≤ j + 20; omega
  · show st.cb < j + 20; have := hsf.below.cb; omega
  · show st.claim < j + 20; have := hsf.below.claim; omega
  · cases Option.some.inj hp0; show p + 5 ≤ j + 20; omega
  · intro m hm; obtain ⟨a1, b, d⟩ := hsf.below.mats m hm
    exact ⟨by show _ < j + 20; omega, by show _ < j + 20; omega, by show _ < j + 20; omega⟩
  · show osHeadK c ≤ j + 20; have := hsf.k; omega
  · cases Option.some.inj hp0; exact hpad
  · show σ' (.n (j + 15)) = _
    simpa [lamVals] using e5 2 (by omega)
  · show σ' (.n (j + 19)) = _
    simpa [lamVals] using e5 6 (by omega)
  · show σ' (.n st.cb) * gen ^ st.co = σ (.n st.cb) * gen ^ st.co
    rw [hag _ hsf.below.cb]
  · have hcalls : (osStIn st.run st.sp k ++ ss ++ [osPerm 0 [] (p + 1) k j] ++
        [osCst (j + 13) ySqW, osMul (j + 14) (j + 13) (j + 1), osAdd (j + 15) j (j + 14),
          osCst (j + 16) (word 1 0), .call fn_idx% «is_zero» [.n (j + 15)] [.n (j + 17)],
          osAdd (j + 18) (j + 15) (j + 17), osMul (j + 16) (j + 19) (j + 18)]).filterMap callVs =
        [[.n (j + 15), .n (j + 17)]] := by
      have hss : ss.filterMap callVs = [] := by
        have := osPad_calls st.pad (k + 5)
        rw [e] at this
        exact this
      have hin : (osStIn st.run st.sp k).filterMap callVs = [] := osStIn_calls _ _ _
      simp only [List.filterMap_append, hss, hin]
      rfl
    rw [cvOf_of_calls hcalls]
    have e15 := e5 2 (by omega)
    have e17 := e5 4 (by omega)
    simp only [lamVals, List.getD_cons_zero, List.getD_cons_succ, show j + 13 + 2 = j + 15 by omega,
      show j + 13 + 4 = j + 17 by omega] at e15 e17
    simp only [List.map_cons, List.map_nil, e15, e17]
end
end LeanVM.Guest.B1.Whir
