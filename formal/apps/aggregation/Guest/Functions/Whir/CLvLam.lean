/-
  Guest.Functions.Whir.CLvLam

  A non-final level's batching challenge honestly: the squeeze's permutation, `λ` and `1/(λ + is_zero(λ))`.
-/

module

public import Guest.Functions.Whir.SlowSpec
public import Guest.Data.NameStrings
public import Guest.Functions.Whir.CLvMsg
public import Guest.Functions.Whir.RoundComplete
import Guest.Functions.Whir.RoundSound
import Guest.Functions.Whir.CAtoms
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The batching challenge, honestly

`osLam_complete`: the squeeze's permutation `lamS S` of the state the sponge holds, at its
values; `λ` its challenge, its zero flag (`is_zero`) and `μ = 1/(λ + is_zero(λ))` (`lamInvOf`);
its one call's values `[λ, is_zero(λ)]`; the sponge then its output run.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions Common
  Common.Parameters
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters
open Common.Transcript

@[expose] public section

variable {M : Reader → Prop} {H : CallRel → Reader → Prop} {c : OsCfg}

/-- The squeeze's permutation on the state `S`. -/
def lamS (S : KeccakState) : KeccakState := (⟨S, []⟩ : Fs).perm

/-- The values after the squeeze's permutation (`λ` its challenge): one, `λ`'s zero flag, `λ` plus
it and `μ`. -/
def lamVals (S : KeccakState) : List E :=
  [word 1 0, zeroOf (challengeOf S), challengeOf S + zeroOf (challengeOf S), lamInvOf (challengeOf S)]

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
      (osLam st).2.ys = st.ys ∧ (osLam st).2.sent = st.sent ∧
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
      exact permS_blk (ps := []) rfl (by simp) (by simp) rfl (fun j hj ↦ by simp at hj)
        (by omega) (by omega) (by simp) (by simpa using hz) (by omega) hc
  -- `λ`, its zero flag and `μ`
  have b4 := BlkA.seq (M := M) (H := H) (show k ≤ j + 13 by omega) (show j + 13 ≤ j + 13 + 4 by omega) b3
    (B := [osCst (j + 13) (word 1 0), .call fn_idx% «is_zero» [.n j] [.n (j + 14)], osAdd (j + 15) j (j + 14),
      osMul (j + 13) (j + 16) (j + 15)])
    (OutB := fun σ' ↦ ∀ i < 4, σ' (.n (j + 13 + i)) = (lamVals S').getD i 0) fun σ3 ha3 ho3 ↦ by
      refine BlkA.ofHM (lstF (j + 13) (lamVals S')) fun C rd hH σ' ha hr ↦ ?_
      have v : ∀ i < 4, σ' (.n (j + 13 + i)) = (lamVals S').getD i 0 := fun i hi ↦
        lstF_at hr (by simp [lamVals]) i (by simp [lamVals]; omega)
      refine ⟨?_, v⟩
      have e3 := (ho3 C rd hH).2
      have v0 := v 0 (by omega)
      have v1 := v 1 (by omega)
      have v2 := v 2 (by omega)
      have v3 := v 3 (by omega)
      simp only [lamVals, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at v0 v1 v2 v3
      have ej : σ' (.n j) = challengeOf S' := by
        rw [ha _ (by omega)]; exact (runOf_osRun e3 0 (by omega)).trans (cellsOfState_zero _)
      simp only [osCst, osMul, osAdd, allOk_cons, allOk_nil, and_true, stmtOk_atom, stmtOk_call,
        holds_const, holds_mul, holds_add, List.map_cons, List.map_nil, ej,
        show j + 13 + 1 = j + 14 by omega, show j + 13 + 2 = j + 15 by omega,
        show j + 13 + 3 = j + 16 by omega] at v0 v1 v2 v3 ⊢
      rw [v0, v1, v2, v3, word_one]
      refine ⟨rfl, hiz C rd hH _, rfl, ?_⟩
      exact (lamInvOf_mul _).symm
  have hst2 : (osLam st).2 =
      { st with k := j + 17, sp := j, run := true, pad := some p, lam := j, lamInv := j + 16 } := by
    have e' : osPad st.pad (st.k + 5) = (ss, p, j) := e
    simp only [osLam, e']
  have hstm : (osLam st).1 = osStIn st.run st.sp k ++ ss ++ [osPerm 0 [] (p + 1) k j] ++
      [osCst (j + 13) (word 1 0), .call fn_idx% «is_zero» [.n j] [.n (j + 14)], osAdd (j + 15) j (j + 14),
        osMul (j + 13) (j + 16) (j + 15)] := by
    have e' : osPad st.pad (st.k + 5) = (ss, p, j) := e
    simp only [osLam, e', hk, List.append_assoc, List.cons_append, List.nil_append]
  rw [hst2, hstm]
  refine BlkA.congr (BlkA.monoH (b4.agree.mono fun σ' h ↦ h) fun C rd hH σ' ha ⟨ho, hag⟩ ↦ ?_) rfl
  obtain ⟨⟨⟨_, hpad⟩, e3⟩, e5⟩ := ho
  have hok' := hok C rd hH
  refine ⟨⟨⟨⟨⟨?_, fun _ ↦ ?_, ?_, ?_, fun p0 hp0 ↦ ?_, ?_⟩, hsf.co, ?_⟩,
    matsOk_agree hok'.mats hsf.below.mats fun i hi ↦ hag i hi, fun p0 hp0 ↦ ?_⟩, by show k ≤ j + 17; omega,
    hag⟩, ?_, ?_, ?_, rfl, rfl, rfl, ?_, rfl, e3⟩
  · show j < j + 17; omega
  · show j + 13 ≤ j + 17; omega
  · show st.cb < j + 17; have := hsf.below.cb; omega
  · show st.claim < j + 17; have := hsf.below.claim; omega
  · cases Option.some.inj hp0; show p + 5 ≤ j + 17; omega
  · intro m hm; obtain ⟨a1, b, d⟩ := hsf.below.mats m hm
    exact ⟨by show _ < j + 17; omega, by show _ < j + 17; omega, by show _ < j + 17; omega⟩
  · show osHeadK c ≤ j + 17; have := hsf.k; omega
  · cases Option.some.inj hp0; exact hpad
  · show σ' (.n j) = _
    exact (runOf_osRun e3 0 (by omega)).trans (cellsOfState_zero _)
  · show σ' (.n (j + 16)) = _
    simpa [lamVals] using e5 3 (by omega)
  · show σ' (.n st.cb) * gen ^ st.co = σ (.n st.cb) * gen ^ st.co
    rw [hag _ hsf.below.cb]
  · have hcalls : (osStIn st.run st.sp k ++ ss ++ [osPerm 0 [] (p + 1) k j] ++
        [osCst (j + 13) (word 1 0), .call fn_idx% «is_zero» [.n j] [.n (j + 14)],
          osAdd (j + 15) j (j + 14), osMul (j + 13) (j + 16) (j + 15)]).filterMap callVs =
        [[.n j, .n (j + 14)]] := by
      have hss : ss.filterMap callVs = [] := by
        cases hpad : st.pad with
        | none =>
          rw [hpad] at e
          simp only [osPad, Prod.mk.injEq] at e
          obtain ⟨rfl, -, -⟩ := e
          rfl
        | some p0 =>
          rw [hpad] at e
          simp only [osPad, Prod.mk.injEq] at e
          obtain ⟨rfl, -, -⟩ := e
          rfl
      have hin : (osStIn st.run st.sp k).filterMap callVs = [] := by
        unfold osStIn; split <;> rfl
      simp only [List.filterMap_append, hss, hin]
      rfl
    rw [cvOf_of_calls hcalls]
    have e14 := e5 1 (by omega)
    simp only [lamVals, List.getD_cons_zero, List.getD_cons_succ, show j + 13 + 1 = j + 14 by omega] at e14
    simp only [List.map_cons, List.map_nil, e14]
    simpa using (runOf_osRun e3 0 (by omega)).trans (cellsOfState_zero _)

end
end LeanVM.Guest.Functions.Whir
