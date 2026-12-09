/-
  LeanVM.Guest.B1.Shift.Layout

  `verify_shift`'s buffers' honest words, from an accepting run of the shift sumcheck, and the run
  read back.
-/

module

public import LeanVM.Guest.B1.Shift.Products
public import LeanVM.Guest.B1.Shift.Weights
public import LeanVM.Guest.B1.KeccakGkr.InterfaceP
public import LeanVM.Guest.B1.Selectors.LayoutBasic
public import Statement.Verifier.Lib
public import LeanVM.Guest.B1.Tables.RunF
import LeanVM.Guest.B1.Gkr.SpecInv
import LeanVM.Guest.B1.Gkr.Spec
import LeanVM.Guest.B1.Common.Run
import LeanVM.Guest.Memory.LowDef
public import LeanVM.Guest.Memory.Uniform
import LeanVM.Protocol.Verifier.EqKernel
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# `verify_shift`'s buffers

The words `verify_shift` keeps, as the honest run of `verifyShift` from `⟨S, []⟩` over the words
`xs` at the cursor `cur` gives them. A token cell holds any word: `tr j` in round record `j`.

* `vshMs xs j` the first `j` rounds' words in pairs; `vshRun` the rounds' run on them from the batched
  claim (`vshClaimOf`) and the sponge after the challenges (`vshSw`);
* `vshLay`: the two buffers: `r_w` (the challenges `vshRs`), the `τ + 1` round records (`vshRecs`)
  `[tr j, cur·g^(2j), claim, eq, below, next]`; `vshLay_rec` reads a record;
* `vshWts`: the weights it writes, the output words' and the input words';
* `vsh_inv`: an accepting run read back: `τ` rounds of two words, then `I`, the point, the claims.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Tables LeanVM.Guest.B1.VerifySub

@[expose] public section

/-- The first `n` rounds' words of the stream `xs`, in pairs. -/
def vshMs (xs : List E) (n : ℕ) : List (E × E) :=
  (List.range n).map fun j ↦ (xs.getD (2 * j) 0, xs.getD (2 * j + 1) 0)

/-- The first `j` rounds' run: challenges, claim, sponge. -/
def vshRun (S : KeccakState) (xs out input prev : List E) (j : ℕ) : List E × E × Fs :=
  plainRun (vshMs xs j) (vshClaimOf (vshRs S) out input prev) (vshSw S)

/-- Round record `j`: the token `tr j`, the cursor `2j` words on, the claim and the products after
`j` rounds at the point `chis`. -/
def vshRecW (S : KeccakState) (xs chis out input prev : List E) (cur : E) (tr : ℕ → E) (j : ℕ) :
    List E :=
  [tr j, cur * gen ^ (2 * j), (vshRun S xs out input prev j).2.1,
    (shiftProds (vshRun S xs out input prev j).1 (chis.take j) (1, 1, 0)).1,
    (shiftProds (vshRun S xs out input prev j).1 (chis.take j) (1, 1, 0)).2.1,
    (shiftProds (vshRun S xs out input prev j).1 (chis.take j) (1, 1, 0)).2.2]

/-- The round records `0` to `τ`, one after another. -/
def vshRecs (S : KeccakState) (xs chis out input prev : List E) (τ : ℕ) (cur : E) (tr : ℕ → E) : List E :=
  (List.range (τ + 1)).flatMap (vshRecW S xs chis out input prev cur tr)

/-- **`verify_shift`'s buffers' honest words**: `r_w` at `g^eW`, the round records at `g^eR`. -/
def vshLay (S : KeccakState) (xs chis out input prev : List E) (τ : ℕ) (cur : E) (tr : ℕ → E)
    (eW eR : ℕ) : TLay :=
  [(eW, vshRs S), (eR, vshRecs S xs chis out input prev τ cur tr)]

/-- **The weights `verify_shift` writes** at the point `tau` after the rounds' point `point`: the
output words' (`vshWordsOf`), then the input words'. -/
def vshWts (S : KeccakState) (tau point : List E) : List E :=
  vshWordsOf (vshRs S) (eqEval tau point) (nextEval point tau) ++
    ((eqKernel (vshRs S)).drop shiftInputBase).take keccakInputWords

theorem vshWts_length (S : KeccakState) (tau point : List E) :
    (vshWts S tau point).length = keccakOutputWords + keccakInputWords := by
  rw [vshWts, List.length_append, vshWordsOf, List.length_map, List.length_range, List.length_take,
    List.length_drop, LeanVM.Protocol.Verifier.eqKernel_length, vshRs_length]; rfl

theorem vshRecs_length (S : KeccakState) (xs chis out input prev : List E) (τ : ℕ) (cur : E) (tr : ℕ → E) :
    (vshRecs S xs chis out input prev τ cur tr).length = 6 * (τ + 1) := by
  rw [vshRecs, List.length_flatMap]
  simp [vshRecW, List.sum_replicate, Nat.mul_comm]

/-- Block `t` of a run of blocks, after the blocks before it. -/
theorem readsAt_flatMap_range {rd : Reader} {p : E} {f : ℕ → List E} : ∀ n,
    ReadsAt rd p ((List.range n).flatMap f) → ∀ t < n,
      ReadsAt rd (p * gen ^ ((List.range t).flatMap f).length) (f t)
  | 0, _, _, ht => absurd ht (Nat.not_lt_zero _)
  | n + 1, h, t, ht => by
    rw [List.range_succ, List.flatMap_append, Main.readsAt_append'] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · exact readsAt_flatMap_range n h.1 t ht
    · simpa using h.2

section Runs

variable {rd : Reader} {S : KeccakState} {xs chis out input prev : List E} {τ : ℕ} {cur : E} {tr : ℕ → E}
  {eW eR : ℕ}

theorem vshLay_rw (hm : MemLay rd (vshLay S xs chis out input prev τ cur tr eW eR)) :
    ReadsAt rd (ofK (addressOfIndex eW)) (vshRs S) :=
  hm _ (List.mem_cons_self ..)

theorem vshLay_rec (hm : MemLay rd (vshLay S xs chis out input prev τ cur tr eW eR)) {j : ℕ}
    (hj : j ≤ τ) :
    ReadsAt rd (ofK (addressOfIndex eR) * gen ^ (6 * j)) (vshRecW S xs chis out input prev cur tr j) := by
  have h := Main.readsAt_flatMap_of (List.range (τ + 1)) (w := 6) (fun _ _ ↦ rfl)
    (hm (eR, vshRecs S xs chis out input prev τ cur tr) (by simp [vshLay])) j (by simp; omega)
  simpa using h

end Runs

/-! ## The run read back -/

/-- The pairs of a stream of pairs. -/
theorem vshMs_flat : ∀ (ms : List (E × E)) (rest : List E) {n : ℕ}, n ≤ ms.length →
    vshMs (ms.flatMap (fun m ↦ [m.1, m.2]) ++ rest) n = ms.take n := by
  intro ms rest n hn
  refine List.ext_getElem (by simp [vshMs]; omega) fun j h1 h2 ↦ ?_
  have hj : j < ms.length := by simp [vshMs] at h1; omega
  simp only [vshMs, List.getElem_map, List.getElem_range, List.getElem_take]
  have key : ∀ (ms : List (E × E)) (j : ℕ) (hj : j < ms.length),
      (ms.flatMap (fun m ↦ [m.1, m.2]) ++ rest).getD (2 * j) 0 = ms[j].1 ∧
        (ms.flatMap (fun m ↦ [m.1, m.2]) ++ rest).getD (2 * j + 1) 0 = ms[j].2 := by
    intro ms
    induction ms with
    | nil => intro j hj; simp at hj
    | cons m ms ih =>
      intro j hj
      rcases j with _ | j
      · simp
      · have := ih j (by simpa using hj)
        simpa [show 2 * (j + 1) = 2 * j + 2 by omega, List.getD_cons_succ] using this
  obtain ⟨e1, e2⟩ := key ms j hj
  rw [e1, e2]

/-- **Plain rounds, read back** (`sumcheck claim 3`, a round's polynomial two words). -/
theorem runT_sumcheck3_some : ∀ (n : ℕ) (claim : E) (s : Fs) (zs : List E)
    (os : List (List Opening)) (R : List (Digest256 × ℕ × ℕ × ℕ)) (r : List E × E) (st' : TSt),
    runT (sumcheck claim 3 (List.replicate n none)) ⟨s, none, zs, os, R⟩ = some (r, st') →
      ∃ (ms : List (E × E)) (rest : List E), ms.length = n ∧
        zs = ms.flatMap (fun m ↦ [m.1, m.2]) ++ rest ∧
        r = ((plainRun ms claim s).1, (plainRun ms claim s).2.1) ∧
        st' = ⟨(plainRun ms claim s).2.2, none, rest, os, R⟩
  | 0, claim, s, zs, os, R, r, st', h => by
    simp only [List.replicate, sumcheck] at h
    obtain ⟨rfl, rfl⟩ := runT_pure_some h
    exact ⟨[], zs, rfl, by simp, rfl, rfl⟩
  | n + 1, claim, s, zs, os, R, r, st', h => by
    rw [List.replicate_succ, sumcheck_cons_eq'] at h
    obtain ⟨msg, st1, h1, h2⟩ := runT_bind_some h
    simp only [sumcheckRoundPoly] at h1
    obtain ⟨c0, st0, h3, h4⟩ := runT_bind_some h1
    obtain ⟨zs0, rfl, rfl⟩ := runT_readE_some h3
    obtain ⟨tl, st5, h5, h6⟩ := runT_bind_some h4
    obtain ⟨rest0, hl, hz, rfl⟩ := runT_readN_some _ _ _ _ _ _ _ h5
    obtain ⟨c2, rfl⟩ : ∃ c2, tl = [c2] := by
      match tl, hl with
      | [c2], _ => exact ⟨c2, rfl⟩
    obtain ⟨u, st6, h7, h8⟩ := runT_bind_some h6
    simp only [show grindingBits (3 - 1) = 0 from rfl] at h7
    obtain ⟨rfl, rfl⟩ := runT_pure_some h7
    obtain ⟨rfl, rfl⟩ := runT_pure_some h8
    obtain ⟨ch, st2, h9, h10⟩ := runT_bind_some h2
    rw [runT_sampleE] at h9
    simp only [Option.some.injEq, Prod.mk.injEq] at h9
    obtain ⟨rfl, rfl⟩ := h9
    obtain ⟨r', st3, h11, h12⟩ := runT_bind_some h10
    obtain ⟨ms, rest, hml, hz', hr, hst⟩ := runT_sumcheck3_some n _ _ _ _ _ _ _ h11
    obtain ⟨rfl, rfl⟩ := runT_pure_some h12
    have hq : ∀ x : E, polyEval [c0, claim + sumE [c2], c2] x = c0 + x * ((claim + c2) + x * c2) := by
      intro x
      simp only [polyEval, List.foldr, sumE, List.foldl, zero_add]
      ring
    have hab : (s.absorb c0 dsObserve).absorbAll [c2] dsObserve =
        (s.absorb c0 dsObserve).absorb c2 dsObserve := rfl
    refine ⟨(c0, c2) :: ms, rest, by simp [hml], ?_, ?_, ?_⟩
    · rw [hz, hz']; rfl
    · rw [hr, hq, hab]; rfl
    · rw [hst, hq, hab]; rfl

/-- **An accepting shift sumcheck, read back**: `τ` rounds of two words then `I`, the point the
rounds' challenges from the batched claim, the output words' claim and the input words', the sponge after the
rounds with `I` waiting. -/
theorem vsh_inv {S : KeccakState} {tau out input prev xs point : List E} {oc ic : List E × E} {s' : Fs}
    (h : RunsTo (verifyShift tau out input prev) ⟨S, []⟩ xs (point, oc, ic) s') :
    ∃ (ms : List (E × E)) (I : E), ms.length = tau.length ∧ xs = ms.flatMap (fun m ↦ [m.1, m.2]) ++ [I] ∧
      point = (plainRun ms (vshClaimOf (vshRs S) out input prev) (vshSw S)).1 ∧
      oc = (keccakOutputWeights (vshWordsOf (vshRs S) (eqEval tau point) (nextEval point tau)),
        (plainRun ms (vshClaimOf (vshRs S) out input prev) (vshSw S)).2.1 + eqEval tau point * I) ∧
      ic = (((eqKernel (vshRs S)).drop shiftInputBase).take keccakInputWords, I) ∧
      s' = (plainRun ms (vshClaimOf (vshRs S) out input prev) (vshSw S)).2.2.absorb I dsObserve := by
  have hsp : (⟨S, []⟩ : Fs).Carries ⟨S, [], none⟩ := ⟨rfl, rfl, rfl⟩
  have e := RunsTo.toT h hsp []
  rw [List.append_nil] at e
  unfold verifyShift at e
  obtain ⟨rs, st1, h1, h2⟩ := runT_bind_some e
  rw [runT_sampleN] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨pv, st2, h3, h4⟩ := runT_bind_some h2
  obtain ⟨ms, rest, hml, hz, rfl, rfl⟩ := runT_sumcheck3_some _ _ _ _ _ _ _ _ h3
  obtain ⟨I, st3, h5, h6⟩ := runT_bind_some h4
  obtain ⟨rest', hz', rfl⟩ := runT_readE_some h5
  obtain ⟨e1, e2⟩ := runT_pure_some h6
  simp only [Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl, rfl⟩ := e1
  simp only [TSt.mk.injEq] at e2
  obtain ⟨hs, -, hr, -, -⟩ := e2
  refine ⟨ms, I, by simpa using hml, ?_, rfl, rfl, rfl, by subst hs; rfl⟩
  rw [hz, hz', ← hr]

end
end LeanVM.Guest.B1
