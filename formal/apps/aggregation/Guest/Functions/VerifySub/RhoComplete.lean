/-
  Guest.Functions.VerifySub.RhoComplete

  `verify_sub`'s point-copy loop `verify_sub_loop0` complete, placed, within its words bound.
-/

module

public import Guest.Functions.VerifySub.RhoLoop
public import Guest.CompletenessBounds.Bounded
import Guest.Functions.ForwardEval.PureIn
import Guest.Functions.Common.Vc
import Guest.Vc
import Guest.Memory.Straight
public import Guest.Memory.LoopPre
public import Guest.Memory.SizeTotal
import Guest.Value.Bits
import Guest.Value.Tower

/-!
# `rho[x] = chi[x]`, complete

`rho_iff`: an iteration of `verify_sub_loop0` both ways. `rho_rel_of`: from `g^j` below `g^n`, the loop holds when
every coordinate `i ∈ [j, n)` of `rho` is that of `chi`. `rho_completeAt`: on a memory holding the same `n` words at
`chi` and at `rho`, the loop from `1` to `g^n` is complete, placed, within `n * Krho + fs` words (`VsWords.hrho`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol.Verifier LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Main (Layout MemL)
open Common.Parameters

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **An iteration of `verify_sub_loop0`, both ways.** -/
theorem rho_iff (rd : Reader) (x N rho chi : E) :
    coreProgram.Rel rd fn_idx% «verify_sub_loop0» [x, N, rho, chi] [] ↔
      RhoB rd rho chi x ∧ IsInK (x * gen + N) ∧
        (x * gen + N ≠ 0 → coreProgram.Rel rd fn_idx% «verify_sub_loop0» [x * gen, N, rho, chi] []) := by
  rw [rel_iff_fnSem (coreProgram_find?_at (j := idx% «verify_sub_loop0») rfl)]
  vc [Functions.word_gen]
  constructor
  · rintro ⟨v, l1, l2, hk, hn, -⟩
    exact ⟨⟨v, l1, l2⟩, hk, hn⟩
  · rintro ⟨⟨v, l1, l2⟩, hk, hn⟩
    exact ⟨v, l1, l2, hk, hn, by trivial⟩

/-- **`verify_sub_loop0` from `g^j` below `g^n`** when every coordinate `i ∈ [j, n)` is copied. -/
theorem rho_rel_of {rd : Reader} {rho chi : E} {n : ℕ} :
    ∀ d j, j + d + 1 = n → (∀ i, j ≤ i → i < n → RhoB rd rho chi (gen ^ i)) →
      coreProgram.Rel rd fn_idx% «verify_sub_loop0» [gen ^ j, gen ^ n, rho, chi] []
  | d, j, hd, h => by
    refine (rho_iff rd _ _ _ _).2 ⟨h j le_rfl (by omega), ?_, fun hne => ?_⟩
    · rw [← pow_succ, gen_pow_eq_ofK, gen_pow_eq_ofK]
      exact isInK_add (ofK_isInK _) (ofK_isInK _)
    rw [← pow_succ]
    match d, hd with
    | 0, hd =>
      rw [← pow_succ, show j + 1 = n by omega, e_add_self] at hne
      exact absurd rfl hne
    | d + 1, hd => exact rho_rel_of d (j + 1) (by omega) fun i h1 h2 => h i (by omega) h2

theorem rho_pure : coreProgram.PureIn [fn_idx% «verify_sub_loop0»] :=
  Tables.pureIn_of_pureInB (by decide +kernel)

/-- **`verify_sub_loop0` complete, placed, within its words bound**: from `1` to `g^n`, `0 < n`, on a memory
holding the same `n` words at `chi` and at `rho`. -/
theorem rho_completeAt {n : ℕ} (hn0 : 0 < n) (hn : n < 2 ^ 64 - 1) (pt : List E) (hl : n ≤ pt.length)
    (rhoE chiE : ℕ) {Krho : ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «verify_sub_loop0» LoopPre
      fun a ↦ logG (a.getD 1 0) * Krho + fs fn_idx% «verify_sub_loop0») (κ : ℕ) :
    CompleteAtDTB fs cert κ fn_idx% «verify_sub_loop0» [(chiE, pt.take n), (rhoE, pt.take n)]
      [1, gen ^ n, ofK (addressOfIndex rhoE), ofK (addressOfIndex chiE)] (Returns []) (fun _ => True)
      (n * Krho + fs fn_idx% «verify_sub_loop0») := by
  refine (completeAt_of_rel_pureBat rho_pure (List.mem_singleton_self _) (fun rd hL ↦ ?_) κ
    fun rd t hname hv hb ↦ ?_).toDTB
  · have hc := hL _ List.mem_cons_self
    have hr := hL _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [← pow_zero gen]
    refine rho_rel_of (n - 1) 0 (by omega) fun i _ hi ↦ ?_
    have hi' : i < (pt.take n).length := by rw [List.length_take]; omega
    exact ⟨_, (loadHolds_mul_gen_pow rd _ _ _ _).2 (hc i hi'),
      (loadHolds_mul_gen_pow rd _ _ _ _).2 (hr i hi')⟩
  · have h := hT rd t _ _ hname (loopPre_gen hn0 hn _) hv hb
    simpa [logG_gen_pow hn] using h

end
end LeanVM.Guest.Functions.VerifySub
