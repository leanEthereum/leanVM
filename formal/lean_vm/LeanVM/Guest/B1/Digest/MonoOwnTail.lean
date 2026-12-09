/-
  LeanVM.Guest.B1.Digest.MonoOwnTail

  The gap walk's last claims' callee, on the list's last claims: its accesses and decoration.
-/

module

public import LeanVM.Guest.B1.Digest.MonoOwnFirst
import LeanVM.Guest.B1.Digest.MonoHonest

/-!
# The gap walk's last claims

`mono_tail`: `child_claim_list_mono`'s last claims' callee (`mlNames[lastIdx n]`), its entry the walk's before the
list's last `n % CLAIM_GROUP` claims, popping their gaps and returning the list's digest: it reads the record its first
argument names unless fresh, and every heap giving that cell the sponge after the list's frames decorates it.
`MLoopOk.nb_eq`: a frame loop's blocks.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

theorem MLoopOk.nb_eq {L : FnId} {fn : Fn} {B : ℕ} {rec cp ep tin tout cond m k1 nx k2 kc ke cv ev : V}
    {G cw ew : ℕ} (h : MLoopOk L fn B rec cp ep tin tout cond m k1 nx k2 kc ke cv ev G cw ew = true) :
    16 * (claimCells * G) = rate * (loopSpec fn).nb := by
  simp only [MLoopOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnb, -⟩ := h
  exact hnb

/-- **The gap walk's last claims' callee**: its accesses and decoration, from the sponge after the list's frames. -/
theorem mono_tail {tk : FnId → V → Bool} (hK : MonoKinds tk) {n eP rg L : ℕ} {o : ℕ → ℕ} {cells : List E}
    {base : E} {rd : Reader} (hl : cells.length = claimCells * n)
    (hmem : ChildMem rd rg eP L n o cells (fun _ => base)) (hinc : ∀ j < n, mStart o j ≤ o j) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) {k : Tree} {x0 x1 x3 x4 x5 : E}
    (hkn : k.name = mlNames[lastIdx n]!)
    (hkv : k.Valid coreProgram rd [x0, x1, gen ^ (eP + claimCells * mStart o (n - n % claimGroup)), x3, x4, x5]
      [d0, d1])
    (hkp : k.pops coreProgram rd = gapPops o (n - n % claimGroup) (n % claimGroup)) :
    k.accs coreProgram tk = (if bigsOf n = 0 ∧ groupsOf n = 0 then [] else
      [(false, x0.limb 0 * addressOfIndex fsToken)]) ∧
      ∀ H : K → KeccakState, (¬(bigsOf n = 0 ∧ groupsOf n = 0) → H (x0.limb 0 * addressOfIndex fsToken) =
        clSt cells (clCnt (bigsOf n) (bigsOf n + groupsOf n))) →
        ∃ d, ∀ ins outs, k.KSpec coreProgram tk H d ins outs := by
  have hn' := split_eq n
  have hS : n - n % claimGroup = claimBig * bigsOf n + claimGroup * groupsOf n := by omega
  have hr : n % claimGroup < claimGroup := Nat.mod_lt _ (by decide)
  have hf : (if bigsOf n = 0 ∧ groupsOf n = 0 then 1 else 0) < 2 := by split_ifs <;> decide
  have hli : lastIdx n < 34 := by rw [lastIdx_eq]; split_ifs <;> simp only [claimGroup] at hr ⊢ <;> omega
  have hname : k.name = ccmLastIdx (n % claimGroup) (if bigsOf n = 0 ∧ groupsOf n = 0 then 1 else 0) + 1 := by
    rw [hkn, mlNames_getElem! _ hli, lastIdx_eq, ← mlNames_idx _ hr _ hf]
  have hdig : [d0, d1] = digestCells (keccak256 (clPre n cells ++ cellsBytes (cellsOf cells
      (n - n % claimGroup) (n % claimGroup)))) := by
    rw [cellsOf_drop hl (by omega), hS, clPre_append, hd]
  rw [hdig] at hkv
  have hpre0 : bigsOf n = 0 ∧ groupsOf n = 0 → clPre n cells = [] := fun h => by
    rw [clPre, h.1, h.2]; simp [cellsBytes]
  obtain ⟨ha, hk⟩ := mlast_own hK hr hf (clPre_rate n hl) (fun h1 => hpre0 (by
    by_contra h; rw [ite_eq_right h] at h1; exact absurd h1 (by decide)))
    hname hkv hkp (fun i hi => hinc _ (by omega)) hmem (by omega)
  refine ⟨by rw [ha]; by_cases h : bigsOf n = 0 ∧ groupsOf n = 0 <;> simp [h], fun H hH => hk H fun h0 => ?_⟩
  have hne : ¬(bigsOf n = 0 ∧ groupsOf n = 0) := fun h => by simp [h] at h0
  rw [hH hne, clCnt_last]
  rfl

end

end LeanVM.Guest.B1.Digest
