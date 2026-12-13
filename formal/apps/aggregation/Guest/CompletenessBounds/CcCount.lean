/-
  Guest.CompletenessBounds.CcCount

  A child's claim list's digest's instructions, per opcode, on a tree of honest shape: its callees
  by their static counts (`Count/VsCountData`), its walk's loops by their iterations.
-/

module

public import Guest.CoreRef
public import Guest.CompletenessBounds.VsCount
public import Guest.CompletenessBounds.Kids
public import Guest.Functions.Digest.ListShapes
public import Guest.Functions.Lmax
import Guest.CompletenessBounds.MvCount
public import Guest.Data.NameStrings
import Mathlib.Data.List.GetD

/-!
# A child's claim list's instructions

`walkW L0 L1 n`: a walk's loops on `n = 136a + 17b + c` claims, `a` big frames (`L0` each) and `b`
groups (`L1`). `anyW op n`, `monoW op n`: `child_claim_list_any`'s and `child_claim_list_mono`'s
instructions of `op`, their frame's weight, `walkW` at their loops' (`ccLpNames`) and the last digest
`lastIdx n` (`any_weight_le`, `mono_weight_le`, on trees of honest shape). `ccW op n mono`:
`child_claim_list_digest`'s on the walk `mono` (`ccl_weight_le`, on a tree of `ccHonestH n mono h`);
`ccW_le`: within `ccA op + ccS op · n`.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest
open LeanVM.Guest.Count
open Common.Parameters (gen)
open LeanVM.Guest.Functions.Digest (bigsOf groupsOf lastIdx)

@[expose] public section

variable (op : Opcode)

/-- The walks' loops' instructions per iteration (`ccLpNames`): `child_claim_list_any`'s big frames'
and groups' at `0`, `1`; `child_claim_list_mono`'s at `2`, `3`. -/
def kcCcLp (i : ℕ) : ℕ := (kcCcLpT op).getD i 0

/-- **A walk's loops' instructions** on `n = 136a + 17b + c` claims: `a` big frames and `b` groups. -/
def walkW (L0 L1 n : ℕ) : ℕ := bigsOf n * L0 + groupsOf n * L1

/-- **`child_claim_list_any`'s instructions of `op` on `n` claims.** -/
def anyW (n : ℕ) : ℕ :=
  (omT op).getD 3 0 + walkW (kcCcLp op 0) (kcCcLp op 1) n + (kcCclT op).getD (lastIdx n) 0

/-- **`child_claim_list_mono`'s instructions of `op` on `n` claims.** -/
def monoW (n : ℕ) : ℕ :=
  (omT op).getD 4 0 + walkW (kcCcLp op 2) (kcCcLp op 3) n + (kcCcmT op).getD (lastIdx n) 0

theorem lastIdx_lt (n : ℕ) : lastIdx n < 17 := Nat.mod_lt _ (by decide)

theorem cclNames_eq {k : ℕ} (hk : k < 17) :
    Functions.Digest.cclNames[k]! = Functions.Digest.cclNames.getD k 0 := by
  interval_cases k <;> rfl

theorem ccl_ne {k : ℕ} (hk : k < 17) :
    Functions.Digest.cclNames[k]! ≠ (fn_idx% child_claim_list_any_loop0) ∧
      Functions.Digest.cclNames[k]! ≠ (fn_idx% child_claim_list_any_loop1) := by
  interval_cases k <;> decide

theorem mlNames_eq {k : ℕ} (hk : k < 17) :
    Functions.Digest.mlNames[k]! = Functions.Digest.mlNames.getD k 0 := by
  interval_cases k <;> rfl

theorem ml_ne {k : ℕ} (hk : k < 17) :
    Functions.Digest.mlNames[k]! ≠ (fn_idx% child_claim_list_mono_loop0) ∧
      Functions.Digest.mlNames[k]! ≠ (fn_idx% child_claim_list_mono_loop1) := by
  interval_cases k <;> decide

/-- **`child_claim_list_any`'s instructions** on a tree of honest shape (`anyHonest n`). -/
theorem any_weight_le {n : ℕ} (hn : n / 17 < 2 ^ 64 - 1) {rd : Reader} {t : Tree}
    {args rets : List E} (h : Functions.Digest.anyHonest n t) (hv : t.Valid coreProgram rd args rets)
    (hb : t.BufsOk coreProgram) : t.weight (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op) ≤ anyW op n := by
  have hL0 := ccLp_loop op (i := 0) (by norm_num)
  have hL1 := ccLp_loop op (i := 1) (by norm_num)
  simp only [ccLpNames, List.getD_cons_zero, List.getD_cons_succ] at hL0 hL1
  have hA : bigsOf n < 2 ^ 64 - 1 := by unfold bigsOf; omega
  have hG7 : groupsOf n ≤ 7 := by unfold groupsOf; omega
  have hk := lastIdx_lt n
  obtain ⟨e0, e1⟩ := ccl_ne hk
  let W : Call → ℕ := fun c =>
    if c.f = fn_idx% «child_claim_list_any_loop0» then bigsOf n * kcCcLp op 0
    else if c.f = fn_idx% «child_claim_list_any_loop1» then groupsOf n * kcCcLp op 1
    else (kcCclT op).getD (lastIdx n) 0
  obtain ⟨σ, -, hle⟩ := NodeHonest.weight_le (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op) (fun _ => W) h hv hb
    (by
      intro σ hQ c T hmem ht t' rets' hn' hv' hb' _
      obtain ⟨hB, hG, -, -, hS0, hS1⟩ := hQ
      simp only [Functions.Digest.anyCalls, Functions.Digest.anyTs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [W, ↓reduceIte]
        have h1 : bigsOf n ≠ 0 := by simpa using ht
        exact loop_at hL0 hn' hv' hb' (r := bigsOf n) (by simp [hS0]) (by simp [hB]) (by omega) (by omega)
      · simp only [W, Nat.reduceEqDiff, ↓reduceIte]
        have h1 : groupsOf n ≠ 0 := by simpa using ht
        exact loop_at hL1 hn' hv' hb' (r := groupsOf n) (by simp [hS1]) (by simp [hG]) (by omega) (by omega)
      · simp only [W, Functions.Digest.anyLast, e0, e1, ↓reduceIte]
        rw [Functions.Digest.anyLast, cclNames_eq hk] at hn'
        exact ccl_weightLe op hk rd t' _ rets' hn' hv' hb')
  have hom := om_eq op (i := 3) (by norm_num)
  simp only [omNames, List.getD_cons_succ, List.getD_cons_zero] at hom
  rw [hom] at hle
  unfold anyW walkW
  simp only [callsW, Functions.Digest.anyCalls, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, W,
    Functions.Digest.anyLast, e0, e1, Nat.reduceEqDiff, ↓reduceIte] at hle
  generalize bigsOf n * kcCcLp op 0 = P at hle ⊢
  generalize groupsOf n * kcCcLp op 1 = Q at hle ⊢
  split_ifs at hle <;> omega

/-- **`child_claim_list_mono`'s instructions** on a tree of honest shape (`monoHonest n`). -/
theorem mono_weight_le {n : ℕ} (hn : n / 17 < 2 ^ 64 - 1) {rd : Reader} {t : Tree}
    {args rets : List E} (h : Functions.Digest.monoHonest n t) (hv : t.Valid coreProgram rd args rets)
    (hb : t.BufsOk coreProgram) : t.weight (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op) ≤ monoW op n := by
  have hL0 := ccLp_loop op (i := 2) (by norm_num)
  have hL1 := ccLp_loop op (i := 3) (by norm_num)
  simp only [ccLpNames, List.getD_cons_zero, List.getD_cons_succ] at hL0 hL1
  have hA : bigsOf n < 2 ^ 64 - 1 := by unfold bigsOf; omega
  have hG7 : groupsOf n ≤ 7 := by unfold groupsOf; omega
  have hk := lastIdx_lt n
  obtain ⟨e0, e1⟩ := ml_ne hk
  let W : Call → ℕ := fun c =>
    if c.f = fn_idx% «child_claim_list_mono_loop0» then bigsOf n * kcCcLp op 2
    else if c.f = fn_idx% «child_claim_list_mono_loop1» then groupsOf n * kcCcLp op 3
    else (kcCcmT op).getD (lastIdx n) 0
  obtain ⟨σ, -, hle⟩ := NodeHonest.weight_le (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op) (fun _ => W) h hv hb
    (by
      intro σ hQ c T hmem ht t' rets' hn' hv' hb' _
      obtain ⟨hB, hG, -, -, hS0, hS1⟩ := hQ
      simp only [Functions.Digest.monoCalls, Functions.Digest.monoTs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [W, ↓reduceIte]
        have h1 : bigsOf n ≠ 0 := by simpa using ht
        exact loop_at hL0 hn' hv' hb' (r := bigsOf n) (by simp [hS0]) (by simp [hB]) (by omega) (by omega)
      · simp only [W, Nat.reduceEqDiff, ↓reduceIte]
        have h1 : groupsOf n ≠ 0 := by simpa using ht
        exact loop_at hL1 hn' hv' hb' (r := groupsOf n) (by simp [hS1]) (by simp [hG]) (by omega) (by omega)
      · simp only [W, Functions.Digest.monoLast, e0, e1, ↓reduceIte]
        rw [Functions.Digest.monoLast, mlNames_eq hk] at hn'
        exact ccm_weightLe op hk rd t' _ rets' hn' hv' hb')
  have hom := om_eq op (i := 4) (by norm_num)
  simp only [omNames, List.getD_cons_succ, List.getD_cons_zero] at hom
  rw [hom] at hle
  unfold monoW walkW
  simp only [callsW, Functions.Digest.monoCalls, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, W,
    Functions.Digest.monoLast, e0, e1, Nat.reduceEqDiff, ↓reduceIte] at hle
  generalize bigsOf n * kcCcLp op 2 = P at hle ⊢
  generalize groupsOf n * kcCcLp op 3 = Q at hle ⊢
  split_ifs at hle <;> omega

/-- **`child_claim_list_digest`'s instructions of `op` on `n` claims**, on the walk `mono`: its
frame's weight, `list_split`'s and the walk's. -/
def ccW (n : ℕ) (mono : Bool) : ℕ :=
  (omT op).getD 1 0 + (if n = 0 then 0 else kcLs op + if mono then monoW op n else anyW op n)

/-- **`child_claim_list_digest`'s instructions** on a tree of honest shape (`ccHonestH n mono h`:
the walk `mono`, any hint). -/
theorem ccl_weight_le {n : ℕ} (hn : n / 17 < 2 ^ 64 - 1) {mono : Bool} {h : E} {rd : Reader}
    {t : Tree} {args rets : List E} (hT : Functions.Digest.ccHonestH n mono h t)
    (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram) :
    t.weight (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op) ≤ ccW op n mono := by
  let W : Call → ℕ := fun c => if c.f = fn_idx% «list_split» then kcLs op else
    if mono then monoW op n else anyW op n
  obtain ⟨σ, -, hle⟩ := NodeHonest.weight_le (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op) (fun _ => W) hT hv hb
    (by
      intro σ _ c T hmem _ t' rets' hn' hv' hb' hT'
      by_cases h0 : n = 0
      · simp [Functions.Digest.ccCallsM, h0] at hmem
      simp only [Functions.Digest.ccCallsM, h0, ↓reduceIte, Functions.Digest.ccTsM, List.zip_cons_cons,
        List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [W, ↓reduceIte]
        exact ls_weightLe op rd t' _ rets' hn' hv' hb'
      · cases mono
        · simp only [W, Functions.Digest.ccWalkCall, Bool.false_eq_true, Nat.reduceEqDiff, ↓reduceIte] at hT' ⊢
          exact any_weight_le op hn hT' hv' hb'
        · simp only [W, Functions.Digest.ccWalkCall, Nat.reduceEqDiff, ↓reduceIte] at hT' ⊢
          exact mono_weight_le op hn hT' hv' hb')
  have hom := om_eq op (i := 1) (by norm_num)
  simp only [omNames, List.getD_cons_succ, List.getD_cons_zero] at hom
  rw [hom] at hle
  unfold ccW
  by_cases h0 : n = 0
  · have hc : callsW W (Functions.Digest.ccCallsM mono n σ) = 0 := by simp [callsW, Functions.Digest.ccCallsM, h0]
    simp only [h0, ↓reduceIte]
    omega
  · have hc : callsW W (Functions.Digest.ccCallsM mono n σ) = kcLs op +
        if mono then monoW op n else anyW op n := by
      cases mono <;>
      simp only [callsW, Functions.Digest.ccCallsM, Functions.Digest.ccWalkCall, h0, ↓reduceIte, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, W, Nat.reduceEqDiff, Bool.false_eq_true] <;>
      omega
    simp only [h0, ↓reduceIte]
    omega

/-- The per-claim slope of `ccW`: `⌈K / 136⌉` of the larger of the two walks' big loops' `K` per
iteration. -/
def ccS : ℕ := (max (kcCcLp op 0) (kcCcLp op 2) + 135) / 136

/-- The constant of `ccW`: the two frames (the walk's the larger), `list_split`, at most `7`
iterations of a group loop (`n % 136 / 17 ≤ 7`) and the largest last digest, of either walk. -/
def ccA : ℕ :=
  (omT op).getD 1 0 + kcLs op + max ((omT op).getD 3 0) ((omT op).getD 4 0) +
    7 * max (kcCcLp op 1) (kcCcLp op 3) + max (Functions.lmax (kcCclT op)) (Functions.lmax (kcCcmT op))

theorem getD_le_lmax (l : List ℕ) (k : ℕ) : l.getD k 0 ≤ Functions.lmax l := by
  by_cases hk : k < l.length
  · rw [List.getD_eq_getElem _ _ hk]
    exact Functions.le_lmax (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

theorem walkW_le {n K0 K1 K M : ℕ} (h0 : K0 ≤ K) (h1 : K1 ≤ M) :
    walkW K0 K1 n ≤ 7 * M + n * ((K + 135) / 136) := by
  have hG7 : groupsOf n ≤ 7 := by unfold groupsOf; omega
  have hq : bigsOf n * K0 ≤ n * ((K + 135) / 136) := by
    have h1' : K0 ≤ 136 * ((K + 135) / 136) := by omega
    have h2' : 136 * bigsOf n ≤ n := Nat.mul_div_le n 136
    calc bigsOf n * K0 ≤ bigsOf n * (136 * ((K + 135) / 136)) := Nat.mul_le_mul_left _ h1'
      _ = 136 * bigsOf n * ((K + 135) / 136) := by ring
      _ ≤ n * ((K + 135) / 136) := Nat.mul_le_mul_right _ h2'
  have hg : groupsOf n * K1 ≤ 7 * M := Nat.mul_le_mul hG7 h1
  unfold walkW
  omega

theorem ccW_le (n : ℕ) (mono : Bool) : ccW op n mono ≤ ccA op + n * ccS op := by
  unfold ccW ccA ccS
  split
  · omega
  · cases mono
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold anyW
      have := getD_le_lmax (kcCclT op) (lastIdx n)
      have := walkW_le (n := n) (K0 := kcCcLp op 0) (K1 := kcCcLp op 1)
        (K := max (kcCcLp op 0) (kcCcLp op 2)) (M := max (kcCcLp op 1) (kcCcLp op 3))
        (le_max_left _ _) (le_max_left _ _)
      have := le_max_left ((omT op).getD 3 0) ((omT op).getD 4 0)
      have := le_max_left (Functions.lmax (kcCclT op)) (Functions.lmax (kcCcmT op))
      omega
    · simp only [↓reduceIte]
      unfold monoW
      have := getD_le_lmax (kcCcmT op) (lastIdx n)
      have := walkW_le (n := n) (K0 := kcCcLp op 2) (K1 := kcCcLp op 3)
        (K := max (kcCcLp op 0) (kcCcLp op 2)) (M := max (kcCcLp op 1) (kcCcLp op 3))
        (le_max_right _ _) (le_max_right _ _)
      have := le_max_right ((omT op).getD 3 0) ((omT op).getD 4 0)
      have := le_max_right (Functions.lmax (kcCclT op)) (Functions.lmax (kcCcmT op))
      omega

end
end LeanVM.Guest.Budget
