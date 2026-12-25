/-
  LeanVM.Guest.Budget.CcCount

  A child's claim list's digest's instructions, per opcode, on a tree of honest shape: its callees
  by their static counts (`Count/VsCountData`), its walk's loops by their iterations.
-/

module

public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Budget.VsCount
public import LeanVM.Guest.Budget.Kids
public import LeanVM.Guest.B1.Digest.ListShapes
public import LeanVM.Guest.B1.Lmax
import LeanVM.Guest.Budget.MvCount
public import LeanVM.Guest.Data.NameStrings
import Mathlib.Data.List.GetD

/-!
# A child's claim list's instructions

The list functions are compiled at each entry size, and the tables hold a size's functions at its index `i` in
`B1.Digest.listFnsAll` (`sizeAt_cases`, `ccNames_at`).

`walkW L0 L1 n`: a walk's loops on `n = 136a + 17b + c` entries, `a` big frames (`L0` each) and `b`
groups (`L1`). `anyW op i n`, `monoW op i n`: `child_claim_list_any`'s and `child_claim_list_mono`'s
instructions of `op`, their frame's weight, `walkW` at their loops' (`ccLpNames`) and the last digest
`lastIdx n` (`any_weight_le`, `mono_weight_le`, on trees of honest shape). `ccW op i n mono`:
`child_claim_list_digest`'s on the walk `mono` (`ccl_weight_le`, on a tree of `ccHonestH W n mono h`);
`ccW_le`: within `ccA op + ccS op · n`, at every size.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest
open LeanVM.Guest.Count
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Digest (ListFns listFnsAll bigsOf groupsOf lastIdx)

@[expose] public section

variable (op : Opcode)

/-- **`VsCountData`'s tables at a size's index**: `child_claim_list_last`'s specializations in `cclNames` and
`child_claim_list_mono_last`'s in `ccmNames`, by the entries left; the two walks' loops in `ccLpNames`;
`child_claim_list_digest`'s and the walks' frame weights in `omNames` at `ccOmAt`, `anyOmAt` and `monoOmAt`. -/
abbrev CcNamesAt (i : ℕ) (W : ListFns) : Prop :=
  (∀ k < 17, cclNames.getD (17 * i + k) 0 = W.childLast[k]!) ∧
    (∀ k < 17, ccmNames.getD (17 * i + k) 0 = W.monoLast[k]!) ∧
    ccLpNames.getD (4 * i) 0 = W.anyLoop0 ∧ ccLpNames.getD (4 * i + 1) 0 = W.anyLoop1 ∧
    ccLpNames.getD (4 * i + 2) 0 = W.monoLoop0 ∧ ccLpNames.getD (4 * i + 3) 0 = W.monoLoop1 ∧
    omNames.getD (ccOmAt.getD i 0) 0 = W.childDigest ∧ omNames.getD (anyOmAt.getD i 0) 0 = W.any ∧
    omNames.getD (monoOmAt.getD i 0) 0 = W.mono ∧
    ccOmAt.getD i 0 < 9 ∧ anyOmAt.getD i 0 < 9 ∧ monoOmAt.getD i 0 < 9

theorem ccNames_at {i : ℕ} {W : ListFns} (hW : listFnsAll[i]? = some W) : CcNamesAt i W :=
  sizeAt_cases (p := CcNamesAt) (by decide) (by decide) hW

/-- The functions of one size that the counts tell apart are distinct. -/
abbrev CcNe (W : ListFns) : Prop :=
  W.anyLoop1 ≠ W.anyLoop0 ∧ W.monoLoop1 ≠ W.monoLoop0 ∧
    (∀ k < 17, W.childLast[k]! ≠ W.anyLoop0 ∧ W.childLast[k]! ≠ W.anyLoop1) ∧
    (∀ k < 17, W.monoLast[k]! ≠ W.monoLoop0 ∧ W.monoLast[k]! ≠ W.monoLoop1) ∧
    W.any ≠ fn_idx% «list_split» ∧ W.mono ≠ fn_idx% «list_split»

theorem cc_ne {i : ℕ} {W : ListFns} (hW : listFnsAll[i]? = some W) : CcNe W :=
  sizeAt_cases (p := fun _ W => CcNe W) (by decide) (by decide) hW

/-- The walks' loops' instructions per iteration (`ccLpNames`): at the size of index `i`,
`child_claim_list_any`'s big frames' and groups' at `4 i`, `4 i + 1`; `child_claim_list_mono`'s at `4 i + 2`,
`4 i + 3`. -/
def kcCcLp (j : ℕ) : ℕ := (kcCcLpT op).getD j 0

/-- **A walk's loops' instructions** on `n = 136a + 17b + c` entries: `a` big frames and `b` groups. -/
def walkW (L0 L1 n : ℕ) : ℕ := bigsOf n * L0 + groupsOf n * L1

/-- **`child_claim_list_any`'s instructions of `op` on `n` entries**, at the size of index `i`. -/
def anyW (i n : ℕ) : ℕ :=
  (omT op).getD (anyOmAt.getD i 0) 0 + walkW (kcCcLp op (4 * i)) (kcCcLp op (4 * i + 1)) n +
    (kcCclT op).getD (17 * i + lastIdx n) 0

/-- **`child_claim_list_mono`'s instructions of `op` on `n` entries**, at the size of index `i`. -/
def monoW (i n : ℕ) : ℕ :=
  (omT op).getD (monoOmAt.getD i 0) 0 + walkW (kcCcLp op (4 * i + 2)) (kcCcLp op (4 * i + 3)) n +
    (kcCcmT op).getD (17 * i + lastIdx n) 0

/-- **`child_claim_list_any`'s instructions** on a tree of honest shape (`anyHonest W n`). -/
theorem any_weight_le {i : ℕ} {W : ListFns} (hW : listFnsAll[i]? = some W) {n : ℕ} (hn : n / 17 < 2 ^ 64 - 1)
    {rd : Reader} {t : Tree} {args rets : List E} (h : B1.Digest.anyHonest W n t)
    (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram) :
    t.weight (Deployed.ωArm Deployed.xmssArmC op) ≤ anyW op i n := by
  obtain ⟨hcl, -, hn0, hn1, -, -, -, hom, -, -, hlt, -⟩ := ccNames_at hW
  obtain ⟨h10, -, hne, -⟩ := cc_ne hW
  have hi := sizeAt_lt hW
  have hL0 := ccLp_loop op (i := 4 * i) (by omega)
  have hL1 := ccLp_loop op (i := 4 * i + 1) (by omega)
  rw [hn0] at hL0
  rw [hn1] at hL1
  have hA : bigsOf n < 2 ^ 64 - 1 := by unfold bigsOf; omega
  have hG7 : groupsOf n ≤ 7 := by unfold groupsOf; omega
  have hk := B1.Digest.lastIdx_lt n
  obtain ⟨e0, e1⟩ := hne _ hk
  have hT := ccl_weightLe op (k := 17 * i + lastIdx n) (by omega)
  rw [hcl _ hk] at hT
  let Wt : Call → ℕ := fun c =>
    if c.f = W.anyLoop0 then bigsOf n * kcCcLp op (4 * i)
    else if c.f = W.anyLoop1 then groupsOf n * kcCcLp op (4 * i + 1)
    else (kcCclT op).getD (17 * i + lastIdx n) 0
  obtain ⟨σ, -, hle⟩ := NodeHonest.weight_le (Deployed.ωArm Deployed.xmssArmC op) (fun _ => Wt) h hv hb
    (by
      intro σ hQ c T hmem ht t' rets' hn' hv' hb' _
      obtain ⟨hB, hG, -, -, hS0, hS1⟩ := hQ
      simp only [B1.Digest.anyCalls, B1.Digest.anyTs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Wt, ↓reduceIte]
        have h1 : bigsOf n ≠ 0 := by simpa using ht
        exact loop_at hL0 hn' hv' hb' (r := bigsOf n) (by simp [hS0]) (by simp [hB]) (by omega) (by omega)
      · simp only [Wt, h10, ↓reduceIte]
        have h1 : groupsOf n ≠ 0 := by simpa using ht
        exact loop_at hL1 hn' hv' hb' (r := groupsOf n) (by simp [hS1]) (by simp [hG]) (by omega) (by omega)
      · simp only [Wt, B1.Digest.anyLast, e0, e1, ↓reduceIte]
        exact hT rd t' _ rets' hn' hv' hb')
  have hom' := om_eq op (i := anyOmAt.getD i 0) hlt
  rw [hom] at hom'
  rw [hom'] at hle
  unfold anyW walkW
  simp only [callsW, B1.Digest.anyCalls, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Wt,
    B1.Digest.anyLast, e0, e1, h10, ↓reduceIte] at hle
  generalize bigsOf n * kcCcLp op (4 * i) = P at hle ⊢
  generalize groupsOf n * kcCcLp op (4 * i + 1) = Q at hle ⊢
  split_ifs at hle <;> omega

/-- **`child_claim_list_mono`'s instructions** on a tree of honest shape (`monoHonest W n`). -/
theorem mono_weight_le {i : ℕ} {W : ListFns} (hW : listFnsAll[i]? = some W) {n : ℕ} (hn : n / 17 < 2 ^ 64 - 1)
    {rd : Reader} {t : Tree} {args rets : List E} (h : B1.Digest.monoHonest W n t)
    (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram) :
    t.weight (Deployed.ωArm Deployed.xmssArmC op) ≤ monoW op i n := by
  obtain ⟨-, hcm, -, -, hn0, hn1, -, -, hom, -, -, hlt⟩ := ccNames_at hW
  obtain ⟨-, h10, -, hne, -⟩ := cc_ne hW
  have hi := sizeAt_lt hW
  have hL0 := ccLp_loop op (i := 4 * i + 2) (by omega)
  have hL1 := ccLp_loop op (i := 4 * i + 3) (by omega)
  rw [hn0] at hL0
  rw [hn1] at hL1
  have hA : bigsOf n < 2 ^ 64 - 1 := by unfold bigsOf; omega
  have hG7 : groupsOf n ≤ 7 := by unfold groupsOf; omega
  have hk := B1.Digest.lastIdx_lt n
  obtain ⟨e0, e1⟩ := hne _ hk
  have hT := ccm_weightLe op (k := 17 * i + lastIdx n) (by omega)
  rw [hcm _ hk] at hT
  let Wt : Call → ℕ := fun c =>
    if c.f = W.monoLoop0 then bigsOf n * kcCcLp op (4 * i + 2)
    else if c.f = W.monoLoop1 then groupsOf n * kcCcLp op (4 * i + 3)
    else (kcCcmT op).getD (17 * i + lastIdx n) 0
  obtain ⟨σ, -, hle⟩ := NodeHonest.weight_le (Deployed.ωArm Deployed.xmssArmC op) (fun _ => Wt) h hv hb
    (by
      intro σ hQ c T hmem ht t' rets' hn' hv' hb' _
      obtain ⟨hB, hG, -, -, hS0, hS1⟩ := hQ
      simp only [B1.Digest.monoCalls, B1.Digest.monoTs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Wt, ↓reduceIte]
        have h1 : bigsOf n ≠ 0 := by simpa using ht
        exact loop_at hL0 hn' hv' hb' (r := bigsOf n) (by simp [hS0]) (by simp [hB]) (by omega) (by omega)
      · simp only [Wt, h10, ↓reduceIte]
        have h1 : groupsOf n ≠ 0 := by simpa using ht
        exact loop_at hL1 hn' hv' hb' (r := groupsOf n) (by simp [hS1]) (by simp [hG]) (by omega) (by omega)
      · simp only [Wt, B1.Digest.monoLast, e0, e1, ↓reduceIte]
        exact hT rd t' _ rets' hn' hv' hb')
  have hom' := om_eq op (i := monoOmAt.getD i 0) hlt
  rw [hom] at hom'
  rw [hom'] at hle
  unfold monoW walkW
  simp only [callsW, B1.Digest.monoCalls, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Wt,
    B1.Digest.monoLast, e0, e1, h10, ↓reduceIte] at hle
  generalize bigsOf n * kcCcLp op (4 * i + 2) = P at hle ⊢
  generalize groupsOf n * kcCcLp op (4 * i + 3) = Q at hle ⊢
  split_ifs at hle <;> omega

/-- **`child_claim_list_digest`'s instructions of `op` on `n` entries**, at the size of index `i`, on the walk
`mono`: its frame's weight, `list_split`'s and the walk's. -/
def ccW (i n : ℕ) (mono : Bool) : ℕ :=
  (omT op).getD (ccOmAt.getD i 0) 0 +
    (if n = 0 then 0 else kcLs op + if mono then monoW op i n else anyW op i n)

/-- **`child_claim_list_digest`'s instructions** on a tree of honest shape (`ccHonestH W n mono h`:
the walk `mono`, any hint). -/
theorem ccl_weight_le {i : ℕ} {W : ListFns} (hW : listFnsAll[i]? = some W) {n : ℕ} (hn : n / 17 < 2 ^ 64 - 1)
    {mono : Bool} {h : E} {rd : Reader} {t : Tree} {args rets : List E}
    (hT : B1.Digest.ccHonestH W n mono h t)
    (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram) :
    t.weight (Deployed.ωArm Deployed.xmssArmC op) ≤ ccW op i n mono := by
  obtain ⟨-, -, -, -, -, -, hom, -, -, hlt, -, -⟩ := ccNames_at hW
  obtain ⟨-, -, -, -, hals, hmls⟩ := cc_ne hW
  let Wt : Call → ℕ := fun c => if c.f = fn_idx% «list_split» then kcLs op else
    if mono then monoW op i n else anyW op i n
  obtain ⟨σ, -, hle⟩ := NodeHonest.weight_le (Deployed.ωArm Deployed.xmssArmC op) (fun _ => Wt) hT hv hb
    (by
      intro σ _ c T hmem _ t' rets' hn' hv' hb' hT'
      by_cases h0 : n = 0
      · simp [B1.Digest.ccCallsM, h0] at hmem
      simp only [B1.Digest.ccCallsM, h0, ↓reduceIte, B1.Digest.ccTsM, List.zip_cons_cons,
        List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Wt, ↓reduceIte]
        exact ls_weightLe op rd t' _ rets' hn' hv' hb'
      · cases mono
        · simp only [Wt, B1.Digest.ccWalkCall, Bool.false_eq_true, hals, ↓reduceIte] at hT' ⊢
          exact any_weight_le op hW hn hT' hv' hb'
        · simp only [Wt, B1.Digest.ccWalkCall, hmls, ↓reduceIte] at hT' ⊢
          exact mono_weight_le op hW hn hT' hv' hb')
  have hom' := om_eq op (i := ccOmAt.getD i 0) hlt
  rw [hom] at hom'
  rw [hom'] at hle
  unfold ccW
  by_cases h0 : n = 0
  · have hc : callsW Wt (B1.Digest.ccCallsM W mono n σ) = 0 := by simp [callsW, B1.Digest.ccCallsM, h0]
    simp only [h0, ↓reduceIte]
    omega
  · have hc : callsW Wt (B1.Digest.ccCallsM W mono n σ) = kcLs op +
        if mono then monoW op i n else anyW op i n := by
      cases mono <;>
      simp only [callsW, B1.Digest.ccCallsM, B1.Digest.ccWalkCall, h0, ↓reduceIte, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Wt, hals, hmls, Bool.false_eq_true] <;>
      omega
    simp only [h0, ↓reduceIte]
    omega

/-- A size's seventeen entries of a table that lists each size's, the size of index `i`. -/
def sizePart (l : List ℕ) (i : ℕ) : List ℕ := (l.drop (17 * i)).take 17

theorem getD_le_lmax (l : List ℕ) (k : ℕ) : l.getD k 0 ≤ B1.lmax l := by
  by_cases hk : k < l.length
  · rw [List.getD_eq_getElem _ _ hk]
    exact B1.le_lmax (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

theorem getD_le_lmax_sizePart (l : List ℕ) (i : ℕ) {k : ℕ} (hk : k < 17) :
    l.getD (17 * i + k) 0 ≤ B1.lmax (sizePart l i) := by
  have h := getD_le_lmax (sizePart l i) k
  rwa [sizePart, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, List.getElem?_drop,
    ← List.getD_eq_getElem?_getD] at h

/-- The per-entry slope of `ccW` at the size of index `i`: `⌈K / 136⌉` of the larger of the two walks' big loops'
`K` per iteration. -/
def ccSOf (i : ℕ) : ℕ := (max (kcCcLp op (4 * i)) (kcCcLp op (4 * i + 2)) + 135) / 136

/-- The constant of `ccW` at the size of index `i`: the two frames (the walk's the larger), `list_split`, at most
`7` iterations of a group loop (`n % 136 / 17 ≤ 7`) and the largest last digest, of either walk. -/
def ccAOf (i : ℕ) : ℕ :=
  (omT op).getD (ccOmAt.getD i 0) 0 + kcLs op +
    max ((omT op).getD (anyOmAt.getD i 0) 0) ((omT op).getD (monoOmAt.getD i 0) 0) +
    7 * max (kcCcLp op (4 * i + 1)) (kcCcLp op (4 * i + 3)) +
    max (B1.lmax (sizePart (kcCclT op) i)) (B1.lmax (sizePart (kcCcmT op) i))

/-- The per-entry slope of `ccW`, at every size. -/
def ccS : ℕ := max (ccSOf op 0) (ccSOf op 1)

/-- The constant of `ccW`, at every size. -/
def ccA : ℕ := max (ccAOf op 0) (ccAOf op 1)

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

/-- **`child_claim_list_digest`'s instructions at one size** within `ccAOf op i + n · ccSOf op i`. -/
theorem ccW_leOf (i n : ℕ) (mono : Bool) : ccW op i n mono ≤ ccAOf op i + n * ccSOf op i := by
  unfold ccW ccAOf ccSOf
  have hk := B1.Digest.lastIdx_lt n
  split
  · omega
  · cases mono
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold anyW
      have := getD_le_lmax_sizePart (kcCclT op) i hk
      have := walkW_le (n := n) (K0 := kcCcLp op (4 * i)) (K1 := kcCcLp op (4 * i + 1))
        (K := max (kcCcLp op (4 * i)) (kcCcLp op (4 * i + 2)))
        (M := max (kcCcLp op (4 * i + 1)) (kcCcLp op (4 * i + 3)))
        (le_max_left _ _) (le_max_left _ _)
      have := le_max_left ((omT op).getD (anyOmAt.getD i 0) 0) ((omT op).getD (monoOmAt.getD i 0) 0)
      have := le_max_left (B1.lmax (sizePart (kcCclT op) i)) (B1.lmax (sizePart (kcCcmT op) i))
      omega
    · simp only [↓reduceIte]
      unfold monoW
      have := getD_le_lmax_sizePart (kcCcmT op) i hk
      have := walkW_le (n := n) (K0 := kcCcLp op (4 * i + 2)) (K1 := kcCcLp op (4 * i + 3))
        (K := max (kcCcLp op (4 * i)) (kcCcLp op (4 * i + 2)))
        (M := max (kcCcLp op (4 * i + 1)) (kcCcLp op (4 * i + 3)))
        (le_max_right _ _) (le_max_right _ _)
      have := le_max_right ((omT op).getD (anyOmAt.getD i 0) 0) ((omT op).getD (monoOmAt.getD i 0) 0)
      have := le_max_right (B1.lmax (sizePart (kcCclT op) i)) (B1.lmax (sizePart (kcCcmT op) i))
      omega

/-- **`child_claim_list_digest`'s instructions** within `ccA op + n · ccS op`, at every size. -/
theorem ccW_le {i : ℕ} (hi : i < 2) (n : ℕ) (mono : Bool) : ccW op i n mono ≤ ccA op + n * ccS op := by
  have h := ccW_leOf op i n mono
  have hA : ccAOf op i ≤ ccA op := by
    interval_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hS : n * ccSOf op i ≤ n * ccS op := Nat.mul_le_mul_left _ (by
    interval_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _)
  omega

end
end LeanVM.Guest.Budget
