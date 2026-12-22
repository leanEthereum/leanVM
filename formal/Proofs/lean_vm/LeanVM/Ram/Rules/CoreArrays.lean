module

public import LeanVM.Ram.Rules.Prim
public import LeanVM.Ram.Code.Arrays
import LeanVM.Ram.Repr
import Mathlib.Tactic.Set
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic

/-!
# Core rules: the array primitives

An array's size, its entry, an array from a list, its list, copies of a value: each primitive's
own code (`BodyRuns`), then its rule by `RunsS.prim`. The mutators (`arraySet`, `arrayPush`,
`arrayAppend`, `arrayExtract`) have no rule: sources use the dictionary for in-place updates, a
list then `arrayOfList` for pushes.

`arrayToList` builds cons records from the last entry in a loop (`ToListRun`: `ToListInv`, nothing
written above the heap's bound); `arrayReplicate`'s fill loop and `arrayOfList`'s walk
(`fill_spec`, `ofList_loop`) are `Ram/Code/Arrays.lean`'s.
-/

namespace LeanVM.Ram

open LeanVM.Ram.Lang (MachineValue MachineProgram Term PrimitiveOperation)
open LeanVM.CostMachine (Instruction Program State Op limbs)

@[expose] public section

section Body

variable {Q : Program} {L : Layout} {Hmax a : ℕ} {D : ℕ → Prop} {s : State} {dest : Dest}

/-- An array's size: its record's first cell. -/
theorem BodyRuns.size {xs : Array MachineValue} (pre : BodyPre L Hmax a D s dest)
    (hc : CodeAt Q s.pc (primBodyI L .arraySize s.pc dest))
    (hA : ValRep L D s.m (s.m rA) (.array xs)) :
    BodyRuns Q L Hmax D s dest (.nat xs.size) 0 (a + 2 * a) (s.pc + 3) := by
  have ha := pre.ha
  have hH := pre.hp_le
  obtain ⟨p, hp⟩ : ∃ p, s.m rA = p := ⟨_, rfl⟩
  rw [hp] at hA
  have hlt := hA.array_lt fun x hx ↦ Nat.lt_of_not_le fun h ↦ pre.inv.fresh x h hx
  obtain ⟨-, hsz, -⟩ := hA.array_inv
  refine BodyRuns.regs pre (by native_decide) ?_ (hc.drop 1)
  code_norm hc
  rstep hc 0 a [hp, hsz]
  refine RunsTo.stop ⟨by simp, fun x hx ↦ by step_simp [], ?_⟩
  step_simp [hp, hsz]
  exact .nat _

/-- An array's entry, or the default out of bounds. -/
theorem BodyRuns.get {xs : Array MachineValue} {i : ℕ} {dv : MachineValue}
    (pre : BodyPre L Hmax a D s dest) (ha2 : 2 ≤ a)
    (hc : CodeAt Q s.pc (primBodyI L .arrayGet s.pc dest))
    (hA : ValRep L D s.m (s.m rA) (.array xs)) (hB : s.m rB = i)
    (hG : ValRep L D s.m (s.m rG) dv) :
    BodyRuns Q L Hmax D s dest (xs.getD i dv) 0 (5 * a + 2 + 2 * a) (s.pc + 13) := by
  have hH := pre.hp_le
  have ha := pre.ha
  have hheap := pre.heap_le
  have hrh := pre.regHeap
  obtain ⟨p, hp⟩ : ∃ p, s.m rA = p := ⟨_, rfl⟩
  rw [hp] at hA
  have hlt := hA.array_lt fun x hx ↦ Nat.lt_of_not_le fun h ↦ pre.inv.fresh x h hx
  obtain ⟨hDp, hsz, hf⟩ := hA.array_inv
  have hp16 := pre.inv.noReg p hDp
  have h1 := pre.inv.one
  refine BodyRuns.regs (R := rV) pre (by native_decide) ?_ (hc.drop 11)
  clear pre hA
  code_norm hc
  rstep hc 0 a [hp, hsz]
  rstep hc 1 a [hp, hsz, hB]
  rstep hc 2 1 []
  by_cases hi : i < xs.size
  · rstep hc 3 1 [hp, hsz, hB, hi]
    rstep hc 8 a [hp, hsz, hB, hi]
    rstep hc 9 a [hp, hsz, hB, hi, h1]
    rstep hc 10 a [hp, hsz, hB, hi, h1]
    refine RunsTo.stop ⟨by simp, fun x hx ↦ by step_simp [], ?_⟩
    step_simp [hp, hB, h1]
    have := (hf.get (i := i) (v := xs[i]) (by simp [hi])).2
    rw [show p + i + 1 = p + 1 + i by omega]
    simpa [Array.getD, hi] using this
  · rstep hc 3 1 [hp, hsz, hB, hi]
    rstep hc 4 1 []
    rstep hc 5 a []
    rstep hc 6 1 []
    rstep hc 7 1 [h1]
    refine RunsTo.stop ⟨by simp, fun x hx ↦ by step_simp [], ?_⟩
    step_simp []
    simpa [Array.getD, hi] using hG

/-- `arrayReplicate`: the header, then the fill loop. -/
theorem BodyRuns.replicate {n : ℕ} {v : MachineValue} (pre : BodyPre L Hmax a D s dest)
    (hc : CodeAt Q s.pc (primBodyI L .arrayReplicate s.pc dest))
    (hA : s.m rA = n) (hB : ValRep L D s.m (s.m rB) v) (hroom : s.m rHP + (n + 1) ≤ Hmax) :
    BodyRuns Q L Hmax D s dest (.array (Array.replicate n v)) (n + 1)
      (4 * a + 4 + n * (3 * a + 2) + 3 * a) (s.pc + 13) := by
  have ha1 := pre.one_le_a
  have ha := pre.ha
  have hheap := pre.heap_le
  have hrh := pre.regHeap
  have h1 := pre.inv.one
  have hDlt : ∀ x, D x → regEnd ≤ x ∧ x < s.m rHP := fun x hx ↦
    ⟨pre.inv.noReg x hx, Nat.lt_of_not_le fun h ↦ pre.inv.fresh x h hx⟩
  obtain ⟨h₀, hh⟩ : ∃ h₀, s.m rHP = h₀ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, s.m rB = w := ⟨_, rfl⟩
  rw [hw] at hB
  refine BodyRuns.alloc (X := rE) pre (by native_decide) (by native_decide) hroom ?_ (hc.drop 10)
  rw [hh] at hroom hheap hDlt
  simp only [hh]
  code_norm hc
  rstep hc 0 a [hh, hA]
  rstep hc 1 a [hh, hA, h1]
  rstep hc 2 a [hh, hA, h1]
  rstep hc 3 1 []
  rstep hc 4 1 [h1]
  refine RunsTo.seq (fill_spec (δ := h₀ + 1) (n := n) (w := w) (H := Hmax) hc (by step_close [])
    (by step_close [hh, h1]) (by step_close [hh, h1, hA]) (by step_simp [hw])
    (by step_simp [h1]) (by omega) (by omega) ha) (c₂ := 0) (fun s₂ h₂ ↦ ?_) (by omega)
  obtain ⟨hpc₂, hcp₂, hkeep₂⟩ := h₂
  have hrest : ∀ x, x < rT ∨ regEnd ≤ x → x < h₀ ∨ h₀ + (n + 1) ≤ x → s₂.m x = s.m x := by
    intro x hx hx'
    rw [hkeep₂ x (by reg_omega) (by reg_omega) (by reg_omega) (by reg_omega)]
    step_simp []
  refine RunsTo.stop ⟨by step_close [hpc₂], hrest, ?_, ?_⟩
  · rw [hkeep₂ rE (by native_decide) (by native_decide) (by native_decide) (by reg_omega)]
    step_simp [hh, h1, hA]
    omega
  refine valRep_alloc (m₀ := s.m) hDlt (fun x hx hx' ↦ hrest x (.inr hx) (.inl hx'))
    (by simp) ?_ ?_
  · rw [hkeep₂ h₀ (by reg_omega) (by reg_omega) (by reg_omega) (by omega)]
    step_simp [hh, hA]
    simp
  · intro k u hk
    rw [Array.toList_replicate, List.getElem?_replicate] at hk
    split at hk
    · rename_i hkn
      cases hk
      rw [hcp₂ k hkn]
      exact hB
    · cases hk

/-- `arrayOfList`: the list walked into a new record. -/
theorem BodyRuns.ofList {l : MachineValue} {xs : List MachineValue}
    (pre : BodyPre L Hmax a D s dest) (hc : CodeAt Q s.pc (primBodyI L .arrayOfList s.pc dest))
    (hA : ValRep L D s.m (s.m rA) l) (hl : l.toList? = some xs)
    (hroom : s.m rHP + (xs.length + 1) ≤ Hmax) :
    BodyRuns Q L Hmax D s dest (.array xs.toArray) (xs.length + 1)
      (5 * a + 4 + xs.length * (7 * a + 4) + 3 * a) (s.pc + 20) := by
  have ha1 := pre.one_le_a
  have ha := pre.ha
  have hheap := pre.heap_le
  have hrh := pre.regHeap
  have h1 := pre.inv.one
  have hDlt : ∀ x, D x → regEnd ≤ x ∧ x < s.m rHP := fun x hx ↦
    ⟨pre.inv.noReg x hx, Nat.lt_of_not_le fun h ↦ pre.inv.fresh x h hx⟩
  obtain ⟨h₀, hh⟩ : ∃ h₀, s.m rHP = h₀ := ⟨_, rfl⟩
  have hP1 := pre.inv.static.1 1 (by have := pre.pool; omega)
  have hP2 := pre.inv.static.1 2 (by have := pre.pool; omega)
  refine BodyRuns.alloc (X := rD) pre (by native_decide) (by native_decide) hroom ?_ (hc.drop 17)
  rw [hh] at hroom hheap hDlt
  have hP1' := hDlt _ hP1.1
  have hP2' := hDlt _ hP2.1
  set n := xs.length with hn
  simp only [hh]
  code_norm hc
  rstep hc 0 a [hh, h1]
  refine RunsTo.seq (ofList_loop (h₀ := h₀) (n := n) (H := Hmax) hc ha (by omega) hn.symm
    (fun x hx ↦ hDlt x hx) ⟨hP1.1, hP2.1⟩ (by step_simp [hP1.2]) (by step_simp [hP2.2])
    (by step_simp [hh]) (by step_simp [h1]) (by step_close []) (by step_simp [hh, h1])
    (by step_simp []; exact hA.mono (Extends.update_reg (by native_decide) pre.inv.noReg)) hl)
    (c₂ := 0) (fun s₂ h₂ ↦ ?_) (by omega)
  obtain ⟨hpc₂, hD₂, hsz₂, hent₂, hkeep₂⟩ := h₂
  have hrest : ∀ x, x < rT ∨ regEnd ≤ x → x < h₀ ∨ h₀ + (n + 1) ≤ x → s₂.m x = s.m x := by
    intro x hx hx'
    rw [hkeep₂ x (by reg_omega) (by reg_omega) (by reg_omega) (by reg_omega) (by reg_omega)
      (by omega)]
    step_simp []
  refine RunsTo.stop ⟨by step_close [hpc₂], hrest, by step_close [hD₂], ?_⟩
  refine valRep_alloc (m₀ := s.m) hDlt (fun x hx hx' ↦ hrest x (.inr hx) (.inl hx'))
    (by simp [hn]) (by rw [hsz₂]; simp [hn]) fun k u hk ↦ ?_
  have := hent₂ k u (by simpa using hk)
  exact this.mono (Extends.of_eq fun x hx ↦ by have := (hDlt x hx).1; step_simp [])

/-- `arrayToList`'s loop head with `r` entries left (`ToListInv`), nothing above `H` written. -/
abbrev ToListRun (L : Layout) (D : ℕ → Prop) (s : State) (p q h₀ n a c₀ H : ℕ)
    (xs : Array MachineValue) (r : ℕ) (s₁ : State) : Prop :=
  ToListInv L D s p q h₀ n a c₀ xs r s₁ ∧ ∀ x, H < x → s₁.m x = s.m x

/-- `arrayToList`'s loop at `p + 6`: a cons record, the loop's test. -/
private def toListLoopI (L : Layout) (p : ℕ) : List Instruction :=
  [.op .sub rS rS rOne, .load rV rS, .store rHP rOne, .op .add rT rHP (L.poolBase + 1),
    .store rT rV, .op .add rT rHP (L.poolBase + 2), .store rT rP, .op .add rP rHP rZero,
    .op .add rHP rHP (L.poolBase + 3), .op .lessThan rC rB rS, .const rT (p + 6), .jumpIf rC rT]

private theorem toList_loop_at {p : ℕ} (hc : CodeAt Q p (primBodyI L .arrayToList p dest)) :
    CodeAt Q (p + 6) (toListLoopI L p) :=
  (hc.drop 6).take 12

/-- One round's code, from the loop head at `p + 15` with `r + 1` entries left: the cons record of
the entry at `q + r` (holding `w`) and the list at `rP` (`P`), at the heap pointer `h`. -/
private theorem toList_round_run {s : State} {p q r h H P w : ℕ}
    (hl : CodeAt Q (p + 6) (toListLoopI L p))
    (ha : limbs H ≤ a) (hpc : s.pc = p + 15) (hS : s.m rS = q + (r + 1)) (hB : s.m rB = q)
    (hh : s.m rHP = h) (hP : s.m rP = P) (h0 : s.m rZero = 0) (h1 : s.m rOne = 1)
    (hq1 : s.m (L.poolBase + 1) = 1) (hq2 : s.m (L.poolBase + 2) = 2)
    (hq3 : s.m (L.poolBase + 3) = 3) (hw : s.m (q + r) = w) (hq : regEnd ≤ q)
    (hqh : q + r < h) (hpool : regEnd ≤ L.poolBase + 1 ∧ L.poolBase + 3 < h) (hH : h + 3 ≤ H) :
    RunsTo Q s (10 * a + 2) fun s₂ ↦ s₂.pc = p + 15 ∧ s₂.m rS = q + r ∧ s₂.m rB = q ∧
      s₂.m rHP = h + 3 ∧ s₂.m rP = h ∧ s₂.m h = 1 ∧ s₂.m (h + 1) = w ∧ s₂.m (h + 2) = P ∧
      (∀ x, x < rHP ∨ x = rFP ∨ (regEnd ≤ x ∧ x < h) → s₂.m x = s.m x) ∧
      ∀ x, H < x → s₂.m x = s.m x := by
  have hlt : q < q + (r + 1) := by omega
  rstep hl 9 a [hpc, hS, hB]
  rstep hl 10 1 []
  rstep hl 11 1 [hS, hB, hlt]
  rstep hl 0 a [hS, hB, h1]
  rstep hl 1 a [hS, hB, h1]
  rstep hl 2 a [hS, hB, h1, hh]
  rstep hl 3 a [hS, hB, h1, hh, hq1]
  rstep hl 4 a [hS, hB, h1, hh, hq1]
  rstep hl 5 a [hS, hB, h1, hh, hq1, hq2]
  rstep hl 6 a [hS, hB, h1, hh, hq1, hq2, hP]
  rstep hl 7 a [hS, hB, h1, hh, hq1, hq2, hP, h0]
  rstep hl 8 a [hS, hB, h1, hh, hq1, hq2, hq3, hP, h0]
  exact RunsTo.stop ⟨by step_close [], by step_close [hS, h1], by step_simp [hB],
    by step_close [hh, hq3], by step_close [hh, h0], by step_simp [hh, h1],
    by step_simp [hh, hS, h1, hq1, Nat.add_sub_cancel, ← Nat.add_assoc, hw],
    by step_simp [hh, hq2, hP],
    fun x hx ↦ by step_simp [], fun x hx ↦ by step_simp []⟩

/-- A round of `arrayToList`'s loop: one cons record. -/
theorem toListRun_round {s : State} {p q h₀ n H c₀ : ℕ} {xs : Array MachineValue}
    (hc : CodeAt Q p (primBodyI L .arrayToList p dest)) (ha : limbs H ≤ a)
    (hH : h₀ + 3 * n ≤ H) (hn : xs.size = n) (hDlt : ∀ x, D x → regEnd ≤ x ∧ x < h₀)
    (hq : regEnd ≤ q) (hqn : q + n ≤ h₀) (hf : FieldsRep L D s.m q xs.toList)
    (hP : D (L.poolBase + 1) ∧ D (L.poolBase + 2) ∧ D (L.poolBase + 3))
    (hp : s.m (L.poolBase + 1) = 1 ∧ s.m (L.poolBase + 2) = 2 ∧ s.m (L.poolBase + 3) = 3)
    (h0 : s.m rZero = 0) (h1 : s.m rOne = 1) (r : ℕ) (s₁ : State)
    (hI : ToListRun L D s p q h₀ n a c₀ H xs (r + 1) s₁) :
    Reaches Q s₁ (ToListRun L D s p q h₀ n a c₀ H xs r) := by
  have ha1 : 1 ≤ a := (LeanVM.Ram.Lang.one_le_limbs _).trans ha
  obtain ⟨⟨j, hj, hpc₁, hS₁, hB₁, hh₁, hv₁, hk₁, hcost⟩, hhi₁⟩ := hI
  have hP1 := hDlt _ hP.1
  have hP2 := hDlt _ hP.2.1
  have hP3 := hDlt _ hP.2.2
  obtain ⟨P, hPv⟩ : ∃ P, s₁.m rP = P := ⟨_, rfl⟩
  rw [hPv] at hv₁
  have hrun := toList_round_run (toList_loop_at hc) ha hpc₁ hS₁ hB₁ hh₁ hPv
    ((hk₁ _ (.inl (by native_decide))).trans h0) ((hk₁ _ (.inl (by native_decide))).trans h1)
    ((hk₁ _ (.inr (.inr hP1))).trans hp.1) ((hk₁ _ (.inr (.inr hP2))).trans hp.2.1)
    ((hk₁ _ (.inr (.inr hP3))).trans hp.2.2)
    (hk₁ _ (.inr (.inr ⟨by omega, by omega⟩))) hq (by omega) ⟨hP1.1, by omega⟩ (by omega)
  have hrn : r < xs.toList.length := by simp; omega
  refine Reaches.mono hrun fun s₂ ⟨hc₂, hpc₂, hS₂, hB₂, hh₂, hP₂, hm0, hm1, hm2, hk₂, hhi₂⟩ ↦
    ⟨⟨j + 1, by omega, hpc₂, hS₂, hB₂, by rw [hh₂]; omega, ?_, fun x hx ↦ ?_, ?_⟩,
      fun x hx ↦ (hhi₂ x hx).trans (hhi₁ x hx)⟩
  · rw [hP₂, List.drop_eq_getElem_cons hrn]
    have hD : ∀ x, D x → s₂.m x = s.m x := fun x hx ↦
      (hk₂ x (.inr (.inr ⟨(hDlt x hx).1, by have := (hDlt x hx).2; omega⟩))).trans
        (hk₁ x (.inr (.inr (hDlt x hx))))
    refine .ctor (.inr ⟨by omega, by omega⟩) hm0 (.cons (.inr ⟨by omega, by omega⟩) ?_
      (.cons (.inr ⟨by omega, by omega⟩) ?_ (.nil _)))
    · rw [hm1]
      exact ((hf.get (List.getElem?_eq_getElem hrn)).2).mono fun x hx ↦
        ⟨.inl hx, hD x hx⟩
    · rw [hm2]
      exact hv₁.mono fun x hx ↦ ⟨by
        rcases hx with hx | hx
        · exact .inl hx
        · exact .inr ⟨hx.1, by omega⟩, hk₂ x (by
          rcases hx with hx | hx
          · exact .inr (.inr ⟨(hDlt x hx).1, by have := (hDlt x hx).2; omega⟩)
          · exact .inr (.inr ⟨by omega, hx.2⟩))⟩
  · rcases hx with hx | hx | hx
    · rw [hk₂ x (.inl hx)]; exact hk₁ x (.inl hx)
    · rw [hk₂ x (.inr (.inl hx))]; exact hk₁ x (.inr (.inl hx))
    · rw [hk₂ x (.inr (.inr ⟨hx.1, by omega⟩))]; exact hk₁ x (.inr (.inr hx))
  · have : (j + 1) * (10 * a + 2) = j * (10 * a + 2) + (10 * a + 2) := Nat.succ_mul _ _
    omega

/-- The end of `arrayToList`'s loop. -/
theorem toListRun_exit {s : State} {p q h₀ n H c₀ : ℕ} {xs : Array MachineValue}
    (hc : CodeAt Q p (primBodyI L .arrayToList p dest)) (ha : limbs H ≤ a) (hqH : q ≤ H)
    (hrH : regEnd ≤ H) (h16 : regEnd ≤ h₀) (hDlt : ∀ x, D x → regEnd ≤ x ∧ x < h₀) (s₁ : State)
    (hI : ToListRun L D s p q h₀ n a c₀ H xs 0 s₁) :
    Reaches Q s₁ fun s' ↦ s'.cost ≤ c₀ + n * (10 * a + 2) + (a + 2) ∧ s'.pc = p + 18 ∧
      s'.m rHP = h₀ + 3 * n ∧
      ValRep L (fun x ↦ D x ∨ (h₀ ≤ x ∧ x < h₀ + 3 * n)) s'.m (s'.m rP)
        (MachineValue.ofList xs.toList) ∧
      (∀ x, x < rHP ∨ x = rFP ∨ (regEnd ≤ x ∧ x < h₀) → s'.m x = s.m x) ∧
      ∀ x, H < x → s'.m x = s.m x := by
  have ha1 : 1 ≤ a := (LeanVM.Ram.Lang.one_le_limbs _).trans ha
  obtain ⟨⟨j, hj, hpc₁, hS₁, hB₁, hh₁, hv₁, hk₁, hcost⟩, hhi₁⟩ := hI
  have hjn : j = n := by omega
  subst j
  simp only [Nat.add_zero, List.drop_zero] at hS₁ hv₁
  have hrun : RunsTo Q s₁ (a + 2) fun s₂ ↦ s₂.pc = p + 18 ∧ s₂.m rHP = h₀ + 3 * n ∧
      s₂.m rP = s₁.m rP ∧ ∀ x, x ≠ rC → x ≠ rT → s₂.m x = s₁.m x := by
    code_norm hc
    rstep hc 15 a [hpc₁, hS₁, hB₁]
    rstep hc 16 1 []
    rstep hc 17 1 [hS₁, hB₁, Nat.lt_irrefl]
    exact RunsTo.stop ⟨by step_close [], by step_simp [hh₁], by step_simp [],
      fun x h₁ h₂ ↦ by step_simp []⟩
  refine Reaches.mono hrun fun s₂ ⟨hc₂, hpc₂, hh₂, hP₂, hk₂⟩ ↦ ⟨by omega, hpc₂, hh₂, ?_,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hP₂]
    exact hv₁.mono fun x hx ↦ ⟨hx, hk₂ x (by
      rcases hx with hx | hx
      · have := (hDlt x hx).1; reg_omega
      · reg_omega) (by
      rcases hx with hx | hx
      · have := (hDlt x hx).1; reg_omega
      · reg_omega)⟩
  · rw [hk₂ x (by reg_omega) (by reg_omega)]
    exact hk₁ x hx
  · rw [hk₂ x (by reg_omega) (by reg_omega)]
    exact hhi₁ x hx

/-- `arrayToList`'s loop from `p + 15`: the cons records of the entries from the last, at
`[h₀, h₀ + 3n)`. -/
theorem toListRun_loop {s s₁ : State} {p q h₀ n H : ℕ} {xs : Array MachineValue}
    (hc : CodeAt Q p (primBodyI L .arrayToList p dest)) (ha : limbs H ≤ a)
    (hH : h₀ + 3 * n ≤ H) (hn : xs.size = n) (hDlt : ∀ x, D x → regEnd ≤ x ∧ x < h₀)
    (hq : regEnd ≤ q) (hqn : q + n ≤ h₀) (hf : FieldsRep L D s.m q xs.toList)
    (hP : D (L.poolBase + 1) ∧ D (L.poolBase + 2) ∧ D (L.poolBase + 3))
    (hp : s.m (L.poolBase + 1) = 1 ∧ s.m (L.poolBase + 2) = 2 ∧ s.m (L.poolBase + 3) = 3)
    (h0 : s.m rZero = 0) (h1 : s.m rOne = 1) (hT : D L.tagBase ∧ s.m L.tagBase = 0)
    (hpc : s₁.pc = p + 15) (hS : s₁.m rS = q + n) (hB : s₁.m rB = q) (hh : s₁.m rHP = h₀)
    (hP0 : s₁.m rP = L.tagBase)
    (hk : ∀ x, x < rHP ∨ x = rFP ∨ (regEnd ≤ x ∧ x < h₀) → s₁.m x = s.m x)
    (hhi : ∀ x, H < x → s₁.m x = s.m x) :
    RunsTo Q s₁ (n * (10 * a + 2) + (a + 2)) fun s' ↦ s'.pc = p + 18 ∧
      s'.m rHP = h₀ + 3 * n ∧
      ValRep L (fun x ↦ D x ∨ (h₀ ≤ x ∧ x < h₀ + 3 * n)) s'.m (s'.m rP)
        (MachineValue.ofList xs.toList) ∧
      (∀ x, x < rHP ∨ x = rFP ∨ (regEnd ≤ x ∧ x < h₀) → s'.m x = s.m x) ∧
      ∀ x, H < x → s'.m x = s.m x := by
  have h16 : regEnd ≤ h₀ := by omega
  have hTl := hDlt _ hT.1
  refine (Reaches.loop (ToListRun L D s p q h₀ n a s₁.cost H xs)
    (toListRun_round hc ha hH hn hDlt hq hqn hf hP hp h0 h1)
    (toListRun_exit hc ha (by omega) (by omega) h16 hDlt) n s₁
    ⟨⟨0, by omega, hpc, hS, hB, by simp [hh], ?_, hk, by simp⟩, hhi⟩).mono
    fun s' h ↦ ⟨by omega, h.2⟩
  rw [hP0, List.drop_eq_nil_of_le (by simp [hn])]
  exact .ctor (.inl hT.1) ((hk _ (.inr (.inr hTl))).trans hT.2) (.nil _)

/-- `arrayToList`: cons records built from the last entry. -/
theorem BodyRuns.toList {xs : Array MachineValue}
    (pre : BodyPre L Hmax a D s dest) (hc : CodeAt Q s.pc (primBodyI L .arrayToList s.pc dest))
    (hA : ValRep L D s.m (s.m rA) (.array xs)) (hroom : s.m rHP + (3 * xs.size + 1) ≤ Hmax) :
    BodyRuns Q L Hmax D s dest (.ofList xs.toList) (3 * xs.size + 1)
      (4 * a + 5 + xs.size * (10 * a + 2) + 2 * a) (s.pc + 20) := by
  have ha1 := pre.one_le_a
  have ha := pre.ha
  have hheap := pre.heap_le
  have hrh := pre.regHeap
  have h1 := pre.inv.one
  have h0 := pre.inv.zero
  have hDlt : ∀ x, D x → regEnd ≤ x ∧ x < s.m rHP := fun x hx ↦
    ⟨pre.inv.noReg x hx, Nat.lt_of_not_le fun h ↦ pre.inv.fresh x h hx⟩
  obtain ⟨p, hp⟩ : ∃ p, s.m rA = p := ⟨_, rfl⟩
  obtain ⟨h₀, hh⟩ : ∃ h₀, s.m rHP = h₀ := ⟨_, rfl⟩
  rw [hp] at hA
  rw [hh] at hroom hheap hDlt
  have hlt := hA.array_lt fun x hx ↦ (hDlt x hx).2
  obtain ⟨hDp, hsz, hf⟩ := hA.array_inv
  have hp16 := pre.inv.noReg p hDp
  set n := xs.size with hn
  have hpool := pre.pool
  have hP1 := pre.inv.static.1 1 (by omega)
  have hP2 := pre.inv.static.1 2 (by omega)
  have hP3 := pre.inv.static.1 3 (by omega)
  have hT := pre.inv.static.2.1 0 (by have := pre.tags; omega)
  simp only [Nat.add_zero] at hT
  have hTl := hDlt _ hT.1
  have hrun : RunsTo Q s (4 * a + 5 + n * (10 * a + 2)) fun s₁ ↦ s₁.pc = s.pc + 18 ∧
      s₁.m rHP = h₀ + 3 * n ∧
      ValRep L (fun x ↦ D x ∨ (h₀ ≤ x ∧ x < h₀ + 3 * n)) s₁.m (s₁.m rP)
        (MachineValue.ofList xs.toList) ∧
      (∀ x, x < rHP ∨ x = rFP ∨ (regEnd ≤ x ∧ x < h₀) → s₁.m x = s.m x) ∧
      ∀ x, Hmax < x → s₁.m x = s.m x := by
    clear pre hA
    code_norm hc
    rstep hc 0 1 []
    rstep hc 1 a [hp, h1]
    rstep hc 2 a [hp, h1, hsz]
    rstep hc 3 a [hp, h1, hsz]
    rstep hc 4 1 []
    rstep hc 5 1 [h1]
    refine RunsTo.seq (toListRun_loop (s := s) (q := p + 1) (h₀ := h₀) (n := n) (H := Hmax) hc ha
      (by omega) hn.symm hDlt (by omega) (by omega) hf ⟨hP1.1, hP2.1, hP3.1⟩
      ⟨hP1.2, hP2.2, hP3.2⟩ h0 h1 hT (by step_close []) (by step_simp [hp, h1, hsz])
      (by step_simp [hp, h1]) (by step_simp [hh]) (by step_simp [])
      (fun x hx ↦ by step_simp []) (fun x hx ↦ by step_simp []))
      (c₂ := 0) (fun s₂ h₂ ↦ RunsTo.stop h₂) (by omega)
  obtain ⟨s₁, hst, hin, hout, hc₁, hpc, hh₁, hv, hk, hhi⟩ := hrun
  have hkD : ∀ x, D x → s₁.m x = s.m x := fun x hx ↦ hk x (.inr (.inr (hDlt x hx)))
  have hinv : Inv L (fun x ↦ D x ∨ (h₀ ≤ x ∧ x < h₀ + 3 * n)) s₁ Hmax :=
    (pre.inv.congr (fun x hx ↦ by
        rcases hx with rfl | rfl | hx
        · exact hk _ (.inl (by native_decide))
        · exact hk _ (.inl (by native_decide))
        · exact hkD x hx) (by omega) (by omega)).extend (fun x hx ↦ .inl hx)
      fun x hx ↦ hx.imp_right fun h ↦ ⟨by omega, by omega⟩
  refine BodyRuns.put pre (by native_decide) hst hin hout (by rw [hpc]; exact hc.drop 18) (by omega)
    hinv (fun x hx ↦ ⟨.inl hx, hkD x hx⟩) (fun x hx hx' ↦ ?_) (hk _ (.inr (.inl rfl)))
    (by omega) (by omega) hhi hv (by omega)
  rcases hx with hx | hx
  · exact absurd hx hx'
  · omega

end Body

variable {P : MachineProgram} {env : List MachineValue}

theorem RunsS.arrSize {d d' : Dict} {ts : List Term} {xs : Array MachineValue} {c : ℕ}
    (hl : RunsListS P env d ts [.array xs] d' c) :
    RunsS P env d (.primitive .arraySize ts) (.nat xs.size) d' (c + Price.arrSize) :=
  RunsS.prim hl (fun _ _ _ _ pre hc hargs _ ↦ BodyRuns.size pre hc (hargs 0 _ (by native_decide) rfl))
    (by
      simp only [Price.arrSize, Price.fetch, Price.put, A, List.length_cons, List.length_nil]
      omega)
    (by simp only [Price.arrSize, Price.fetch, Price.put, A]; omega)

theorem RunsS.arrGet {d d' : Dict} {ts : List Term} {xs : Array MachineValue} {i : ℕ}
    {dv : MachineValue} {c : ℕ} (hl : RunsListS P env d ts [.array xs, .nat i, dv] d' c) :
    RunsS P env d (.primitive .arrayGet ts) (xs.getD i dv) d' (c + Price.arrGet) :=
  RunsS.prim hl (fun _ _ _ _ pre hc hargs _ ↦ BodyRuns.get pre (by native_decide) hc
      (hargs 0 _ (by native_decide) rfl) (hargs.nat (j := 1) (by native_decide) rfl) (hargs 2 _ (by native_decide) rfl))
    (by
      simp only [Price.arrGet, Price.fetch, Price.put, A, List.length_cons, List.length_nil]
      omega)
    (by simp only [Price.arrGet, Price.fetch, Price.put, A]; omega)

theorem toList?_ofList : ∀ xs : List MachineValue, (MachineValue.ofList xs).toList? = some xs
  | [] => rfl
  | x :: xs => by simp [MachineValue.ofList, MachineValue.toList?, toList?_ofList xs]

theorem RunsS.arrOfList {d d' : Dict} {ts : List Term} {xs : List MachineValue} {c : ℕ}
    (hl : RunsListS P env d ts [MachineValue.ofList xs] d' c) :
    RunsS P env d (.primitive .arrayOfList ts) (.array xs.toArray) d'
      (c + Price.arrOfList xs.length) :=
  RunsS.prim hl (fun _ _ _ _ pre hc hargs hroom ↦ BodyRuns.ofList pre hc
      (hargs 0 _ (by native_decide) rfl) (toList?_ofList xs) hroom)
    (by simp only [Price.arrOfList, A, List.length_cons, List.length_nil]; omega)
    (by simp only [Price.arrOfList, A]; omega)

theorem RunsS.arrToList {d d' : Dict} {ts : List Term} {xs : Array MachineValue} {c : ℕ}
    (hl : RunsListS P env d ts [.array xs] d' c) :
    RunsS P env d (.primitive .arrayToList ts) (MachineValue.ofList xs.toList) d'
      (c + Price.arrToList xs.size) :=
  RunsS.prim hl (fun _ _ _ _ pre hc hargs hroom ↦ BodyRuns.toList pre hc
      (hargs 0 _ (by native_decide) rfl) hroom)
    (by simp only [Price.arrToList, A, List.length_cons, List.length_nil]; omega)
    (by simp only [Price.arrToList, A]; omega)

theorem RunsS.arrReplicate {d d' : Dict} {ts : List Term} {n : ℕ} {v : MachineValue} {c : ℕ}
    (hl : RunsListS P env d ts [.nat n, v] d' c) :
    RunsS P env d (.primitive .arrayReplicate ts) (.array (Array.replicate n v)) d'
      (c + Price.arrReplicate n) :=
  RunsS.prim hl (fun _ _ _ _ pre hc hargs hroom ↦ BodyRuns.replicate pre hc
      (hargs.nat (j := 0) (by native_decide) rfl) (hargs 1 _ (by native_decide) rfl) hroom)
    (by simp only [Price.arrReplicate, A, List.length_cons, List.length_nil]; omega)
    (by simp only [Price.arrReplicate, A]; omega)

theorem Runs.arrSize {ts : List Term} {xs : Array MachineValue} {c : ℕ}
    (hl : RunsList P env ts [.array xs] c) :
    Runs P env (.primitive .arraySize ts) (.nat xs.size) (c + Price.arrSize) :=
  fun d ↦ RunsS.arrSize (hl d)

theorem Runs.arrGet {ts : List Term} {xs : Array MachineValue} {i : ℕ} {dv : MachineValue}
    {c : ℕ} (hl : RunsList P env ts [.array xs, .nat i, dv] c) :
    Runs P env (.primitive .arrayGet ts) (xs.getD i dv) (c + Price.arrGet) :=
  fun d ↦ RunsS.arrGet (hl d)

theorem Runs.arrOfList {ts : List Term} {xs : List MachineValue} {c : ℕ}
    (hl : RunsList P env ts [MachineValue.ofList xs] c) :
    Runs P env (.primitive .arrayOfList ts) (.array xs.toArray) (c + Price.arrOfList xs.length) :=
  fun d ↦ RunsS.arrOfList (hl d)

theorem Runs.arrToList {ts : List Term} {xs : Array MachineValue} {c : ℕ}
    (hl : RunsList P env ts [.array xs] c) :
    Runs P env (.primitive .arrayToList ts) (MachineValue.ofList xs.toList)
      (c + Price.arrToList xs.size) :=
  fun d ↦ RunsS.arrToList (hl d)

theorem Runs.arrReplicate {ts : List Term} {n : ℕ} {v : MachineValue} {c : ℕ}
    (hl : RunsList P env ts [.nat n, v] c) :
    Runs P env (.primitive .arrayReplicate ts) (.array (Array.replicate n v))
      (c + Price.arrReplicate n) :=
  fun d ↦ RunsS.arrReplicate (hl d)

end

end LeanVM.Ram
