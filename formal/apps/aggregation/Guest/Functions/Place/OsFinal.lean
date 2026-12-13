/-
  Guest.Functions.Place.OsFinal

  `open_stacked`'s helpers within the words bounds of their trees.
-/

module

public import Guest.Functions.Place.ArmFinal
public import Guest.Functions.Place.LsKey
public import Guest.Functions.Place.ArmSpec
public import Guest.Functions.Place.LrProof
import Guest.Functions.Place.LpBound
public import Guest.Functions.Whir.DataSpec
import Guest.Functions.Whir.HelperAll
import Guest.Value.Bits
import Mathlib.Data.List.GetD

/-!
# `level_residual` within a words bound

`lr_size_le`: placed after a fresh copy of its words (positions, basis row, high part, all zero),
`level_residual` holds on a fresh memory, so a words bound of its trees is at least its frame and
buffers. `level_residual_completeAtB`: each entry is `LrAtO` at `some B`: on an instance whose
buffers and caller's words some memory holds, the placed tree's words are at most `B`
(`relAtIn_leOn`); on any other, its frame and buffers alone, the relation vacuous.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open LeanVM.Guest.Functions.Whir
open Common.Parameters
open LeanVM.Protocol.Verifier hiding Layout

@[expose] public section

theorem resSizes_sum_le (q : ℕ) : (resSizes q).sum ≤ 2 * q + 4 := by
  have h1 := Nat.div_add_mod q 8
  have h2 : q / 8 ≤ 8 * (q / 8) := Nat.le_mul_of_pos_left _ (by norm_num)
  simp only [resSizes, resBatch, List.sum_cons, List.sum_nil]
  omega

theorem resLb_within (fs : FnId → ℕ) (name : FnId) (F : E × E → E → E × E) (a0 : E × E) (Pos : ℕ → E)
    (q fp : ℕ) : Within (resLb fs name F a0 Pos q fp) fp (fs name + (resSizes q).sum) := by
  intro e he
  simp only [resLb, List.mem_singleton] at he
  subst he
  simp only [resW_length, resSizes, List.sum_cons, List.sum_nil]
  omega

theorem resLb_disj (fs : FnId → ℕ) (name : FnId) (F : E × E → E → E × E) (a0 : E × E) (Pos : ℕ → E)
    (q fp : ℕ) : DisjL (resLb fs name F a0 Pos q fp) := by
  simp [resLb, DisjL]

/-- **A words bound of `level_residual`'s trees is at least its frame and buffer**, frames below
`2^32`, at query counts below `2^20`. -/
theorem lr_size_le {name loop1 loop2 : FnId} {q cols nhs hbits : ℕ}
    (hlr : FnIs name (osParams 6) (lrBody loop1 loop2))
    (hl1 : FnIs loop1 (osParams 7) (lrLoop1Body cols nhs hbits loop1))
    (hl2 : FnIs loop2 (osParams 7) (lrLoop2Body cols nhs hbits loop2))
    (hF : LrFacts cols nhs hbits loop1 loop2) (hqb : resBatch ≤ q) (hq20 : q ≤ 2 ^ 20)
    (fs : FnId → ℕ) (cert : FnId → V → ℕ)
    (κ : ℕ) (hfs : ∀ f, fs f < 2 ^ 32) {B : ℕ}
    (hT : TotalLeOn coreProgram fs name (fun a ↦ a.getD 4 0 = ofK (addressOfIndex (q / resBatch)) ∧
      a.getD 5 0 = ofK (addressOfIndex (q % resBatch))) (fun _ ↦ B)) :
    fs name + (resSizes q).sum ≤ B := by
  have hsm : cols + nhs ≤ 2 ^ 20 := hF.2.2.2.2.2.2
  have hq : q < ordG := lt_of_le_of_lt hq20 (by decide)
  -- the positions' cells and their folds', `qFold` further, in one run of zeros
  set posW : List E := List.replicate (qFold + q) 0 with hposW
  set dW : List E := List.replicate cols 0 with hdW
  set hsW : List E := List.replicate nhs 0 with hhsW
  set Lin0 : Layout := [(0, posW), (qFold + q, dW), (qFold + q + cols, hsW)] with hLin0
  set fp0 := qFold + q + cols + nhs with hfp0
  have hlP : posW.length = qFold + q := by simp [hposW]
  have hlD : dW.length = cols := by simp [hdW]
  have hlH : hsW.length = nhs := by simp [hhsW]
  have hLW : Within Lin0 0 fp0 := by
    intro e he
    simp only [hLin0, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · simp only [hlP]; omega
    · simp only [hlD]; omega
    · simp only [hlH]; omega
  have hLD : DisjL Lin0 := by
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons
      (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · left; simp only [hlP]; omega
      · left; simp only [hlP]; omega
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      left; simp only [hlD]; omega
  have hreg : RegPtrs [(0, q), (1, cols), (2, nhs)]
      [ofK (addressOfIndex 0), ofK (addressOfIndex (qFold + q)), ofK (addressOfIndex (qFold + q + cols)), 0,
        gen ^ (q / resBatch), gen ^ (q % resBatch)]
      (RegionL Lin0) := by
    intro e he t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨0 + t, Main.addr_ofK _ _, (0, posW), by simp [hLin0], by omega, by simp only [hlP]; omega⟩
    · exact ⟨qFold + q + t, Main.addr_ofK _ _, (qFold + q, dW), by simp [hLin0], by omega,
        by simp only [hlD]; omega⟩
    · exact ⟨qFold + q + cols + t, Main.addr_ofK _ _, (qFold + q + cols, hsW), by simp [hLin0], by omega,
        by simp only [hlH]; omega⟩
  have hfreg : FoldReg (ofK (addressOfIndex 0)) q (RegionL Lin0) := fun t ht ↦
    ⟨0 + (qFold + t), Main.addr_ofK _ _, (0, posW), by simp [hLin0], by omega, by simp only [hlP]; omega⟩
  have hmem : ∀ rd, LowDef κ rd → MemL rd Lin0 →
      (∀ i < q, LoadHolds rd (ofK (addressOfIndex 0)) i ((fun _ ↦ (0 : E)) i)) ∧
      (∀ i < q, LoadHolds rd (ofK (addressOfIndex 0)) (qFold + i)
        ((fun _ ↦ (0 : E)) ((fun _ ↦ (0 : E)) i))) ∧
      (∀ s < cols, LoadHolds rd (ofK (addressOfIndex (qFold + q))) s ((fun _ ↦ (0 : E)) s)) ∧
      ∀ c < nhs, LoadHolds rd (ofK (addressOfIndex (qFold + q + cols))) c (hsW.getD c 0) := by
    intro rd _ hm
    have h0 := hm (0, posW) (by simp [hLin0])
    have h1 := hm (qFold + q, dW) (by simp [hLin0])
    have h2 := hm (qFold + q + cols, hsW) (by simp [hLin0])
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun s hs ↦ ?_, fun c hc ↦ ?_⟩
    · have := h0 i (by rw [hlP]; omega); simpa [hposW] using this
    · have := h0 (qFold + i) (by rw [hlP]; omega); simpa [hposW] using this
    · have := h1 s (by rw [hlD]; exact hs); simpa [hdW] using this
    · have := h2 c (by rw [hlH]; exact hc)
      rwa [List.getD_eq_getElem _ _ (by rw [hlH]; exact hc)]
  obtain ⟨m, hm⟩ := lr_key hlr hl1 hl2 hF hqb hq fs cert κ (D := fun _ ↦ 0) (p := fun _ ↦ 0)
    (fo := fun _ ↦ 0) hlH hreg hfreg hmem fp0
  have hlt : fp0 + (fs name + (resSizes q).sum) < 2 ^ 64 - 1 := by
    have := hfs name
    have := resSizes_sum_le q
    have : qFold ≤ 2 ^ 20 := by decide
    omega
  obtain ⟨rd, hlow, hmm⟩ := fresh_pair κ (resLb_disj fs name _ (0, 0) _ q fp0)
    (resLb_within fs name _ (0, 0) _ q fp0) hLD hLW hlt
  have := relAtIn_leOn (hm rd hlow hmm) hT (by simp [gen_pow_eq_ofK])
  omega

/-- **`level_residual` within every words bound of its trees**, frames below `2^32`. -/
theorem level_residual_completeAtB (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ)
    (hfs : ∀ f, fs f < 2 ^ 32) :
    ∀ e ∈ lrTable, ∀ q, resBatch ≤ q → q ≤ 2 ^ 20 → ∀ B,
      TotalLeOn coreProgram fs e.1 (fun a ↦ a.getD 4 0 = ofK (addressOfIndex (q / resBatch)) ∧
        a.getD 5 0 = ofK (addressOfIndex (q % resBatch))) (fun _ ↦ B) →
      Arm.LrAtOq fs cert κ e.1 e.2.1 e.2.2.1 e.2.2.2.1 q (some B) := by
  intro e he q hqb hq20 B hT
  obtain ⟨hlr, hl1, hl2⟩ := lrTable_ok e he
  have hF := lrTable_facts e he
  intro Lin P BD HS M D p fo hsv hlen hreg hfreg hmem fp
  have hq : q < ordG := lt_of_le_of_lt hq20 (by decide)
  have hsz := lr_size_le hlr hl1 hl2 hF hqb hq20 fs cert κ hfs hT
  classical
  obtain ⟨m, hm⟩ := lr_key hlr hl1 hl2 hF hqb hq fs cert κ hlen hreg hfreg hmem fp
  have hW := resLb_within fs e.1 (lrF e.2.1 e.2.2.1 e.2.2.2.1 D hsv fo M) (0, 0) p q fp
  have hD := resLb_disj fs e.1 (lrF e.2.1 e.2.2.1 e.2.2.2.1 D hsv fo M) (0, 0) p q fp
  by_cases hex : ∃ rd, LowDef κ rd ∧ MemL rd (resLb fs e.1 (lrF e.2.1 e.2.2.1 e.2.2.2.1 D hsv fo M) (0, 0) p q fp ++ Lin)
  · obtain ⟨rd0, hl0, hm0⟩ := hex
    refine ⟨fs e.1 + (resSizes q).sum + m, resLb fs e.1 (lrF e.2.1 e.2.2.1 e.2.2.2.1 D hsv fo M) (0, 0) p q fp,
      _, [], ⟨rfl, rfl⟩, by simpa using hW.mono le_rfl (by omega), by simpa using hD,
      fun B' hB' ↦ by cases hB'; exact relAtIn_leOn (hm rd0 hl0 hm0) hT (by simp [gen_pow_eq_ofK]),
      fun rd hl hL ↦ relAtIn_dmono (hm rd hl (by simpa using hL)) (fun i hi ↦ ?_)⟩
    obtain ⟨x, hx, _⟩ := hi; simp at hx
  · refine ⟨fs e.1 + (resSizes q).sum, resLb fs e.1 (lrF e.2.1 e.2.2.1 e.2.2.2.1 D hsv fo M) (0, 0) p q fp,
      _, [], ⟨rfl, rfl⟩, by simpa using hW, by simpa using hD,
      fun B' hB' ↦ by cases hB'; exact hsz,
      fun rd hl hL ↦ absurd ⟨rd, hl, by simpa using hL⟩ hex⟩

end
end LeanVM.Guest.Functions
/-!
# `level_residual_slow`, placed and bounded

`lsKey` places the helper at every flag `z ∈ {0, 1}`. Within a words bound `B` of its trees on the arguments of
its query count: on an instance some memory holds, the placed tree's words are at most `B` (`relAtIn_leOn`); on
any other the relation is vacuous and the words are the frames and the buffer, at most `B` by a fresh instance at
the flag `1` (`ls_size_le`).
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open LeanVM.Guest.Functions.Whir
open Common.Parameters
open LeanVM.Protocol.Verifier hiding Layout

@[expose] public section

/-- The arguments a words bound of `level_residual_slow`'s trees covers at `Q` queries. -/
abbrev LsArgs (Q : ℕ) (a : List E) : Prop :=
  a.getD 5 0 = ofK (addressOfIndex (Q / resBatch)) ∧ a.getD 6 0 = ofK (addressOfIndex (Q % resBatch))

/-- **A words bound of `level_residual_slow`'s trees is at least its frames and its sum's buffer**, frames below
`2^32`. -/
theorem ls_size_le {e : FnId × ℕ × ℕ × ℕ × FnId × FnId × FnId × FnId} (he : e ∈ lrsTable)
    (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (hfs : ∀ f, fs f < 2 ^ 32) {Q : ℕ} (hQ8 : resBatch ≤ Q)
    (hQ20 : Q ≤ 2 ^ 20) {B : ℕ} (hT : TotalLeOn coreProgram fs e.1 (LsArgs Q) (fun _ ↦ B)) :
    lsN fs e.1 e.2.2.2.2.1 Q 1 ≤ B := by
  have hsm := lrsTable_small e he
  have hQo : Q < ordG := lt_of_le_of_lt hQ20 (by decide)
  set pre := e.2.1 with hpre
  set yr := e.2.2.1 with hyr
  set posW : List E := List.replicate Q 0 with hposW
  set fW : List E := List.replicate pre 0 with hfW
  set tW : List E := List.replicate yr 0 with htW
  set Lin0 : Layout := [(0, posW), (Q, fW), (Q + pre, tW)] with hLin0
  set fp0 := Q + pre + yr with hfp0
  have hlP : posW.length = Q := by simp [hposW]
  have hlF : fW.length = pre := by simp [hfW]
  have hlT : tW.length = yr := by simp [htW]
  have hLW : Within Lin0 0 fp0 := by
    intro q hq
    simp only [hLin0, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · simp only [hlP]; omega
    · simp only [hlF]; omega
    · simp only [hlT]; omega
  have hLD : DisjL Lin0 := by
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons
      (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · left; simp only [hlP]; omega
      · left; simp only [hlP]; omega
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      left; simp only [hlF]; omega
  have hreg : RegPtrs [(0, Q), (1, pre), (2, yr)]
      [ofK (addressOfIndex 0), ofK (addressOfIndex Q), ofK (addressOfIndex (Q + pre)), 0, 1,
        gen ^ (Q / resBatch), gen ^ (Q % resBatch)]
      (RegionL Lin0) := by
    intro q hq t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨0 + t, Main.addr_ofK _ _, (0, posW), by simp [hLin0], by omega, by simp only [hlP]; omega⟩
    · exact ⟨Q + t, Main.addr_ofK _ _, (Q, fW), by simp [hLin0], by omega, by simp only [hlF]; omega⟩
    · exact ⟨Q + pre + t, Main.addr_ofK _ _, (Q + pre, tW), by simp [hLin0], by omega,
        by simp only [hlT]; omega⟩
  have hmem : ∀ rd, LowDef κ rd → MemL rd Lin0 →
      (∀ k < Q, LoadHolds rd (ofK (addressOfIndex 0)) k ((fun _ ↦ (0 : E)) k)) ∧
      (∀ t < pre, LoadHolds rd (ofK (addressOfIndex Q)) t ((fun _ ↦ (0 : E)) t)) ∧
      ∀ j < yr, LoadHolds rd (ofK (addressOfIndex (Q + pre))) j ((fun _ ↦ (0 : E)) (pre + j)) := by
    intro rd _ hm
    have h0 := hm (0, posW) (by simp [hLin0])
    have h1 := hm (Q, fW) (by simp [hLin0])
    have h2 := hm (Q + pre, tW) (by simp [hLin0])
    refine ⟨fun i hi ↦ ?_, fun s hs ↦ ?_, fun c hc ↦ ?_⟩
    · have := h0 i (by rw [hlP]; exact hi); simpa [hposW] using this
    · have := h1 s (by rw [hlF]; exact hs); simpa [hfW] using this
    · have := h2 c (by rw [hlT]; exact hc); simpa [htW] using this
  obtain ⟨m, hm⟩ := lsKey (p := fun _ ↦ 0) (cs := fun _ ↦ 0) he fs cert κ hQ8 hQo (Or.inr rfl) hreg hmem fp0
  have hN : lsN fs e.1 e.2.2.2.2.1 Q 1 = fs e.1 + (fs e.2.2.2.2.1 + (resSizes Q).sum) := by
    rw [lsN, ite_eq_right one_ne_zero]
  have hlt : fp0 + lsN fs e.1 e.2.2.2.2.1 Q 1 < 2 ^ 64 - 1 := by
    have := hfs e.1
    have := hfs e.2.2.2.2.1
    have := resSizes_sum_le Q
    rw [hN]; omega
  obtain ⟨rd, hlow, hmm⟩ := fresh_pair κ
    (lsLb_disj fs e.1 e.2.2.2.2.1 (lrsStep (rqsW (pre + yr) e.2.2.2.1 fun _ ↦ 0) 0) 0 (fun _ ↦ 0) Q 1 fp0)
    (lsLb_within fs e.1 e.2.2.2.2.1 (lrsStep (rqsW (pre + yr) e.2.2.2.1 fun _ ↦ 0) 0) 0 (fun _ ↦ 0) Q 1 fp0)
    hLD hLW hlt
  exact (Nat.le_add_right _ m).trans (relAtIn_leOn (hm rd hlow hmm) hT (by simp [LsArgs, gen_pow_eq_ofK]))

theorem lsN_le (fs : FnId → ℕ) (name sum : FnId) (Q : ℕ) (z : E) :
    lsN fs name sum Q z ≤ lsN fs name sum Q 1 := by
  rw [lsN, lsN, ite_eq_right one_ne_zero]
  split <;> omega

/-- **`level_residual_slow` at an entry of `lrsTable` and `Q` queries is `LsAtO`**, at every optional bound of its
trees on the arguments of that count, frames below `2^32` when bounded. -/
theorem lsAtO_of {e : FnId × ℕ × ℕ × ℕ × FnId × FnId × FnId × FnId} (he : e ∈ lrsTable)
    (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) {Q : ℕ} (hQ8 : resBatch ≤ Q) (hQ20 : Q ≤ 2 ^ 20)
    (Bd : Option ℕ) (hBd : ∀ B ∈ Bd, (∀ f, fs f < 2 ^ 32) ∧ TotalLeOn coreProgram fs e.1 (LsArgs Q) (fun _ ↦ B)) :
    LsAtO fs cert κ e.1 Q e.2.1 e.2.2.1 e.2.2.2.1 Bd := by
  intro Lin P F T lam z p cs hz hreg hmem fp
  classical
  obtain ⟨m, hm⟩ := lsKey he fs cert κ hQ8 (lt_of_le_of_lt hQ20 (by decide)) hz hreg hmem fp
  set Lb := lsLb fs e.1 e.2.2.2.2.1 (lrsStep (rqsW (e.2.1 + e.2.2.1) e.2.2.2.1 cs) lam) lam p Q z fp with hLb
  set N := lsN fs e.1 e.2.2.2.2.1 Q z with hN
  have hW : Within Lb fp N :=
    lsLb_within fs e.1 e.2.2.2.2.1 (lrsStep (rqsW (e.2.1 + e.2.2.1) e.2.2.2.1 cs) lam) lam p Q z fp
  have hD : DisjL Lb :=
    lsLb_disj fs e.1 e.2.2.2.2.1 (lrsStep (rqsW (e.2.1 + e.2.2.1) e.2.2.2.1 cs) lam) lam p Q z fp
  have hA : LsArgs Q [P, F, T, lam, z, gen ^ (Q / resBatch), gen ^ (Q % resBatch)] := by
    simp [LsArgs, gen_pow_eq_ofK]
  by_cases hex : ∃ rd, LowDef κ rd ∧ MemL rd (Lb ++ Lin)
  · obtain ⟨rd0, hl0, hm0⟩ := hex
    refine ⟨N + m, Lb, _, [], ⟨rfl, rfl⟩, by simpa using hW.mono le_rfl (by omega), by simpa using hD,
      fun B hB ↦ relAtIn_leOn (hm rd0 hl0 hm0) (hBd B hB).2 hA,
      fun rd hl hL ↦ relAtIn_dmono (hm rd hl (by simpa using hL)) (fun i hi ↦ ?_)⟩
    obtain ⟨x, hx, _⟩ := hi; simp at hx
  · refine ⟨N, Lb, _, [], ⟨rfl, rfl⟩, by simpa using hW, by simpa using hD, fun B hB ↦ ?_,
      fun rd hl hL ↦ absurd ⟨rd, hl, by simpa using hL⟩ hex⟩
    obtain ⟨hfs, hT⟩ := hBd B hB
    exact (lsN_le fs _ _ _ z).trans (ls_size_le he fs cert κ hfs hQ8 hQ20 hT)

/-- **`level_residual_slow` is complete placed at every specialization**, at no bound and, frames below `2^32`,
within every bound of its trees on the arguments of its query count. -/
theorem level_residual_slow_completeAt : level_residual_slow_completeAt_Spec :=
  fun fs cert κ _ _ _ _ he _ hQ8 hQ20 Bd hBd ↦ lsAtO_of he fs cert κ hQ8 hQ20 Bd hBd

end
end LeanVM.Guest.Functions
/-!
# `open_stacked`'s helpers, bounded

`helperBounds`: frames below `2^32`, a loop's last call within its frame, the helpers within the words bounds of
their trees (`Arm.HelperBounds`).
-/

namespace LeanVM.Guest.Functions

open LeanVM.Guest.Core

@[expose] public section

/-- **The helpers within the words bounds of their trees**, frames below `2^32`, a loop's last call within its
frame. -/
theorem helperBounds (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (hrf : Lift.RunsFit fs cert)
    (hcons : RunsConsec cert) (hinj : RunsInj cert) (hκ : 11 ≤ κ) (hfs : ∀ f, fs f < 2 ^ 32)
    (htl : ∀ f, fs (Memory.tailKey f) ≤ fs f) : Arm.HelperBounds fs cert κ :=
  ⟨level_positions_completeAtBE fs cert κ hrf hcons (by omega) hfs,
    level_queries_completeAtBP fs cert hκ hrf hinj htl, level_residual_completeAtB fs cert κ hfs⟩

end
end LeanVM.Guest.Functions
