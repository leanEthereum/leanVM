/-
  LeanVM.Guest.B1.Place.ArmKids

  `open_stacked`'s callees at the merged template placed, from the helpers' placed statements:
  per level `level_positions` and `level_queries`, after the levels `level_residual`, the named
  callees everywhere.
-/

module

public import LeanVM.Guest.B1.Place.ArmLay
public import LeanVM.Guest.B1.Place.LqAtOP
public import LeanVM.Guest.B1.Common.KSpecLocal
public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs
import LeanVM.Guest.B1.Place.LqProof
public import LeanVM.Guest.B1.Place.Lq
public import LeanVM.Guest.B1.Place.Lr
public import LeanVM.Guest.B1.Place.ArmXT
public import LeanVM.Guest.B1.Place.LpAtE
public import LeanVM.Guest.B1.Place.LpAtK
import LeanVM.Guest.B1.Place.LpProof
import LeanVM.Guest.B1.Whir.CParting
public import LeanVM.Guest.Hints
public import LeanVM.Guest.B1.Place.ArmSlow
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Place.ArmDataBody0
import LeanVM.Guest.B1.Place.ArmDataBody1
import LeanVM.Guest.B1.Place.ArmDataBody2
import LeanVM.Guest.B1.Place.ArmDataBody3
import LeanVM.Guest.B1.Place.ArmDataLv0
import LeanVM.Guest.B1.Place.ArmDataLv1
public import LeanVM.Guest.B1.Place.HelperAt
public import LeanVM.Guest.B1.Bits.QueryWindowsAt
public import LeanVM.Guest.B1.Whir.SlowSpec
public import LeanVM.Guest.B1.Whir.Config
public import LeanVM.Guest.B1.Whir.HelperTables
public import LeanVM.Guest.Lift.RegD
public import LeanVM.Guest.B1.Place.OsKidsB
public import LeanVM.Guest.B1.Place.ArmDataDefs
public import LeanVM.Guest.B1.Place.ArmNamed
import Mathlib.Data.List.GetD

/-!
# `level_residual_slow`, placed

`level_residual_slow__L{pre}_L{yr}_L{vo}(positions, fold_cs, tail_cs, λ, z, g^(Q / resBatch), g^(Q % resBatch))`
returns `0` at `z = 0` and, at `z = 1`, the unfactored sum over its `Q` positions (`slowVal`).

**The statement** (`LsAtO`): on every memory holding the caller's words `Lin` (the positions `p k`,
`k < Q`, at `positions`, the challenges `cs t` at `fold_cs` for `t < pre` and at `tail_cs` for the
`yr` after, all where `RegPtrs` says), at a flag `z ∈ {0, 1}`, the helper relates its arguments to
`slowVal`, within the optional bound. `level_residual_slow_completeAt_Spec`: every entry of `lrsTable`
at every query count `resBatch ≤ Q ≤ 2^20`, at no bound and, frames below `2^32`, within every bound of
its trees on the arguments of that count.
-/

/-!
# The levels' callees in sequence, with tree predicates

* `kidsFromIn_toT`: callees `KidsFromIn` are `KidsFromInT` of predicates every tree satisfies;
* `kidsFromInT_append`: `kidsFromIn_append` with the predicates appended;
* `os_kids_blockBT`: `os_kids_blockB` by trees of `T rd` (`CompleteAtDTBR`);
* `OsCompleteAtPBT`, `os_kidsFromIn_onePBT`: `OsCompleteAtPB`, `os_kidsFromIn_onePB` by a tree of `T rd`;
* `OsLvKOkBT`, `lvTs`, `os_levels_kidsBT`: `OsLvKOkB`, `os_levels_kidsB` with level `l`'s calls before its positions by
  trees of `TA l rd`, its positions' by one of `TS rd`, its calls after them by trees of `TB l rd`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **Callees `KidsFromIn` by trees of predicates every tree satisfies.** -/
theorem kidsFromIn_toT {rd : Reader} {σ : Val} {R : ℕ → Prop} : ∀ {cs : List Call} {Dacc : ℕ → Prop} {b n : ℕ}
    {D : ℕ → Prop} (Ts : List (Tree → Prop)), (∀ T ∈ Ts, ∀ t, T t) →
    KidsFromIn coreProgram fs cert rd σ R Dacc cs b n D → KidsFromInT coreProgram fs cert rd σ R Dacc cs Ts b n D
  | [], _, _, _, _, _, _, h => h
  | c :: _, _, _, _, _, Ts, hT, ⟨m, n', Rk, Dk, hn, hR, hc, hk⟩ => by
    refine ⟨m, n', Rk, Dk, hn, hR, ?_, kidsFromIn_toT Ts.tail (fun T hm ↦ hT T (List.mem_of_mem_tail hm)) hk⟩
    by_cases ht : c.taken = true
    · simp only [ht, ↓reduceIte] at hc ⊢
      obtain ⟨t, h⟩ := hc
      refine ⟨t, h, ?_⟩
      cases Ts with
      | nil => trivial
      | cons T _ => exact hT T List.mem_cons_self t
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hc ⊢
      exact hc

/-- **`kidsFromIn_append` with tree predicates.** -/
theorem kidsFromInT_append {rd : Reader} {σ : Val} {R : ℕ → Prop} :
    ∀ (cs1 cs2 : List Call) (Ts1 Ts2 : List (Tree → Prop)) (Dacc : ℕ → Prop) (b n1 n2 : ℕ) (D1 D : ℕ → Prop),
      Ts1.length = cs1.length →
      KidsFromInT coreProgram fs cert rd σ R Dacc cs1 Ts1 b n1 D1 →
      (∀ Dacc' : ℕ → Prop, (∀ i, D1 i → Dacc' i) →
        KidsFromInT coreProgram fs cert rd σ R Dacc' cs2 Ts2 (b + n1) n2 D) →
      KidsFromInT coreProgram fs cert rd σ R Dacc (cs1 ++ cs2) (Ts1 ++ Ts2) b (n1 + n2) D
  | [], cs2, [], Ts2, Dacc, b, n1, n2, D1, D, _, ⟨hn, hD⟩, h2 => by
    subst hn; simpa using h2 Dacc hD
  | _ :: cs1, cs2, T :: Ts1, Ts2, Dacc, b, n1, n2, D1, D, hl, ⟨m, n', Rk, Dk, hn, hR, hc, hk⟩, h2 =>
    ⟨m, n' + n2, Rk, Dk, by omega, hR, hc,
      kidsFromInT_append cs1 cs2 Ts1 Ts2 _ (b + m) n' n2 D1 D (by simpa using hl) hk fun Dacc' h => by
        rw [show b + m + n' = b + n1 by omega]; exact h2 Dacc' h⟩
  | [], _, _ :: _, _, _, _, _, _, _, _, hl, _, _ | _ :: _, _, [], _, _, _, _, _, _, _, hl, _, _ => by
    simp at hl

theorem os_kidsBoundL_le (σ : Val) (Lk : Layout) (Bk : FnId → ℕ) : ∀ cs : List Call,
    kidsBoundL fs (osKidsOf σ Lk cs) (cs.map fun c => Bk c.f) ≤ (cs.map fun c => max (fs (tailKey c.f)) (Bk c.f)).sum
  | [] => by simp [kidsBoundL, osKidsOf]
  | c :: cs => by
    have ih := os_kidsBoundL_le σ Lk Bk cs
    simp only [kidsBoundL, osKidsOf, List.map_cons, List.sum_cons, List.headD_cons, List.tail_cons] at ih ⊢
    refine Nat.add_le_add ?_ ih
    split
    · exact le_max_right _ _
    · exact le_max_left _ _

theorem os_kidsDTBR (κ : ℕ) (Lk : Layout) (σ : Val) (Bk : FnId → ℕ) (T : Reader → Tree → Prop) :
    ∀ cs : List Call, (∀ c ∈ cs, c.taken = true →
      CompleteAtDTBR fs cert κ c.f Lk (c.args.map σ) (Returns (c.rets.map σ)) T (Bk c.f)) →
    KidsDTBR fs cert κ (osKidsOf σ Lk cs) (fun rd => cs.map fun _ => T rd) (cs.map fun c => Bk c.f)
  | [], _ => trivial
  | c :: cs, h => ⟨fun ht => h c List.mem_cons_self ht,
      os_kidsDTBR κ Lk σ Bk T cs fun c' hc' ht => h c' (List.mem_cons_of_mem _ hc') ht⟩

/-- **Calls on fixed words within their bounds by trees of `T rd`**, placed from `b`. -/
theorem os_kids_blockBT (κ : ℕ) (Lk : Layout) (σ : Val) (cs : List Call) (Bk : FnId → ℕ)
    (T : Reader → Tree → Prop)
    (hc : ∀ c ∈ cs, c.taken = true →
      CompleteAtDTBR fs cert κ c.f Lk (c.args.map σ) (Returns (c.rets.map σ)) T (Bk c.f))
    (b : ℕ) :
    ∃ (N : ℕ) (L : Layout), Within L b N ∧ DisjL L ∧ N ≤ (cs.map fun c => max (fs (tailKey c.f)) (Bk c.f)).sum ∧
      ∀ (rd : Reader) (R Dacc : ℕ → Prop), LowDef κ rd →
      MemL rd L → MemL rd Lk → (∀ i, RegionL Lk i → R i ∨ Dacc i) →
      KidsFromInT coreProgram fs cert rd σ R Dacc cs (cs.map fun _ => T rd) b N (fun _ => False) := by
  obtain ⟨N, L, outs, hN, ho, hW, hD, -, hK⟩ := kidsFromInT_of_kidsDTBR (fs := fs) (cert := cert) κ
    (osKidsOf σ Lk cs) _ _ (os_kidsDTBR κ Lk σ Bk T cs hc) b
  refine ⟨N, L, hW, hD, le_trans hN (os_kidsBoundL_le σ Lk Bk cs), fun rd R Dacc hlow hL hLk hR =>
    kidsFromInT_dend _ _ _ _ _ (fun _ h => h.elim)
      (hK rd σ cs R Dacc (os_callsMatch_map σ Lk cs outs ho) hlow hL ?_ ?_)⟩
  · intro q hq
    obtain ⟨k, hk, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hk
    exact hLk q hq
  · refine regionsOk_of fun k hk _ i hi => ?_
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hk
    exact hR i hi

/-- **`OsCompleteAtPB` by a tree satisfying a predicate of the memory.** -/
def OsCompleteAtPBT (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (f : FnId) (Lin : ℕ → Layout)
    (args rets : List E) (Lout : ℕ → Layout) (T : Reader → Tree → Prop) (B : ℕ) : Prop :=
  ∀ fp, ∃ (n : ℕ) (Lown : Layout), Within (Lout fp ++ Lown) fp n ∧ DisjL (Lout fp ++ Lown) ∧ n ≤ B ∧
    ∀ rd, LowDef κ rd → MemL rd (Lout fp ++ Lown ++ Lin fp) →
      RelAtInT coreProgram fs cert rd (RegionL (Lin fp)) (RegionL (Lout fp)) fp n f args rets (T rd)

theorem OsCompleteAtPBT.mono {κ : ℕ} {f : FnId} {Lin : ℕ → Layout} {args rets : List E}
    {Lout : ℕ → Layout} {T T' : Reader → Tree → Prop} {B B' : ℕ}
    (h : OsCompleteAtPBT fs cert κ f Lin args rets Lout T B) (hB : B ≤ B') (hT : ∀ rd t, T rd t → T' rd t) :
    OsCompleteAtPBT fs cert κ f Lin args rets Lout T' B' := fun fp =>
  let ⟨n, Lown, hW, hD, hn, hr⟩ := h fp
  ⟨n, Lown, hW, hD, le_trans hn hB, fun rd hl hm =>
    let ⟨t, ht, hTt⟩ := hr rd hl hm
    ⟨t, ht, hT rd t hTt⟩⟩

/-- **One such callee within `B` by a tree of `T rd`**, placed at `b`, claiming its buffers. -/
theorem os_kidsFromIn_onePBT {κ : ℕ} {f : FnId} {Lin : ℕ → Layout} {args rets : List E}
    {Lout : ℕ → Layout} {T : Reader → Tree → Prop} {B : ℕ}
    (h : OsCompleteAtPBT fs cert κ f Lin args rets Lout T B) (σ : Val) (c : Call) (hf : c.f = f)
    (ht : c.taken = true) (ha : c.args.map σ = args) (hr : c.rets.map σ = rets) (b : ℕ) :
    ∃ (n : ℕ) (Lown : Layout), Within (Lout b ++ Lown) b n ∧ DisjL (Lout b ++ Lown) ∧ n ≤ B ∧
      ∀ (rd : Reader) (R Dacc : ℕ → Prop), LowDef κ rd → MemL rd (Lout b ++ Lown) → MemL rd (Lin b) →
        (∀ i, RegionL (Lin b) i → R i ∨ Dacc i) →
        KidsFromInT coreProgram fs cert rd σ R Dacc [c] [T rd] b n (RegionL (Lout b)) := by
  obtain ⟨n, Lown, hW, hD, hn, hrel⟩ := h b
  refine ⟨n, Lown, hW, hD, hn, fun rd R Dacc hlow hL hLin hR =>
    ⟨n, 0, RegionL (Lin b), RegionL (Lout b), by omega, hR, ?_, ⟨rfl, fun i hi => Or.inr ⟨ht, hi⟩⟩⟩⟩
  simp only [ht, ↓reduceIte, List.headD_cons]
  rw [hf, ha, hr]
  exact hrel rd hlow (Main.memL_append.mpr ⟨hL, hLin⟩)

/-- `OsLvKOkB` with the calls before the positions by trees of `TA rd`, the positions' by one of `TS rd`, the calls
after them by trees of `TB rd`. -/
structure OsLvKOkBT (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (σ : Val) (Lk : Layout)
    (W S : ℕ → Layout) (Bk : FnId → ℕ) (TA TS TB : Reader → Tree → Prop) (k : OsLvK) : Prop where
  A : ∀ c ∈ k.A, c.taken = true →
    CompleteAtDTBR fs cert κ c.f Lk (c.args.map σ) (Returns (c.rets.map σ)) TA (Bk c.f)
  taken : k.sq.taken = true
  sq : OsCompleteAtPBT fs cert κ k.sq.f (fun p => Lk ++ W p) (k.sq.args.map σ) (k.sq.rets.map σ) S TS
    (Bk k.sq.f)
  B : ∀ p, ∀ c ∈ k.B, c.taken = true →
    CompleteAtDTBR fs cert κ c.f (Lk ++ W p ++ S p) (c.args.map σ) (Returns (c.rets.map σ)) TB (Bk c.f)

/-- The levels' calls' predicates: level `l`'s calls before its positions `TA l rd`, its positions' `TS l rd`, its
calls after them `TB l rd`. -/
def lvTs (TA TS TB : ℕ → Reader → Tree → Prop) (rd : Reader) : ℕ → List OsLvK → List (Tree → Prop)
  | _, [] => []
  | l, k :: ks => (k.A.map fun _ => TA l rd) ++ (TS l rd :: k.B.map fun _ => TB l rd) ++ lvTs TA TS TB rd (l + 1) ks

/-- **`os_levels_kidsB` with level `l`'s calls by trees of `lvTs TA TS TB`.** -/
theorem os_levels_kidsBT (κ : ℕ) (σ : Val) (Lk : Layout) (W S : ℕ → ℕ → Layout) (Bk : FnId → ℕ)
    (TA TS TB : ℕ → Reader → Tree → Prop) :
    ∀ (ks : List OsLvK) (l0 : ℕ),
      (∀ i (h : i < ks.length), OsLvKOkBT fs cert κ σ Lk (W (l0 + i)) (S (l0 + i)) Bk (TA (l0 + i)) (TS (l0 + i))
        (TB (l0 + i)) ks[i]) →
      ∀ b, ∃ (N : ℕ) (L : Layout) (ps : List ℕ), ps.length = ks.length ∧ Within L b N ∧ DisjL L ∧
        N ≤ ((ks.flatMap OsLvK.calls).map fun c => max (fs (tailKey c.f)) (Bk c.f)).sum ∧
        ∀ (rd : Reader) (R Dacc : ℕ → Prop), LowDef κ rd → MemL rd L → MemL rd Lk →
          (∀ i (h : i < ps.length), MemL rd (W (l0 + i) ps[i])) → (∀ i, RegionL Lk i → R i) →
          (∀ l, l0 ≤ l → l < l0 + ks.length → ∀ p i, RegionL (W l p) i → R i) →
          KidsFromInT coreProgram fs cert rd σ R Dacc (ks.flatMap OsLvK.calls) (lvTs TA TS TB rd l0 ks) b N
            (fun _ => False)
  | [], _, _, b => ⟨0, [], [], rfl, fun _ h => by simp at h, disj_nil, Nat.zero_le _, fun _ _ _ _ _ _ _ _ _ =>
      ⟨rfl, fun _ h => h.elim⟩⟩
  | k :: ks, l0, hok, b => by
    have h0 := hok 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    obtain ⟨NA, LA, hWA, hDA, hNA, hKA⟩ := os_kids_blockBT (fs := fs) (cert := cert) κ Lk σ k.A Bk (TA l0) h0.A b
    obtain ⟨nS, LS, hWS, hDS, hNS, hKS⟩ := os_kidsFromIn_onePBT h0.sq σ k.sq rfl h0.taken rfl rfl (b + NA)
    obtain ⟨NB, LB, hWB, hDB, hNB, hKB⟩ := os_kids_blockBT (fs := fs) (cert := cert) κ
      (Lk ++ W l0 (b + NA) ++ S l0 (b + NA)) σ k.B Bk (TB l0) (h0.B (b + NA)) (b + NA + nS)
    obtain ⟨Nr, Lr, ps, hps, hWr, hDr, hNr, hKr⟩ := os_levels_kidsBT κ σ Lk W S Bk TA TS TB ks (l0 + 1) (fun i hi => by
      have := hok (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ, show l0 + (i + 1) = l0 + 1 + i by omega] at this
      exact this) (b + NA + nS + NB)
    have hW3 : Within (LB ++ Lr) (b + NA + nS) (NB + Nr) := by
      rw [within_append]; exact ⟨hWB.mono le_rfl (by omega), hWr.mono (by omega) (by omega)⟩
    have hW2 : Within ((S l0 (b + NA) ++ LS) ++ (LB ++ Lr)) (b + NA) (nS + (NB + Nr)) := by
      rw [within_append]; exact ⟨hWS.mono le_rfl (by omega), hW3.mono (by omega) (by omega)⟩
    refine ⟨NA + (nS + (NB + Nr)), LA ++ ((S l0 (b + NA) ++ LS) ++ (LB ++ Lr)), (b + NA) :: ps,
      by simp [hps], ?_, disj_append hDA (disj_append hDS (disj_append hDB hDr hWB hWr le_rfl) hWS hW3 le_rfl) hWA
        hW2 le_rfl, ?_, ?_⟩
    · rw [within_append]
      exact ⟨hWA.mono le_rfl (by omega), hW2.mono (by omega) (by omega)⟩
    · have := le_max_right (fs k.sq.f) (Bk k.sq.f)
      simp only [List.flatMap_cons, OsLvK.calls, List.map_append, List.map_cons, List.sum_append,
        List.sum_cons]
      omega
    · intro rd R Dacc hlow hL hLk hWm hR hRW
      obtain ⟨hLA, hL'⟩ := Main.memL_append.mp hL
      obtain ⟨hLS, hL''⟩ := Main.memL_append.mp hL'
      obtain ⟨hLB, hLr⟩ := Main.memL_append.mp hL''
      have hW0 : MemL rd (W l0 (b + NA)) := hWm 0 (by simp)
      have hS0 : MemL rd (S l0 (b + NA)) := (Main.memL_append.mp hLS).1
      simp only [List.flatMap_cons, OsLvK.calls, lvTs, List.append_assoc, List.cons_append]
      refine kidsFromInT_append _ _ _ _ _ _ _ _ _ _ (by simp)
        (hKA rd R Dacc hlow hLA hLk fun i hi => Or.inl (hR i hi)) ?_
      intro D1 _
      rw [show k.sq :: (k.B ++ ks.flatMap OsLvK.calls) = [k.sq] ++ (k.B ++ ks.flatMap OsLvK.calls) from rfl,
        show TS l0 rd :: ((k.B.map fun _ => TB l0 rd) ++ lvTs TA TS TB rd (l0 + 1) ks) =
          [TS l0 rd] ++ ((k.B.map fun _ => TB l0 rd) ++ lvTs TA TS TB rd (l0 + 1) ks) from rfl]
      refine kidsFromInT_append _ _ _ _ _ _ _ _ _ _ rfl
        (hKS rd R D1 hlow hLS (Main.memL_append.mpr ⟨hLk, hW0⟩) fun i hi => ?_) ?_
      · rcases os_regionL_append hi with hi | hi
        · exact Or.inl (hR i hi)
        · exact Or.inl (hRW l0 le_rfl (by simp) _ i hi)
      intro D2 hD2
      refine kidsFromInT_append _ _ _ _ _ _ _ _ _ _ (by simp) (hKB rd R D2 hlow hLB
        (Main.memL_append.mpr ⟨Main.memL_append.mpr ⟨hLk, hW0⟩, hS0⟩) fun i hi => ?_) ?_
      · rcases os_regionL_append hi with hi | hi
        · rcases os_regionL_append hi with hi | hi
          · exact Or.inl (hR i hi)
          · exact Or.inl (hRW l0 le_rfl (by simp) _ i hi)
        · exact Or.inr (hD2 i hi)
      intro D3 _
      exact hKr rd R D3 hlow hLr hLk (fun i hi => by
        have := hWm (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ, show l0 + (i + 1) = l0 + 1 + i by omega] at this
        exact this) hR (fun l h1 h2 => hRW l (by omega) (by simp; omega))

end
end LeanVM.Guest.B1

/-!
# The levels' callees at an optional bound, with tree predicates

* `bdT Bd T rd`: `T rd` within every bound of `Bd` (no constraint without one); `lvTB Bd TB l` so for level `l`;
* `OsLvKOkOT`: `OsLvKOkO`, and within each bound `Bk` the calls before the positions by trees of `TA rd`, the
  positions' by one of `TS rd`, the calls after them by trees of `TB rd` (`OsLvKOkBT`);
* `os_levels_kidsOT`: `os_levels_kidsO` by trees of `lvTs (lvTB Bd TA) (bdT Bd TS) (lvTB Bd TB)`;
* `os_kids_blockOT`: `os_kids_blockO` by trees of `bdT Bd T`; `os_kids_blockOTI`: call `j` by trees of
  `bdT Bd (T (j0 + j))`.
-/

/-!
# Callees in sequence at an optional bound

`Bd : Option (FnId → ℕ)`: no bound, or each callee `f` within `Bk f` words. A callee is
`CompleteAtO … (Bd.map (· f))`, `level_positions` `CompleteAtPO`.

* `os_kids_blockO`: `os_kids_block` / `os_kids_blockB`.
* `OsLvKOkO`, `os_levels_kidsO`: `os_levels_kids` / `os_levels_kidsB`; the total within the calls'
  `max (fs f) (Bk f)` when bounded.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ}

theorem CompleteAtPO.toP {f : FnId} {Lin : ℕ → Layout} {args rets : List E} {Lout : ℕ → Layout}
    (h : CompleteAtPO fs cert κ f Lin args rets Lout none) :
    OsCompleteAtP fs cert κ f Lin args rets Lout := fun fp ↦
  let ⟨n, Lown, hW, hD, _, hr⟩ := h fp
  ⟨n, Lown, hW, hD, hr⟩

theorem CompleteAtPO.toPB {f : FnId} {Lin : ℕ → Layout} {args rets : List E} {Lout : ℕ → Layout}
    {B : ℕ} (h : CompleteAtPO fs cert κ f Lin args rets Lout (some B)) :
    OsCompleteAtPB fs cert κ f Lin args rets Lout B := fun fp ↦
  let ⟨n, Lown, hW, hD, hn, hr⟩ := h fp
  ⟨n, Lown, hW, hD, hn B rfl, hr⟩

/-- **Calls complete on fixed words, within their bounds when given**, placed from `b`. -/
theorem os_kids_blockO (Lk : Layout) (σ : Val) (cs : List Call) (Bd : Option (FnId → ℕ))
    (hc : ∀ c ∈ cs, c.taken = true →
      CompleteAtO fs cert κ c.f Lk (c.args.map σ) (Returns (c.rets.map σ)) (Bd.map (· c.f)))
    (b : ℕ) :
    ∃ (N : ℕ) (L : Layout), Within L b N ∧ DisjL L ∧
      (∀ Bk ∈ Bd, N ≤ (cs.map fun c => max (fs (tailKey c.f)) (Bk c.f)).sum) ∧
      ∀ (rd : Reader) (R Dacc : ℕ → Prop), LowDef κ rd →
      MemL rd L → MemL rd Lk → (∀ i, RegionL Lk i → R i ∨ Dacc i) →
      KidsFromIn coreProgram fs cert rd σ R Dacc cs b N (fun _ => False) := by
  cases Bd with
  | none =>
    obtain ⟨N, L, hW, hD, hK⟩ := os_kids_block (fs := fs) (cert := cert) κ Lk σ cs
      (fun c hc' ht ↦ (hc c hc' ht).toD) b
    exact ⟨N, L, hW, hD, fun _ h ↦ absurd h (by simp), hK⟩
  | some Bk =>
    obtain ⟨N, L, hW, hD, hN, hK⟩ := os_kids_blockB (fs := fs) (cert := cert) κ Lk σ cs Bk
      (fun c hc' ht ↦ (hc c hc' ht).toB) b
    exact ⟨N, L, hW, hD, fun B h ↦ by simp only [Option.mem_def, Option.some.injEq] at h; subst h; exact hN, hK⟩

/-- `OsLvKOk` at an optional bound. -/
structure OsLvKOkO (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (σ : Val) (Lk : Layout)
    (W S : ℕ → Layout) (Bd : Option (FnId → ℕ)) (k : OsLvK) : Prop where
  A : ∀ c ∈ k.A, c.taken = true →
    CompleteAtO fs cert κ c.f Lk (c.args.map σ) (Returns (c.rets.map σ)) (Bd.map (· c.f))
  taken : k.sq.taken = true
  sq : CompleteAtPO fs cert κ k.sq.f (fun p => Lk ++ W p) (k.sq.args.map σ) (k.sq.rets.map σ) S
    (Bd.map (· k.sq.f))
  B : ∀ p, ∀ c ∈ k.B, c.taken = true →
    CompleteAtO fs cert κ c.f (Lk ++ W p ++ S p) (c.args.map σ) (Returns (c.rets.map σ))
      (Bd.map (· c.f))

/-- **The levels' callees in sequence at an optional bound.** -/
theorem os_levels_kidsO (σ : Val) (Lk : Layout) (W S : ℕ → ℕ → Layout) (Bd : Option (FnId → ℕ))
    (ks : List OsLvK) (l0 : ℕ)
    (hok : ∀ i (h : i < ks.length), OsLvKOkO fs cert κ σ Lk (W (l0 + i)) (S (l0 + i)) Bd ks[i])
    (b : ℕ) :
    ∃ (N : ℕ) (L : Layout) (ps : List ℕ), ps.length = ks.length ∧ Within L b N ∧ DisjL L ∧
      (∀ Bk ∈ Bd, N ≤ ((ks.flatMap OsLvK.calls).map fun c => max (fs (tailKey c.f)) (Bk c.f)).sum) ∧
      ∀ (rd : Reader) (R Dacc : ℕ → Prop), LowDef κ rd → MemL rd L → MemL rd Lk →
        (∀ i (h : i < ps.length), MemL rd (W (l0 + i) ps[i])) → (∀ i, RegionL Lk i → R i) →
        (∀ l, l0 ≤ l → l < l0 + ks.length → ∀ p i, RegionL (W l p) i → R i) →
        KidsFromIn coreProgram fs cert rd σ R Dacc (ks.flatMap OsLvK.calls) b N (fun _ => False) := by
  cases Bd with
  | none =>
    obtain ⟨N, L, ps, hps, hW, hD, hK⟩ := os_levels_kids (fs := fs) (cert := cert) κ σ Lk W S ks l0
      (fun i h ↦ let o := hok i h
        ⟨fun c hc ht ↦ (o.A c hc ht).toD, o.taken, o.sq.toP, fun p c hc ht ↦ (o.B p c hc ht).toD⟩) b
    exact ⟨N, L, ps, hps, hW, hD, fun _ h ↦ absurd h (by simp), hK⟩
  | some Bk =>
    obtain ⟨N, L, ps, hps, hW, hD, hN, hK⟩ := os_levels_kidsB (fs := fs) (cert := cert) κ σ Lk W S Bk
      ks l0 (fun i h ↦ let o := hok i h
        ⟨fun c hc ht ↦ (o.A c hc ht).toB, o.taken, o.sq.toPB, fun p c hc ht ↦ (o.B p c hc ht).toB⟩) b
    exact ⟨N, L, ps, hps, hW, hD, fun B h ↦ by simp only [Option.mem_def, Option.some.injEq] at h; subst h; exact hN, hK⟩

end
end LeanVM.Guest.B1

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ}

/-- `OsLvKOkO`, and within each bound the calls before the positions by trees of `TA rd`, the positions' by one of
`TS rd`, the calls after them by trees of `TB rd`. -/
structure OsLvKOkOT (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (σ : Val) (Lk : Layout)
    (W S : ℕ → Layout) (Bd : Option (FnId → ℕ)) (TA TS TB : Reader → Tree → Prop) (k : OsLvK) : Prop
    extends OsLvKOkO fs cert κ σ Lk W S Bd k where
  AT : ∀ Bk ∈ Bd, ∀ c ∈ k.A, c.taken = true →
    CompleteAtDTBR fs cert κ c.f Lk (c.args.map σ) (Returns (c.rets.map σ)) TA (Bk c.f)
  sqT : ∀ Bk ∈ Bd, OsCompleteAtPBT fs cert κ k.sq.f (fun p => Lk ++ W p) (k.sq.args.map σ) (k.sq.rets.map σ) S TS
    (Bk k.sq.f)
  BT : ∀ Bk ∈ Bd, ∀ p, ∀ c ∈ k.B, c.taken = true →
    CompleteAtDTBR fs cert κ c.f (Lk ++ W p ++ S p) (c.args.map σ) (Returns (c.rets.map σ)) TB (Bk c.f)

/-- A predicate within every bound of `Bd`, the tree's words within the bound of its name. -/
def bdT (fs : FnId → ℕ) (Bd : Option (FnId → ℕ)) (T : Reader → Tree → Prop) (rd : Reader) (t : Tree) : Prop :=
  ∀ Bk ∈ Bd, T rd t ∧ t.total fs ≤ Bk t.name

/-- Level `l`'s predicate within every bound of `Bd`, the tree's words within the bound of its name. -/
def lvTB (fs : FnId → ℕ) (Bd : Option (FnId → ℕ)) (TB : ℕ → Reader → Tree → Prop) (l : ℕ) (rd : Reader)
    (t : Tree) : Prop :=
  ∀ Bk ∈ Bd, TB l rd t ∧ t.total fs ≤ Bk t.name

/-- **A callee placed within the bound of its name, by a tree of that many words at most.** -/
theorem CompleteAtDTBR.withTotal {κ : ℕ} {f : FnId} {Lin : Layout} {args : List E}
    {Out : List E → Layout → Prop} {T : Reader → Tree → Prop} {Bk : FnId → ℕ}
    (h : CompleteAtDTBR fs cert κ f Lin args Out T (Bk f)) :
    CompleteAtDTBR fs cert κ f Lin args Out (fun rd t ↦ T rd t ∧ t.total fs ≤ Bk t.name) (Bk f) := fun fp ↦
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm ↦
    let ⟨t, ht, hT⟩ := hr rd hl hm
    ⟨t, ht, hT, by rw [ht.2.2.2.2.1, ht.1]; exact hn⟩⟩

theorem OsCompleteAtPBT.withTotal {κ : ℕ} {f : FnId} {Lin : ℕ → Layout} {args rets : List E}
    {Lout : ℕ → Layout} {T : Reader → Tree → Prop} {Bk : FnId → ℕ}
    (h : OsCompleteAtPBT fs cert κ f Lin args rets Lout T (Bk f)) :
    OsCompleteAtPBT fs cert κ f Lin args rets Lout (fun rd t ↦ T rd t ∧ t.total fs ≤ Bk t.name) (Bk f) :=
  fun fp ↦
    let ⟨n, Lown, hW, hD, hn, hr⟩ := h fp
    ⟨n, Lown, hW, hD, hn, fun rd hl hm ↦
      let ⟨t, ht, hT⟩ := hr rd hl hm
      ⟨t, ht, hT, by rw [ht.2.2.2.2.1, ht.1]; exact hn⟩⟩

theorem lvTs_all {TA TS TB : ℕ → Reader → Tree → Prop}
    {rd : Reader} (hA : ∀ l t, TA l rd t) (hS : ∀ l t, TS l rd t) (h : ∀ l t, TB l rd t) :
    ∀ (l : ℕ) (ks : List OsLvK), ∀ T ∈ lvTs TA TS TB rd l ks, ∀ t, T t
  | _, [] => fun _ h' => by simp [lvTs] at h'
  | l, k :: ks => fun T hT t => by
    simp only [lvTs, List.mem_append, List.mem_map, List.mem_cons] at hT
    rcases hT with (⟨_, -, rfl⟩ | rfl | ⟨_, -, rfl⟩) | hT
    · exact hA l t
    · exact hS l t
    · exact h l t
    · exact lvTs_all hA hS h (l + 1) ks T hT t

/-- **The levels' callees at an optional bound, by trees of `lvTs (lvTB fs Bd TA) (lvTB fs Bd TS) (lvTB fs Bd TB)`.** -/
theorem os_levels_kidsOT (σ : Val) (Lk : Layout) (W S : ℕ → ℕ → Layout) (Bd : Option (FnId → ℕ))
    (TA TS TB : ℕ → Reader → Tree → Prop) (ks : List OsLvK)
    (l0 : ℕ)
    (hok : ∀ i (h : i < ks.length), OsLvKOkOT fs cert κ σ Lk (W (l0 + i)) (S (l0 + i)) Bd (TA (l0 + i)) (TS (l0 + i))
      (TB (l0 + i)) ks[i])
    (b : ℕ) :
    ∃ (N : ℕ) (L : Layout) (ps : List ℕ), ps.length = ks.length ∧ Within L b N ∧ DisjL L ∧
      (∀ Bk ∈ Bd, N ≤ ((ks.flatMap OsLvK.calls).map fun c => max (fs (tailKey c.f)) (Bk c.f)).sum) ∧
      ∀ (rd : Reader) (R Dacc : ℕ → Prop), LowDef κ rd → MemL rd L → MemL rd Lk →
        (∀ i (h : i < ps.length), MemL rd (W (l0 + i) ps[i])) → (∀ i, RegionL Lk i → R i) →
        (∀ l, l0 ≤ l → l < l0 + ks.length → ∀ p i, RegionL (W l p) i → R i) →
        KidsFromInT coreProgram fs cert rd σ R Dacc (ks.flatMap OsLvK.calls)
          (lvTs (lvTB fs Bd TA) (lvTB fs Bd TS) (lvTB fs Bd TB) rd l0 ks) b N (fun _ => False) := by
  cases Bd with
  | none =>
    obtain ⟨N, L, ps, hps, hW, hD, hN, hK⟩ := os_levels_kidsO (fs := fs) (cert := cert) (κ := κ) σ Lk W S none ks l0
      (fun i h ↦ (hok i h).toOsLvKOkO) b
    exact ⟨N, L, ps, hps, hW, hD, hN, fun rd R Dacc hlow hL hLk hWm hR hRW ↦ kidsFromIn_toT _
      (lvTs_all (fun _ _ Bk h ↦ absurd h (by simp)) (fun _ _ Bk h ↦ absurd h (by simp))
        (fun _ _ Bk h ↦ absurd h (by simp)) l0 ks) (hK rd R Dacc hlow hL hLk hWm hR hRW)⟩
  | some Bk =>
    obtain ⟨N, L, ps, hps, hW, hD, hN, hK⟩ := os_levels_kidsBT (fs := fs) (cert := cert) κ σ Lk W S Bk
      (lvTB fs (some Bk) TA) (lvTB fs (some Bk) TS) (lvTB fs (some Bk) TB) ks l0 (fun i h ↦ let o := hok i h
        ⟨fun c hc ht ↦ (o.AT Bk rfl c hc ht).withTotal.mono le_rfl fun _ _ h' _ hB ↦ Option.some.inj hB ▸ h',
          o.taken, (o.sqT Bk rfl).withTotal.mono le_rfl fun _ _ h' _ hB ↦ Option.some.inj hB ▸ h',
          fun p c hc ht ↦ (o.BT Bk rfl p c hc ht).withTotal.mono le_rfl fun _ _ h' _ hB ↦
            Option.some.inj hB ▸ h'⟩) b
    exact ⟨N, L, ps, hps, hW, hD, fun B h ↦ by simp only [Option.mem_def, Option.some.injEq] at h; subst h; exact hN,
      hK⟩

/-- **Calls complete on fixed words at an optional bound, within each bound by trees of `T rd`**, placed from `b`. -/
theorem os_kids_blockOT (Lk : Layout) (σ : Val) (cs : List Call) (Bd : Option (FnId → ℕ))
    (T : Reader → Tree → Prop)
    (hc : ∀ c ∈ cs, c.taken = true →
      CompleteAtO fs cert κ c.f Lk (c.args.map σ) (Returns (c.rets.map σ)) (Bd.map (· c.f)))
    (hcT : ∀ Bk ∈ Bd, ∀ c ∈ cs, c.taken = true →
      CompleteAtDTBR fs cert κ c.f Lk (c.args.map σ) (Returns (c.rets.map σ)) T (Bk c.f))
    (b : ℕ) :
    ∃ (N : ℕ) (L : Layout), Within L b N ∧ DisjL L ∧
      (∀ Bk ∈ Bd, N ≤ (cs.map fun c => max (fs (tailKey c.f)) (Bk c.f)).sum) ∧
      ∀ (rd : Reader) (R Dacc : ℕ → Prop), LowDef κ rd →
      MemL rd L → MemL rd Lk → (∀ i, RegionL Lk i → R i ∨ Dacc i) →
      KidsFromInT coreProgram fs cert rd σ R Dacc cs (cs.map fun _ => bdT fs Bd T rd) b N (fun _ => False) := by
  cases Bd with
  | none =>
    obtain ⟨N, L, hW, hD, hN, hK⟩ := os_kids_blockO (fs := fs) (cert := cert) (κ := κ) Lk σ cs none hc b
    exact ⟨N, L, hW, hD, hN, fun rd R Dacc hlow hL hLk hR ↦ kidsFromIn_toT _
      (fun _ hT _ ↦ by obtain ⟨_, -, rfl⟩ := List.mem_map.mp hT; exact fun _ h ↦ absurd h (by simp))
      (hK rd R Dacc hlow hL hLk hR)⟩
  | some Bk =>
    obtain ⟨N, L, hW, hD, hN, hK⟩ := os_kids_blockBT (fs := fs) (cert := cert) κ Lk σ cs Bk (bdT fs (some Bk) T)
      (fun c hc' ht ↦ (hcT Bk rfl c hc' ht).withTotal.mono le_rfl fun _ _ h' _ hB ↦ Option.some.inj hB ▸ h') b
    exact ⟨N, L, hW, hD, fun B h ↦ by simp only [Option.mem_def, Option.some.injEq] at h; subst h; exact hN, hK⟩

theorem os_kidsDTBRI (κ : ℕ) (Lk : Layout) (σ : Val) (Bk : FnId → ℕ) (T : ℕ → Reader → Tree → Prop) :
    ∀ (cs : List Call) (j0 : ℕ), (∀ j (h : j < cs.length), cs[j].taken = true →
      CompleteAtDTBR fs cert κ cs[j].f Lk (cs[j].args.map σ) (Returns (cs[j].rets.map σ)) (T (j0 + j))
        (Bk cs[j].f)) →
    KidsDTBR fs cert κ (osKidsOf σ Lk cs) (fun rd => (List.range' j0 cs.length).map fun j => T j rd)
      (cs.map fun c => Bk c.f)
  | [], _, _ => trivial
  | _ :: cs, j0, h => ⟨fun ht => h 0 (by simp) ht, os_kidsDTBRI κ Lk σ Bk T cs (j0 + 1) fun j hj ht => by
      have := h (j + 1) (by simp; omega) ht
      rwa [show j0 + (j + 1) = j0 + 1 + j by omega] at this⟩

/-- **Calls on fixed words within their bounds, call `j` by trees of `T (j0 + j) rd`**, placed from `b`. -/
theorem os_kids_blockBTI (κ : ℕ) (Lk : Layout) (σ : Val) (cs : List Call) (Bk : FnId → ℕ)
    (T : ℕ → Reader → Tree → Prop) (j0 : ℕ)
    (hc : ∀ j (h : j < cs.length), cs[j].taken = true →
      CompleteAtDTBR fs cert κ cs[j].f Lk (cs[j].args.map σ) (Returns (cs[j].rets.map σ)) (T (j0 + j)) (Bk cs[j].f))
    (b : ℕ) :
    ∃ (N : ℕ) (L : Layout), Within L b N ∧ DisjL L ∧ N ≤ (cs.map fun c => max (fs (tailKey c.f)) (Bk c.f)).sum ∧
      ∀ (rd : Reader) (R Dacc : ℕ → Prop), LowDef κ rd →
      MemL rd L → MemL rd Lk → (∀ i, RegionL Lk i → R i ∨ Dacc i) →
      KidsFromInT coreProgram fs cert rd σ R Dacc cs ((List.range' j0 cs.length).map fun j => T j rd) b N
        (fun _ => False) := by
  obtain ⟨N, L, outs, hN, ho, hW, hD, -, hK⟩ := kidsFromInT_of_kidsDTBR (fs := fs) (cert := cert) κ
    (osKidsOf σ Lk cs) _ _ (os_kidsDTBRI κ Lk σ Bk T cs j0 hc) b
  refine ⟨N, L, hW, hD, le_trans hN (os_kidsBoundL_le σ Lk Bk cs), fun rd R Dacc hlow hL hLk hR =>
    kidsFromInT_dend _ _ _ _ _ (fun _ h => h.elim)
      (hK rd σ cs R Dacc (os_callsMatch_map σ Lk cs outs ho) hlow hL ?_ ?_)⟩
  · intro q hq
    obtain ⟨k, hk, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hk
    exact hLk q hq
  · refine regionsOk_of fun k hk _ i hi => ?_
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hk
    exact hR i hi

/-- **Calls complete on fixed words at an optional bound, within each bound call `j` by trees of `T (j0 + j) rd`**,
placed from `b`. -/
theorem os_kids_blockOTI (Lk : Layout) (σ : Val) (cs : List Call) (Bd : Option (FnId → ℕ))
    (T : ℕ → Reader → Tree → Prop) (j0 : ℕ)
    (hc : ∀ c ∈ cs, c.taken = true →
      CompleteAtO fs cert κ c.f Lk (c.args.map σ) (Returns (c.rets.map σ)) (Bd.map (· c.f)))
    (hcT : ∀ Bk ∈ Bd, ∀ j (h : j < cs.length), cs[j].taken = true →
      CompleteAtDTBR fs cert κ cs[j].f Lk (cs[j].args.map σ) (Returns (cs[j].rets.map σ)) (T (j0 + j)) (Bk cs[j].f))
    (b : ℕ) :
    ∃ (N : ℕ) (L : Layout), Within L b N ∧ DisjL L ∧
      (∀ Bk ∈ Bd, N ≤ (cs.map fun c => max (fs (tailKey c.f)) (Bk c.f)).sum) ∧
      ∀ (rd : Reader) (R Dacc : ℕ → Prop), LowDef κ rd →
      MemL rd L → MemL rd Lk → (∀ i, RegionL Lk i → R i ∨ Dacc i) →
      KidsFromInT coreProgram fs cert rd σ R Dacc cs ((List.range' j0 cs.length).map fun j => bdT fs Bd (T j) rd) b N
        (fun _ => False) := by
  cases Bd with
  | none =>
    obtain ⟨N, L, hW, hD, hN, hK⟩ := os_kids_blockO (fs := fs) (cert := cert) (κ := κ) Lk σ cs none hc b
    exact ⟨N, L, hW, hD, hN, fun rd R Dacc hlow hL hLk hR ↦ kidsFromIn_toT _
      (fun _ hT _ ↦ by obtain ⟨_, -, rfl⟩ := List.mem_map.mp hT; exact fun _ h ↦ absurd h (by simp))
      (hK rd R Dacc hlow hL hLk hR)⟩
  | some Bk =>
    obtain ⟨N, L, hW, hD, hN, hK⟩ := os_kids_blockBTI (fs := fs) (cert := cert) κ Lk σ cs Bk
      (fun j ↦ bdT fs (some Bk) (T j)) j0
      (fun j hj ht ↦ (hcT Bk rfl j hj ht).withTotal.mono le_rfl fun _ _ h' _ hB ↦ Option.some.inj hB ▸ h') b
    exact ⟨N, L, hW, hD, fun B h ↦ by simp only [Option.mem_def, Option.some.injEq] at h; subst h; exact hN, hK⟩

end
end LeanVM.Guest.B1

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **`level_residual_slow` at `(name, pre, yr, vo)` and `Q` queries, placed at an optional words bound**: its loads
among the caller's words, on every memory holding the positions `p` and the challenges `cs`, at a flag `z ∈ {0, 1}`,
complete, returning `slowVal`. -/
def LsAtO (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (name : FnId) (Q pre yr vo : ℕ)
    (Bd : Option ℕ) : Prop :=
  ∀ (Lin : Layout) (P F T lam z : E) (p cs : ℕ → E), (z = 0 ∨ z = 1) →
    RegPtrs [(0, Q), (1, pre), (2, yr)] [P, F, T, lam, z, gen ^ (Q / resBatch), gen ^ (Q % resBatch)]
      (RegionL Lin) →
    (∀ rd, LowDef κ rd → MemL rd Lin →
      (∀ k < Q, LoadHolds rd P k (p k)) ∧ (∀ t < pre, LoadHolds rd F t (cs t)) ∧
        ∀ j < yr, LoadHolds rd T j (cs (pre + j))) →
    CompleteAtO fs cert κ name Lin [P, F, T, lam, z, gen ^ (Q / resBatch), gen ^ (Q % resBatch)]
      (Returns [slowVal Q (pre + yr) vo p cs lam z]) Bd

/-- **`level_residual_slow` is complete placed at every specialization**: for frame runs fitting their frames, their
cells consecutive, on memories defined below `2^κ`, at every entry of `lrsTable` and query count
`resBatch ≤ Q ≤ 2^20`, at no bound and, frames below `2^32`, within every bound of its trees on the arguments of that
count. -/
def level_residual_slow_completeAt_Spec : Prop :=
  ∀ (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ), Lift.RunsFit fs cert → RunsConsec cert →
    11 ≤ κ → ∀ e ∈ lrsTable, ∀ Q, resBatch ≤ Q → Q ≤ 2 ^ 20 → ∀ Bd : Option ℕ,
      (∀ B ∈ Bd, (∀ f, fs f < 2 ^ 32) ∧
        TotalLeOn coreProgram fs e.1 (fun a ↦ a.getD 5 0 = ofK (addressOfIndex (Q / resBatch)) ∧
          a.getD 6 0 = ofK (addressOfIndex (Q % resBatch))) (fun _ ↦ B)) →
      LsAtO fs cert κ e.1 Q e.2.1 e.2.2.1 e.2.2.2.1 Bd

end
end LeanVM.Guest.B1

/-!
# The arms' decided facts

`armBody_ok`, `armLv_ok`: `BodyOk` and `LvFacts` (`ArmDataDefs`) at every arm `m < 11` and rate
`ri < 4`, from the kernel's checks, one per arm, in modules of their own (`ArmDataBody{k}`,
`ArmDataLv{k}`): one check of all the arms at once holds too much memory, and in one module they
run one after another.
-/

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir

@[expose] public section

/-- **Every arm's body has its decided facts at every rate** (a kernel check per arm: all at once
hold too much memory). -/
theorem armBody_ok {m : ℕ} (ri : ℕ) (hm : m < 11) : BodyOk (osCfgR m ri) := by
  rw [bodyOk_rate]
  interval_cases m
  exacts [armBody_0, armBody_1, armBody_2, armBody_3, armBody_4, armBody_5, armBody_6, armBody_7,
    armBody_8, armBody_9, armBody_10]

theorem armLv_all : ∀ m < 11, ∀ ri < 4, ∀ l < (osCfgR m ri).levels.length, LvFacts (osCfgR m ri) l := by
  intro m hm
  interval_cases m
  exacts [armLv_0, armLv_1, armLv_2, armLv_3, armLv_4, armLv_5, armLv_6, armLv_7, armLv_8, armLv_9,
    armLv_10]

/-- **Every arm's levels have their decided facts at every rate.** -/
theorem armLv_ok {m ri : ℕ} (hm : m < 11) (hri : ri < 4) :
    ∀ l < (osCfgR m ri).levels.length, LvFacts (osCfgR m ri) l :=
  armLv_all m hm ri hri

/-- **Every arm's positions fit before the queries' windows' pointers, at every rate.** -/
theorem armPos_ok : ∀ m < 11, ∀ ri < 4, osPosTotal (osCfgR m ri) ≤ qWins := by decide +kernel

end
end LeanVM.Guest.B1.Arm

/-!
# The callees, placed

* `LrAtO`: `level_residual`'s placed statement (`LrAtD`) at an optional words bound; `lrAtO_of_D` at none.
* `winW … l p`: level `l`'s windows' pointers in the queries' cells, its `level_positions` at `p` (the
  pointers into its decoders' runs, `winPtrsA`); `runsS … l p`: those runs.
* `SplitAt`: the split tables at the caller's word `etabs`. `osLq_static`: a level's honest data as
  `level_queries`' static facts; `osFold_fn`: its folds a function of its positions' words.
* `osLvPops H l`: level `l`'s `level_queries` entries at the honest witness; `arm_lq_ok`: its
  `level_queries` frame by `LqAtOPE` on `Lk`, its window pointers and the decoders' runs, popping them, every node
  decorated on its own (`NodeK`).
* `arm_lp_ok`: level `l`'s `level_positions` frame by `LpAtOK` on `Lk` and its window pointers, popping nothing,
  exact at every node, decorated (`armLpT`).
* `arm_lv_ok`: on a body holding at the dispatch relation on every memory holding the callees'
  words `Lk` (`osLkA`, one such memory existing), with the helpers' dispatches at their honest
  values (`OsHelperVals`), level `l`'s frames satisfy `OsLvKOkOT`: the calls before its positions
  named, `level_positions` by `arm_lp_ok`, `level_queries` by `arm_lq_ok`; within a bound, the trees satisfy
  `armXT`, `level_queries`' pop `osLvPops`, the named calls at their honest values (`OsNamedA`) are their honest
  nodes (`armPreT`: `om_kidT`, `spf_kidT`).
* `arm_rest_ok`: the frames after the levels: the closing rounds' and `fold_final_msg` named, the
  residuals' by `LrAtO` on `Lk`; `arm_rest_okT`: within a bound by trees satisfying `armXT`; `arm_rest_okTI`:
  frame `j` by trees of `armRestT H j`, the closing rounds' their honest nodes (`otr_kidT`).
-/

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ}

/-! ## The helpers' statements at an optional bound -/

theorem lrAtO_of_D {name : FnId} {cols nhs hbits : ℕ} (h : LrAtD fs cert κ name cols nhs hbits) :
    LrAtO fs cert κ name cols nhs hbits none :=
  fun q hq1 hq2 Lin P BD HS M D p fo hsv h1 h2 hF h3 ↦
    (h q hq1 (lt_of_le_of_lt hq2 (by decide)) Lin P BD HS M D p fo hsv h1 h2 hF h3).toO

/-! ## Small facts -/

theorem regionL_append_left {L L' : Layout} {i : ℕ} (h : RegionL L i) : RegionL (L ++ L') i := by
  obtain ⟨q, hq, h1, h2⟩ := h
  exact ⟨q, List.mem_append_left _ hq, h1, h2⟩

theorem regionL_append_right {L L' : Layout} {i : ℕ} (h : RegionL L' i) : RegionL (L ++ L') i := by
  obtain ⟨q, hq, h1, h2⟩ := h
  exact ⟨q, List.mem_append_right _ hq, h1, h2⟩

theorem mkCall_f' (σ : Val) (x : Option V × FnId × List V × List V) :
    (Main.mkCall σ x).f = x.2.1 := by
  obtain ⟨cv, f, a, r⟩ := x
  cases cv <;> rfl

/-- A level's frames after its positions: `is_zero`'s, then its `level_queries`'. -/
theorem mem_lvK_B {σ : Val} {c : OsCfg} {lvl : ℕ} {lv : OsLv} {s : OsSt} {c' : Call}
    (h : c' ∈ (lvK σ c lvl lv s).B) :
    c'.f = fn_idx% «is_zero» ∨ c' = Main.mkCall σ (none, selName σ c lvl (osQueriesName c lvl),
      (osQCallOf c lvl lv (osPreQ c lvl lv s)).1, (osQCallOf c lvl lv (osPreQ c lvl lv s)).2) := by
  simp only [lvK, List.mem_append, List.mem_map, List.mem_singleton] at h
  rcases h with ⟨x, hx, rfl⟩ | h
  · left
    rw [mkCall_f']
    exact lvIzF_f hx
  · exact Or.inr h

theorem osSizesL_length {c : OsCfg} (h : c.yrLevel ≤ c.levels.length) :
    (osSizesL c).length = 19 + c.yrLevel := by
  simp [osSizesL, Nat.min_eq_left h]
  omega

theorem osSizesL_hi {c : OsCfg} (h : c.yrLevel ≤ c.levels.length) (j : ℕ) :
    (osSizesL c).getD (11 + c.yrLevel + j) 0 =
      [c.yrLen + (c.levels.getD c.yrLevel default).folds, yrLogCap, pointCap, pointCap,
        c.levels.length * ligColsCap, c.levels.length, c.levels.length, 2 * c.levels.length].getD j 0 := by
  unfold osSizesL
  dsimp only
  rw [List.getD_append_right _ _ _ _ (by simp [Nat.min_eq_left h]; omega)]
  congr 1
  simp [Nat.min_eq_left h]
  omega

/-- A level's statements are the body's. -/
theorem mem_osLevels (c : OsCfg) : ∀ (lvl : ℕ) (lvs : List OsLv) (s0 : OsSt) (i : ℕ)
    (hi : i < lvs.length) (s : Stmt),
    s ∈ (osLevel c (lvl + i) lvs[i] (osLevels c lvl (lvs.take i) s0).2).1 →
      s ∈ (osLevels c lvl lvs s0).1
  | _, [], _, _, hi, _, _ => absurd hi (by simp)
  | lvl, lv :: rest, s0, 0, _, s, h => by
    have e : (osLevels c lvl (lv :: rest) s0).1 = (osLevel c lvl lv s0).1 ++
        (osLevels c (lvl + 1) rest (osLevel c lvl lv s0).2).1 := rfl
    rw [e]
    exact List.mem_append_left _ h
  | lvl, lv :: rest, s0, i + 1, hi, s, h => by
    have e : (osLevels c lvl (lv :: rest) s0).1 = (osLevel c lvl lv s0).1 ++
        (osLevels c (lvl + 1) rest (osLevel c lvl lv s0).2).1 := rfl
    rw [e]
    refine List.mem_append_right _ (mem_osLevels c (lvl + 1) rest _ i (by simpa using hi) s ?_)
    rw [show lvl + 1 + i = lvl + (i + 1) by omega]
    exact h

theorem lvPre_sub_body {c : OsCfg} {l : ℕ} (hl : l < c.levels.length) {s : Stmt}
    (h : s ∈ lvPre c l (osLvA c l) (osLvSt c l)) : s ∈ osBodyPre c := by
  have h1 : s ∈ (osLevel c (0 + l) c.levels[l] (osLevels c 0 (c.levels.take l) (osHead c).2).2).1 := by
    rw [Nat.zero_add, levels_getElem_eq hl, osLevel_split]
    exact List.mem_append_left _ h
  have h2 := mem_osLevels c 0 c.levels (osHead c).2 l hl s h1
  unfold osBodyPre
  exact List.mem_append_left _ h2

/-- A named statement's frame names a callee of `osKindOf`. -/
theorem named_of_plain {c : OsCfg} (hB : (osBodyPre c).all bodyOkS = true) {σ : Val}
    {pre : List Stmt} (hsub : ∀ s ∈ pre, s ∈ osBodyPre c) {c' : Call}
    (hc : c' ∈ (pre.filterMap Main.Stmt.callS).map (Main.mkCall σ)) :
    ∃ K, osKindOf c'.f = some K := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  obtain ⟨s, hs, hsx⟩ := List.mem_filterMap.mp hx
  have hok := bodyOkS_call (List.all_eq_true.mp hB s (hsub s hs)) hsx
  rw [mkCall_f']
  exact Option.isSome_iff_exists.mp hok

/-! ## The window pointers -/

/-- Level `l`'s window pointers, its `level_positions` at `p`. -/
def winPtrsA (fs : FnId → ℕ) (cert : FnId → V → ℕ) (c : OsCfg) (l p : ℕ) : List E :=
  sqWinPtrs fs cert (lpLvP (osLvA c l).depth (osLvA c l).capDepth) (lpLoopA c l)
    (osLvA c l).squeezes (lpKidsAt fs (osPositionsName (osLvA c l)) (osLvA c l).squeezes p)

/-- Level `l`'s windows' pointers in the queries' cells, `qWins` past its positions, its
`level_positions` at `p`. -/
def winW (fs : FnId → ℕ) (cert : FnId → V → ℕ) (c : OsCfg) (b0 l p : ℕ) : Layout :=
  [(baseA c b0 osIxQposA + qWins + (osLvA c l).posOff, winPtrsA fs cert c l p)]

/-- Level `l`'s decoders' runs, its `level_positions` at `p`. -/
def runsS (fs : FnId → ℕ) (cert : FnId → V → ℕ) (c : OsCfg) (D : ℕ → OsLvData) (l p : ℕ) :
    Layout :=
  lpRuns fs cert (osPositionsName (osLvA c l)) (lpLoopA c l) (osLvA c l).squeezes
    (osLvA c l).depth (osLvA c l).capDepth (sqSample (D l).w0 (D l).S) p

theorem winPtrsA_length (fs : FnId → ℕ) (cert : FnId → V → ℕ) (c : OsCfg) (l p : ℕ) :
    (winPtrsA fs cert c l p).length = (osLvA c l).squeezes * (128 / (osLvA c l).depth) := by
  simp only [winPtrsA, sqWinPtrs, List.length_map, List.length_range]
  rfl

theorem winW_eq (fs : FnId → ℕ) (cert : FnId → V → ℕ) (c : OsCfg) (b0 l p : ℕ) :
    winW fs cert c b0 l p =
      [(baseA c b0 osIxQposA + qWins + (osLvA c l).posOff, winPtrsA fs cert c l p)] := rfl

/-- Query `k`'s windows' pointer, `qWins` past its position. -/
theorem regionL_winW {c : OsCfg} {b0 l p k : ℕ}
    (hk : k < (osLvA c l).squeezes * (128 / (osLvA c l).depth)) :
    RegionL (winW fs cert c b0 l p) (baseA c b0 osIxQposA + (osLvA c l).posOff + (qWins + k)) := by
  rw [winW_eq]
  refine ⟨_, List.mem_singleton_self _, ?_, ?_⟩
  · dsimp only; omega
  · simp only [winPtrsA_length]; omega

/-- Query `k`'s windows' pointer, loaded from the level's cells. -/
theorem winW_load {rd : Reader} {c : OsCfg} {b0 l p k : ℕ} (hm : MemL rd (winW fs cert c b0 l p))
    (hk : k < (winPtrsA fs cert c l p).length) :
    LoadHolds rd (ofK (addressOfIndex (baseA c b0 osIxQposA + (osLvA c l).posOff))) (qWins + k)
      (winPtrsA fs cert c l p)[k] :=
  (loadHolds_ofK_iff (by omega)).mp (memL_run_load hm hk)

/-! ## A level -/

/-- **The split tables at `tabs`**, the caller's word `etabs`: held on every memory holding the caller's words
`Lin`, their cells among them. -/
def SplitAt (κ : ℕ) (Lin : Layout) (tabs : E) (etabs : ℕ) : Prop :=
  tabs = ofK (addressOfIndex etabs) ∧ (∀ rd, LowDef κ rd → MemL rd Lin → SplitTabs rd tabs) ∧
    ∀ e < 2 * splitTabLen, RegionL Lin (etabs + splitTab + e)

section Honest

variable {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E} {pt pt1 : List E}

/-- Level `l`'s opened position `j`'s tie to the one before it (`Hints.pathTie`). -/
def osTieA (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (l j : ℕ) : ℕ :=
  Hints.pathTie (oqSA c l).pd (if j = 0 then none else some (H.ops l (j - 1))) (H.ops l j)

/-- Level `l`'s `level_queries` entries at the honest witness: its cap, its flags and its count of distinct
positions, then its opened positions' walks and its repeats. -/
noncomputable def osLvPops (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (l : ℕ) : List Pop :=
  lqPopsE (oqSA c l) (osLvA c l).queries H.z (H.capW l) (H.flW l) (H.nd l) (H.slot l) (osTieA H l) (H.ops l)
    (H.rows l) (H.sibs l) (fun r ↦ (H.reps l r).1) (fun r ↦ (H.reps l r).2)

theorem osTieA_succ (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (l j : ℕ) :
    osTieA H l (j + 1) = if Nat.log2 (H.ops l (j + 1) ^^^ H.ops l j) < (oqSA c l).pd then
      2 + Nat.log2 (H.ops l (j + 1) ^^^ H.ops l j) else 1 := by
  unfold osTieA
  rw [show (if j + 1 = 0 then none else some (H.ops l (j + 1 - 1))) = some (H.ops l j) by simp]
  rfl

/-- Every query's position is an opened one. -/
theorem osOpened_of (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) {l : ℕ} (hl : l < c.levels.length)
    {k : ℕ} (hk : k < (osLvA c l).queries) : ∃ j < H.nd l, H.qs l k = H.ops l j := by
  have hm : k ∈ (List.range (H.nd l)).map (H.slot l) ++
      (List.range ((osLvA c l).queries - H.nd l)).map fun r ↦ (H.reps l r).1 :=
    (H.cover l hl).mem_iff.mpr (List.mem_range.mpr hk)
  rcases List.mem_append.mp hm with h | h
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    exact ⟨j, List.mem_range.mp hj, (H.slot_ok l hl j (List.mem_range.mp hj)).2⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    obtain ⟨-, ⟨j, hj, hs⟩, he⟩ := H.reps_ok l hl r (List.mem_range.mp hr)
    exact ⟨j, hj, by rw [he, ← hs]; exact (H.slot_ok l hl j hj).2⟩

/-- A query's position's word in the queries' cells. -/
theorem osPos_word (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) {l : ℕ} (hl : l < c.levels.length)
    (hqS : (osLvA c l).queries ≤ (osLvA c l).squeezes * (128 / (osLvA c l).depth))
    (hper : 0 < 128 / (osLvA c l).depth) {k : ℕ} (hk : k < (osLvA c l).queries) :
    (osOwnA H.own osIxQposA).getD ((osLvA c l).posOff + k) 0 = eOfNat (H.qs l k) := by
  have hper' : 0 < osPerA c l := hper
  have hj : k / osPerA c l < (osLvA c l).squeezes :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le hk hqS)
  have hv := H.posW l hl (k / osPerA c l) hj (k % osPerA c l) (Nat.mod_lt _ hper')
  rw [Nat.add_assoc, Nat.mul_comm, Nat.div_add_mod k (osPerA c l)] at hv
  rw [hv, ← H.qs_eq l hl k hk]

/-- **A level's folds are a function of its positions' words**: queries of one position have one fold. -/
theorem osFold_fn (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) {l : ℕ} (hl : l < c.levels.length)
    (hF : LvFacts c l) :
    ∃ fo : E → E, ∀ k < (osLvA c l).queries,
      fo ((osOwnA H.own osIxQposA).getD ((osLvA c l).posOff + k) 0) =
        (osOwnA H.own osIxQposA).getD (qFold + (osLvA c l).posOff + k) 0 := by
  classical
  have hd : (osLvA c l).depth ≤ 28 := (qwShape_all _ (lpTable_facts _ hF.1).2).2.1
  have h64 : ∀ k < (osLvA c l).queries, H.qs l k < 2 ^ 64 := fun k hk ↦ by
    obtain ⟨j, hj, hjk⟩ := osOpened_of H hl hk
    rw [hjk]
    exact lt_of_lt_of_le (H.ops_lt l hl j hj) (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨fun x ↦ if h : ∃ k, k < (osLvA c l).queries ∧ eOfNat (H.qs l k) = x then
    (osOwnA H.own osIxQposA).getD (qFold + (osLvA c l).posOff + h.choose) 0 else 0, fun k hk ↦ ?_⟩
  rw [osPos_word H hl hF.2.2.2.2.1 hF.2.2.2.2.2.1 hk]
  have hex : ∃ k', k' < (osLvA c l).queries ∧ eOfNat (H.qs l k') = eOfNat (H.qs l k) := ⟨k, hk, rfl⟩
  obtain ⟨hk', he⟩ := hex.choose_spec
  obtain ⟨j, hj, hjk⟩ := osOpened_of H hl hk
  simp only [dite_eq_left hex]
  rw [H.folds l hl j hj _ hk' ((eOfNat_inj (h64 _ hk') (h64 _ hk) he).trans hjk),
    H.folds l hl j hj k hk hjk]

/-- **Level `l`'s static facts**, as `level_queries` takes them: its opened positions tied in order, the marks and
folds its queries' cells end with, the final level's folds the final polynomial's values. -/
theorem osLq_static (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) {l : ℕ} (hl : l < c.levels.length)
    (hpd : (oqSA c l).pd + (osLvA c l).capDepth = (osLvA c l).depth) :
    LqStatic (oqSA c l) (osLvA c l).capDepth (osLvA c l).queries
      (if l = c.yrLevel then (osLvA c l).logCols else 0)
      (if l = c.yrLevel then c.yrLen + (osLvA c l).folds else 0) (if l = c.yrLevel then c.yrLog + 1 else 0)
      (if l = c.yrLevel then 1 else 0) (H.rounds l) (H.hsv l) (H.qs l)
      (fun k ↦ (osOwnA H.own osIxQposA).getD (qMark + (osLvA c l).posOff + k) 0)
      (fun k ↦ (osOwnA H.own osIxQposA).getD (qFold + (osLvA c l).posOff + k) 0)
      (H.nd l) (H.slot l) (osTieA H l) (H.ops l) (H.rows l) (H.sibs l) (fun r ↦ (H.reps l r).1)
      (fun r ↦ (H.reps l r).2) := by
  refine ⟨H.nd_pos l hl, H.nd_le l hl, ⟨fun j hj ↦ ⟨(H.slot_ok l hl j hj).1, ?_, H.rows_len l hl j hj,
    H.sibs_len l hl j hj⟩, fun _ ↦ rfl, fun j hj ↦ ?_⟩, fun j hj ↦ ⟨(H.slot_ok l hl j hj).2,
      (H.marks l hl).1 j hj, H.folds l hl j hj _ (H.slot_ok l hl j hj).1 (H.slot_ok l hl j hj).2⟩,
    fun r hr ↦ ?_, fun hf ↦ ?_⟩
  · rw [hpd]
    exact H.ops_lt l hl j hj
  · -- neighbouring positions part in the cap, or below it where their paths meet
    obtain ⟨h1, h2, h3⟩ := Whir.xor_parting (H.ops_mono l hl j hj)
    rw [osTieA_succ]
    by_cases ht : Nat.log2 (H.ops l (j + 1) ^^^ H.ops l j) < (oqSA c l).pd
    · exact Or.inr ⟨_, ht, by simp only [ht, ↓reduceIte], h1, h2, h3, H.ties l hl j hj ht⟩
    · exact Or.inl ⟨by simp only [ht, ↓reduceIte], Whir.parting_cap (Nat.le_of_not_lt ht) h1 h2 h3⟩
  · obtain ⟨h1, ⟨j, hj, hs⟩, he⟩ := H.reps_ok l hl r hr
    have hjs := H.slot_ok l hl j hj
    have hm1 := (H.marks l hl).1 j hj
    rw [hs] at hjs hm1
    refine ⟨h1, hjs.1, hm1, (H.marks l hl).2 r hr, he, ?_⟩
    show (osOwnA H.own osIxQposA).getD (qFold + (osLvA c l).posOff + (H.reps l r).1) 0 =
      (osOwnA H.own osIxQposA).getD (qFold + (osLvA c l).posOff + (H.reps l r).2) 0
    rw [H.folds l hl j hj _ h1 (he.trans hjs.2), H.folds l hl j hj _ hjs.1 hjs.2]
  · have hy : l = c.yrLevel := by
      by_contra h
      exact absurd hf (by simp [h])
    subst hy
    simp only [↓reduceIte]
    refine ⟨H.hsv_len, fun k hk ↦ ?_⟩
    obtain ⟨j, hj, hjk⟩ := osOpened_of H hl hk
    show (osOwnA H.own osIxQposA).getD (qFold + (osLvA c c.yrLevel).posOff + k) 0 = _
    rw [H.folds c.yrLevel hl j hj k hk hjk, hjk]
    exact H.finals j hj

end Honest

/-- **Level `l`'s `level_queries` frame is placed popping its honest entries**, its `level_positions` at
any `p`. -/
theorem arm_lq_ok {Bd : Option (FnId → ℕ)} {c : OsCfg} {args : List E} {cur tabs : E}
    {xs : List E} {tgt inn res : E} {pt pt1 : List E}
    (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) {Lin : Layout} {b0 : ℕ} {σ : Val} {etabs : ℕ}
    (hTabs : SplitAt κ Lin tabs etabs)
    (hdo : ∀ s ∈ osBodyA c, DispOk σ s) (hHV : OsHelperVals c b0 tabs H.own H.D H.z σ)
    (hsel : ∀ l (f : OsLv → FnId), selName σ c l f = f (osLvA c l))
    (hyr : c.yrLevel < c.levels.length) (hqw : osPosTotal c ≤ qWins)
    (hlq : ∀ e ∈ lqTable, e.1 ∈ osCalleeNames c →
      LqAtOPE fs cert κ e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1
      e.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1
      e.2.2.2.2.2.2.2.2.2.2 (Bd.map (· e.1)) (NodeK coreProgram EndExec.guestTk))
    {l : ℕ} (hl : l < c.levels.length) (hF : LvFacts c l)
    (hin : ∀ c' ∈ (lvK σ c l (osLvA c l) (osLvSt c l)).calls,
      c' ∈ ((osBodyA c).filterMap (Stmt.callSF σ)).map (Main.mkCall σ)) (p : ℕ) :
    ∀ c' ∈ (lvK σ c l (osLvA c l) (osLvSt c l)).B, c'.f ≠ fn_idx% «is_zero» →
      CompleteAtOPE fs cert κ c'.f (osLkA c b0 H.own Lin ++ winW fs cert c b0 l p ++ runsS fs cert c H.D l p)
        (c'.args.map σ) (Returns (c'.rets.map σ)) (Bd.map (· c'.f)) (fun _ ↦ osLvPops H l)
        (NodeK coreProgram EndExec.guestTk) := by
  intro c' hc' hiz
  obtain ⟨rfl, hSp, hSpR⟩ := hTabs
  set Lk := osLkA c b0 H.own Lin with hLk
  have hlen : H.own.length = (osSizesL c).length := H.own_len.length_eq
  have hSL := osSizesL_length (c := c) hyr.le
  have hst := osLq_static H hl hF.2.2.2.2.2.2.2.2.1
  obtain ⟨-, hlqE, -, hpo, hqS, hper, -, -, hpdcd, hfo, -, -⟩ := hF
  have h3 : 3 < (osSizesL c).length := by omega
  have h10 : osIxQposA < (osSizesL c).length := by simp only [osIxQposA]; omega
  have hlen3 : (osOwnA H.own 3).length = 2 * c.nFolds := by
    rw [osOwnA, forall₂_getD_len H.own_len h3]; rfl
  have hlenQ : (osOwnA H.own osIxQposA).length = osPosTotal c + qFold := by
    rw [osOwnA, forall₂_getD_len H.own_len h10]; rfl
  have hposIn : ∀ k < (osLvA c l).queries, (osLvA c l).posOff + k < osPosTotal c :=
    fun k hk ↦ posOff_add_lt hl hpo (lt_of_lt_of_le hk hqS)
  have hMF : qMark ≤ qFold := by decide
  -- the level's cells of the queries' buffer, but the windows' pointers: among the callees' words, and loaded
  have hqR : ∀ o k, o + ((osLvA c l).posOff + k) < osPosTotal c + qFold →
      (o + ((osLvA c l).posOff + k) < qWins ∨ qMark ≤ o + ((osLvA c l).posOff + k)) →
      RegionL Lk (baseA c b0 osIxQposA + (osLvA c l).posOff + (o + k)) := fun o k ht hk ↦ by
    have := regionL_lkA_q (c := c) (b := b0) (Lin := Lin) (by rw [← osOwnA, hlenQ]; exact ht) hk
    rwa [show baseA c b0 osIxQposA + (o + ((osLvA c l).posOff + k)) =
      baseA c b0 osIxQposA + (osLvA c l).posOff + (o + k) by omega] at this
  have hqL : ∀ rd, MemL rd Lk → ∀ o k, o + ((osLvA c l).posOff + k) < osPosTotal c + qFold →
      (o + ((osLvA c l).posOff + k) < qWins ∨ qMark ≤ o + ((osLvA c l).posOff + k)) →
      LoadHolds rd (ofK (addressOfIndex (baseA c b0 osIxQposA + (osLvA c l).posOff))) (o + k)
        ((osOwnA H.own osIxQposA).getD (o + (osLvA c l).posOff + k) 0) := fun rd hm o k ht hk ↦ by
    have e : (osLvA c l).posOff + (o + k) = o + (osLvA c l).posOff + k := by omega
    have := osMemA_load_mul_q (o := (osLvA c l).posOff) (t := o + k) (osMemA_of_lk hlen hm) h10
      (by rw [hlenQ]; omega) (by omega)
    rwa [osPtrA_mul, e] at this
  have hnm0 := osKids_names hdo _ (hin _ (List.mem_append_right _ (List.mem_cons_of_mem _ hc')))
  replace hc' := (mem_lvK_B hc').resolve_left hiz
  have hnm : osQueriesName c l (osLvA c l) ∈ osCalleeNames c := by
    subst hc'
    rw [← hsel l (osQueriesName c l)]
    exact hnm0
  subst hc'
  have hE := hlq _ hlqE hnm
  simp only at hE
  obtain ⟨-, ha, hr, -⟩ := hHV l hl
  set ehs : ℕ := if l = c.yrLevel then baseA c b0 (osIxLaneA c) else baseA c b0 osIxHsA + l * hsStride
    with hehs
  have hhs : osHsPtrA c b0 l = ofK (addressOfIndex ehs) := by
    unfold osHsPtrA
    split
    · next h => simp only [hehs, h, ↓reduceIte]; rfl
    · next h => simp only [hehs, h, ↓reduceIte, osPtrA_mul]
  set lam' : E := if l = c.yrLevel then 0 else (H.D l).lam
  set eb : ℕ → ℕ := sqEb fs cert (lpLvP (osLvA c l).depth (osLvA c l).capDepth) (lpLoopA c l)
    (osLvA c l).squeezes (lpKidsAt fs (osPositionsName (osLvA c l)) (osLvA c l).squeezes p)
  show CompleteAtOPE fs cert κ (selName σ c l (osQueriesName c l)) _ ((osLqCallOf c l).1.map σ)
    (Returns ((osLqCallOf c l).2.map σ)) (Bd.map (· (selName σ c l (osQueriesName c l)))) _ _
  rw [hsel, ha, hr, osPtrA_mul, osPtrA_mul, hhs]
  have h2fo : ∀ j < 2 * (oqSA c l).folds, 2 * (osLvA c l).foldsOff + j < (osOwnA H.own 3).length :=
    fun j hj ↦ by rw [hlen3]; omega
  have hz : (oqSA c l).base = 1 → H.z < l0Zeros ∧ gen ^ H.z = gen ^ H.z ∧
      ∀ j < H.nd l, (H.rows l j).take H.z = List.replicate H.z 0 := by
    intro hb
    have hbase : (oqSA c l).base = lvBase l := (lqTable_facts _ hlqE).2.1
    obtain rfl : l = 0 := by
      by_contra h0
      simp [hbase, lvBase, h0] at hb
    exact ⟨H.z_lt, rfl, H.rows0⟩
  refine hE (Lk ++ winW fs cert c b0 l p ++ runsS fs cert c H.D l p) lam'
    (baseA c b0 3 + 2 * (osLvA c l).foldsOff) ehs (baseA c b0 osIxQposA + (osLvA c l).posOff) etabs
    (H.rounds l) (H.hsv l) eb (H.qs l) _ _ (H.nd l) (H.slot l) (osTieA H l) (H.ops l) (H.rows l) (H.sibs l)
    (fun r ↦ (H.reps l r).1) (fun r ↦ (H.reps l r).2) (H.capW l) (H.flW l) (osRootA H.own l).1
    (osRootA H.own l).2 H.z (gen ^ H.z) (H.rounds_len l hl) hz hst (H.caps l hl)
    ⟨fun j hj ↦ ?_, fun hf j hj ↦ ?_, fun e he ↦ ?_, fun k hk ↦ ⟨?_, ?_, ?_, ?_, fun i hi ↦ ?_⟩⟩
    (fun rd hlow hm ↦ ?_)
  · rw [Nat.add_assoc]
    exact regionL_append_left (regionL_append_left (regionL_lkA_buf hlen h3 (by decide) (h2fo j hj)))
  · have hfin : l = c.yrLevel := by
      by_contra h
      exact absurd hf (by simp [h])
    have hix : osIxLaneA c < (osSizesL c).length := by unfold osIxLaneA; omega
    have hlane : (osOwnA H.own (osIxLaneA c)).length = c.yrLen + (osLvA c c.yrLevel).folds := by
      rw [osOwnA, forall₂_getD_len H.own_len hix, osIxLaneA, show 11 + c.yrLevel = 11 + c.yrLevel + 0 by rfl,
        osSizesL_hi hyr.le 0]
      rfl
    simp only [hfin, ↓reduceIte] at hj
    simp only [hehs, hfin, ↓reduceIte]
    refine regionL_append_left (regionL_append_left (regionL_lkA_buf hlen hix
      (by simp only [osIxLaneA, osIxQposA]; omega) ?_))
    rw [← osOwnA, hlane]
    exact hj
  · exact regionL_append_left (regionL_append_left (regionL_lkA_lin (hSpR e he)))
  · have := hqR 0 k (by have := hposIn k hk; omega) (Or.inl (by have := hposIn k hk; omega))
    rw [Nat.zero_add] at this
    exact regionL_append_left (regionL_append_left this)
  · exact regionL_append_left (regionL_append_right (regionL_winW (lt_of_lt_of_le hk hqS)))
  · exact regionL_append_left (regionL_append_left
      (hqR qMark k (by have := hposIn k hk; omega) (Or.inr (by omega))))
  · exact regionL_append_left (regionL_append_left
      (hqR qFold k (by have := hposIn k hk; omega) (Or.inr (by omega))))
  · have hk' : k < (osLvA c l).squeezes * (128 / (osLvA c l).depth) := lt_of_lt_of_le hk hqS
    change i < qwN ((oqSA c l).pd + (osLvA c l).capDepth) (osLvA c l).capDepth at hi
    rw [hpdcd] at hi
    exact regionL_append_right (sqGroup_region (lv := lpLvP (osLvA c l).depth (osLvA c l).capDepth) hk' hi)
  · -- the words
    obtain ⟨hmkw, hms⟩ := Main.memL_append.mp hm
    obtain ⟨hmk, hmw⟩ := Main.memL_append.mp hmkw
    have hM := osMemA_of_lk hlen hmk
    obtain ⟨q1, q2⟩ := H.qMem b0 rd hM l hl
    rw [osPtrA_mul] at q1
    refine ⟨q1, fun hf ↦ ?_, hSp rd hlow (memL_lin_of_lkA hmk), fun k hk ↦ ⟨?_, ?_, fun i hi ↦ ?_, ?_, ?_⟩⟩
    · have hfin : l = c.yrLevel := by
        by_contra h
        exact absurd hf (by simp [h])
      rw [← hhs]
      exact q2 hfin
    · have := hqL rd hmk 0 k (by have := hposIn k hk; omega) (Or.inl (by have := hposIn k hk; omega))
      rw [Nat.zero_add, Nat.zero_add, osPos_word H hl hqS hper hk] at this
      exact this
    · have hk' : k < (osLvA c l).squeezes * (128 / (osLvA c l).depth) := lt_of_lt_of_le hk hqS
      have hkl : k < (winPtrsA fs cert c l p).length := by rw [winPtrsA_length]; exact hk'
      have := winW_load hmw hkl
      simp only [winPtrsA, sqWinPtrs, List.getElem_map, List.getElem_range] at this
      have e : qwPtrAt cert (sqDecName (lpLvP (osLvA c l).depth (osLvA c l).capDepth))
          (sqDecPos fs (lpLvP (osLvA c l).depth (osLvA c l).capDepth) (lpLoopA c l)
            (osLvA c l).squeezes (lpKidsAt fs (osPositionsName (osLvA c l)) (osLvA c l).squeezes p)
            (k / sqPer (lpLvP (osLvA c l).depth (osLvA c l).capDepth)))
          (lpLvP (osLvA c l).depth (osLvA c l).capDepth).depth
          (lpLvP (osLvA c l).depth (osLvA c l).capDepth).capDepth
          (k % sqPer (lpLvP (osLvA c l).depth (osLvA c l).capDepth)) = ofK (addressOfIndex (eb k)) := by
        rw [qwPtrAt, ofK_addr_mul_gen_pow]; rfl
      rw [e] at this
      exact this
    · have hk' : k < (osLvA c l).squeezes * (128 / (osLvA c l).depth) := lt_of_lt_of_le hk hqS
      change i < qwN ((oqSA c l).pd + (osLvA c l).capDepth) (osLvA c l).capDepth at hi
      change LoadHolds rd (ofK (addressOfIndex (eb k))) i
        (gen ^ qwVal ((oqSA c l).pd + (osLvA c l).capDepth) (osLvA c l).capDepth (H.qs l k) i)
      rw [hpdcd] at hi ⊢
      have := sqGroup_wins (fs := fs) (cert := cert) (lv := lpLvP (osLvA c l).depth (osLvA c l).capDepth)
        (L := lpLoopA c l) hms hk' hi
      rw [H.qs_eq l hl k hk]
      exact this
    · exact hqL rd hmk qMark k (by have := hposIn k hk; omega) (Or.inr (by omega))
    · exact hqL rd hmk qFold k (by have := hposIn k hk; omega) (Or.inr (by omega))

/-- **`CompleteAtPOE` within a bound is `OsCompleteAtPBT` by a tree popping nothing, exact at every node.** -/
theorem poe_toPBT {f : FnId} {Lin : ℕ → Layout} {args rets : List E} {Lout : ℕ → Layout} {B : ℕ}
    (h : CompleteAtPOE fs cert κ f Lin args rets Lout (some B)) :
    OsCompleteAtPBT fs cert κ f Lin args rets Lout
      (fun rd t ↦ t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd)) B := fun fp ↦
  let ⟨n, Lown, hW, hD, hn, hr⟩ := h fp
  ⟨n, Lown, hW, hD, hn B rfl, hr⟩

theorem pot_toPBT {f : FnId} {Lin : ℕ → Layout} {args rets : List E} {Lout : ℕ → Layout} {B : ℕ}
    {T : Reader → Tree → Prop} (h : CompleteAtPOT fs cert κ f Lin args rets Lout (some B) T) :
    OsCompleteAtPBT fs cert κ f Lin args rets Lout T B := fun fp ↦
  let ⟨n, Lown, hW, hD, hn, hr⟩ := h fp
  ⟨n, Lown, hW, hD, hn B rfl, hr⟩

/-- Level `l`'s `level_positions` tree: `armXT`, decorated from the level's squeezes' state (`LpK`), reading off its
token cells (`LpPlain`). -/
abbrev armLpT {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E} {pt pt1 : List E}
    (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (l : ℕ) (rd : Reader) (t : Tree) : Prop :=
  armXT rd t ∧ LpK (H.D l).S (osLvA c l).squeezes t ∧ LpPlain (osLvA c l).squeezes (osLvA c l).depth t

/-- **Level `l`'s `level_positions` frame is placed by a tree popping nothing, exact at every node, decorated from
the level's squeezes' state, reading off its token cells**, at any `p`. -/
theorem arm_lp_ok {Bd : Option (FnId → ℕ)} {c : OsCfg} {args : List E} {cur tabs : E}
    {xs : List E} {tgt inn res : E} {pt pt1 : List E}
    (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) {Lin : Layout}
    (hLin : ∀ rd, LowDef κ rd → MemL rd Lin → ReadsAt rd cur xs ∧ WinTabs rd tabs) {b0 : ℕ}
    {σ : Val} (hdo : ∀ s ∈ osBodyA c, DispOk σ s)
    (hex : ∃ rd0, LowDef κ rd0 ∧ MemL rd0 (osLkA c b0 H.own Lin))
    (hHV : OsHelperVals c b0 tabs H.own H.D H.z σ)
    (hsel : ∀ l (f : OsLv → FnId), selName σ c l f = f (osLvA c l))
    (hyr : c.yrLevel < c.levels.length) (hqw : osPosTotal c ≤ qWins)
    (hlp : ∀ l < c.levels.length, osPositionsName (osLvA c l) ∈ osCalleeNames c →
      LpAtOK fs cert κ (osPositionsName (osLvA c l)) (lpLoopA c l)
      (osLvA c l).squeezes (osLvA c l).depth (osLvA c l).capDepth (Bd.map (· (osPositionsName (osLvA c l)))))
    {l : ℕ} (hl : l < c.levels.length) (hF : LvFacts c l)
    (hin : ∀ c' ∈ (lvK σ c l (osLvA c l) (osLvSt c l)).calls,
      c' ∈ ((osBodyA c).filterMap (Stmt.callSF σ)).map (Main.mkCall σ)) :
    CompleteAtPOT fs cert κ (lvK σ c l (osLvA c l) (osLvSt c l)).sq.f
      (fun p ↦ osLkA c b0 H.own Lin ++ winW fs cert c b0 l p)
      ((lvK σ c l (osLvA c l) (osLvSt c l)).sq.args.map σ) ((lvK σ c l (osLvA c l) (osLvSt c l)).sq.rets.map σ)
      (runsS fs cert c H.D l) (Bd.map (· (lvK σ c l (osLvA c l) (osLvSt c l)).sq.f))
      (fun rd t ↦ (t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd)) ∧
        LpK (H.D l).S (osLvA c l).squeezes t ∧ LpPlain (osLvA c l).squeezes (osLvA c l).depth t) := by
  set Lk := osLkA c b0 H.own Lin with hLk
  have hlen : H.own.length = (osSizesL c).length := H.own_len.length_eq
  have hSL := osSizesL_length (c := c) hyr.le
  obtain ⟨rd0, hl0, hm0⟩ := hex
  obtain ⟨-, -, -, hpo, -, -, -, -, -, -, -, -⟩ := hF
  have h10 : osIxQposA < (osSizesL c).length := by simp only [osIxQposA]; omega
  have hlenQ : (osOwnA H.own osIxQposA).length = osPosTotal c + qFold := by
    rw [osOwnA, forall₂_getD_len H.own_len h10]; rfl
  have hposIn : ∀ k < (osLvA c l).squeezes * (128 / (osLvA c l).depth),
      (osLvA c l).posOff + k < osPosTotal c := fun k hk ↦ posOff_add_lt hl hpo hk
  have hposR : ∀ k < (osLvA c l).squeezes * (128 / (osLvA c l).depth),
      RegionL Lk (baseA c b0 osIxQposA + ((osLvA c l).posOff + k)) := fun k hk ↦
    regionL_lkA_q (by rw [← osOwnA, hlenQ]; have := hposIn k hk; omega) (Or.inl (by have := hposIn k hk; omega))
  have hposL : ∀ rd, MemL rd Lk → ∀ k < (osLvA c l).squeezes * (128 / (osLvA c l).depth),
      LoadHolds rd (ofK (addressOfIndex (baseA c b0 osIxQposA + (osLvA c l).posOff))) k
        ((osOwnA H.own osIxQposA).getD ((osLvA c l).posOff + k) 0) := fun rd hm k hk ↦ by
    rw [← osPtrA_mul]
    exact osMemA_load_mul_q (osMemA_of_lk hlen hm) h10 (by rw [hlenQ]; have := hposIn k hk; omega)
      (Or.inl (by have := hposIn k hk; omega))
  have hnm : osPositionsName (osLvA c l) ∈ osCalleeNames c := by
    have := osKids_names hdo _ (hin _ (List.mem_append_right _ (List.mem_cons_self ..)))
    rw [← hsel l osPositionsName]
    exact this
  have hE := hlp l hl hnm
  obtain ⟨⟨t, ha, hr⟩, -⟩ := hHV l hl
  show CompleteAtPOT fs cert κ (selName σ c l osPositionsName) (fun p ↦ Lk ++ winW fs cert c b0 l p)
    ((osLpCallOf c l).1.map σ) ((osLpCallOf c l).2.map σ) (runsS fs cert c H.D l)
    (Bd.map (· (selName σ c l osPositionsName))) _
  rw [hsel, ha, hr, osPtrA_mul]
  refine hE (sqSample (H.D l).w0 (H.D l).S) t (baseA c b0 osIxQposA + (osLvA c l).posOff) tabs
    (fun p ↦ Lk ++ winW fs cert c b0 l p) (H.D l).S (fun t _ ↦ sqSample_lpR _ _ t) (fun fp k hk ↦ ⟨?_, ?_⟩)
    (fun fp t ht ↦ ?_) (fun fp rd hlow hm ↦ ?_)
  · have := hposR k hk
    rw [← Nat.add_assoc] at this
    exact regionL_append_left this
  · exact regionL_append_right (regionL_winW hk)
  · obtain ⟨i, hi, hR⟩ := os_addr_in_regionL
      (fun rd hl' hm ↦ ((hLin rd hl' hm).2 t (lt_of_lt_of_le ht (by norm_num [winTabBits]))).2)
      hl0 (memL_lin_of_lkA hm0)
    exact ⟨i, hi, regionL_append_left (regionL_lkA_lin hR)⟩
  · obtain ⟨hmk, hmw⟩ := Main.memL_append.mp hm
    refine ⟨(hLin rd hlow (memL_lin_of_lkA hmk)).2, fun j hj i hi ↦ ⟨?_, ?_⟩⟩
    · have hk : j * (128 / (osLvA c l).depth) + i < (osLvA c l).squeezes * (128 / (osLvA c l).depth) := by
        have : (j + 1) * (128 / (osLvA c l).depth) ≤ (osLvA c l).squeezes * (128 / (osLvA c l).depth) :=
          Nat.mul_le_mul_right _ hj
        rw [Nat.add_mul, one_mul] at this
        omega
      have := hposL rd hmk _ hk
      rw [← Nat.add_assoc, H.posW l hl j hj i hi] at this
      exact this
    · obtain ⟨hk, he⟩ := sqWinPtrs_get (fs := fs) (cert := cert)
        (lv := lpLvP (osLvA c l).depth (osLvA c l).capDepth) (L := lpLoopA c l)
        (b := lpKidsAt fs (osPositionsName (osLvA c l)) (osLvA c l).squeezes fp) hj hi
      have := winW_load (p := fp) hmw hk
      simp only [winPtrsA] at this
      rw [he] at this
      exact this

/-- **Level `l`'s frames are placed**, its `level_positions` at any `p`, within a bound by trees satisfying `armXT`,
its `opening_message` and `squeeze_point_from` their honest nodes (`armPreT`), its `level_queries` popping `osLvPops`,
every node `NodeK`. -/
theorem arm_lv_ok {Bd : Option (FnId → ℕ)} {c : OsCfg} {args : List E} {cur tabs : E}
    {xs : List E} {tgt inn res : E} {pt pt1 : List E}
    (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) {Lin : Layout}
    (hLin : ∀ rd, LowDef κ rd → MemL rd Lin → ReadsAt rd cur xs ∧ WinTabs rd tabs) {b0 : ℕ}
    {σ : Val} {etabs : ℕ} (hTabs : SplitAt κ Lin tabs etabs)
    (hall : ∀ rd, LowDef κ rd → MemL rd (osLkA c b0 H.own Lin) → ∃ σ',
      Whir.AllOk (osCR rd (fun _ _ _ ↦ True) (OsXOk κ (osLkA c b0 H.own Lin))) rd σ' (osBodyA c) ∧
        CallAg (osBodyA c) σ' σ)
    (hdo : ∀ s ∈ osBodyA c, DispOk σ s)
    (hfl : ∀ s ∈ osBodyA c, ∀ x fs a r, s = .dispatch x fs a r → fs.length < 2 ^ 64 - 1)
    (hB : (osBodyPre c).all bodyOkS = true)
    (hex : ∃ rd0, LowDef κ rd0 ∧ MemL rd0 (osLkA c b0 H.own Lin))
    (hHV : OsHelperVals c b0 tabs H.own H.D H.z σ)
    (hsel : ∀ l (f : OsLv → FnId), selName σ c l f = f (osLvA c l))
    (hyr : c.yrLevel < c.levels.length) (hqw : osPosTotal c ≤ qWins)
    (hnamed : ∀ f ∈ osCalleeNames c, ∀ K, osKindOf f = some K → ∀ (args rets : List E)
      (L' : Layout), RegPtrs K.spec args (RegionL L') →
      (∀ rd, LowDef κ rd → MemL rd L' → K.Pre rd args rets) →
      CompleteAtO fs cert κ f L' args (Returns rets) (Bd.map (· f)))
    (hnamedT : ∀ Bk ∈ Bd, ∀ f ∈ osCalleeNames c, ∀ K, osKindOf f = some K → ∀ (args rets : List E)
      (L' : Layout), RegPtrs K.spec args (RegionL L') →
      (∀ rd, LowDef κ rd → MemL rd L' → K.Pre rd args rets) →
      CompleteAtDTBR fs cert κ f L' args (Returns rets) armXT (Bk f))
    (hnamedB : ∀ Bk ∈ Bd, ∀ f ∈ osCalleeNames c, (osKindOf f).isSome = true →
      TotalLe coreProgram fs f (fun _ ↦ Bk f))
    (hM : ∀ rd, LowDef κ rd → MemL rd (osLkA c b0 H.own Lin) → OsMemQ c b0 H.own cur tabs xs rd)
    (hNm : OsNamedA c b0 H.own cur tabs xs H.A0 H.sp H.msg H.tw σ)
    (hlp : ∀ l < c.levels.length, osPositionsName (osLvA c l) ∈ osCalleeNames c →
      LpAtOK fs cert κ (osPositionsName (osLvA c l)) (lpLoopA c l)
      (osLvA c l).squeezes (osLvA c l).depth (osLvA c l).capDepth (Bd.map (· (osPositionsName (osLvA c l)))))
    (hlq : ∀ e ∈ lqTable, e.1 ∈ osCalleeNames c →
      LqAtOPE fs cert κ e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1
      e.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1
      e.2.2.2.2.2.2.2.2.2.2 (Bd.map (· e.1)) (NodeK coreProgram EndExec.guestTk))
    {l : ℕ} (hl : l < c.levels.length) (hF : LvFacts c l)
    (hin : ∀ c' ∈ (lvK σ c l (osLvA c l) (osLvSt c l)).calls,
      c' ∈ ((osBodyA c).filterMap (Stmt.callSF σ)).map (Main.mkCall σ)) :
    OsLvKOkOT fs cert κ σ (osLkA c b0 H.own Lin) (winW fs cert c b0 l) (runsS fs cert c H.D l) Bd (armPreT H l)
      (armLpT H l)
      (fun rd t ↦ (t.name ≠ fn_idx% «is_zero» → t.pops coreProgram rd = osLvPops H l ∧
      t.Every (NodeK coreProgram EndExec.guestTk)) ∧ armXT rd t)
      (lvK σ c l (osLvA c l) (osLvSt c l)) := by
  have hq := arm_lq_ok (b0 := b0) H hTabs hdo hHV hsel hyr hqw hlq hl hF hin
  have hsq := arm_lp_ok (Bd := Bd) H hLin hdo hex hHV hsel hyr hqw hlp hl hF hin
  have hqx : ∀ c' ∈ (lvK σ c l (osLvA c l) (osLvSt c l)).B, c'.f ≠ fn_idx% «is_zero» → armExactS c'.f = false := by
    intro c' hc' hiz
    replace hc' := (mem_lvK_B hc').resolve_left hiz
    subst hc'
    show armExactS (selName σ c l (osQueriesName c l)) = false
    rw [hsel]
    have h := armExactS_lq hF.2.1
    exact h
  have hBin : ∀ c' ∈ (lvK σ c l (osLvA c l) (osLvSt c l)).B,
      c' ∈ ((osBodyA c).filterMap (Stmt.callSF σ)).map (Main.mkCall σ) :=
    fun c' hc' ↦ hin c' (List.mem_append_right _ (List.mem_cons_of_mem _ hc'))
  refine ⟨⟨fun c' hc' ht ↦ ?_, rfl, (hsq.toPOE fun _ _ h ↦ h.1).toPO, fun p c' hc' ht ↦ ?_⟩,
    fun Bk hBk c' hc' ht ↦ ?_, fun Bk hBk ↦ ?_, fun Bk hBk p c' hc' ht ↦ ?_⟩
  · -- before the positions: named
    have hcb := hin c' (List.mem_append_left _ hc')
    obtain ⟨K, hK⟩ := named_of_plain hB (fun s hs ↦ lvPre_sub_body hl hs) hc'
    exact os_kid_namedO hall hdo hfl hex hcb ht hK (hnamed c'.f (osKids_names hdo c' hcb) K hK · · _)
  · by_cases hiz : c'.f = fn_idx% «is_zero»
    · have hK : osKindOf c'.f = some .iz := by rw [hiz]; exact osKindOf_isZero
      have hcb := hBin c' hc'
      exact os_kid_namedX (X := fun a r ↦ CompleteAtO fs cert κ c'.f
          (osLkA c b0 H.own Lin ++ winW fs cert c b0 l p ++ runsS fs cert c H.D l p) a (Returns r)
          (Bd.map (· c'.f))) hall hdo hfl hex hcb ht hK fun a r _ hpre ↦
        hnamed c'.f (osKids_names hdo c' hcb) .iz hK a r _ (fun _ hp ↦ by simp [OsKind.spec] at hp)
          fun rd hl hm ↦ hpre rd hl (Main.memL_append.mp (Main.memL_append.mp hm).1).1
    · exact (hq p c' hc' hiz).toOP.toO
  · -- before the positions: `opening_message` and `squeeze_point_from` by their honest nodes
    have hcb := hin c' (List.mem_append_left _ hc')
    obtain ⟨K, hK⟩ := named_of_plain hB (fun s hs ↦ lvPre_sub_body hl hs) hc'
    have hX := os_kid_namedX hall hdo hfl hex hcb ht hK (hnamedT Bk hBk c'.f (osKids_names hdo c' hcb) K hK · · _)
    have hTl := hnamedB Bk hBk c'.f (osKids_names hdo c' hcb) (by rw [hK]; rfl)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc'
    have hN := hNm.1 l hl x hx
    have hf : (Main.mkCall σ x).f = x.2.1 := mkCall_f' σ x
    have ha : (Main.mkCall σ x).args = x.2.2.1 := by obtain ⟨_ | _, _, _, _⟩ := x <;> rfl
    have hr : (Main.mkCall σ x).rets = x.2.2.2 := by obtain ⟨_ | _, _, _, _⟩ := x <;> rfl
    have hK' : ∀ t : Tree, t.name = (Main.mkCall σ x).f → osKindOf t.name = some K := fun t hn ↦ by rw [hn, hK]
    rw [hf] at hK hTl
    cases K with
    | msg n nonce =>
      rw [ha, hr, hf]
      exact (om_kidT hK (hN.1 n nonce hK) hM hTl).monoN le_rfl fun rd t hn ⟨h1, h2⟩ ↦
        ⟨h1, h2, spfNodeT_of_kind (hK' t (hn.trans hf.symm)) (fun _ h ↦ by cases h) _⟩
    | spf n =>
      rw [ha, hr, hf]
      exact (spf_kidT hK (hN.2 n hK) hM hTl).monoN le_rfl fun rd t hn ⟨h1, h2⟩ ↦
        ⟨h1, omNodeT_of_kind (hK' t (hn.trans hf.symm)) (fun _ _ h ↦ by cases h) _ _, h2⟩
    | _ =>
      exact hX.monoN le_rfl fun rd t hn h ↦ ⟨h, omNodeT_of_kind (hK' t hn) (fun _ _ h ↦ by cases h) _ _,
        spfNodeT_of_kind (hK' t hn) (fun _ h ↦ by cases h) _⟩
  · obtain rfl : Bd = some Bk := hBk
    exact (pot_toPBT hsq).mono le_rfl fun _ _ h ↦ ⟨fun _ ↦ h.1.2, h.2⟩
  · obtain rfl : Bd = some Bk := hBk
    by_cases hiz : c'.f = fn_idx% «is_zero»
    · have hK : osKindOf c'.f = some .iz := by rw [hiz]; exact osKindOf_isZero
      have hcb := hBin c' hc'
      have h := os_kid_namedX (X := fun a r ↦ CompleteAtDTBR fs cert κ c'.f
          (osLkA c b0 H.own Lin ++ winW fs cert c b0 l p ++ runsS fs cert c H.D l p) a (Returns r) armXT
          (Bk c'.f)) hall hdo hfl hex hcb ht hK fun a r _ hpre ↦
        hnamedT Bk rfl c'.f (osKids_names hdo c' hcb) .iz hK a r _ (fun _ hp ↦ by simp [OsKind.spec] at hp)
          fun rd hl hm ↦ hpre rd hl (Main.memL_append.mp (Main.memL_append.mp hm).1).1
      exact h.monoN le_rfl fun _ t hn h ↦ ⟨fun hne ↦ absurd (hn.trans hiz) hne, h⟩
    · exact (hq p c' hc' hiz).toDTBR.monoN le_rfl fun _ t hn h ↦
        ⟨fun _ ↦ h, armXT_of_not (by rw [hn]; exact hqx c' hc' hiz)⟩

/-! ## After the levels -/

/-- The residual frames, each at its level: `is_zero`'s, the calls of `level_residual` and
`level_residual_slow`. -/
theorem mem_resFrames (c : OsCfg) (rts : List (List ℕ)) (tch ich bd ls la : ℕ) :
    ∀ (lvl : ℕ) (lvs : List OsLv) (mats : List OsMat) (k : ℕ) (x : Option V × FnId × List V × List V),
      x ∈ resFrames c rts tch ich bd ls la lvl lvs mats k → x.2.1 = fn_idx% «is_zero» ∨ ∃ j < lvs.length,
        x = (none, osResidualName (lvs.getD j default),
          ((osResCallsL c rts tch ich bd ls la lvl lvs mats k).getD j ([], [])).1,
          ((osResCallsL c rts tch ich bd ls la lvl lvs mats k).getD j ([], [])).2) ∨
        x = (none, osSlowName c (lvs.getD j default),
          ((osSlowCallsL c rts tch ich bd ls la lvl lvs mats k).getD j ([], [])).1,
          ((osSlowCallsL c rts tch ich bd ls la lvl lvs mats k).getD j ([], [])).2)
  | _, [], _, _, x, h => by simp [resFrames] at h
  | lvl, lv :: rest, mats, k, x, h => by
    rw [resFrames, List.mem_append] at h
    rcases h with h | h
    · unfold resFrames1 at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact Or.inr ⟨0, by simp, Or.inl (by simp [osResCallsL])⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨0, by simp, Or.inr (by simp [osSlowCallsL])⟩
    · rcases mem_resFrames c rts tch ich bd ls la (lvl + 1) rest _ _ x h with h | ⟨j, hj, h⟩
      · exact Or.inl h
      refine Or.inr ⟨j + 1, by simp; omega, ?_⟩
      simp only [osResCallsL, osSlowCallsL, List.getD_cons_succ] at h ⊢
      exact h

/-- **The finish's frames**: `fold_final_msg`, `is_zero`'s, then non-final level `j`'s calls of
`level_residual` and `level_residual_slow`. -/
theorem mem_finFrames {σ : Val} {c : OsCfg} {x : Option V × FnId × List V × List V}
    (h : x ∈ finFrames σ c) :
    x = (none, foldFinalMsgName c.yrLog,
        [.n (osFmsg c), .n (osTail c (osLevels c 0 c.levels (osHead c).2).2).2.2],
        [.n (osTail c (osLevels c 0 c.levels (osHead c).2).2).2.1.k]) ∨ x.2.1 = fn_idx% «is_zero» ∨
      ∃ j < (c.levels.take c.yrLevel).length, x = (none, osResidualName (osLvA c j),
        ((osLrCalls c).getD j ([], [])).1, ((osLrCalls c).getD j ([], [])).2) ∨
        x = (none, osSlowName c (osLvA c j), ((osSlowCalls c).getD j ([], [])).1,
          ((osSlowCalls c).getD j ([], [])).2) := by
  unfold finFrames at h
  dsimp only at h
  rw [osFinishA_callSF, List.mem_cons] at h
  rcases h with rfl | h
  · exact Or.inl rfl
  dsimp only at h
  rw [List.mem_append] at h
  rcases h with h | h
  · exact Or.inr (Or.inl (osBases_callSF σ c _ _ _ _ 0 _ _ x h))
  · rcases mem_resFrames c _ _ _ _ _ _ 0 _ _ _ x h with h | ⟨j, hj, h⟩
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨j, hj, ?_⟩)
      have hj' : j < c.yrLevel := by simp at hj; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj', ↓reduceIte] at h
      exact h

theorem tl_sub_body {c : OsCfg} {s : Stmt} (h : s ∈ osTlA c) : s ∈ osBodyPre c := by
  unfold osBodyPre
  exact List.mem_append_right _ h

/-- **The frames after the levels are placed.** -/
theorem arm_rest_ok {Bd : Option (FnId → ℕ)} {c : OsCfg} {args : List E} {cur tabs : E}
    {xs : List E} {tgt inn res : E} {pt pt1 : List E}
    (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) {Lin : Layout} {b0 : ℕ} {σ : Val}
    (hall : ∀ rd, LowDef κ rd → MemL rd (osLkA c b0 H.own Lin) → ∃ σ',
      Whir.AllOk (osCR rd (fun _ _ _ ↦ True) (OsXOk κ (osLkA c b0 H.own Lin))) rd σ' (osBodyA c) ∧
        CallAg (osBodyA c) σ' σ)
    (hdo : ∀ s ∈ osBodyA c, DispOk σ s)
    (hfl : ∀ s ∈ osBodyA c, ∀ x fs a r, s = .dispatch x fs a r → fs.length < 2 ^ 64 - 1)
    (hB : (osBodyPre c).all bodyOkS = true)
    (hex : ∃ rd0, LowDef κ rd0 ∧ MemL rd0 (osLkA c b0 H.own Lin))
    (hHV : OsHelperVals c b0 tabs H.own H.D H.z σ)
    (hyr : c.yrLevel < c.levels.length) (hqw : osPosTotal c ≤ qWins)
    (hLv : ∀ l < c.levels.length, LvFacts c l)
    (hnamed : ∀ f ∈ osCalleeNames c, ∀ K, osKindOf f = some K → ∀ (args rets : List E)
      (L' : Layout), RegPtrs K.spec args (RegionL L') →
      (∀ rd, LowDef κ rd → MemL rd L' → K.Pre rd args rets) →
      CompleteAtO fs cert κ f L' args (Returns rets) (Bd.map (· f)))
    (hlr : ∀ j < c.yrLevel, osResidualName (osLvA c j) ∈ osCalleeNames c → LrAtOq fs cert κ (osResidualName (osLvA c j)) (osLvA c j).logCols (osLvA c j).folds
      (osLvA c j).highBits (osLvA c j).queries (Bd.map (· (osResidualName (osLvA c j)))))
    (hffm : (osKindOf (foldFinalMsgName c.yrLog)).isSome = true) (hsf : SlowFacts c)
    (hls : ∀ j < c.yrLevel, osSlowName c (osLvA c j) ∈ osCalleeNames c →
      LsAtO fs cert κ (osSlowName c (osLvA c j)) (osLvA c j).queries (osLvA c j).prefixLen c.yrLog
        (osLvA c j).vanish (Bd.map (· (osSlowName c (osLvA c j)))))
    {c' : Call}
    (hc' : c' ∈ ((osTlA c).filterMap Main.Stmt.callS).map (Main.mkCall σ) ++
      (finFrames σ c).map (Main.mkCall σ))
    (hin : c' ∈ ((osBodyA c).filterMap (Stmt.callSF σ)).map (Main.mkCall σ)) (ht : c'.taken = true) :
    CompleteAtO fs cert κ c'.f (osLkA c b0 H.own Lin) (c'.args.map σ) (Returns (c'.rets.map σ))
      (Bd.map (· c'.f)) := by
  set Lk := osLkA c b0 H.own Lin with hLk
  have hlen : H.own.length = (osSizesL c).length := H.own_len.length_eq
  have hSL := osSizesL_length (c := c) hyr.le
  have hnm : ∀ K, osKindOf c'.f = some K →
      CompleteAtO fs cert κ c'.f Lk (c'.args.map σ) (Returns (c'.rets.map σ)) (Bd.map (· c'.f)) :=
    fun K hK ↦ os_kid_namedO hall hdo hfl hex hin ht hK
      (hnamed c'.f (osKids_names hdo c' hin) K hK · · Lk)
  rcases List.mem_append.mp hc' with hc | hc
  · obtain ⟨K, hK⟩ := named_of_plain hB (fun s hs ↦ tl_sub_body hs) hc
    exact hnm K hK
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  rcases mem_finFrames hx with rfl | hiz | ⟨j, hj, rfl | rfl⟩
  · obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp hffm
    exact hnm K hK
  · exact hnm .iz (by rw [mkCall_f', hiz]; exact osKindOf_isZero)
  rotate_left
  · -- a slow call
    have hjy : j < c.yrLevel := by simpa [Nat.min_eq_left hyr.le] using hj
    have hjl : j < c.levels.length := by omega
    obtain ⟨-, -, -, hlrv⟩ := hHV j hjl
    obtain ⟨-, -, hsa, hsr⟩ := hlrv hjy
    obtain ⟨-, -, -, hpo, hqS, hper, -⟩ := hLv j hjl
    obtain ⟨hyl, hsl⟩ := hsf
    obtain ⟨hfo, -, -⟩ := hsl j hjy
    show CompleteAtO fs cert κ (osSlowName c (osLvA c j)) Lk
      (((osSlowCalls c).getD j ([], [])).1.map σ) (Returns (((osSlowCalls c).getD j ([], [])).2.map σ))
      (Bd.map (· (osSlowName c (osLvA c j))))
    rw [hsa, hsr]
    have h2 : 2 < (osSizesL c).length := by omega
    have h10 : osIxQposA < (osSizesL c).length := by simp only [osIxQposA]; omega
    have htc : osIxTchA c < (osSizesL c).length := by unfold osIxTchA; omega
    have hlen2 : (osOwnA H.own 2).length = c.nFolds := by
      rw [osOwnA, forall₂_getD_len H.own_len h2]; rfl
    have hlenQ : (osOwnA H.own osIxQposA).length = osPosTotal c + qFold := by
      rw [osOwnA, forall₂_getD_len H.own_len h10]; rfl
    have hlenT : (osOwnA H.own (osIxTchA c)).length = yrLogCap := by
      rw [osOwnA, forall₂_getD_len H.own_len htc, osIxTchA,
        show 12 + c.yrLevel = 11 + c.yrLevel + 1 by omega, osSizesL_hi hyr.le 1]
      rfl
    have hpos : ∀ i < (osLvA c j).queries, (osLvA c j).posOff + i < osPosTotal c :=
      fun i hi ↦ posOff_add_lt hjl hpo (lt_of_lt_of_le hi hqS)
    unfold osSlowRetA
    refine hls j hjy (osKids_names hdo _ hin) Lk _ _ _ _ _ _ _ (zeroOf_01 _) (fun q hq' t ht ↦ ?_) (fun rd hlow hm ↦ ?_)
    · have hptr : ∀ e o t, (osPtrA c b0 e * gen ^ o).limb 0 * addressOfIndex t =
          addressOfIndex (baseA c b0 e + (o + t)) := fun e o t ↦ by
        rw [osPtrA_mul, limb_ofK_addr, Nat.add_assoc]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl <;> simp only at ht
      · exact ⟨_, hptr osIxQposA _ t, regionL_lkA_q (by rw [← osOwnA, hlenQ]; have := hpos t ht; omega)
          (Or.inl (by have := hpos t ht; omega))⟩
      · exact ⟨_, hptr osIxFchA _ t, regionL_lkA_buf hlen h2 (by decide) (by rw [← osOwnA, hlen2]; omega)⟩
      · exact ⟨_, limb_ofK_addr _ t, regionL_lkA_buf hlen htc (by simp only [osIxTchA, osIxQposA]; omega)
          (by rw [← osOwnA, hlenT]; omega)⟩
    · have hM := osMemA_of_lk hlen hm
      refine ⟨fun i hi ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · exact osMemA_load_mul_q hM h10 (by rw [hlenQ]; have := hpos i hi; omega)
          (Or.inl (by have := hpos i hi; omega))
      · simp only [ht, ↓reduceIte]
        exact osMemA_load_mul hM h2 (by decide) (by rw [hlen2]; omega)
      · simp only [show ¬ ((osLvA c j).prefixLen + t < (osLvA c j).prefixLen) by omega, ↓reduceIte,
          Nat.add_sub_cancel_left]
        exact osMemA_load hM htc (by simp only [osIxTchA, osIxQposA]; omega) (by rw [hlenT]; omega)
  -- a residual dispatch
  have hjy : j < c.yrLevel := by simpa [Nat.min_eq_left hyr.le] using hj
  have hjl : j < c.levels.length := by omega
  obtain ⟨-, -, -, hlrv⟩ := hHV j hjl
  obtain ⟨ha, hr, -, -⟩ := hlrv hjy
  obtain ⟨-, -, -, hpo, hqS, -, -, -, -, -, hcols, hfolds⟩ := hLv j hjl
  have hE := hlr j hjy (osKids_names hdo _ hin)
  show CompleteAtO fs cert κ (osResidualName (osLvA c j)) Lk
    (((osLrCalls c).getD j ([], [])).1.map σ) (Returns (((osLrCalls c).getD j ([], [])).2.map σ))
    (Bd.map (· (osResidualName (osLvA c j))))
  rw [ha, hr]
  have h6 : 6 < (osSizesL c).length := by omega
  have h10 : osIxQposA < (osSizesL c).length := by simp only [osIxQposA]; omega
  have hbd : osIxBdA c < (osSizesL c).length := by unfold osIxBdA; omega
  have hlen6 : (osOwnA H.own 6).length = c.levels.length * hsStride := by
    rw [osOwnA, forall₂_getD_len H.own_len h6]; rfl
  have hlenQ : (osOwnA H.own osIxQposA).length = osPosTotal c + qFold := by
    rw [osOwnA, forall₂_getD_len H.own_len h10]; rfl
  have hlenB : (osOwnA H.own (osIxBdA c)).length = c.levels.length * ligColsCap := by
    rw [osOwnA, forall₂_getD_len H.own_len hbd, osIxBdA,
      show 15 + c.yrLevel = 11 + c.yrLevel + 4 by omega, osSizesL_hi hyr.le 4]
    rfl
  have hstep : ∀ (w j' : ℕ), j' < c.levels.length → ∀ t < w, j' * w + t < c.levels.length * w :=
    fun w j' hj' t ht ↦ by
      have : (j' + 1) * w ≤ c.levels.length * w := Nat.mul_le_mul_right _ hj'
      rw [Nat.add_mul, one_mul] at this; omega
  have hpos : ∀ i < (osLvA c j).queries, (osLvA c j).posOff + i < osPosTotal c :=
    fun i hi ↦ posOff_add_lt hjl hpo (lt_of_lt_of_le hi hqS)
  obtain ⟨fo, hfo⟩ := osFold_fn H hjl (hLv j hjl)
  have hret : osLrRetA c H.own j (H.D j).mu = lrRet (osLvA c j).queries (osLvA c j).logCols (osLvA c j).folds
      (osLvA c j).highBits (fun s ↦ (osOwnA H.own (osIxBdA c)).getD (j * ligColsCap + s) 0)
      ((List.range (osLvA c j).folds).map fun i ↦ (osOwnA H.own osIxHsA).getD (j * hsStride + i) 0)
      (fun i ↦ (osOwnA H.own osIxQposA).getD ((osLvA c j).posOff + i) 0) fo (H.D j).mu := by
    unfold osLrRetA lrRet
    exact congrArg _ (List.map_congr_left fun i hi ↦ by rw [hfo i (List.mem_range.mp hi)])
  rw [hret]
  have hptr : ∀ e o t, (osPtrA c b0 e * gen ^ o).limb 0 * addressOfIndex t =
      addressOfIndex (baseA c b0 e + (o + t)) := fun e o t ↦ by
    rw [osPtrA_mul, limb_ofK_addr, Nat.add_assoc]
  have hMF : qMark ≤ qFold := by decide
  refine hE Lk (osPtrA c b0 osIxQposA * gen ^ (osLvA c j).posOff)
    (osPtrA c b0 (osIxBdA c) * gen ^ (j * ligColsCap)) (osPtrA c b0 osIxHsA * gen ^ (j * hsStride))
    (H.D j).mu (fun s ↦ (osOwnA H.own (osIxBdA c)).getD (j * ligColsCap + s) 0)
    (fun i ↦ (osOwnA H.own osIxQposA).getD ((osLvA c j).posOff + i) 0) fo
    ((List.range (osLvA c j).folds).map fun i ↦ (osOwnA H.own osIxHsA).getD (j * hsStride + i) 0)
    (by simp) (fun q hq' t ht ↦ ?_) (fun t ht ↦ ?_) (fun rd hlow hm ↦ ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl
    · exact ⟨_, hptr osIxQposA _ t, regionL_lkA_q (by rw [← osOwnA, hlenQ]; have := hpos t ht; omega)
        (Or.inl (by have := hpos t ht; omega))⟩
    · exact ⟨_, hptr (osIxBdA c) _ t, regionL_lkA_buf hlen hbd (by simp only [osIxBdA, osIxQposA]; omega)
        (by rw [← osOwnA, hlenB]; exact hstep _ _ hjl _ (lt_of_lt_of_le ht hcols))⟩
    · exact ⟨_, hptr osIxHsA _ t, regionL_lkA_buf hlen h6 (by decide)
        (by rw [← osOwnA, hlen6]; exact hstep _ _ hjl _ (lt_of_lt_of_le ht hfolds))⟩
  · exact ⟨_, hptr osIxQposA _ (qFold + t), regionL_lkA_q
      (by rw [← osOwnA, hlenQ]; have := hpos t ht; omega) (Or.inr (by omega))⟩
  · have hM := osMemA_of_lk hlen hm
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun s hs ↦ ?_, fun t ht ↦ ?_⟩
    · exact osMemA_load_mul_q hM h10 (by rw [hlenQ]; have := hpos i hi; omega)
        (Or.inl (by have := hpos i hi; omega))
    · have := osMemA_load_mul_q (o := (osLvA c j).posOff) (t := qFold + i) hM h10
        (by rw [hlenQ]; have := hpos i hi; omega) (Or.inr (by omega))
      rwa [hfo i hi, show qFold + (osLvA c j).posOff + i = (osLvA c j).posOff + (qFold + i) by omega]
    · exact osMemA_load_mul hM hbd (by simp only [osIxBdA, osIxQposA]; omega)
        (by rw [hlenB]; exact hstep _ _ hjl _ (lt_of_lt_of_le hs hcols))
    · have hv : ((List.range (osLvA c j).folds).map fun i ↦
          (osOwnA H.own osIxHsA).getD (j * hsStride + i) 0).getD t 0 =
          (osOwnA H.own osIxHsA).getD (j * hsStride + t) 0 := by
        rw [List.getD_eq_getElem _ _ (by simpa using ht)]
        simp
      rw [hv]
      exact osMemA_load_mul hM h6 (by decide)
        (by rw [hlen6]; exact hstep _ _ hjl _ (lt_of_lt_of_le (by simpa using ht) hfolds))

/-- **The frames after the levels are placed within a bound by trees satisfying `armXT`.** -/
theorem arm_rest_okT {Bd : Option (FnId → ℕ)} {c : OsCfg} {args : List E} {cur tabs : E}
    {xs : List E} {tgt inn res : E} {pt pt1 : List E}
    (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) {Lin : Layout} {b0 : ℕ} {σ : Val}
    (hall : ∀ rd, LowDef κ rd → MemL rd (osLkA c b0 H.own Lin) → ∃ σ',
      Whir.AllOk (osCR rd (fun _ _ _ ↦ True) (OsXOk κ (osLkA c b0 H.own Lin))) rd σ' (osBodyA c) ∧
        CallAg (osBodyA c) σ' σ)
    (hdo : ∀ s ∈ osBodyA c, DispOk σ s)
    (hfl : ∀ s ∈ osBodyA c, ∀ x fs a r, s = .dispatch x fs a r → fs.length < 2 ^ 64 - 1)
    (hB : (osBodyPre c).all bodyOkS = true)
    (hex : ∃ rd0, LowDef κ rd0 ∧ MemL rd0 (osLkA c b0 H.own Lin))
    (hHV : OsHelperVals c b0 tabs H.own H.D H.z σ)
    (hyr : c.yrLevel < c.levels.length) (hqw : osPosTotal c ≤ qWins)
    (hLv : ∀ l < c.levels.length, LvFacts c l)
    (hnamed : ∀ f ∈ osCalleeNames c, ∀ K, osKindOf f = some K → ∀ (args rets : List E)
      (L' : Layout), RegPtrs K.spec args (RegionL L') →
      (∀ rd, LowDef κ rd → MemL rd L' → K.Pre rd args rets) →
      CompleteAtO fs cert κ f L' args (Returns rets) (Bd.map (· f)))
    (hnamedT : ∀ Bk ∈ Bd, ∀ f ∈ osCalleeNames c, ∀ K, osKindOf f = some K → ∀ (args rets : List E)
      (L' : Layout), RegPtrs K.spec args (RegionL L') →
      (∀ rd, LowDef κ rd → MemL rd L' → K.Pre rd args rets) →
      CompleteAtDTBR fs cert κ f L' args (Returns rets) armXT (Bk f))
    (hlr : ∀ j < c.yrLevel, osResidualName (osLvA c j) ∈ osCalleeNames c → LrAtOq fs cert κ (osResidualName (osLvA c j)) (osLvA c j).logCols (osLvA c j).folds
      (osLvA c j).highBits (osLvA c j).queries (Bd.map (· (osResidualName (osLvA c j)))))
    (hffm : (osKindOf (foldFinalMsgName c.yrLog)).isSome = true) (hsf : SlowFacts c)
    (hls : ∀ j < c.yrLevel, osSlowName c (osLvA c j) ∈ osCalleeNames c →
      LsAtO fs cert κ (osSlowName c (osLvA c j)) (osLvA c j).queries (osLvA c j).prefixLen c.yrLog
        (osLvA c j).vanish (Bd.map (· (osSlowName c (osLvA c j)))))
    {Bk : FnId → ℕ} (hBk : Bk ∈ Bd) {c' : Call}
    (hc' : c' ∈ ((osTlA c).filterMap Main.Stmt.callS).map (Main.mkCall σ) ++
      (finFrames σ c).map (Main.mkCall σ))
    (hin : c' ∈ ((osBodyA c).filterMap (Stmt.callSF σ)).map (Main.mkCall σ)) (ht : c'.taken = true) :
    CompleteAtDTBR fs cert κ c'.f (osLkA c b0 H.own Lin) (c'.args.map σ) (Returns (c'.rets.map σ)) armXT
      (Bk c'.f) := by
  have hO := arm_rest_ok H hall hdo hfl hB hex hHV hyr hqw hLv hnamed hlr hffm hsf hls hc' hin ht
  obtain rfl : Bd = some Bk := hBk
  have hnm : ∀ K, osKindOf c'.f = some K → CompleteAtDTBR fs cert κ c'.f (osLkA c b0 H.own Lin) (c'.args.map σ)
      (Returns (c'.rets.map σ)) armXT (Bk c'.f) :=
    fun K hK ↦ os_kid_namedX hall hdo hfl hex hin ht hK (hnamedT Bk rfl c'.f (osKids_names hdo c' hin) K hK · · _)
  rcases List.mem_append.mp hc' with hc | hc
  · obtain ⟨K, hK⟩ := named_of_plain hB (fun s hs ↦ tl_sub_body hs) hc
    exact hnm K hK
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  rcases mem_finFrames hx with rfl | hiz | ⟨j, hj, rfl | rfl⟩
  · obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp hffm
    exact hnm K hK
  · exact hnm .iz (by rw [mkCall_f', hiz]; exact osKindOf_isZero)
  · have hjy : j < c.yrLevel := by simpa [Nat.min_eq_left hyr.le] using hj
    have hjl : j < c.levels.length := by omega
    refine hO.toB.toDTB.toR.monoN le_rfl fun _ _ hn _ ↦ armXT_of_not ?_
    rw [hn]
    show armExactS (osResidualName (osLvA c j)) = false
    have h := armExactS_lr ((hLv j hjl).2.2.1 hjy).1
    exact h
  · have hjy : j < c.yrLevel := by simpa [Nat.min_eq_left hyr.le] using hj
    refine hO.toB.toDTB.toR.monoN le_rfl fun _ _ hn _ ↦ armXT_of_not ?_
    rw [hn]
    show armExactS (osSlowName c (osLvA c j)) = false
    exact (hsf.2 j hjy).2.1

/-- **The frames after the levels are placed within a bound, frame `j` by trees of `armRestT H j`**: the closing
rounds' `opening_tail_round` by their honest nodes. -/
theorem arm_rest_okTI {Bd : Option (FnId → ℕ)} {c : OsCfg} {args : List E} {cur tabs : E}
    {xs : List E} {tgt inn res : E} {pt pt1 : List E}
    (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) {Lin : Layout} {b0 : ℕ} {σ : Val}
    (hall : ∀ rd, LowDef κ rd → MemL rd (osLkA c b0 H.own Lin) → ∃ σ',
      Whir.AllOk (osCR rd (fun _ _ _ ↦ True) (OsXOk κ (osLkA c b0 H.own Lin))) rd σ' (osBodyA c) ∧
        CallAg (osBodyA c) σ' σ)
    (hdo : ∀ s ∈ osBodyA c, DispOk σ s)
    (hfl : ∀ s ∈ osBodyA c, ∀ x fs a r, s = .dispatch x fs a r → fs.length < 2 ^ 64 - 1)
    (hB : (osBodyPre c).all bodyOkS = true)
    (hex : ∃ rd0, LowDef κ rd0 ∧ MemL rd0 (osLkA c b0 H.own Lin))
    (hHV : OsHelperVals c b0 tabs H.own H.D H.z σ)
    (hyr : c.yrLevel < c.levels.length) (hqw : osPosTotal c ≤ qWins)
    (hLv : ∀ l < c.levels.length, LvFacts c l)
    (hnamed : ∀ f ∈ osCalleeNames c, ∀ K, osKindOf f = some K → ∀ (args rets : List E)
      (L' : Layout), RegPtrs K.spec args (RegionL L') →
      (∀ rd, LowDef κ rd → MemL rd L' → K.Pre rd args rets) →
      CompleteAtO fs cert κ f L' args (Returns rets) (Bd.map (· f)))
    (hnamedT : ∀ Bk ∈ Bd, ∀ f ∈ osCalleeNames c, ∀ K, osKindOf f = some K → ∀ (args rets : List E)
      (L' : Layout), RegPtrs K.spec args (RegionL L') →
      (∀ rd, LowDef κ rd → MemL rd L' → K.Pre rd args rets) →
      CompleteAtDTBR fs cert κ f L' args (Returns rets) armXT (Bk f))
    (hnamedB : ∀ Bk ∈ Bd, ∀ f ∈ osCalleeNames c, (osKindOf f).isSome = true →
      TotalLe coreProgram fs f (fun _ ↦ Bk f))
    (hM : ∀ rd, LowDef κ rd → MemL rd (osLkA c b0 H.own Lin) → OsMemQ c b0 H.own cur tabs xs rd)
    (hNm : OsNamedA c b0 H.own cur tabs xs H.A0 H.sp H.msg H.tw σ)
    (hlr : ∀ j < c.yrLevel, osResidualName (osLvA c j) ∈ osCalleeNames c → LrAtOq fs cert κ (osResidualName (osLvA c j)) (osLvA c j).logCols (osLvA c j).folds
      (osLvA c j).highBits (osLvA c j).queries (Bd.map (· (osResidualName (osLvA c j)))))
    (hffm : (osKindOf (foldFinalMsgName c.yrLog)).isSome = true) (hsf : SlowFacts c)
    (hls : ∀ j < c.yrLevel, osSlowName c (osLvA c j) ∈ osCalleeNames c →
      LsAtO fs cert κ (osSlowName c (osLvA c j)) (osLvA c j).queries (osLvA c j).prefixLen c.yrLog
        (osLvA c j).vanish (Bd.map (· (osSlowName c (osLvA c j)))))
    {Bk : FnId → ℕ} (hBk : Bk ∈ Bd)
    (hin : ∀ c' ∈ ((osTlA c).filterMap Main.Stmt.callS).map (Main.mkCall σ) ++ (finFrames σ c).map (Main.mkCall σ),
      c' ∈ ((osBodyA c).filterMap (Stmt.callSF σ)).map (Main.mkCall σ))
    (j : ℕ) (hj : j < (((osTlA c).filterMap Main.Stmt.callS).map (Main.mkCall σ) ++
      (finFrames σ c).map (Main.mkCall σ)).length)
    (ht : ((((osTlA c).filterMap Main.Stmt.callS).map (Main.mkCall σ) ++
      (finFrames σ c).map (Main.mkCall σ))[j]).taken = true) :
    CompleteAtDTBR fs cert κ ((((osTlA c).filterMap Main.Stmt.callS).map (Main.mkCall σ) ++
        (finFrames σ c).map (Main.mkCall σ))[j]).f (osLkA c b0 H.own Lin)
      (((((osTlA c).filterMap Main.Stmt.callS).map (Main.mkCall σ) ++
        (finFrames σ c).map (Main.mkCall σ))[j]).args.map σ)
      (Returns (((((osTlA c).filterMap Main.Stmt.callS).map (Main.mkCall σ) ++
        (finFrames σ c).map (Main.mkCall σ))[j]).rets.map σ))
      (armRestT H j) (Bk ((((osTlA c).filterMap Main.Stmt.callS).map (Main.mkCall σ) ++
        (finFrames σ c).map (Main.mkCall σ))[j]).f) := by
  have hmem := List.getElem_mem hj
  have hX := arm_rest_okT H hall hdo hfl hB hex hHV hyr hqw hLv hnamed hnamedT hlr hffm hsf hls hBk hmem
    (hin _ hmem) ht
  obtain ⟨hlen, -⟩ := osTlA_callS c
  by_cases hjt : j < ((osTlA c).filterMap Main.Stmt.callS).length
  · -- a closing round
    have e : (((osTlA c).filterMap Main.Stmt.callS).map (Main.mkCall σ) ++ (finFrames σ c).map (Main.mkCall σ))[j] =
        Main.mkCall σ ((osTlA c).filterMap Main.Stmt.callS)[j] := by
      rw [List.getElem_append_left (by simpa using hjt), List.getElem_map]
    have hcb := hin _ hmem
    rw [e] at hX hcb ⊢
    have hmx : Main.mkCall σ ((osTlA c).filterMap Main.Stmt.callS)[j] ∈
        ((osTlA c).filterMap Main.Stmt.callS).map (Main.mkCall σ) := List.mem_map_of_mem (List.getElem_mem hjt)
    obtain ⟨K, hK⟩ := named_of_plain hB (fun s hs ↦ tl_sub_body hs) hmx
    set x := ((osTlA c).filterMap Main.Stmt.callS)[j] with hxd
    have hjy : j < c.yrLog := hlen ▸ hjt
    have hN := hNm.2 j hjy x (by rw [hxd]; exact List.getElem?_eq_getElem hjt)
    have hf : (Main.mkCall σ x).f = x.2.1 := mkCall_f' σ x
    have ha : (Main.mkCall σ x).args = x.2.2.1 := by obtain ⟨_ | _, _, _, _⟩ := x <;> rfl
    have hr : (Main.mkCall σ x).rets = x.2.2.2 := by obtain ⟨_ | _, _, _, _⟩ := x <;> rfl
    have hK' : ∀ t : Tree, t.name = (Main.mkCall σ x).f → osKindOf t.name = some K := fun t hn ↦ by rw [hn, hK]
    have hTl := hnamedB Bk hBk _ (osKids_names hdo _ hcb) (by rw [hK]; rfl)
    cases K with
    | tail =>
      rw [hf] at hK hTl
      rw [ha, hr, hf]
      exact (otr_kidT hK hN hM hTl).monoN le_rfl fun rd t hn ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩
    | _ =>
      exact hX.monoN le_rfl fun rd t hn h ↦ ⟨h, fun _ ↦ otrNodeT_of_kind (hK' t hn) (fun h ↦ by cases h) _ _⟩
  · -- `fold_final_msg`, `is_zero` and the residuals
    exact hX.monoN le_rfl fun rd t hn h ↦ ⟨h, fun hj' ↦ absurd (hlen ▸ hj') hjt⟩

end
end LeanVM.Guest.B1.Arm
