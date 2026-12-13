/-
  Guest.Functions.Tables.VerifyTablesComplete.AHList

  Callees with demands over a concatenation, and calls of one valuation reading one layout.
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.Lift

/-!
# Callees over a concatenation

`atAllD_append`, `outsOk_append`, `callsMatch_append`, `regionsOk_append`, `takenOuts_append`: callees
placed with demands, split at a prefix. `pure_outs`, `pure_calls`: calls of one
valuation reading one layout (`pureKidD`), all entered, return their returns and no layout, read that
layout, and match the frames of a valuation agreeing on their values.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Main (MemL RegionL)
open Common.Parameters

@[expose] public section

/-- A list of `n + 5` elements: `n`, then five. -/
theorem split5 {α : Type} (l : List α) (n : ℕ) (h : l.length = n + 5) :
    ∃ A a b c d e, l = A ++ [a, b, c, d, e] ∧ A.length = n := by
  have hd : (l.drop n).length = 5 := by simp [h]
  obtain ⟨a, b, c, d, e, hm⟩ : ∃ a b c d e, l.drop n = [a, b, c, d, e] := by
    rcases hx : l.drop n with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, t⟩⟩⟩⟩⟩⟩ <;> rw [hx] at hd <;>
      simp at hd
    exact ⟨a, b, c, d, e, rfl⟩
  exact ⟨l.take n, a, b, c, d, e, by rw [← hm, List.take_append_drop], by simp [h]⟩

theorem getLastD_snoc {α : Type} (l : List α) (a d : α) : (l ++ [a]).getLastD d = a := by
  simp [List.getLastD_eq_getLast?]

theorem atAllD_append : ∀ (pre : List ℕ) (A T : List KidDem) (fA fT : List ℕ) (dA dT : List Main.Layout),
    fA.length = A.length → dA.length = A.length →
    atAllD pre (A ++ T) (fA ++ fT) (dA ++ dT) = atAllD pre A fA dA ++ atAllD (pre ++ fA) T fT dT
  | pre, [], T, [], fT, [], dT, _, _ => by simp [atAllD]
  | pre, k :: A, T, p :: fA, fT, d :: dA, dT, h1, h2 => by
    simp only [List.cons_append, atAllD]
    rw [atAllD_append (pre ++ [p]) A T fA fT dA dT (by simpa using h1) (by simpa using h2)]
    simp
  | _, [], _, _ :: _, _, _, _, h1, _ => by simp at h1
  | _, [], _, [], _, _ :: _, _, _, h2 => by simp at h2
  | _, _ :: _, _, [], _, _, _, h1, _ => by simp at h1
  | _, _ :: _, _, _ :: _, _, [], _, _, h2 => by simp at h2

theorem outsOk_append : ∀ (A T : List Kid) (oA oT : List (List E × Main.Layout)), oA.length = A.length →
    (OutsOk (A ++ T) (oA ++ oT) ↔ OutsOk A oA ∧ OutsOk T oT)
  | [], _, [], _, _ => by simp [OutsOk]
  | _ :: A, T, _ :: oA, oT, h => by
    simp only [List.cons_append, OutsOk, outsOk_append A T oA oT (by simpa using h), and_assoc]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

theorem callsMatch_append {σ : Val} : ∀ {cA cT : List Call} {kA kT : List Kid} {oA oT : List (List E × Main.Layout)},
    CallsMatch σ cA kA oA → CallsMatch σ cT kT oT → CallsMatch σ (cA ++ cT) (kA ++ kT) (oA ++ oT)
  | [], _, [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, _ :: _, _, ⟨h1, h2, h3, h⟩, h' => ⟨h1, h2, h3, callsMatch_append h h'⟩
  | [], _, _ :: _, _, _, _, h, _ => h.elim
  | [], _, [], _, _ :: _, _, h, _ => h.elim
  | _ :: _, _, [], _, _, _, h, _ => h.elim
  | _ :: _, _, _ :: _, _, [], _, h, _ => h.elim

theorem regionsOk_dmono {R : ℕ → Prop} : ∀ {D1 D2 : ℕ → Prop} {ks : List Kid} {os : List (List E × Main.Layout)},
    (∀ i, D1 i → D2 i) → RegionsOk R D1 ks os → RegionsOk R D2 ks os
  | _, _, _ :: _, _ :: _, hD, ⟨h, hs⟩ => ⟨fun ht i hi ↦ (h ht i hi).imp_right (hD i),
      regionsOk_dmono (fun i hi ↦ hi.imp_left (hD i)) hs⟩
  | _, _, [], _, _, _ => trivial
  | _, _, _ :: _, [], _, _ => trivial

theorem regionsOk_append {R : ℕ → Prop} : ∀ {D : ℕ → Prop} {A T : List Kid} {oA oT : List (List E × Main.Layout)},
    oA.length = A.length → RegionsOk R D A oA → RegionsOk R (fun i ↦ D i ∨ outRegion A oA i) T oT →
    RegionsOk R D (A ++ T) (oA ++ oT)
  | _, [], _, [], _, _, _, h => regionsOk_dmono (fun _ hi ↦ hi.elim id fun h ↦ False.elim h) h
  | _, _ :: _, _, _ :: _, _, hl, ⟨h, hs⟩, h' => ⟨h, regionsOk_append (by simpa using hl) hs
      (regionsOk_dmono (fun _ hi ↦ by
        simp only [outRegion] at hi
        tauto) h')⟩
  | _, [], _, _ :: _, _, hl, _, _ => by simp at hl
  | _, _ :: _, _, [], _, hl, _, _ => by simp at hl

theorem takenOuts_append : ∀ (A T : List Kid) (oA oT : List (List E × Main.Layout)), oA.length = A.length →
    takenOuts (A ++ T) (oA ++ oT) = takenOuts A oA ++ takenOuts T oT
  | [], _, [], _, _ => rfl
  | _ :: A, T, _ :: oA, oT, h => by
    simp only [List.cons_append, takenOuts, takenOuts_append A T oA oT (by simpa using h), List.append_assoc]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

theorem kid_lins_append (A T : List Kid) : Kid.lins (A ++ T) = Kid.lins A ++ Kid.lins T := by
  simp [Kid.lins]

/-- Callees returning no layout return nothing to read. -/
theorem takenOuts_nil2 : ∀ (ks : List Kid) (outs : List (List E × Main.Layout)), (∀ o ∈ outs, o.2 = []) →
    takenOuts ks outs = []
  | _ :: ks, o :: os, h => by
    simp only [takenOuts, h o List.mem_cons_self, ite_self, List.nil_append]
    exact takenOuts_nil2 ks os fun o' ho ↦ h o' (List.mem_cons_of_mem _ ho)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl

theorem outRegion_nil2 : ∀ (ks : List Kid) (outs : List (List E × Main.Layout)), (∀ o ∈ outs, o.2 = []) →
    ∀ i, ¬ outRegion ks outs i
  | _ :: ks, o :: os, h, i, hi => by
    rcases hi with ⟨-, q, hq, -⟩ | hi
    · rw [h o List.mem_cons_self] at hq; cases hq
    · exact outRegion_nil2 ks os (fun o' ho ↦ h o' (List.mem_cons_of_mem _ ho)) i hi
  | [], _, _, _, hi => hi
  | _ :: _, [], _, _, hi => hi

/-- A cell of the entered callees' returned layouts is in their buffers. -/
theorem outRegion_of_takenOuts : ∀ (ks : List Kid) (outs : List (List E × Main.Layout)) (i : ℕ),
    RegionL (takenOuts ks outs) i → outRegion ks outs i
  | k :: ks, o :: os, i, ⟨q, hq, h⟩ => by
    simp only [takenOuts, List.mem_append] at hq
    rcases hq with hq | hq
    · by_cases ht : k.taken = true
      · simp only [ht, ↓reduceIte] at hq
        exact Or.inl ⟨ht, q, hq, h⟩
      · simp [ht] at hq
    · exact Or.inr (outRegion_of_takenOuts ks os i ⟨q, hq, h⟩)
  | [], _, _, ⟨_, hq, _⟩ => by simp [takenOuts] at hq
  | _ :: _, [], _, ⟨_, hq, _⟩ => by simp [takenOuts] at hq

/-! ## The tail rounds' data -/

/-- Callees' data with the same tail rounds' data give the same tail rounds' states and claims. -/
theorem VtKidsIn.tailSC_congr {D D' : VtKidsIn} (h1 : D.S1 = D'.S1) (h2 : D.cl1 = D'.cl1) (h3 : D.ws = D'.ws) :
    ∀ k, D.tailSC k = D'.tailSC k
  | 0 => by simp only [VtKidsIn.tailSC, h1, h2]
  | k + 1 => by simp only [VtKidsIn.tailSC, VtKidsIn.c0, VtKidsIn.c2, tailSC_congr h1 h2 h3 k, h3]

theorem VtKidsIn.tailSq_congr {D D' : VtKidsIn} (h1 : D.S1 = D'.S1) (h2 : D.cl1 = D'.cl1) (h3 : D.ws = D'.ws)
    (k : ℕ) : D.tailSq k = D'.tailSq k := by
  simp only [VtKidsIn.tailSq, VtKidsIn.c0, VtKidsIn.c2, VtKidsIn.tailSC_congr h1 h2 h3 k, h3]

/-! ## Calls of one valuation -/

/-- **Entered calls of one valuation**: they return their returns and no layout, and read `L`. -/
theorem pure_outs {σS : Val} {L : Main.Layout} : ∀ (cs : List Call) (pre fps : List ℕ) (dems : List Main.Layout)
    (outs : List (List E × Main.Layout)), fps.length = cs.length → dems.length = cs.length →
    (∀ c ∈ cs, c.taken = true) → OutsOk (atAllD pre (cs.map (pureKidD σS L)) fps dems) outs →
    outs = cs.map (fun c ↦ (c.rets.map σS, [])) ∧
      ∀ k ∈ atAllD pre (cs.map (pureKidD σS L)) fps dems, k.Lin = L ∧ k.taken = true
  | [], _, [], [], [], _, _, _, _ => ⟨rfl, fun _ hk ↦ by simp [atAllD] at hk⟩
  | c :: cs, pre, p :: fps, d :: dems, o :: outs, h1, h2, ht, h => by
    obtain ⟨ho, hs⟩ := h
    have htc : c.taken = true := ht c List.mem_cons_self
    obtain ⟨⟨e1, e2⟩, rfl⟩ := ho htc
    obtain ⟨ih1, ih2⟩ := pure_outs cs (pre ++ [p]) fps dems outs (by simpa using h1) (by simpa using h2)
      (fun c' hc ↦ ht c' (List.mem_cons_of_mem _ hc)) hs
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [List.map_cons, ← ih1, ← e1, ← e2]
    · simp only [List.map_cons, atAllD, List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact ⟨show L ++ cond c.taken [] [] = L by rw [htc]; exact List.append_nil L, htc⟩
      · exact ih2 k hk
  | [], _, [], [], _ :: _, _, _, _, h => by simp [atAllD, OutsOk] at h
  | _ :: _, _, [], _, _, h1, _, _, _ => by simp at h1
  | _ :: _, _, _ :: _, [], _, _, h2, _, _ => by simp at h2
  | _ :: _, _, _ :: _, _ :: _, [], _, _, _, h => by simp [atAllD, OutsOk] at h
  | [], _, _ :: _, _, _, h1, _, _, _ => by simp at h1
  | [], _, [], _ :: _, _, _, h2, _, _ => by simp at h2

/-- **Calls of one valuation match the frames** of a valuation agreeing on their values. -/
theorem pure_calls {σ σS : Val} {L : Main.Layout} : ∀ (cs : List Call) (pre fps : List ℕ) (dems : List Main.Layout),
    fps.length = cs.length → dems.length = cs.length →
    (∀ c ∈ cs, c.args.map σ = c.args.map σS ∧ c.rets.map σ = c.rets.map σS) →
    CallsMatch σ cs (atAllD pre (cs.map (pureKidD σS L)) fps dems) (cs.map fun c ↦ (c.rets.map σS, []))
  | [], _, [], [], _, _, _ => trivial
  | c :: cs, pre, _ :: fps, _ :: dems, h1, h2, h => by
    have hc := h c List.mem_cons_self
    exact ⟨rfl, rfl, fun _ ↦ hc, pure_calls cs _ fps dems (by simpa using h1) (by simpa using h2)
      fun c' hc' ↦ h c' (List.mem_cons_of_mem _ hc')⟩
  | _ :: _, _, [], _, h1, _, _ => by simp at h1
  | _ :: _, _, _ :: _, [], _, h2, _ => by simp at h2
  | [], _, _ :: _, _, h1, _, _ => by simp at h1
  | [], _, [], _ :: _, _, h2, _ => by simp at h2

/-- A flat body without conditional calls enters every call. -/
theorem flatCalls_taken {σ : Val} : ∀ {pre : List Stmt}, pre.all notCallIfB = true →
    ∀ c ∈ flatCalls pre σ, c.taken = true
  | [], _, _, hc => by simp [flatCalls] at hc
  | s :: pre, h, c, hc => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := flatCalls_taken (σ := σ) h.2
    unfold flatCalls at hc ih
    rw [List.filterMap_cons] at hc
    cases s with
    | call f a r =>
      simp only [Stmt.callSF, Main.Stmt.callS, List.map_cons, List.mem_cons] at hc
      rcases hc with rfl | hc
      · rfl
      · exact ih c hc
    | callIf => simp [notCallIfB] at h
    | dispatch x fs' a r =>
      simp only [Stmt.callSF, List.map_cons, List.mem_cons] at hc
      rcases hc with rfl | hc
      · rfl
      · exact ih c hc
    | _ => exact ih c (by simpa [Stmt.callSF, Main.Stmt.callS] using hc)

end
end LeanVM.Guest.Functions.Tables
