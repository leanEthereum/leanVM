/-
  Guest.Functions.KeccakGkr.VkCS1

  Callees' words as slices of a memory's entries.
-/

module

public import Guest.Functions.Common.DemandsO
public import Guest.Functions.KeccakGkr.LoopRuns

/-!
# Slices of entries

`InL L q`: the words `q.2` at `q.1` are a slice of an entry of `L`; a memory holding `L` holds
them (`InL.reads`), and their cells are `L`'s (`InL.region`). `atAllO_lins`: callees with demands
(`atAllO`), all entered, whose words are slices of a layout `Ls` or of the earlier callees'
results, are in memory and read within `Ls`'s region and those results' (`RegionsOk`).
`outsOk_atAllO`: each callee's `Out` from `OutsOk`.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open LeanVM.Guest.Functions.VerifySub (ptr loadHolds_ptr_add)
open Common.Parameters

@[expose] public section

/-- The words `q.2` at `q.1` are a slice of an entry of `L`. -/
def InL (L : Layout) (q : ℕ × List E) : Prop :=
  ∃ a pre post, (a, pre ++ q.2 ++ post) ∈ L ∧ a + pre.length = q.1

theorem InL.of_eq {L : Layout} {q : ℕ × List E} {a : ℕ} {ws pre post : List E} (hq : (a, ws) ∈ L)
    (he : ws = pre ++ q.2 ++ post) (ha : a + pre.length = q.1) : InL L q :=
  ⟨a, pre, post, he ▸ hq, ha⟩

theorem InL.of_mem {L : Layout} {q : ℕ × List E} (hq : q ∈ L) : InL L q :=
  InL.of_eq (pre := []) (post := []) hq (by simp) (by simp)

theorem InL.mono {L L' : Layout} {q : ℕ × List E} (h : InL L q) (hs : ∀ r ∈ L, r ∈ L') : InL L' q :=
  let ⟨a, pre, post, hq, ha⟩ := h
  ⟨a, pre, post, hs _ hq, ha⟩

theorem InL.reads {rd : Reader} {L : Layout} {q : ℕ × List E} (h : InL L q) (hm : MemL rd L) :
    ReadsAt rd (ofK (addressOfIndex q.1)) q.2 := by
  obtain ⟨a, pre, post, hq, ha⟩ := h
  intro k hk
  have hl := hm _ hq (pre.length + k) (by simp; omega)
  have e : (pre ++ q.2 ++ post)[pre.length + k]'(by simp; omega) = q.2[k] := by
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    simp
  rw [← ha]
  exact loadHolds_ptr_add.mpr (by rw [← e]; exact hl)

theorem InL.region {L : Layout} {q : ℕ × List E} (h : InL L q) {x : ℕ} (hx : RegionL [q] x) :
    RegionL L x := by
  obtain ⟨a, pre, post, hq, ha⟩ := h
  obtain ⟨r, hr, h1, h2⟩ := hx
  simp only [List.mem_singleton] at hr
  subst hr
  exact ⟨_, hq, by omega, by simp; omega⟩

/-- An entered callee list's results are among its returned layouts. -/
theorem mem_takenOuts : ∀ {ks : List Kid} {os : List (List E × Layout)}, (∀ k ∈ ks, k.taken = true) →
    ks.length = os.length → ∀ o ∈ os, ∀ q ∈ o.2, q ∈ takenOuts ks os
  | k :: ks, o' :: os, ht, hl, o, ho, q, hq => by
    simp only [takenOuts, ht k (List.mem_cons_self ..), ↓reduceIte, List.mem_append]
    rcases List.mem_cons.mp ho with rfl | ho
    · exact Or.inl hq
    · exact Or.inr (mem_takenOuts (fun k hk => ht k (List.mem_cons_of_mem _ hk)) (by simpa using hl) o ho q hq)
  | [], [], _, _, o, ho, _, _ => by simp at ho
  | [], _ :: _, _, hl, _, _, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _, _, _ => by simp at hl

theorem taken_atAllO : ∀ (pre : List ℕ) (po : List (List E × Layout)) (pd : List Layout) (ks : List KidO)
    (fps : List ℕ) (outs : List (List E × Layout)) (dems : List Layout), (∀ k ∈ ks, k.taken = true) →
    ∀ k ∈ atAllO pre po pd ks fps outs dems, k.taken = true
  | pre, po, pd, k :: ks, p :: ps, o :: os, d :: ds, ht, k', hk' => by
    simp only [atAllO, List.mem_cons] at hk'
    rcases hk' with rfl | hk'
    · exact ht k (List.mem_cons_self ..)
    · exact taken_atAllO _ _ _ ks ps os ds (fun k hk => ht k (List.mem_cons_of_mem _ hk)) k' hk'
  | _, _, _, [], _, _, _, _, _, hk' => by simp [atAllO] at hk'
  | _, _, _, _ :: _, [], _, _, _, _, hk' => by simp [atAllO] at hk'
  | _, _, _, _ :: _, _ :: _, [], _, _, _, hk' => by simp [atAllO] at hk'
  | _, _, _, _ :: _, _ :: _, _ :: _, [], _, _, hk' => by simp [atAllO] at hk'

theorem take_succ_cons_fp {α : Type} (p : α) (ps : List α) (i : ℕ) :
    [p] ++ ps.take (i + 1) = (p :: ps).take (i + 1 + 1) := by simp

/-- **Each callee's `Out` on its results.** -/
theorem outsOk_atAllO : ∀ (pre : List ℕ) (po : List (List E × Layout)) (pd : List Layout) (ks : List KidO)
    (fps : List ℕ) (outs : List (List E × Layout)) (dems : List Layout),
    OutsOk (atAllO pre po pd ks fps outs dems) outs → ∀ i (hi : i < ks.length) (_hf : i < fps.length)
      (ho : i < outs.length) (hd : i < dems.length), ks[i].taken = true →
      ks[i].Out (pre ++ fps.take (i + 1)) outs[i].1 outs[i].2 dems[i]
  | pre, po, pd, k :: ks, p :: ps, o :: os, d :: ds, h, i, hi, hf, ho, hd, ht => by
    simp only [atAllO, OutsOk, KidO.at] at h
    rcases i with _ | i
    · simpa using h.1 ht
    · have := outsOk_atAllO _ _ _ ks ps os ds h.2 i (by simpa using hi) (by simpa using hf)
        (by simpa using ho) (by simpa using hd) (by simpa using ht)
      simpa [List.append_assoc] using this
  | _, _, _, [], _, _, _, _, _, hi, _, _, _, _ => by simp at hi
  | _, _, _, _ :: _, [], _, _, _, _, _, hf, _, _, _ => by simp at hf
  | _, _, _, _ :: _, _ :: _, [], _, _, _, _, _, ho, _, _ => by simp at ho
  | _, _, _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, hd, _ => by simp at hd

/-- **Entered callees reading slices of `Ls` or of the earlier results**: their words are in
memory, within `Ls`'s region `R` and the earlier results' (`RegionsOk`). -/
theorem atAllO_lins {rd : Reader} {R : ℕ → Prop} {Ls : Layout} (hm : MemL rd Ls)
    (hR : ∀ x, RegionL Ls x → R x) :
    ∀ (pre : List ℕ) (po : List (List E × Layout)) (pd : List Layout) (ks : List KidO) (fps : List ℕ)
      (outs : List (List E × Layout)) (dems : List Layout) (Dacc : ℕ → Prop),
      fps.length = ks.length → outs.length = ks.length → ∀ (_hd : dems.length = ks.length),
      (∀ k ∈ ks, k.taken = true) → (∀ o ∈ po, ∀ x, RegionL o.2 x → Dacc x) → (∀ o ∈ po ++ outs, MemL rd o.2) →
      (∀ i (hi : i < ks.length), ∀ q ∈ ks[i].Lin (pre ++ fps.take (i + 1)) (po ++ outs.take i)
          (pd ++ dems.take i) ++ dems[i]'(by omega),
        InL Ls q ∨ ∃ o ∈ po ++ outs.take i, InL o.2 q) →
      MemL rd (Kid.lins (atAllO pre po pd ks fps outs dems)) ∧
        RegionsOk R Dacc (atAllO pre po pd ks fps outs dems) outs
  | pre, po, pd, k :: ks, p :: ps, o :: os, d :: ds, Dacc, hf, ho, hd, ht, hD, hmo, hk => by
    have hkt : k.taken = true := ht k (List.mem_cons_self ..)
    have hk0 := hk 0 (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, List.append_nil, List.take_succ_cons] at hk0
    have head : ∀ q ∈ k.Lin (pre ++ [p]) po pd ++ d,
        ReadsAt rd (ofK (addressOfIndex q.1)) q.2 ∧ ∀ x, RegionL [q] x → R x ∨ Dacc x := by
      intro q hq
      rcases hk0 q (by simpa using hq) with h | ⟨o', ho', h⟩
      · exact ⟨h.reads hm, fun x hx => Or.inl (hR x (h.region hx))⟩
      · exact ⟨h.reads (hmo o' (List.mem_append_left _ ho')), fun x hx => Or.inr (hD o' ho' x (h.region hx))⟩
    obtain ⟨hL, hRg⟩ := atAllO_lins hm hR (pre ++ [p]) (po ++ [o]) (pd ++ [d]) ks ps os ds
      (fun x => Dacc x ∨ (k.taken = true ∧ RegionL o.2 x)) (by simpa using hf) (by simpa using ho)
      (by simpa using hd) (fun k hk => ht k (List.mem_cons_of_mem _ hk))
      (fun o' ho' x hx => by
        rcases List.mem_append.mp ho' with ho' | ho'
        · exact Or.inl (hD o' ho' x hx)
        · simp only [List.mem_singleton] at ho'
          subst ho'
          exact Or.inr ⟨hkt, hx⟩)
      (fun o' ho' => hmo o' (by simp only [List.mem_append, List.mem_cons] at ho' ⊢; tauto))
      (fun i hi q hq => by
        have := hk (i + 1) (by simpa using hi) q (by
          simpa [List.append_assoc, List.take_succ_cons] using hq)
        simpa [List.append_assoc, List.take_succ_cons] using this)
    refine ⟨?_, ?_⟩
    · simp only [atAllO, Kid.lins, List.flatMap_cons, KidO.at] at hL ⊢
      exact Main.memL_append.mpr ⟨fun q hq => (head q hq).1, hL⟩
    · simp only [atAllO, RegionsOk, KidO.at]
      exact ⟨fun _ x ⟨q, hq, hx⟩ => (head q hq).2 x ⟨q, List.mem_singleton_self _, hx⟩, hRg⟩
  | _, _, _, [], _, _, _, _, _, _, _, _, _, _, _ =>
    ⟨fun q hq => by simp [atAllO, Kid.lins] at hq, by simp [atAllO, RegionsOk]⟩
  | _, _, _, _ :: _, [], _, _, _, hf, _, _, _, _, _, _ => by simp at hf
  | _, _, _, _ :: _, _ :: _, [], _, _, _, ho, _, _, _, _, _ => by simp at ho
  | _, _, _, _ :: _, _ :: _, _ :: _, [], _, _, _, hd, _, _, _, _ => by simp at hd

end
end LeanVM.Guest.Functions
