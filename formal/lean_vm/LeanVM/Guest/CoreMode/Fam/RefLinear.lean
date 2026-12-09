/-
  LeanVM.Guest.CoreMode.Fam.RefLinear

  The re-tokening pass continues each step at most once (`linear_flow`), on a program using its tokens affinely
  whose heap cells are each read at most once.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefOrder
public import LeanVM.Guest.Memory.RetokScope
public import LeanVM.Guest.Memory.RetokAffine
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Tactic.Abel

/-!
# Each step continued once

The pass moves creators between holders: a node's defined token values not yet consumed (`avail`), and the heap's
cells stored and not yet read (`pool`). A `KECCAK`'s `more` output brings a new creator, the count; a linked
`KECCAK` consumes its token's; a copy, a call's arguments and returns, a store and a read move one holder's creator
to another; a node's unconsumed values are dropped at its end. So, on an affine path (`PathAff`) whose heap reads
each cell at most once, the consumed creators, the returned tokens' and the pool's at the end lie, as a multiset,
within the parameters' and the pool's at the start and the counts created (`Lin1`, `evs_lin`). At the root nothing
comes in: the consumed creators are distinct counts, so no two linked occurrences continue the same creator
(`linear_flow`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-! ## Holders -/

/-- The creator a linked occurrence continues. -/
def linkCr (x : B2C.KOcc × (V → ℕ)) : Option ℕ := if x.1.flags.linked = true then some (x.2 x.1.tok) else none

/-- The creators a tree with creators continues, in occurrence order. -/
noncomputable def consOf (P : Core.Program) (c : CTree) : List ℕ := (cOccs P c).filterMap linkCr

/-- The addresses `L` stores at. -/
def storeAddrs (L : List TokAcc) : List K := (L.filter fun a => a.1 = true).map Prod.snd

/-- **The heap's pool**: the creators of the cells `L` stored and did not read. -/
def pool (H : K → Option ℕ) (L : List TokAcc) : List ℕ :=
  ((storeAddrs L).filter fun A => (false, A) ∉ L).map fun A => (H A).getD 0

/-- **A node's holders**: the creators of its defined token values `D` not consumed (`U`). -/
def avail (m : V → Option ℕ) (D U : List V) : List ℕ := (D.filter fun v => v ∉ U).map (crOf m)

/-- The entries of `cs` at the indices from `k` that `b` selects. -/
def selB (b : ℕ → Bool) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | k, c :: cs => (if b k = true then [c] else []) ++ selB b (k + 1) cs

/-! ## Lists -/

section Lists

theorem filterMap_inj {α β : Type} {g : α → Option β} : ∀ {L : List α}, (L.filterMap g).Nodup →
    ∀ {j j' : ℕ} {w : β}, (L[j]?).bind g = some w → (L[j']?).bind g = some w → j = j'
  | [], _, j, j', w, h, _ => by simp at h
  | x :: L, hn, j, j', w, h, h' => by
      have hmem : ∀ k : ℕ, (L[k]?).bind g = some w → w ∈ L.filterMap g := fun k hk => by
        cases hk' : L[k]? with
        | none => rw [hk'] at hk; cases hk
        | some y => rw [hk', Option.bind_some] at hk; exact List.mem_filterMap.mpr ⟨y, List.mem_of_getElem? hk', hk⟩
      have hn' : (L.filterMap g).Nodup := by
        cases hx : g x with
        | none => simpa [List.filterMap_cons, hx] using hn
        | some b => simp only [List.filterMap_cons, hx] at hn; exact (List.nodup_cons.mp hn).2
      cases j with
      | zero =>
        cases j' with
        | zero => rfl
        | succ j' =>
          simp only [List.getElem?_cons_zero, Option.bind_some] at h
          simp only [List.getElem?_cons_succ] at h'
          simp only [List.filterMap_cons, h] at hn
          exact absurd (hmem j' h') (List.nodup_cons.mp hn).1
      | succ j =>
        cases j' with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.bind_some] at h'
          simp only [List.getElem?_cons_succ] at h
          simp only [List.filterMap_cons, h'] at hn
          exact absurd (hmem j h) (List.nodup_cons.mp hn).1
        | succ j' =>
          simp only [List.getElem?_cons_succ] at h h'
          rw [filterMap_inj hn' h h']

theorem filter_map_of_map_eq {α β γ : Type} {p : α → Bool} {q : β → Bool} {g : α → γ} {h : β → γ} :
    ∀ {xs : List α} {ys : List β}, xs.map p = ys.map q → xs.map g = ys.map h →
      (xs.filter p).map g = (ys.filter q).map h
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, h1, h2 => by
      simp only [List.map_cons, List.cons.injEq] at h1 h2
      rw [List.filter_cons, List.filter_cons, h1.1]
      split
      · rw [List.map_cons, List.map_cons, h2.1, filter_map_of_map_eq h1.2 h2.2]
      · exact filter_map_of_map_eq h1.2 h2.2
  | [], _ :: _, h1, _ => by simp at h1
  | _ :: _, [], h1, _ => by simp at h1

theorem mem_storeAddrs {A : K} {L : List TokAcc} : A ∈ storeAddrs L ↔ (true, A) ∈ L := by
  simp only [storeAddrs, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨b, B⟩, ⟨h, rfl⟩, rfl⟩; exact h
  · intro h; exact ⟨(true, A), ⟨h, rfl⟩, rfl⟩

theorem accsOk_read_stored : ∀ {L0 L : List TokAcc} {A : K}, AccsOk L0 L → (false, A) ∈ L → (true, A) ∈ L0 ++ L
  | _, [], _, _, h => (List.not_mem_nil h).elim
  | L0, a :: L, A, h, hm => by
      rcases List.mem_cons.mp hm with rfl | hm
      · have := h.1
        simp only [Bool.false_eq_true, ↓reduceIte] at this
        exact List.mem_append_left _ this
      · have := accsOk_read_stored h.2 hm
        simpa [List.append_assoc] using this

theorem storeAddrs_nodup : ∀ {L0 L : List TokAcc}, AccsOk L0 L → (storeAddrs L0).Nodup →
    (storeAddrs (L0 ++ L)).Nodup
  | _, [], _, h0 => by simpa using h0
  | L0, a :: L, h, h0 => by
      have h1 : (storeAddrs (L0 ++ [a])).Nodup := by
        by_cases ha : a.1 = true
        · have hs : (true, a.2) ∉ L0 := by have := h.1; simp only [ha, ↓reduceIte] at this; exact this
          have e : storeAddrs (L0 ++ [a]) = storeAddrs L0 ++ [a.2] := by simp [storeAddrs, ha]
          rw [e, List.nodup_append]
          refine ⟨h0, List.nodup_singleton _, fun x hx y hy => ?_⟩
          rw [List.mem_singleton] at hy
          subst hy
          rintro rfl
          exact hs (mem_storeAddrs.mp hx)
        · have e : storeAddrs (L0 ++ [a]) = storeAddrs L0 := by simp [storeAddrs, ha]
          rw [e]; exact h0
      have := storeAddrs_nodup h.2 h1
      simpa [List.append_assoc] using this

/-- A store at a cell not stored or read before adds its creator to the pool. -/
theorem pool_store {H : K → Option ℕ} {L : List TokAcc} {A : K} {c : ℕ} (hs : (true, A) ∉ L)
    (hr : (false, A) ∉ L) : (↑(pool (setK H A c) (L ++ [(true, A)])) : Multiset ℕ) = c ::ₘ ↑(pool H L) := by
  have e1 : storeAddrs (L ++ [(true, A)]) = storeAddrs L ++ [A] := by simp [storeAddrs]
  unfold pool
  rw [e1, List.filter_append, List.map_append]
  have e2 : ((storeAddrs L).filter fun B => (false, B) ∉ L ++ [(true, A)]) =
      (storeAddrs L).filter fun B => (false, B) ∉ L := List.filter_congr fun B _ => by simp
  have e3 : ([A].filter fun B => (false, B) ∉ L ++ [(true, A)]) = [A] := by simp [hr]
  rw [e2, e3]
  have e4 : ((storeAddrs L).filter fun B => (false, B) ∉ L).map (fun B => (setK H A c B).getD 0) =
      ((storeAddrs L).filter fun B => (false, B) ∉ L).map (fun B => (H B).getD 0) := by
    refine List.map_congr_left fun B hB => ?_
    have hBA : B ≠ A := fun e => hs (e ▸ mem_storeAddrs.mp (List.mem_filter.mp hB).1)
    simp [setK, hBA]
  rw [e4]
  simp only [List.map_cons, List.map_nil, setK, ↓reduceIte, Option.getD_some]
  rw [Multiset.cons_coe, Multiset.coe_eq_coe]
  exact List.perm_append_singleton _ _

/-- A read of a cell stored and not read before takes its creator from the pool. -/
theorem pool_read {H : K → Option ℕ} {L : List TokAcc} {A : K} (hN : (storeAddrs L).Nodup) (hs : (true, A) ∈ L)
    (hr : (false, A) ∉ L) :
    (↑(pool H L) : Multiset ℕ) = (H A).getD 0 ::ₘ ↑(pool H (L ++ [(false, A)])) := by
  unfold pool
  have hA : A ∈ (storeAddrs L).filter fun B => (false, B) ∉ L :=
    List.mem_filter.mpr ⟨mem_storeAddrs.mpr hs, by simpa using hr⟩
  have hnd : ((storeAddrs L).filter fun B => (false, B) ∉ L).Nodup := hN.filter _
  have e : ((storeAddrs (L ++ [(false, A)])).filter fun B => (false, B) ∉ L ++ [(false, A)]) =
      ((storeAddrs L).filter fun B => (false, B) ∉ L).erase A := by
    have e0 : storeAddrs (L ++ [(false, A)]) = storeAddrs L := by simp [storeAddrs]
    rw [e0, hnd.erase_eq_filter, List.filter_filter]
    refine List.filter_congr fun B _ => ?_
    by_cases hB : B = A
    · subst hB; simp
    · simp [hB]
  rw [e, Multiset.cons_coe, Multiset.coe_eq_coe]
  exact (List.perm_cons_erase hA).map _

theorem avail_split {m : V → Option ℕ} {D U W : List V} (hD : D.Nodup) (hW : W.Nodup)
    (h : ∀ w ∈ W, w ∈ D ∧ w ∉ U) :
    (↑(avail m D U) : Multiset ℕ) = ↑(W.map (crOf m)) + ↑(avail m D (U ++ W)) := by
  unfold avail
  rw [Multiset.coe_add, Multiset.coe_eq_coe, ← List.map_append]
  refine List.Perm.map _ ?_
  have hF : (D.filter fun v => v ∉ U).Nodup := hD.filter _
  have p1 := List.filter_append_perm (fun v => decide (v ∈ W)) (D.filter fun v => v ∉ U)
  have p2 : ((D.filter fun v => v ∉ U).filter fun v => decide (v ∈ W)).Perm W :=
    (List.perm_ext_iff_of_nodup (hF.filter _) hW).mpr fun a => by
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h' => h'.2, fun h' => ⟨⟨(h a h').1, (h a h').2⟩, h'⟩⟩
  have e3 : ((D.filter fun v => v ∉ U).filter fun v => !decide (v ∈ W)) = D.filter fun v => v ∉ U ++ W := by
    rw [List.filter_filter]
    refine List.filter_congr fun v _ => ?_
    by_cases h1 : v ∈ U <;> by_cases h2 : v ∈ W <;> simp [h1, h2]
  rw [e3] at p1
  exact p1.symm.trans (p2.append_right _)

theorem avail_congr {m m' : V → Option ℕ} {D U : List V} (h : ∀ v ∈ D, m' v = m v) :
    avail m' D U = avail m D U := by
  unfold avail
  refine List.map_congr_left fun v hv => ?_
  rw [crOf, crOf, h v (List.mem_filter.mp hv).1]

theorem avail_append {m : V → Option ℕ} {D R U : List V} (h : ∀ r ∈ R, r ∉ U) :
    avail m (D ++ R) U = avail m D U ++ R.map (crOf m) := by
  unfold avail
  rw [List.filter_append, List.map_append]
  congr 2
  exact List.filter_eq_self.mpr fun r hr => by simpa using h r hr

theorem avail_mono {m : V → Option ℕ} {D U W : List V} :
    (↑(avail m D (U ++ W)) : Multiset ℕ) ≤ ↑(avail m D U) := by
  unfold avail
  refine Multiset.coe_le.mpr ((List.monotone_filter_right D fun v hv => ?_).map _).subperm
  simp only [decide_eq_true_eq, List.mem_append, not_or] at hv ⊢
  exact hv.1

/-- The returned token values' creators: those of the callee's returns its return kinds select. -/
theorem setVs_filter {tkf : V → Bool} {b : ℕ → Bool} :
    ∀ {rets : List V} {rc : List ℕ} {m : V → Option ℕ} {k : ℕ}, (rets.filter tkf).Nodup → rc.length = rets.length →
      rets.map tkf = (List.range' k rets.length).map b →
      (rets.filter tkf).map (crOf (setVs m rets rc)) = selB b k rc
  | [], [], _, _, _, _, _ => rfl
  | v :: rs, c :: cs, m, k, hn, hl, hk => by
      simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hk
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have hs : setVs m (v :: rs) (c :: cs) = setVs (setV m v c) rs cs := by rw [setVs]; rfl
      rw [hs, selB]
      by_cases hv : tkf v = true
      · rw [List.filter_cons_of_pos hv] at hn ⊢
        have hvr : v ∉ rs := fun h => (List.nodup_cons.mp hn).1 (List.mem_filter.mpr ⟨h, hv⟩)
        rw [List.map_cons, setVs_filter (List.nodup_cons.mp hn).2 hl hk.2, ← hk.1]
        simp only [hv, ↓reduceIte, crOf, setVs_of_not_mem hvr, setV_self, Option.getD_some, List.singleton_append]
      · rw [List.filter_cons_of_neg hv] at hn ⊢
        rw [setVs_filter hn hl hk.2, ← hk.1]
        simp only [hv, Bool.false_eq_true, ↓reduceIte, List.nil_append]
  | [], _ :: _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _ => by simp at hl

/-- **Two steps of holders**: a step's consumption and holders within the holders before it and its counts, and the
rest's within the holders after the step and the rest's counts. -/
theorem lin_combine {lk cs rt pe av' pl' av pl : Multiset ℕ} {n0 n1 n2 : ℕ} (h1 : n0 ≤ n1) (h2 : n1 ≤ n2)
    (ih : cs + rt + pe ≤ av' + pl' + ↑(List.range' n1 (n2 - n1)))
    (st : lk + av' + pl' ≤ av + pl + ↑(List.range' n0 (n1 - n0))) :
    lk + cs + rt + pe ≤ av + pl + ↑(List.range' n0 (n2 - n0)) := by
  have e : List.range' n0 (n2 - n0) = List.range' n0 (n1 - n0) ++ List.range' n1 (n2 - n1) := by
    have e1 : n2 - n0 = (n1 - n0) + (n2 - n1) := by omega
    have e2 : n1 = n0 + (n1 - n0) := by omega
    rw [e1, ← List.range'_append_1, ← e2]
  rw [e, ← Multiset.coe_add]
  calc lk + cs + rt + pe = lk + (cs + rt + pe) := by abel
    _ ≤ lk + (av' + pl' + ↑(List.range' n1 (n2 - n1))) := add_le_add le_rfl ih
    _ = (lk + av' + pl') + ↑(List.range' n1 (n2 - n1)) := by abel
    _ ≤ (av + pl + ↑(List.range' n0 (n1 - n0))) + ↑(List.range' n1 (n2 - n1)) := add_le_add st le_rfl
    _ = av + pl + (↑(List.range' n0 (n1 - n0)) + ↑(List.range' n1 (n2 - n1))) := by abel

theorem readAddrs_append {L1 L2 : List TokAcc} : readAddrs (L1 ++ L2) = readAddrs L1 ++ readAddrs L2 := by
  simp [readAddrs]

/-- The entries of `xs.map g` the kinds select are those of the selected values. -/
theorem selB_map {α : Type} {p : α → Bool} {b : ℕ → Bool} {g : α → ℕ} :
    ∀ {xs : List α} {k : ℕ}, xs.map p = (List.range' k xs.length).map b → selB b k (xs.map g) = (xs.filter p).map g
  | [], _, _ => rfl
  | x :: xs, k, h => by
      simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at h
      rw [List.map_cons, selB, selB_map h.2, List.filter_cons, ← h.1]
      split <;> simp

end Lists

/-! ## The pass moves holders -/

section Lin

variable {P : Core.Program} {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool} {rd : Reader} {f : FnId} {σ : Val}

/-- The creator an atom consumes by continuing it: a linked `KECCAK`'s token's. -/
def atomCons (m : V → Option ℕ) : Atom → List ℕ
  | .keccak _ tok _ _ fl => if fl.linked = true then [crOf m tok] else []
  | _ => []

/-- A defined value keeps its creator when another is set. -/
theorem setV_congr {m : V → Option ℕ} {D : List V} {d : V} {c : ℕ} (hd : d ∉ D) :
    ∀ v ∈ D, setV m d c v = m v := fun _ hv => setV_ne fun e => hd (e ▸ hv)

/-- **An atom moves holders**: what it consumes by continuing, the holders after it lie within the holders before
it and the count it creates. -/
theorem atom_lin {s : RSt} {D U : List V} {L : List TokAcc} {ks : List (List TokAcc)} {a : Atom}
    (ht : AtomTyped (tk f) D a)
    (hlk : ∀ msgs tok outs imm fl, a = .keccak msgs tok outs imm fl → fl.linked = true → tok ∈ D)
    (hnd : (U ++ evUses (tk f) D (.atom a)).Nodup) (hD : DefsAs (tk f) s.m D)
    (hUD : ∀ u ∈ U, u ∈ D) (hL : AccsOk [] L) (hacc : AccsOk L (evAcc tk f σ D (.atom a) ks).1)
    (hrd : (readAddrs (L ++ (evAcc tk f σ D (.atom a) ks).1)).Nodup) (hDn : D.Nodup) :
    (↑(atomCons s.m a) + ↑(avail (atomStep tk f σ s a).m (D ++ evDefs (tk f) D (.atom a))
        (U ++ evUses (tk f) D (.atom a))) + ↑(pool (atomStep tk f σ s a).H (L ++ (evAcc tk f σ D (.atom a) ks).1)) :
        Multiset ℕ) ≤
      ↑(avail s.m D U) + ↑(pool s.H L) + ↑(List.range' s.n ((atomStep tk f σ s a).n - s.n)) := by
  have hone : ∀ {x : V}, x ∈ D → (U ++ [x]).Nodup →
      (↑(avail s.m D U) : Multiset ℕ) = ↑[crOf s.m x] + ↑(avail s.m D (U ++ [x])) := fun hx hn => by
    have hU : _ ∉ U := fun h => (List.nodup_append.mp hn).2.2 _ h _ (List.mem_singleton_self _) rfl
    have := avail_split (m := s.m) hDn (List.nodup_singleton _) fun w hw => by
      rw [List.mem_singleton.mp hw]; exact ⟨hx, hU⟩
    simpa using this
  have hnew : ∀ {m' : V → Option ℕ} {U' : List V} {d : V} {c : ℕ}, d ∉ U' → (∀ v ∈ D, m' v = s.m v) →
      m' d = some c → avail m' (D ++ [d]) U' = avail s.m D U' ++ [c] := fun hdU hm hc => by
    rw [avail_append fun r hr => by rw [List.mem_singleton.mp hr]; exact hdU, avail_congr hm]
    simp [crOf, hc]
  have hnU : ∀ {d : V}, d ∉ D → d ∉ U := fun hd h => hd (hUD _ h)
  cases a with
  | keccak msgs tok outs imm fl =>
      have hX : (evAcc tk f σ D (.atom (.keccak msgs tok outs imm fl)) ks).1 = [] := rfl
      have hn : (atomStep tk f σ s (.keccak msgs tok outs imm fl)).n - s.n = 1 := by
        show s.n + 1 - s.n = 1; omega
      have hH : (atomStep tk f σ s (.keccak msgs tok outs imm fl)).H = s.H := rfl
      rw [hX, hn, hH, List.append_nil, List.range'_one]
      have hm' : (atomStep tk f σ s (.keccak msgs tok outs imm fl)).m =
          if fl.more = true ∧ tk f (outs.getD 2 default) = true then setV s.m (outs.getD 2 default) s.n
          else s.m := rfl
      rw [hm']
      by_cases hl : fl.linked = true <;> by_cases hm : fl.more = true ∧ tk f (outs.getD 2 default) = true
      · have htD := hlk _ _ _ _ _ rfl hl
        have hoD : outs.getD 2 default ∉ D := ht.2.2.2 hm
        simp only [evUses, evDefs, atomCons, hl, hm, and_self, ↓reduceIte] at hnd ⊢
        rw [hnew (by rw [List.mem_append, List.mem_singleton, not_or]; exact ⟨hnU hoD, fun e => hoD (e ▸ htD)⟩)
          (setV_congr hoD) (by rw [setV_self]), hone htD hnd]
        simp only [← Multiset.coe_add]
        exact le_of_eq (by abel)
      · have htD := hlk _ _ _ _ _ rfl hl
        simp only [evUses, evDefs, atomCons, hl, hm, ↓reduceIte, List.append_nil] at hnd ⊢
        rw [hone htD hnd]
        calc _ = (↑[crOf s.m tok] : Multiset ℕ) + ↑(avail s.m D (U ++ [tok])) + ↑(pool s.H L) := by abel
          _ ≤ _ := le_self_add
      · have hoD : outs.getD 2 default ∉ D := ht.2.2.2 hm
        simp only [evUses, evDefs, atomCons, hl, hm, and_self, ↓reduceIte, Bool.false_eq_true, List.append_nil]
          at hnd ⊢
        rw [hnew (hnU hoD) (setV_congr hoD) (by rw [setV_self])]
        simp only [← Multiset.coe_add, Multiset.coe_nil, zero_add]
        exact le_of_eq (by abel)
      · simp only [evUses, evDefs, atomCons, hl, hm, ↓reduceIte, Bool.false_eq_true, List.append_nil,
          Multiset.coe_nil, zero_add] at hnd ⊢
        exact le_self_add
  | copy d x =>
      have hX : (evAcc tk f σ D (.atom (.copy d x)) ks).1 = [] := rfl
      rw [hX, List.append_nil]
      by_cases hd : tk f d = true
      · obtain ⟨hxD, hdD⟩ := ht.2 hd
        have hst : atomStep tk f σ s (.copy d x) = { s with m := setV s.m d (crOf s.m x) } := by
          simp [atomStep, hd]
        simp only [hst, evUses, evDefs, atomCons, hd, ↓reduceIte, Nat.sub_self, List.range'_zero,
          Multiset.coe_nil, add_zero, zero_add] at hnd ⊢
        rw [hnew (by rw [List.mem_append, List.mem_singleton, not_or]; exact ⟨hnU hdD, fun e => hdD (e ▸ hxD)⟩)
          (setV_congr hdD) (by rw [setV_self]), hone hxD hnd]
        simp only [← Multiset.coe_add]
        exact le_of_eq (by abel)
      · have hst : atomStep tk f σ s (.copy d x) = s := by simp [atomStep, hd]
        simp only [hst, evUses, evDefs, atomCons, hd, Bool.false_eq_true, ↓reduceIte, List.append_nil,
          Nat.sub_self, List.range'_zero, Multiset.coe_nil, add_zero, zero_add]
        exact le_refl _
  | load d p off =>
      set A := ldAddr σ p off with hA
      by_cases hd : tk f d = true
      · by_cases hdD : d ∈ D
        · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((hD.2 d hd).mpr hdD)
          have hX : (evAcc tk f σ D (.atom (.load d p off)) ks).1 = [(true, A)] := by simp [evAcc, hd, hdD, hA]
          have hst : atomStep tk f σ s (.load d p off) =
              { s with H := setK s.H A c, ok := s.ok ∧ (s.H A = none ∨ s.H A = some c) } := by
            simp [atomStep, hd, hc, hA]
          rw [hX] at hacc hrd ⊢
          have hs : (true, A) ∉ L := by simpa [AccsOk] using hacc.1
          have hr : (false, A) ∉ L := fun h => hs (by simpa using accsOk_read_stored hL h)
          simp only [hst, evUses, evDefs, atomCons, hd, hdD, and_self, ↓reduceIte, not_true_eq_false, and_false,
            List.append_nil, Nat.sub_self, List.range'_zero, Multiset.coe_nil, add_zero, zero_add] at hnd ⊢
          rw [pool_store hs hr, hone hdD hnd, show crOf s.m d = c by simp [crOf, hc], Multiset.coe_singleton,
            ← Multiset.singleton_add]
          exact le_of_eq (by abel)
        · have hc : s.m d = none := by
            cases h : s.m d with
            | none => rfl
            | some c => exact absurd ((hD.2 d hd).mp (by rw [h]; rfl)) hdD
          have hX : (evAcc tk f σ D (.atom (.load d p off)) ks).1 = [(false, A)] := by simp [evAcc, hd, hdD, hA]
          have hst : atomStep tk f σ s (.load d p off) =
              { s with m := setV s.m d ((s.H A).getD 0), ok := s.ok ∧ (s.H A).isSome = true } := by
            simp [atomStep, hd, hc, hA]
          rw [hX] at hacc hrd ⊢
          have hs : (true, A) ∈ L := by simpa [AccsOk] using hacc.1
          have hr : (false, A) ∉ L := fun h => by
            rw [readAddrs_append, List.nodup_append] at hrd
            exact hrd.2.2 A (List.mem_map.mpr ⟨(false, A), List.mem_filter.mpr ⟨h, rfl⟩, rfl⟩) A
              (by simp [readAddrs]) rfl
          have hN : (storeAddrs L).Nodup := by
            simpa [storeAddrs] using storeAddrs_nodup (L0 := []) hL (by simp [storeAddrs])
          simp only [hst, evUses, evDefs, atomCons, hd, hdD, not_false_eq_true, and_self, ↓reduceIte, and_false,
            List.append_nil, Nat.sub_self, List.range'_zero, Multiset.coe_nil, add_zero, zero_add] at hnd ⊢
          rw [hnew (hnU hdD) (setV_congr hdD) (by rw [setV_self]), pool_read hN hs hr]
          simp only [← Multiset.coe_add, Multiset.coe_singleton]
          rw [← Multiset.singleton_add]
          exact le_of_eq (by abel)
      · have hX : (evAcc tk f σ D (.atom (.load d p off)) ks).1 = [] := by simp [evAcc, hd]
        have hst : atomStep tk f σ s (.load d p off) = s := by simp [atomStep, hd]
        rw [hX]
        simp only [hst, evUses, evDefs, atomCons, hd, Bool.false_eq_true, false_and, ↓reduceIte, List.append_nil,
          Nat.sub_self, List.range'_zero, Multiset.coe_nil, add_zero, zero_add]
        exact le_refl _
  | _ =>
      simp only [evAcc, atomStep, evUses, evDefs, atomCons, List.append_nil, Nat.sub_self, List.range'_zero,
        Multiset.coe_nil, add_zero, zero_add]
      exact le_refl _

/-- A typed step defines values not defined before, distinct. -/
theorem defs_nodup {D : List V} {e : Ev} (ht : EvTyped P tk tr f D e) (hDn : D.Nodup) :
    (D ++ evDefs (tk f) D e).Nodup := by
  have one : ∀ {x : V}, x ∉ D → (D ++ [x]).Nodup := fun hx => List.nodup_append.mpr
    ⟨hDn, List.nodup_singleton _, fun a ha b hb => by rw [List.mem_singleton.mp hb]; rintro rfl; exact hx ha⟩
  cases e with
  | atom a =>
    cases a with
    | keccak msgs tok outs imm fl =>
      simp only [evDefs]
      split
      · rename_i hc; exact one (ht.2.2.2 hc)
      · simpa using hDn
    | copy d x =>
      simp only [evDefs]
      split
      · rename_i hc; exact one (ht.2 hc).2
      · simpa using hDn
    | load d p off =>
      simp only [evDefs]
      split
      · rename_i hc; exact one hc.2
      · simpa using hDn
    | _ => simpa [evDefs] using hDn
  | call g args rets =>
    simp only [evDefs]
    refine List.nodup_append.mpr ⟨hDn, ht.2.2.2.2, fun a ha b hb => ?_⟩
    rintro rfl
    exact ht.2.2.2.1 a (List.mem_filter.mp hb).1 (List.mem_filter.mp hb).2 ha
  | _ => simpa [evDefs] using hDn

/-- A typed step consumes defined values. -/
theorem uses_sub {D : List V} {e : Ev} (ht : EvTyped P tk tr f D e)
    (hlk : ∀ msgs tok outs imm fl, e = .atom (.keccak msgs tok outs imm fl) → fl.linked = true → tok ∈ D) :
    ∀ u ∈ evUses (tk f) D e, u ∈ D := by
  intro u hu
  cases e with
  | atom a =>
    cases a with
    | keccak msgs tok outs imm fl =>
      simp only [evUses] at hu
      split at hu
      · rename_i hl; rw [List.mem_singleton.mp hu]; exact hlk _ _ _ _ _ rfl hl
      · simp at hu
    | copy d x =>
      simp only [evUses] at hu
      split at hu
      · rename_i hd; rw [List.mem_singleton.mp hu]; exact (ht.2 hd).1
      · simp at hu
    | load d p off =>
      simp only [evUses] at hu
      split at hu
      · rename_i hc; rw [List.mem_singleton.mp hu]; exact hc.2
      · simp at hu
    | _ => simp [evUses] at hu
  | call g args rets => exact ht.2.1 u (List.mem_filter.mp hu).1 (List.mem_filter.mp hu).2
  | skip g args => exact ht.2 u (List.mem_filter.mp hu).1 (List.mem_filter.mp hu).2
  | inK _ => simp [evUses] at hu

/-- A callee's token parameters' creators are its caller's token arguments'. -/
theorem pcTok_args {g : FnId} {fng : Fn} {args : List V} (hfg : P.find? g = some fng) (hnd : fng.params.Nodup)
    (hkind : fng.params.map (tk g) = args.map (tk f)) (m : V → Option ℕ) :
    (fng.params.filter (tk g)).map (crOf (paramCr P g (args.map (crOf m)))) = (args.filter (tk f)).map (crOf m) := by
  have hpc : paramCr P g (args.map (crOf m)) = fun v => (fng.params.zip (args.map (crOf m))).lookup v := by
    funext v; simp [paramCr, hfg]
  have hl : fng.params.length = args.length := by simpa using congrArg List.length hkind
  rw [hpc]
  exact filter_map_of_map_eq hkind (map_lookup_zip hnd (by simp [hl]))

variable (P tk tr rd) in
/-- **A subtree's pass moves holders**: its consumed creators, its returned tokens' and the pool after it lie
within its token parameters' creators, the pool before it and the counts it creates. -/
def Lin1 (t : Tree) : Prop :=
  ∀ args rets, t.Valid P rd args rets → ∀ pc n H (L0 : List TokAcc), pc.length = args.length →
    (t.flow P tk pc n H).ok → AccsOk [] L0 → AccsOk L0 (t.accs P tk) → (readAddrs (L0 ++ t.accs P tk)).Nodup →
    (↑(consOf P (t.flow P tk pc n H).t) + ↑(selB (tr t.name) 0 (t.flow P tk pc n H).rc) +
      ↑(pool (t.flow P tk pc n H).H (L0 ++ t.accs P tk)) : Multiset ℕ) ≤
    ↑(((((P.find? t.name).map Fn.params).getD []).filter (tk t.name)).map (crOf (paramCr P t.name pc))) +
      ↑(pool H L0) + ↑(List.range' n ((t.flow P tk pc n H).n - n))

/-- **The pass over a node's events moves holders.** -/
theorem evs_lin (hTT : TokTyped P tk tr) {mF : V → Option ℕ} :
    ∀ (es : List Ev) (s : RSt) (D U : List V) (ks : List Tree) (vs : List V) (c : ℕ)
      (Dk : ℕ → List (B2C.KOcc × (V → ℕ))) (L : List TokAcc),
    PathTyped P tk tr f D es vs → PathAff (tk f) U D es vs → DefsAs (tk f) s.m D → D.Nodup → (∀ u ∈ U, u ∈ D) →
    (evsRun tk f σ s es).1.m = mF → s.ks = Tree.flowKids P tk ks → Tree.KidsValid P rd σ (calls es) ks →
    (∀ k ∈ ks, Lin1 P tk tr rd k) →
    (∀ i x, (evsRun tk f σ s es).2[i]? = some x → Dk (c + i) = cOccs P x) →
    (evsRun tk f σ s es).1.ok → AccsOk [] L → AccsOk L (evAccs tk f σ D es (Tree.accsKids P tk ks)) →
    (readAddrs (L ++ evAccs tk f σ D es (Tree.accsKids P tk ks))).Nodup →
    (↑((cEvOccs f σ (crOf mF) Dk c es).filterMap linkCr) + ↑((vs.filter (tk f)).map (crOf mF)) +
      ↑(pool (evsRun tk f σ s es).1.H (L ++ evAccs tk f σ D es (Tree.accsKids P tk ks))) : Multiset ℕ) ≤
    ↑(avail s.m D U) + ↑(pool s.H L) + ↑(List.range' s.n ((evsRun tk f σ s es).1.n - s.n))
  | [], s, D, U, ks, vs, c, Dk, L, ht, ha, hD, hDn, hUD, hmF, hks, hk, _, _, _, _, _, _ => by
    cases ks with
    | cons k ks => exact hk.elim
    | nil =>
      rw [evsRun] at hmF ⊢
      subst hmF
      simp only [cEvOccs, evAccs, List.filterMap_nil, List.append_nil, Nat.sub_self, List.range'_zero,
        Multiset.coe_nil, zero_add, add_zero]
      refine add_le_add ?_ le_rfl
      have hW := List.nodup_append.mp ha
      rw [avail_split (m := s.m) hDn hW.2.1 fun w hw => ⟨ht.2 w (List.mem_filter.mp hw).1 (List.mem_filter.mp hw).2,
        fun hu => hW.2.2 w hu w hw rfl⟩]
      exact le_self_add
  | e :: es, s, D, U, ks, vs, c, Dk, L, ht, ha, hD, hDn, hUD, hmF, hks, hk, hlin, hDk, hok, hL, hacc, hrd => by
    have hagD : ∀ v ∈ D, mF v = s.m v := fun v hv ↦ by rw [← hmF]; exact run_agree ht hD v hv
    have hmono : ∀ k ∈ s.ks, FlowMono k := fun k h => by
      rw [hks] at h; obtain ⟨t, _, rfl⟩ := mem_flowKids h; exact flow_mono t
    have hnk : ∀ k ∈ s.ks, ∀ pc n H, n ≤ (k pc n H).n := fun k h => by
      rw [hks] at h; obtain ⟨t, _, rfl⟩ := mem_flowKids h; exact flow_n_le t
    obtain ⟨hn1, hks1⟩ := step_n_le (tk := tk) (f := f) (σ := σ) hnk e
    have hn2 := run_n_le (tk := tk) (f := f) (σ := σ) es _ hks1
    have hok1 : (evStep tk f σ s e).1.ok := (run_mono (step_ks_mono hmono) hok).1
    have hlk : ∀ msgs tok outs imm fl, e = .atom (.keccak msgs tok outs imm fl) → fl.linked = true → tok ∈ D :=
      ha.1
    have hDn' := defs_nodup ht.1 hDn
    have hUD' : ∀ u ∈ U ++ evUses (tk f) D e, u ∈ D ++ evDefs (tk f) D e := fun u hu => by
      rcases List.mem_append.mp hu with hu | hu
      · exact List.mem_append_left _ (hUD u hu)
      · exact List.mem_append_left _ (uses_sub ht.1 hlk u hu)
    rw [evsRun] at hmF hDk hok ⊢
    rw [evAccs] at hacc hrd ⊢
    rw [accsOk_append] at hacc
    simp only [cEvOccs, List.filterMap_append, ← Multiset.coe_add, ← List.append_assoc]
    rw [← List.append_assoc] at hrd
    have hL' : AccsOk [] (L ++ (evAcc tk f σ D e (Tree.accsKids P tk ks)).1) := accsOk_append.mpr ⟨hL, hacc.1⟩
    have hrd1 : (readAddrs (L ++ (evAcc tk f σ D e (Tree.accsKids P tk ks)).1)).Nodup := by
      rw [readAddrs_append] at hrd; exact (List.nodup_append.mp hrd).1
    cases e with
    | atom a =>
      have hsnd : (evAcc tk f σ D (.atom a) (Tree.accsKids P tk ks)).2 = Tree.accsKids P tk ks := by
        cases a <;> rfl
      rw [hsnd] at hacc hrd ⊢
      have ih := evs_lin hTT es (evStep tk f σ s (.atom a)).1 _ _ ks vs c Dk _ ht.2 ha.2 (step_defsAs ht.1 hD) hDn'
        hUD' hmF (by simp only [evStep]; rw [atomStep_ks]; exact hks) (by rw [calls_atom] at hk; exact hk) hlin
        (fun i x h ↦ hDk i x (by simpa [evStep] using h)) hok hL' hacc.2 hrd
      have hst := atom_lin (σ := σ) (s := s) (L := L) (ks := Tree.accsKids P tk ks) ht.1
        (fun msgs tok outs imm fl e hl => hlk msgs tok outs imm fl (by rw [e]) hl) ha.2.nodup hD hUD hL hacc.1 hrd1 hDn
      have hcons : (cEvOcc f σ (crOf mF) Dk c (.atom a)).filterMap linkCr = atomCons s.m a := by
        cases a with
        | keccak msgs tok outs imm fl =>
          simp only [cEvOcc, atomCons, List.filterMap_cons, List.filterMap_nil, linkCr]
          by_cases hl : fl.linked = true
          · simp only [hl, ↓reduceIte, crOf, hagD tok (hlk _ _ _ _ _ rfl hl)]
          · simp [hl]
        | _ => simp [cEvOcc, atomCons]
      have hc : c + (calls [Ev.atom a]).length = c := rfl
      rw [hc, hcons]
      exact lin_combine hn1 hn2 ih hst
    | inK c' =>
      have hX : (evAcc tk f σ D (.inK c') (Tree.accsKids P tk ks)) = ([], Tree.accsKids P tk ks) := rfl
      rw [hX] at hacc hrd ⊢
      simp only [List.append_nil] at hacc hrd hL' ⊢
      have ih := evs_lin hTT es (evStep tk f σ s (.inK c')).1 _ _ ks vs c Dk L ht.2 ha.2 (step_defsAs ht.1 hD) hDn'
        hUD' hmF hks (by rw [calls_inK] at hk; exact hk) hlin (fun i x h ↦ hDk i x (by simpa [evStep] using h)) hok hL
        hacc.2 hrd
      have hs : (evStep tk f σ s (.inK c')).1 = s := rfl
      simp only [hs, evDefs, evUses, List.append_nil, cEvOcc, List.filterMap_nil, Multiset.coe_nil, zero_add] at ih ⊢
      exact ih
    | call g args rets =>
      rw [calls_call] at hk
      cases ks with
      | nil => exact hk.elim
      | cons k ks =>
        obtain ⟨hn, hc, hk'⟩ := hk
        have hkv : k.Valid P rd (args.map σ) (rets.map σ) := hc
        rw [flowKids_cons] at hks
        rw [accsKids_cons] at hacc hrd hL' hrd1 ⊢
        have hX : evAcc tk f σ D (.call g args rets) (k.accs P tk :: Tree.accsKids P tk ks) =
            (k.accs P tk, Tree.accsKids P tk ks) := rfl
        rw [hX] at hacc hrd hL' hrd1 ⊢
        set o := k.flow P tk (args.map (crOf s.m)) s.n s.H with ho
        have e1 : (evStep tk f σ s (.call g args rets)) =
            (⟨setVs s.m rets o.rc, o.n, o.H, s.ok ∧ o.ok, Tree.flowKids P tk ks⟩, [o.t]) := by
          simp only [evStep, hks, ho]
        rw [e1] at hmF hDk hok1 hok hn1 hn2 ⊢
        obtain ⟨fng, hfg, hkind⟩ := ht.1.1
        have hname : k.name = g := hn
        have hFl : o.rc.length = rets.length := by rw [rc_length hkv]; simp
        -- the callee moves holders
        have hlk' := hlin k List.mem_cons_self _ _ hkv (args.map (crOf s.m)) s.n s.H L (by simp) hok1.2 hL hacc.1
          (by simpa using hrd1)
        rw [← ho, hname, hfg] at hlk'
        simp only [Option.map_some, Option.getD_some] at hlk'
        rw [pcTok_args hfg (hTT.params fng (List.mem_of_find?_eq_some hfg)) hkind s.m] at hlk'
        -- the caller's holders around the call
        have hW := List.nodup_append.mp ha.2.nodup
        have hargs : ∀ w ∈ args.filter (tk f), w ∈ D ∧ w ∉ U := fun w hw =>
          ⟨ht.1.2.1 w (List.mem_filter.mp hw).1 (List.mem_filter.mp hw).2, fun hu => hW.2.2 w hu w hw rfl⟩
        have hsplit := avail_split (m := s.m) (W := args.filter (tk f)) hDn hW.2.1 hargs
        have hrets : ∀ r ∈ rets.filter (tk f), r ∉ U ++ args.filter (tk f) := fun r hr hr' => by
          have hrD : r ∉ D := ht.1.2.2.2.1 r (List.mem_filter.mp hr).1 (List.mem_filter.mp hr).2
          rcases List.mem_append.mp hr' with h | h
          · exact hrD (hUD r h)
          · exact hrD (hargs r h).1
        have hav : avail (setVs s.m rets o.rc) (D ++ rets.filter (tk f)) (U ++ args.filter (tk f)) =
            avail s.m D (U ++ args.filter (tk f)) ++ selB (tr g) 0 o.rc := by
          rw [avail_append hrets, avail_congr (fun v hv => setVs_of_not_mem fun h =>
            ht.1.2.2.2.1 v h (hD.1 v hv) hv)]
          congr 1
          refine setVs_filter ht.1.2.2.2.2 hFl ?_
          rw [ht.1.2.2.1, List.range_eq_range']
        have ih := evs_lin hTT es _ _ _ ks vs (c + 1) Dk _ ht.2 ha.2
          (by have := step_defsAs (σ := σ) ht.1 hD; rwa [e1] at this) hDn' hUD' hmF rfl hk'
          (fun k' h ↦ hlin k' (List.mem_cons_of_mem _ h))
          (fun i x h ↦ by rw [show c + 1 + i = c + (i + 1) by omega]; exact hDk (i + 1) x (by simpa using h))
          hok hL' hacc.2 hrd
        have hD0 : Dk c = cOccs P o.t := hDk 0 o.t (by simp)
        simp only [evDefs, evUses] at ih
        rw [hav] at ih
        have hcons : (cEvOcc f σ (crOf mF) Dk c (.call g args rets)).filterMap linkCr = consOf P o.t := by
          simp only [cEvOcc, hD0, consOf]
        have hcc : c + (calls [Ev.call g args rets]).length = c + 1 := rfl
        rw [hcc, hcons]
        refine lin_combine (n1 := o.n) hn1 hn2 ih ?_
        rw [hsplit]
        simp only [← Multiset.coe_add] at hlk' ⊢
        calc _ = (↑(avail s.m D (U ++ args.filter (tk f))) : Multiset ℕ) + (↑(consOf P o.t) +
              ↑(selB (tr g) 0 o.rc) + ↑(pool o.H (L ++ k.accs P tk))) := by abel
          _ ≤ (↑(avail s.m D (U ++ args.filter (tk f))) : Multiset ℕ) + (↑((args.filter (tk f)).map (crOf s.m)) +
              ↑(pool s.H L) + ↑(List.range' s.n (o.n - s.n))) := add_le_add le_rfl hlk'
          _ = _ := by abel
    | skip g args =>
      rw [calls_skip] at hk
      cases ks with
      | nil => exact hk.elim
      | cons k ks =>
        obtain ⟨-, hc, hk'⟩ := hk
        have hc' : (∃ f σ', k = .phantom f σ') ∧ Phantom P k (args.map σ) := hc
        obtain ⟨⟨g', σk, rfl⟩, -⟩ := hc'
        rw [flowKids_cons] at hks
        rw [accsKids_cons, accs_phantom] at hacc hrd hL' hrd1 ⊢
        have hX : evAcc tk f σ D (.skip g args) ([] :: Tree.accsKids P tk ks) = ([], Tree.accsKids P tk ks) := rfl
        rw [hX] at hacc hrd hL' hrd1 ⊢
        simp only [List.append_nil] at hacc hrd hL' ⊢
        set o := (Tree.phantom g' σk).flow P tk (args.map (crOf s.m)) s.n s.H with ho
        have hon : o.n = s.n := by rw [ho, flow_phantom]; rfl
        have hoH : o.H = s.H := by rw [ho, flow_phantom]; rfl
        have e1 : evStep tk f σ s (.skip g args) = (⟨s.m, o.n, o.H, s.ok ∧ o.ok, Tree.flowKids P tk ks⟩, [o.t]) := by
          simp only [evStep, hks, ho]
        rw [e1] at hmF hDk hok ⊢
        have ih := evs_lin hTT es _ _ _ ks vs (c + 1) Dk _ ht.2 ha.2
          (by have := step_defsAs (σ := σ) ht.1 hD; rwa [e1] at this) hDn' hUD' hmF rfl hk'
          (fun k' h ↦ hlin k' (List.mem_cons_of_mem _ h))
          (fun i x h ↦ by rw [show c + 1 + i = c + (i + 1) by omega]; exact hDk (i + 1) x (by simpa using h))
          hok hL hacc.2 hrd
        simp only [evDefs, evUses, List.append_nil, hon, hoH] at ih
        have hcc : c + (calls [Ev.skip g args]).length = c + 1 := rfl
        simp only [cEvOcc, hcc, evDefs, List.append_nil, List.filterMap_nil, Multiset.coe_nil, zero_add, hon, hoH]
        refine le_trans ih ?_
        exact add_le_add (add_le_add avail_mono le_rfl) le_rfl

/-- **Every subtree's pass moves holders**, on a typed program using its tokens affinely. -/
theorem lin_flow (hTT : TokTyped P tk tr) (hA : TokAffine P tk) : ∀ t, Lin1 P tk tr rd t := by
  refine Tree.rec_mem (fun f σ bufs kids ih => ?_) (fun f σ => fun _ _ hv ↦ hv.elim)
  intro args rets hv pc n H L0 hpc hok hL0 hacc hrd
  obtain ⟨fn, hf, hp, es, vs, hw, -, -, hk⟩ := hv
  have hfP := List.mem_of_find?_eq_some hf
  have ht := hTT.path fn hfP σ es vs hw
  have ha := hA fn hfP σ es vs hw
  rw [Program.id_of_find? hf] at ht ha
  have hlp : fn.params.length = pc.length := by rw [hpc, ← hp, List.length_map]
  have hD0 := defsAs_params (tk := tk) hf hlp
  have hev : (Memory.Tree.node f σ bufs kids).events P = es := events_node hf hw
  have hacs : (Memory.Tree.node f σ bufs kids).accs P tk =
      evAccs tk f σ (fn.params.filter (tk f)) es (Tree.accsKids P tk kids) := by
    rw [Tree.accs, hev, hf]; rfl
  rw [hacs] at hacc hrd ⊢
  have ho : (Memory.Tree.node f σ bufs kids).flow P tk pc n H =
      let r := evsRun tk f σ ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩ es
      ⟨.node f σ (crOf r.1.m) bufs (r.2 ++ r.1.ks.map fun k => (k [] r.1.n r.1.H).t), r.1.n, r.1.H,
        vs.map (crOf r.1.m), r.1.ok⟩ := by
    rw [flow_node]
    simp only [nodeFlow, events_node hf hw, retsOf_eq hf hw]
  rw [ho] at hok ⊢
  simp only at hok ⊢
  set r := evsRun tk f σ ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩ es with hr
  have h := evs_lin (rd := rd) (mF := r.1.m) hTT es ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩ _ [] kids
    vs 0 (fun i ↦ (cKidsOccs P (r.2 ++ r.1.ks.map fun k => (k [] r.1.n r.1.H).t)).getD i []) L0 ht ha hD0
    ((hTT.params fn hfP).filter _) (by simp) rfl rfl hk ih
    (fun i x h ↦ by
      rw [Nat.zero_add]
      exact cKidsOccs_getD (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h))
    hok hL0 hacc hrd
  obtain ⟨D', hD'e, -⟩ := run_defsAs (σ := σ) (s := ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩) ht hD0
  have hsel : selB (tr f) 0 (vs.map (crOf r.1.m)) = (vs.filter (tk f)).map (crOf r.1.m) :=
    selB_map (by rw [hD'e.1, List.range_eq_range'])
  have hcons : consOf P (CTree.node f σ (crOf r.1.m) bufs (r.2 ++ r.1.ks.map fun k => (k [] r.1.n r.1.H).t)) =
      (cEvOccs f σ (crOf r.1.m) (fun i ↦ (cKidsOccs P (r.2 ++ r.1.ks.map fun k => (k [] r.1.n r.1.H).t)).getD i [])
        0 es).filterMap linkCr := by
    simp only [consOf, cOccs, events_node (bufs := []) (kids := []) hf hw]
  have hav : avail (paramCr P f pc) (fn.params.filter (tk f)) [] = (fn.params.filter (tk f)).map
      (crOf (paramCr P f pc)) := by simp [avail]
  simp only [Tree.name, hf, Option.map_some, Option.getD_some]
  rw [hsel, hcons, ← hav]
  exact h

/-- **Each step is continued at most once**: on a typed program using its tokens affinely, a valid tree whose pass
agrees and whose token loads agree and read each cell at most once. -/
theorem linear_flow (hTT : TokTyped P tk tr) (hA : TokAffine P tk) {t : Tree} (hv : t.Valid P rd [] [])
    (hok : (t.retokOut P tk).ok) (hacc : AccsOk [] (t.accs P tk)) (hrd : (readAddrs (t.accs P tk)).Nodup) :
    ∀ j j' w, contOf P (t.retokOut P tk).t j = some w → contOf P (t.retokOut P tk).t j' = some w → j = j' := by
  have h := lin_flow (rd := rd) hTT hA t [] [] hv [] 0 (fun _ => none) [] rfl hok trivial (by simpa using hacc)
    (by simpa using hrd)
  have hpar : (((P.find? t.name).map Fn.params).getD []).filter (tk t.name) = [] := by
    cases t with
    | node f σ bufs kids =>
      obtain ⟨fn, hf, hp, -⟩ := hv
      simp only [Tree.name, hf, Option.map_some, Option.getD_some]
      rw [List.map_eq_nil_iff.mp hp, List.filter_nil]
    | phantom => exact hv.elim
  have hpool : pool (fun _ => none) [] = [] := rfl
  rw [hpar, hpool] at h
  simp only [List.map_nil, Multiset.coe_nil, zero_add] at h
  have hle : (↑(consOf P (t.retokOut P tk).t) : Multiset ℕ) ≤
      ↑(List.range' 0 ((t.flow P tk [] 0 fun _ => none).n - 0)) :=
    le_trans (le_trans le_self_add le_self_add) h
  have hnd : (consOf P (t.retokOut P tk).t).Nodup :=
    Multiset.coe_nodup.mp (Multiset.nodup_of_le hle (Multiset.coe_nodup.mpr List.nodup_range'))
  intro j j' w hj hj'
  exact filterMap_inj hnd hj hj'

theorem linkNotMore_path {f : FnId} : ∀ {D U : List V} {es : List Ev} {vs : List V},
    PathTyped P tk tr f D es vs → PathAff (tk f) U D es vs → ∀ msgs tok outs imm fl,
      Ev.atom (.keccak msgs tok outs imm fl) ∈ es → fl.linked = true → fl.more = true → tok ≠ outs.getD 2 default
  | _, _, [], _, _, _, _, _, _, _, _, he, _, _ => (List.not_mem_nil he).elim
  | _, _, e :: es, _, ht, ha, msgs, tok, outs, imm, fl, he, hl, hm => by
      rcases List.mem_cons.mp he with rfl | he
      · intro heq
        have htD := ha.1 _ _ _ _ _ rfl hl
        exact ht.1.2.2.2 ⟨hm, ht.1.1 hm⟩ (heq ▸ htD)
      · exact linkNotMore_path ht.2 ha.2 msgs tok outs imm fl he hl hm

/-- **A linked `KECCAK` does not continue its own `more` output**, on a typed program using its tokens affinely. -/
theorem linkNotMore_of_affine (hTT : TokTyped P tk tr) (hA : TokAffine P tk) : LinkNotMore P :=
  fun fn hfn σ es vs hw => linkNotMore_path (hTT.path fn hfn σ es vs hw) (hA fn hfn σ es vs hw)

end Lin


end

end LeanVM.Guest.EndExec
