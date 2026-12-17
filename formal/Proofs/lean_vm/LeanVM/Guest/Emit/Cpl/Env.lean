/-
  LeanVM.Guest.Emit.Cpl.Env

  What the completeness proof of one function assumes and concludes along the walk: the run's
  static facts, the memory's, the values named so far, the call sites written, the counts.
-/

module

import LeanVM.Guest.Emit.Cpl.Hook
public import LeanVM.Guest.Emit.Cpl.Out
public import LeanVM.Guest.Emit.CplK
public import LeanVM.Guest.B2C.Frame
import Mathlib.Data.List.Nodup

/-!
# The completeness proof's frame

`SEnv`: function `j`'s run of the emitter's walk (`fin`, its last state) and its completeness data
`q` against the program, on the path `es` of `σ`. `MEnv`: an instance's memory (`CplRun`'s
hypotheses). Along the walk:

* `NmOk pre nm`: the values whose bit `nm` sets are named before (the parameters, the events `pre`);
* `Good st st' es`: the site cells of the calls of `es` are distinct, unwritten at `st` and written at
  `st'` (`SitesApart`);
* `kS ck n`: the first `n` callees' counts;
* `Done r`: the run is at the return registers, the returned values in place.

`vread`: a value the path names, in the frame or the next one's argument cells (`vOk`), holds its
word there.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
open LeanVM.Guest.B2C LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Emit.CplK

@[expose] public section

/-! ## Callees' counts -/

/-- The counts of the callees of the first `n` calls. -/
def kS (ck : List (Opcode → ℕ)) (n : ℕ) (op : Opcode) : ℕ := ((ck.take n).map (· op)).sum

theorem kS_succ (ck : List (Opcode → ℕ)) (n : ℕ) (op : Opcode) : kS ck (n + 1) op = kS ck n op + (ck.getD n 0) op := by
  unfold kS
  rcases Nat.lt_or_ge n ck.length with h | h
  · rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
      Option.getD_some]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero]
  · rw [List.take_of_length_le (by omega), List.take_of_length_le h, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none h, Option.getD_none]
    simp

theorem kS_mono (ck : List (Opcode → ℕ)) {n m : ℕ} (h : n ≤ m) (op : Opcode) : kS ck n op ≤ kS ck m op := by
  induction m with
  | zero => rw [Nat.le_zero.mp h]
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h' | h'
    · rw [kS_succ]; exact (ih (by omega)).trans (Nat.le_add_right _ _)
    · rw [show n = m + 1 by omega]

theorem kS_le_sum (ck : List (Opcode → ℕ)) (n : ℕ) (op : Opcode) : kS ck n op ≤ (ck.map (· op)).sum := by
  unfold kS
  conv_rhs => rw [← List.take_append_drop n ck]
  rw [List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

theorem kS_zero (ck : List (Opcode → ℕ)) (op : Opcode) : kS ck 0 op = 0 := by simp [kS]

/-! ## Calls on a path -/

theorem calls_append (e1 e2 : List Ev) : calls (e1 ++ e2) = calls e1 ++ calls e2 := List.filterMap_append

theorem calls_at {pre rest : List Ev} {ev : Ev} {c : Call} (hc : ev.call? = some c) :
    (calls (pre ++ ev :: rest))[(calls pre).length]? = some c := by
  simp [calls, List.filterMap_append, hc]

theorem calls_one {ev : Ev} {c : Call} (hc : ev.call? = some c) : calls [ev] = [c] := by
  simp [calls, hc]

theorem calls_none {ev : Ev} (hc : ev.call? = none) : calls [ev] = [] := by
  simp [calls, hc]

/-! ## Values named -/

/-- The values whose bit `nm` sets are the parameters' or named by the events `pre`. -/
def NmOk (params : List V) (pre : List Ev) (nm : ℕ) : Prop :=
  ∀ i, bit nm i = true → V.n i ∈ params ++ pre.flatMap Ev.uses

theorem NmOk.mono {params : List V} {pre : List Ev} {nm : ℕ} (h : NmOk params pre nm) (e : List Ev) :
    NmOk params (pre ++ e) nm := fun i hi ↦ by
  have := h i hi
  simp only [List.mem_append, List.flatMap_append] at this ⊢
  tauto

theorem isN_eq {v : V} (h : isN v = true) : v = V.n v.idx := by
  simp only [isN, Bool.and_eq_true, List.isEmpty_iff, Nat.beq_eq] at h
  obtain ⟨p, t, i⟩ := v
  simp only at h
  rw [h.1, h.2]

theorem addN_go_bit {q : Q} : ∀ (vs : List V) (nm i : ℕ),
    bit (List.rec (motive := fun _ ↦ ℕ → ℕ) (fun nm ↦ nm)
      (fun v _ r nm ↦ r (bif isN v && bit q.sels v.idx then setb nm v.idx else nm)) vs nm) i = true →
    bit nm i = true ∨ ∃ v ∈ vs, isN v = true ∧ v.idx = i
  | [], _, _, h => Or.inl h
  | v :: vs, nm, i, h => by
      rcases addN_go_bit vs _ i h with h | ⟨w, hw, h⟩
      · cases hv : (isN v && bit q.sels v.idx) <;> simp only [hv, Bool.cond_true, Bool.cond_false] at h
        · exact Or.inl h
        · rcases bit_setb_or _ _ _ h with rfl | h
          · exact Or.inr ⟨v, List.mem_cons_self, ((Bool.and_eq_true _ _).mp hv).1, rfl⟩
          · exact Or.inl h
      · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, h⟩

theorem addN_bit {q : Q} (vs : List V) (nm i : ℕ) (h : bit (addN q nm vs) i = true) :
    bit nm i = true ∨ ∃ v ∈ vs, isN v = true ∧ v.idx = i := by
  unfold addN at h
  cases hs : Nat.beq q.sels 0 <;> simp only [hs, Bool.cond_true, Bool.cond_false] at h
  · exact addN_go_bit vs nm i h
  · exact Or.inl h

theorem NmOk.addN {params : List V} {pre : List Ev} {nm : ℕ} (h : NmOk params pre nm) {q : Q} {vs : List V}
    {e : List Ev} (hvs : ∀ v ∈ vs, v ∈ e.flatMap Ev.uses) : NmOk params (pre ++ e) (CplK.addN q nm vs) :=
  fun i hi ↦ by
  rcases addN_bit vs nm i hi with hi | ⟨v, hv, hn, rfl⟩
  · exact (h.mono e) i hi
  · rw [← isN_eq hn]
    simp only [List.mem_append, List.flatMap_append]
    exact Or.inr (Or.inr (hvs v hv))

theorem addN_append (q : Q) (nm : ℕ) (a b : List V) : CplK.addN q nm (a ++ b) = CplK.addN q (CplK.addN q nm a) b := by
  unfold CplK.addN
  cases Nat.beq q.sels 0 <;> simp only [Bool.cond_true, Bool.cond_false]
  induction a generalizing nm with
  | nil => rfl
  | cons v a ih => exact ih _

theorem named_of_pre {params : List V} {pre mid es : List Ev} {vs : List V} {x : V}
    (h : x ∈ params ++ pre.flatMap Ev.uses) (hes : es = pre ++ mid) : x ∈ namedOf params es vs := by
  simp only [namedOf, hes, List.flatMap_append, List.mem_append] at h ⊢
  rcases h with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))

theorem selN_mem {params : List V} {pre : List Ev} {nm : ℕ} (h : NmOk params pre nm) {x : V} (hx : selN nm x = true) :
    x = V.n x.idx ∧ x ∈ params ++ pre.flatMap Ev.uses := by
  simp only [selN, Bool.and_eq_true] at hx
  have := isN_eq hx.1
  exact ⟨this, this ▸ h _ hx.2⟩

/-! ## Call sites written -/

/-- The site cells of calls: each call's site's callee frame pointer cell, and its dispatch target
cell if any. -/
noncomputable def siteCells (j : ℕ) (cs : List Call) : List ℕ :=
  cs.flatMap fun c ↦ match siteOf j c with
    | some s => s.q :: (if s.tgt = 0 then [] else [s.tgt])
    | none => []

/-- The site cells of the calls of `es` are distinct, unwritten on `st`'s path and written on
`st'`'s. -/
def Good (j : ℕ) (st st' : St) (es : List Ev) : Prop :=
  (siteCells j (calls es)).Nodup ∧ ∀ c ∈ siteCells j (calls es), bit st.may c = false ∧ bit st'.may c = true

section Good

variable {j : ℕ}

theorem siteCells_append (c1 c2 : List Call) : siteCells j (c1 ++ c2) = siteCells j c1 ++ siteCells j c2 :=
  List.flatMap_append

theorem good_nil {st st' : St} {es : List Ev} (h : siteCells j (calls es) = []) : Good j st st' es := by
  rw [Good, h]; exact ⟨List.nodup_nil, fun _ h ↦ absurd h List.not_mem_nil⟩

theorem Good.append {st m st' : St} {e1 e2 : List Ev} (h1 : Good j st m e1) (h2 : Good j m st' e2)
    (hsm : MayLe st m) (hms : MayLe m st') : Good j st st' (e1 ++ e2) := by
  rw [Good, calls_append, siteCells_append]
  refine ⟨List.nodup_append.mpr ⟨h1.1, h2.1, fun a ha b hb hab ↦ ?_⟩, fun c hc ↦ ?_⟩
  · subst hab
    have := (h1.2 a ha).2
    rw [(h2.2 a hb).1] at this
    cases this
  · rcases List.mem_append.mp hc with hc | hc
    · exact ⟨(h1.2 c hc).1, hms c (h1.2 c hc).2⟩
    · refine ⟨?_, (h2.2 c hc).2⟩
      cases hb : bit st.may c
      · rfl
      · have := hsm c hb; rw [(h2.2 c hc).1] at this; cases this

theorem Good.mono {st st' a b : St} {es : List Ev} (h : Good j a b es) (h1 : MayLe st a) (h2 : MayLe b st') :
    Good j st st' es := by
  refine ⟨h.1, fun c hc ↦ ⟨?_, h2 c (h.2 c hc).2⟩⟩
  cases hb : bit st.may c
  · rfl
  · have := h1 c hb; rw [(h.2 c hc).1] at this; cases this

/-- Two places of a list whose images' concatenation has no repeats have disjoint images. -/
theorem nodup_flatMap_apart {α β : Type} {f : α → List β} {l : List α} (h : (l.flatMap f).Nodup) {i i' : ℕ}
    {a b : α} (hne : i ≠ i') (ha : l[i]? = some a) (hb : l[i']? = some b) {x y : β} (hx : x ∈ f a) (hy : y ∈ f b) :
    x ≠ y := by
  obtain ⟨-, hp⟩ := List.nodup_flatMap.mp h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hb
  rw [List.pairwise_iff_getElem] at hp
  intro hxy; subst hxy
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hp i i' hi hi' hlt hx hy
  · exact hp i' i hi' hi hlt hy hx

/-- Distinct site cells give apart sites. -/
theorem sitesApart_of_nodup {es : List Ev} (h : (siteCells j (calls es)).Nodup) : SitesApart j es := by
  intro i i' c c' s s' hne hc hc' hs hs'
  have mem : ∀ {d : Call} {t : B2C.Site}, siteOf j d = some t →
      t.q ∈ (match siteOf j d with
        | some s => s.q :: (if s.tgt = 0 then [] else [s.tgt])
        | none => []) ∧
      (t.tgt ≠ 0 → t.tgt ∈ (match siteOf j d with
        | some s => s.q :: (if s.tgt = 0 then [] else [s.tgt])
        | none => [])) := by
    intro d t ht
    rw [ht]
    exact ⟨List.mem_cons_self, fun h0 ↦ by simp [h0]⟩
  have key := fun {x y : ℕ} (hx : x ∈ _) (hy : y ∈ _) ↦ nodup_flatMap_apart h hne hc hc' (x := x) (y := y) hx hy
  refine ⟨key (mem hs).1 (mem hs').1, fun h0 ↦ ⟨fun heq ↦ ?_, key ((mem hs).2 h0) (mem hs').1⟩⟩
  have h0' : s'.tgt ≠ 0 := heq ▸ h0
  exact key ((mem hs).2 h0) ((mem hs').2 h0') heq

/-- A fresh write the run passes without a violation: unwritten before, written after. -/
theorem fresh_of {c : ℕ} {Y : St} (hc : has c = true) (h : (freshW c Y).bad = 0) :
    bit Y.may c = false ∧ bit (freshW c Y).may c = true := by
  unfold freshW at h ⊢
  rw [hc] at h ⊢
  cases hb : bit Y.may c
  · simp only [Bool.cond_true, Bool.cond_false, wrt]; exact ⟨trivial, bit_setb_self _ _⟩
  · simp only [hb, Bool.cond_true, bad1] at h; cases h

end Good

/-! ## Sites and checks -/

theorem beqL_eq : ∀ (a b : List ℕ), beqL a b = (a == b)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: a, y :: b => by
      simp only [beqL, beqL_eq a b, List.cons_beq_cons, beq_eq_nat_beq]

theorem siteBy_eq {q : Q} {j : ℕ} (hq : q.sites = (plumbOf j).sites) (c : Call) :
    siteBy q c.args c.rets = siteOf j c := by
  unfold siteBy siteOf idxs
  rw [hq]
  simp only [beqL_eq]

theorem siteOk_spec {q : Q} {args rets : List V} {nfp tgt r : ℕ} (h : siteOk q args rets nfp tgt r = true) :
    ∃ s, siteBy q args rets = some s ∧ s.q = nfp ∧ s.tgt = tgt ∧ s.r = r := by
  unfold siteOk at h
  split at h
  · rename_i s hs
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    exact ⟨s, hs, h.1.1, h.1.2, h.2⟩
  · cases h

theorem noSite_spec {q : Q} {args : List V} (h : noSite q args = true) : siteBy q args [] = none := by
  unfold noSite at h
  split at h
  · cases h
  · assumption

theorem memN_spec : ∀ {c : ℕ} {l : List ℕ}, memN c l = true → c ∈ l
  | _, [], h => by simp [memN] at h
  | c, d :: l, h => by
      simp only [memN, Bool.or_eq_true, Nat.beq_eq] at h
      rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (memN_spec h)

theorem inF_spec {q : Q} {c : ℕ} (h : inF q c = true) : 2 ≤ c ∧ c < q.fs := by
  simpa [CplK.inF] using h

theorem has_of_inF {q : Q} {c : ℕ} (h : inF q c = true) : has c = true := by
  have := (inF_spec h).1
  simp only [has, Nat.blt_eq]; omega

end
end LeanVM.Guest.Emit
