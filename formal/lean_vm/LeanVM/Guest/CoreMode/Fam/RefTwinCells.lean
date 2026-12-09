/-
  LeanVM.Guest.CoreMode.Fam.RefTwinCells

  The frames of two twin instances of the guest: valuations equal but at token values and temporaries
  (`TV`), the same path, the same callees' headers (`H_tv`), and the frames' cells offset by offset the
  same word or the words of one token value or temporary at its certificate cell (`C_tv`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefRetokBound
public import LeanVM.Guest.B2C.Defs
import LeanVM.Guest.B2C.Cells
import LeanVM.Guest.B2C.KRetemp
import LeanVM.Guest.B2C.ArmsFresh
import LeanVM.Guest.Memory.GuestFresh

/-!
# Twin frames

Two images of one tree re-chosen at its token values (`W1`, `W2` of their creators) and temporaries agree at
every other value (`TV`); no branch, table selector, frame run or callee site reads a token value or a
temporary, so their instances take the same paths (`walk_tv`), give their callees the same headers (`H_tv`) and
have frames whose cells match offset by offset (`CandRel`, `C_tv`): the same word, or the two words of one
token value or temporary at its certificate cell.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

section

open LeanVM.Guest.B2C

/-! ## Uses -/

mutual
theorem conds_sub_uses : ∀ s : Stmt, ∀ v ∈ Memory.Stmt.conds s, v ∈ Stmt.uses s
  | .ite c z n, v, h => by
    rw [Memory.Stmt.conds] at h
    rw [Stmt.uses]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · rcases List.mem_append.mp h with h | h
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (condsList_sub_uses z v h))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (condsList_sub_uses n v h))
  | .match_ x arms, v, h => by
    rw [Memory.Stmt.conds] at h
    rw [Stmt.uses]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (condsArms_sub_uses arms v h)
  | .callIf c _ _, v, h => by
    rw [Memory.Stmt.conds, List.mem_singleton] at h
    subst h; rw [Stmt.uses]; exact List.mem_cons_self
  | .dispatch x _ _ _, v, h => by
    rw [Memory.Stmt.conds, List.mem_singleton] at h
    subst h; rw [Stmt.uses]; exact List.mem_cons_self
  | .atom _, v, h => by simp [Memory.Stmt.conds] at h
  | .call .., v, h => by simp [Memory.Stmt.conds] at h
  | .ret _, v, h => by simp [Memory.Stmt.conds] at h

theorem condsList_sub_uses : ∀ ss : List Stmt, ∀ v ∈ Memory.Stmt.condsList ss, v ∈ Stmt.usesList ss
  | [], v, h => by rw [Memory.Stmt.condsList] at h; exact (List.not_mem_nil h).elim
  | s :: ss, v, h => by
    rw [Memory.Stmt.condsList] at h
    rw [Stmt.usesList]
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (conds_sub_uses s v h)
    · exact List.mem_append_right _ (condsList_sub_uses ss v h)

theorem condsArms_sub_uses : ∀ as : List (List Stmt), ∀ v ∈ Memory.Stmt.condsArms as, v ∈ Stmt.usesArms as
  | [], v, h => by rw [Memory.Stmt.condsArms] at h; exact (List.not_mem_nil h).elim
  | a :: as, v, h => by
    rw [Memory.Stmt.condsArms] at h
    rw [Stmt.usesArms]
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (condsList_sub_uses a v h)
    · exact List.mem_append_right _ (condsArms_sub_uses as v h)
end

/-- A value of a body's uses is no temporary of its function. -/
theorem not_temp_of_uses {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {v : V}
    (hv : v ∈ Stmt.usesList fn.body) : v ∉ coreProgram.temps f := fun ht => by
  rw [Program.temps, hf] at ht
  exact ((coreProgram_fresh fn (List.mem_of_find?_eq_some hf)).2 v ht).1 hv

theorem not_twin_np {S : Bool → FnId → Val → Val → Prop} {f f' : FnId} {σ σ' : Val} {b : List ℕ}
    {ks : List Memory.Tree} : ¬ (Memory.Tree.node f σ b ks).Twin S (.phantom f' σ') := by simp [Tree.Twin]

theorem not_twin_pn {S : Bool → FnId → Val → Val → Prop} {f f' : FnId} {σ σ' : Val} {b : List ℕ}
    {ks : List Memory.Tree} : ¬ (Memory.Tree.phantom f' σ').Twin S (.node f σ b ks) := by simp [Tree.Twin]

/-! ## Twin valuations -/

variable (tk : FnId → V → Bool) (W1 W2 : ℕ → E) (N : ℕ)

/-- A value re-chosen between the twins: a token value or a temporary. -/
def DV (f : FnId) (v : V) : Prop := tk f v = true ∨ v ∈ coreProgram.temps f

/-- Two words of one token below `N`, or one word. -/
def RW (x y : E) : Prop := x = y ∨ ∃ j < N, x = W1 j ∧ y = W2 j

/-- **The token values a node's path names**, or a phantom's token parameters, are the words of one
creator below `N`. -/
def NamedR : Bool → FnId → Val → Val → Prop
  | true, f, σ1, σ2 => ∃ fn es vs, coreProgram.find? f = some fn ∧ walk σ1 fn.body = .ret es vs ∧ ∀ p,
      tk f p = true → (p ∈ fn.params ∨ (∃ e ∈ es, p ∈ e.uses) ∨ p ∈ vs) → ∃ j < N, σ1 p = W1 j ∧ σ2 p = W2 j
  | false, f, σ1, σ2 => ∀ fn, coreProgram.find? f = some fn → ∀ p ∈ fn.params, tk f p = true →
      ∃ j < N, σ1 p = W1 j ∧ σ2 p = W2 j

/-- **Twin valuations**: equal but at token values and temporaries, the named token values the words of one
creator below `N`, a node's temporaries related by `Rt`. -/
def TV (Rt : E → E → Prop) (b : Bool) (f : FnId) (σ1 σ2 : Val) : Prop :=
  (∀ v, ¬ DV tk f v → σ2 v = σ1 v) ∧ NamedR tk W1 W2 N b f σ1 σ2 ∧
    (b = true → ∀ v ∈ coreProgram.temps f, Rt (σ1 v) (σ2 v))

variable {tk W1 W2 N}

theorem RW.refl (x : E) : RW W1 W2 N x x := Or.inl rfl

variable {tr : FnId → ℕ → Bool} {Rt : E → E → Prop}

/-- **Twin valuations take the same path.** -/
theorem walk_tv (hTT : TokTyped coreProgram tk tr) {b : Bool} {f : FnId} {σ1 σ2 : Val}
    (h : TV tk W1 W2 N Rt b f σ1 σ2) {fn : Fn} (hf : coreProgram.find? f = some fn) :
    walk σ2 fn.body = walk σ1 fn.body :=
  walk_congr_conds fn.body fun v hv => h.1 v fun hd => hd.elim
    (fun ht => by
      have := hTT.conds fn (List.mem_of_find?_eq_some hf) v hv
      rw [Program.id_of_find? hf] at this
      rw [this] at ht; cases ht)
    (fun ht => not_temp_of_uses hf (condsList_sub_uses _ v hv) ht)

theorem events_tv (hTT : TokTyped coreProgram tk tr) {b : Bool} {f : FnId} {σ1 σ2 : Val}
    (h : TV tk W1 W2 N Rt b f σ1 σ2) {bufs bufs' : List ℕ} {ks ks' : List Tree} :
    (Memory.Tree.node f σ2 bufs' ks').events coreProgram = (Memory.Tree.node f σ1 bufs ks).events coreProgram := by
  unfold Tree.events
  simp only [Tree.name, Tree.val]
  cases hf : coreProgram.find? f with
  | none => rfl
  | some fn => dsimp only; rw [walk_tv hTT h hf]

/-- The path's returned values. -/
theorem pathRets_tv (hTT : TokTyped coreProgram tk tr) {f : FnId} {σ1 σ2 : Val}
    (h : TV tk W1 W2 N Rt true f σ1 σ2) {bufs bufs' : List ℕ} {ks ks' : List Tree} :
    pathRets (.node f σ2 bufs' ks') = pathRets (.node f σ1 bufs ks) := by
  unfold pathRets
  simp only [Tree.name, Tree.val]
  cases hf : coreProgram.find? f with
  | none => rfl
  | some fn => dsimp only; rw [walk_tv hTT h hf]

/-- **Twin instances give their callees the same headers.** -/
theorem H_tv (hTT : TokTyped coreProgram tk tr) {I I' : Inst} (h : Inst.Twin (TV tk W1 W2 N Rt) I I') (i : ℕ) :
    H I' i = H I i := by
  obtain ⟨ht, hfp, -, hhdr, -, -⟩ := h
  rcases hI : I.t with ⟨f, σ, b, ks⟩ | ⟨f, σ⟩
  · rcases hI' : I'.t with ⟨f', σ', b', ks'⟩ | ⟨f', σ'⟩
    · rw [hI, hI', twin_node] at ht
      obtain ⟨hf, hb, hs, -⟩ := ht
      subst f' b'
      unfold H
      rw [hI, hI']
      simp only [Tree.name]
      rw [events_tv hTT hs (bufs := b) (ks := ks) (bufs' := b) (ks' := ks'), hhdr, hfp]
      cases idxOf f <;> rfl
    · rw [hI, hI'] at ht; exact (not_twin_np ht).elim
  · rcases hI' : I'.t with ⟨f', σ', b', ks'⟩ | ⟨f', σ'⟩
    · rw [hI, hI'] at ht; exact (not_twin_pn ht).elim
    · unfold H; rw [hI, hI']

/-! ## Candidate cells -/

/-- **Two candidate cells of twin frames**: one offset, one word or the two words of one token value or
temporary at its certificate cell, a token value's related by `RW`, a temporary's by `Rt`. -/
def CandRel (tk : FnId → V → Bool) (W1 W2 : ℕ → E) (N : ℕ) (Rt : E → E → Prop) (f : FnId) (σ1 σ2 : Val)
    (q1 q2 : ℕ × E) : Prop :=
  q2.1 = q1.1 ∧ (q2.2 = q1.2 ∨ ∃ v, q1.1 = cert f v ∧ q1.2 = σ1 v ∧ q2.2 = σ2 v ∧
    ((tk f v = true ∧ RW W1 W2 N (σ1 v) (σ2 v)) ∨ (v ∈ coreProgram.temps f ∧ Rt (σ1 v) (σ2 v))))

section Forall2

variable {α : Type} {R : α × E → α × E → Prop}

theorem forall₂_filter_fst [DecidableEq α] (hR : ∀ a b, R a b → b.1 = a.1) (p : α → Bool) :
    ∀ {L1 L2 : List (α × E)}, List.Forall₂ R L1 L2 →
      List.Forall₂ R (L1.filter fun q => p q.1) (L2.filter fun q => p q.1)
  | [], [], _ => .nil
  | a :: L1, b :: L2, .cons hab h => by
    have e := hR a b hab
    simp only [List.filter_cons, e]
    split
    · exact .cons hab (forall₂_filter_fst hR p h)
    · exact forall₂_filter_fst hR p h

theorem forall₂_dedupC {R : ℕ × E → ℕ × E → Prop} (hR : ∀ a b, R a b → b.1 = a.1) :
    ∀ {L1 L2 : List (ℕ × E)}, List.Forall₂ R L1 L2 → List.Forall₂ R (dedupC L1) (dedupC L2)
  | [], [], _ => .nil
  | a :: L1, b :: L2, .cons hab h => by
    rw [dedupC, dedupC]
    refine .cons hab ?_
    have e := hR a b hab
    rw [e]
    exact forall₂_filter_fst hR (fun x => !(x == a.1)) (forall₂_dedupC hR h)

theorem forall₂_frameE {R : ℕ × E → ℕ × E → Prop} (hR : ∀ a b, R a b → b.1 = a.1) (n : ℕ)
    {L1 L2 : List (ℕ × E)} (h : List.Forall₂ R L1 L2) : List.Forall₂ R (frameE n L1) (frameE n L2) :=
  forall₂_dedupC hR (forall₂_filter_fst hR (fun x => Nat.ble 2 x && Nat.blt x n) h)

theorem forall₂_mem {β γ : Type} {R : β → γ → Prop} :
    ∀ {L1 : List β} {L2 : List γ}, List.Forall₂ R L1 L2 → ∀ a ∈ L1, ∃ b ∈ L2, R a b
  | _, _, .nil, _, h => (List.not_mem_nil h).elim
  | _, _, .cons hab h, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr⟩ := forall₂_mem h a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem forall₂_mem_right {β γ : Type} {R : β → γ → Prop} :
    ∀ {L1 : List β} {L2 : List γ}, List.Forall₂ R L1 L2 → ∀ b ∈ L2, ∃ a ∈ L1, R a b
  | _, _, .nil, _, h => (List.not_mem_nil h).elim
  | _, _, .cons hab h, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hr⟩ := forall₂_mem_right h b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

theorem forall₂_map_self {β γ : Type} {R : γ → γ → Prop} {g1 g2 : β → γ} :
    ∀ (L : List β), (∀ x ∈ L, R (g1 x) (g2 x)) → List.Forall₂ R (L.map g1) (L.map g2)
  | [], _ => .nil
  | x :: L, h => .cons (h x List.mem_cons_self) (forall₂_map_self L fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem forall₂_flatMap {β γ : Type} {R : γ → γ → Prop} {g1 g2 : β → List γ} :
    ∀ (L : List β), (∀ x ∈ L, List.Forall₂ R (g1 x) (g2 x)) → List.Forall₂ R (L.flatMap g1) (L.flatMap g2)
  | [], _ => .nil
  | x :: L, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.rel_append (h x List.mem_cons_self) (forall₂_flatMap L fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem forall₂_refl {β : Type} {R : β → β → Prop} (hR : ∀ x, R x x) : ∀ L : List β, List.Forall₂ R L L
  | [] => .nil
  | x :: L => .cons (hR x) (forall₂_refl hR L)

end Forall2

/-- A candidate cell's word agreeing between the twins. -/
theorem candRel_eq {f : FnId} {σ1 σ2 : Val} {q1 q2 : ℕ × E} (h1 : q2.1 = q1.1) (h2 : q2.2 = q1.2) :
    CandRel tk W1 W2 N Rt f σ1 σ2 q1 q2 := ⟨h1, Or.inl h2⟩

/-- **A table selector reads no token value** of its function. -/
def ArmsTok (tk : FnId → V → Bool) : Prop :=
  (∀ f j, idxOf f = some j → ∀ a ∈ (plumbOf j).arms, tk f (V.n a.1) = false) ∧
    ∀ f j, idxOf f = some j → ∀ ch ∈ (plumbOf j).chains, tk f (V.n ch.2.1) = false ∧ tk f (V.n ch.2.2.2.1) = false

theorem temps_of_idx {f : FnId} {j : ℕ} (hj : idxOf f = some j) :
    coreProgram.temps f = Stmt.tmpsList (coreOf j).body := by
  obtain ⟨i, rfl, hi, -, hfind, hcore, -⟩ := fn_of_idx hj
  rw [Program.temps, hfind, hcore]

/-- **The frames of twin instances match cell by cell.** -/
theorem C_tv (hTT : TokTyped coreProgram tk tr) (hA : ArmsTok tk) {I1 I2 : Inst}
    (h : Inst.Twin (TV tk W1 W2 N Rt) I1 I2) :
    ∃ f σ1 σ2, (∃ bb kk, I1.t = .node f σ1 bb kk ∧ TV tk W1 W2 N Rt true f σ1 σ2 ∧
        List.Forall₂ (CandRel tk W1 W2 N Rt f σ1 σ2) (C I1) (C I2)) ∨
      (I1.t = .phantom f σ1 ∧ TV tk W1 W2 N Rt false f σ1 σ2 ∧
        List.Forall₂ (CandRel tk W1 W2 N (fun _ _ => False) f σ1 σ2) (C I1) (C I2)) := by
  obtain ⟨ht, hfp, -, hhdr, hkf, -⟩ := h
  -- values of a valuation list
  have hval : ∀ {R' : E → E → Prop} {f σ1 σ2} (_ : ∀ v, ¬ DV tk f v → σ2 v = σ1 v) (L : List V),
      (∀ v ∈ L, ¬ DV tk f v ∨ (tk f v = true ∧ RW W1 W2 N (σ1 v) (σ2 v)) ∨
        (v ∈ coreProgram.temps f ∧ R' (σ1 v) (σ2 v))) →
      List.Forall₂ (CandRel tk W1 W2 N R' f σ1 σ2) (valE f σ1 L) (valE f σ2 L) := by
    intro R' f σ1 σ2 hs1 L hL
    exact forall₂_map_self L fun v hv => by
      rcases hL v hv with hd | hd | hd
      · exact candRel_eq rfl (hs1 v hd)
      · exact ⟨rfl, Or.inr ⟨v, rfl, rfl, rfl, Or.inl hd⟩⟩
      · exact ⟨rfl, Or.inr ⟨v, rfl, rfl, rfl, Or.inr hd⟩⟩
  rcases hI1 : I1.t with ⟨f, σ1, b1, ks1⟩ | ⟨f, σ1⟩
  rotate_left
  · rcases hI2 : I2.t with ⟨f', σ2, b2, ks2⟩ | ⟨f', σ2⟩
    · rw [hI1, hI2] at ht; exact (not_twin_pn ht).elim
    rw [hI1, hI2, twin_phantom] at ht
    obtain ⟨hf, hs⟩ := ht
    subst f'
    refine ⟨f, σ1, σ2, Or.inr ⟨rfl, hs, ?_⟩⟩
    unfold C
    rw [hI1, hI2]
    simp only [Tree.name]
    cases hj : idxOf f with
    | none => exact .nil
    | some j =>
      refine forall₂_frameE (fun a b h => h.1) _ ?_
      unfold phantomE
      refine List.rel_append ?_ (by rw [hfp]; exact forall₂_refl (fun q => candRel_eq rfl rfl) _)
      obtain ⟨i, rfl, hi, -, hfind, hcore, -⟩ := fn_of_idx hj
      refine hval (R' := fun _ _ => False) hs.1 _ fun v hv => ?_
      by_cases hd : DV tk f v
      · rcases hd with htk | htm
        · refine Or.inr (Or.inl ⟨htk, ?_⟩)
          obtain ⟨j', hj', e1, e2⟩ := hs.2.1 _ hfind v (by rw [← hcore]; exact hv) htk
          exact Or.inr ⟨j', hj', e1, e2⟩
        · exfalso
          rw [Program.temps, hfind] at htm
          exact ((coreProgram_fresh _ (List.mem_of_find?_eq_some hfind)).2 v htm).2 (by rw [← hcore]; exact hv)
      · exact Or.inl hd
  rcases hI2 : I2.t with ⟨f', σ2, b2, ks2⟩ | ⟨f', σ2⟩
  rotate_left
  · rw [hI1, hI2] at ht; exact (not_twin_np ht).elim
  · rw [hI1, hI2, twin_node] at ht
    obtain ⟨hf, hb, hs, -⟩ := ht
    subst f' b2
    refine ⟨f, σ1, σ2, Or.inl ⟨b1, ks1, rfl, hs, ?_⟩⟩
    unfold C
    rw [hI1, hI2]
    simp only [Tree.name]
    cases hj : idxOf f with
    | none => exact .nil
    | some j =>
      refine forall₂_frameE (fun a b h => h.1) _ ?_
      obtain ⟨i, rfl, hi, -, hfind, hcore, -⟩ := fn_of_idx hj
      have hev : I2.t.events coreProgram = I1.t.events coreProgram := by
        rw [hI1, hI2]; exact events_tv hTT hs
      have htmp := temps_of_idx hj
      unfold nodeE
      rw [hev, show pathRets I2.t = pathRets I1.t by rw [hI1, hI2]; exact pathRets_tv hTT hs]
      -- the parts
      have p1 := hval (R' := Rt) hs.1 (coreProgram.temps f) fun v hv => Or.inr (Or.inr ⟨hv, hs.2.2 rfl v hv⟩)
      have p2 : List.Forall₂ (CandRel tk W1 W2 N Rt f σ1 σ2) (runsE f σ1 (I1.t.events coreProgram))
          (runsE f σ2 (I1.t.events coreProgram)) := by
        unfold runsE
        refine forall₂_flatMap _ fun e he => ?_
        cases e with
        | atom a =>
          cases a with
          | frameAddr p run =>
            cases run with
            | nil => exact .nil
            | cons r rs =>
              obtain ⟨D, hty⟩ := events_typed (tr := tr) (f := f) (σ := σ1) (bufs := []) (kids := []) hTT _
                (by rw [hI1] at he; exact he)
              have hu : ∀ v ∈ r :: rs, σ2 v = σ1 v := fun v hv => hs.1 v fun hd => hd.elim
                (fun htk => by
                  have := hty v (by simp only [atomUses, atomTmps, List.append_nil]; exact List.mem_cons_of_mem _ hv)
                  rw [this] at htk; cases htk)
                (fun htm => by
                  obtain ⟨fn', es', vs', hf', hw', -⟩ := hs.2.1
                  have hev' : I1.t.events coreProgram = es' := by rw [hI1]; exact events_node hf' hw'
                  rw [hev'] at he
                  have hw := walk_within (σ := σ1) fn'.body
                  rw [hw'] at hw
                  exact not_temp_of_uses hf' (hw.1 _ he v (by simp [Ev.uses, atomUses, hv])) htm)
              show List.Forall₂ _ ((r :: rs).mapIdx fun k v => (cert f r + k, σ1 v))
                ((r :: rs).mapIdx fun k v => (cert f r + k, σ2 v))
              have e : ((r :: rs).mapIdx fun k v => (cert f r + k, σ2 v)) =
                  (r :: rs).mapIdx fun k v => (cert f r + k, σ1 v) := by
                refine List.ext_getElem (by simp) fun k h1 h2 => ?_
                simp only [List.getElem_mapIdx]
                rw [hu _ (List.getElem_mem _)]
              rw [e]; exact forall₂_refl (fun q => candRel_eq rfl rfl) _
          | _ => exact .nil
        | _ => exact .nil
      have p3 : List.Forall₂ (CandRel tk W1 W2 N Rt f σ1 σ2)
          ((plumbOf (i + 1)).stat.map fun q => (q.1, q.2.word I1.fp))
          ((plumbOf (i + 1)).stat.map fun q => (q.1, q.2.word I2.fp)) := by
        rw [hfp]; exact forall₂_refl (fun q => candRel_eq rfl rfl) _
      have p4 := hval (R' := Rt) hs.1 (namedOf (coreOf (i + 1)).params (I1.t.events coreProgram) (pathRets I1.t))
          fun v hv => by
        by_cases hd : DV tk f v
        · obtain ⟨fn', es', vs', hf', hw', hnm⟩ := hs.2.1
          rw [hfind, Option.some.injEq] at hf'
          subst hf'
          have hev' : I1.t.events coreProgram = es' := by rw [hI1]; exact events_node hfind hw'
          have hpr : pathRets I1.t = vs' := by
            rw [hI1]; unfold pathRets; simp only [Tree.name, Tree.val, hfind, hw']
          rw [namedOf, hev', hpr, hcore] at hv
          have hu : v ∈ coreProgram[i].params ∨ (∃ e ∈ es', v ∈ e.uses) ∨ v ∈ vs' := by
            rcases List.mem_append.mp hv with hv | hv
            · rcases List.mem_append.mp hv with hv | hv
              · exact Or.inl hv
              · obtain ⟨e, he, hve⟩ := List.mem_flatMap.mp hv
                exact Or.inr (Or.inl ⟨e, he, hve⟩)
            · exact Or.inr (Or.inr hv)
          rcases hd with htk | htm
          · obtain ⟨j', hj', e1, e2⟩ := hnm v htk hu
            exact Or.inr (Or.inl ⟨htk, Or.inr ⟨j', hj', e1, e2⟩⟩)
          · exfalso
            have hw := walk_within (σ := σ1) coreProgram[i].body
            rw [hw'] at hw
            have hfr := (coreProgram_fresh _ (List.mem_of_find?_eq_some hfind)).2 v
              (by rw [Program.temps, hfind] at htm; exact htm)
            rcases hu with hp | ⟨e, he, hve⟩ | hvv
            · exact hfr.2 hp
            · exact hfr.1 (hw.1 e he v hve)
            · exact hfr.1 (hw.2.2 v hvv)
        · exact Or.inl hd
      have p5 : List.Forall₂ (CandRel tk W1 W2 N Rt f σ1 σ2) (siteE (i + 1) I1 (I1.t.events coreProgram))
          (siteE (i + 1) I2 (I1.t.events coreProgram)) := by
        unfold siteE
        rw [hkf]; exact forall₂_refl (fun q => candRel_eq rfl rfl) _
      have p6 : List.Forall₂ (CandRel tk W1 W2 N Rt f σ1 σ2)
          ((plumbOf (i + 1)).arms.map fun a => (a.2.1, armWord σ1 a.1 a.2.2))
          ((plumbOf (i + 1)).arms.map fun a => (a.2.1, armWord σ2 a.1 a.2.2)) := by
        refine forall₂_map_self _ fun a ha => candRel_eq rfl ?_
        unfold armWord
        rw [hs.1 (V.n a.1) fun hd => hd.elim (fun ht => by rw [hA.1 f _ hj a ha] at ht; cases ht)
          (fun ht => by rw [htmp] at ht; exact armsFresh.1 _ a ha ht)]
      have p7 : List.Forall₂ (CandRel tk W1 W2 N Rt f σ1 σ2) ((plumbOf (i + 1)).chains.flatMap (chainE σ1))
          ((plumbOf (i + 1)).chains.flatMap (chainE σ2)) := by
        refine forall₂_flatMap _ fun ch hch => ?_
        have e1 := hs.1 (V.n ch.2.1) fun hd => hd.elim (fun ht => by rw [(hA.2 f _ hj ch hch).1] at ht; cases ht)
          (fun ht => by rw [htmp] at ht; exact (armsFresh.2 _ ch hch).1 ht)
        have e2 := hs.1 (V.n ch.2.2.2.1) fun hd => hd.elim (fun ht => by rw [(hA.2 f _ hj ch hch).2] at ht; cases ht)
          (fun ht => by rw [htmp] at ht; exact (armsFresh.2 _ ch hch).2 ht)
        have e3 : chainE σ2 ch = chainE σ1 ch := by
          unfold chainE armWord; rw [e1, e2]
        rw [e3]; exact forall₂_refl (fun q => candRel_eq rfl rfl) _
      exact List.rel_append (List.rel_append (List.rel_append (List.rel_append (List.rel_append
        (List.rel_append (List.rel_append p1 p2) p3) p4) p5) p6) p7) (forall₂_refl (fun q => candRel_eq rfl rfl) _)

end

end

end LeanVM.Guest.EndExec
