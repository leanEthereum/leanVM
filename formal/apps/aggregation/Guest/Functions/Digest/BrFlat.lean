/-
  Guest.Functions.Digest.BrFlat

  Bodies of flat statements and branches, placed by a tree of honest shape: the statements a
  valuation runs are a flat list, which `Functions.completeAt_flatDTBR`'s argument places.
-/

module

public import Guest.Functions.Tables.FlatAtT
import Guest.Memory.SelArm
import Guest.Memory.GuestWf

/-!
# Branch-flat bodies, placed

A branch-flat statement (`brFlat`) is a flat one without a branch, or a branch whose arms are
branch-flat. Under `σ` such a block runs a flat list, `selL σ`: each branch's condition (the branch
without arms, `Stmt.flat`) then its taken arm's statements. `walk_selL`: the block's walk is the
flat walk of `selL σ`.

`completeAt_selDTBR`: `completeAt_flatDTBR` for a function whose walk at the valuation is that of
a flat list `pre` (`selL σ` of its body, the branches fixed by the arguments), not its body.
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Functions (flEvs DispOk flatCalls loadsEv bufL kidsFromInT_mono LowDef CompleteAtDTBR KidsDTB
  kidsBoundL Kid OutsOk CallsMatch Returns)
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common.Parameters

@[expose] public section

mutual
/-- A flat statement without a branch, or a branch whose arms are branch-flat. -/
def brFlat : Stmt → Bool
  | .ite _ z n => brFlatL z && brFlatL n
  | .atom _ => true
  | .call .. => true
  | .callIf .. => true
  | .dispatch .. => true
  | _ => false

/-- `brFlat` of a block. -/
def brFlatL : List Stmt → Bool
  | [] => true
  | s :: ss => brFlat s && brFlatL ss
end

mutual
/-- The statements a branch-flat statement runs under `σ`: a branch's condition (the branch without
arms) and its taken arm's, another statement itself. -/
noncomputable def selS (σ : Val) : Stmt → List Stmt
  | .ite c z n => .ite c [] [] :: (if σ c = 0 then selL σ z else selL σ n)
  | .atom a => [.atom a]
  | .call f a r => [.call f a r]
  | .callIf c f a => [.callIf c f a]
  | .dispatch x fs a r => [.dispatch x fs a r]
  | .match_ x arms => [.match_ x arms]
  | .ret vs => [.ret vs]

/-- `selS` of a block. -/
noncomputable def selL (σ : Val) : List Stmt → List Stmt
  | [] => []
  | s :: ss => selS σ s ++ selL σ ss
end

theorem selL_append (σ : Val) (a b : List Stmt) : selL σ (a ++ b) = selL σ a ++ selL σ b := by
  induction a with
  | nil => rfl
  | cons s a ih => rw [List.cons_append, selL, selL, ih, List.append_assoc]

/-- A statement other than a branch. -/
def notIte : Stmt → Bool
  | .ite .. => false
  | _ => true

theorem selL_of_notIte (σ : Val) : ∀ l : List Stmt, l.all notIte = true → selL σ l = l
  | [], _ => rfl
  | s :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [selL, selL_of_notIte σ l h.2]
    cases s <;> first | rfl | simp [notIte] at h

theorem selL_ite (σ : Val) (c : V) (z n : List Stmt) :
    selL σ [.ite c z n] = .ite c [] [] :: (if σ c = 0 then selL σ z else selL σ n) := by
  rw [selL, selL, selS, List.append_nil]

private theorem flEvs_cond (σ : Val) (c : V) : flEvs σ (.ite c [] []) = [.inK c] := by
  simp [flEvs, Functions.atomsOf]

mutual
theorem walk1_selS (σ : Val) : ∀ s : Stmt, brFlat s = true → (∀ t ∈ selS σ s, DispOk σ t) →
    walk1 σ s = .fall ((selS σ s).flatMap (flEvs σ))
  | .ite c z n, h, hd => by
    simp only [brFlat, Bool.and_eq_true] at h
    rw [walk1, selS, List.flatMap_cons, flEvs_cond]
    by_cases h0 : σ c = 0
    · simp only [h0, ↓reduceIte] at ⊢
      rw [walk_selL σ z h.1 fun t ht => hd t (by rw [selS, ite_eq_left h0]; exact List.mem_cons_of_mem _ ht)]
      rfl
    · simp only [h0, ↓reduceIte] at ⊢
      rw [walk_selL σ n h.2 fun t ht => hd t (by rw [selS, ite_eq_right h0]; exact List.mem_cons_of_mem _ ht)]
      rfl
  | .atom a, _, hd => by
    rw [Functions.walk1_flat σ _ rfl (hd _ (by simp [selS])), selS, List.flatMap_singleton]
  | .call .., _, hd => by
    rw [Functions.walk1_flat σ _ rfl (hd _ (by simp [selS])), selS, List.flatMap_singleton]
  | .callIf .., _, hd => by
    rw [Functions.walk1_flat σ _ rfl (hd _ (by simp [selS])), selS, List.flatMap_singleton]
  | .dispatch .., _, hd => by
    rw [Functions.walk1_flat σ _ rfl (hd _ (by simp [selS])), selS, List.flatMap_singleton]
  | .match_ .., h, _ => by simp [brFlat] at h
  | .ret _, h, _ => by simp [brFlat] at h

theorem walk_selL (σ : Val) : ∀ l : List Stmt, brFlatL l = true → (∀ t ∈ selL σ l, DispOk σ t) →
    walk σ l = .fall ((selL σ l).flatMap (flEvs σ))
  | [], _, _ => rfl
  | s :: l, h, hd => by
    simp only [brFlatL, Bool.and_eq_true] at h
    rw [selL] at hd ⊢
    rw [walk, walk1_selS σ s h.1 fun t ht => hd t (List.mem_append_left _ ht),
      walk_selL σ l h.2 fun t ht => hd t (List.mem_append_right _ ht), Out.seq, Out.pre,
      List.flatMap_append]
end

/-- **A branch-flat block, then a `ret`, walks the flat list it runs.** -/
theorem walk_selL_ret (σ : Val) (vs : List V) (l : List Stmt) (h : brFlatL l = true)
    (hd : ∀ t ∈ selL σ l, DispOk σ t) :
    walk σ (l ++ [.ret vs]) = .ret ((selL σ l).flatMap (flEvs σ)) vs := by
  rw [walk_append, walk_selL σ l h hd]
  simp [walk, walk1, Out.seq, Out.pre]

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`Functions.relAtInT_flat` for a walk that runs a flat list `pre`.** -/
theorem relAtInT_flatW {rd : Reader} {R D Dk : ℕ → Prop} {fp N : ℕ} {f : FnId} {fn : Fn}
    (hf : coreProgram.find? f = some fn) (hl : coreProgram.loop f = false) {args rets : List E}
    {pre : List Stmt} {vs : List V} (hst : pre.all Stmt.flat = true)
    (haddrs : pre.filterMap Main.Stmt.addrS = []) {sizes : List ℕ} {own : List (List E)}
    (hown : List.Forall₂ (fun c s => c.length ≤ s) own sizes) {C : CallRel} {σ : Val}
    (hp : fn.params.map σ = args) (hw : walk σ fn.body = .ret (pre.flatMap (flEvs σ)) vs)
    (hh : Stmt.HoldsList C rd σ fn.body False (fun r => r = rets))
    (hsz : (pre.filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG (σ s)) = sizes)
    (hbuf : ((pre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
      (bases (fp + fs f) sizes).map (fun b => ofK (addressOfIndex b))) (Ts : List (Tree → Prop))
    (hk : KidsFromInT coreProgram fs cert rd σ (fun i => R i ∨ RegionL (bufL (fp + fs f) sizes own) i)
      (fun _ => False) (flatCalls pre σ) Ts (fp + fs f + sizes.sum) N Dk)
    (hld : ∀ q ∈ pre.flatMap (loadsEv σ), ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
      (R i ∨ RegionL (bufL (fp + fs f) sizes own) i ∨ Dk i))
    (hD : ∀ i, D i → RegionL (bufL (fp + fs f) sizes own) i ∨ Dk i) :
    RelAtInT coreProgram fs cert rd R D fp (fs f + sizes.sum + N) f args rets
      (fun t => ∃ ks, t = .node f σ sizes ks ∧ KidsT (flatCalls pre σ) Ts ks) := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := Functions.flat_parts σ pre hst
  have hsat := walk_sat (P := coreProgram) fn.body (coreProgram_wf fn (List.mem_of_find?_eq_some hf)) hh
  rw [hw] at hsat
  have hal : allocs σ (pre.flatMap (flEvs σ)) = sizes := by rw [i2, hsz]
  have hown' : ∀ i, RegionL (bufL (fp + fs f) sizes own) i →
      ownData cert fp (fp + fs f) f sizes (pre.flatMap (flEvs σ)) i :=
    fun i hi => Or.inl (Functions.bufL_region _ _ _ hown i hi)
  have hk' : KidsFromInT coreProgram fs cert rd σ
      (fun i => R i ∨ ownData cert fp (fp + fs f) f (allocs σ (pre.flatMap (flEvs σ))) (pre.flatMap (flEvs σ)) i)
      (fun _ => False) (calls (pre.flatMap (flEvs σ))) Ts (fp + fs f + (allocs σ (pre.flatMap (flEvs σ))).sum)
      N Dk := by
    rw [hal, i4]
    exact kidsFromInT_mono (fun i h => h.imp_right (hown' i)) hk
  obtain ⟨t, ht, ks, rfl, hkT⟩ := relAtInWT_of_walk (R := R) (D := D) (Dk := Dk) coreProgram_wf hf (Or.inl hl)
    hp hw hsat.2 (fun e he => (hsat.1 e he).1) (by rw [hal, i1]; exact hbuf) (by rw [i3, haddrs]; simp) Ts hk'
    (fun A hA => by
      rw [i5] at hA
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hA
      obtain ⟨i, hi, h | h | h⟩ := hld q hq
      · exact ⟨i, hi, Or.inr (Or.inl h)⟩
      · exact ⟨i, hi, Or.inl (by rw [hal]; exact hown' i h)⟩
      · exact ⟨i, hi, Or.inr (Or.inr h)⟩)
    (fun i hi => by rw [hal]; exact (hD i hi).imp_left (hown' i))
  rw [hal] at ht
  rw [i4] at hkT
  exact ⟨_, ht, ks, rfl, hkT⟩

/-- **`Functions.completeAt_flatDTBR` for a function whose walk runs a flat list `pre`**: at the
valuation, the body holds and walks `pre`'s events (`walk_selL_ret` for a branch-flat body, the
branches fixed by the arguments). The tree is of honest shape with the calls `flatCalls pre`. -/
theorem completeAt_selDTBR {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) (κ : ℕ) (Lin : Layout) (args rets : List E)
    {pre : List Stmt} {vs : List V} (hst : pre.all Stmt.flat = true)
    (haddrs : pre.filterMap Main.Stmt.addrS = []) (sizes : List ℕ) (own : ℕ → List (List E))
    (hown : ∀ fp, List.Forall₂ (fun c s => c.length ≤ s) (own fp) sizes) (kids : ℕ → List Kid)
    (Q : Reader → Val → Prop) (Ts : List (Tree → Prop)) (Bs : List ℕ) (KB : ℕ)
    (hkc : ∀ fp, KidsDTB fs cert κ (kids fp) Ts Bs) (hKB : ∀ fp, kidsBoundL fs (kids fp) Bs ≤ KB)
    (hkl : ∀ fp, (kids fp).length ≤ Ts.length)
    (hkr : ∀ fp, ∀ k ∈ kids fp, k.taken = true → ∀ i, RegionL k.Lin i →
      RegionL Lin i ∨ RegionL (bufL (fp + fs f) sizes (own fp)) i)
    (hkm : ∀ fp rd, MemL rd (bufL (fp + fs f) sizes (own fp)) → MemL rd Lin → ∀ k ∈ kids fp,
      MemL rd k.Lin)
    (hσ : ∀ fp (outs : List (List E × Layout)), OutsOk (kids fp) outs → ∀ rd, LowDef κ rd →
      MemL rd (bufL (fp + fs f) sizes (own fp)) → MemL rd Lin →
      ∃ σ : Val, fn.params.map σ = args ∧ walk σ fn.body = .ret (pre.flatMap (flEvs σ)) vs ∧
        Stmt.HoldsList (coreProgram.Rel rd) rd σ fn.body False (fun r => r = rets) ∧
        (pre.filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG (σ s)) = sizes ∧
        ((pre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
          (bases (fp + fs f) sizes).map (fun b => ofK (addressOfIndex b)) ∧
        CallsMatch σ (flatCalls pre σ) (kids fp) outs ∧
        (∀ q ∈ pre.flatMap (loadsEv σ), ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 =
            addressOfIndex i ∧
          (RegionL Lin i ∨ RegionL (bufL (fp + fs f) sizes (own fp)) i)) ∧ Q rd σ) :
    CompleteAtDTBR fs cert κ f Lin args (Returns rets)
      (fun rd ↦ Budget.NodeHonest coreProgram f (Q rd) (flatCalls pre) (fun _ ↦ sizes) Ts)
      (fs f + sizes.sum + KB) := by
  intro fp
  obtain ⟨N, L, outs, hNB, ho, hW, hD, -, hK⟩ := Functions.kidsFromInT_of_kidsDTB (fs := fs) (cert := cert) κ
    (kids fp) Ts Bs (hkc fp) (fp + fs f + sizes.sum)
  refine ⟨fs f + sizes.sum + N, bufL (fp + fs f) sizes (own fp) ++ L, rets, [],
    by have := hKB fp; omega, ⟨rfl, rfl⟩, ?_,
    by simpa using Functions.disj_append (Functions.bufL_disj _ _ _ (hown fp)) hD (Functions.bufL_within _ _ _ (hown fp)) hW le_rfl,
    fun rd hlow hL => ?_⟩
  · simp only [List.nil_append, Functions.within_append]
    exact ⟨(Functions.bufL_within _ _ _ (hown fp)).mono (by omega) (by omega), hW.mono (by omega) (by omega)⟩
  simp only [List.nil_append] at hL
  obtain ⟨hLm, hLin⟩ := Main.memL_append.mp hL
  obtain ⟨hB, hLk⟩ := Main.memL_append.mp hLm
  obtain ⟨σ, hp, hw, hh, hsz, hbuf, hcm, hld, hQ⟩ := hσ fp outs ho rd hlow hB hLin
  obtain ⟨t, ht, ks, rfl, hkT⟩ := relAtInT_flatW (R := RegionL Lin) (D := RegionL []) hf hl hst haddrs
    (hown fp) hp hw hh hsz hbuf Ts (hK rd σ _ _ _ hcm hlow hLk (Functions.memL_lins (hkm fp rd hB hLin))
      (Functions.regionsOk_of fun k hk ht i hi => Or.inl (hkr fp k hk ht i hi)))
    (fun q hq => (hld q hq).imp fun _ h => ⟨h.1, h.2.imp_right Or.inl⟩)
    (fun i hi => by obtain ⟨q, hq, _⟩ := hi; simp at hq)
  refine ⟨_, ht, σ, ks, rfl, hQ, fun fn' es' vs' hf' hw' => ?_,
    (Functions.callsMatch_length hcm).trans_le (hkl fp), hkT⟩
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  rw [hw, Out.ret.injEq] at hw'
  rw [← hw'.1]
  exact (Functions.flat_parts σ pre hst).2.2.2.1

end
end LeanVM.Guest.Functions.Digest
