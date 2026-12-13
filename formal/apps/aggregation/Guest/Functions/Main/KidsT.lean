/-
  Guest.Functions.Main.KidsT

  The placed relation's composition with predicates on the callees' trees: a callee complete by
  a tree satisfying `T` puts a tree satisfying `T` among its caller's children.
-/

module

public import Guest.Memory.Regions
public import Guest.Memory.Uniform

/-!
# Callees' trees with predicates

`RelAtInT … T`, `RelAtInCT … T`: `RelAtIn`, `RelAtInC` by a tree satisfying `T`. `KidsFromInT …
Ts`: `KidsFromIn`, the `j`-th entered callee by a tree satisfying `Ts[j]` (no constraint past
`Ts`). `KidsT cs Ts ks`: the entered callees' trees satisfy their predicates.
`relAtInWT_of_walk`: `relAtIn_of_walk` (same proof), its tree the node at the walk's valuation
with children satisfying `KidsT`; `relAtInWT_of_walk_loop` likewise for a loop iteration,
its tail call's tree satisfying `Tt`.
`CompleteAtDT … T`: `CompleteAtD` by a tree satisfying `T`. `CompleteAtL … T Bd`: a loop helper
from an iteration on, its frames at any `fp` and the rest at any `c` past them, its words satisfying
`Bd`; `completeAtL_tail` the next iteration's or the last phantom.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core Common.Parameters

@[expose] public section

variable (P : Core.Program) (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-- **`RelAtIn` by a tree satisfying `T`.** -/
def RelAtInT (rd : Reader) (R D : ℕ → Prop) (fp n : ℕ) (f : FnId) (args rets : List E)
    (T : Tree → Prop) : Prop :=
  ∃ t : Tree, (t.name = f ∧ t.Valid P rd args rets ∧ t.BufsOk P ∧
    t.Placed P fs cert (fp, fp + t.block fs P.loop) ∧ t.total fs = n ∧
    t.LoadsIn P fs cert R (fp, fp + t.block fs P.loop) ∧
    ∀ i, D i → t.Data P fs cert (fp, fp + t.block fs P.loop) i) ∧ T t

/-- **`RelAtInC` by a tree satisfying `T`.** -/
def RelAtInCT (rd : Reader) (R D : ℕ → Prop) (fp c B n : ℕ) (f : FnId) (args rets : List E)
    (T : Tree → Prop) : Prop :=
  ∃ t : Tree, (t.name = f ∧ t.Valid P rd args rets ∧ t.BufsOk P ∧ t.Placed P fs cert (fp, c) ∧
    t.block fs P.loop = B ∧ t.total fs = B + n ∧ t.LoadsIn P fs cert R (fp, c) ∧
    ∀ i, D i → t.Data P fs cert (fp, c) i) ∧ T t

/-- **`KidsFromIn`, the entered callees by trees satisfying `Ts`.** -/
def KidsFromInT (rd : Reader) (σ : Val) (R : ℕ → Prop) :
    (ℕ → Prop) → List Call → List (Tree → Prop) → ℕ → ℕ → (ℕ → Prop) → Prop
  | Dacc, [], _, _, n, Dend => n = 0 ∧ ∀ i, Dend i → Dacc i
  | Dacc, c :: cs, Ts, b, n, Dend => ∃ (m n' : ℕ) (Rk Dk : ℕ → Prop), n = m + n' ∧
      (∀ i, Rk i → R i ∨ Dacc i) ∧
      (if c.taken then RelAtInT P fs cert rd Rk Dk b m c.f (c.args.map σ) (c.rets.map σ)
          (Ts.headD fun _ => True)
        else m = fs (tailKey c.f)) ∧
      KidsFromInT rd σ R (fun i => Dacc i ∨ (c.taken = true ∧ Dk i)) cs Ts.tail (b + m) n' Dend

/-- The entered callees' trees satisfy their predicates. -/
def KidsT : List Call → List (Tree → Prop) → List Tree → Prop
  | c :: cs, T :: Ts, k :: ks => (c.taken = true → T k) ∧ KidsT cs Ts ks
  | _, _, _ => True

variable {P fs cert}

theorem RelAtInT.relAtIn {rd : Reader} {R D : ℕ → Prop} {fp n : ℕ} {f : FnId} {args rets : List E}
    {T : Tree → Prop} (h : RelAtInT P fs cert rd R D fp n f args rets T) :
    RelAtIn P fs cert rd R D fp n f args rets :=
  let ⟨t, ht, _⟩ := h
  ⟨t, ht⟩

theorem RelAtIn.relAtInT {rd : Reader} {R D : ℕ → Prop} {fp n : ℕ} {f : FnId} {args rets : List E}
    (h : RelAtIn P fs cert rd R D fp n f args rets) :
    RelAtInT P fs cert rd R D fp n f args rets fun _ => True :=
  let ⟨t, ht⟩ := h
  ⟨t, ht, trivial⟩

/-- **`KidsFromInT` without its trees' predicates.** -/
theorem KidsFromInT.kidsFromIn {rd : Reader} {σ : Val} {R : ℕ → Prop} :
    ∀ {Dacc : ℕ → Prop} {cs : List Call} {Ts : List (Tree → Prop)} {b n : ℕ} {Dend : ℕ → Prop},
      KidsFromInT P fs cert rd σ R Dacc cs Ts b n Dend → KidsFromIn P fs cert rd σ R Dacc cs b n Dend
  | _, [], _, _, _, _, h => h
  | _, c :: _, _, _, _, _, ⟨m, n', Rk, Dk, hn, hR, hc, hk⟩ => by
    refine ⟨m, n', Rk, Dk, hn, hR, ?_, hk.kidsFromIn⟩
    by_cases ht : c.taken = true
    · simp only [ht, ↓reduceIte] at hc ⊢
      exact hc.relAtIn
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hc ⊢
      exact hc

/-- **A loop entered fresh**, by a tree satisfying `T`. -/
theorem RelAtInCT.relAtInT {rd : Reader} {R D : ℕ → Prop} {fp B n : ℕ} {f : FnId}
    {args rets : List E} {T : Tree → Prop}
    (h : RelAtInCT P fs cert rd R D fp (fp + B) B n f args rets T) :
    RelAtInT P fs cert rd R D fp (B + n) f args rets T := by
  obtain ⟨t, ⟨hn, hv, hb, hp, hB, ht, hl, hd⟩, hT⟩ := h
  subst hB
  exact ⟨t, ⟨hn, hv, hb, hp, ht, hl, hd⟩, hT⟩

variable {rd : Reader} {σ : Val}

/-- The callee of one frame, by a tree satisfying `T`. -/
theorem kid_ofInT {c : Call} {b m : ℕ} {Rk Dk : ℕ → Prop} {T : Tree → Prop}
    (hc : c.taken = false → P.Takes c.f c.args.length = true)
    (h : if c.taken then RelAtInT P fs cert rd Rk Dk b m c.f (c.args.map σ) (c.rets.map σ) T
      else m = fs (tailKey c.f)) :
    ∃ k : Tree, Tree.KidsValid P rd σ [c] [k] ∧ k.BufsOk P ∧
      k.Placed P fs cert (b, b + k.block fs P.loop) ∧ k.total fs = m ∧
      k.LoadsIn P fs cert Rk (b, b + k.block fs P.loop) ∧
      (c.taken = true → ∀ i, Dk i → k.Data P fs cert (b, b + k.block fs P.loop) i) ∧
      (c.taken = true → T k) := by
  by_cases ht : c.taken = true
  · rw [ite_eq_left ht] at h
    obtain ⟨k, ⟨hn, hv, hb, hp, htot, hl, hd⟩, hT⟩ := h
    exact ⟨k, ⟨hn, by rw [ite_eq_left ht]; exact hv, trivial⟩, hb, hp, htot, hl, fun _ => hd,
      fun _ => hT⟩
  · rw [ite_eq_right ht] at h
    obtain ⟨k, hkv, hkb, hkp, hkt, hkl, hkd⟩ := kid_ofIn (P := P) (fs := fs) (cert := cert) (rd := rd)
      (σ := σ) (b := b) (m := m) (Rk := Rk) (Dk := Dk) hc (by rw [ite_eq_right ht]; exact h)
    exact ⟨k, hkv, hkb, hkp, hkt, hkl, hkd, fun h' => absurd h' ht⟩

/-- A loop's tail call, by a tree satisfying `T`. -/
theorem kid_ofInCT {c : Call} {fp cur B m : ℕ} {Rk Dk : ℕ → Prop} {T : Tree → Prop}
    (hc : c.taken = false → P.Takes c.f c.args.length = true)
    (h : if c.taken then
        RelAtInCT P fs cert rd Rk Dk fp cur B m c.f (c.args.map σ) (c.rets.map σ) T
      else B = fs (tailKey c.f) ∧ m = 0) :
    ∃ k : Tree, Tree.KidsValid P rd σ [c] [k] ∧ k.BufsOk P ∧ k.Placed P fs cert (fp, cur) ∧
      k.block fs P.loop = B ∧ k.total fs = B + m ∧ k.LoadsIn P fs cert Rk (fp, cur) ∧
      (c.taken = true → ∀ i, Dk i → k.Data P fs cert (fp, cur) i) ∧ (c.taken = true → T k) := by
  by_cases ht : c.taken = true
  · rw [ite_eq_left ht] at h
    obtain ⟨k, ⟨hn, hv, hb, hp, hB, htot, hl, hd⟩, hT⟩ := h
    exact ⟨k, ⟨hn, by rw [ite_eq_left ht]; exact hv, trivial⟩, hb, hp, hB, htot, hl, fun _ => hd,
      fun _ => hT⟩
  · rw [ite_eq_right ht] at h
    obtain ⟨k, hkv, hkb, hkp, hkB, hkt, hkl, hkd⟩ := kid_ofInC (P := P) (fs := fs) (cert := cert)
      (rd := rd) (σ := σ) (fp := fp) (cur := cur) (B := B) (m := m) (Rk := Rk) (Dk := Dk) hc
      (by rw [ite_eq_right ht]; exact h)
    exact ⟨k, hkv, hkb, hkp, hkB, hkt, hkl, hkd, fun h' => absurd h' ht⟩

/-- The callees of `KidsFromIn`, placed one after another from `b`. -/
theorem kids_of_kidsFromInT (R : ℕ → Prop) : ∀ (cs : List Call) (Ts : List (Tree → Prop)) (Dacc : ℕ → Prop) (b n : ℕ)
    (Dend : ℕ → Prop), (∀ c ∈ cs, c.taken = false → P.Takes c.f c.args.length = true) →
    KidsFromInT P fs cert rd σ R Dacc cs Ts b n Dend →
    ∃ ks : List Tree, Tree.KidsValid P rd σ cs ks ∧ KidsT cs Ts ks ∧ Tree.BufsOkKids P ks ∧
      Tree.PlacedKids P fs cert (basesC b (ks.map (Tree.sz fs P.loop))) ks ∧
      (ks.map (Tree.total fs)).sum = n ∧
      (∀ i, Dend i → Dacc i ∨
        Tree.DataKids P fs cert (basesC b (ks.map (Tree.sz fs P.loop))) ks i) ∧
      ∀ Rp : ℕ → Prop, (∀ i, R i → Rp i) → (∀ i, Dacc i → Rp i) →
        (∀ i, Tree.DataKids P fs cert (basesC b (ks.map (Tree.sz fs P.loop))) ks i → Rp i) →
        Tree.LoadsInKids P fs cert Rp (basesC b (ks.map (Tree.sz fs P.loop))) ks
  | [], _, Dacc, _, n, Dend, _, h => by
      rw [KidsFromInT] at h
      refine ⟨[], by simp [Tree.KidsValid], trivial, by rw [Tree.BufsOkKids]; trivial, placedKids_nil,
        by simp [h.1], fun i hi => Or.inl (h.2 i hi), fun _ _ _ _ => loadsInKids_nil⟩
  | c :: cs, Ts, Dacc, b, n, Dend, hw, h => by
      rw [KidsFromInT] at h
      obtain ⟨m, n', Rk, Dk, rfl, hRk, hc, hcs⟩ := h
      obtain ⟨k, hkv, hkb, hkp, hkt, hkl, hkd, hkT⟩ := kid_ofInT (hw c List.mem_cons_self) hc
      obtain ⟨ks, hv, hT, hb, hp, hs, hd, hl⟩ := kids_of_kidsFromInT R cs Ts.tail _ (b + m) n' Dend
        (fun c' hc' => hw c' (List.mem_cons_of_mem _ hc')) hcs
      have hpos := basesC_cons_sz (P := P) (b := b) (ks := ks) hkt
      refine ⟨k :: ks, ⟨hkv.1, hkv.2.1, hv⟩, ?_, by rw [Tree.BufsOkKids]; exact ⟨hkb, hb⟩, ?_, ?_, ?_, ?_⟩
      · cases Ts with
        | nil => trivial
        | cons T Ts => exact ⟨hkT, hT⟩
      · rw [hpos, placedKids_cons]; exact ⟨hkp, hp⟩
      · rw [List.map_cons, List.sum_cons, hkt, hs]
      · intro i hi
        rw [hpos, dataKids_cons]
        rcases hd i hi with (h | ⟨ht, h⟩) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (hkd ht i h))
        · exact Or.inr (Or.inr h)
      · intro Rp hR hD hK
        rw [hpos] at hK ⊢
        rw [loadsInKids_cons]
        refine ⟨loadsIn_mono k _ (fun i hi => (hRk i hi).elim (hR i) (hD i)) hkl,
          hl Rp hR (fun i hi => ?_) (fun i hi => hK i (dataKids_cons.mpr (Or.inr hi)))⟩
        rcases hi with h | ⟨ht, h⟩
        · exact hD i h
        · exact hK i (dataKids_cons.mpr (Or.inl (hkd ht i h)))

/-- **Composition with regions, the callees' predicates exposed**: `relAtIn_of_walk`, by the node
at the walk's valuation, its children satisfying `KidsT`. -/
theorem relAtInWT_of_walk (hP : P.Wf) {R D Dk : ℕ → Prop} {fp N : ℕ} {f : FnId}
    {args rets : List E} {fn : Fn} {es : List Ev} {vs : List V} (hf : P.find? f = some fn)
    (hl : P.loop f = false ∨ calls es = []) (hp : fn.params.map σ = args)
    (hw : walk σ fn.body = .ret es vs) (hr : vs.map σ = rets) (hes : ∀ e ∈ es, e.Holds rd σ)
    (hbuf : (allocDsts es).map σ = (bases (fp + fs f) (allocs σ es)).map fun b
        => ofK (addressOfIndex b))
    (haddr : ∀ q ∈ addrs es, σ q.1 = ofK (addressOfIndex (fp + cert f q.2)))
    (Ts : List (Tree → Prop))
    (hk : KidsFromInT P fs cert rd σ (fun i => R i ∨ ownData cert fp (fp + fs f) f (allocs σ es) es i)
      (fun _ => False) (calls es) Ts (fp + fs f + (allocs σ es).sum) N Dk)
    (hload : ∀ A ∈ loadAddrs σ es, ∃ i, A = addressOfIndex i ∧
      (ownData cert fp (fp + fs f) f (allocs σ es) es i ∨ R i ∨ Dk i))
    (hD : ∀ i, D i → ownData cert fp (fp + fs f) f (allocs σ es) es i ∨ Dk i) :
    ∃ t : Tree, (t.name = f ∧ t.Valid P rd args rets ∧ t.BufsOk P ∧
      t.Placed P fs cert (fp, fp + t.block fs P.loop) ∧
      t.total fs = fs f + (allocs σ es).sum + N ∧ t.LoadsIn P fs cert R (fp, fp + t.block fs P.loop) ∧
      ∀ i, D i → t.Data P fs cert (fp, fp + t.block fs P.loop) i) ∧
      ∃ ks, t = .node f σ (allocs σ es) ks ∧ KidsT (calls es) Ts ks := by
  obtain ⟨ks, hkv, hkT, hkb, hkp, hks, hkd, hkl⟩ :=
    kids_of_kidsFromInT _ _ _ _ _ _ _ (takes_of_calls hP (List.mem_of_find?_eq_some hf) hw) hk
  have hl' : P.loop f = false ∨ ks.map (Tree.sz fs P.loop) = [] := by
    rcases hl with hl | hl
    · exact Or.inl hl
    · rw [hl] at hkv
      cases ks with
      | nil => exact Or.inr rfl
      | cons _ _ => exact hkv.elim
  obtain ⟨hbb, hkpos⟩ := kidPos_not_loop (fs := fs) (fp := fp) (bufs := allocs σ es) hl'
  have hblk : (Tree.node f σ (allocs σ es) ks).block fs P.loop = fs f := by rw [block_node, hbb]
  have hdata : ∀ i, (Tree.node f σ (allocs σ es) ks).Data P fs cert (fp, fp + fs f) i ↔
      ownData cert fp (fp + fs f) f (allocs σ es) es i ∨
        Tree.DataKids P fs cert (basesC (fp + fs f + (allocs σ es).sum) (ks.map (Tree.sz fs P.loop)))
          ks i := by
    intro i
    rw [data_node, events_node hf hw, hkpos]
  refine ⟨.node f σ (allocs σ es) ks, ⟨rfl, ⟨fn, hf, hp, es, vs, hw, hr, hes, hkv⟩, ?_, ?_, ?_, ?_, ?_⟩,
    ks, rfl, hkT⟩
  · rw [Tree.BufsOk, events_node hf hw]
    exact ⟨rfl, hkb⟩
  · rw [hblk, placed_node, events_node hf hw, NodeAt, hkpos]
    exact ⟨⟨hbuf, haddr⟩, hkp⟩
  · rw [total_node, totalKids_eq_sum, hks]
    omega
  · rw [hblk, loadsIn_node, events_node hf hw, hkpos]
    refine ⟨fun A hA => ?_, hkl _ (fun i hi => ?_) (fun _ h => h.elim) (fun i hi => ?_)⟩
    · obtain ⟨i, hi, h⟩ := hload A hA
      refine ⟨i, hi, ?_⟩
      rw [hdata]
      rcases h with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact (hkd i h).elim (fun h => h.elim) fun h => Or.inl (Or.inr h)
    · rcases hi with h | h
      · exact Or.inr h
      · exact Or.inl ((hdata i).mpr (Or.inl h))
    · exact Or.inl ((hdata i).mpr (Or.inr hi))
  · intro i hi
    rw [hblk, hdata]
    rcases hD i hi with h | h
    · exact Or.inl h
    · exact (hkd i h).elim (fun h => h.elim) fun h => Or.inr h

theorem kidsValid_length : ∀ {cs : List Call} {ks : List Tree}, Tree.KidsValid P rd σ cs ks →
    ks.length = cs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by rw [List.length_cons, List.length_cons, kidsValid_length h.2.2]
  | [], _ :: _, h => by simp [Tree.KidsValid] at h
  | _ :: _, [], h => by simp [Tree.KidsValid] at h

theorem kidsT_snoc {c : Call} {T : Tree → Prop} {k : Tree} : ∀ {cs : List Call}
    {Ts : List (Tree → Prop)} {ks : List Tree}, Ts.length = cs.length → ks.length = cs.length →
    KidsT cs Ts ks → (c.taken = true → T k) → KidsT (cs ++ [c]) (Ts ++ [T]) (ks ++ [k])
  | [], [], [], _, _, _, hc => ⟨hc, trivial⟩
  | [], [], _ :: _, _, h2, _, _ => by simp at h2
  | [], _ :: _, _, h1, _, _, _ => by simp at h1
  | _ :: _, [], _, h1, _, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, h2, _, _ => by simp at h2
  | _ :: _, _ :: _, _ :: _, h1, h2, h, hc =>
    ⟨h.1, kidsT_snoc (by simpa using h1) (by simpa using h2) h.2 hc⟩

/-- **Composition with regions, a loop iteration, its callees' trees exposed**: by the node at the walk's
valuation, its children satisfying
`KidsT (calls es) (Ts ++ [Tt])`: the other callees `Ts`, the tail call `Tt`. -/
theorem relAtInWT_of_walk_loop (hP : P.Wf) {R D Dk Rt Dt : ℕ → Prop} {fp c Bt m N : ℕ}
    {f : FnId} {args rets : List E} {fn : Fn} {es : List Ev} {vs : List V} {cs : List Call}
    {ct : Call} {Ts : List (Tree → Prop)} {Tt : Tree → Prop}
    (hf : P.find? f = some fn) (hl : P.loop f = true) (hp : fn.params.map σ = args)
    (hw : walk σ fn.body = .ret es vs) (hr : vs.map σ = rets) (hes : ∀ e ∈ es, e.Holds rd σ)
    (hc : calls es = cs ++ [ct])
    (htail : if ct.taken then
        RelAtInCT P fs cert rd Rt Dt (fp + fs f) (c + (allocs σ es).sum + N) Bt m ct.f
          (ct.args.map σ) (ct.rets.map σ) Tt
      else Bt = fs (tailKey ct.f) ∧ m = 0)
    (hbuf : (allocDsts es).map σ = (bases c (allocs σ es)).map fun b => ofK (addressOfIndex b))
    (haddr : ∀ q ∈ addrs es, σ q.1 = ofK (addressOfIndex (fp + cert f q.2)))
    (hTs : Ts.length = cs.length)
    (hk : KidsFromInT P fs cert rd σ (fun i => R i ∨ ownData cert fp c f (allocs σ es) es i)
      (fun _ => False) cs Ts (c + (allocs σ es).sum) N Dk)
    (hRt : ∀ i, Rt i → R i ∨ ownData cert fp c f (allocs σ es) es i ∨ Dk i)
    (hload : ∀ A ∈ loadAddrs σ es, ∃ i, A = addressOfIndex i ∧
      (ownData cert fp c f (allocs σ es) es i ∨ R i ∨ Dk i ∨ (ct.taken = true ∧ Dt i)))
    (hD : ∀ i, D i → ownData cert fp c f (allocs σ es) es i ∨ Dk i ∨ (ct.taken = true ∧ Dt i)) :
    RelAtInCT P fs cert rd R D fp c (fs f + Bt) ((allocs σ es).sum + N + m) f args rets
      (fun t => ∃ ks, t = .node f σ (allocs σ es) ks ∧ KidsT (calls es) (Ts ++ [Tt]) ks) := by
  have htk := takes_of_calls hP (List.mem_of_find?_eq_some hf) hw
  rw [hc] at htk
  obtain ⟨ks, hkv, hkTs, hkb, hkp, hks, hkd, hkl⟩ := kids_of_kidsFromInT _ _ _ _ _ _ _
    (fun c' hc' => htk c' (List.mem_append_left _ hc')) hk
  obtain ⟨k, hkv', hkb', hkp', hkB, hkt, hkl', hkd', hkT⟩ :=
    kid_ofInCT (htk ct (List.mem_append_right _ List.mem_cons_self)) htail
  have hns : (ks ++ [k]).map (Tree.sz fs P.loop) = ks.map (Tree.sz fs P.loop) ++ [(Bt + m, Bt)] := by
    rw [List.map_append, List.map_singleton, Tree.sz, hkt, hkB]
  have hkpos : kidPos fs P.loop (fp, c) f (allocs σ es) ((ks ++ [k]).map (Tree.sz fs P.loop)) =
      basesC (c + (allocs σ es).sum) (ks.map (Tree.sz fs P.loop)) ++
        [(fp + fs f, c + (allocs σ es).sum + N)] := by
    rw [hns, kidPos_loop hl, map_sz_fst, hks]
  have hlen : (basesC (c + (allocs σ es).sum) (ks.map (Tree.sz fs P.loop))).length = ks.length := by
    rw [length_basesC, List.length_map]
  have hdata : ∀ i, (Tree.node f σ (allocs σ es) (ks ++ [k])).Data P fs cert (fp, c) i ↔
      ownData cert fp c f (allocs σ es) es i ∨
        Tree.DataKids P fs cert (basesC (c + (allocs σ es).sum) (ks.map (Tree.sz fs P.loop))) ks i ∨
        k.Data P fs cert (fp + fs f, c + (allocs σ es).sum + N) i := by
    intro i
    rw [data_node, events_node hf hw, hkpos, dataKids_append hlen, dataKids_cons]
    simp only [not_dataKids_nil, or_false]
  refine ⟨.node f σ (allocs σ es) (ks ++ [k]), ⟨rfl,
    ⟨fn, hf, hp, es, vs, hw, hr, hes, by rw [hc]; exact kidsValid_append hkv hkv'⟩, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, ks ++ [k], rfl, by rw [hc]; exact kidsT_snoc hTs (kidsValid_length hkv) hkTs hkT⟩
  · rw [Tree.BufsOk, events_node hf hw]
    refine ⟨rfl, bufsOkKids_append hkb ?_⟩
    rw [Tree.BufsOkKids, Tree.BufsOkKids]
    exact ⟨hkb', trivial⟩
  · rw [placed_node, events_node hf hw, NodeAt, hkpos]
    refine ⟨⟨hbuf, haddr⟩, placedKids_append hlen hkp ?_⟩
    rw [placedKids_cons]
    exact ⟨hkp', placedKids_nil⟩
  · rw [block_node, hns]
    simp [nodeBlock, hl, lastBlock]
  · rw [total_node, totalKids_eq_sum, List.map_append, List.sum_append, hks]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hkt]
    omega
  · have hDk : ∀ i, Dk i → (Tree.node f σ (allocs σ es) (ks ++ [k])).Data P fs cert (fp, c) i :=
      fun i h => (hkd i h).elim (fun h => h.elim) fun h => (hdata i).mpr (Or.inr (Or.inl h))
    have hDt : ∀ i, ct.taken = true ∧ Dt i →
        (Tree.node f σ (allocs σ es) (ks ++ [k])).Data P fs cert (fp, c) i :=
      fun i h => (hdata i).mpr (Or.inr (Or.inr (hkd' h.1 i h.2)))
    have hown : ∀ i, ownData cert fp c f (allocs σ es) es i →
        (Tree.node f σ (allocs σ es) (ks ++ [k])).Data P fs cert (fp, c) i :=
      fun i h => (hdata i).mpr (Or.inl h)
    rw [loadsIn_node, events_node hf hw, hkpos]
    refine ⟨fun A hA => ?_, loadsInKids_append hlen ?_ ?_⟩
    · obtain ⟨i, hi, h⟩ := hload A hA
      refine ⟨i, hi, ?_⟩
      rcases h with h | h | h | h
      · exact Or.inl (hown i h)
      · exact Or.inr h
      · exact Or.inl (hDk i h)
      · exact Or.inl (hDt i h)
    · exact hkl _ (fun i hi => hi.elim Or.inr fun h => Or.inl (hown i h)) (fun _ h => h.elim)
        (fun i hi => Or.inl ((hdata i).mpr (Or.inr (Or.inl hi))))
    · rw [loadsInKids_cons]
      refine ⟨loadsIn_mono k _ (fun i hi => ?_) hkl', loadsInKids_nil⟩
      rcases hRt i hi with h | h | h
      · exact Or.inr h
      · exact Or.inl (hown i h)
      · exact Or.inl (hDk i h)
  · intro i hi
    rcases hD i hi with h | h | h
    · exact (hdata i).mpr (Or.inl h)
    · exact (hkd i h).elim (fun h => h.elim) fun h => (hdata i).mpr (Or.inr (Or.inl h))
    · exact (hdata i).mpr (Or.inr (Or.inr (hkd' h.1 i h.2)))

end
end LeanVM.Guest.Memory

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)

@[expose] public section

/-- **`CompleteAtD` by a tree satisfying `T`.** -/
def CompleteAtDT (fs : FnId → ℕ) (cert : FnId → V → ℕ) (k : ℕ) (f : FnId) (Lin : Layout)
    (args : List E) (Out : List E → Layout → Prop) (T : Tree → Prop) : Prop :=
  ∀ fp, ∃ (n : ℕ) (Lown : Layout) (rets : List E) (Lout : Layout), Out rets Lout ∧
    Within (Lout ++ Lown) fp n ∧ DisjL (Lout ++ Lown) ∧ ∀ rd, LowDef k rd →
      MemL rd (Lout ++ Lown ++ Lin) →
      RelAtInT coreProgram fs cert rd (RegionL Lin) (RegionL Lout) fp n f args rets T

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

theorem CompleteAtDT.toD {k : ℕ} {f : FnId} {Lin : Layout} {args : List E}
    {Out : List E → Layout → Prop} {T : Tree → Prop} (h : CompleteAtDT fs cert k f Lin args Out T) :
    CompleteAtD fs cert k f Lin args Out := fun fp =>
  let ⟨n, Lown, rets, Lout, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, ho, hw, hd, fun rd hl hm => (hr rd hl hm).relAtIn⟩

/-- **A loop helper complete from an iteration on**, by a tree satisfying `T`: its frames, `B`
words, at any `fp`, the rest of its subtree, `n` words with `Bd (B + n)`, at any `c` past them. -/
def CompleteAtL (fs : FnId → ℕ) (cert : FnId → V → ℕ) (k : ℕ) (f : FnId) (Lin : Layout)
    (args : List E) (Out : List E → Layout → Prop) (T : Tree → Prop) (Bd : ℕ → Prop) : Prop :=
  ∃ B, ∀ fp c, fp + B ≤ c → ∃ (n : ℕ) (Lown : Layout) (rets : List E) (Lout : Layout),
    Bd (B + n) ∧ Out rets Lout ∧ Within (Lout ++ Lown) c n ∧ DisjL (Lout ++ Lown) ∧
    ∀ rd, LowDef k rd → MemL rd (Lout ++ Lown ++ Lin) →
      RelAtInCT coreProgram fs cert rd (RegionL Lin) (RegionL Lout) fp c B n f args rets T

theorem CompleteAtL.mono {k : ℕ} {f : FnId} {Lin : Layout} {args : List E}
    {Out : List E → Layout → Prop} {T T' : Tree → Prop} {Bd Bd' : ℕ → Prop}
    (h : CompleteAtL fs cert k f Lin args Out T Bd) (hBd : ∀ x, Bd x → Bd' x)
    (hT : ∀ t, T t → T' t) : CompleteAtL fs cert k f Lin args Out T' Bd' :=
  let ⟨B, hB⟩ := h
  ⟨B, fun fp c hc =>
    let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := hB fp c hc
    ⟨n, Lown, rets, Lout, hBd _ hn, ho, hw, hd, fun rd hl hm =>
      let ⟨t, ht, hTt⟩ := hr rd hl hm
      ⟨t, ht, hT t hTt⟩⟩⟩

/-- **The rest of a loop**: the next iteration's `CompleteAtL`, or after the last a phantom, its
tail. -/
theorem completeAtL_tail {k : ℕ} {f g : FnId} {Lin : Layout} {args : List E} {T : Tree → Prop}
    {Bd : ℕ → Prop} {last : Prop} [Decidable last]
    (h : ¬ last → CompleteAtL fs cert k f Lin args (Returns []) T Bd) :
    ∃ Bt, ∀ fp c, fp + Bt ≤ c → ∃ (nt : ℕ) (Lt : Layout),
      (last → Bt = fs (tailKey g) ∧ nt = 0) ∧ (¬ last → Bd (Bt + nt)) ∧ Within Lt c nt ∧ DisjL Lt ∧
      ∀ rd, LowDef k rd → MemL rd (Lt ++ Lin) →
        if decide (¬ last) = true then
          RelAtInCT coreProgram fs cert rd (RegionL Lin) (RegionL []) fp c Bt nt f args [] T
        else Bt = fs (tailKey g) ∧ nt = 0 := by
  by_cases hl : last
  · exact ⟨fs (tailKey g), fun fp c _ => ⟨0, [], fun _ => ⟨rfl, rfl⟩, fun h' => absurd hl h',
      fun q hq => by simp at hq, List.Pairwise.nil, fun _ _ _ => by simp [hl]⟩⟩
  · obtain ⟨B, hB⟩ := h hl
    refine ⟨B, fun fp c hc => ?_⟩
    obtain ⟨nt, Lt, rt, Lot, hBd, ⟨rfl, rfl⟩, hW, hD, hR⟩ := hB fp c hc
    refine ⟨nt, Lt, fun h' => absurd h' hl, fun _ => hBd, by simpa using hW, by simpa using hD,
      fun rd hlw hm => ?_⟩
    simp only [hl, not_false_eq_true, decide_true, ↓reduceIte]
    exact hR rd hlw (by simpa using hm)

/-- The entered callees are complete by trees satisfying their predicates. -/
def KidsDT (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) : List Kid → List (Tree → Prop) → Prop
  | k :: ks, Ts => (k.taken = true → CompleteAtDT fs cert κ k.f k.Lin k.args k.Out
      (Ts.headD fun _ => True)) ∧ KidsDT fs cert κ ks Ts.tail
  | [], _ => True

theorem kidsFromInT_dend {rd : Reader} {σ : Val} {R : ℕ → Prop} :
    ∀ (cs : List Call) (Ts : List (Tree → Prop)) (Dacc : ℕ → Prop) (b n : ℕ) {D D' : ℕ → Prop},
      (∀ i, D' i → D i) →
      KidsFromInT coreProgram fs cert rd σ R Dacc cs Ts b n D →
      KidsFromInT coreProgram fs cert rd σ R Dacc cs Ts b n D'
  | [], _, _, _, _, _, _, hD, ⟨hn, h⟩ => ⟨hn, fun i hi => h i (hD i hi)⟩
  | _ :: cs, _, _, _, _, _, _, hD, ⟨m, n', Rk, Dk, hn, hR, hc, hk⟩ =>
      ⟨m, n', Rk, Dk, hn, hR, hc, kidsFromInT_dend cs _ _ _ _ hD hk⟩

end
end LeanVM.Guest.Functions
