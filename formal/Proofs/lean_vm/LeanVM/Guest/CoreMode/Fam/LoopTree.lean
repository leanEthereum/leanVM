/-
  LeanVM.Guest.CoreMode.Fam.LoopTree

  A loop's counter on a valid tree: every call of a loop helper starts it at `g^0` or `g^1`, below its end by the
  iterations its run still makes, and a power of `g` whose exponent and subtree fit the tree.
-/

module

public import LeanVM.Guest.Memory.LoopPath
public import LeanVM.Guest.CoreMode.Fam.LoopDefs
public import LeanVM.Core.Memory.StaticSound
import LeanVM.Parameters.Field
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-!
# Loop entries on a path

`entL_sound`: on a path of a block passing `entL`, its events holding, every call event of a loop
helper (entered or not) has as first argument a value `g^0` or `g^1`, given the values `cs` it
starts from are.
-/

namespace LeanVM.Guest.Res

open LeanVM.Parameters LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- A value `g^0` or `g^1`. -/
def Start (u : E) : Prop := u = ofK (addressOfIndex 0) ∨ u = ofK (addressOfIndex 1)

/-- An event's call of a loop helper starts its counter at `g^0` or `g^1`. -/
def EntryEv (σ : Val) (ev : Ev) : Prop :=
  ∀ c, ev.call? = some c → isLoop c.f = true → ∃ a rest, c.args = a :: rest ∧ Start (σ a)

section

variable {σ : Val} {rd : Reader}

theorem constsAdd_ok {cs : List V} (hcs : ∀ v ∈ cs, Start (σ v)) {s : Stmt} {es : List Ev}
    (hw : walk1 σ s = .fall es) (hh : HoldsAll rd σ es) : ∀ v ∈ constsAdd cs s, Start (σ v) := by
  intro v hv
  cases s with
  | atom a =>
    cases a with
    | const x w =>
      simp only [constsAdd] at hv
      split_ifs at hv with hk
      · rcases List.mem_cons.mp hv with rfl | hv
        · simp only [walk1, Out.fall.injEq] at hw
          subst hw
          have hx : σ v = w := hh _ List.mem_cons_self
          rw [Bool.or_eq_true] at hk
          rcases hk with hk | hk
          · exact Or.inl (hx.trans (constOk_spec hk).1)
          · exact Or.inr (hx.trans (constOk_spec hk).1)
        · exact hcs v hv
      · exact hcs v hv
    | _ => exact hcs v hv
  | _ => exact hcs v hv

theorem argOk_sound {cs : List V} (hcs : ∀ v ∈ cs, Start (σ v)) {f : FnId} {args : List V}
    (h : argOk cs f args = true) (hl : isLoop f = true) : ∃ a rest, args = a :: rest ∧ Start (σ a) := by
  simp only [argOk, hl, Bool.not_true, Bool.false_or] at h
  match args, h with
  | a :: rest, h => exact ⟨a, rest, rfl, hcs a (of_decide_eq_true h)⟩

mutual
theorem entL_sound {nr : Bool} : ∀ (ss : List Stmt) {cs : List V}, entL nr cs ss = true →
    (∀ v ∈ cs, Start (σ v)) → HoldsAll rd σ (walk σ ss).evs → ∀ ev ∈ (walk σ ss).evs, EntryEv σ ev
  | [], _, _, _, _, _, hev => by simp [walk, Out.evs] at hev
  | s :: ss, cs, he, hcs, hh, ev, hev => by
    simp only [entL, Bool.and_eq_true] at he
    rw [walk] at hh hev
    have hrest : ∀ es1 es2, walk1 σ s = .fall es1 → (walk σ ss).evs = es2 →
        HoldsAll rd σ (es1 ++ es2) → ev ∈ es1 ++ es2 → EntryEv σ ev := fun es1 es2 h1 h2 hh' hev' ↦ by
      have hh1 : HoldsAll rd σ es1 := fun e h ↦ hh' e (List.mem_append_left _ h)
      rcases List.mem_append.mp hev' with hev' | hev'
      · exact entS_sound s he.1 hcs (by rw [h1]; exact hh1) ev (by rw [h1]; exact hev')
      · exact entL_sound ss he.2 (constsAdd_ok hcs h1 hh1)
          (by rw [h2]; exact fun e h ↦ hh' e (List.mem_append_right _ h)) ev (by rw [h2]; exact hev')
    rcases h1 : walk1 σ s with es1 | ⟨es1, vs⟩ | _
    · rw [h1] at hh hev
      simp only [Out.seq] at hh hev
      rcases h2 : walk σ ss with es2 | ⟨es2, vs2⟩ | _
      · rw [h2] at hh hev
        exact hrest es1 es2 h1 (by rw [h2]; rfl) hh hev
      · rw [h2] at hh hev
        exact hrest es1 es2 h1 (by rw [h2]; rfl) hh hev
      · rw [h2] at hev; simp [Out.pre, Out.evs] at hev
    · rw [h1] at hh hev
      simp only [Out.seq] at hh hev
      exact entS_sound s he.1 hcs (by rw [h1]; exact hh) ev (by rw [h1]; exact hev)
    · rw [h1] at hev; simp [Out.seq, Out.evs] at hev

theorem entS_sound {nr : Bool} : ∀ (s : Stmt) {cs : List V}, entS nr cs s = true →
    (∀ v ∈ cs, Start (σ v)) → HoldsAll rd σ (walk1 σ s).evs → ∀ ev ∈ (walk1 σ s).evs, EntryEv σ ev
  | .atom a, _, _, _, _, ev, hev => by
    simp only [walk1, Out.evs, List.mem_singleton] at hev
    subst hev; intro c hc; cases hc
  | .ite c z n, cs, he, hcs, hh, ev, hev => by
    simp only [entS, Bool.and_eq_true] at he
    rw [walk1] at hh hev
    have hpre : ∀ o : Out, (∀ e ∈ o.evs, e.Holds rd σ → EntryEv σ e) → HoldsAll rd σ (o.pre [.inK c]).evs →
        ev ∈ (o.pre [.inK c]).evs → EntryEv σ ev := fun o ho hh' hev' ↦ by
      rcases o with es | ⟨es, vs⟩ | _ <;>
        simp only [Out.pre, Out.evs, List.singleton_append, List.mem_cons] at hh' hev' ho ⊢
      · rcases hev' with rfl | hev'
        · intro c' hc'; cases hc'
        · exact ho ev hev' (hh' ev (List.mem_cons_of_mem _ hev'))
      · rcases hev' with rfl | hev'
        · intro c' hc'; cases hc'
        · exact ho ev hev' (hh' ev (List.mem_cons_of_mem _ hev'))
      · exact absurd hev' List.not_mem_nil
    have hsub : ∀ o : Out, HoldsAll rd σ (o.pre [.inK c]).evs → HoldsAll rd σ o.evs := fun o hh' e he' ↦ by
      rcases o with es | ⟨es, vs⟩ | _ <;> simp only [Out.pre, Out.evs] at hh' he' ⊢
      · exact hh' e (List.mem_cons_of_mem _ he')
      · exact hh' e (List.mem_cons_of_mem _ he')
      · cases he'
    split_ifs at hh hev
    · exact hpre _ (fun e he' _ ↦ entL_sound z he.1 hcs (hsub _ hh) e he') hh hev
    · exact hpre _ (fun e he' _ ↦ entL_sound n he.2 hcs (hsub _ hh) e he') hh hev
  | .match_ x arms, _, he, hcs, hh, ev, hev => by
    rw [walk1] at hh hev
    exact entA_sound x arms 0 he hcs hh ev hev
  | .call f args rets, _, he, hcs, _, ev, hev => by
    simp only [walk1, Out.evs, List.mem_singleton] at hev
    subst hev
    intro c hc hl
    simp only [Ev.call?, Option.some.injEq] at hc
    subst hc
    exact argOk_sound hcs he hl
  | .callIf c f args, _, he, hcs, _, ev, hev => by
    simp only [walk1, Out.evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · intro c' hc'; cases hc'
    · intro c' hc' hl
      split_ifs at hc' <;> simp only [Ev.call?, Option.some.injEq] at hc' <;> subst hc' <;>
        exact argOk_sound hcs he hl
  | .dispatch x fs args rets, _, he, _, _, ev, hev => by
    rw [walk1] at hev
    rcases pick_cases (σ := σ) (x := x) (a := args) (r := rets) fs 0 with h | ⟨g, hg, h⟩
    · rw [h] at hev; cases hev
    · rw [h] at hev
      simp only [Out.evs, List.mem_singleton] at hev
      subst hev
      intro c hc hl
      simp only [Ev.call?, Option.some.injEq] at hc
      subst hc
      simp only [entS, List.all_eq_true, Bool.not_eq_true'] at he
      rw [he g hg] at hl; cases hl
  | .ret vs, _, _, _, _, ev, hev => by simp [walk1, Out.evs] at hev

theorem entA_sound {nr : Bool} (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ) {cs : List V},
    entA nr cs arms = true → (∀ v ∈ cs, Start (σ v)) → HoldsAll rd σ (walkArms σ x j arms).evs →
      ∀ ev ∈ (walkArms σ x j arms).evs, EntryEv σ ev
  | [], _, _, _, _, _, ev, hev => by simp [walkArms, Out.evs] at hev
  | a :: as, j, _, he, hcs, hh, ev, hev => by
    simp only [entA, Bool.and_eq_true] at he
    rw [walkArms] at hh hev
    split_ifs at hh hev
    · exact entL_sound a he.1 hcs hh ev hev
    · exact entA_sound x as (j + 1) he.2 hcs hh ev hev
end

end

end

end LeanVM.Guest.Res

/-!
# A loop's counter on a valid tree

`chainF`: a valid tree of a loop helper of its shape (`loopShape`) at counter `i` reaches its end
after `m` iterations, `i·g^m` the end, `1 ≤ m` and `m` frames of its function within the tree's words:
a run stops where its next counter meets its end, its last tail call untaken. `chain`: so `m` is at
most the tree's words, each frame at least a word.

`insts_ctr`: on a valid tree whose functions pass `termChk` (`ProgOk`), every instance of a loop
helper has as counter a power `g^e` with `e` plus its subtree's words at most `B`, given the root's
subtree within `B - 1` words and the root not a loop helper: a loop is entered from outside at `g^0`
or `g^1` (`entL_sound`), and each tail call steps the counter once in a subtree one frame smaller.
-/

namespace LeanVM.Guest.Res

open LeanVM.Parameters LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- **What the check gives of a program's functions**: a loop helper is among `isLoop` and has its shape
at an end, its body without the tail passing `entL`; another function's body passes `entL`. -/
structure ProgOk (P : Core.Program) : Prop where
  loop : ∀ f fn, P.find? f = some fn → fn.loop = true →
    isLoop f = true ∧ ∃ e, endOfFn fn = some e ∧ loopShape fn e = some (loopBody fn) ∧
      entL true [] (loopBody fn) = true
  body : ∀ f fn, P.find? f = some fn → fn.loop = false → entL false [] fn.body = true

theorem ofK_gpow_add (a b : ℕ) :
    ofK (addressOfIndex a) * ofK (addressOfIndex b) = ofK (addressOfIndex (a + b)) := by
  rw [← ofK_mul, Parameters.addressOfIndex, Parameters.addressOfIndex, Parameters.addressOfIndex, pow_add]

/-- The callees of the frames a list of calls ending with `c` sets up, split. -/
theorem kidsValid_snoc {P : Core.Program} {rd : Reader} {σ : Val} {c : Call} :
    ∀ {cs : List Call} {ks : List Tree}, Tree.KidsValid P rd σ (cs ++ [c]) ks →
      ∃ ks' k, ks = ks' ++ [k] ∧ Tree.KidsValid P rd σ cs ks' ∧ k.name = c.f ∧
        (if c.taken then k.Valid P rd (c.args.map σ) (c.rets.map σ)
          else (∃ f σ', k = .phantom f σ') ∧ Phantom P k (c.args.map σ))
  | [], [], h => by simp [Tree.KidsValid] at h
  | [], k :: ks, h => by
    cases ks with
    | nil =>
      simp only [List.nil_append, Tree.KidsValid, and_true] at h
      exact ⟨[], k, rfl, by simp [Tree.KidsValid], h.1, h.2⟩
    | cons _ _ => simp [Tree.KidsValid] at h
  | _ :: _, [], h => by simp [Tree.KidsValid] at h
  | c' :: cs, k :: ks, h => by
    simp only [List.cons_append, Tree.KidsValid] at h
    obtain ⟨ks', k', rfl, h1, h2⟩ := kidsValid_snoc h.2.2
    exact ⟨k :: ks', k', rfl, ⟨h.1, h.2.1, h1⟩, h2⟩

theorem calls_append (es es' : List Ev) : calls (es ++ es') = calls es ++ calls es' := by
  simp [calls, List.filterMap_append]

theorem totalKids_snoc {fs : FnId → ℕ} (ks : List Tree) (k : Tree) :
    k.total fs ≤ Tree.totalKids fs (ks ++ [k]) := by
  rw [totalKids_eq_sum, List.map_append, List.sum_append]; simp

/-- The frames a loop helper's path sets up: those of its body without the tail, then its tail call. -/
theorem loop_calls {σ : Val} {f : FnId} {c i' : V} {prest : List V} {es1 : List Ev} :
    calls (es1 ++ [.inK c, if σ c = 0 then .skip f (i' :: prest) else .call f (i' :: prest) []]) =
      calls es1 ++ [⟨f, i' :: prest, [], decide (σ c ≠ 0)⟩] := by
  rw [calls_append]
  congr 1
  split_ifs with h <;> simp [calls, List.filterMap_cons, Ev.call?, h]

section

variable {rd : Reader} {fs : FnId → ℕ} {P : Core.Program}

/-- **A loop's run, its frames counted**: a valid tree of a loop helper of its shape at counter `i`
makes `m` iterations, `1 ≤ m`, `m` frames within its words, `i·g^m` its end. -/
theorem chainF (hfs : ∀ f fn, P.find? f = some fn → 1 ≤ fs f) : ∀ (n : ℕ) {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree}
    {args rets : List E} {fn : Fn} {e : Option ℕ}, (Memory.Tree.node f σ bufs kids).total fs ≤ n →
    (Memory.Tree.node f σ bufs kids).Valid P rd args rets → P.find? f = some fn →
    loopShape fn e = some (loopBody fn) →
    ∃ m p0 prest, fn.params = p0 :: prest ∧ 1 ≤ m ∧ m * fs f ≤ (Memory.Tree.node f σ bufs kids).total fs ∧
      σ p0 * ofK (addressOfIndex m) = endVal σ fn e
  | 0, f, σ, bufs, kids, _, _, fn, _, htot, _, hf, _ => by
    have := le_total (fs := fs) (Memory.Tree.node f σ bufs kids)
    have := hfs f fn hf
    simp only [Tree.fsz] at *
    omega
  | n + 1, f, σ, bufs, kids, args, rets, fn, e, htot, hv, hf, hs => by
    unfold Tree.Valid at hv
    obtain ⟨fn', hf', -, es, vs, hw, -, hh, hk⟩ := hv
    have hfe := Option.some.inj (hf'.symm.trans hf)
    subst fn'
    obtain ⟨p0, prest, c, i', es1, hps, -, hes, hi, hc⟩ := loop_path hs hw hh
    subst hes
    rw [loop_calls] at hk
    have hname : fn.id = f := Program.id_of_find? hf
    have htk : fs f + Tree.totalKids fs kids + bufs.sum = (Memory.Tree.node f σ bufs kids).total fs :=
      (total_node f σ bufs kids).symm
    have h1 := hfs f fn hf
    by_cases h0 : σ c = 0
    · refine ⟨1, p0, prest, hps, le_rfl, by omega, ?_⟩
      rw [h0] at hc
      exact char2_eq hc.symm
    · obtain ⟨ks', k, rfl, -, hkn, hkv⟩ := kidsValid_snoc hk
      simp only [ne_eq, h0, not_false_eq_true, decide_true, ↓reduceIte] at hkv hkn
      rcases k with ⟨f', σ', bufs', kids'⟩ | ⟨f', σ'⟩
      · simp only [Tree.name, hname] at hkn
        subst f'
        have hkt := totalKids_snoc (fs := fs) ks' (Memory.Tree.node f σ' bufs' kids')
        have hkv' := hkv
        unfold Tree.Valid at hkv'
        obtain ⟨fn'', hf'', hpm, -⟩ := hkv'
        have hfe' := Option.some.inj (hf''.symm.trans hf)
        subst fn''
        obtain ⟨m, p0', prest', hps', hm1, hm2, hm⟩ := chainF hfs n (by omega) hkv hf hs
        rw [hps] at hps'
        obtain ⟨rfl, rfl⟩ := List.cons.inj hps'
        rw [hps] at hpm
        simp only [List.map_cons, List.cons.injEq] at hpm
        obtain ⟨h0', hrest⟩ := hpm
        have hend : endVal σ' fn e = endVal σ fn e := by
          cases e with
          | some _ => rfl
          | none =>
            simp only [endVal, hps]
            cases prest with
            | nil => rfl
            | cons p1 _ => simp only [List.map_cons, List.cons.injEq] at hrest; exact hrest.1
        refine ⟨m + 1, p0, prest, hps, by omega, by rw [Nat.succ_mul]; omega, ?_⟩
        rw [← hend, ← hm, h0', hi, mul_assoc, ofK_gpow_add, Nat.add_comm 1 m]
      · exact hkv.elim

/-- **A loop's run reaches its end**: as `chainF`, `m` at most the tree's words. -/
theorem chain (hfs : ∀ f fn, P.find? f = some fn → 1 ≤ fs f) (n : ℕ) {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree}
    {args rets : List E} {fn : Fn} {e : Option ℕ} (htot : (Memory.Tree.node f σ bufs kids).total fs ≤ n)
    (hv : (Memory.Tree.node f σ bufs kids).Valid P rd args rets) (hf : P.find? f = some fn)
    (hs : loopShape fn e = some (loopBody fn)) :
    ∃ m p0 prest, fn.params = p0 :: prest ∧ 1 ≤ m ∧ m ≤ (Memory.Tree.node f σ bufs kids).total fs ∧
      σ p0 * ofK (addressOfIndex m) = endVal σ fn e := by
  obtain ⟨m, p0, prest, hps, hm1, hm2, hm⟩ := chainF hfs n htot hv hf hs
  exact ⟨m, p0, prest, hps, hm1, (Nat.le_mul_of_pos_right m (hfs f fn hf)).trans hm2, hm⟩

/-- **A loop's counter fits**: a power `g^e`, `e` and the subtree's words at most `B`. -/
def CtrOk (P : Core.Program) (fs : FnId → ℕ) (B : ℕ) (t : Tree) : Prop :=
  ∀ f σ bufs kids fn, t = .node f σ bufs kids → P.find? f = some fn → fn.loop = true →
    ∃ p0 prest e, fn.params = p0 :: prest ∧ σ p0 = ofK (addressOfIndex e) ∧ e + t.total fs ≤ B

/-- A call of a loop helper starts at a power `g^e` with `e + T0 ≤ B + 1`. -/
def CallOk (σ : Val) (B T0 : ℕ) (c : Call) : Prop :=
  isLoop c.f = true → ∃ a rest e, c.args = a :: rest ∧ σ a = ofK (addressOfIndex e) ∧ e + T0 ≤ B + 1

theorem callOk_start {σ : Val} {B T0 : ℕ} (hT : T0 + 1 ≤ B) {ev : Ev} (h : EntryEv σ ev) {c : Call}
    (hc : ev.call? = some c) : CallOk σ B T0 c := fun hl ↦ by
  obtain ⟨a, rest, ha, hs⟩ := h c hc hl
  rcases hs with hs | hs
  · exact ⟨a, rest, 0, ha, hs, by omega⟩
  · exact ⟨a, rest, 1, ha, hs, by omega⟩

/-- **The calls of a valid node's path start their loops within `B`.** -/
theorem calls_ok (hP : ProgOk P) {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {fn : Fn}
    {B : ℕ} (hf : P.find? f = some fn) (hC : CtrOk P fs B (.node f σ bufs kids))
    (hB : (Memory.Tree.node f σ bufs kids).total fs + 1 ≤ B) {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hh : HoldsAll rd σ es) :
    ∀ c ∈ calls es, CallOk σ B ((Memory.Tree.node f σ bufs kids).total fs) c := by
  cases hl : fn.loop
  · have he := hP.body f fn hf hl
    intro c hc
    obtain ⟨ev, hev, hcv⟩ := List.mem_filterMap.mp hc
    exact callOk_start hB (entL_sound fn.body he (fun _ h ↦ absurd h List.not_mem_nil)
      (by rw [hw]; exact hh) ev (by rw [hw]; exact hev)) hcv
  · obtain ⟨-, e, -, hs, he⟩ := hP.loop f fn hf hl
    obtain ⟨p0, prest, c0, i', es1, hps, hw1, hes, hi, -⟩ := loop_path hs hw hh
    subst hes
    rw [loop_calls]
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨ev, hev, hcv⟩ := List.mem_filterMap.mp hc
      exact callOk_start hB (entL_sound (loopBody fn) he (fun _ h ↦ absurd h List.not_mem_nil)
        (by rw [hw1]; exact fun e he' ↦ hh e (List.mem_append_left _ he')) ev (by rw [hw1]; exact hev)) hcv
    · rw [List.mem_singleton] at hc
      subst hc
      intro _
      obtain ⟨p0', prest', e0, hps', h0, he0⟩ := hC f σ bufs kids fn rfl hf hl
      rw [hps] at hps'
      obtain ⟨rfl, rfl⟩ := List.cons.inj hps'
      exact ⟨i', prest, e0 + 1, rfl, by rw [hi, h0, ofK_gpow_add], by omega⟩

theorem kid_total_lt (hfs : ∀ f fn, P.find? f = some fn → 1 ≤ fs f) {f : FnId} {σ : Val} {bufs : List ℕ}
    {kids : List Tree} {k : Tree} {fn : Fn} (hf : P.find? f = some fn)
    (hk : k ∈ kids) : k.total fs + 1 ≤ (Memory.Tree.node f σ bufs kids).total fs := by
  rw [total_node, totalKids_eq_sum]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := Tree.total fs) hk)
  have := hfs f fn hf
  omega

variable {lp : FnId → Bool} {H : Inst → ℕ → E × E}

mutual
/-- **Every loop instance's counter fits**, on a valid tree whose functions pass the check. -/
theorem insts_ctr (hfs : ∀ f fn, P.find? f = some fn → 1 ≤ fs f) (hP : ProgOk P) {B : ℕ} : ∀ (t : Tree) (p : ℕ × ℕ) (hdr : E × E)
    {args rets : List E}, t.Valid P rd args rets → t.total fs + 1 ≤ B → CtrOk P fs B t →
      ∀ J ∈ t.insts fs lp H p hdr, CtrOk P fs B J.t
  | .node f σ bufs kids, p, hdr, args, rets, hv, hB, hC, J, hJ => by
    rw [insts_node, List.mem_cons] at hJ
    rcases hJ with rfl | hJ
    · exact hC
    · have hv' := hv
      unfold Tree.Valid at hv'
      obtain ⟨fn, hf, -, es, vs, hw, -, hh, hk⟩ := hv'
      exact instsKids_ctr hfs hP kids σ (calls es) _ 0 _ hk (calls_ok hP hf hC hB hw hh)
        (fun k hk' ↦ kid_total_lt hfs hf hk') hB J hJ
  | .phantom .., _, _, _, _, hv, _, _, _, _ => hv.elim

theorem instsKids_ctr (hfs : ∀ f fn, P.find? f = some fn → 1 ≤ fs f) (hP : ProgOk P) {B : ℕ} : ∀ (ks : List Tree) (σ : Val)
    (cs : List Call) (I : Inst) (j : ℕ) (ps : List (ℕ × ℕ)) {T0 : ℕ}, Tree.KidsValid P rd σ cs ks →
      (∀ c ∈ cs, CallOk σ B T0 c) → (∀ k ∈ ks, k.total fs + 1 ≤ T0) → T0 + 1 ≤ B →
      ∀ J ∈ Tree.instsKids fs lp H I j ps ks, CtrOk P fs B J.t
  | [], _, _, _, _, _, _, _, _, _, _, J, hJ => by rw [instsKids_nil] at hJ; exact absurd hJ List.not_mem_nil
  | _ :: _, _, _, _, _, [], _, _, _, _, _, J, hJ => by
    rw [instsKids_nil_left] at hJ; exact absurd hJ List.not_mem_nil
  | k :: ks, σ, c :: cs, I, j, p :: ps, T0, ⟨hn, hc, hks⟩, hcs, hkt, hT, J, hJ => by
    rw [instsKids_cons, List.mem_append] at hJ
    rcases hJ with hJ | hJ
    · cases ht : c.taken
      · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hc
        obtain ⟨⟨f', σ', rfl⟩, -⟩ := hc
        rw [insts_phantom, List.mem_singleton] at hJ
        subst hJ
        intro _ _ _ _ _ h; cases h
      · simp only [ht, ↓reduceIte] at hc
        have hk1 := hkt k List.mem_cons_self
        refine insts_ctr hfs hP k p _ hc (by omega) ?_ J hJ
        intro f' σ' bufs' kids' fn' hk' hf' hl
        subst hk'
        have hc' := hc
        unfold Tree.Valid at hc'
        obtain ⟨fn'', hf'', hpm, -⟩ := hc'
        have hfe := Option.some.inj (hf''.symm.trans hf')
        subst fn''
        obtain ⟨hln, _, -, hs, -⟩ := hP.loop f' fn' hf' hl
        obtain ⟨-, -, p0, prest, hps, -⟩ := loopShape_spec hs
        simp only [Tree.name] at hn
        subst f'
        obtain ⟨a, rest, e, ha, hσa, he⟩ := hcs c List.mem_cons_self hln
        rw [hps, ha] at hpm
        simp only [List.map_cons, List.cons.injEq] at hpm
        exact ⟨p0, prest, e, hps, hpm.1.trans hσa, by omega⟩
    · exact instsKids_ctr hfs hP ks σ cs I (j + 1) ps hks (fun c' h ↦ hcs c' (List.mem_cons_of_mem _ h))
        (fun k' h ↦ hkt k' (List.mem_cons_of_mem _ h)) hT J hJ
  | _ :: _, _, [], _, _, _ :: _, _, h, _, _, _, _, _ => h.elim
end

end

end

end LeanVM.Guest.Res
