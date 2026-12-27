/-
  LeanVM.Guest.B1.LeanPcs.PlacedNode

  A valid node whose callees' trees are placed is placed: its shape, its pops and its exactness
  from its callees', whatever their number.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Placed
public import LeanVM.Guest.B1.Digest.PlacedPops
public import LeanVM.Guest.B1.Tables.FlatAt
public import LeanVM.Guest.B1.Main.KidsT
public import LeanVM.Guest.Exact.Kids
import LeanVM.Guest.Exact.Free
import LeanVM.Core.StmtsAppend
import Mathlib.Data.List.GetD

/-!
# Placed nodes

A function counted by its tree (a `Shp.node`) has a placed lemma whose tree is the node at its
honest valuation. The node's shape, its pops and its exactness follow from its callees', by
induction on the calls.

* `splice_sameStreams`: a path's entries, with callees' entries that agree stream by stream
  spliced in, agree stream by stream. `kidsValid_of_node`: a valid node's callees' trees are valid
  at its calls.
* **`placedT_node`**: a valid node, exact, whose entered callees' trees are placed at the shapes
  `shps`, popping `pops`, in call order, and whose calls not entered pop nothing, is placed at
  `.node f heap shps`, popping its path's entries with `pops` spliced in. `placedT_node2`: its
  form for two calls.
* `KidT names shps pops`: one predicate for every callee's tree, which a composition over callees
  of one predicate gives: for some `j`, the tree is named `names[j]` and placed at `shps[j]`,
  popping `pops[j]`. `KidsSame`: calls of one function have one shape and one list of pops, so a
  tree of `KidT` is read by its name (`KidT.at`); `kidsSame_of_nodup`: distinct functions.
* **`placedT_flat`**: `placedT_node` for a flat body `pre ⧺ [.ret vs]` whose callees' trees are of
  `KidT`: the node is placed at `.node f heap shps`, popping the body's skeleton with `pops`
  spliced in. `exactAt_flat`: the node is exact where its path's events are; `forall₂_taken`: the
  condition on the calls not entered, where every call is entered.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget

@[expose] public section

variable {rd : Reader} {σ : Val}

/-! ## A node, its callees in call order -/

/-- **A path's entries with entries that agree stream by stream spliced in agree stream by
stream.** -/
theorem splice_sameStreams (es : List Ev) : ∀ {qs ps : List (List Pop)},
    List.Forall₂ SameStreams qs ps → SameStreams (splice rd σ es qs) (splice rd σ es ps) := by
  induction es with
  | nil => exact fun _ ↦ SameStreams.refl _
  | cons e es ih =>
    intro qs ps h
    cases e with
    | atom a =>
      rw [splice, splice]
      exact (SameStreams.refl _).append (ih h)
    | inK c =>
      rw [splice, splice]
      exact ih h
    | call f as rs =>
      cases h with
      | nil => exact SameStreams.refl _
      | cons h hs =>
        rw [splice, splice]
        exact h.append (ih hs)
    | skip f as =>
      cases h with
      | nil => exact SameStreams.refl _
      | cons h hs =>
        rw [splice, splice]
        exact h.append (ih hs)

/-- The callees' trees of a valid node are valid at its path's calls. -/
theorem kidsValid_of_node {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    {bufs : List ℕ} {ks : List Tree} {args rets : List E}
    (hv : (Memory.Tree.node f σ bufs ks).Valid coreProgram rd args rets) {es : List Ev}
    {vs : List V} (hw : walk σ fn.body = .ret es vs) :
    Tree.KidsValid coreProgram rd σ (calls es) ks := by
  obtain ⟨fn', hf', -, es', vs', hw', -, -, hkv⟩ := hv
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
  rw [hw, Out.ret.injEq] at hw'
  rw [hw'.1]
  exact hkv

/-- **The callees of a valid node, placed in call order**: where each entered callee's tree is
placed at its shape, popping its entries, and a call not entered pops nothing, the trees have the
shapes, pop the entries stream by stream and are exact at every node. -/
private theorem kids_placed : ∀ {cs : List Call} {ks : List Tree} {shps : List Shp}
    {pops : List (List Pop)}, Tree.KidsValid coreProgram rd σ cs ks →
    KidsT cs (List.zipWith (PlacedT · · rd) shps pops) ks →
    List.Forall₂ (fun (c : Call) (p : List Pop) ↦ c.taken = false → p = []) cs pops →
    shps.length = pops.length →
    KidsT cs (Shp.HoldsL coreProgram shps) ks ∧
      List.Forall₂ SameStreams (Tree.popsKids coreProgram rd ks) pops ∧
      Tree.EveryKids (ExactAt coreProgram rd) ks
  | [], [], _, _, _, _, .nil, _ => ⟨trivial, .nil, by rw [Tree.EveryKids]; trivial⟩
  | c :: cs, k :: ks, S :: shps, _, hkv, hK, .cons hp hskip, hl => by
    obtain ⟨-, hc, hkv⟩ := hkv
    obtain ⟨hT, hK⟩ := hK
    obtain ⟨hS, hP, hE⟩ := kids_placed hkv hK hskip (Nat.succ.inj hl)
    rw [Shp.HoldsL, Tree.popsKids, Tree.EveryKids]
    by_cases ht : c.taken = true
    · exact ⟨⟨fun _ ↦ (hT ht).1.1, hS⟩, .cons (hT ht).1.2 hP, (hT ht).2, hE⟩
    · rw [ite_eq_right ht] at hc
      obtain ⟨⟨g, σ', rfl⟩, -⟩ := hc
      rw [hp (by simpa using ht)]
      exact ⟨⟨fun h ↦ absurd h ht, hS⟩, .cons (SameStreams.refl _) hP, Tree.every_phantom, hE⟩
  | [], _ :: _, _, _, h, _, _, _ => h.elim
  | _ :: _, [], _, _, h, _, _, _ => h.elim
  | _ :: _, _ :: _, [], _, _, _, .cons _ _, hl => (Nat.succ_ne_zero _ hl.symm).elim

/-- **A valid node whose callees' trees are placed is placed.** The node is exact; each entered
callee's tree is placed at its shape of `shps`, popping its entries of `pops`, in call order; a
call not entered pops nothing. Then the node has the shape `.node f heap shps`, pops its path's
entries with `pops` spliced in, and is exact at every node. -/
theorem placedT_node {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {bufs : List ℕ}
    {ks : List Tree} {args rets : List E}
    (hv : (Memory.Tree.node f σ bufs ks).Valid coreProgram rd args rets) {es : List Ev}
    {vs : List V} (hw : walk σ fn.body = .ret es vs) (hE : ExactAt coreProgram rd f σ)
    {shps : List Shp} {pops : List (List Pop)}
    (hK : KidsT (calls es) (List.zipWith (PlacedT · · rd) shps pops) ks)
    (hskip : List.Forall₂ (fun (c : Call) (p : List Pop) ↦ c.taken = false → p = []) (calls es)
      pops)
    (hl : shps.length = pops.length) (heap : ℕ) :
    PlacedT (.node f heap shps) (splice rd σ es pops) rd (Memory.Tree.node f σ bufs ks) := by
  obtain ⟨hS, hP, hEk⟩ := kids_placed (kidsValid_of_node hf hv hw) hK hskip hl
  have hlen : (calls es).length = (Shp.HoldsL coreProgram shps).length := by
    rw [Shp.length_holdsL, hl, hskip.length_eq]
  refine ⟨⟨?_, ?_⟩, Tree.every_node.mpr ⟨hE, hEk⟩⟩
  · rw [Shp.Holds]
    refine ⟨σ, bufs, ks, rfl, fun fn' es' vs' hf' hw' ↦ ?_⟩
    obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
    rw [hw, Out.ret.injEq] at hw'
    rw [← hw'.1]
    exact ⟨hlen.le, hS⟩
  · rw [Tree.pops_node hf hw]
    exact splice_sameStreams es hP

/-- **A valid node of two calls whose entered callees' trees are placed** (`placedT_node`): with
its own entries `own` popped before its calls, it is a tree of the node's shape, popping `own`
then its callees' entries, exact at every node. A call not entered pops nothing. -/
theorem placedT_node2 {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hpin : Stmt.blockNextOk isComputed pinsInverse fn.body = true) {bufs : List ℕ}
    {ks : List Tree} {args rets : List E}
    (hv : (Memory.Tree.node f σ bufs ks).Valid coreProgram rd args rets) {es : List Ev}
    {vs : List V} (hw : walk σ fn.body = .ret es vs) {c1 c2 : Call} (hcs : calls es = [c1, c2])
    {own : List Pop}
    (hsp : ∀ qs : List (List Pop),
      splice rd σ es qs = own ++ (qs.headD [] ++ qs.tail.headD []))
    {S1 S2 : Shp} {p1 p2 : List Pop}
    (hK : KidsT [c1, c2] [PlacedT S1 p1 rd, PlacedT S2 p2 rd] ks)
    (h1 : c1.taken = false → p1 = []) (h2 : c2.taken = false → p2 = []) (heap : ℕ) :
    PlacedT (.node f heap [S1, S2]) (own ++ (p1 ++ p2)) rd (Memory.Tree.node f σ bufs ks) := by
  rw [← show splice rd σ es [p1, p2] = own ++ (p1 ++ p2) from hsp _]
  refine placedT_node hf hv hw (exactAt_of_body hf hpin hv rd) ?_ ?_ rfl heap
  · rw [hcs]
    exact hK
  · rw [hcs]
    exact .cons h1 (.cons h2 .nil)

/-! ## Callees' trees of one predicate -/

/-- **A callee's tree, by its name**: for some `j`, the tree is named `names[j]` and placed at
`shps[j]`, popping `pops[j]`. One predicate for every callee of a node. -/
def KidT (names : List FnId) (shps : List Shp) (pops : List (List Pop)) (rd : Reader)
    (t : Tree) : Prop :=
  ∃ j, t.name = names.getD j 0 ∧ PlacedT (shps.getD j (.skip 0)) (pops.getD j []) rd t

/-- **Calls of one function have one shape and one list of pops.** -/
def KidsSame (names : List FnId) (shps : List Shp) (pops : List (List Pop)) : Prop :=
  ∀ i < names.length, ∀ j < names.length, names.getD i 0 = names.getD j 0 →
    shps.getD i (.skip 0) = shps.getD j (.skip 0) ∧ pops.getD i [] = pops.getD j []

/-- Distinct functions. -/
theorem kidsSame_of_nodup {names : List FnId} (h : names.Nodup) (shps : List Shp)
    (pops : List (List Pop)) : KidsSame names shps pops := fun i hi j hj e ↦ by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at e
  obtain rfl := (List.Nodup.getElem_inj_iff h).mp e
  exact ⟨rfl, rfl⟩

/-- Callee `j`'s tree, by its name: a tree of `KidT` is placed at a shape of `shps`, so it is
named as one of `names`. -/
theorem KidT.at {names : List FnId} {shps : List Shp} {pops : List (List Pop)}
    (hsame : KidsSame names shps pops) (hl : shps.length = names.length) {t : Tree}
    (h : KidT names shps pops rd t) {j : ℕ} (hj : j < names.length)
    (hn : t.name = names.getD j 0) :
    PlacedT (shps.getD j (.skip 0)) (pops.getD j []) rd t := by
  obtain ⟨j', hn', hp⟩ := h
  have hj' : j' < names.length := by
    by_contra hc
    have hs : shps.length ≤ j' := by
      rw [hl]
      exact Nat.le_of_not_lt hc
    rw [List.getD_eq_default _ _ hs] at hp
    exact hp.1.1
  obtain ⟨es, ep⟩ := hsame j' hj' j hj (hn'.symm.trans hn)
  rw [← es, ← ep]
  exact hp

/-- The callees' trees of one predicate, each read by its call, are placed in call order. -/
private theorem kidsT_zip {T : Tree → Prop} : ∀ {cs : List Call} {ks : List Tree}
    {shps : List Shp} {pops : List (List Pop)} {m : ℕ}, Tree.KidsValid coreProgram rd σ cs ks →
    KidsT cs (List.replicate m T) ks → cs.length ≤ m → shps.length = cs.length →
    pops.length = cs.length →
    (∀ j (hj : j < cs.length), ∀ t, T t → t.name = cs[j].f →
      PlacedT (shps.getD j (.skip 0)) (pops.getD j []) rd t) →
    KidsT cs (List.zipWith (PlacedT · · rd) shps pops) ks
  | [], _, _, _, _, _, _, _, _, _, _ => trivial
  | c :: cs, k :: ks, S :: shps, p :: pops, m + 1, hkv, hK, hm, hls, hlp, hat => by
    obtain ⟨hname, -, hkv⟩ := hkv
    obtain ⟨hT, hK⟩ := hK
    refine ⟨fun ht ↦ ?_, kidsT_zip hkv hK (Nat.le_of_succ_le_succ hm) (Nat.succ.inj hls)
      (Nat.succ.inj hlp) fun j hj t ht hn ↦ ?_⟩
    · have h := hat 0 (Nat.zero_lt_succ _) k (hT ht) hname
      rwa [List.getD_cons_zero, List.getD_cons_zero] at h
    · have h := hat (j + 1) (Nat.succ_lt_succ hj) t ht hn
      rwa [List.getD_cons_succ, List.getD_cons_succ] at h
  | _ :: _, [], _, _, _, h, _, _, _, _, _ => h.elim
  | _ :: _, _ :: _, [], _, _, _, _, _, h, _, _ => (Nat.succ_ne_zero _ h.symm).elim
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, h, _ => (Nat.succ_ne_zero _ h.symm).elim
  | _ :: _, _ :: _, _ :: _, _ :: _, 0, _, _, h, _, _, _ => (Nat.not_succ_le_zero _ h).elim

/-- A flat body's node at a valuation whose dispatches are in range is exact where its path's
events are. -/
theorem exactAt_flat {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {pre : List Stmt}
    {vs : List V} (hb : fn.body = pre ⧺ [.ret vs]) (hflat : pre.all LeanVM.Core.Stmt.flat = true)
    (hdo : ∀ s ∈ pre, DispOk σ s) (hex : ∀ e ∈ pre.flatMap (flEvs σ), e.Exact rd σ) :
    ExactAt coreProgram rd f σ :=
  exactAt_of_walk hf (hb ▸ walk_flat σ vs pre hflat hdo) hex

/-- The condition on the calls not entered, where every call is entered. -/
theorem forall₂_taken : ∀ {cs : List Call} {pops : List (List Pop)},
    cs.map (·.taken) = List.replicate pops.length true →
    List.Forall₂ (fun (c : Call) (p : List Pop) ↦ c.taken = false → p = []) cs pops
  | [], [], _ => .nil
  | c :: cs, p :: pops, h => by
    rw [List.map_cons, List.length_cons, List.replicate_succ, List.cons.injEq] at h
    exact .cons (fun hf ↦ absurd (h.1.symm.trans hf) (by decide)) (forall₂_taken h.2)
  | [], _ :: _, h => by simp [List.replicate_succ] at h
  | _ :: _, [], h => by simp at h

/-- **A flat body's node whose callees' trees are of one predicate is placed.** The body is
`pre ⧺ [.ret vs]`, flat; the node is valid at a valuation whose dispatches are in range, and
exact; its calls are of the functions `names`, in call order, calls of one function having one
shape and one list of pops; each entered callee's tree is of `KidT names shps pops`; a call not
entered pops nothing. Then the node has the shape `.node f heap shps`, pops the body's skeleton
with `pops` spliced in, and is exact at every node. -/
theorem placedT_flat {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {pre : List Stmt}
    {vs : List V} (hb : fn.body = pre ⧺ [.ret vs]) (hflat : pre.all LeanVM.Core.Stmt.flat = true)
    (hnd : pre.all Digest.flatND = true) {bufs : List ℕ} {ks : List Tree} {args rets : List E}
    (hv : (Memory.Tree.node f σ bufs ks).Valid coreProgram rd args rets)
    (hdo : ∀ s ∈ pre, DispOk σ s) (hE : ExactAt coreProgram rd f σ) {names : List FnId}
    {shps : List Shp} {pops : List (List Pop)} (hsame : KidsSame names shps pops)
    (hnames : (flatCalls pre σ).map (·.f) = names) (hl : shps.length = names.length)
    (hK : KidsT (flatCalls pre σ) (List.replicate names.length (KidT names shps pops rd)) ks)
    (hskip : List.Forall₂ (fun (c : Call) (p : List Pop) ↦ c.taken = false → p = [])
      (flatCalls pre σ) pops)
    (heap : ℕ) :
    PlacedT (.node f heap shps) (Main.spliceS rd σ (pre.filterMap Digest.popSD) pops) rd
      (Memory.Tree.node f σ bufs ks) := by
  have hw : walk σ fn.body = .ret (pre.flatMap (flEvs σ)) vs := by
    rw [hb]
    exact walk_flat σ vs pre hflat hdo
  have hc : calls (pre.flatMap (flEvs σ)) = flatCalls pre σ :=
    calls_of_walk_flat hf hb hflat hdo fn _ _ hf hw
  have hkv := kidsValid_of_node hf hv hw
  rw [hc] at hkv
  subst hnames
  have hlc : shps.length = (flatCalls pre σ).length := by rw [hl, List.length_map]
  rw [List.length_map] at hK
  rw [← Digest.splice_flatND pre hnd]
  refine placedT_node hf hv hw hE ?_ ?_ (hlc.trans hskip.length_eq) heap
  · rw [hc]
    refine kidsT_zip hkv hK le_rfl hlc hskip.length_eq.symm fun j hj t ht hn ↦ ?_
    have hj' : j < ((flatCalls pre σ).map (·.f)).length := by
      rw [List.length_map]
      exact hj
    refine ht.at hsame hl hj' (hn.trans ?_)
    rw [List.getD_eq_getElem _ _ hj', List.getElem_map]
  · rw [hc]
    exact hskip

end
end LeanVM.Guest.B1.LeanPcs
