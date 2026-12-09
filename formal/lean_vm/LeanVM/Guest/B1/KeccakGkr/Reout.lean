/-
  LeanVM.Guest.B1.KeccakGkr.Reout

  Re-choosing, in every node of a call tree, values its function's body uses only as `KECCAK` outputs.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.FlatGBE
public import LeanVM.Guest.B1.Fs.ChainData
import LeanVM.Guest.Memory.Retemp
import LeanVM.Guest.Bridge.PairEvery
import Mathlib.Tactic.SplitIfs

/-!
# Re-choosing `KECCAK` outputs

On a free reader a `KECCAK` atom holds of any words, so a value its function's body reads nowhere but as a `KECCAK`'s
output can take any word: the tree stays valid, the same paths, `HeapBuf`s, placement, data and loads. A completeness
proof built from a relation gets a tree whose such words nobody chose; this re-chooses them, as the Spec's.

* `atomKept`, `Stmt.keptList`: the values a body names that a re-choice keeps, all but its `KECCAK`s' outputs (their
  tokens and messages, every other atom's values and temporaries, conditions, calls, returns). `outOnly u fn`: the
  values `u` are no parameter of `fn` and none of those, compared by index, decided by the kernel.
* `Tree.reout U ν t`: every node of `f` at `σ` takes `ν f σ v` at each `v ∈ U f` (`reoutVal`), phantoms unchanged.
  With every function `outOnly (U g)` and a free reader it keeps the name, the size, validity, `BufsOk`, `Placed`,
  `Data`, `LoadsIn` and exactness (`valid_reout`, ..., `exT_reout`); the placed relations by a tree satisfying a
  predicate lift (`RelAtInT.reout`, `CompleteAtDTBR.reout`, `CompleteAtFBT.reout`).
* `specOut σ S cs`: each permutation's challenge cell and second cell of the chains `cs` from the states `S`, with
  its output's words (`specWords`); `chainsData_reoutVal`: re-chosen as these where `u` says, the other cells already
  holding theirs, the chains write their sponges' words (`ChainsData`), their messages and tokens kept (`dataOk`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

/-! ## What a re-choice keeps -/

/-- **The values an atom names that a re-choice of `KECCAK` outputs keeps**: a `KECCAK`'s token and messages, every
other atom's values and temporaries. -/
def atomKept : Atom → List V
  | .const d _ => [d]
  | .add d a b => [d, a, b]
  | .mul d a b => [d, a, b]
  | .copy d s => [d, s]
  | .load d p _ => [d, p]
  | .assertEq a b => [a, b]
  | .assertNe x inv p => [x, inv, p]
  | .rangeCheck x y t1 t2 k => [x, y, k, t1, t2]
  | .assertInK a b => [a, b]
  | .keccak msgs tok _ _ _ => tok :: msgs
  | .frameAddr p run => p :: run
  | .hint h => hintUses h
  | .touch t p => [p, t]

mutual
/-- The values a statement names that a re-choice keeps: `Stmt.uses` with `atomKept`. -/
def Stmt.kept : Stmt → List V
  | .atom a => atomKept a
  | .ite c z n => c :: (Stmt.keptList z ++ Stmt.keptList n)
  | .match_ x arms => x :: Stmt.keptArms arms
  | .call _ args rets => args ++ rets
  | .callIf c _ args => c :: args
  | .dispatch x _ args rets => x :: (args ++ rets)
  | .ret vs => vs

/-- `Stmt.kept` of a block. -/
def Stmt.keptList : List Stmt → List V
  | [] => []
  | s :: ss => Stmt.kept s ++ Stmt.keptList ss

/-- `Stmt.kept` of arms. -/
def Stmt.keptArms : List (List Stmt) → List V
  | [] => []
  | a :: as => Stmt.keptList a ++ Stmt.keptArms as
end

/-- **The values `u` occur in `fn` only as `KECCAK` outputs**: none is a parameter or a value its body keeps,
compared by index. -/
def outOnly (u : List V) (fn : Fn) : Bool :=
  (fn.params ++ Stmt.keptList fn.body).all fun v => !(idxMask u).testBit v.idx

theorem testBit_idxMask : ∀ {u : List V} {v : V}, v ∈ u → (idxMask u).testBit v.idx = true
  | w :: ws, v, h => by
    rw [idxMask, Nat.testBit_or]
    rcases List.mem_cons.mp h with rfl | h
    · simp [Nat.testBit_shiftLeft]
    · rw [testBit_idxMask h, Bool.true_or]

theorem not_mem_of_outOnly {u : List V} {fn : Fn} (h : outOnly u fn = true) {v : V}
    (hv : v ∈ fn.params ++ Stmt.keptList fn.body) : v ∉ u := fun hu => by
  have := List.all_eq_true.mp h v hv
  rw [testBit_idxMask hu] at this
  exact Bool.noConfusion this

theorem outOnly_nil (fn : Fn) : outOnly [] fn = true := by
  simp [outOnly, idxMask]

/-- A non-`KECCAK` atom keeps its values and temporaries. -/
theorem atomKept_eq (a : Atom) (hk : ¬ ∃ m t o i fl, a = .keccak m t o i fl) :
    atomKept a = atomUses a ++ atomTmps a := by
  cases a <;> simp_all [atomKept, atomUses, atomTmps]

/-! ## Paths -/

/-- The values an event names that a re-choice keeps. -/
def Ev.kept : Ev → List V
  | .atom a => atomKept a
  | .inK c => [c]
  | .call _ args rets => args ++ rets
  | .skip _ args => args

/-- Every value an outcome's events keep, and its returned values, satisfy `q`. -/
def Out.AllK (q : V → Prop) : Out → Prop
  | .fall es => ∀ e ∈ es, ∀ v ∈ e.kept, q v
  | .ret es vs => (∀ e ∈ es, ∀ v ∈ e.kept, q v) ∧ ∀ v ∈ vs, q v
  | .stuck => True

section Walk

variable {σ σ' : Val}

mutual
/-- **A path depends only on what the block keeps.** -/
theorem walk1_congrK : ∀ (s : Stmt), (∀ v ∈ Stmt.kept s, σ' v = σ v) → walk1 σ' s = walk1 σ s
  | .atom _, _ => rfl
  | .ite c z n, h => by
      simp only [Stmt.kept, List.mem_cons, List.mem_append] at h
      rw [walk1, walk1, h c (Or.inl rfl), walk_congrK z fun v hv => h v (Or.inr (Or.inl hv)),
        walk_congrK n fun v hv => h v (Or.inr (Or.inr hv))]
  | .match_ x arms, h => by
      simp only [Stmt.kept, List.mem_cons] at h
      rw [walk1, walk1]
      exact walkArms_congrK x (h x (Or.inl rfl)) arms 0 fun v hv => h v (Or.inr hv)
  | .call .., _ => rfl
  | .callIf c f args, h => by
      rw [walk1, walk1, h c (by simp [Stmt.kept])]
  | .dispatch x fs args rets, h => by
      rw [walk1, walk1]
      exact pick_congr (h x (by simp [Stmt.kept])) fs 0
  | .ret _, _ => rfl

theorem walk_congrK : ∀ (ss : List Stmt), (∀ v ∈ Stmt.keptList ss, σ' v = σ v) →
    walk σ' ss = walk σ ss
  | [], _ => rfl
  | s :: ss, h => by
      simp only [Stmt.keptList, List.mem_append] at h
      rw [walk, walk, walk1_congrK s fun v hv => h v (Or.inl hv),
        walk_congrK ss fun v hv => h v (Or.inr hv)]

theorem walkArms_congrK (x : V) (hx : σ' x = σ x) : ∀ (arms : List (List Stmt)) (j : ℕ),
    (∀ v ∈ Stmt.keptArms arms, σ' v = σ v) → walkArms σ' x j arms = walkArms σ x j arms
  | [], _, _ => rfl
  | a :: as, j, h => by
      simp only [Stmt.keptArms, List.mem_append] at h
      unfold walkArms
      rw [hx, walk_congrK a fun v hv => h v (Or.inl hv),
        walkArms_congrK x hx as (j + 1) fun v hv => h v (Or.inr hv)]
end

variable {q : V → Prop}

theorem Out.allK_pre {es : List Ev} (h : ∀ e ∈ es, ∀ v ∈ e.kept, q v) :
    ∀ {o : Out}, o.AllK q → (o.pre es).AllK q
  | .fall _, h' => by
      simp only [Out.pre, Out.AllK, List.mem_append] at h' ⊢
      exact fun e he => he.elim (h e) (h' e)
  | .ret _ _, h' => by
      simp only [Out.pre, Out.AllK, List.mem_append] at h' ⊢
      exact ⟨fun e he => he.elim (h e) (h'.1 e), h'.2⟩
  | .stuck, _ => trivial

theorem Out.allK_seq {k : Out} (hk : k.AllK q) : ∀ {o : Out}, o.AllK q → (o.seq k).AllK q
  | .fall _, h => Out.allK_pre (by simpa only [Out.AllK] using h) hk
  | .ret _ _, h => h
  | .stuck, _ => trivial

theorem pick_allK {x : V} {args rets : List V} (ha : ∀ v ∈ args ++ rets, q v) :
    ∀ (fs : List FnId) (j : ℕ), (pick σ x args rets j fs).AllK q
  | [], _ => trivial
  | f :: fs, j => by
      unfold pick
      split_ifs
      · simp only [Out.AllK, List.mem_singleton, forall_eq]
        exact ha
      · exact pick_allK ha fs (j + 1)

mutual
/-- **What a path keeps, the block keeps.** -/
theorem walk1_allK : ∀ (s : Stmt), (∀ v ∈ Stmt.kept s, q v) → (walk1 σ s).AllK q
  | .atom a, h => by
      simp only [walk1, Out.AllK, List.mem_singleton, forall_eq]
      exact h
  | .ite c z n, h => by
      rw [walk1]
      refine Out.allK_pre (fun e he v hv => ?_) ?_
      · rw [List.mem_singleton] at he
        subst he
        simp only [Ev.kept, List.mem_singleton] at hv
        subst hv
        exact h _ (by simp [Stmt.kept])
      · split_ifs
        · exact walk_allK z fun v hv => h v (by simp [Stmt.kept, hv])
        · exact walk_allK n fun v hv => h v (by simp [Stmt.kept, hv])
  | .match_ x arms, h => by
      rw [walk1]
      exact walkArms_allK x arms 0 fun v hv => h v (by simp [Stmt.kept, hv])
  | .call f args rets, h => by
      simp only [walk1, Out.AllK, List.mem_singleton, forall_eq]
      exact h
  | .callIf c f args, h => by
      rw [walk1]
      simp only [Out.AllK]
      intro e he v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simp only [Ev.kept, List.mem_singleton] at hv
        subst hv
        exact h _ (by simp [Stmt.kept])
      · split_ifs at hv <;> simp only [Ev.kept, List.append_nil] at hv <;> exact h v (by simp [Stmt.kept, hv])
  | .dispatch x fs args rets, h => by
      rw [walk1]
      exact pick_allK (fun v hv => h v (by simp only [Stmt.kept, List.mem_cons]; exact Or.inr hv)) fs 0
  | .ret vs, h => by
      simp only [walk1, Out.AllK]
      exact ⟨fun _ he => (List.not_mem_nil he).elim, h⟩

theorem walk_allK : ∀ (ss : List Stmt), (∀ v ∈ Stmt.keptList ss, q v) → (walk σ ss).AllK q
  | [], _ => by simp [walk, Out.AllK]
  | s :: ss, h => by
      rw [walk]
      exact Out.allK_seq (walk_allK ss fun v hv => h v (by simp [Stmt.keptList, hv]))
        (walk1_allK s fun v hv => h v (by simp [Stmt.keptList, hv]))

theorem walkArms_allK (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ), (∀ v ∈ Stmt.keptArms arms, q v) →
    (walkArms σ x j arms).AllK q
  | [], _, _ => trivial
  | a :: as, j, h => by
      unfold walkArms
      split_ifs
      · exact walk_allK a fun v hv => h v (by simp [Stmt.keptArms, hv])
      · exact walkArms_allK x as (j + 1) fun v hv => h v (by simp [Stmt.keptArms, hv])
end

end Walk

/-! ## Congruences on what a path keeps -/

section Congr

variable {σ σ' : Val} {es : List Ev}

theorem allocs_congrK (h : ∀ e ∈ es, ∀ v ∈ e.kept, σ' v = σ v) : allocs σ' es = allocs σ es := by
  refine filterMap_congr' fun e he => ?_
  cases e with
  | atom a =>
      cases a with
      | hint hh =>
          cases hh with
          | allocDyn d s => simp only [Ev.alloc?, h _ he s (by simp [Ev.kept, atomKept, hintUses])]
          | _ => rfl
      | _ => rfl
  | _ => rfl

theorem allocDsts_congrK (h : ∀ e ∈ es, ∀ v ∈ e.kept, σ' v = σ v) :
    (allocDsts es).map σ' = (allocDsts es).map σ := by
  refine List.map_congr_left fun d hd => ?_
  obtain ⟨e, he, hed⟩ := List.mem_filterMap.mp hd
  cases e with
  | atom a =>
      cases a with
      | hint hh =>
          cases hh with
          | alloc d' n =>
              simp only [Ev.allocDst?, Option.some.injEq] at hed
              subst hed
              exact h _ he _ (by simp [Ev.kept, atomKept, hintUses])
          | allocDyn d' s =>
              simp only [Ev.allocDst?, Option.some.injEq] at hed
              subst hed
              exact h _ he _ (by simp [Ev.kept, atomKept, hintUses])
          | _ => simp [Ev.allocDst?] at hed
      | _ => simp [Ev.allocDst?] at hed
  | _ => simp [Ev.allocDst?] at hed

theorem addrs_congrK (h : ∀ e ∈ es, ∀ v ∈ e.kept, σ' v = σ v) : ∀ q ∈ addrs es, σ' q.1 = σ q.1 := by
  intro q hq
  obtain ⟨e, he, heq⟩ := List.mem_filterMap.mp hq
  cases e with
  | atom a =>
      cases a with
      | frameAddr p run =>
          cases run with
          | nil => simp [Ev.addr?] at heq
          | cons r rs =>
              simp only [Ev.addr?, Option.some.injEq] at heq
              subst heq
              exact h _ he p (by simp [Ev.kept, atomKept])
      | _ => simp [Ev.addr?] at heq
  | _ => simp [Ev.addr?] at heq

theorem loadAddrs_congrK (h : ∀ e ∈ es, ∀ v ∈ e.kept, σ' v = σ v) : loadAddrs σ' es = loadAddrs σ es := by
  refine filterMap_congr' fun e he => ?_
  cases e with
  | atom a =>
      cases a with
      | load d p off => simp only [Ev.loadAddr?, h _ he p (by simp [Ev.kept, atomKept])]
      | _ => rfl
  | _ => rfl

/-- **Events hold on a free reader under a valuation agreeing on what they keep.** -/
theorem events_holds_keep {rd : Reader} (hfree : rd.free = true) (hag : ∀ e ∈ es, ∀ v ∈ e.kept, σ' v = σ v)
    (hes : ∀ e ∈ es, e.Holds rd σ) : ∀ e ∈ es, e.Holds rd σ' := by
  intro e he
  have hh := hes e he
  have ha := hag e he
  cases e with
  | atom a =>
      by_cases hk : ∃ m t o i fl, a = .keccak m t o i fl
      · obtain ⟨m, t, o, i, fl, rfl⟩ := hk
        exact ⟨hh.1, hh.2.1, Or.inl hfree⟩
      · refine (atom_holds_congr a fun v hv => ha v ?_).mpr hh
        show v ∈ atomKept a
        rw [atomKept_eq a hk]
        exact hv
  | inK c =>
      show IsInK (σ' c)
      rw [ha c (by simp [Ev.kept])]
      exact hh
  | call _ _ _ => trivial
  | skip _ _ => trivial

end Congr

/-! ## The re-chosen tree -/

variable (U : FnId → List V) (ν : FnId → Val → V → E)

/-- **The valuation of an instance of `f` with the values `U f` re-chosen** as `ν f σ`. -/
def reoutVal (f : FnId) (σ : Val) : Val := fun v => if v ∈ U f then ν f σ v else σ v

mutual
/-- **The re-chosen tree**: every node's values `U f` re-chosen. -/
def Tree.reout : Tree → Tree
  | .node f σ bufs kids => .node f (reoutVal U ν f σ) bufs (Tree.reoutKids kids)
  | .phantom f σ => .phantom f σ

/-- The re-chosen callees. -/
def Tree.reoutKids : List Tree → List Tree
  | [] => []
  | k :: ks => k.reout :: Tree.reoutKids ks
end

variable {U ν}

theorem reout_node' {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} :
    (Tree.node f σ bufs kids).reout U ν = .node f (reoutVal U ν f σ) bufs (Tree.reoutKids U ν kids) := by
  rw [Tree.reout]

theorem reout_phantom {f : FnId} {σ : Val} : (Tree.phantom f σ).reout U ν = .phantom f σ := by
  rw [Tree.reout]

theorem reoutKids_eq_map : ∀ ks : List Tree, Tree.reoutKids U ν ks = ks.map (Tree.reout U ν)
  | [] => by rw [Tree.reoutKids, List.map_nil]
  | k :: ks => by rw [Tree.reoutKids, List.map_cons, reoutKids_eq_map ks]

theorem reout_node {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} :
    (Tree.node f σ bufs kids).reout U ν = .node f (reoutVal U ν f σ) bufs (kids.map (Tree.reout U ν)) := by
  rw [reout_node', reoutKids_eq_map]

theorem reoutVal_eq {f : FnId} {σ : Val} {v : V} (h : v ∉ U f) : reoutVal U ν f σ v = σ v := ite_eq_right h

theorem name_reout : ∀ t : Tree, (t.reout U ν).name = t.name
  | .node .. => by rw [reout_node']; rfl
  | .phantom .. => by rw [reout_phantom]

section Sz

variable (fs : FnId → ℕ) (lp : FnId → Bool)

mutual
theorem sz_reout : ∀ t : Tree, (t.reout U ν).sz fs lp = t.sz fs lp
  | .node f σ bufs kids => by
      rw [reout_node', Tree.sz, Tree.sz, total_node, total_node, block_node, block_node,
        ← sum_map_sz (lp := lp), ← sum_map_sz (lp := lp) kids, map_sz_reoutKids kids]
  | .phantom .. => by rw [reout_phantom]

theorem map_sz_reoutKids : ∀ ks : List Tree,
    (Tree.reoutKids U ν ks).map (Tree.sz fs lp) = ks.map (Tree.sz fs lp)
  | [] => by rw [Tree.reoutKids]
  | k :: ks => by rw [Tree.reoutKids, List.map_cons, List.map_cons, sz_reout k, map_sz_reoutKids ks]
end

theorem total_reout (t : Tree) : (t.reout U ν).total fs = t.total fs :=
  congrArg Prod.fst (sz_reout fs (fun _ => false) t)

theorem block_reout (t : Tree) : (t.reout U ν).block fs lp = t.block fs lp :=
  congrArg Prod.snd (sz_reout fs lp t)

end Sz

/-! ## A node of a function `outOnly` its values -/

section Node

variable {f : FnId} {fn : Fn} {σ : Val}

theorem keep_reout (hO : outOnly (U f) fn = true) {v : V} (hv : v ∈ fn.params ++ Stmt.keptList fn.body) :
    reoutVal U ν f σ v = σ v :=
  reoutVal_eq (not_mem_of_outOnly hO hv)

theorem walk_reout (hO : outOnly (U f) fn = true) : walk (reoutVal U ν f σ) fn.body = walk σ fn.body :=
  walk_congrK fn.body fun _ hv => keep_reout hO (List.mem_append_right _ hv)

theorem params_reout (hO : outOnly (U f) fn = true) : fn.params.map (reoutVal U ν f σ) = fn.params.map σ :=
  List.map_congr_left fun _ hv => keep_reout hO (List.mem_append_left _ hv)

theorem allK_reout (hO : outOnly (U f) fn = true) :
    (walk σ fn.body).AllK fun v => reoutVal U ν f σ v = σ v :=
  walk_allK fn.body fun _ hv => keep_reout hO (List.mem_append_right _ hv)

variable {P : Core.Program} (hU : ∀ g fn, P.find? g = some fn → outOnly (U g) fn = true)
include hU

theorem events_reout {bufs bufs' : List ℕ} {ks ks' : List Tree} :
    (Tree.node f (reoutVal U ν f σ) bufs ks).events P = (Tree.node f σ bufs' ks').events P := by
  unfold Tree.events
  simp only [Tree.name, Tree.val]
  cases hf : P.find? f with
  | none => rfl
  | some fn => dsimp only; rw [walk_reout (hU f fn hf)]

/-- A node's events agree with its re-chosen valuation on what they keep. -/
theorem events_agree {bufs : List ℕ} {ks : List Tree} :
    ∀ e ∈ (Tree.node f σ bufs ks).events P, ∀ v ∈ e.kept, reoutVal U ν f σ v = σ v := by
  unfold Tree.events
  simp only [Tree.name, Tree.val]
  cases hf : P.find? f with
  | none => intro e he; exact (List.not_mem_nil he).elim
  | some fn =>
      have hA := allK_reout (ν := ν) (σ := σ) (hU f fn hf)
      dsimp only
      cases hw : walk σ fn.body with
      | ret es vs =>
          rw [hw] at hA
          simp only [Out.AllK] at hA
          exact hA.1
      | fall es => intro e he; exact (List.not_mem_nil he).elim
      | stuck => intro e he; exact (List.not_mem_nil he).elim

end Node

/-! ## What the re-chosen tree keeps -/

section Keep

variable {P : Core.Program} {rd : Reader}

mutual
/-- **The re-chosen tree is valid** on a free reader. -/
theorem valid_reout (hU : ∀ g fn, P.find? g = some fn → outOnly (U g) fn = true) (hfree : rd.free = true) :
    ∀ (t : Tree) {args rets : List E}, t.Valid P rd args rets → (t.reout U ν).Valid P rd args rets
  | .node f σ bufs kids, args, rets, ⟨fn, hf, hp, es, vs, hw, hr, hes, hk⟩ => by
      have hA := allK_reout (ν := ν) (σ := σ) (hU f fn hf)
      rw [hw] at hA
      simp only [Out.AllK] at hA
      rw [reout_node']
      refine ⟨fn, hf, by rw [params_reout (hU f fn hf)]; exact hp, es, vs,
        by rw [walk_reout (hU f fn hf)]; exact hw, by rw [List.map_congr_left hA.2]; exact hr,
        events_holds_keep hfree hA.1 hes, ?_⟩
      refine reoutKids_valid hU hfree kids σ _ (calls es) (fun c hc v hv => ?_) hk
      obtain ⟨e, he, hce⟩ := List.mem_filterMap.mp hc
      cases e with
      | call g a r =>
          cases hce
          exact hA.1 _ he v (by simpa [Ev.kept] using hv)
      | skip g a =>
          cases hce
          exact hA.1 _ he v (by simpa [Ev.kept] using hv)
      | atom _ => simp [Ev.call?] at hce
      | inK _ => simp [Ev.call?] at hce
  | .phantom .., _, _, h => h.elim

/-- `valid_reout` for the callees. -/
theorem reoutKids_valid (hU : ∀ g fn, P.find? g = some fn → outOnly (U g) fn = true) (hfree : rd.free = true) :
    ∀ (ks : List Tree) (σ σ' : Val) (cs : List Call), (∀ c ∈ cs, ∀ v ∈ c.args ++ c.rets, σ' v = σ v) →
      Tree.KidsValid P rd σ cs ks → Tree.KidsValid P rd σ' cs (Tree.reoutKids U ν ks)
  | [], _, _, [], _, _ => by rw [Tree.reoutKids]; trivial
  | k :: ks, σ, σ', c :: cs, hag, ⟨hn, hc, hks⟩ => by
      rw [Tree.reoutKids]
      have hargs : c.args.map σ' = c.args.map σ :=
        List.map_congr_left fun v hv => hag c List.mem_cons_self v (List.mem_append_left _ hv)
      have hrets : c.rets.map σ' = c.rets.map σ :=
        List.map_congr_left fun v hv => hag c List.mem_cons_self v (List.mem_append_right _ hv)
      refine ⟨by rw [name_reout]; exact hn, ?_,
        reoutKids_valid hU hfree ks σ σ' cs (fun c' hc' => hag c' (List.mem_cons_of_mem _ hc')) hks⟩
      by_cases ht : c.taken = true
      · rw [ite_eq_left ht] at hc ⊢
        rw [hargs, hrets]
        exact valid_reout hU hfree k hc
      · rw [ite_eq_right ht] at hc ⊢
        obtain ⟨⟨f, σk, rfl⟩, hph⟩ := hc
        rw [reout_phantom, hargs]
        exact ⟨⟨f, σk, rfl⟩, hph⟩
  | [], _, _, _ :: _, _, h => h.elim
  | _ :: _, _, _, [], _, h => h.elim
end

mutual
theorem bufsOk_reout (hU : ∀ g fn, P.find? g = some fn → outOnly (U g) fn = true) :
    ∀ t : Tree, t.BufsOk P → (t.reout U ν).BufsOk P
  | .node f σ bufs kids, hb => by
      rw [Tree.BufsOk] at hb
      rw [reout_node', Tree.BufsOk, events_reout hU (bufs' := bufs) (ks' := kids),
        allocs_congrK (events_agree hU)]
      exact ⟨hb.1, bufsOkKids_reout hU kids hb.2⟩
  | .phantom .., _ => by rw [reout_phantom, Tree.BufsOk]; trivial

theorem bufsOkKids_reout (hU : ∀ g fn, P.find? g = some fn → outOnly (U g) fn = true) :
    ∀ ks : List Tree, Tree.BufsOkKids P ks → Tree.BufsOkKids P (Tree.reoutKids U ν ks)
  | [], _ => by rw [Tree.reoutKids, Tree.BufsOkKids]; trivial
  | k :: ks, hb => by
      rw [Tree.BufsOkKids] at hb
      rw [Tree.reoutKids, Tree.BufsOkKids]
      exact ⟨bufsOk_reout hU k hb.1, bufsOkKids_reout hU ks hb.2⟩
end

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

mutual
theorem placed_reout (hU : ∀ g fn, P.find? g = some fn → outOnly (U g) fn = true) :
    ∀ (t : Tree) (p : ℕ × ℕ), t.Placed P fs cert p → (t.reout U ν).Placed P fs cert p
  | .node f σ bufs kids, p, hp => by
      rw [placed_node] at hp
      have hag : ∀ e ∈ (Tree.node f σ bufs kids).events P, ∀ v ∈ e.kept, reoutVal U ν f σ v = σ v :=
        events_agree hU
      rw [reout_node', placed_node, events_reout hU (bufs' := bufs) (ks' := kids), map_sz_reoutKids]
      exact ⟨⟨by rw [allocDsts_congrK hag]; exact hp.1.1, fun q hq => by
        rw [addrs_congrK hag q hq]; exact hp.1.2 q hq⟩, placedKids_reout hU kids _ hp.2⟩
  | .phantom .., p, _ => by rw [reout_phantom]; exact placed_phantom

theorem placedKids_reout (hU : ∀ g fn, P.find? g = some fn → outOnly (U g) fn = true) :
    ∀ (ks : List Tree) (ps : List (ℕ × ℕ)), Tree.PlacedKids P fs cert ps ks →
      Tree.PlacedKids P fs cert ps (Tree.reoutKids U ν ks)
  | [], _, _ => by rw [Tree.reoutKids]; exact placedKids_nil
  | _ :: _, [], _ => by rw [Tree.reoutKids, Tree.PlacedKids]; trivial
  | k :: ks, p :: ps, hp => by
      rw [placedKids_cons] at hp
      rw [Tree.reoutKids, placedKids_cons]
      exact ⟨placed_reout hU k p hp.1, placedKids_reout hU ks ps hp.2⟩
end

mutual
theorem data_reout (hU : ∀ g fn, P.find? g = some fn → outOnly (U g) fn = true) :
    ∀ (t : Tree) (p : ℕ × ℕ) (i : ℕ), (t.reout U ν).Data P fs cert p i ↔ t.Data P fs cert p i
  | .node f σ bufs kids, p, i => by
      rw [reout_node', data_node, data_node, events_reout hU (bufs' := bufs) (ks' := kids), map_sz_reoutKids,
        dataKids_reout hU kids _ i]
  | .phantom .., p, i => by rw [reout_phantom]

theorem dataKids_reout (hU : ∀ g fn, P.find? g = some fn → outOnly (U g) fn = true) :
    ∀ (ks : List Tree) (ps : List (ℕ × ℕ)) (i : ℕ),
      Tree.DataKids P fs cert ps (Tree.reoutKids U ν ks) i ↔ Tree.DataKids P fs cert ps ks i
  | [], _, _ => by rw [Tree.reoutKids]
  | _ :: _, [], _ => by rw [Tree.reoutKids, Tree.DataKids, Tree.DataKids]
  | k :: ks, p :: ps, i => by
      rw [Tree.reoutKids, dataKids_cons, dataKids_cons, data_reout hU k p i, dataKids_reout hU ks ps i]
end

mutual
theorem loadsIn_reout (hU : ∀ g fn, P.find? g = some fn → outOnly (U g) fn = true) :
    ∀ (t : Tree) (R : ℕ → Prop) (p : ℕ × ℕ), t.LoadsIn P fs cert R p → (t.reout U ν).LoadsIn P fs cert R p
  | .node f σ bufs kids, R, p, hl => by
      have hag : ∀ e ∈ (Tree.node f σ bufs kids).events P, ∀ v ∈ e.kept, reoutVal U ν f σ v = σ v :=
        events_agree hU
      have hd : ∀ i, (Tree.node f (reoutVal U ν f σ) bufs (Tree.reoutKids U ν kids)).Data P fs cert p i ↔
          (Tree.node f σ bufs kids).Data P fs cert p i := fun i => by
        rw [← reout_node']; exact data_reout hU _ p i
      rw [loadsIn_node] at hl
      rw [reout_node', loadsIn_node, events_reout hU (bufs' := bufs) (ks' := kids), map_sz_reoutKids,
        loadAddrs_congrK hag]
      refine ⟨fun A hA => ?_, ?_⟩
      · obtain ⟨i, hi, h⟩ := hl.1 A hA
        exact ⟨i, hi, h.imp_left (hd i).mpr⟩
      · exact loadsInKids_mono _ _ (fun i h => h.imp_left (hd i).mpr) (loadsInKids_reout hU kids _ _ hl.2)
  | .phantom .., _, p, _ => by rw [reout_phantom]; exact loadsIn_phantom

theorem loadsInKids_reout (hU : ∀ g fn, P.find? g = some fn → outOnly (U g) fn = true) :
    ∀ (ks : List Tree) (R : ℕ → Prop) (ps : List (ℕ × ℕ)), Tree.LoadsInKids P fs cert R ps ks →
      Tree.LoadsInKids P fs cert R ps (Tree.reoutKids U ν ks)
  | [], _, _, _ => by rw [Tree.reoutKids]; exact loadsInKids_nil
  | _ :: _, _, [], _ => by rw [Tree.reoutKids, Tree.LoadsInKids]; trivial
  | k :: ks, R, p :: ps, hl => by
      rw [loadsInKids_cons] at hl
      rw [Tree.reoutKids, loadsInKids_cons]
      exact ⟨loadsIn_reout hU k R p hl.1, loadsInKids_reout hU ks R ps hl.2⟩
end

variable {Q Q' : FnId → Val → Prop}

mutual
theorem every_reout' (hQ : ∀ g σ, Q g σ → Q' g (reoutVal U ν g σ)) :
    ∀ t : Tree, t.Every Q → (t.reout U ν).Every Q'
  | .node f σ bufs kids, h => by
      rw [Tree.every_node] at h
      rw [reout_node', Tree.every_node]
      exact ⟨hQ f σ h.1, everyKids_reout hQ kids h.2⟩
  | .phantom .., _ => by rw [reout_phantom]; exact Tree.every_phantom

theorem everyKids_reout (hQ : ∀ g σ, Q g σ → Q' g (reoutVal U ν g σ)) :
    ∀ ks : List Tree, Tree.EveryKids Q ks → Tree.EveryKids Q' (Tree.reoutKids U ν ks)
  | [], _ => by rw [Tree.reoutKids, Tree.EveryKids]; trivial
  | k :: ks, h => by
      rw [Tree.EveryKids] at h
      rw [Tree.reoutKids, Tree.EveryKids]
      exact ⟨every_reout' hQ k h.1, everyKids_reout hQ ks h.2⟩
end

/-- **A node predicate of every node** holds of the re-chosen tree where it holds of each node's re-chosen
valuation. -/
theorem every_reout (t : Tree) (h : t.Every Q) (hQ : ∀ g σ, Q g σ → Q' g (reoutVal U ν g σ)) :
    (t.reout U ν).Every Q' :=
  every_reout' hQ t h

/-- **A node stays exact**: a hint names no value re-chosen. -/
theorem exactAt_reout (hU : ∀ g fn, P.find? g = some fn → outOnly (U g) fn = true) {g : FnId} {σ : Val}
    (h : ExactAt P rd g σ) : ExactAt P rd g (reoutVal U ν g σ) := by
  intro e he
  rw [events_reout hU (bufs' := []) (ks' := [])] at he
  have hx := h e he
  have hag := events_agree (ν := ν) hU (f := g) (σ := σ) (bufs := []) (ks := []) e he
  cases e with
  | atom a =>
      cases a with
      | hint hh => exact LeanVM.Guest.Bridge.Hint.Exact.congr (fun v hv => hag v hv) hx
      | _ => trivial
  | _ => trivial

/-- **The placed relation by a tree satisfying `T`, re-chosen**, on a free reader. -/
theorem RelAtInT.reout (hU : ∀ g fn, P.find? g = some fn → outOnly (U g) fn = true) (hfree : rd.free = true)
    {R D : ℕ → Prop} {fp n : ℕ} {f : FnId} {args rets : List E} {T T' : Tree → Prop}
    (h : RelAtInT P fs cert rd R D fp n f args rets T)
    (hT : ∀ t, t.name = f → t.Valid P rd args rets → T t → T' (t.reout U ν)) :
    RelAtInT P fs cert rd R D fp n f args rets T' := by
  obtain ⟨t, ⟨hn, hv, hb, hp, ht, hl, hd⟩, hTt⟩ := h
  refine ⟨t.reout U ν, ⟨by rw [name_reout]; exact hn, valid_reout hU hfree t hv, bufsOk_reout hU t hb, ?_,
    by rw [total_reout]; exact ht, ?_, fun i hi => ?_⟩, hT t hn hv hTt⟩ <;> rw [block_reout]
  · exact placed_reout hU t _ hp
  · exact loadsIn_reout hU t R _ hl
  · exact (data_reout hU t _ i).mpr (hd i hi)

end Keep

end
end LeanVM.Guest.Memory

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {U : FnId → List V} {ν : FnId → Val → V → E}

/-! ## The lifts -/

section Lift

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ} {f : FnId} {args : List E} {T T' : Reader → Tree → Prop}
  {B : ℕ}

/-- **An exact tree's re-choice is exact.** -/
theorem exT_reout (hU : ∀ g fn, coreProgram.find? g = some fn → outOnly (U g) fn = true) {rd : Reader}
    {t : Tree} (h : exT rd t) : exT rd (t.reout U ν) :=
  every_reout t h fun _ _ hg => exactAt_reout hU hg

/-- **`CompleteAtDTBR` by re-chosen trees.** -/
theorem CompleteAtDTBR.reout (hU : ∀ g fn, coreProgram.find? g = some fn → outOnly (U g) fn = true)
    {Lin : Layout} {Out : List E → Layout → Prop} (h : CompleteAtDTBR fs cert k f Lin args Out T B)
    (hT : ∀ rd t rets, LowDef k rd → MemL rd Lin → t.name = f → t.Valid coreProgram rd args rets → T rd t →
      T' rd (t.reout U ν)) :
    CompleteAtDTBR fs cert k f Lin args Out T' B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    (hr rd hl hm).reout hU hl.free_eq fun t hn hv hTt => hT rd t rets hl (Main.memL_append.mp hm).2 hn hv hTt⟩

/-- **`CompleteAtFBT` by re-chosen trees.** -/
theorem CompleteAtFBT.reout (hU : ∀ g fn, coreProgram.find? g = some fn → outOnly (U g) fn = true)
    {Lin : ℕ → Layout} {Out : ℕ → List E → Layout → Prop} (h : CompleteAtFBT fs cert k f Lin args Out T B)
    (hT : ∀ fp rd t rets, LowDef k rd → MemL rd (Lin fp) → t.name = f → t.Valid coreProgram rd args rets →
      T rd t → T' rd (t.reout U ν)) :
    CompleteAtFBT fs cert k f Lin args Out T' B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    (hr rd hl hm).reout hU hl.free_eq fun t hn hv hTt => hT fp rd t rets hl (Main.memL_append.mp hm).2 hn hv hTt⟩

end Lift

/-! ## The Spec's words of chains -/

/-- **The words a chain's permutations write from the state `S`**: each one's challenge cell and second cell, with
its output's words. -/
def chainSpecWords (σ : Val) : KeccakState → List PermSpec → List (V × E)
  | _, [] => []
  | S, p :: ps =>
      (p.c, challengeOf (p.out σ S)) :: (p.d, powCell (p.out σ S)) :: chainSpecWords σ (p.out σ S) ps

/-- The words of the chains `cs` from chain `k` on, chain `k + i` from the state `S (k + i)`. -/
def specWordsFrom (σ : Val) (S : ℕ → KeccakState) : ℕ → List (List PermSpec) → List (V × E)
  | _, [] => []
  | k, c :: cs => chainSpecWords σ (S k) c ++ specWordsFrom σ S (k + 1) cs

/-- **The words a node's chains write**, chain `k` from the state `S k`. -/
def specWords (σ : Val) (S : ℕ → KeccakState) (cs : List (List PermSpec)) : List (V × E) :=
  specWordsFrom σ S 0 cs

/-- **The Spec's word of a chain's cell**: its word in `specWords`, `0` for any other value. -/
def specOut (σ : Val) (S : ℕ → KeccakState) (cs : List (List PermSpec)) (v : V) : E :=
  ((specWords σ S cs).lookup v).getD 0

/-- Distinct numbers. -/
def idxDistinct : List ℕ → Bool
  | [] => true
  | a :: l => !l.contains a && idxDistinct l

/-- **The kernel's check of chains against values `u` re-chosen**: no permutation's token, next token or message
in `u`, the challenge cells and second cells distinct, compared by index. -/
def dataOk (cs : List (List PermSpec)) (u : List V) : Bool :=
  (cs.flatten.all fun p => (p.tok :: p.t' :: p.msgs).all fun v => !(idxMask u).testBit v.idx) &&
    idxDistinct (cs.flatten.flatMap fun p => [p.c.idx, p.d.idx])

section Data

variable {σ σ' : Val} {S : ℕ → KeccakState} {cs : List (List PermSpec)} {u : List V}

theorem nodup_of_idxDistinct : ∀ {l : List ℕ}, idxDistinct l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
      simp only [idxDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact List.nodup_cons.mpr ⟨fun hm => by simp [hm] at h, nodup_of_idxDistinct h.2⟩

theorem lookup_of_mem : ∀ {l : List (V × E)}, (l.map Prod.fst).Nodup → ∀ {v : V} {w : E}, (v, w) ∈ l →
    l.lookup v = some w
  | [], _, _, _, h => (List.not_mem_nil h).elim
  | (k, b) :: l, hn, v, w, h => by
      rw [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.mp h with h0 | hl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
        simp [List.lookup]
      · have hv : (v == k) = false := by
          exact beq_eq_false_iff_ne.mpr fun he => hn.1 (List.mem_map.mpr ⟨(v, w), hl, he⟩)
        simp only [List.lookup, hv]
        exact lookup_of_mem hn.2 hl

theorem chainWords_fst : ∀ (S : KeccakState) (ps : List PermSpec),
    (chainSpecWords σ S ps).map Prod.fst = ps.flatMap fun p => [p.c, p.d]
  | _, [] => rfl
  | S, p :: ps => by
      rw [chainSpecWords, List.map_cons, List.map_cons, chainWords_fst _ ps, List.flatMap_cons]
      rfl

theorem specWordsFrom_fst : ∀ (k : ℕ) (cs : List (List PermSpec)),
    (specWordsFrom σ S k cs).map Prod.fst = cs.flatten.flatMap fun p => [p.c, p.d]
  | _, [] => rfl
  | k, c :: cs => by
      rw [specWordsFrom, List.map_append, chainWords_fst, specWordsFrom_fst (k + 1) cs, List.flatten_cons,
        List.flatMap_append]

theorem chainWords_sub : ∀ (j : ℕ) (cs : List (List PermSpec)) (k : ℕ) (hk : k < cs.length),
    ∀ q ∈ chainSpecWords σ (S (j + k)) cs[k], q ∈ specWordsFrom σ S j cs
  | _, [], _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | j, c :: cs, 0, _, q, hq => by
      rw [specWordsFrom]; exact List.mem_append_left _ hq
  | j, c :: cs, k + 1, hk, q, hq => by
      rw [specWordsFrom]
      refine List.mem_append_right _ (chainWords_sub (j + 1) cs k (by simpa using hk) q ?_)
      rw [show j + 1 + k = j + (k + 1) by omega]
      exact hq

/-- A permutation's output reads only its messages. -/
theorem PermSpec.out_congr {p : PermSpec} (h : ∀ v ∈ p.msgs, σ' v = σ v) (S : KeccakState) :
    p.out σ' S = p.out σ S := by
  have : p.pend σ' = p.pend σ := List.map_congr_left fun q hq => by
    rw [h q.1 (List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, hq, List.mem_cons_self⟩))]
  simp only [PermSpec.out, this]

theorem chainData_of : ∀ (S : KeccakState) (ps : List PermSpec), (∀ p ∈ ps, ∀ v ∈ p.msgs, σ' v = σ v) →
    (∀ q ∈ chainSpecWords σ S ps, σ' q.1 = q.2) → ChainData σ' S ps
  | _, [], _, _ => by rw [ChainData]; trivial
  | S, p :: ps, hm, hq => by
      have ho := PermSpec.out_congr (hm p List.mem_cons_self) S
      rw [chainSpecWords] at hq
      rw [ChainData, ho]
      exact ⟨hq _ List.mem_cons_self, hq _ (List.mem_cons_of_mem _ List.mem_cons_self),
        chainData_of _ ps (fun p' hp' => hm p' (List.mem_cons_of_mem _ hp')) fun q hq' =>
          hq q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq'))⟩

theorem keep_of_dataOk (hok : dataOk cs u = true) {p : PermSpec} (hp : p ∈ cs.flatten) {v : V}
    (hv : v ∈ p.tok :: p.t' :: p.msgs) : v ∉ u := fun hu => by
  simp only [dataOk, Bool.and_eq_true, List.all_eq_true] at hok
  have := hok.1 p hp v hv
  rw [testBit_idxMask hu] at this
  exact Bool.noConfusion this

/-- **The chains write their sponges' words** under a valuation taking the Spec's words at `u` and agreeing with
`σ` elsewhere, where the cells outside `u` already hold theirs. -/
theorem chainsData_of_spec (hok : dataOk cs u = true) (hout : ∀ v, v ∉ u → σ' v = σ v)
    (hin : ∀ v ∈ u, σ' v = specOut σ S cs v) (hpin : ∀ q ∈ specWords σ S cs, q.1 ∉ u → σ q.1 = q.2) :
    ChainsData σ' S cs := by
  intro k hk
  have hnd : ((specWords σ S cs).map Prod.fst).Nodup := by
    rw [specWords, specWordsFrom_fst]
    simp only [dataOk, Bool.and_eq_true] at hok
    refine List.Nodup.of_map V.idx ?_
    simpa only [List.map_flatMap, List.map_cons, List.map_nil] using nodup_of_idxDistinct hok.2
  refine chainData_of _ _ (fun p hp v hv => hout v (keep_of_dataOk hok (List.mem_flatten.mpr ⟨_, List.getElem_mem hk,
    hp⟩) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)))) fun q hq => ?_
  have hq' : q ∈ specWords σ S cs := chainWords_sub 0 cs k hk q (by rw [Nat.zero_add]; exact hq)
  by_cases hu : q.1 ∈ u
  · rw [hin _ hu, specOut, lookup_of_mem hnd (show (q.1, q.2) ∈ specWords σ S cs from hq')]
    rfl
  · rw [hout _ hu]
    exact hpin q hq' hu

/-- **`chainsData_of_spec` on a re-chosen valuation.** -/
theorem chainsData_reoutVal {f : FnId} (hok : dataOk cs (U f) = true)
    (hν : ∀ v ∈ U f, ν f σ v = specOut σ S cs v) (hpin : ∀ q ∈ specWords σ S cs, q.1 ∉ U f → σ q.1 = q.2) :
    ChainsData (reoutVal U ν f σ) S cs :=
  chainsData_of_spec hok (fun _ hv => reoutVal_eq hv) (fun v hv => (ite_eq_left hv).trans (hν v hv)) hpin

theorem chainTok_congr {rd : Reader} (h : ∀ p, ∀ v ∈ p.tok :: p.t' :: p.msgs, p ∈ cs.flatten → σ' v = σ v) :
    ∀ (S : KeccakState) (ps : List PermSpec), (∀ p ∈ ps, p ∈ cs.flatten) → ChainTok rd σ S ps →
      ChainTok rd σ' S ps
  | _, [], _, _ => by rw [ChainTok]; trivial
  | S, p :: ps, hps, ht => by
      rw [ChainTok] at ht ⊢
      have hp := hps p List.mem_cons_self
      have ho := PermSpec.out_congr (fun v hv => h p v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)) hp) S
      rw [ho, h p p.t' (List.mem_cons_of_mem _ List.mem_cons_self) hp]
      exact ⟨ht.1, chainTok_congr h _ ps (fun p' hp' => hps p' (List.mem_cons_of_mem _ hp')) ht.2⟩

/-- **The chains' tokens are kept.** -/
theorem chainsTok_reoutVal {rd : Reader} {f : FnId} (hok : dataOk cs (U f) = true) (h : ChainsTok rd σ S cs) :
    ChainsTok rd (reoutVal U ν f σ) S cs := by
  have hag : ∀ p, ∀ v ∈ p.tok :: p.t' :: p.msgs, p ∈ cs.flatten → reoutVal U ν f σ v = σ v :=
    fun p v hv hp => reoutVal_eq (keep_of_dataOk hok hp hv)
  intro k hk
  have hsub : ∀ p ∈ cs[k], p ∈ cs.flatten := fun p hp => List.mem_flatten.mpr ⟨_, List.getElem_mem hk, hp⟩
  refine ⟨fun p hp => ?_, chainTok_congr hag _ _ hsub (h k hk).2⟩
  rw [hag p p.tok List.mem_cons_self (hsub p (List.mem_of_mem_head? hp))]
  exact (h k hk).1 p hp

end Data

end
end LeanVM.Guest.B1
