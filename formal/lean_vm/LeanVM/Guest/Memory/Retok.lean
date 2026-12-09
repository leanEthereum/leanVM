/-
  LeanVM.Guest.Memory.Retok

  Re-choosing the token values of a call tree: each token value of each instance gets the word of
  its creator, the `KECCAK` atom whose `more` output it is, followed through copies, calls, returns
  and the heap cells token loads store and read.
-/

module

public import LeanVM.Guest.Memory.Retemp
public import LeanVM.Guest.Memory.HintsIn
public import LeanVM.Guest.Exact.Every
public import LeanVM.Guest.Pops
public import LeanVM.Guest.Bridge.PairEvery

/-!
# Re-choosing token values

`tk f v`: the value `v` of `f` holds a token. A pass over the tree in event order (calls entered at
their event) gives every token value of every instance a creator (`Tree.flow`): a `more` output the
rank of its `KECCAK` atom among all `KECCAK` atoms before it, a copy its source's, a parameter its
argument's, a call's return its callee's returned value's, and a token load either stores its
token's creator at its address (its value defined before on the path) or reads the creator stored
there. `CTree` is the tree with each instance's creators; `Tree.retok P tk W t` replaces every
token value by `W` of its creator, and `retokRd` the words at the heap's token cells.

The heap is the one part the pass cannot order by itself: `Tree.TokHeapOk` asks that each token
load that reads finds a stored creator, that two stores at one address agree, and that no other
read of the memory meets a token cell.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

/-! ## Trees with creators -/

/-- A call tree each of whose instances carries a creator for each value. -/
inductive CTree where
  | node (f : FnId) (σ : Val) (ci : V → ℕ) (bufs : List ℕ) (kids : List CTree)
  | phantom (f : FnId) (σ : Val) (ci : V → ℕ)

variable (P : Core.Program) (tk : FnId → V → Bool) (W : ℕ → E)

/-- **A valuation with its token values re-chosen**: `W` of their creators. -/
def tokVal (f : FnId) (σ : Val) (ci : V → ℕ) : Val := fun v => if tk f v = true then W (ci v) else σ v

mutual
/-- The tree of a tree with creators, its token values re-chosen. -/
def CTree.toTree : CTree → Tree
  | .node f σ ci bufs kids => .node f (tokVal tk W f σ ci) bufs (CTree.toTrees kids)
  | .phantom f σ ci => .phantom f (tokVal tk W f σ ci)

/-- `CTree.toTree` of each. -/
def CTree.toTrees : List CTree → List Tree
  | [] => []
  | k :: ks => k.toTree :: CTree.toTrees ks
end

/-! ## The pass -/

/-- What the pass gives of a subtree: the tree with creators, the `KECCAK` atoms before its end, the
heap's token cells' creators after it, its returned values' creators, and whether its heap accesses
agree. -/
structure ROut where
  t : CTree
  n : ℕ
  H : K → Option ℕ
  rc : List ℕ
  ok : Prop

/-- A subtree's pass, from its parameters' creators, the `KECCAK` atoms before it and the heap. -/
abbrev Flow := List ℕ → ℕ → (K → Option ℕ) → ROut

/-- The pass within a node: its values' creators so far, the `KECCAK` atoms before, the heap, the
agreement so far, and the passes of its callees not yet entered. -/
structure RSt where
  m : V → Option ℕ
  n : ℕ
  H : K → Option ℕ
  ok : Prop
  ks : List Flow

/-- A value's creator, `0` if it has none. -/
def crOf (m : V → Option ℕ) (v : V) : ℕ := (m v).getD 0

/-- `m` with `v` created by `c`. -/
def setV (m : V → Option ℕ) (v : V) (c : ℕ) : V → Option ℕ := fun w => if w = v then some c else m w

/-- `m` with `vs` created by `cs`, in order, `0` past the end of `cs`. -/
def setVs : (V → Option ℕ) → List V → List ℕ → V → Option ℕ
  | m, [], _ => m
  | m, v :: vs, cs => setVs (setV m v (cs.headD 0)) vs cs.tail

open Classical in
/-- The heap `H` with the cell `A` created by `c`. -/
noncomputable def setK (H : K → Option ℕ) (A : K) (c : ℕ) : K → Option ℕ := fun B => if B = A then some c else H B

/-- The address a load reads. -/
def ldAddr (σ : Val) (p : V) (off : ℕ) : K := (σ p).limb 0 * addressOfIndex off

/-- An atom's step: a `KECCAK` counts, its `more` output created by its rank; a copy of a token
created by its source's creator; a token load stores its value's creator if it has one, else
reads the creator stored at its address. -/
noncomputable def atomStep (f : FnId) (σ : Val) (s : RSt) : Atom → RSt
  | .keccak _ _ outs _ fl =>
      { s with n := s.n + 1,
               m := if fl.more = true ∧ tk f (outs.getD 2 default) = true then setV s.m (outs.getD 2 default) s.n
                 else s.m }
  | .copy d x => if tk f d = true then { s with m := setV s.m d (crOf s.m x) } else s
  | .load d p off =>
      if tk f d = true then
        match s.m d with
        | some c => { s with H := setK s.H (ldAddr σ p off) c,
                             ok := s.ok ∧ (s.H (ldAddr σ p off) = none ∨ s.H (ldAddr σ p off) = some c) }
        | none => { s with m := setV s.m d ((s.H (ldAddr σ p off)).getD 0),
                           ok := s.ok ∧ (s.H (ldAddr σ p off)).isSome = true }
      else s
  | _ => s

/-- An event's step and the callee it enters: a call runs the next callee's pass on its arguments'
creators, its returns created by the callee's. -/
noncomputable def evStep (f : FnId) (σ : Val) (s : RSt) : Ev → RSt × List CTree
  | .atom a => (atomStep tk f σ s a, [])
  | .inK _ => (s, [])
  | .call _ args rets => match s.ks with
      | k :: ks =>
          let o := k (args.map (crOf s.m)) s.n s.H
          (⟨setVs s.m rets o.rc, o.n, o.H, s.ok ∧ o.ok, ks⟩, [o.t])
      | [] => ({ s with m := setVs s.m rets [] }, [])
  | .skip _ args => match s.ks with
      | k :: ks =>
          let o := k (args.map (crOf s.m)) s.n s.H
          (⟨s.m, o.n, o.H, s.ok ∧ o.ok, ks⟩, [o.t])
      | [] => (s, [])

/-- The pass over a node's events: the state after them and the callees entered. -/
noncomputable def evsRun (f : FnId) (σ : Val) : RSt → List Ev → RSt × List CTree
  | s, [] => (s, [])
  | s, e :: es => ((evsRun f σ (evStep tk f σ s e).1 es).1, (evStep tk f σ s e).2 ++ (evsRun f σ
      (evStep tk f σ s e).1 es).2)

/-- The parameters' creators of an instance of `f`, from its arguments'. -/
def paramCr (f : FnId) (pc : List ℕ) : V → Option ℕ :=
  fun v => ((((P.find? f).map Fn.params).getD []).zip pc).lookup v

/-- The values an instance of `f` returns along its path. -/
noncomputable def retsOf (f : FnId) (σ : Val) : List V :=
  match P.find? f with
  | some fn => match walk σ fn.body with
    | .ret _ vs => vs
    | _ => []
  | none => []

/-- A node's pass, its callees' passes `kfs`: callees its path does not enter (none, on a valid tree)
run from where it ends. -/
noncomputable def nodeFlow (f : FnId) (σ : Val) (bufs : List ℕ) (kfs : List Flow) : Flow := fun pc n H =>
  let r := evsRun tk f σ ⟨paramCr P f pc, n, H, True, kfs⟩ ((Tree.node f σ bufs []).events P)
  ⟨.node f σ (crOf r.1.m) bufs (r.2 ++ r.1.ks.map fun k => (k [] r.1.n r.1.H).t), r.1.n, r.1.H,
    (retsOf P f σ).map (crOf r.1.m), r.1.ok⟩

/-- A phantom's pass: its parameters' creators. -/
def phantomFlow (f : FnId) (σ : Val) : Flow := fun pc n H =>
  ⟨.phantom f σ (crOf (paramCr P f pc)), n, H, [], True⟩

mutual
/-- **The pass over a tree.** -/
noncomputable def Tree.flow : Tree → Flow
  | .node f σ bufs kids => nodeFlow P tk f σ bufs (Tree.flowKids kids)
  | .phantom f σ => phantomFlow P f σ

/-- `Tree.flow` of each. -/
noncomputable def Tree.flowKids : List Tree → List Flow
  | [] => []
  | k :: ks => k.flow :: Tree.flowKids ks
end

/-- The pass over a root: no parameters, no `KECCAK` before, an empty heap. -/
noncomputable def Tree.retokOut (t : Tree) : ROut := t.flow P tk [] 0 fun _ => none

/-- **The re-tokened tree**: every token value `W` of its creator. -/
noncomputable def Tree.retok (t : Tree) : Tree := (t.retokOut P tk).t.toTree tk W

/-- **The re-tokened reader**: the heap's token cells hold `W` of their creators. -/
def retokRd (H : K → Option ℕ) (rd : Reader) : Reader :=
  { rd with read := fun A => match H A with
    | some c => some (W c)
    | none => rd.read A }

/-! ## The heap's token cells -/

/-- The heap words a destination names. -/
def _root_.LeanVM.Guest.Core.Dest.heapAddrs (σ : Val) : Dest → List K
  | .heap p off len => (List.range len).map fun k => (σ p).limb 0 * addressOfIndex (off + k)
  | .stack _ => []

/-- The memory words a hint reads or writes: its destination's, and a `log2Ceil`'s bits'. -/
def _root_.LeanVM.Guest.Core.Hint.heapAddrs (σ : Val) : Hint → List K
  | .witness _ d | .bits _ _ _ d | .bitsExp _ _ d | .digitsExp _ _ _ _ _ _ d | .windowsExp _ _ _ _ d => d.heapAddrs σ
  | .log2Ceil b _ _ _ => b.heapAddrs σ
  | _ => []

/-- The memory words an event reads but as a token load or a temporary: its equations, a hint's words; a range
check's and a touch's words are their temporaries'. -/
def Ev.plainAddrs (tk : V → Bool) (σ : Val) : Ev → List K
  | .atom (.load d p off) => if tk d = true then [] else [ldAddr σ p off]
  | .atom (.hint h) => h.heapAddrs σ
  | .atom (.rangeCheck ..) => []
  | .atom (.touch ..) => []
  | .atom a => (atomEqns σ a).map Prod.fst
  | _ => []

mutual
/-- **The memory words a tree reads but as token loads.** -/
noncomputable def Tree.plainAddrs : Tree → List K
  | t@(.node f σ _ kids) => (t.events P).flatMap (Ev.plainAddrs (tk f) σ) ++ Tree.plainAddrsKids kids
  | .phantom .. => []

/-- `Tree.plainAddrs` of each. -/
noncomputable def Tree.plainAddrsKids : List Tree → List K
  | [] => []
  | k :: ks => k.plainAddrs ++ Tree.plainAddrsKids ks
end

/-- **The heap's token cells agree**: on the pass over `t`, a token load that reads finds a creator
stored at its address, one that stores finds none or its own, and no other read of the memory
(an equation of an atom other than a token load, a hint's words) meets a token cell. -/
def Tree.TokHeapOk (t : Tree) : Prop :=
  (t.retokOut P tk).ok ∧ ∀ A ∈ t.plainAddrs P tk, (t.retokOut P tk).H A = none


/-! ## The pass's shape -/

mutual
private theorem rec_mem_go {Q : Tree → Prop}
    (hn : ∀ f σ bufs kids, (∀ k ∈ kids, Q k) → Q (.node f σ bufs kids)) (hp : ∀ f σ, Q (.phantom f σ)) :
    ∀ t, Q t
  | .node f σ bufs kids => hn f σ bufs kids (rec_mem_goL hn hp kids)
  | .phantom f σ => hp f σ

private theorem rec_mem_goL {Q : Tree → Prop}
    (hn : ∀ f σ bufs kids, (∀ k ∈ kids, Q k) → Q (.node f σ bufs kids)) (hp : ∀ f σ, Q (.phantom f σ)) :
    ∀ ks : List Tree, ∀ k ∈ ks, Q k
  | [], _, h => (List.not_mem_nil h).elim
  | k :: ks, k', h => match List.mem_cons.mp h with
      | .inl e => e ▸ rec_mem_go hn hp k
      | .inr h => rec_mem_goL hn hp ks k' h
end

/-- Induction on trees, a node's callees all done. -/
theorem Tree.rec_mem {Q : Tree → Prop}
    (hn : ∀ f σ bufs kids, (∀ k ∈ kids, Q k) → Q (.node f σ bufs kids)) (hp : ∀ f σ, Q (.phantom f σ)) :
    ∀ t, Q t :=
  rec_mem_go hn hp

variable {P tk W}

theorem flow_node {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} :
    (Tree.node f σ bufs kids).flow P tk = nodeFlow P tk f σ bufs (Tree.flowKids P tk kids) := by
  rw [Tree.flow]

theorem flow_phantom {f : FnId} {σ : Val} : (Tree.phantom f σ).flow P tk = phantomFlow P f σ := by
  rw [Tree.flow]

theorem flowKids_nil : Tree.flowKids P tk [] = [] := by rw [Tree.flowKids]

theorem flowKids_cons {k : Tree} {ks : List Tree} :
    Tree.flowKids P tk (k :: ks) = k.flow P tk :: Tree.flowKids P tk ks := by rw [Tree.flowKids]

theorem toTrees_eq : ∀ cs : List CTree, CTree.toTrees tk W cs = cs.map (CTree.toTree tk W)
  | [] => by rw [CTree.toTrees]; rfl
  | c :: cs => by rw [CTree.toTrees, toTrees_eq cs, List.map_cons]

theorem toTree_node {f : FnId} {σ : Val} {ci : V → ℕ} {bufs : List ℕ} {kids : List CTree} :
    (CTree.node f σ ci bufs kids).toTree tk W = .node f (tokVal tk W f σ ci) bufs (kids.map (CTree.toTree tk W)) := by
  rw [CTree.toTree, toTrees_eq]

theorem toTree_phantom {f : FnId} {σ : Val} {ci : V → ℕ} :
    (CTree.phantom f σ ci).toTree tk W = .phantom f (tokVal tk W f σ ci) := by
  rw [CTree.toTree]

/-- The tree of an instance's pass. -/
theorem flow_node_t {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {pc : List ℕ} {n : ℕ}
    {H : K → Option ℕ} :
    ((Tree.node f σ bufs kids).flow P tk pc n H).t =
      let r := evsRun tk f σ ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩
        ((Tree.node f σ bufs []).events P)
      .node f σ (crOf r.1.m) bufs (r.2 ++ r.1.ks.map fun k => (k [] r.1.n r.1.H).t) := by
  rw [flow_node]; rfl

/-- A callee's tree with creators is its pass's, from some inputs. -/
def Tree.Flows (P : Core.Program) (tk : FnId → V → Bool) (k : Tree) (c : CTree) : Prop :=
  ∃ pc n H, c = (k.flow P tk pc n H).t

theorem atomStep_ks {f : FnId} {σ : Val} {s : RSt} : ∀ a : Atom, (atomStep tk f σ s a).ks = s.ks := by
  intro a
  cases a with
  | keccak => rfl
  | copy d x => simp only [atomStep]; split <;> rfl
  | load d p off => simp only [atomStep]; split
                    · split <;> rfl
                    · rfl
  | _ => rfl

theorem evsRun_flows {f : FnId} {σ : Val} : ∀ (es : List Ev) (s : RSt) (ks : List Tree),
    s.ks = Tree.flowKids P tk ks → ∃ ks1 ks2, ks = ks1 ++ ks2 ∧
      (evsRun tk f σ s es).1.ks = Tree.flowKids P tk ks2 ∧ List.Forall₂ (Tree.Flows P tk) ks1 (evsRun tk f σ s es).2
  | [], s, ks, h => ⟨[], ks, rfl, by rw [evsRun]; exact h, by rw [evsRun]; exact .nil⟩
  | e :: es, s, ks, h => by
      have step : ∃ ks1 ks2, ks = ks1 ++ ks2 ∧ (evStep tk f σ s e).1.ks = Tree.flowKids P tk ks2 ∧
          List.Forall₂ (Tree.Flows P tk) ks1 (evStep tk f σ s e).2 := by
        cases e with
        | atom a => exact ⟨[], ks, rfl, by simp only [evStep]; rw [atomStep_ks]; exact h, .nil⟩
        | inK _ => exact ⟨[], ks, rfl, h, .nil⟩
        | call g args rets =>
            cases ks with
            | nil => rw [flowKids_nil] at h; exact ⟨[], [], rfl, by simp only [evStep, h]; rfl,
                by simp only [evStep, h]; exact .nil⟩
            | cons k ks =>
                rw [flowKids_cons] at h
                exact ⟨[k], ks, rfl, by simp only [evStep, h],
                  by simp only [evStep, h]; exact .cons ⟨_, _, _, rfl⟩ .nil⟩
        | skip g args =>
            cases ks with
            | nil => rw [flowKids_nil] at h; exact ⟨[], [], rfl, by simp only [evStep, h]; rfl,
                by simp only [evStep, h]; exact .nil⟩
            | cons k ks =>
                rw [flowKids_cons] at h
                exact ⟨[k], ks, rfl, by simp only [evStep, h],
                  by simp only [evStep, h]; exact .cons ⟨_, _, _, rfl⟩ .nil⟩
      obtain ⟨a1, a2, ha, hk, hf⟩ := step
      obtain ⟨b1, b2, hb, hk', hf'⟩ := evsRun_flows es _ a2 hk
      refine ⟨a1 ++ b1, b2, by rw [ha, hb, List.append_assoc], by rw [evsRun]; exact hk', ?_⟩
      rw [evsRun]
      have h2 := List.rel_append hf hf'
      beta_reduce at h2
      exact h2

theorem flowKids_map_flows (pc : List ℕ) (n : ℕ) (H : K → Option ℕ) : ∀ ks : List Tree,
    List.Forall₂ (Tree.Flows P tk) ks ((Tree.flowKids P tk ks).map fun k => (k pc n H).t)
  | [] => by rw [flowKids_nil]; exact .nil
  | k :: ks => by rw [flowKids_cons, List.map_cons]; exact .cons ⟨_, _, _, rfl⟩ (flowKids_map_flows pc n H ks)

/-- **A node's callees with creators are their passes'**, one for each. -/
theorem flows_kids {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {pc : List ℕ} {n : ℕ}
    {H : K → Option ℕ} : ∃ ci kids', ((Tree.node f σ bufs kids).flow P tk pc n H).t = .node f σ ci bufs kids' ∧
      List.Forall₂ (Tree.Flows P tk) kids kids' := by
  rw [flow_node_t]
  obtain ⟨k1, k2, hk, hks, hf⟩ := evsRun_flows (f := f) (σ := σ) ((Tree.node f σ bufs []).events P)
    ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩ kids rfl
  refine ⟨_, _, rfl, ?_⟩
  have h2 := List.rel_append hf (flowKids_map_flows (P := P) (tk := tk) [] (evsRun tk f σ
    ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩ ((Tree.node f σ bufs []).events P)).1.n (evsRun tk f σ
    ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩ ((Tree.node f σ bufs []).events P)).1.H k2)
  beta_reduce at h2
  rw [← hk] at h2
  rw [hks]
  exact h2

theorem flow_phantom_t {f : FnId} {σ : Val} {pc : List ℕ} {n : ℕ} {H : K → Option ℕ} :
    ((Tree.phantom f σ).flow P tk pc n H).t = .phantom f σ (crOf (paramCr P f pc)) := by
  rw [flow_phantom]; rfl

/-! ## What the pass keeps -/

theorem name_flow (pc : List ℕ) (n : ℕ) (H : K → Option ℕ) :
    ∀ t : Tree, ((t.flow P tk pc n H).t.toTree tk W).name = t.name
  | .node f σ bufs kids => by
      obtain ⟨ci, kids', h, -⟩ := flows_kids (P := P) (tk := tk) (f := f) (σ := σ) (bufs := bufs) (kids := kids)
        (pc := pc) (n := n) (H := H)
      rw [h, toTree_node]; rfl
  | .phantom f σ => by rw [flow_phantom_t, toTree_phantom]; rfl

section Size

variable (fs : FnId → ℕ) (lp : FnId → Bool)

/-- **The pass keeps every subtree's words and block.** -/
theorem sz_flow : ∀ (t : Tree) (pc : List ℕ) (n : ℕ) (H : K → Option ℕ),
    ((t.flow P tk pc n H).t.toTree tk W).sz fs lp = t.sz fs lp := by
  refine Tree.rec_mem (fun f σ bufs kids ih pc n H => ?_) (fun f σ pc n H => ?_)
  · obtain ⟨ci, kids', h, hf⟩ := flows_kids (P := P) (tk := tk) (f := f) (σ := σ) (bufs := bufs) (kids := kids)
      (pc := pc) (n := n) (H := H)
    have hm : (kids'.map (CTree.toTree tk W)).map (Tree.sz fs lp) = kids.map (Tree.sz fs lp) := by
      rw [List.map_map]
      clear h
      induction hf with
      | nil => rfl
      | cons hk _ ihl =>
          obtain ⟨pc', n', H', rfl⟩ := hk
          rw [List.map_cons, List.map_cons, Function.comp_apply,
            ih _ List.mem_cons_self pc' n' H', ihl fun k hk => ih k (List.mem_cons_of_mem _ hk)]
    rw [h, toTree_node]
    simp only [Tree.sz]
    rw [total_node, total_node, block_node, block_node, ← sum_map_sz (lp := lp), ← sum_map_sz (lp := lp) kids, hm]
  · rw [flow_phantom_t, toTree_phantom]
    simp only [Tree.sz]
    rw [Tree.total, Tree.total, block_phantom, block_phantom]

theorem total_flow (t : Tree) (pc : List ℕ) (n : ℕ) (H : K → Option ℕ) :
    ((t.flow P tk pc n H).t.toTree tk W).total fs = t.total fs :=
  congrArg Prod.fst (sz_flow fs (fun _ => false) t pc n H)

theorem block_flow (t : Tree) (pc : List ℕ) (n : ℕ) (H : K → Option ℕ) :
    ((t.flow P tk pc n H).t.toTree tk W).block fs lp = t.block fs lp :=
  congrArg Prod.snd (sz_flow fs lp t pc n H)

/-- The callees' sizes are kept. -/
theorem map_sz_flows {kids : List Tree} {kids' : List CTree} (hf : List.Forall₂ (Tree.Flows P tk) kids kids') :
    (kids'.map (CTree.toTree tk W)).map (Tree.sz fs lp) = kids.map (Tree.sz fs lp) := by
  induction hf with
  | nil => rfl
  | cons hk _ ih =>
      obtain ⟨pc, n, H, rfl⟩ := hk
      rw [List.map_cons, List.map_cons, List.map_cons, sz_flow, ih]

end Size

theorem name_retok (t : Tree) : (t.retok P tk W).name = t.name := name_flow _ _ _ t

theorem total_retok (fs : FnId → ℕ) (t : Tree) : (t.retok P tk W).total fs = t.total fs := total_flow fs t _ _ _

theorem block_retok (fs : FnId → ℕ) (lp : FnId → Bool) (t : Tree) :
    (t.retok P tk W).block fs lp = t.block fs lp := block_flow fs lp t _ _ _


/-! ## Typed paths -/

variable (P tk)

mutual
/-- The values a statement branches on. -/
def Stmt.conds : Stmt → List V
  | .ite c z n => c :: (Stmt.condsList z ++ Stmt.condsList n)
  | .match_ x arms => x :: Stmt.condsArms arms
  | .callIf c _ _ => [c]
  | .dispatch x _ _ _ => [x]
  | _ => []

/-- `Stmt.conds` of a block. -/
def Stmt.condsList : List Stmt → List V
  | [] => []
  | s :: ss => Stmt.conds s ++ Stmt.condsList ss

/-- `Stmt.conds` of arms. -/
def Stmt.condsArms : List (List Stmt) → List V
  | [] => []
  | a :: as => Stmt.condsList a ++ Stmt.condsArms as
end

section Conds

variable {σ σ' : Val}

mutual
theorem walk1_congr_conds : ∀ (s : Stmt), (∀ v ∈ Stmt.conds s, σ' v = σ v) → walk1 σ' s = walk1 σ s
  | .atom _, _ => rfl
  | .ite c z n, h => by
      simp only [Stmt.conds, List.mem_cons, List.mem_append] at h
      rw [walk1, walk1, h c (Or.inl rfl), walk_congr_conds z fun v hv => h v (Or.inr (Or.inl hv)),
        walk_congr_conds n fun v hv => h v (Or.inr (Or.inr hv))]
  | .match_ x arms, h => by
      simp only [Stmt.conds, List.mem_cons] at h
      rw [walk1, walk1]
      exact walkArms_congr_conds x (h x (Or.inl rfl)) arms 0 fun v hv => h v (Or.inr hv)
  | .call .., _ => rfl
  | .callIf c f args, h => by
      rw [walk1, walk1, h c (by simp [Stmt.conds])]
  | .dispatch x fs args rets, h => by
      rw [walk1, walk1]
      exact pick_congr (h x (by simp [Stmt.conds])) fs 0
  | .ret _, _ => rfl

/-- **A path depends only on the values the block branches on.** -/
theorem walk_congr_conds : ∀ (ss : List Stmt), (∀ v ∈ Stmt.condsList ss, σ' v = σ v) →
    walk σ' ss = walk σ ss
  | [], _ => rfl
  | s :: ss, h => by
      simp only [Stmt.condsList, List.mem_append] at h
      rw [walk, walk, walk1_congr_conds s fun v hv => h v (Or.inl hv),
        walk_congr_conds ss fun v hv => h v (Or.inr hv)]

theorem walkArms_congr_conds (x : V) (hx : σ' x = σ x) : ∀ (arms : List (List Stmt)) (j : ℕ),
    (∀ v ∈ Stmt.condsArms arms, σ' v = σ v) → walkArms σ' x j arms = walkArms σ x j arms
  | [], _, _ => rfl
  | a :: as, j, h => by
      simp only [Stmt.condsArms, List.mem_append] at h
      unfold walkArms
      rw [hx, walk_congr_conds a fun v hv => h v (Or.inl hv),
        walkArms_congr_conds x hx as (j + 1) fun v hv => h v (Or.inr hv)]
end

end Conds

/-- The token values an event defines, those `D` defined before it: a `more` output, a copy of a token, a token
load of a value not defined (a read), a call's token returns. -/
def evDefs (tk : V → Bool) (D : List V) : Ev → List V
  | .atom (.keccak _ _ outs _ fl) =>
      if fl.more = true ∧ tk (outs.getD 2 default) = true then [outs.getD 2 default] else []
  | .atom (.copy d _) => if tk d = true then [d] else []
  | .atom (.load d _ _) => if tk d = true ∧ d ∉ D then [d] else []
  | .call _ _ rets => rets.filter tk
  | _ => []

/-- **An atom typed by its token values**, those `D` defined before it: a `more` output a token not defined
before, a linked token a token, every other token a `KECCAK` names defined before, a copy keeping the kind and of a
defined token to one not defined, a load's pointer no token, any other atom naming no token. -/
def AtomTyped (tk : V → Bool) (D : List V) : Atom → Prop
  | .keccak msgs tok outs _ fl => (fl.more = true → tk (outs.getD 2 default) = true) ∧
      (fl.linked = true → tk tok = true) ∧
      (∀ v ∈ msgs ++ tok :: outs, tk v = true → v ∈ D ∨ (fl.more = true ∧ v = outs.getD 2 default)) ∧
      (fl.more = true ∧ tk (outs.getD 2 default) = true → outs.getD 2 default ∉ D)
  | .copy d x => tk d = tk x ∧ (tk d = true → x ∈ D ∧ d ∉ D)
  | .load _ p _ => tk p = false
  | a => ∀ v ∈ atomUses a ++ atomTmps a, tk v = false

/-- A call's arguments of its callee's parameters' kinds. -/
def CallKinds (f g : FnId) (args : List V) : Prop :=
  ∃ fn, P.find? g = some fn ∧ fn.params.map (tk g) = args.map (tk f)

variable (tr : FnId → ℕ → Bool)

/-- **An event typed by its token values**, those `D` defined before it; a call's arguments of its callee's kinds,
its tokens defined, its returns of the callee's return kinds `tr`, its token returns distinct and not defined. -/
def EvTyped (f : FnId) (D : List V) : Ev → Prop
  | .atom a => AtomTyped (tk f) D a
  | .inK c => tk f c = false
  | .call g args rets => CallKinds P tk f g args ∧ (∀ v ∈ args, tk f v = true → v ∈ D) ∧
      rets.map (tk f) = (List.range rets.length).map (tr g) ∧ (∀ v ∈ rets, tk f v = true → v ∉ D) ∧
      (rets.filter (tk f)).Nodup
  | .skip g args => CallKinds P tk f g args ∧ ∀ v ∈ args, tk f v = true → v ∈ D

/-- **A typed path** of `f`, from the defined tokens `D`: each event typed, the returned values of the return kinds,
their tokens defined. -/
def PathTyped (f : FnId) : List V → List Ev → List V → Prop
  | D, [], vs => vs.map (tk f) = (List.range vs.length).map (tr f) ∧ ∀ v ∈ vs, tk f v = true → v ∈ D
  | D, e :: es, vs => EvTyped P tk tr f D e ∧ PathTyped f (D ++ evDefs (tk f) D e) es vs

/-- **A program typed by its token values** `tk` and return kinds `tr`: distinct parameters, no branch on a token,
and every path typed from its token parameters. -/
structure TokTyped : Prop where
  params : ∀ fn ∈ P, fn.params.Nodup
  conds : ∀ fn ∈ P, ∀ v ∈ Stmt.condsList fn.body, tk fn.id v = false
  path : ∀ fn ∈ P, ∀ σ es vs, walk σ fn.body = .ret es vs →
    PathTyped P tk tr fn.id (fn.params.filter (tk fn.id)) es vs


/-! ## The pass's invariants -/

variable {P tk tr}

section Inv

variable {f : FnId} {σ : Val}

theorem setV_apply {m : V → Option ℕ} {v w : V} {c : ℕ} : setV m v c w = if w = v then some c else m w := rfl

theorem setV_ne {m : V → Option ℕ} {v w : V} {c : ℕ} (h : w ≠ v) : setV m v c w = m w := by
  simp only [setV_apply, h, ↓reduceIte]

theorem setV_self {m : V → Option ℕ} {v : V} {c : ℕ} : setV m v c v = some c := by
  simp only [setV_apply, ↓reduceIte]

theorem setV_isSome {m : V → Option ℕ} {v w : V} {c : ℕ} :
    (setV m v c w).isSome = true ↔ w = v ∨ (m w).isSome = true := by
  by_cases h : w = v
  · subst h; simp only [setV_self, Option.isSome_some, true_or]
  · simp only [setV_ne h, h, false_or]

theorem setVs_of_not_mem {w : V} : ∀ {m : V → Option ℕ} {vs : List V} {cs : List ℕ}, w ∉ vs →
    setVs m vs cs w = m w
  | _, [], _, _ => by rw [setVs]
  | m, v :: vs, cs, h => by
      rw [setVs, setVs_of_not_mem fun h' => h (List.mem_cons_of_mem _ h'),
        setV_ne fun (e : w = v) => h (e ▸ List.mem_cons_self)]

theorem setVs_isSome {w : V} : ∀ {m : V → Option ℕ} {vs : List V} {cs : List ℕ},
    (setVs m vs cs w).isSome = true ↔ w ∈ vs ∨ (m w).isSome = true
  | _, [], _ => by rw [setVs]; simp
  | m, v :: vs, cs => by
      rw [setVs, setVs_isSome, setV_isSome, List.mem_cons]
      tauto

/-- The token values defined so far are those `D` names. -/
def DefsAs (tk : V → Bool) (m : V → Option ℕ) (D : List V) : Prop :=
  (∀ v ∈ D, tk v = true) ∧ ∀ v, tk v = true → ((m v).isSome = true ↔ v ∈ D)

/-- **A typed step keeps the creators of the values defined before.** -/
theorem step_agree {s : RSt} {D : List V} {e : Ev} (ht : EvTyped P tk tr f D e) (hD : DefsAs (tk f) s.m D) :
    ∀ v ∈ D, (evStep tk f σ s e).1.m v = s.m v := by
  intro v hv
  cases e with
  | atom a =>
      cases a with
      | keccak msgs tok outs imm fl =>
          simp only [evStep, atomStep]
          split
          · rename_i hc
            exact setV_ne fun (e : v = _) => (show (outs.getD 2 default) ∉ D from ht.2.2.2 hc) (e ▸ hv)
          · rfl
      | copy d x =>
          simp only [evStep, atomStep]
          split
          · rename_i hd
            exact setV_ne fun (e : v = d) => (ht.2 hd).2 (e ▸ hv)
          · rfl
      | load d p off =>
          simp only [evStep, atomStep]
          split
          · rename_i hd
            split
            · rfl
            · rename_i hn
              have : d ∉ D := fun h => by
                have := (hD.2 d hd).mpr h
                rw [hn] at this; exact Bool.false_ne_true this
              exact setV_ne fun (e : v = d) => this (e ▸ hv)
          · rfl
      | _ => rfl
  | inK _ => rfl
  | call g args rets =>
      have hr : v ∉ rets := fun h => ht.2.2.2.1 v h (hD.1 v hv) hv
      simp only [evStep]
      split
      · exact setVs_of_not_mem hr
      · exact setVs_of_not_mem hr
  | skip g args =>
      simp only [evStep]
      split <;> rfl

/-- **A step defines what the typing says it defines.** -/
theorem step_defsAs {s : RSt} {D : List V} {e : Ev} (ht : EvTyped P tk tr f D e) (hD : DefsAs (tk f) s.m D) :
    DefsAs (tk f) (evStep tk f σ s e).1.m (D ++ evDefs (tk f) D e) := by
  have hmono : ∀ {m' : V → Option ℕ} {ds : List V}, (∀ v ∈ ds, tk f v = true) →
      (∀ v, tk f v = true → ((m' v).isSome = true ↔ v ∈ ds ∨ (s.m v).isSome = true)) →
      DefsAs (tk f) m' (D ++ ds) := fun hds hm => by
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rcases List.mem_append.mp hv with h | h
      · exact hD.1 v h
      · exact hds v h
    · rw [hm v hv, hD.2 v hv, List.mem_append]; exact or_comm
  have hsame : ∀ {m' : V → Option ℕ}, m' = s.m → DefsAs (tk f) m' (D ++ []) := fun h => by
    rw [List.append_nil, h]; exact hD
  cases e with
  | atom a =>
      cases a with
      | keccak msgs tok outs imm fl =>
          simp only [evStep, atomStep, evDefs]
          split
          · rename_i hc
            exact hmono (by simpa using hc.2) fun v _ => by
              rw [setV_isSome, List.mem_singleton]
          · exact hsame rfl
      | copy d x =>
          simp only [evStep, atomStep, evDefs]
          split
          · rename_i hd
            exact hmono (by simpa using hd) fun v _ => by
              rw [setV_isSome, List.mem_singleton]
          · exact hsame rfl
      | load d p off =>
          simp only [evStep, atomStep, evDefs]
          by_cases hd : tk f d = true
          · cases hm : s.m d with
            | some c =>
                have hin : d ∈ D := (hD.2 d hd).mp (by rw [hm]; rfl)
                simp only [hd, hin, not_true_eq_false, and_false, ↓reduceIte]
                exact hsame rfl
            | none =>
                have hin : d ∉ D := fun h => by
                  have := (hD.2 d hd).mpr h; rw [hm] at this; exact Bool.false_ne_true this
                simp only [hd, hin, not_false_eq_true, and_self, ↓reduceIte]
                exact hmono (by simpa using hd) fun v _ => by rw [setV_isSome, List.mem_singleton]
          · simp only [hd, Bool.false_eq_true, false_and, ↓reduceIte]
            exact hsame rfl
      | _ => exact hsame rfl
  | inK _ => exact hsame rfl
  | call g args rets =>
      have hds : ∀ v ∈ rets.filter (tk f), tk f v = true := fun v hv => (List.mem_filter.mp hv).2
      have hm : ∀ {cs : List ℕ}, ∀ v, tk f v = true →
          ((setVs s.m rets cs v).isSome = true ↔ v ∈ rets.filter (tk f) ∨ (s.m v).isSome = true) := fun v hv => by
        rw [setVs_isSome, List.mem_filter]; simp [hv]
      simp only [evStep, evDefs]
      split
      · exact hmono hds hm
      · exact hmono hds hm
  | skip g args =>
      simp only [evStep, evDefs]
      split <;> exact hsame rfl

/-- **A typed pass keeps the creators of the values defined before it.** -/
theorem run_agree : ∀ {es : List Ev} {s : RSt} {D : List V} {vs : List V}, PathTyped P tk tr f D es vs →
    DefsAs (tk f) s.m D → ∀ v ∈ D, (evsRun tk f σ s es).1.m v = s.m v
  | [], _, _, _, _, _, _, _ => by rw [evsRun]
  | e :: es, s, D, vs, ht, hD, v, hv => by
      rw [evsRun]
      rw [run_agree ht.2 (step_defsAs ht.1 hD) v (List.mem_append_left _ hv), step_agree ht.1 hD v hv]

/-- The defined values after a typed pass. -/
theorem run_defsAs : ∀ {es : List Ev} {s : RSt} {D : List V} {vs : List V}, PathTyped P tk tr f D es vs →
    DefsAs (tk f) s.m D → ∃ D', PathTyped P tk tr f D' [] vs ∧ DefsAs (tk f) (evsRun tk f σ s es).1.m D'
  | [], s, D, _, ht, hD => ⟨D, ht, by rw [evsRun]; exact hD⟩
  | e :: es, s, D, vs, ht, hD => by
      rw [evsRun]
      exact run_defsAs ht.2 (step_defsAs ht.1 hD)

/-- One heap holds every token cell another holds, with the same creator. -/
def HLe (H H' : K → Option ℕ) : Prop := ∀ A c, H A = some c → H' A = some c

theorem HLe.refl (H : K → Option ℕ) : HLe H H := fun _ _ h => h

theorem HLe.trans {H H' H'' : K → Option ℕ} (h : HLe H H') (h' : HLe H' H'') : HLe H H'' :=
  fun A c hA => h' A c (h A c hA)

/-- A pass that agrees keeps the heap's token cells. -/
def FlowMono (k : Flow) : Prop := ∀ pc n H, (k pc n H).ok → HLe H (k pc n H).H

theorem step_mono {s : RSt} {e : Ev} (hk : ∀ k ∈ s.ks, FlowMono k) (hok : (evStep tk f σ s e).1.ok) :
    s.ok ∧ HLe s.H (evStep tk f σ s e).1.H ∧ ∀ k ∈ (evStep tk f σ s e).1.ks, FlowMono k := by
  cases e with
  | atom a =>
      cases a with
      | load d p off =>
          simp only [evStep, atomStep] at hok ⊢
          split at hok
          · rename_i hd
            simp only [hd, ↓reduceIte]
            split at hok
            · rename_i c hm
              simp only
              refine ⟨hok.1, fun A c' hA => ?_, hk⟩
              simp only [setK]
              split
              · rename_i e; subst e
                rcases hok.2 with h | h
                · rw [h] at hA; cases hA
                · rw [h] at hA; exact hA
              · exact hA
            · rename_i hm
              simp only
              exact ⟨hok.1, HLe.refl _, hk⟩
          · rename_i hd
            simp only [hd, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hok, HLe.refl _, hk⟩
      | keccak => exact ⟨hok, HLe.refl _, hk⟩
      | copy d x =>
          simp only [evStep, atomStep] at hok ⊢
          split at hok <;> rename_i h <;> simp only [h, ↓reduceIte, Bool.false_eq_true]
          · exact ⟨hok, HLe.refl _, hk⟩
          · exact ⟨hok, HLe.refl _, hk⟩
      | _ => exact ⟨hok, HLe.refl _, hk⟩
  | inK _ => exact ⟨hok, HLe.refl _, hk⟩
  | call g args rets =>
      simp only [evStep] at hok ⊢
      split at hok
      · rename_i k ks hs
        simp only
        have hk' := hk k (by rw [hs]; exact List.mem_cons_self)
        exact ⟨hok.1, hk' _ _ _ hok.2, fun k' h => hk k' (by rw [hs]; exact List.mem_cons_of_mem _ h)⟩
      · rename_i hs
        simp only [hs]
        exact ⟨hok, HLe.refl _, fun k h => hk k (by rw [hs]; exact h)⟩
  | skip g args =>
      simp only [evStep] at hok ⊢
      split at hok
      · rename_i k ks hs
        simp only
        have hk' := hk k (by rw [hs]; exact List.mem_cons_self)
        exact ⟨hok.1, hk' _ _ _ hok.2, fun k' h => hk k' (by rw [hs]; exact List.mem_cons_of_mem _ h)⟩
      · rename_i hs
        simp only [hs]
        exact ⟨hok, HLe.refl _, fun k h => hk k (by rw [hs]; exact h)⟩

theorem step_ks_mono {s : RSt} {e : Ev} (hk : ∀ k ∈ s.ks, FlowMono k) :
    ∀ k ∈ (evStep tk f σ s e).1.ks, FlowMono k := by
  cases e with
  | atom a => simp only [evStep]; rw [atomStep_ks]; exact hk
  | inK _ => exact hk
  | call g args rets =>
      simp only [evStep]
      split
      · rename_i k ks hs; exact fun k' h => hk k' (by rw [hs]; exact List.mem_cons_of_mem _ h)
      · exact fun k' h => hk k' h
  | skip g args =>
      simp only [evStep]
      split
      · rename_i k ks hs; exact fun k' h => hk k' (by rw [hs]; exact List.mem_cons_of_mem _ h)
      · exact fun k' h => hk k' h

/-- **A pass that agrees keeps the heap's token cells**, its callees' passes keeping them. -/
theorem run_mono : ∀ {es : List Ev} {s : RSt}, (∀ k ∈ s.ks, FlowMono k) → (evsRun tk f σ s es).1.ok →
    s.ok ∧ HLe s.H (evsRun tk f σ s es).1.H
  | [], s, _, hok => by rw [evsRun] at hok ⊢; exact ⟨hok, HLe.refl _⟩
  | e :: es, s, hk, hok => by
      rw [evsRun] at hok ⊢
      have h2 := run_mono (es := es) (step_ks_mono (e := e) (σ := σ) (f := f) hk) hok
      have h1 := step_mono (e := e) (σ := σ) (f := f) hk h2.1
      exact ⟨h1.1, h1.2.1.trans h2.2⟩


theorem mem_flowKids {k' : Flow} : ∀ {ks : List Tree}, k' ∈ Tree.flowKids P tk ks → ∃ k ∈ ks, k' = k.flow P tk
  | [], h => by rw [flowKids_nil] at h; exact (List.not_mem_nil h).elim
  | k :: ks, h => by
      rw [flowKids_cons] at h
      rcases List.mem_cons.mp h with h | h
      · exact ⟨k, List.mem_cons_self, h⟩
      · obtain ⟨k'', hk, e⟩ := mem_flowKids h
        exact ⟨k'', List.mem_cons_of_mem _ hk, e⟩

end Inv

/-- **Every pass that agrees keeps the heap's token cells.** -/
theorem flow_mono : ∀ t : Tree, FlowMono (t.flow P tk) := by
  refine Tree.rec_mem (fun f σ bufs kids ih => ?_) (fun f σ => ?_)
  · intro pc n H hok
    rw [flow_node] at hok ⊢
    exact (run_mono (fun k' hk' => by
      obtain ⟨k, hk2, rfl⟩ := mem_flowKids (show k' ∈ Tree.flowKids P tk kids from hk')
      exact ih k hk2) hok).2
  · intro pc n H _
    rw [flow_phantom]
    exact HLe.refl _

/-! ## Validity -/

variable (W) in
/-- Words of values of the kinds `ks`: `W` of the creator in `cs` for a token, the word in `ws` for another. -/
def mixW : List Bool → List ℕ → List E → List E
  | b :: bs, c :: cs, w :: ws => (if b = true then W c else w) :: mixW bs cs ws
  | _, _, ws => ws

theorem mixW_map {k : V → Bool} {c : V → ℕ} {σ : Val} : ∀ vs : List V,
    mixW W (vs.map k) (vs.map c) (vs.map σ) = vs.map fun v => if k v = true then W (c v) else σ v
  | [] => by simp [mixW]
  | v :: vs => by simp only [List.map_cons, mixW, mixW_map vs]

theorem map_lookup_zip : ∀ {ps : List V} {cs : List ℕ}, ps.Nodup → ps.length = cs.length →
    ps.map (crOf fun v => (ps.zip cs).lookup v) = cs
  | [], [], _, _ => rfl
  | p :: ps, c :: cs, hn, hl => by
      rw [List.nodup_cons] at hn
      rw [List.zip_cons_cons, List.map_cons]
      congr 1
      · simp [crOf]
      · refine (List.map_congr_left fun q hq => ?_).trans (map_lookup_zip hn.2 (by simpa using hl))
        have hne : (q == p) = false := beq_false_of_ne fun e => hn.1 (e ▸ hq)
        simp only [crOf, List.lookup_cons, hne]
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, [], _, hl => by simp at hl

theorem lookup_zip_isSome {v : V} : ∀ {ps : List V} {cs : List ℕ}, ps.length = cs.length →
    (((ps.zip cs).lookup v).isSome = true ↔ v ∈ ps)
  | [], [], _ => by simp
  | p :: ps, c :: cs, hl => by
      simp only [List.zip_cons_cons, List.lookup_cons, List.mem_cons]
      by_cases h : v = p
      · subst h; simp
      · have : (v == p) = false := beq_false_of_ne h
        simp only [this, h, false_or]
        exact lookup_zip_isSome (by simpa using hl)
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl

/-- Creators set by a call's returns, read back at its token returns. -/
theorem mixW_setVs {k : V → Bool} {σ : Val} : ∀ {vs : List V} {cs : List ℕ} {m : V → Option ℕ},
    (vs.filter k).Nodup → cs.length = vs.length →
    mixW W (vs.map k) cs (vs.map σ) = vs.map fun v => if k v = true then W (crOf (setVs m vs cs) v) else σ v
  | [], _, _, _, _ => by simp [mixW]
  | v :: vs, c :: cs, m, hn, hl => by
      simp only [List.map_cons, mixW, setVs, List.headD_cons, List.tail_cons]
      congr 1
      · by_cases hk : k v = true
        · have hv : v ∉ vs := fun h => by
            rw [List.filter_cons_of_pos hk, List.nodup_cons] at hn
            exact hn.1 (List.mem_filter.mpr ⟨h, hk⟩)
          simp only [hk, ↓reduceIte, crOf, setVs_of_not_mem hv, setV_self, Option.getD_some]
        · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      · refine mixW_setVs ?_ (by simpa using hl)
        by_cases hk : k v = true
        · rw [List.filter_cons_of_pos hk] at hn; exact (List.nodup_cons.mp hn).2
        · rw [List.filter_cons_of_neg hk] at hn; exact hn
  | _ :: _, [], _, _, hl => by simp at hl

theorem retsOf_eq {f : FnId} {σ : Val} {fn : Fn} {es : List Ev} {vs : List V} (hf : P.find? f = some fn)
    (hw : walk σ fn.body = .ret es vs) : retsOf P f σ = vs := by
  simp only [retsOf, hf, hw]

theorem pathTyped_rets {f : FnId} : ∀ {D : List V} {es : List Ev} {vs : List V}, PathTyped P tk tr f D es vs →
    vs.map (tk f) = (List.range vs.length).map (tr f)
  | _, [], _, h => h.1
  | _, _ :: _, _, h => pathTyped_rets h.2

theorem mem_plainAddrsKids {A : K} : ∀ {ks : List Tree} {k : Tree}, k ∈ ks → A ∈ k.plainAddrs P tk →
    A ∈ Tree.plainAddrsKids P tk ks
  | [], _, h, _ => (List.not_mem_nil h).elim
  | k :: ks, k', h, hA => by
      rw [Tree.plainAddrsKids]
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_append_left _ hA
      · exact List.mem_append_right _ (mem_plainAddrsKids h hA)

/-- An event holds, a temporary's atom (a range check, a touch) on `rdT`, every other on `rd`. -/
def Ev.HoldsT (rd rdT : Reader) (σ : Val) : Ev → Prop
  | .atom a => if atomTmps a = [] then a.Holds rd σ else a.Holds rdT σ
  | e => e.Holds rd σ

mutual
/-- **A tree valid but at its temporaries' reads**, which hold on `rdT`. -/
def Tree.ValidT (P : Core.Program) (rd rdT : Reader) : Tree → List E → List E → Prop
  | .node f σ _ kids, args, rets => ∃ fn, P.find? f = some fn ∧ fn.params.map σ = args ∧
      ∃ es vs, walk σ fn.body = .ret es vs ∧ vs.map σ = rets ∧ (∀ e ∈ es, e.HoldsT rd rdT σ) ∧
        Tree.KidsValidT P rd rdT σ (calls es) kids
  | .phantom .., _, _ => False

/-- `Tree.ValidT` of the callees of the frames set up. -/
def Tree.KidsValidT (P : Core.Program) (rd rdT : Reader) (σ : Val) : List Call → List Tree → Prop
  | [], [] => True
  | c :: cs, k :: ks => k.name = c.f ∧
      (if c.taken then k.ValidT P rd rdT (c.args.map σ) (c.rets.map σ)
        else (∃ f σ', k = .phantom f σ') ∧ Phantom P k (c.args.map σ)) ∧
      Tree.KidsValidT P rd rdT σ cs ks
  | _, _ => False
end

variable (P tk tr W) in
/-- **What the pass gives a valid tree**, valid but at its temporaries' reads, which hold on the re-tokened reader:
from arguments' creators `pc`, if the heap's token cells it leaves are `Hf`'s and it reads no token cell of `Hf` but
by token loads and temporaries, the re-tokened tree is valid on the re-tokened reader, its arguments and returns
re-chosen by their kinds. -/
def FlowValid (rd0 : Reader) (Hf : K → Option ℕ) (t : Tree) : Prop :=
  ∀ args rets pc n H, t.ValidT P rd0 (retokRd W Hf rd0) args rets → pc.length = args.length →
    (t.flow P tk pc n H).ok → HLe (t.flow P tk pc n H).H Hf → (∀ A ∈ t.plainAddrs P tk, Hf A = none) →
    ((t.flow P tk pc n H).t.toTree tk W).Valid P (retokRd W Hf rd0)
      (mixW W ((((P.find? t.name).map Fn.params).getD []).map (tk t.name)) pc args)
      (mixW W ((List.range rets.length).map (tr t.name)) (t.flow P tk pc n H).rc rets) ∧
    (t.flow P tk pc n H).rc.length = rets.length

section Valid

variable {rd0 : Reader} {Hf : K → Option ℕ} {f : FnId} {σ : Val}

theorem retokRd_none {A : K} (h : Hf A = none) : (retokRd W Hf rd0).read A = rd0.read A := by
  simp only [retokRd, h]

theorem retokRd_some {A : K} {c : ℕ} (h : Hf A = some c) : (retokRd W Hf rd0).read A = some (W c) := by
  simp only [retokRd, h]

theorem tokVal_of_false {ci : V → ℕ} {v : V} (h : tk f v = false) : tokVal tk W f σ ci v = σ v := by
  simp only [tokVal, h, Bool.false_eq_true, ↓reduceIte]

theorem tokVal_of_true {ci : V → ℕ} {v : V} (h : tk f v = true) : tokVal tk W f σ ci v = W (ci v) := by
  simp only [tokVal, h, ↓reduceIte]

/-- An atom naming no token holds on the re-tokened reader where it reads no token cell. -/
theorem atom_holds_plain {a : Atom} {ci : V → ℕ} (hu : ∀ v ∈ atomUses a ++ atomTmps a, tk f v = false)
    (hq : ∀ q ∈ atomEqns σ a, Hf q.1 = none) (hh : a.Holds rd0 σ) :
    a.Holds (retokRd W Hf rd0) (tokVal tk W f σ ci) := by
  have h1 : a.Holds (retokRd W Hf rd0) σ := atom_holds_agree (rd := retokRd W Hf rd0) (rd0 := rd0)
    ⟨rfl, rfl, rfl⟩ a hh fun q h => retokRd_none (hq q h)
  exact (atom_holds_congr a fun v hv => tokVal_of_false (hu v hv)).mpr h1

/-- **An atom of a typed path without temporaries holds on the re-tokened reader.** -/
theorem atom_holds_retok (hfree : rd0.free = true) {s : RSt} {D : List V} {a : Atom} {mF : V → Option ℕ}
    (hnt : atomTmps a = []) (ht : AtomTyped (tk f) D a) (hD : DefsAs (tk f) s.m D) (hh : a.Holds rd0 σ)
    (hag : ∀ v ∈ D, mF v = s.m v)
    (hag1 : ∀ v ∈ D ++ evDefs (tk f) D (.atom a), mF v = (atomStep tk f σ s a).m v)
    (hok : (atomStep tk f σ s a).ok) (hH : HLe (atomStep tk f σ s a).H Hf)
    (hpl : ∀ A ∈ (Ev.atom a).plainAddrs (tk f) σ, Hf A = none) :
    a.Holds (retokRd W Hf rd0) (tokVal tk W f σ (crOf mF)) := by
  cases a with
  | keccak msgs tok outs imm fl => exact ⟨hh.1, hh.2.1, Or.inl hfree⟩
  | copy d x =>
      by_cases hd : tk f d = true
      · have hx : tk f x = true := ht.1 ▸ hd
        obtain ⟨hxD, hdD⟩ := ht.2 hd
        have e1 : mF d = some (crOf s.m x) := by
          rw [hag1 d (List.mem_append_right _ (by simp [evDefs, hd]))]
          simp only [atomStep, hd, ↓reduceIte, setV_self]
        show tokVal tk W f σ (crOf mF) d = tokVal tk W f σ (crOf mF) x
        rw [tokVal_of_true hd, tokVal_of_true hx]
        simp only [crOf, e1, hag x hxD, Option.getD_some]
      · have hd' : tk f d = false := by simpa using hd
        have hx : tk f x = false := ht.1 ▸ hd'
        exact atom_holds_plain (by simp [atomUses, atomTmps, hd', hx])
          (fun q h => hpl q.1 (List.mem_map_of_mem (f := Prod.fst) h)) hh
  | load d p off =>
      have hp : tk f p = false := ht
      by_cases hd : tk f d = true
      · have hpv : tokVal tk W f σ (crOf mF) p = σ p := tokVal_of_false hp
        refine ⟨by rw [hpv]; exact hh.1, ?_⟩
        rw [hpv, tokVal_of_true hd]
        show (retokRd W Hf rd0).read (ldAddr σ p off) = _
        cases hm : s.m d with
        | some c =>
            have hdD : d ∈ D := (hD.2 d hd).mp (by rw [hm]; rfl)
            have hHA : (atomStep tk f σ s (.load d p off)).H (ldAddr σ p off) = some c := by
              simp only [atomStep, hd, ↓reduceIte, hm, setK]
            rw [retokRd_some (hH _ _ hHA), crOf, hag d hdD, hm]; rfl
        | none =>
            have hok' := hok
            simp only [atomStep, hd, ↓reduceIte, hm] at hok'
            obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hok'.2
            have hdD : d ∉ D := fun h => by
              have := (hD.2 d hd).mpr h; rw [hm] at this; exact Bool.false_ne_true this
            have e1 : mF d = some c := by
              rw [hag1 d (List.mem_append_right _ (by simp [evDefs, hd, hdD]))]
              simp only [atomStep, hd, ↓reduceIte, hm, setV_self, hc, Option.getD_some]
            have hHA : (atomStep tk f σ s (.load d p off)).H (ldAddr σ p off) = some c := by
              simp only [atomStep, hd, ↓reduceIte, hm]; exact hc
            rw [retokRd_some (hH _ _ hHA), crOf, e1]; rfl
      · have hd' : tk f d = false := by simpa using hd
        refine atom_holds_plain (by simp [atomUses, atomTmps, hd', hp]) (fun q h => hpl q.1 ?_) hh
        simp only [atomEqns, List.mem_singleton] at h
        subst h
        simp [Ev.plainAddrs, hd', ldAddr]
  | hint h => trivial
  | rangeCheck _ _ _ _ _ => simp [atomTmps] at hnt
  | touch _ _ => simp [atomTmps] at hnt
  | _ => exact atom_holds_plain ht (fun q h => hpl q.1 (List.mem_map_of_mem (f := Prod.fst) h)) hh


/-- A call's arguments re-chosen by their callee's parameters' kinds are the re-chosen valuation's. -/
theorem args_retok {s : RSt} {D : List V} {mF : V → Option ℕ} {args : List V} {ks : List Bool}
    (hks : ks = args.map (tk f)) (hD : ∀ v ∈ args, tk f v = true → v ∈ D) (hag : ∀ v ∈ D, mF v = s.m v) :
    mixW W ks (args.map (crOf s.m)) (args.map σ) = args.map (tokVal tk W f σ (crOf mF)) := by
  rw [hks, mixW_map]
  refine List.map_congr_left fun v hv => ?_
  by_cases h : tk f v = true
  · rw [tokVal_of_true h]; simp only [h, ↓reduceIte, crOf, hag v (hD v hv h)]
  · rw [tokVal_of_false (by simpa using h)]; simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem calls_atom {a : Atom} {es : List Ev} : calls (.atom a :: es) = calls es := rfl
theorem calls_inK {c : V} {es : List Ev} : calls (.inK c :: es) = calls es := rfl
theorem calls_call {g : FnId} {args rets : List V} {es : List Ev} :
    calls (.call g args rets :: es) = ⟨g, args, rets, true⟩ :: calls es := rfl
theorem calls_skip {g : FnId} {args : List V} {es : List Ev} :
    calls (.skip g args :: es) = ⟨g, args, [], false⟩ :: calls es := rfl

/-- An atom with temporaries (a range check, a touch) names no token. -/
theorem tmps_typed {D : List V} {a : Atom} (ht : AtomTyped (tk f) D a) (hnt : ¬ atomTmps a = []) :
    ∀ v ∈ atomUses a ++ atomTmps a, tk f v = false := by
  cases a with
  | keccak => simp [atomTmps] at hnt
  | copy => simp [atomTmps] at hnt
  | load => simp [atomTmps] at hnt
  | _ => exact ht

/-- **A node's typed path holds on the re-tokened reader**, and its callees' re-tokened trees are valid. -/
theorem evs_valid (hTT : TokTyped P tk tr) (hfree : rd0.free = true) {mF : V → Option ℕ} :
    ∀ (es : List Ev) (s : RSt) (D : List V) (ks : List Tree) (vs : List V),
    PathTyped P tk tr f D es vs → DefsAs (tk f) s.m D → (evsRun tk f σ s es).1.m = mF →
    s.ks = Tree.flowKids P tk ks → Tree.KidsValidT P rd0 (retokRd W Hf rd0) σ (calls es) ks →
    (∀ e ∈ es, e.HoldsT rd0 (retokRd W Hf rd0) σ) → (evsRun tk f σ s es).1.ok → HLe (evsRun tk f σ s es).1.H Hf →
    (∀ e ∈ es, ∀ A ∈ e.plainAddrs (tk f) σ, Hf A = none) →
    (∀ k ∈ ks, FlowValid P tk W tr rd0 Hf k) → (∀ k ∈ ks, ∀ A ∈ k.plainAddrs P tk, Hf A = none) →
    (∀ e ∈ es, e.Holds (retokRd W Hf rd0) (tokVal tk W f σ (crOf mF))) ∧
    Tree.KidsValid P (retokRd W Hf rd0) (tokVal tk W f σ (crOf mF)) (calls es)
      ((evsRun tk f σ s es).2.map (CTree.toTree tk W)) ∧ (evsRun tk f σ s es).1.ks = []
  | [], s, D, ks, vs, _, _, _, hks, hk, _, _, _, _, _, _ => by
      cases ks with
      | nil =>
          rw [evsRun]
          exact ⟨fun _ h => (List.not_mem_nil h).elim, trivial, by rw [hks, flowKids_nil]⟩
      | cons k ks => exact hk.elim
  | e :: es, s, D, ks, vs, ht, hD, hmF, hks, hk, hes, hok, hH, hpl, hfv, hkpl => by
      have hag : ∀ v ∈ D, mF v = s.m v := fun v hv => by rw [← hmF]; exact run_agree ht hD v hv
      have hag1 : ∀ v ∈ D ++ evDefs (tk f) D e, mF v = (evStep tk f σ s e).1.m v := fun v hv => by
        rw [← hmF, evsRun]; exact run_agree ht.2 (step_defsAs ht.1 hD) v hv
      have hmono : ∀ k ∈ s.ks, FlowMono k := fun k h => by
        rw [hks] at h; obtain ⟨t, _, rfl⟩ := mem_flowKids h; exact flow_mono t
      rw [evsRun] at hmF hok hH
      have hm1 := run_mono (step_ks_mono (e := e) (σ := σ) (f := f) hmono) hok
      have hst := step_mono (e := e) (σ := σ) (f := f) hmono hm1.1
      have hH1 : HLe (evStep tk f σ s e).1.H Hf := hm1.2.trans hH
      have hes' : ∀ e' ∈ es, e'.HoldsT rd0 (retokRd W Hf rd0) σ := fun e' h => hes e' (List.mem_cons_of_mem _ h)
      have hpl' : ∀ e' ∈ es, ∀ A ∈ e'.plainAddrs (tk f) σ, Hf A = none := fun e' h => hpl e' (List.mem_cons_of_mem _ h)
      rw [evsRun]
      cases e with
      | atom a =>
          have ih := evs_valid hTT hfree es (evStep tk f σ s (.atom a)).1 _ ks vs ht.2 (step_defsAs ht.1 hD) hmF
            (by simp only [evStep]; rw [atomStep_ks]; exact hks) (by rw [calls_atom] at hk; exact hk) hes' hok hH hpl'
            hfv hkpl
          refine ⟨fun e' h => ?_, by rw [calls_atom]; simpa only [evStep, List.nil_append] using ih.2.1, ih.2.2⟩
          rcases List.mem_cons.mp h with rfl | h
          · have he := hes _ List.mem_cons_self
            simp only [Ev.HoldsT] at he
            by_cases hnt : atomTmps a = []
            · simp only [hnt, ↓reduceIte] at he
              exact atom_holds_retok hfree hnt ht.1 hD he hag hag1 hm1.1 hH1 (hpl _ List.mem_cons_self)
            · simp only [hnt, ↓reduceIte] at he
              exact (atom_holds_congr a fun v hv => tokVal_of_false (tmps_typed ht.1 hnt v hv)).mpr he
          · exact ih.1 e' h
      | inK c =>
          have ih := evs_valid hTT hfree es (evStep tk f σ s (.inK c)).1 _ ks vs ht.2 (step_defsAs ht.1 hD) hmF hks
            (by rw [calls_inK] at hk; exact hk) hes' hok hH hpl' hfv hkpl
          refine ⟨fun e' h => ?_, by rw [calls_inK]; simpa only [evStep, List.nil_append] using ih.2.1, ih.2.2⟩
          rcases List.mem_cons.mp h with rfl | h
          · show IsInK (tokVal tk W f σ (crOf mF) c)
            rw [tokVal_of_false ht.1]
            exact hes _ List.mem_cons_self
          · exact ih.1 e' h
      | call g args rets =>
          rw [calls_call] at hk ⊢
          cases ks with
          | nil => exact hk.elim
          | cons k ks =>
              obtain ⟨hn, hc, hk'⟩ := hk
              have hkv : k.ValidT P rd0 (retokRd W Hf rd0) (args.map σ) (rets.map σ) := hc
              rw [flowKids_cons] at hks
              have e1 : (evStep tk f σ s (.call g args rets)) =
                  (⟨setVs s.m rets (k.flow P tk (args.map (crOf s.m)) s.n s.H).rc,
                    (k.flow P tk (args.map (crOf s.m)) s.n s.H).n, (k.flow P tk (args.map (crOf s.m)) s.n s.H).H,
                    s.ok ∧ (k.flow P tk (args.map (crOf s.m)) s.n s.H).ok, Tree.flowKids P tk ks⟩,
                    [(k.flow P tk (args.map (crOf s.m)) s.n s.H).t]) := by
                simp only [evStep, hks]
              rw [e1] at hmF hok hH hm1 hH1 hag1 ⊢
              have ih := evs_valid hTT hfree es _ _ ks vs ht.2
                (by have := step_defsAs (σ := σ) ht.1 hD; rwa [e1] at this)
                hmF rfl hk' hes' hok hH hpl' (fun k' h => hfv k' (List.mem_cons_of_mem _ h))
                (fun k' h => hkpl k' (List.mem_cons_of_mem _ h))
              obtain ⟨hkt, hlen⟩ := hfv k List.mem_cons_self (args.map σ) (rets.map σ) (args.map (crOf s.m)) s.n s.H
                hkv (by simp) hm1.1.2 hH1 (hkpl k List.mem_cons_self)
              obtain ⟨fng, hfg, hkind⟩ := ht.1.1
              have hname : k.name = g := hn
              rw [hname, hfg] at hkt
              simp only [Option.map_some, Option.getD_some] at hkt
              rw [args_retok (f := f) (σ := σ) hkind ht.1.2.1 hag] at hkt
              have hrl : (List.range (rets.map σ).length).map (tr g) = rets.map (tk f) := by
                rw [List.length_map]; exact ht.1.2.2.1.symm
              have hlen' : (k.flow P tk (args.map (crOf s.m)) s.n s.H).rc.length = rets.length := by
                rw [hlen, List.length_map]
              rw [hrl, mixW_setVs ht.1.2.2.2.2 hlen'] at hkt
              have hrets : rets.map (fun v => if tk f v = true then
                  W (crOf (setVs s.m rets (k.flow P tk (args.map (crOf s.m)) s.n s.H).rc) v) else σ v) =
                  rets.map (tokVal tk W f σ (crOf mF)) := by
                refine List.map_congr_left fun v hv => ?_
                by_cases h : tk f v = true
                · rw [tokVal_of_true h]
                  simp only [h, ↓reduceIte, crOf, hag1 v (List.mem_append_right _ (by simp [evDefs, hv, h]))]
                · rw [tokVal_of_false (by simpa using h)]; simp only [h, Bool.false_eq_true, ↓reduceIte]
              rw [hrets] at hkt
              refine ⟨fun e' h => ?_, ⟨?_, hkt, ih.2.1⟩, ih.2.2⟩
              · rcases List.mem_cons.mp h with rfl | h
                · trivial
                · exact ih.1 e' h
              · rw [name_flow]; exact hn
      | skip g args =>
          rw [calls_skip] at hk ⊢
          cases ks with
          | nil => exact hk.elim
          | cons k ks =>
              obtain ⟨hn, hc, hk'⟩ := hk
              have hc' : (∃ f σ', k = .phantom f σ') ∧ Phantom P k (args.map σ) := hc
              obtain ⟨⟨g', σk, rfl⟩, fn, hfn, hpar⟩ := hc'
              rw [flowKids_cons] at hks
              have e1 : evStep tk f σ s (.skip g args) =
                  (⟨s.m, ((Tree.phantom g' σk).flow P tk (args.map (crOf s.m)) s.n s.H).n,
                    ((Tree.phantom g' σk).flow P tk (args.map (crOf s.m)) s.n s.H).H,
                    s.ok ∧ ((Tree.phantom g' σk).flow P tk (args.map (crOf s.m)) s.n s.H).ok, Tree.flowKids P tk ks⟩,
                    [((Tree.phantom g' σk).flow P tk (args.map (crOf s.m)) s.n s.H).t]) := by
                simp only [evStep, hks]
              rw [e1] at hmF hok hH hm1 hH1 hag1 ⊢
              have ih := evs_valid hTT hfree es _ _ ks vs ht.2
                (by have := step_defsAs (σ := σ) ht.1 hD; rwa [e1] at this)
                hmF rfl hk' hes' hok hH hpl' (fun k' h => hfv k' (List.mem_cons_of_mem _ h))
                (fun k' h => hkpl k' (List.mem_cons_of_mem _ h))
              have hname : g' = g := hn
              have hfn' : P.find? g' = some fn := hfn
              have hpar' : fn.params.map σk = args.map σ := hpar
              obtain ⟨fng, hfg, hkind⟩ := ht.1.1
              rw [← hname, hfn'] at hfg
              cases hfg
              rw [← hname] at hkind
              have hnd := hTT.params fn (List.mem_of_find?_eq_some hfn)
              have hlen : fn.params.length = (args.map (crOf s.m)).length := by
                rw [List.length_map]; simpa using congrArg List.length hpar'
              have hpc : fn.params.map (crOf (paramCr P g' (args.map (crOf s.m)))) = args.map (crOf s.m) := by
                rw [show paramCr P g' (args.map (crOf s.m)) = fun v => (fn.params.zip (args.map (crOf s.m))).lookup v
                  from funext fun v => by simp [paramCr, hfn']]
                exact map_lookup_zip hnd hlen
              refine ⟨fun e' h => ?_, ⟨?_, ?_, ih.2.1⟩, ih.2.2⟩
              · rcases List.mem_cons.mp h with rfl | h
                · trivial
                · exact ih.1 e' h
              · rw [name_flow]; exact hn
              · show (∃ f σ', _ = Tree.phantom f σ') ∧ Phantom P _ (args.map (tokVal tk W f σ (crOf mF)))
                rw [flow_phantom_t, toTree_phantom]
                refine ⟨⟨_, _, rfl⟩, fn, hfn, ?_⟩
                show fn.params.map (tokVal tk W g' σk (crOf (paramCr P g' (args.map (crOf s.m))))) = _
                rw [show fn.params.map (tokVal tk W g' σk (crOf (paramCr P g' (args.map (crOf s.m))))) =
                    mixW W (fn.params.map (tk g')) (fn.params.map (crOf (paramCr P g' (args.map (crOf s.m)))))
                      (fn.params.map σk) from (mixW_map _).symm, hpc, hpar', hkind]
                exact args_retok rfl ht.1.2 hag


theorem defsAs_params {fn : Fn} {pc : List ℕ} (hf : P.find? f = some fn) (hl : fn.params.length = pc.length) :
    DefsAs (tk f) (paramCr P f pc) (fn.params.filter (tk f)) := by
  refine ⟨fun v hv => (List.mem_filter.mp hv).2, fun v hv => ?_⟩
  simp only [paramCr, hf, Option.map_some, Option.getD_some, List.mem_filter, hv, and_true]
  exact lookup_zip_isSome hl

/-- **The pass gives every valid tree a valid re-tokened tree**, on a typed program and a free reader. -/
theorem flow_valid (hTT : TokTyped P tk tr) (hfree : rd0.free = true) : ∀ t, FlowValid P tk W tr rd0 Hf t := by
  refine Tree.rec_mem (fun f σ bufs kids ih => ?_) (fun f σ => ?_)
  · intro args rets pc n H hv hpc hok hH hpl
    obtain ⟨fn, hf, hp, es, vs, hw, hr, hes, hk⟩ := hv
    have hfP := List.mem_of_find?_eq_some hf
    have hid := Program.id_of_find? hf
    have hev : ∀ {bs ks'}, (Tree.node f σ bs ks').events P = es := events_node hf hw
    have ht := hTT.path fn hfP σ es vs hw
    rw [hid] at ht
    have hlp : fn.params.length = pc.length := by rw [hpc, ← hp, List.length_map]
    have hD0 := defsAs_params (tk := tk) hf hlp
    have ho : (Tree.node f σ bufs kids).flow P tk pc n H =
        let r := evsRun tk f σ ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩ es
        ⟨.node f σ (crOf r.1.m) bufs (r.2 ++ r.1.ks.map fun k => (k [] r.1.n r.1.H).t), r.1.n, r.1.H,
          vs.map (crOf r.1.m), r.1.ok⟩ := by
      rw [flow_node]
      simp only [nodeFlow, hev, retsOf_eq hf hw]
    rw [ho] at hok hH ⊢
    simp only at hok hH ⊢
    have hplE : ∀ e ∈ es, ∀ A ∈ e.plainAddrs (tk f) σ, Hf A = none := fun e he A hA =>
      hpl A (by rw [Tree.plainAddrs, hev]; exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, he, hA⟩))
    have hplK : ∀ k ∈ kids, ∀ A ∈ k.plainAddrs P tk, Hf A = none := fun k hk A hA =>
      hpl A (by rw [Tree.plainAddrs]; exact List.mem_append_right _ (mem_plainAddrsKids hk hA))
    obtain ⟨hh, hkv, hks⟩ := evs_valid (W := W) (Hf := Hf) hTT hfree es _ _ kids vs ht hD0 rfl rfl hk hes hok hH hplE ih
      hplK
    set r := evsRun tk f σ ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩ es with hr_def
    rw [hks, List.map_nil, List.append_nil, toTree_node]
    have hag : ∀ v ∈ fn.params.filter (tk f), r.1.m v = paramCr P f pc v :=
      run_agree (σ := σ) (s := ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩) ht hD0
    refine ⟨⟨fn, hf, ?_, es, vs, ?_, ?_, hh, hkv⟩, by rw [List.length_map, ← hr, List.length_map]⟩
    · show fn.params.map (tokVal tk W f σ (crOf r.1.m)) =
        mixW W ((((P.find? f).map Fn.params).getD []).map (tk f)) pc args
      rw [hf, Option.map_some, Option.getD_some, ← hp]
      have hpc' : fn.params.map (crOf (paramCr P f pc)) = pc := by
        rw [show paramCr P f pc = fun v => (fn.params.zip pc).lookup v from funext fun v => by simp [paramCr, hf]]
        exact map_lookup_zip (hTT.params fn hfP) hlp
      conv_rhs => rw [← hpc']
      rw [mixW_map]
      refine List.map_congr_left fun v hv => ?_
      by_cases h : tk f v = true
      · rw [tokVal_of_true h]
        simp only [h, ↓reduceIte, crOf, hag v (List.mem_filter.mpr ⟨hv, h⟩)]
      · rw [tokVal_of_false (by simpa using h)]; simp only [h, Bool.false_eq_true, ↓reduceIte]
    · rw [walk_congr_conds fn.body fun v hv => tokVal_of_false (by rw [← hid]; exact hTT.conds fn hfP v hv)]
      exact hw
    · show vs.map (tokVal tk W f σ (crOf r.1.m)) = mixW W ((List.range rets.length).map (tr f)) (vs.map
        (crOf r.1.m)) rets
      rw [← hr, List.length_map, ← pathTyped_rets ht, mixW_map]
      rfl
  · intro _ _ _ _ _ hv
    exact hv.elim

/-- **The re-tokened tree is valid** on the re-tokened reader, on a typed program, a free reader and a tree whose
heap's token cells agree, valid but at its temporaries' reads, which hold on the re-tokened reader. -/
theorem valid_retok (hTT : TokTyped P tk tr) {rd : Reader} (hfree : rd.free = true) {t : Tree}
    (hv : t.ValidT P rd (retokRd W (t.retokOut P tk).H rd) [] []) (hok : t.TokHeapOk P tk) :
    (t.retok P tk W).Valid P (retokRd W (t.retokOut P tk).H rd) [] [] := by
  have h := (flow_valid (W := W) (Hf := (t.retokOut P tk).H) hTT hfree t [] [] [] 0 (fun _ => none) hv rfl hok.1
    (HLe.refl _) hok.2).1
  have e1 : ∀ (bs : List Bool) (cs : List ℕ), mixW W bs cs [] = [] := fun bs cs => by
    cases bs <;> cases cs <;> rfl
  rw [e1, e1] at h
  exact h


end Valid

/-! ## What the re-tokened tree keeps -/

variable (P tk W) in
/-- A callee's re-tokened tree is its pass's, from some inputs. -/
def FlowsT (k k' : Tree) : Prop := ∃ pc n H, k' = (k.flow P tk pc n H).t.toTree tk W

theorem flow_toTree_node {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {pc : List ℕ} {n : ℕ}
    {H : K → Option ℕ} : ∃ ci kids', ((Tree.node f σ bufs kids).flow P tk pc n H).t.toTree tk W =
      .node f (tokVal tk W f σ ci) bufs kids' ∧ List.Forall₂ (FlowsT P tk W) kids kids' := by
  obtain ⟨ci, kids', h, hf⟩ := flows_kids (P := P) (tk := tk) (f := f) (σ := σ) (bufs := bufs) (kids := kids)
    (pc := pc) (n := n) (H := H)
  refine ⟨ci, kids'.map (CTree.toTree tk W), by rw [h, toTree_node], ?_⟩
  clear h
  induction hf with
  | nil => exact .nil
  | cons hk _ ih => obtain ⟨pc, n, H, rfl⟩ := hk; exact .cons ⟨pc, n, H, rfl⟩ ih

theorem flow_toTree_phantom {f : FnId} {σ : Val} {pc : List ℕ} {n : ℕ} {H : K → Option ℕ} :
    ∃ σ', ((Tree.phantom f σ).flow P tk pc n H).t.toTree tk W = .phantom f σ' := by
  rw [flow_phantom_t, toTree_phantom]; exact ⟨_, rfl⟩

theorem map_sz_flowsT (fs : FnId → ℕ) (lp : FnId → Bool) {kids kids' : List Tree}
    (hf : List.Forall₂ (FlowsT P tk W) kids kids') : kids'.map (Tree.sz fs lp) = kids.map (Tree.sz fs lp) := by
  induction hf with
  | nil => rfl
  | cons hk _ ih => obtain ⟨pc, n, H, rfl⟩ := hk; rw [List.map_cons, List.map_cons, sz_flow, ih]

section Keep

variable {f : FnId} {σ : Val}

/-- **The re-tokened valuation takes the same path**, on a program branching on no token. -/
theorem events_tokVal (hTT : TokTyped P tk tr) {ci : V → ℕ} {bufs bufs' : List ℕ} {kids kids' : List Tree} :
    (Tree.node f (tokVal tk W f σ ci) bufs' kids').events P = (Tree.node f σ bufs kids).events P := by
  unfold Tree.events
  simp only [Tree.name, Tree.val]
  cases hf : P.find? f with
  | none => rfl
  | some fn =>
      have hid := Program.id_of_find? hf
      dsimp only
      rw [walk_congr_conds fn.body fun v hv =>
        tokVal_of_false (by rw [← hid]; exact hTT.conds fn (List.mem_of_find?_eq_some hf) v hv)]

theorem pathTyped_mem : ∀ {D : List V} {es : List Ev} {vs : List V}, PathTyped P tk tr f D es vs →
    ∀ e ∈ es, ∃ D', EvTyped P tk tr f D' e
  | _, [], _, _, _, h => (List.not_mem_nil h).elim
  | D, e :: es, _, ht, e', h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨D, ht.1⟩
      · exact pathTyped_mem ht.2 e' h

/-- **Every event of a path is typed.** -/
theorem events_typed (hTT : TokTyped P tk tr) {bufs : List ℕ} {kids : List Tree} :
    ∀ e ∈ (Tree.node f σ bufs kids).events P, ∃ D, EvTyped P tk tr f D e := by
  unfold Tree.events
  simp only [Tree.name, Tree.val]
  cases hf : P.find? f with
  | none => exact fun _ h => (List.not_mem_nil h).elim
  | some fn =>
      dsimp only
      cases hw : walk σ fn.body with
      | ret es vs =>
          have ht := hTT.path fn (List.mem_of_find?_eq_some hf) σ es vs hw
          rw [Program.id_of_find? hf] at ht
          exact pathTyped_mem ht
      | fall _ => exact fun _ h => (List.not_mem_nil h).elim
      | stuck => exact fun _ h => (List.not_mem_nil h).elim

theorem typed_hint {D : List V} {h : Hint} (ht : EvTyped P tk tr f D (.atom (.hint h))) :
    ∀ v ∈ hintUses h, tk f v = false := fun v hv => ht v (List.mem_append_left _ hv)

theorem typed_frameAddr {D : List V} {p : V} {run : List V} (ht : EvTyped P tk tr f D (.atom (.frameAddr p run))) :
    tk f p = false := ht p (by simp [atomUses])

theorem typed_load {D : List V} {d p : V} {off : ℕ} (ht : EvTyped P tk tr f D (.atom (.load d p off))) :
    tk f p = false := ht

variable {ci : V → ℕ}

theorem alloc_tokVal {e : Ev} (ht : ∃ D, EvTyped P tk tr f D e) : Ev.alloc? (tokVal tk W f σ ci) e = Ev.alloc? σ e := by
  obtain ⟨D, ht⟩ := ht
  cases e with
  | atom a =>
      cases a with
      | hint h =>
          cases h with
          | allocDyn d sz => simp only [Ev.alloc?, tokVal_of_false (typed_hint ht sz (by simp [hintUses]))]
          | _ => rfl
      | _ => rfl
  | _ => rfl

theorem allocDst_tokVal {e : Ev} (ht : ∃ D, EvTyped P tk tr f D e) {d : V} (he : Ev.allocDst? e = some d) :
    tokVal tk W f σ ci d = σ d := by
  obtain ⟨D, ht⟩ := ht
  cases e with
  | atom a =>
      cases a with
      | hint h =>
          cases h with
          | alloc d' n =>
              cases he; exact tokVal_of_false (typed_hint ht _ (by simp [hintUses]))
          | allocDyn d' sz =>
              cases he; exact tokVal_of_false (typed_hint ht _ (by simp [hintUses]))
          | _ => cases he
      | _ => cases he
  | _ => cases he

theorem addr_tokVal {e : Ev} (ht : ∃ D, EvTyped P tk tr f D e) {q : V × V} (he : Ev.addr? e = some q) :
    tokVal tk W f σ ci q.1 = σ q.1 := by
  obtain ⟨D, ht⟩ := ht
  cases e with
  | atom a =>
      cases a with
      | frameAddr p run =>
          cases run with
          | nil => cases he
          | cons r rs => cases he; exact tokVal_of_false (typed_frameAddr ht)
      | _ => cases he
  | _ => cases he

theorem loadAddr_tokVal {e : Ev} (ht : ∃ D, EvTyped P tk tr f D e) :
    Ev.loadAddr? (tokVal tk W f σ ci) e = Ev.loadAddr? σ e := by
  obtain ⟨D, ht⟩ := ht
  cases e with
  | atom a =>
      cases a with
      | load d p off => simp only [Ev.loadAddr?, tokVal_of_false (typed_load ht)]
      | _ => rfl
  | _ => rfl

theorem hintAddrs_tokVal {e : Ev} (ht : ∃ D, EvTyped P tk tr f D e) :
    Ev.hintAddrs (tokVal tk W f σ ci) e = Ev.hintAddrs σ e := by
  obtain ⟨D, ht⟩ := ht
  cases e with
  | atom a =>
      cases a with
      | hint h =>
          have hu := typed_hint ht
          cases h with
          | witness _ d | bits _ _ _ d | bitsExp _ _ d | digitsExp _ _ _ _ _ _ d | windowsExp _ _ _ _ d =>
              cases d with
              | stack _ => rfl
              | heap p off len =>
                  simp only [Ev.hintAddrs, hintDest?, destHeap?, Option.bind_some,
                    tokVal_of_false (hu p (by simp [hintUses, destUses]))]
          | _ => rfl
      | _ => rfl
  | _ => rfl

end Keep


/-! ## Transfers -/

section Trees

variable {rd rd' : Reader}

theorem Dest.words_rd {σ : Val} {d : Dest} (h : ∀ A ∈ d.heapAddrs σ, rd'.read A = rd.read A) :
    d.words rd' σ = d.words rd σ := by
  cases d with
  | stack _ => rfl
  | heap p off len =>
      simp only [Dest.words]
      refine List.map_congr_left fun k hk => ?_
      rw [show rd' ((σ p).limb 0 * addressOfIndex (off + k)) = rd ((σ p).limb 0 * addressOfIndex (off + k)) from
        h _ (List.mem_map.mpr ⟨k, hk, rfl⟩)]

/-- **A hint's exactness reads the memory only at its words.** -/
theorem hint_exact_rd {σ : Val} {h : Hint} (hr : ∀ A ∈ h.heapAddrs σ, rd'.read A = rd.read A) (hx : h.Exact rd σ) :
    h.Exact rd' σ := by
  cases h with
  | bits v start nbits d =>
      have hd := Dest.words_rd (σ := σ) (d := d) hr
      simp only [Hint.Exact] at hx ⊢; rw [hd, hx]
  | bitsExp v nbits d =>
      have hd := Dest.words_rd (σ := σ) (d := d) hr
      obtain ⟨n, h1, h2, h3⟩ := hx; exact ⟨n, h1, h2, by rw [hd, h3]⟩
  | digitsExp v nbits ndigits digitBits start sc d =>
      have hd := Dest.words_rd (σ := σ) (d := d) hr
      obtain ⟨n, st, h1, h2, h3, h4⟩ := hx; exact ⟨n, st, h1, h2, h3, by rw [hd, h4]⟩
  | windowsExp v start width count d =>
      have hd := Dest.words_rd (σ := σ) (d := d) hr
      simp only [Hint.Exact] at hx ⊢; rw [hd, hx]
  | log2Ceil b nbits floor dst =>
      have hd := Dest.words_rd (σ := σ) (d := b) hr
      simp only [Hint.Exact] at hx ⊢; rw [hd, hx]
  | _ => exact hx

theorem atom_pops_retok {f : FnId} {σ : Val} {ci : V → ℕ} {D : List V} {a : Atom}
    (ht : EvTyped P tk tr f D (.atom a)) (hr : ∀ A ∈ (Ev.atom a).plainAddrs (tk f) σ, rd'.read A = rd.read A) :
    a.pops rd' (tokVal tk W f σ ci) = a.pops rd σ := by
  cases a with
  | hint h =>
      cases h with
      | witness st d =>
          have hu := typed_hint ht
          simp only [Atom.pops, Hint.pops]
          rw [Bridge.Dest.words_congr fun v hv => tokVal_of_false (hu v (by simpa [hintUses] using hv)),
            Dest.words_rd (σ := σ) (d := d) hr]
      | _ => rfl
  | _ => rfl

theorem splice_retok {σ σ' : Val} :
    ∀ {es : List Ev} {ks : List (List Pop)}, (∀ a, Ev.atom a ∈ es → a.pops rd' σ' = a.pops rd σ) →
      splice rd' σ' es ks = splice rd σ es ks
  | [], _, _ => rfl
  | .atom a :: es, ks, h => by
      simp only [splice]
      rw [h a List.mem_cons_self, splice_retok fun a' h' => h a' (List.mem_cons_of_mem _ h')]
  | .inK _ :: es, ks, h => by simp only [splice]; exact splice_retok fun a' h' => h a' (List.mem_cons_of_mem _ h')
  | .call .. :: es, ks, h => by
      simp only [splice]; rw [splice_retok fun a' h' => h a' (List.mem_cons_of_mem _ h')]
  | .skip .. :: es, ks, h => by
      simp only [splice]; rw [splice_retok fun a' h' => h a' (List.mem_cons_of_mem _ h')]

theorem filterMap_eq_of {α β : Type} {g g' : α → Option β} {l : List α} (h : ∀ a ∈ l, g' a = g a) :
    l.filterMap g' = l.filterMap g := filterMap_congr' h

/-- **The pass keeps the `HeapBuf`s of the paths.** -/
theorem bufsOk_flow (hTT : TokTyped P tk tr) : ∀ (t : Tree) (pc : List ℕ) (n : ℕ) (H : K → Option ℕ),
    t.BufsOk P → ((t.flow P tk pc n H).t.toTree tk W).BufsOk P := by
  refine Tree.rec_mem (fun f σ bufs kids ih pc n H hb => ?_) (fun f σ pc n H _ => ?_)
  · obtain ⟨ci, kids', he, hf⟩ := flow_toTree_node (P := P) (tk := tk) (W := W) (f := f) (σ := σ) (bufs := bufs)
      (kids := kids) (pc := pc) (n := n) (H := H)
    rw [he]
    rw [Tree.BufsOk] at hb ⊢
    rw [events_tokVal hTT (bufs := bufs) (kids := kids)]
    refine ⟨hb.1.trans (filterMap_eq_of fun e he' => alloc_tokVal (events_typed hTT e he')).symm, ?_⟩
    have h2 := hb.2
    clear he hb
    induction hf with
    | nil => exact h2
    | cons hk _ ihl =>
        obtain ⟨pc', n', H', rfl⟩ := hk
        rw [Tree.BufsOkKids] at h2 ⊢
        exact ⟨ih _ List.mem_cons_self pc' n' H' h2.1, ihl (fun k hk => ih k (List.mem_cons_of_mem _ hk)) h2.2⟩
  · obtain ⟨σ', he⟩ := flow_toTree_phantom (P := P) (tk := tk) (W := W) (f := f) (σ := σ) (pc := pc) (n := n) (H := H)
    rw [he, Tree.BufsOk]; trivial

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-- **The pass keeps the placement.** -/
theorem placed_flow (hTT : TokTyped P tk tr) : ∀ (t : Tree) (pc : List ℕ) (n : ℕ) (H : K → Option ℕ) (p : ℕ × ℕ),
    t.Placed P fs cert p → ((t.flow P tk pc n H).t.toTree tk W).Placed P fs cert p := by
  refine Tree.rec_mem (fun f σ bufs kids ih pc n H p hp => ?_) (fun f σ pc n H p _ => ?_)
  · obtain ⟨ci, kids', he, hf⟩ := flow_toTree_node (P := P) (tk := tk) (W := W) (f := f) (σ := σ) (bufs := bufs)
      (kids := kids) (pc := pc) (n := n) (H := H)
    rw [he]
    rw [placed_node] at hp ⊢
    rw [events_tokVal hTT (bufs := bufs) (kids := kids), map_sz_flowsT fs P.loop hf]
    have hty := events_typed (P := P) (tk := tk) (tr := tr) (f := f) (σ := σ) (bufs := bufs) (kids := kids) hTT
    refine ⟨⟨?_, fun q hq => ?_⟩, ?_⟩
    · rw [← hp.1.1]
      refine List.map_congr_left fun d hd => ?_
      obtain ⟨e, he', hd'⟩ := List.mem_filterMap.mp hd
      exact allocDst_tokVal (hty e he') hd'
    · obtain ⟨e, he', hq'⟩ := List.mem_filterMap.mp hq
      rw [addr_tokVal (hty e he') hq']
      exact hp.1.2 q hq
    · have h2 := hp.2
      clear he hp hty
      generalize kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop)) = ps at h2 ⊢
      induction hf generalizing ps with
      | nil => exact placedKids_nil
      | cons hk _ ihl =>
          obtain ⟨pc', n', H', rfl⟩ := hk
          cases ps with
          | nil => rw [Tree.PlacedKids]; trivial
          | cons q ps =>
              rw [placedKids_cons] at h2 ⊢
              exact ⟨ih _ List.mem_cons_self pc' n' H' q h2.1,
                ihl (fun k hk => ih k (List.mem_cons_of_mem _ hk)) ps h2.2⟩
  · obtain ⟨σ', he⟩ := flow_toTree_phantom (P := P) (tk := tk) (W := W) (f := f) (σ := σ) (pc := pc) (n := n) (H := H)
    rw [he]; exact placed_phantom

/-- **The pass keeps every subtree's data.** -/
theorem data_flow (hTT : TokTyped P tk tr) : ∀ (t : Tree) (pc : List ℕ) (n : ℕ) (H : K → Option ℕ) (p : ℕ × ℕ)
    (i : ℕ), ((t.flow P tk pc n H).t.toTree tk W).Data P fs cert p i ↔ t.Data P fs cert p i := by
  refine Tree.rec_mem (fun f σ bufs kids ih pc n H p i => ?_) (fun f σ pc n H p i => ?_)
  · obtain ⟨ci, kids', he, hf⟩ := flow_toTree_node (P := P) (tk := tk) (W := W) (f := f) (σ := σ) (bufs := bufs)
      (kids := kids) (pc := pc) (n := n) (H := H)
    rw [he, data_node, data_node, events_tokVal hTT (bufs := bufs) (kids := kids), map_sz_flowsT fs P.loop hf]
    refine or_congr_right ?_
    clear he
    generalize kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop)) = ps
    induction hf generalizing ps with
    | nil => exact iff_of_false not_dataKids_nil not_dataKids_nil
    | cons hk _ ihl =>
        obtain ⟨pc', n', H', rfl⟩ := hk
        cases ps with
        | nil => rw [Tree.DataKids, Tree.DataKids]
        | cons q ps =>
            rw [dataKids_cons, dataKids_cons, ih _ List.mem_cons_self pc' n' H' q i,
              ihl (fun k hk => ih k (List.mem_cons_of_mem _ hk)) ps]
  · obtain ⟨σ', he⟩ := flow_toTree_phantom (P := P) (tk := tk) (W := W) (f := f) (σ := σ) (pc := pc) (n := n) (H := H)
    rw [he]; exact iff_of_false data_phantom data_phantom

/-- **The pass keeps the loads' regions.** -/
theorem loadsIn_flow (hTT : TokTyped P tk tr) : ∀ (t : Tree) (pc : List ℕ) (n : ℕ) (H : K → Option ℕ)
    (R : ℕ → Prop) (p : ℕ × ℕ), t.LoadsIn P fs cert R p →
        ((t.flow P tk pc n H).t.toTree tk W).LoadsIn P fs cert R p := by
  refine Tree.rec_mem (fun f σ bufs kids ih pc n H R p hl => ?_) (fun f σ pc n H R p _ => ?_)
  · have hd := data_flow (W := W) fs cert hTT (Tree.node f σ bufs kids) pc n H p
    obtain ⟨ci, kids', he, hf⟩ := flow_toTree_node (P := P) (tk := tk) (W := W) (f := f) (σ := σ) (bufs := bufs)
      (kids := kids) (pc := pc) (n := n) (H := H)
    rw [he] at hd ⊢
    rw [loadsIn_node] at hl ⊢
    have hR : (fun i => (Tree.node f (tokVal tk W f σ ci) bufs kids').Data P fs cert p i ∨ R i) =
        fun i => (Tree.node f σ bufs kids).Data P fs cert p i ∨ R i := funext fun i => propext (or_congr_left (hd i))
    rw [hR, events_tokVal hTT (bufs := bufs) (kids := kids), map_sz_flowsT fs P.loop hf,
      show loadAddrs (tokVal tk W f σ ci) ((Tree.node f σ bufs kids).events P) =
        loadAddrs σ ((Tree.node f σ bufs kids).events P) from
        filterMap_eq_of fun e he' => loadAddr_tokVal (events_typed hTT e he')]
    refine ⟨fun A hA => ?_, ?_⟩
    · obtain ⟨i, hi, h'⟩ := hl.1 A hA
      exact ⟨i, hi, h'.imp_left (hd i).mpr⟩
    have h2 := hl.2
    clear he hl hR hd
    generalize kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop)) = ps at h2 ⊢
    generalize (fun i => (Tree.node f σ bufs kids).Data P fs cert p i ∨ R i) = R' at h2 ⊢
    induction hf generalizing ps with
    | nil => exact loadsInKids_nil
    | cons hk _ ihl =>
        obtain ⟨pc', n', H', rfl⟩ := hk
        cases ps with
        | nil => rw [Tree.LoadsInKids]; trivial
        | cons q ps =>
            rw [loadsInKids_cons] at h2 ⊢
            exact ⟨ih _ List.mem_cons_self pc' n' H' R' q h2.1,
              ihl (fun k hk => ih k (List.mem_cons_of_mem _ hk)) ps h2.2⟩
  · obtain ⟨σ', he⟩ := flow_toTree_phantom (P := P) (tk := tk) (W := W) (f := f) (σ := σ) (pc := pc) (n := n) (H := H)
    rw [he]; exact loadsIn_phantom

/-- **The pass keeps the heap hints' regions.** -/
theorem hintsIn_flow (hTT : TokTyped P tk tr) : ∀ (t : Tree) (pc : List ℕ) (n : ℕ) (H : K → Option ℕ)
    (R : ℕ → Prop) (p : ℕ × ℕ), t.HintsIn P fs cert R p →
        ((t.flow P tk pc n H).t.toTree tk W).HintsIn P fs cert R p := by
  refine Tree.rec_mem (fun f σ bufs kids ih pc n H R p hl => ?_) (fun f σ pc n H R p _ => ?_)
  · have hd := data_flow (W := W) fs cert hTT (Tree.node f σ bufs kids) pc n H p
    obtain ⟨ci, kids', he, hf⟩ := flow_toTree_node (P := P) (tk := tk) (W := W) (f := f) (σ := σ) (bufs := bufs)
      (kids := kids) (pc := pc) (n := n) (H := H)
    rw [he] at hd ⊢
    rw [hintsIn_node] at hl ⊢
    have hR : (fun i => (Tree.node f (tokVal tk W f σ ci) bufs kids').Data P fs cert p i ∨ R i) =
        fun i => (Tree.node f σ bufs kids).Data P fs cert p i ∨ R i := funext fun i => propext (or_congr_left (hd i))
    rw [hR, events_tokVal hTT (bufs := bufs) (kids := kids), map_sz_flowsT fs P.loop hf,
      show heapHintAddrs (tokVal tk W f σ ci) ((Tree.node f σ bufs kids).events P) =
        heapHintAddrs σ ((Tree.node f σ bufs kids).events P) from
        List.flatMap_congr fun e he' => hintAddrs_tokVal (events_typed hTT e he')]
    refine ⟨fun A hA => ?_, ?_⟩
    · obtain ⟨i, hi, h'⟩ := hl.1 A hA
      exact ⟨i, hi, h'.imp_left (hd i).mpr⟩
    have h2 := hl.2
    clear he hl hR hd
    generalize kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop)) = ps at h2 ⊢
    generalize (fun i => (Tree.node f σ bufs kids).Data P fs cert p i ∨ R i) = R' at h2 ⊢
    induction hf generalizing ps with
    | nil => exact hintsInKids_nil
    | cons hk _ ihl =>
        obtain ⟨pc', n', H', rfl⟩ := hk
        cases ps with
        | nil => rw [Tree.HintsInKids]; trivial
        | cons q ps =>
            rw [hintsInKids_cons] at h2 ⊢
            exact ⟨ih _ List.mem_cons_self pc' n' H' R' q h2.1,
              ihl (fun k hk => ih k (List.mem_cons_of_mem _ hk)) ps h2.2⟩
  · obtain ⟨σ', he⟩ := flow_toTree_phantom (P := P) (tk := tk) (W := W) (f := f) (σ := σ) (pc := pc) (n := n) (H := H)
    rw [he]; exact hintsIn_phantom

/-- **The pass keeps the hints' exactness** on a reader agreeing where the paths read but by token loads. -/
theorem every_exactAt_flow (hTT : TokTyped P tk tr) : ∀ (t : Tree) (pc : List ℕ) (n : ℕ) (H : K → Option ℕ),
    (∀ A ∈ t.plainAddrs P tk, rd'.read A = rd.read A) → t.Every (ExactAt P rd) →
      ((t.flow P tk pc n H).t.toTree tk W).Every (ExactAt P rd') := by
  refine Tree.rec_mem (fun f σ bufs kids ih pc n H hr hx => ?_) (fun f σ pc n H _ _ => ?_)
  · obtain ⟨ci, kids', he, hf⟩ := flow_toTree_node (P := P) (tk := tk) (W := W) (f := f) (σ := σ) (bufs := bufs)
      (kids := kids) (pc := pc) (n := n) (H := H)
    rw [he]
    rw [Tree.every_node] at hx ⊢
    have hev : (Tree.node f σ bufs kids).events P = (Tree.node f σ [] []).events P := rfl
    refine ⟨fun e he' => ?_, ?_⟩
    · rw [events_tokVal hTT (bufs := []) (kids := [])] at he'
      have hty := events_typed (P := P) (tk := tk) (tr := tr) (f := f) (σ := σ) (bufs := []) (kids := []) hTT e he'
      have hx1 := hx.1 e he'
      cases e with
      | atom a =>
          cases a with
          | hint h =>
              obtain ⟨D, ht⟩ := hty
              have hx2 : h.Exact rd' σ := hint_exact_rd (fun A hA => hr A (by
                rw [Tree.plainAddrs]
                exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨Ev.atom (.hint h), by rw [hev]; exact he', hA⟩)))
                hx1
              exact Bridge.Hint.Exact.congr (fun v hv => tokVal_of_false (typed_hint ht v hv)) hx2
          | _ => trivial
      | _ => trivial
    · have h2 := hx.2
      have hrK : ∀ k ∈ kids, ∀ A ∈ k.plainAddrs P tk, rd'.read A = rd.read A := fun k hk A hA =>
        hr A (by rw [Tree.plainAddrs]; exact List.mem_append_right _ (mem_plainAddrsKids hk hA))
      clear he hx hr hev
      induction hf with
      | nil => exact h2
      | cons hk _ ihl =>
          obtain ⟨pc', n', H', rfl⟩ := hk
          rw [Tree.EveryKids] at h2 ⊢
          exact ⟨ih _ List.mem_cons_self pc' n' H' (hrK _ List.mem_cons_self) h2.1,
            ihl (fun k hk => ih k (List.mem_cons_of_mem _ hk)) h2.2 (fun k hk => hrK k (List.mem_cons_of_mem _ hk))⟩
  · obtain ⟨σ', he⟩ := flow_toTree_phantom (P := P) (tk := tk) (W := W) (f := f) (σ := σ) (pc := pc) (n := n) (H := H)
    rw [he]; exact Tree.every_phantom

/-- **The pass keeps the pops** on a reader agreeing where the paths read but by token loads. -/
theorem pops_flow (hTT : TokTyped P tk tr) : ∀ (t : Tree) (pc : List ℕ) (n : ℕ) (H : K → Option ℕ),
    (∀ A ∈ t.plainAddrs P tk, rd'.read A = rd.read A) →
      ((t.flow P tk pc n H).t.toTree tk W).pops P rd' = t.pops P rd := by
  refine Tree.rec_mem (fun f σ bufs kids ih pc n H hr => ?_) (fun f σ pc n H _ => ?_)
  · obtain ⟨ci, kids', he, hf⟩ := flow_toTree_node (P := P) (tk := tk) (W := W) (f := f) (σ := σ) (bufs := bufs)
      (kids := kids) (pc := pc) (n := n) (H := H)
    rw [he, Tree.pops, Tree.pops, events_tokVal hTT (bufs := bufs) (kids := kids)]
    have hk : Tree.popsKids P rd' kids' = Tree.popsKids P rd kids := by
      have hrK : ∀ k ∈ kids, ∀ A ∈ k.plainAddrs P tk, rd'.read A = rd.read A := fun k hk A hA =>
        hr A (by rw [Tree.plainAddrs]; exact List.mem_append_right _ (mem_plainAddrsKids hk hA))
      clear he hr
      induction hf with
      | nil => rw [Tree.popsKids, Tree.popsKids]
      | cons hk _ ihl =>
          obtain ⟨pc', n', H', rfl⟩ := hk
          rw [Tree.popsKids, Tree.popsKids, ih _ List.mem_cons_self pc' n' H' (hrK _ List.mem_cons_self),
            ihl (fun k hk => ih k (List.mem_cons_of_mem _ hk)) (fun k hk => hrK k (List.mem_cons_of_mem _ hk))]
    rw [hk]
    refine splice_retok fun a ha => ?_
    obtain ⟨D, ht⟩ := events_typed (P := P) (tk := tk) (tr := tr) (f := f) (σ := σ) (bufs := bufs)
      (kids := kids) hTT _ ha
    exact atom_pops_retok ht fun A hA => hr A (by
      rw [Tree.plainAddrs]; exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, ha, hA⟩))
  · obtain ⟨σ', he⟩ := flow_toTree_phantom (P := P) (tk := tk) (W := W) (f := f) (σ := σ) (pc := pc) (n := n) (H := H)
    rw [he, Tree.pops, Tree.pops]


/-! ## At the root -/

theorem retokRd_plain {t : Tree} (hok : t.TokHeapOk P tk) :
    ∀ A ∈ t.plainAddrs P tk, (retokRd W (t.retokOut P tk).H rd).read A = rd.read A :=
  fun A hA => retokRd_none (hok.2 A hA)

theorem bufsOk_retok (hTT : TokTyped P tk tr) {t : Tree} (h : t.BufsOk P) : (t.retok P tk W).BufsOk P :=
  bufsOk_flow hTT t _ _ _ h

theorem placed_retok (hTT : TokTyped P tk tr) {t : Tree} {p : ℕ × ℕ} (h : t.Placed P fs cert p) :
    (t.retok P tk W).Placed P fs cert p :=
  placed_flow fs cert hTT t _ _ _ p h

theorem loadsIn_retok (hTT : TokTyped P tk tr) {t : Tree} {R : ℕ → Prop} {p : ℕ × ℕ}
    (h : t.LoadsIn P fs cert R p) : (t.retok P tk W).LoadsIn P fs cert R p :=
  loadsIn_flow fs cert hTT t _ _ _ R p h

theorem hintsIn_retok (hTT : TokTyped P tk tr) {t : Tree} {R : ℕ → Prop} {p : ℕ × ℕ}
    (h : t.HintsIn P fs cert R p) : (t.retok P tk W).HintsIn P fs cert R p :=
  hintsIn_flow fs cert hTT t _ _ _ R p h

/-- **The re-tokened tree is exact** on the re-tokened reader. -/
theorem every_exactAt_retok (hTT : TokTyped P tk tr) {t : Tree} (hok : t.TokHeapOk P tk)
    (h : t.Every (ExactAt P rd)) : (t.retok P tk W).Every (ExactAt P (retokRd W (t.retokOut P tk).H rd)) :=
  every_exactAt_flow hTT t _ _ _ (retokRd_plain hok) h

/-- **The re-tokened tree pops what the tree pops**, on the re-tokened reader. -/
theorem pops_retok (hTT : TokTyped P tk tr) {t : Tree} (hok : t.TokHeapOk P tk) :
    (t.retok P tk W).pops P (retokRd W (t.retokOut P tk).H rd) = t.pops P rd :=
  pops_flow hTT t _ _ _ (retokRd_plain hok)

end Trees

end

end LeanVM.Guest.Memory
