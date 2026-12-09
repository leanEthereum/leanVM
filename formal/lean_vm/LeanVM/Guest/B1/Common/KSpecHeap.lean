/-
  LeanVM.Guest.B1.Common.KSpecHeap

  Spec decorations over the heaps extending given partial heaps: their form for a subtree, and node by node for a
  tree whose tokens cross no node but through the heap.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKSpecDefs
public import LeanVM.Guest.Memory.RetokOwner
public import LeanVM.Guest.B2C.ShareFacts
public import LeanVM.Guest.Bridge.Pair
public import LeanVM.Guest.B1.Main.KidsT

/-!
# Decorations over partial heaps

`Tree.KSpecHs P tk L IO t`: every total heap holding each state of `L` at its address decorates `t`, whatever the
states of its token parameters and returns meeting `IO`. `Tree.KSpecOwn P tk IO t`: such a list, at addresses `t`
accesses as tokens (`Tree.accs`). A list agreeing with itself where its addresses meet has a heap holding it
(`heap_of_list`).

`NodeKH P tk H f σ`: a node decorated on its own over the heap `H`: no token parameter or returned token, a copy of
a token of its source's state, a token load of the state `H` gives its address. A valid tree every node of which is
`NodeKH` is decorated over `H` (`Tree.KSpec.of_localH`): a loop of a function whose tokens pass from iteration to
iteration through its owner's buffer, say.

`mem_accs_of_load`: a token load of a node of a tree is one of the tree's accesses. `tokLoads`, `tokCopies`: a
body's token loads and copies, every one on a path among them (`mem_tokLoads`, `mem_tokCopies`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.EndExec

@[expose] public section

/-- **Decorated over every heap holding the states `L` at their addresses**, from the states of its token
parameters and returns meeting `IO`. -/
def Tree.KSpecHs (P : Core.Program) (tk : FnId → V → Bool) (L : List (K × KeccakState))
    (IO : (ℕ → KeccakState) → (ℕ → KeccakState) → Prop) (t : Tree) : Prop :=
  ∀ H : K → KeccakState, (∀ q ∈ L, H q.1 = q.2) → ∃ d, ∀ ins outs, IO ins outs → t.KSpec P tk H d ins outs

/-- **Decorated over every heap holding given states at addresses it accesses as tokens.** -/
def Tree.KSpecOwn (P : Core.Program) (tk : FnId → V → Bool) (IO : (ℕ → KeccakState) → (ℕ → KeccakState) → Prop)
    (t : Tree) : Prop :=
  ∃ L : List (K × KeccakState), (∀ q ∈ L, ∃ b, (b, q.1) ∈ t.accs P tk) ∧ t.KSpecHs P tk L IO

/-- **A node decorated on its own over the heap `H`**: a state for each token value making the node `KNode`
without free entries, no parameter or returned value a token value, a copy of a token of its source's state, a token
load of the state `H` gives its address. -/
def NodeKH (P : Core.Program) (tk : FnId → V → Bool) (H : K → KeccakState) (f : FnId) (σ : Val) : Prop :=
  ∃ sp : V → KeccakState, KNode P tk f σ sp [] ∧ ∀ fn es vs, P.find? f = some fn → walk σ fn.body = .ret es vs →
    (∀ p ∈ fn.params, tk f p = false) ∧ (∀ p ∈ vs, tk f p = false) ∧
    (∀ x y, Ev.atom (.copy x y) ∈ es → tk f x = true → sp x = sp y) ∧
    (∀ x p off, Ev.atom (.load x p off) ∈ es → tk f x = true → sp x = H ((σ p).limb 0 * addressOfIndex off))

variable {P : Core.Program} {tk : FnId → V → Bool} {H : K → KeccakState} {rdm : Reader}

mutual
/-- **A valid tree whose nodes are decorated on their own over `H` is decorated over `H`**, whatever the states of
its parameters and returns. -/
theorem Tree.KSpec.of_localH : ∀ (t : Tree) {args rets : List E}, t.Valid P rdm args rets →
    t.Every (NodeKH P tk H) → ∃ d, ∀ ins outs, t.KSpec P tk H d ins outs
  | .node f σ b ks, _, _, ⟨fn, hf, _, es, vs, hw, _, _, hkv⟩, hE => by
    rw [Tree.every_node] at hE
    obtain ⟨⟨sp, hn, hl⟩, hk⟩ := hE
    obtain ⟨hp, hr, hc, hld⟩ := hl fn es vs hf hw
    obtain ⟨ds, hds⟩ := Tree.KSpec.of_localHKids (calls es) ks hkv hk
    refine ⟨.node sp [] ds, fun ins outs => ?_⟩
    rw [Tree.KSpec]
    refine ⟨hn, fn, es, vs, hf, hw, fun i p hi ht => ?_, fun i p hi ht => ?_, hc, hld, hds sp⟩
    · rw [hp p (List.mem_of_getElem? hi)] at ht; cases ht
    · rw [hr p (List.mem_of_getElem? hi)] at ht; cases ht
  | .phantom .., _, _, hv, _ => hv.elim

/-- `Tree.KSpec.of_localH` of the callees, whatever their caller's states. -/
theorem Tree.KSpec.of_localHKids {σ : Val} : ∀ (cs : List Call) (ks : List Tree), Tree.KidsValid P rdm σ cs ks →
    Tree.EveryKids (NodeKH P tk H) ks → ∃ ds, ∀ sp, Tree.KSpecKids P tk H sp cs ks ds
  | [], [], _, _ => ⟨[], fun _ => by rw [Tree.KSpecKids]; trivial⟩
  | c :: cs, k :: ks, ⟨_, hkv, hv⟩, hE => by
    rw [Tree.EveryKids] at hE
    obtain ⟨ds, hds⟩ := Tree.KSpec.of_localHKids cs ks hv hE.2
    by_cases ht : c.taken = true
    · simp only [ht, ↓reduceIte] at hkv
      obtain ⟨d, hd⟩ := Tree.KSpec.of_localH k hkv hE.1
      exact ⟨d :: ds, fun sp => by rw [Tree.KSpecKids]; exact ⟨fun _ => hd _ _, hds sp⟩⟩
    · exact ⟨KDec.none :: ds, fun sp => by rw [Tree.KSpecKids]; exact ⟨fun h => absurd h ht, hds sp⟩⟩
  | [], _ :: _, hv, _ => hv.elim
  | _ :: _, [], hv, _ => hv.elim
end

/-- **A list of states agreeing where its addresses meet has a heap holding it.** -/
theorem heap_of_list : ∀ (L : List (K × KeccakState)), (∀ q ∈ L, ∀ q' ∈ L, q.1 = q'.1 → q.2 = q'.2) →
    ∃ H : K → KeccakState, ∀ q ∈ L, H q.1 = q.2
  | [], _ => ⟨fun _ => zeroState, fun _ h => (List.not_mem_nil h).elim⟩
  | q0 :: L, h => by
    obtain ⟨H, hH⟩ := heap_of_list L fun q hq q' hq' => h q (List.mem_cons_of_mem _ hq) q' (List.mem_cons_of_mem _ hq')
    classical
    refine ⟨fun A => if A = q0.1 then q0.2 else H A, fun q hq => ?_⟩
    by_cases e : q.1 = q0.1
    · simp only [e, ↓reduceIte]
      exact (h q hq q0 List.mem_cons_self e).symm
    · simp only [e, ↓reduceIte]
      rcases List.mem_cons.mp hq with rfl | hq
      · exact absurd rfl e
      · exact hH q hq

/-! ## A body's token loads and copies -/

/-- A body's token loads: destination, pointer, offset. -/
def tokLoads (tk : V → Bool) (ss : List Stmt) : List (V × V × ℕ) :=
  (B2C.lAtoms ss).filterMap fun a => match a with
    | .load x p off => if tk x then some (x, p, off) else none
    | _ => none

/-- A body's token copies: destination, source. -/
def tokCopies (tk : V → Bool) (ss : List Stmt) : List (V × V) :=
  (B2C.lAtoms ss).filterMap fun a => match a with
    | .copy x y => if tk x then some (x, y) else none
    | _ => none

theorem mem_tokLoads {tk' : V → Bool} {σ : Val} {ss : List Stmt} {es : List Ev} {vs : List V}
    (hw : walk σ ss = .ret es vs) {x p : V} {off : ℕ} (h : Ev.atom (.load x p off) ∈ es) (ht : tk' x = true) :
    (x, p, off) ∈ tokLoads tk' ss := by
  have ha : Atom.load x p off ∈ B2C.lAtoms ss := B2C.walk_atoms ss (by rw [hw]; exact h)
  exact List.mem_filterMap.mpr ⟨_, ha, by simp [ht]⟩

theorem mem_tokCopies {tk' : V → Bool} {σ : Val} {ss : List Stmt} {es : List Ev} {vs : List V}
    (hw : walk σ ss = .ret es vs) {x y : V} (h : Ev.atom (.copy x y) ∈ es) (ht : tk' x = true) :
    (x, y) ∈ tokCopies tk' ss := by
  have ha : Atom.copy x y ∈ B2C.lAtoms ss := B2C.walk_atoms ss (by rw [hw]; exact h)
  exact List.mem_filterMap.mpr ⟨_, ha, by simp [ht]⟩

/-! ## Accesses of loads -/

/-- A token load among a node's events is one of its accesses. -/
theorem mem_evAccs_load {f : FnId} {σ : Val} {d p : V} {off : ℕ} (htk : tk f d = true) :
    ∀ (es : List Ev) (D : List V) (ks : List (List TokAcc)), Ev.atom (.load d p off) ∈ es →
      ∃ b, (b, ldAddr σ p off) ∈ evAccs tk f σ D es ks
  | e :: es, D, ks, h => by
    rw [evAccs]
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨decide (d ∈ D), List.mem_append_left _ ?_⟩
      simp [evAcc, htk]
    · obtain ⟨b, hb⟩ := mem_evAccs_load htk es (D ++ evDefs (tk f) D e) (evAcc tk f σ D e ks).2 h
      exact ⟨b, List.mem_append_right _ hb⟩

/-- **A token load of a node of a valid tree is one of the tree's accesses.** -/
theorem mem_accs_of_load {rd : Reader} {t : Tree} {args rets : List E} (hv : t.Valid P rd args rets) {g : FnId}
    {σ : Val} {bufs : List ℕ} {kids : List Tree} (hs : Tree.Sub (.node g σ bufs kids) t) {fn : Fn}
    (hf : P.find? g = some fn) {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) {d p : V} {off : ℕ}
    (hl : Ev.atom (.load d p off) ∈ es) (htk : tk g d = true) : ∃ b, (b, ldAddr σ p off) ∈ t.accs P tk := by
  obtain ⟨L1, L2, e⟩ := accs_sub (tk := tk) hs hv
  have hev : (Tree.node g σ bufs kids).events P = es := events_node hf hw
  obtain ⟨b, hb⟩ := mem_evAccs_load (σ := σ) htk es ((((P.find? g).map Fn.params).getD []).filter (tk g))
    (Tree.accsKids P tk kids) hl
  refine ⟨b, ?_⟩
  rw [e]
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  rw [Tree.accs, hev]
  exact hb

/-- **A spine token load of a valid node is one of its accesses.** -/
theorem mem_accs_of_spine {rd : Reader} {g : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {args rets : List E}
    (hv : (Tree.node g σ bufs kids).Valid P rd args rets) {fn : Fn} (hf : P.find? g = some fn) {d p : V} {off : ℕ}
    (hs : (Bridge.spine fn.body).contains (.load d p off) = true) (htk : tk g d = true) :
    ∃ b, (b, (σ p).limb 0 * addressOfIndex off) ∈ (Tree.node g σ bufs kids).accs P tk := by
  obtain ⟨fn', hf', -, es, vs, hw, -, -, -⟩ := id hv
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  exact mem_accs_of_load hv .refl hf hw (Bridge.spine_on_path _ hw _ (List.contains_iff_mem.mp hs)) htk

/-- **The callees decorated over `H`**, each entered one by its predicate, whatever their caller's states. -/
theorem kspecKids_of_kidsT {rd : Reader} {σ : Val} {Tk : Tree → Prop} :
    ∀ (cs : List Call) (Ts : List (Tree → Prop)) (ks : List Tree), Tree.KidsValid P rd σ cs ks →
      KidsT cs Ts ks → cs.length ≤ Ts.length → (∀ T ∈ Ts, T = Tk) →
      (∀ c ∈ cs, c.taken = true → ∀ k, k.name = c.f → k.Valid P rd (c.args.map σ) (c.rets.map σ) → Tk k →
        ∃ d, ∀ ins outs, k.KSpec P tk H d ins outs) →
      ∃ ds, ∀ sp, Tree.KSpecKids P tk H sp cs ks ds
  | [], _, [], _, _, _, _, _ => ⟨[], fun _ => by rw [Tree.KSpecKids]; trivial⟩
  | c :: cs, T :: Ts, k :: ks, ⟨hn, hkv, hv⟩, ⟨hT, hTs⟩, hl, hTk, hk => by
    obtain ⟨ds, hds⟩ := kspecKids_of_kidsT cs Ts ks hv hTs (by simpa using hl)
      (fun T' h => hTk T' (List.mem_cons_of_mem _ h)) fun c' h => hk c' (List.mem_cons_of_mem _ h)
    by_cases ht : c.taken = true
    · simp only [ht, ↓reduceIte] at hkv
      obtain ⟨d, hd⟩ := hk c List.mem_cons_self ht k hn hkv (hTk T List.mem_cons_self ▸ hT ht)
      exact ⟨d :: ds, fun sp => by rw [Tree.KSpecKids]; exact ⟨fun _ => hd _ _, hds sp⟩⟩
    · exact ⟨KDec.none :: ds, fun sp => by rw [Tree.KSpecKids]; exact ⟨fun h => absurd h ht, hds sp⟩⟩
  | _ :: _, [], _, _, _, hl, _, _ => by simp at hl
  | [], _, _ :: _, hv, _, _, _, _ => hv.elim
  | _ :: _, _ :: _, [], hv, _, _, _, _ => hv.elim

/-- A parameter is none of its function's temporaries. -/
theorem not_temps_of_param {f : FnId} {fn : Fn} (hfr : P.Fresh) (hf : P.find? f = some fn) {v : V}
    (hv : v ∈ fn.params) : v ∉ P.temps f := by
  intro ht
  rw [Program.temps, hf] at ht
  exact ((hfr fn (List.mem_of_find?_eq_some hf)).2 v ht).2 hv

/-- **The callees decorated over every heap holding their lists** and meeting `G`, each entered one by its
predicate: their lists concatenated, each at addresses its callee accesses. -/
theorem kspecKids_own {rd : Reader} {σ : Val} {sp : V → KeccakState} {G : (K → KeccakState) → Prop} :
    ∀ (cs : List Call) (Ts : List (Tree → Prop)) (ks : List Tree), Tree.KidsValid P rd σ cs ks →
      KidsT cs Ts ks → cs.length ≤ Ts.length →
      (∀ (i : ℕ) (c : Call) (T : Tree → Prop), cs[i]? = some c → Ts[i]? = some T → c.taken = true →
        ∀ k : Tree, k.name = c.f →
        k.Valid P rd (c.args.map σ) (c.rets.map σ) → T k →
        ∃ L : List (K × KeccakState), (∀ q ∈ L, ∃ b, (b, q.1) ∈ k.accs P tk) ∧
          ∀ H : K → KeccakState, G H → (∀ q ∈ L, H q.1 = q.2) →
            ∃ d, k.KSpec P tk H d (spAt sp c.args) (spAt sp c.rets)) →
      ∃ L : List (K × KeccakState), (∀ q ∈ L, ∃ k ∈ ks, ∃ b, (b, q.1) ∈ k.accs P tk) ∧
        ∀ H : K → KeccakState, G H → (∀ q ∈ L, H q.1 = q.2) → ∃ ds, Tree.KSpecKids P tk H sp cs ks ds
  | [], _, [], _, _, _, _ =>
    ⟨[], fun _ h => (List.not_mem_nil h).elim, fun _ _ _ => ⟨[], by rw [Tree.KSpecKids]; trivial⟩⟩
  | c :: cs, T :: Ts, k :: ks, ⟨hn, hkv, hv⟩, ⟨hT, hTs⟩, hl, hk => by
    obtain ⟨L, hsup, hd⟩ := kspecKids_own cs Ts ks hv hTs (by simpa using hl)
      fun i c' T' hc hT' => hk (i + 1) c' T' (by simpa using hc) (by simpa using hT')
    by_cases ht : c.taken = true
    · simp only [ht, ↓reduceIte] at hkv
      obtain ⟨L0, hsup0, hd0⟩ := hk 0 c T rfl rfl ht k hn hkv (hT ht)
      refine ⟨L0 ++ L, fun q hq => ?_, fun H hG hH => ?_⟩
      · rcases List.mem_append.mp hq with hq | hq
        · obtain ⟨b, hb⟩ := hsup0 q hq
          exact ⟨k, List.mem_cons_self, b, hb⟩
        · obtain ⟨k', hk', hb⟩ := hsup q hq
          exact ⟨k', List.mem_cons_of_mem _ hk', hb⟩
      · obtain ⟨d, hd'⟩ := hd0 H hG fun q hq => hH q (List.mem_append_left _ hq)
        obtain ⟨ds, hds⟩ := hd H hG fun q hq => hH q (List.mem_append_right _ hq)
        exact ⟨d :: ds, by rw [Tree.KSpecKids]; exact ⟨fun _ => hd', hds⟩⟩
    · refine ⟨L, fun q hq => ?_, fun H hG hH => ?_⟩
      · obtain ⟨k', hk', hb⟩ := hsup q hq
        exact ⟨k', List.mem_cons_of_mem _ hk', hb⟩
      · obtain ⟨ds, hds⟩ := hd H hG hH
        exact ⟨KDec.none :: ds, by rw [Tree.KSpecKids]; exact ⟨fun h => absurd h ht, hds⟩⟩
  | _ :: _, [], _, _, _, hl, _ => by simp at hl
  | [], _, _ :: _, hv, _, _, _ => hv.elim
  | _ :: _, _ :: _, [], hv, _, _, _ => hv.elim

/-- **An entered callee by its index**: its tree, valid on its call's words, of its predicate. -/
theorem kids_get {rd : Reader} {σ : Val} : ∀ (cs : List Call) (Ts : List (Tree → Prop)) (ks : List Tree) (i : ℕ)
    (c : Call) (T : Tree → Prop), Tree.KidsValid P rd σ cs ks → KidsT cs Ts ks → cs[i]? = some c → Ts[i]? = some T →
    c.taken = true → ∃ k, ks[i]? = some k ∧ k.name = c.f ∧ k.Valid P rd (c.args.map σ) (c.rets.map σ) ∧ T k
  | c0 :: cs, T0 :: Ts, k :: ks, 0, c, T, ⟨hn, hkv, _⟩, ⟨hT, _⟩, hc, hT', ht => by
    cases Option.some.inj hc
    cases Option.some.inj hT'
    simp only [ht, ↓reduceIte] at hkv
    exact ⟨k, rfl, hn, hkv, hT ht⟩
  | _ :: cs, _ :: Ts, _ :: ks, i + 1, c, T, ⟨_, _, hv⟩, ⟨_, hTs⟩, hc, hT', ht =>
    kids_get cs Ts ks i c T hv hTs (by simpa using hc) (by simpa using hT') ht
  | [], _, _, _, _, _, _, _, hc, _, _ => by simp at hc
  | _ :: _, [], _, _, _, _, _, _, _, hT', _ => by simp at hT'
  | _ :: _, _ :: _, [], _, _, _, hv, _, _, _, _ => hv.elim

/-- **A valid node's parameter** holds its argument. -/
theorem val_of_valid_param {rd : Reader} {t : Tree} {args rets : List E} (hv : t.Valid P rd args rets) {g : FnId}
    (hn : t.name = g) {fn : Fn} (hf : P.find? g = some fn) {j : ℕ} {v : V} {a : E} (hp : fn.params[j]? = some v)
    (ha : args[j]? = some a) : t.val v = a := by
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs kids =>
    obtain ⟨fn', hf', hpm, -⟩ := hv
    simp only [Tree.name] at hn
    subst hn
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    have := congrArg (·[j]?) hpm
    simp only [List.getElem?_map, hp, ha, Option.map_some, Option.some.injEq] at this
    exact this

end

end LeanVM.Guest.Memory
