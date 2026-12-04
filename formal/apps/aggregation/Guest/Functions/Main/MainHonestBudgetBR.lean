/-
  Guest.Functions.Main.MainHonestBudgetBR

  `main`'s completeness on a node's honest run within its words, its callees' trees popping given entries: the families whose pops follow from their honest trees (route S), the others (route R) given with their pops.
-/

module

public import Guest.Functions.Main.MainHonestBudgetB
public import Guest.Data.NameStrings
public import Guest.Functions.Main.MainHonestBR
public import Guest.Functions.Main.MainPops
public import Guest.Functions.Main.MainNoWit

/-!
# `main`'s callees' entries

* `PopsOf rd σ cs Ts pss`: each entered call's valid tree satisfying its predicate pops its entries, stream by stream, a skipped call's are `[]`; `popsKids_of_popsOf`: then the callees pop `pss`, each stream by stream; `spliceS_sameStreams`: a skeleton splices such entries stream by stream.
* `mainKidPopsR m q rd`: `mainKidPops` at `q`'s entries, a loop not entered popping `[]`, `exponent_tables` and `statement_digest` `[]` (no witness hint); `main_popsOf`: `main`'s calls at a valuation with its honest values pop them.
* `main_tree_popsR`: a valid node of `main` whose callees' trees satisfy `mTsR m (p.withPops q)` pops `mainOwnPops` at them, stream by stream.
* `mTsR_imp`, `kidsT_imp`: the predicates `p.withPops q` imply `p`'s.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-- **A call's entries**: its valid tree satisfying `T`, when entered, pops `p`, stream by stream; `p` is `[]` when
skipped. -/
def PopOk (rd : Reader) (σ : Val) (c : Call) (T : Tree → Prop) (p : List Pop) : Prop :=
  (c.taken = true → ∀ t : Tree, t.name = c.f → t.Valid coreProgram rd (c.args.map σ) (c.rets.map σ) → T t →
    SameStreams (t.pops coreProgram rd) p) ∧ (c.taken = false → p = [])

/-- **Each call's entries** (`PopOk`). -/
def PopsOf (rd : Reader) (σ : Val) : List Call → List (Tree → Prop) → List (List Pop) → Prop
  | c :: cs, T :: Ts, p :: pss => PopOk rd σ c T p ∧ PopsOf rd σ cs Ts pss
  | [], [], [] => True
  | _, _, _ => False

variable {rd : Reader} {σ : Val}

theorem PopsOf.append : ∀ {cs Ts pss cs' Ts' pss'}, PopsOf rd σ cs Ts pss → PopsOf rd σ cs' Ts' pss' →
    PopsOf rd σ (cs ++ cs') (Ts ++ Ts') (pss ++ pss')
  | [], [], [], _, _, _, _, h => h
  | _ :: _, _ :: _, _ :: _, _, _, _, ⟨h, hs⟩, h' => ⟨h, hs.append h'⟩
  | [], _ :: _, _, _, _, _, h, _ | [], [], _ :: _, _, _, _, h, _ | _ :: _, [], _, _, _, _, h, _
  | _ :: _, _ :: _, [], _, _, _, h, _ => h.elim

/-- **The callees pop their entries**, stream by stream. -/
theorem popsKids_of_popsOf : ∀ {cs : List Call} {Ts : List (Tree → Prop)} {pss : List (List Pop)} {ks : List Tree},
    Tree.KidsValid coreProgram rd σ cs ks → KidsT cs Ts ks → PopsOf rd σ cs Ts pss →
    List.Forall₂ SameStreams (Tree.popsKids coreProgram rd ks) pss
  | [], [], [], [], _, _, _ => by rw [Tree.popsKids]; exact .nil
  | c :: cs, T :: Ts, p :: pss, k :: ks, ⟨hn, hc, hv⟩, hT, ⟨⟨h1, h2⟩, ho⟩ => by
      rw [Tree.popsKids]
      refine .cons ?_ (popsKids_of_popsOf hv hT.2 ho)
      by_cases ht : c.taken = true
      · rw [ite_eq_left ht] at hc
        exact h1 ht k hn hc (hT.1 ht)
      · rw [ite_eq_right ht] at hc
        obtain ⟨⟨f, σ', rfl⟩, -⟩ := hc
        rw [h2 (by simpa using ht), Tree.pops]
        exact SameStreams.refl _
  | [], _, _, _ :: _, h, _, _ | _ :: _, _, _, [], h, _, _ => h.elim
  | [], _ :: _, _, [], _, _, h | [], [], _ :: _, [], _, _, h | _ :: _, [], _, _ :: _, _, _, h
  | _ :: _, _ :: _, [], _ :: _, _, _, h => h.elim

/-- `main`'s callees' entries at `q`'s, a loop not entered popping `[]`. -/
def mainKidPopsR (m : MainIn) (q : MainPops) (rd : Reader) : List (List Pop) :=
  mainKidPops m [] (q.px rd) (q.ps rd) (if m.nxd = 0 then [] else q.p0 rd) (if m.nsd = 0 then [] else q.p1 rd)
    (if m.nrx = 0 then [] else q.p2 rd) (if m.nrs = 0 then [] else q.p3 rd) (q.pd rd)
    (if m.nc = 0 then [] else q.p5 rd) (q.pa rd) []

theorem popOk_true {c : Call} {T : Tree → Prop} {p : List Pop} (hc : c.taken = true)
    (h : ∀ t : Tree, T t → t.pops coreProgram rd = p) : PopOk rd σ c T p :=
  ⟨fun _ t _ _ hT => SameStreams.of_eq (h t hT), fun h' => by rw [hc] at h'; cases h'⟩

theorem popOk_noWit {c : Call} {T : Tree → Prop} (hg : NoWitG c.f) : PopOk rd σ c T [] :=
  ⟨fun _ _ hn hv _ => SameStreams.of_eq (pops_nil_of_noWitness hg hv hn rd), fun _ => rfl⟩

/-- A loop entered when its count is not zero, its tree popping `p` stream by stream. -/
theorem popOk_loopS {c : Call} {n : ℕ} {T : Tree → Prop} {p : List Pop} (hc : c.taken = decide (n ≠ 0))
    (h : ∀ t : Tree, T t → SameStreams (t.pops coreProgram rd) p) : PopOk rd σ c T (if n = 0 then [] else p) := by
  refine ⟨fun ht t _ _ hT => ?_, fun ht => ?_⟩
  · rw [hc, decide_eq_true_iff] at ht
    rw [ite_eq_right ht]
    exact h t hT
  · rw [hc, decide_eq_false_iff_not, not_not] at ht
    rw [ite_eq_left ht]

/-- A loop entered when its count is not zero. -/
theorem popOk_loop {c : Call} {n : ℕ} {T : Tree → Prop} {p : List Pop} (hc : c.taken = decide (n ≠ 0))
    (h : ∀ t : Tree, T t → t.pops coreProgram rd = p) : PopOk rd σ c T (if n = 0 then [] else p) :=
  popOk_loopS hc fun t hT => SameStreams.of_eq (h t hT)

/-- **`main`'s calls pop their entries**, at a valuation with `main`'s honest values. -/
theorem main_popsOf {m : MainIn} (hb : MainBounds (2 ^ 23) m) (hv : MVals rd σ m) (p : MainPreds) (q : MainPops) :
    PopsOf rd σ (mCalls σ m) ((fun _ => True) :: mTsR m (p.withPops q) rd) (mainKidPopsR m q rd) := by
  have := hb.xd
  have := hb.sd
  have := hb.rx
  have := hb.rs
  have := hb.nc
  have e0 := taken_eq (a := m.nxd) (by omega) hv.g61
  have e1 := taken_eq (a := m.nsd) (by omega) hv.g64
  have e2 := taken_eq (a := m.nrx) (by omega) hv.g377
  have e3 := taken_eq (a := m.nrs) (by omega) hv.g380
  have e5 := taken_eq (a := m.nc) (by omega) hv.g434
  unfold mCalls mTsR mainKidPopsR mainKidPops
  refine ⟨popOk_noWit exponent_tables_noWit, ?_⟩
  refine PopsOf.append (PopsOf.append (PopsOf.append (PopsOf.append ?_ ?_) ?_) ?_) ?_
  · exact ⟨popOk_true rfl fun _ h => h.2, popOk_true rfl fun _ h => h.2, popOk_loop e0 fun _ h => h, popOk_loop e1 fun _ h => h,
      popOk_loop e2 fun _ h => h, popOk_loop e3 fun _ h => h, trivial⟩
  · split
    · exact ⟨popOk_true rfl fun _ h => h.2, trivial⟩
    · trivial
  · exact ⟨popOk_loopS e5 fun _ h => h.2, trivial⟩
  · split
    · trivial
    · exact ⟨popOk_true rfl fun _ h => h.2, trivial⟩
  · exact ⟨popOk_noWit statement_digest_noWit, trivial⟩

/-- **A skeleton splices entries agreeing stream by stream into entries agreeing so.** -/
theorem spliceS_sameStreams : ∀ (xs : List (Option (String × Dest))) {ks ks' : List (List Pop)},
    List.Forall₂ SameStreams ks ks' → SameStreams (spliceS rd σ xs ks) (spliceS rd σ xs ks')
  | [], _, _, _ => SameStreams.refl _
  | some (_, _) :: xs, _, _, h => fun s => by
      simp only [spliceS, List.filter_cons]
      rw [spliceS_sameStreams xs h s]
  | none :: xs, [], [], _ => by
      simp only [spliceS]
      exact (SameStreams.refl _).append (spliceS_sameStreams xs .nil)
  | none :: xs, _ :: _, _ :: _, .cons h hs => by
      simp only [spliceS, List.headD_cons, List.tail_cons]
      exact h.append (spliceS_sameStreams xs hs)

/-- **A valid node of `main` pops its entries**, stream by stream, its callees' trees satisfying `p.withPops q`. -/
theorem main_tree_popsR {m : MainIn} (hb : MainBounds (2 ^ 23) m) {bufs : List ℕ} {ks : List Tree}
    (hval : (Memory.Tree.node fn_idx% «main» σ bufs ks).Valid coreProgram rd [] []) (hv : MVals rd σ m) (p : MainPreds)
    (q : MainPops) (hT : KidsT (mCalls σ m) ((fun _ => True) :: mTsR m (p.withPops q) rd) ks)
    (hc : calls (mEvs σ) = mCalls σ m) :
    SameStreams ((Memory.Tree.node fn_idx% «main» σ bufs ks).pops coreProgram rd)
      (mainOwnPops m [] (q.px rd) (q.ps rd) (if m.nxd = 0 then [] else q.p0 rd) (if m.nsd = 0 then [] else q.p1 rd)
        (if m.nrx = 0 then [] else q.p2 rd) (if m.nrs = 0 then [] else q.p3 rd) (q.pd rd)
        (if m.nc = 0 then [] else q.p5 rd) (q.pa rd) []) := by
  have hval' := hval
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hval'
  rw [find_main] at hf
  cases hf
  rw [walk_main σ] at hw
  cases hw
  rw [hc] at hkv
  have hk := popsKids_of_popsOf hkv hT (main_popsOf hb hv p q)
  rw [Tree.pops_node find_main (walk_main σ), splice_mEvs]
  exact (spliceS_sameStreams _ hk).trans (SameStreams.of_eq (main_spliceS hb.nd hb.nc hv _ _ _ _ _ _ _ _ _ _ _))

/-! ## Forgetting the pops -/

theorem kidsT_imp : ∀ {cs : List Call} {Ts Ts' : List (Tree → Prop)} {ks : List Tree},
    KidsT cs Ts ks → List.Forall₂ (fun T T' => ∀ t, T t → T' t) Ts Ts' → KidsT cs Ts' ks
  | _ :: _, _ :: _, _ :: _, _ :: _, ⟨h, hs⟩, .cons hT hTs => ⟨fun ht => hT _ (h ht), kidsT_imp hs hTs⟩
  | _ :: _, _ :: _, _ :: _, [], _, _ => trivial
  | [], _, _, _, _, _ => trivial
  | _ :: _, [], [], _, _, _ => trivial
  | _ :: _, _ :: _, [], _, _, h => nomatch h
  | _ :: _, [], _ :: _, _, _, h => nomatch h

theorem forall₂_append {α β : Type} {R : α → β → Prop} : ∀ {a c : List α} {b d : List β},
    List.Forall₂ R a b → List.Forall₂ R c d → List.Forall₂ R (a ++ c) (b ++ d)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, .cons h hs, h' => .cons h (forall₂_append hs h')

/-- **`p.withPops q`'s predicates imply `p`'s**, on every memory. -/
theorem mTsR_imp (m : MainIn) (p : MainPreds) (q : MainPops) (rd : Reader) :
    List.Forall₂ (fun T T' => ∀ t, T t → T' t) ((fun _ => True) :: mTsR m (p.withPops q) rd)
      ((fun _ => True) :: mTs m p) := by
  refine .cons (fun _ h => h) ?_
  unfold mTsR mTs
  refine forall₂_append (forall₂_append (forall₂_append (forall₂_append ?_ ?_) ?_) ?_) ?_
  · exact .cons (fun _ h => h.1) (.cons (fun _ h => h.1) (.cons (fun _ _ => trivial) (.cons (fun _ _ => trivial)
      (.cons (fun _ _ => trivial) (.cons (fun _ _ => trivial) .nil)))))
  · split
    · exact .cons (fun _ h => h.1) .nil
    · exact .nil
  · exact .cons (fun _ h => h.1) .nil
  · split
    · exact .nil
    · exact .cons (fun _ h => h.1) .nil
  · exact .cons (fun _ _ => trivial) .nil

end
end LeanVM.Guest.Functions.Main
/-!
# `main` on an honest run, within its words, with its callees' pops

`mainPredsHP … q`: `mainPredsH`'s predicates within their bounds (`withTotal`), the trees popping `q`'s entries.
`MainPopsS q`: route S, each of `main_loop0`, `main_loop1` popping `q`'s entries on every valid tree of it. `MainGoalsRR q`: route R, the claim lists' digests, `main_loop2`, `main_loop3`, `da_verify`, the children's loop and `aggregate_claims` complete within their bounds by trees of `mainPredsHP` (`CompleteAtDTBR`). `main_honest_budgetBRE` (`MainHonestE`) proves `main` complete from them, the callees' trees satisfying `mainPredsHP` on each memory.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node Common
  Common.KeccakHash Common.Parameters
open LeanVM.Guest.Functions (LowDef DisjL Within CompleteAtDTB CompleteAtDTBR Returns)

@[expose] public section

/-- **`main`'s callees' predicates for the budget, with their pops.** -/
def mainPredsHP (fs : FnId → ℕ) (SB SK : FnId → ℕ) (Bv : ℕ → ℕ) (Pvs : ℕ → Tree → Prop) (s : NodeStatement)
    (w : NodeWitness) (q : MainPops) : MainPredsR :=
  ((mainPredsH s w (hDvNH w) Pvs).withTotal fs (mainBsH fs SB SK Bv s w)).withPops q

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) (iv : Digest256) (s : NodeStatement)
  (w : NodeWitness)

/-- **A tree predicate whose valid trees of `f` pop `ps rd`** on the memories the callee serves, the pops added to it. -/
theorem _root_.LeanVM.Guest.Functions.CompleteAtDTBR.withPopsN {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ} {f : FnId}
    {Lin : Layout} {args : List E} {Out : List E → Layout → Prop} {B : ℕ} {ps : Reader → List Pop}
    {T : Reader → Tree → Prop} (h : CompleteAtDTBR fs cert k f Lin args Out T B)
    (hp : ∀ rd, LowDef k rd → MemL rd Lin → ∀ t rets, t.name = f → t.Valid coreProgram rd args rets → T rd t →
      t.pops coreProgram rd = ps rd) :
    CompleteAtDTBR fs cert k f Lin args Out (fun rd t => T rd t ∧ t.pops coreProgram rd = ps rd) B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ht, hT⟩ := hr rd hl hm
    ⟨t, ht, hT, hp rd hl (memL_append.mp hm).2 t rets ht.1 ht.2.1 hT⟩⟩

/-- **Route S**: every valid tree of `main_loop0`, `main_loop1` at `main`'s arguments, on a memory holding `main`'s words, pops `q`'s entries. -/
structure MainPopsS (q : MainPops) : Prop where
  l1 : (hm fs fp iv s w).nxd ≠ 0 → ∀ rd, LowDef 20 rd → Functions.Main.MemL rd (hLmain fs fp iv s w) →
    ∀ (t : Tree) rets, t.name = fn_idx% «main_loop0» → t.Valid coreProgram rd
      [1, gen ^ (hm fs fp iv s w).nxd, (hm fs fp iv s w).a77, gen ^ (hm fs fp iv s w).nlx] rets →
      t.pops coreProgram rd = q.p0 rd
  l2 : (hm fs fp iv s w).nsd ≠ 0 → ∀ rd, LowDef 20 rd → Functions.Main.MemL rd (hLmain fs fp iv s w) →
    ∀ (t : Tree) rets, t.name = fn_idx% «main_loop1» → t.Valid coreProgram rd
      [1, gen ^ (hm fs fp iv s w).nsd, (hm fs fp iv s w).a80, gen ^ (hm fs fp iv s w).nls] rets →
      t.pops coreProgram rd = q.p1 rd

/-- **Route R**: the claim lists' digests, `main_loop2`, `main_loop3`, `da_verify`, the children's loop and
`aggregate_claims` within their bounds by trees of `p`'s predicates (`MainGoalsTBR`'s fields). -/
structure MainGoalsRR (SK : FnId → ℕ) (p : MainPredsR) (b : MainBs) : Prop where
  clx : CompleteAtDTBR fs cert 23 fn_idx% «claim_list_digest» (hLmain fs fp iv s w)
    [(hm fs fp iv s w).a77, gen ^ (hm fs fp iv s w).nlx]
    (Returns (digestCells (hm fs fp iv s w).xd)) p.Px b.Bx
  cls : CompleteAtDTBR fs cert 23 fn_idx% «claim_list_digest» (hLmain fs fp iv s w)
    [(hm fs fp iv s w).a80, gen ^ (hm fs fp iv s w).nls]
    (Returns (digestCells (hm fs fp iv s w).sd)) p.Ps b.Bs
  l3 : (hm fs fp iv s w).nrx ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop2» (hLmain fs fp iv s w)
      ([1, gen ^ (hm fs fp iv s w).nrx, gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        (hm fs fp iv s w).a117, (hm fs fp iv s w).a77] ++ lxTagWords) (Returns []) p.P2
      ((hm fs fp iv s w).nrx * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2»)
  l4 : (hm fs fp iv s w).nrs ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop3» (hLmain fs fp iv s w)
      [1, gen ^ (hm fs fp iv s w).nrs, gen ^ ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd),
        (hm fs fp iv s w).a117 * gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        gen ^ (hm fs fp iv s w).nrx, (hm fs fp iv s w).a80, (hm fs fp iv s w).a119] (Returns []) p.P3
      ((hm fs fp iv s w).nrs * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3»)
  dv : (hm fs fp iv s w).nd = 1 →
    CompleteAtDTBR fs cert 20 fn_idx% «da_verify» (hLmain fs fp iv s w) [(hm fs fp iv s w).a119]
      (Returns (hm fs fp iv s w).daR) p.Pd b.Bd
  l5 : (hm fs fp iv s w).nc ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop4» (hLmain fs fp iv s w)
      [1, gen ^ (hm fs fp iv s w).nc, (hm fs fp iv s w).a409, (hm fs fp iv s w).a77,
        (hm fs fp iv s w).a117, gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        (hm fs fp iv s w).a80,
        (hm fs fp iv s w).a117 * gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        gen ^ ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd),
        (hm fs fp iv s w).a406, (hm fs fp iv s w).aDa,
        (digestHalves (hm fs fp iv s w).iv).1, (digestHalves (hm fs fp iv s w).iv).2,
        (hm fs fp iv s w).a394, (hm fs fp iv s w).et, (hm fs fp iv s w).a400] (Returns []) p.P5 b.B5
  ag : (hm fs fp iv s w).nc ≠ 0 →
    CompleteAtDTBR fs cert 20 fn_idx% «aggregate_claims» (hLmain fs fp iv s w)
      [gen ^ (hm fs fp iv s w).nc, (hm fs fp iv s w).a394, (hm fs fp iv s w).a400,
        (hm fs fp iv s w).a406, (hm fs fp iv s w).a417,
          (hm fs fp iv s w).et * word 133823759239872512 0] (Returns []) p.Pa b.Ba

end
end LeanVM.Guest.Functions.Main
