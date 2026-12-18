/-
  LeanVM.Compiler.StoresNamed

  The check that a function's loads not designated reads store a value named before them, on
  every path: the read designation a heap certificate is checked against.
-/

module

public import LeanVM.Compiler.Map
public import LeanVM.Core.Memory.ModedCompose

/-!
# Stores of named values

A heap certificate names some `load`s as reads (each with a witness that its cell is written
before it) and treats the others as stores. `Tree.Moded` asks a written cell of every load whose
value is not named before it (`NamedBy`), so a load the certificate treats as a store must have its
value named before it, on every path.

`storesNamedB isRead f`: one pass over the body keeping the values surely named (`VMap Unit`):
the parameters, then each statement's events' names; a branch's blocks start from the state before
it with its condition named, and the pass goes on with the values every block of the branch names
(`snCommon`: a value defined in each arm of a `match` is named after it); a `load d p off` that
`isRead d p off` does not designate a read needs `d` named. `storesNamedB_sound`: on a path the body
returns along, every load not designated a read has its value named before it.
-/

namespace LeanVM.Compiler

open LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-! ## The check -/

/-- The values `vs` added, each not there already (a lookup is cheaper than an insertion for the kernel, and most
values a statement names, its operands, are). -/
def nameAll (N : VMap Unit) (vs : List V) : VMap Unit :=
  vs.foldl (fun N v => bif N.contains v then N else N.insert v ()) N

/-- The values the blocks of a branch all name, those of `N` left out: the first's others name too. -/
def snCommon (N : VMap Unit) (as : List (List V)) : List V :=
  match as.map (·.filter fun v => !N.contains v) with
  | [] => []
  | a :: rest => a.filter fun v => rest.all (·.contains v)

/-- A `load` not designated a read stores a value of `N`. -/
def storeOk (isRead : V → V → ℕ → Bool) (N : VMap Unit) : Atom → Bool
  | .load d p off => isRead d p off || N.contains d
  | _ => true

mutual
/-- A statement's pass from the named values `N`: whether its loads not designated reads store named values, and
the values it names on every path that falls through it. -/
def snS (isRead : V → V → ℕ → Bool) (N : VMap Unit) : Stmt → Bool × List V
  | .atom a => (storeOk isRead N a, atomNames a)
  | .ite c z n => match snL isRead (N.insert c ()) z, snL isRead (N.insert c ()) n with
    | (bz, az), (bn, an) => (bz && bn, c :: snCommon (N.insert c ()) [az, an])
  | .match_ _ arms => match snA isRead N arms with
    | (b, as) => (b, snCommon N as)
  | .call _ args rets => (true, args ++ rets)
  | .callIf c _ args => (true, c :: args)
  | .dispatch _ _ args rets => (true, args ++ rets)
  | .ret _ => (true, [])

/-- A block's pass. -/
def snL (isRead : V → V → ℕ → Bool) (N : VMap Unit) : List Stmt → Bool × List V
  | [] => (true, [])
  | s :: ss => match snS isRead N s with
    | (b1, a1) => match snL isRead (nameAll N a1) ss with
      | (b2, a2) => (b1 && b2, a1 ++ a2)

/-- Each arm's pass: the checks, the values each names. -/
def snA (isRead : V → V → ℕ → Bool) (N : VMap Unit) : List (List Stmt) → Bool × List (List V)
  | [] => (true, [])
  | a :: as => match snL isRead N a, snA isRead N as with
    | (b, va), (bs, vs) => (b && bs, va :: vs)
end

/-- **The check**: every `load` of `f` that `isRead` does not designate a read stores a value
named before it. -/
def storesNamedB (isRead : V → V → ℕ → Bool) (f : Fn) : Bool :=
  (snL isRead (nameAll {} f.params) f.body).1

theorem snS_ite (isRead : V → V → ℕ → Bool) (N : VMap Unit) (c : V) (z n : List Stmt) :
    snS isRead N (.ite c z n) = ((snL isRead (N.insert c ()) z).1 && (snL isRead (N.insert c ()) n).1,
      c :: snCommon (N.insert c ()) [(snL isRead (N.insert c ()) z).2, (snL isRead (N.insert c ()) n).2]) := rfl

theorem snS_match (isRead : V → V → ℕ → Bool) (N : VMap Unit) (x : V) (arms : List (List Stmt)) :
    snS isRead N (.match_ x arms) = ((snA isRead N arms).1, snCommon N (snA isRead N arms).2) := rfl

theorem snL_cons (isRead : V → V → ℕ → Bool) (N : VMap Unit) (s : Stmt) (ss : List Stmt) :
    snL isRead N (s :: ss) = ((snS isRead N s).1 && (snL isRead (nameAll N (snS isRead N s).2) ss).1,
      (snS isRead N s).2 ++ (snL isRead (nameAll N (snS isRead N s).2) ss).2) := rfl

theorem snA_cons (isRead : V → V → ℕ → Bool) (N : VMap Unit) (a : List Stmt) (as : List (List Stmt)) :
    snA isRead N (a :: as) = ((snL isRead N a).1 && (snA isRead N as).1, (snL isRead N a).2 :: (snA isRead N as).2) :=
  rfl

/-! ## Soundness -/

theorem contains_insert (N : VMap Unit) (k v : V) :
    (N.insert k ()).contains v = true ↔ v = k ∨ N.contains v = true := by
  unfold KMap.contains
  rw [KMap.get?_insert]
  by_cases h : v = k <;> simp [h]

theorem contains_nameAll : ∀ (vs : List V) (N : VMap Unit) (v : V),
    (nameAll N vs).contains v = true ↔ v ∈ vs ∨ N.contains v = true
  | [], N, v => by simp [nameAll]
  | x :: xs, N, v => by
    have := contains_nameAll xs (bif N.contains x then N else N.insert x ()) v
    simp only [nameAll, List.foldl_cons] at this ⊢
    rw [this, List.mem_cons]
    cases hx : N.contains x with
    | false => rw [Bool.cond_false, contains_insert]; tauto
    | true =>
      rw [Bool.cond_true]
      by_cases e : v = x
      · subst e; simp [hx]
      · simp [e]

theorem namedBy_append {params : List V} {pre : List Ev} {v : V} (h : NamedBy params pre v)
    (more : List Ev) : NamedBy params (pre ++ more) v :=
  h.imp_right fun ⟨e, he, hv⟩ => ⟨e, List.mem_append_left _ he, hv⟩

/-- Every value of `N` is named by the parameters or the events `pre`. -/
def NInv (N : VMap Unit) (params : List V) (pre : List Ev) : Prop :=
  ∀ v, N.contains v = true → NamedBy params pre v

theorem NInv.append {N : VMap Unit} {params : List V} {pre : List Ev} (h : NInv N params pre)
    (more : List Ev) : NInv N params (pre ++ more) := fun v hv => namedBy_append (h v hv) more

theorem NInv.nameAll {N : VMap Unit} {params : List V} {pre : List Ev} (h : NInv N params pre)
    {vs : List V} {es : List Ev} (hvs : ∀ v ∈ vs, ∃ e ∈ es, v ∈ e.names) :
    NInv (LeanVM.Compiler.nameAll N vs) params (pre ++ es) := by
  intro v hv
  rcases (contains_nameAll vs N v).mp hv with hv | hv
  · obtain ⟨e, he, hn⟩ := hvs v hv
    exact Or.inr ⟨e, List.mem_append_right _ he, hn⟩
  · exact namedBy_append (h v hv) es

theorem NInv.insert {N : VMap Unit} {params : List V} {pre : List Ev} (h : NInv N params pre)
    {c : V} {es : List Ev} (hc : ∃ e ∈ es, c ∈ e.names) : NInv (N.insert c ()) params (pre ++ es) := by
  intro v hv
  rcases (contains_insert N c v).mp hv with rfl | hv
  · obtain ⟨e, he, hn⟩ := hc
    exact Or.inr ⟨e, List.mem_append_right _ he, hn⟩
  · exact namedBy_append (h v hv) es

section Sound

variable {isRead : V → V → ℕ → Bool} {params : List V} {σ : Val}

/-- **Every load of `es` after `pre` not designated a read has its value named before it.** -/
def GoodEvs (isRead : V → V → ℕ → Bool) (params : List V) (pre es : List Ev) : Prop :=
  ∀ pre1 d p off rest, es = pre1 ++ .atom (.load d p off) :: rest → isRead d p off = false →
    NamedBy params (pre ++ pre1) d

theorem goodEvs_nil (pre : List Ev) : GoodEvs isRead params pre [] := fun pre1 _ _ _ _ h => by
  cases pre1 <;> cases h

theorem goodEvs_single {pre : List Ev} {e : Ev}
    (h : ∀ d p off, e = .atom (.load d p off) → isRead d p off = false → NamedBy params pre d) :
    GoodEvs isRead params pre [e] := fun pre1 d p off rest he hr => by
  rcases pre1 with _ | ⟨x, pre1⟩
  · simp only [List.nil_append, List.cons.injEq] at he
    simpa using h d p off he.1 hr
  · simp only [List.cons_append, List.cons.injEq] at he
    cases pre1 <;> cases he.2

theorem goodEvs_append {pre es1 es2 : List Ev} (h1 : GoodEvs isRead params pre es1)
    (h2 : GoodEvs isRead params (pre ++ es1) es2) : GoodEvs isRead params pre (es1 ++ es2) := by
  intro pre1 d p off rest h hr
  rcases List.append_eq_append_iff.mp h with ⟨a', rfl, h2'⟩ | ⟨c', rfl, h1'⟩
  · simpa [List.append_assoc] using h2 a' d p off rest h2' hr
  · rcases c' with _ | ⟨x, c''⟩
    · simp only [List.nil_append] at h1'
      simpa using h2 [] d p off rest h1'.symm hr
    · simp only [List.cons_append, List.cons.injEq] at h1'
      obtain ⟨rfl, -⟩ := h1'
      exact h1 pre1 d p off c'' rfl hr

/-- The events of an outcome that does not get stuck. -/
def outEvs : Out → Option (List Ev)
  | .fall es => some es
  | .ret es _ => some es
  | .stuck => none

theorem outEvs_pre (es0 : List Ev) : ∀ o : Out, outEvs (o.pre es0) = (outEvs o).map (es0 ++ ·)
  | .fall _ => rfl
  | .ret _ _ => rfl
  | .stuck => rfl

theorem pick_evs {x : V} {args rets : List V} {es : List Ev} :
    ∀ (fs : List FnId) (j : ℕ), outEvs (pick σ x args rets j fs) = some es →
      ∃ f, pick σ x args rets j fs = .fall [.call f args rets]
  | [], _, h => by simp [pick, outEvs] at h
  | f :: fs, j, h => by
    unfold pick at h ⊢
    split_ifs at h ⊢ with hx
    · exact ⟨f, rfl⟩
    · exact pick_evs fs (j + 1) h

theorem nameAll_app (N : VMap Unit) (a b : List V) : nameAll N (a ++ b) = nameAll (nameAll N a) b := by
  simp [nameAll, List.foldl_append]

/-- The values `vs` added to named values, each named. -/
theorem NInv.nameAllN {N : VMap Unit} {pre : List Ev} (h : NInv N params pre) {vs : List V}
    (hvs : ∀ v ∈ vs, NamedBy params pre v) : NInv (LeanVM.Compiler.nameAll N vs) params pre := by
  intro v hv
  rcases (contains_nameAll vs N v).mp hv with hv | hv
  · exact hvs v hv
  · exact h v hv

/-- A value named, then others: as if inserted first. -/
theorem NInv.cons_insert {N : VMap Unit} {pre : List Ev} {c : V} {xs : List V}
    (h : NInv (LeanVM.Compiler.nameAll (N.insert c ()) xs) params pre) :
    NInv (LeanVM.Compiler.nameAll N (c :: xs)) params pre := by
  intro v hv
  apply h v
  rw [contains_nameAll] at hv ⊢
  rw [contains_insert]
  simp only [List.mem_cons] at hv
  tauto

theorem snCommon_sub {N : VMap Unit} {v : V} : ∀ {as : List (List V)}, v ∈ snCommon N as → ∀ {j : ℕ}
    {a : List V}, as[j]? = some a → (nameAll N a).contains v = true
  | [], hv, _, _, _ => by simp [snCommon] at hv
  | a0 :: rest, hv, 0, a, h => by
    obtain rfl := Option.some.inj h
    simp only [snCommon, List.map_cons, List.mem_filter] at hv
    exact (contains_nameAll _ N v).mpr (Or.inl hv.1.1)
  | a0 :: rest, hv, j + 1, a, h => by
    simp only [snCommon, List.map_cons, List.mem_filter, List.all_eq_true, List.mem_map] at hv
    have := hv.2 _ ⟨a, List.mem_of_getElem? h, rfl⟩
    simp only [List.contains_iff_mem, List.mem_filter] at this
    exact (contains_nameAll _ N v).mpr (Or.inl this.1)

theorem snA_get {N : VMap Unit} : ∀ {arms : List (List Stmt)} {j : ℕ} {arm : List Stmt}, arms[j]? = some arm →
    (snA isRead N arms).2[j]? = some (snL isRead N arm).2
  | [], _, _, h => by simp at h
  | a :: as, 0, arm, h => by
    obtain rfl := Option.some.inj h
    rw [snA_cons]
    rfl
  | a :: as, j + 1, arm, h => by
    rw [snA_cons]
    exact snA_get (by simpa using h)

mutual
theorem walk1_sn : ∀ (s : Stmt) {N : VMap Unit} {pre es : List Ev}, (snS isRead N s).1 = true →
    NInv N params pre → outEvs (walk1 σ s) = some es →
    GoodEvs isRead params pre es ∧ ∀ es', walk1 σ s = .fall es' →
      NInv (nameAll N (snS isRead N s).2) params (pre ++ es')
  | .atom a, N, pre, es, hs, hN, he => by
    simp only [walk1, outEvs, Option.some.injEq] at he
    subst he
    refine ⟨goodEvs_single fun d p off hd hr => ?_, fun es' h => ?_⟩
    · cases hd
      simp only [snS, storeOk, Bool.or_eq_true, hr, Bool.false_eq_true, false_or] at hs
      simpa using hN d hs
    · simp only [walk1, Out.fall.injEq] at h
      subst h
      exact hN.nameAll fun v hv => ⟨.atom a, List.mem_singleton_self _, hv⟩
  | .ite c z n, N, pre, es, hs, hN, he => by
    have hNc : NInv (N.insert c ()) params (pre ++ [.inK c]) :=
      hN.insert ⟨.inK c, List.mem_singleton_self _, List.mem_singleton_self _⟩
    rw [snS_ite] at hs ⊢
    simp only [Bool.and_eq_true] at hs
    rw [walk1, outEvs_pre] at he
    obtain ⟨es1, h1, rfl⟩ := Option.map_eq_some_iff.mp he
    have hb : GoodEvs isRead params (pre ++ [.inK c]) es1 ∧ ∀ es',
        (if σ c = 0 then walk σ z else walk σ n) = .fall es' →
        NInv (nameAll N (c :: snCommon (N.insert c ()) [(snL isRead (N.insert c ()) z).2,
          (snL isRead (N.insert c ()) n).2])) params (pre ++ [.inK c] ++ es') := by
      by_cases h0 : σ c = 0
      · rw [ite_eq_left h0] at h1 ⊢
        obtain ⟨hg, hf⟩ := walk_sn z hs.1 hNc h1
        refine ⟨hg, fun es' hw => ?_⟩
        have hN' := hf es' hw
        exact NInv.cons_insert (NInv.nameAllN (NInv.append hNc es') fun v hv => hN' v (snCommon_sub hv (j := 0) rfl))
      · rw [ite_eq_right h0] at h1 ⊢
        obtain ⟨hg, hf⟩ := walk_sn n hs.2 hNc h1
        refine ⟨hg, fun es' hw => ?_⟩
        have hN' := hf es' hw
        exact NInv.cons_insert (NInv.nameAllN (NInv.append hNc es') fun v hv => hN' v (snCommon_sub hv (j := 1) rfl))
    refine ⟨goodEvs_append (goodEvs_single fun _ _ _ h _ => by cases h) hb.1, fun es' h => ?_⟩
    rw [walk1] at h
    cases hw : (if σ c = 0 then walk σ z else walk σ n) with
    | fall es2 =>
      rw [hw] at h
      simp only [Out.pre, Out.fall.injEq] at h
      subst h
      have := hb.2 es2 hw
      simpa [List.append_assoc] using this
    | ret _ _ => rw [hw] at h; simp [Out.pre] at h
    | stuck => rw [hw] at h; simp [Out.pre] at h
  | .match_ x arms, N, pre, es, hs, hN, he => by
    rw [snS_match] at hs ⊢
    rw [walk1] at he
    obtain ⟨k, arm, hk, hwa, hg, hf⟩ := walkArms_sn x arms 0 hs hN he
    refine ⟨hg, fun es' h => ?_⟩
    rw [walk1, hwa] at h
    have hN' := hf es' h
    exact NInv.nameAllN (NInv.append hN es') fun v hv => hN' v (snCommon_sub hv (snA_get hk))
  | .call f args rets, N, pre, es, _, hN, he => by
    simp only [walk1, outEvs, Option.some.injEq] at he
    subst he
    refine ⟨goodEvs_single (fun _ _ _ h _ => by cases h), fun es' h => ?_⟩
    simp only [walk1, Out.fall.injEq] at h
    subst h
    exact hN.nameAll fun v hv => ⟨.call f args rets, List.mem_singleton_self _, hv⟩
  | .callIf c f args, N, pre, es, _, hN, he => by
    simp only [walk1, outEvs, Option.some.injEq] at he
    subst he
    have hg : GoodEvs isRead params pre
        [.inK c, if σ c = 0 then .skip f args else .call f args []] := by
      have := goodEvs_append (isRead := isRead) (params := params) (pre := pre) (es1 := [.inK c])
        (goodEvs_single fun _ _ _ h _ => by cases h)
        (goodEvs_single (e := if σ c = 0 then .skip f args else .call f args []) fun _ _ _ h _ => by
          split_ifs at h)
      simpa using this
    refine ⟨hg, fun es' h => ?_⟩
    simp only [walk1, Out.fall.injEq] at h
    subst h
    simp only [snS]
    refine hN.nameAll fun v hv => ?_
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨.inK v, by simp, List.mem_singleton_self _⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
        by split_ifs <;> simpa [Ev.names, Ev.uses] using hv⟩
  | .dispatch x fs args rets, N, pre, es, _, hN, he => by
    rw [walk1] at he
    obtain ⟨f, hf⟩ := pick_evs fs 0 he
    rw [hf] at he
    simp only [outEvs, Option.some.injEq] at he
    subst he
    refine ⟨goodEvs_single (fun _ _ _ h _ => by cases h), fun es' h => ?_⟩
    rw [walk1, hf, Out.fall.injEq] at h
    subst h
    exact hN.nameAll fun v hv => ⟨.call f args rets, List.mem_singleton_self _, hv⟩
  | .ret vs, N, pre, es, _, _, he => by
    simp only [walk1, outEvs, Option.some.injEq] at he
    subst he
    exact ⟨goodEvs_nil pre, fun es' h => by simp [walk1] at h⟩

theorem walk_sn : ∀ (ss : List Stmt) {N : VMap Unit} {pre es : List Ev}, (snL isRead N ss).1 = true →
    NInv N params pre → outEvs (walk σ ss) = some es →
    GoodEvs isRead params pre es ∧ ∀ es', walk σ ss = .fall es' →
      NInv (nameAll N (snL isRead N ss).2) params (pre ++ es')
  | [], N, pre, es, _, hN, he => by
    simp only [walk, outEvs, Option.some.injEq] at he
    subst he
    refine ⟨goodEvs_nil pre, fun es' h => ?_⟩
    simp only [walk, Out.fall.injEq] at h
    subst h
    simpa [snL, nameAll] using hN
  | s :: ss, N, pre, es, hs, hN, he => by
    rw [snL_cons] at hs ⊢
    simp only [Bool.and_eq_true] at hs
    rw [walk] at he
    cases h1 : walk1 σ s with
    | fall es1 =>
      rw [h1, Out.seq, outEvs_pre] at he
      obtain ⟨es2, h2, rfl⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨hg1, hf1⟩ := walk1_sn s hs.1 hN (by rw [h1]; rfl)
      obtain ⟨hg2, hf2⟩ := walk_sn ss hs.2 (hf1 es1 h1) h2
      refine ⟨goodEvs_append hg1 hg2, fun es' h => ?_⟩
      rw [walk, h1, Out.seq] at h
      cases h3 : walk σ ss with
      | fall es3 =>
        rw [h3] at h
        simp only [Out.pre, Out.fall.injEq] at h
        subst h
        rw [nameAll_app, ← List.append_assoc]
        exact hf2 es3 h3
      | ret _ _ => rw [h3] at h; simp [Out.pre] at h
      | stuck => rw [h3] at h; simp [Out.pre] at h
    | ret es1 vs =>
      rw [h1, Out.seq] at he
      refine ⟨(walk1_sn s hs.1 hN (by rw [h1]; exact he)).1, fun es' h => ?_⟩
      rw [walk, h1, Out.seq] at h
      cases h
    | stuck =>
      rw [h1, Out.seq] at he
      simp [outEvs] at he

theorem walkArms_sn (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ) {N : VMap Unit} {pre es : List Ev},
    (snA isRead N arms).1 = true → NInv N params pre → outEvs (walkArms σ x j arms) = some es →
    ∃ (k : ℕ) (arm : List Stmt), arms[k]? = some arm ∧ walkArms σ x j arms = walk σ arm ∧
      GoodEvs isRead params pre es ∧ ∀ es', walk σ arm = .fall es' →
        NInv (nameAll N (snL isRead N arm).2) params (pre ++ es')
  | [], _, N, pre, es, _, _, he => by simp [walkArms, outEvs] at he
  | a :: as, j, N, pre, es, hs, hN, he => by
    rw [snA_cons] at hs
    simp only [Bool.and_eq_true] at hs
    rw [walkArms] at he ⊢
    split_ifs at he ⊢ with hx
    · obtain ⟨hg, hf⟩ := walk_sn a hs.1 hN he
      exact ⟨0, a, rfl, rfl, hg, hf⟩
    · obtain ⟨k, arm, hk, hwa, hg, hf⟩ := walkArms_sn x as (j + 1) hs.2 hN he
      exact ⟨k + 1, arm, by simpa using hk, hwa, hg, hf⟩
end

/-- **The check is sound**: on a path the body returns along, every `load` not designated a read
has its value named before it. -/
theorem storesNamedB_sound {f : Fn} (h : storesNamedB isRead f = true) {es : List Ev} {vs : List V}
    (hw : walk σ f.body = .ret es vs) :
    ∀ pre d p off rest, es = pre ++ .atom (.load d p off) :: rest → isRead d p off = false →
      NamedBy f.params pre d := by
  intro pre d p off rest he hr
  have h0 : NInv (nameAll {} f.params) f.params [] := fun v hv => by
    rcases (contains_nameAll f.params {} v).mp hv with hv | hv
    · exact Or.inl hv
    · simp [KMap.contains] at hv
  simpa using (walk_sn f.body h h0 (by rw [hw]; rfl)).1 pre d p off rest he hr

end Sound

end

end LeanVM.Compiler

/-- info: 'LeanVM.Compiler.storesNamedB_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.storesNamedB_sound
