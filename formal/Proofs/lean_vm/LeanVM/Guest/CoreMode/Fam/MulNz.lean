/-
  LeanVM.Guest.CoreMode.Fam.MulNz

  The check that every `mul` back-solving a factor not named before it has its other factor
  nonzero, on every path, from values known nonzero: listed ones, nonzero constants, and the
  factors of a nonzero product.
-/

module

public import LeanVM.Compiler.StoresNamed

/-!
# Back-solved products' other factors, nonzero

`Tree.Moded` asks, of a `mul d a b` whose factor `a` is not named before it (`NamedBy`), that `b`
is nonzero, and symmetrically. `mulNzB nz fn`: one pass over the body keeping the values surely
named (`N`, as `Compiler.storesNamedB`, a branch's or a `match`'s values named in every arm counted
after it) and the values known nonzero (`K`: the listed `nz`, a constant whose limbs are not both
zero, the factors of a product known nonzero, the product of factors known nonzero); a `mul` with
a factor not named needs its other factor or its product known nonzero. `mulNzB_sound`: on a path
the body returns along whose events hold, the listed values nonzero, every such `mul`'s other
factor is nonzero.
-/

namespace LeanVM.Guest.Res

open LeanVM.Parameters LeanVM.Core LeanVM.Core.Memory LeanVM.Compiler

@[expose] public section

/-! ## The check -/

/-- A constant known nonzero: a limb not zero. -/
def cnz (c : E) : Bool := !(c.limb 0 == 0) || !(c.limb 1 == 0)

/-- The values known nonzero once an atom's equation holds. -/
def mulNzAtom (K : VMap Unit) : Atom → VMap Unit
  | .const d c => bif cnz c then K.insert d () else K
  | .mul d a b => bif K.contains d then (K.insert a ()).insert b ()
      else bif K.contains a && K.contains b then K.insert d () else K
  | _ => K

/-- A `mul` with a factor not named has its other factor or its product known nonzero. -/
def mulOk (N K : VMap Unit) : Atom → Bool
  | .mul d a b => (N.contains a || K.contains b || K.contains d) && (N.contains b || K.contains a || K.contains d)
  | _ => true

/-- The values the arms of a branch all name, those of `N` left out: the first's others name too. -/
def common (N : VMap Unit) (as : List (List V)) : List V :=
  match as.map (·.filter fun v ↦ !N.contains v) with
  | [] => []
  | a :: rest => a.filter fun v ↦ rest.all (·.contains v)

mutual
/-- A statement's pass from the named values `N` and the nonzero ones `K`: the check, the nonzero
values after it, the values it names. -/
def mnS (N K : VMap Unit) : Stmt → Bool × VMap Unit × List V
  | .atom a => (mulOk N K a, mulNzAtom K a, atomNames a)
  | .ite c z n => match mnL (N.insert c ()) K z, mnL (N.insert c ()) K n with
    | (bz, _, az), (bn, _, an) => (bz && bn, K, c :: common (N.insert c ()) [az, an])
  | .match_ _ arms => match mnA N K arms with
    | (b, as) => (b, K, common N as)
  | .call _ args rets => (true, K, args ++ rets)
  | .callIf c _ args => (true, K, c :: args)
  | .dispatch _ _ args rets => (true, K, args ++ rets)
  | .ret _ => (true, K, [])

/-- A block's pass. -/
def mnL (N K : VMap Unit) : List Stmt → Bool × VMap Unit × List V
  | [] => (true, K, [])
  | s :: ss => match mnS N K s with
    | (b1, K1, a1) => match mnL (nameAll N a1) K1 ss with
      | (b2, K2, a2) => (b1 && b2, K2, a1 ++ a2)

/-- Each arm's pass: the checks, the values each names. -/
def mnA (N K : VMap Unit) : List (List Stmt) → Bool × List (List V)
  | [] => (true, [])
  | a :: as => match mnL N K a, mnA N K as with
    | (b, _, va), (bs, vs) => (b && bs, va :: vs)
end

/-- **The check**: every `mul` of `fn` back-solving a factor not named has its other factor or its
product known nonzero, the values `nz` nonzero. -/
def mulNzB (nz : List V) (fn : Fn) : Bool := (mnL (nameAll {} fn.params) (nameAll {} nz) fn.body).1

theorem mnS_ite (N K : VMap Unit) (c : V) (z n : List Stmt) :
    mnS N K (.ite c z n) = ((mnL (N.insert c ()) K z).1 && (mnL (N.insert c ()) K n).1, K,
      c :: common (N.insert c ()) [(mnL (N.insert c ()) K z).2.2, (mnL (N.insert c ()) K n).2.2]) := rfl

theorem mnS_match (N K : VMap Unit) (x : V) (arms : List (List Stmt)) :
    mnS N K (.match_ x arms) = ((mnA N K arms).1, K, common N (mnA N K arms).2) := rfl

theorem mnL_cons (N K : VMap Unit) (s : Stmt) (ss : List Stmt) :
    mnL N K (s :: ss) = ((mnS N K s).1 && (mnL (nameAll N (mnS N K s).2.2) (mnS N K s).2.1 ss).1,
      (mnL (nameAll N (mnS N K s).2.2) (mnS N K s).2.1 ss).2.1,
      (mnS N K s).2.2 ++ (mnL (nameAll N (mnS N K s).2.2) (mnS N K s).2.1 ss).2.2) := rfl

theorem mnA_cons (N K : VMap Unit) (a : List Stmt) (as : List (List Stmt)) :
    mnA N K (a :: as) = ((mnL N K a).1 && (mnA N K as).1, (mnL N K a).2.2 :: (mnA N K as).2) := rfl

theorem nameAll_append (N : VMap Unit) (a b : List V) : nameAll N (a ++ b) = nameAll (nameAll N a) b := by
  simp [nameAll, List.foldl_append]

/-! ## Soundness -/

section Sound

variable {rd : Reader} {σ : Val} {params : List V}

/-- Every value of `K` is nonzero. -/
def KInv (σ : Val) (K : VMap Unit) : Prop := ∀ v, K.contains v = true → σ v ≠ 0

/-- **Every `mul` of `es` after `pre` back-solving a factor not named has its other factor nonzero.** -/
def GoodM (params : List V) (σ : Val) (pre es : List Ev) : Prop :=
  ∀ pre1 d a b rest, es = pre1 ++ .atom (.mul d a b) :: rest →
    (¬ NamedBy params (pre ++ pre1) a → σ b ≠ 0) ∧ (¬ NamedBy params (pre ++ pre1) b → σ a ≠ 0)

theorem goodM_nil (pre : List Ev) : GoodM params σ pre [] := fun pre1 _ _ _ _ h => by
  cases pre1 <;> cases h

theorem goodM_single {pre : List Ev} {e : Ev}
    (h : ∀ d a b, e = .atom (.mul d a b) →
      (¬ NamedBy params pre a → σ b ≠ 0) ∧ (¬ NamedBy params pre b → σ a ≠ 0)) :
    GoodM params σ pre [e] := fun pre1 d a b rest he => by
  rcases pre1 with _ | ⟨x, pre1⟩
  · simp only [List.nil_append, List.cons.injEq] at he
    simpa using h d a b he.1
  · simp only [List.cons_append, List.cons.injEq] at he
    cases pre1 <;> cases he.2

theorem goodM_none {pre : List Ev} {es : List Ev} (h : ∀ e ∈ es, ∀ d a b, e ≠ .atom (.mul d a b)) :
    GoodM params σ pre es := fun pre1 d a b rest he => by
  exact absurd rfl (h _ (by rw [he]; simp) d a b)

theorem goodM_append {pre es1 es2 : List Ev} (h1 : GoodM params σ pre es1)
    (h2 : GoodM params σ (pre ++ es1) es2) : GoodM params σ pre (es1 ++ es2) := by
  intro pre1 d a b rest h
  rcases List.append_eq_append_iff.mp h with ⟨a', rfl, h2'⟩ | ⟨c', rfl, h1'⟩
  · simpa [List.append_assoc] using h2 a' d a b rest h2'
  · rcases c' with _ | ⟨x, c''⟩
    · simp only [List.nil_append] at h1'
      simpa using h2 [] d a b rest h1'.symm
    · simp only [List.cons_append, List.cons.injEq] at h1'
      obtain ⟨rfl, -⟩ := h1'
      exact h1 pre1 d a b c'' rfl

/-- The values `vs` added to named values, each named. -/
theorem NInv.nameAll' {N : VMap Unit} {pre : List Ev} (h : NInv N params pre) {vs : List V}
    (hvs : ∀ v ∈ vs, NamedBy params pre v) : NInv (nameAll N vs) params pre := by
  intro v hv
  rcases (contains_nameAll vs N v).mp hv with hv | hv
  · exact hvs v hv
  · exact h v hv

theorem kInv_nameAll {K : VMap Unit} (hK : KInv σ K) {vs : List V} (h : ∀ v ∈ vs, σ v ≠ 0) :
    KInv σ (nameAll K vs) := by
  intro v hv
  rcases (contains_nameAll vs K v).mp hv with hv | hv
  · exact h v hv
  · exact hK v hv

theorem kInv_insert {K : VMap Unit} (hK : KInv σ K) {v : V} (h : σ v ≠ 0) : KInv σ (K.insert v ()) := by
  intro w hw
  rcases (contains_insert K v w).mp hw with rfl | hw
  · exact h
  · exact hK w hw

theorem cnz_ne {c : E} (h : cnz c = true) : c ≠ 0 := by
  rintro rfl
  simp [cnz, limb_zero] at h

theorem kInv_mulNzAtom {K : VMap Unit} (hK : KInv σ K) {a : Atom} (ha : a.Holds rd σ) : KInv σ (mulNzAtom K a) := by
  cases a with
  | const d c =>
    cases hc : cnz c
    · simp only [mulNzAtom, hc, Bool.cond_false]
      exact hK
    · simp only [mulNzAtom, hc, Bool.cond_true]
      exact kInv_insert hK (by simp only [Atom.Holds] at ha; rw [ha]; exact cnz_ne hc)
  | mul d x y =>
    simp only [Atom.Holds] at ha
    cases hd : K.contains d
    · cases hxy : (K.contains x && K.contains y)
      · simp only [mulNzAtom, hd, hxy, Bool.cond_false]
        exact hK
      · simp only [mulNzAtom, hd, hxy, Bool.cond_false, Bool.cond_true]
        simp only [Bool.and_eq_true] at hxy
        exact kInv_insert hK (by rw [ha]; exact mul_ne_zero (hK x hxy.1) (hK y hxy.2))
    · simp only [mulNzAtom, hd, Bool.cond_true]
      have h0 : σ x * σ y ≠ 0 := by rw [← ha]; exact hK d hd
      exact kInv_insert (kInv_insert hK (left_ne_zero_of_mul h0)) (right_ne_zero_of_mul h0)
  | _ => exact hK

theorem mulOk_sound {N K : VMap Unit} {pre : List Ev} (hN : NInv N params pre) (hK : KInv σ K)
    {d a b : V} (h : mulOk N K (.mul d a b) = true) (hm : σ d = σ a * σ b) :
    (¬ NamedBy params pre a → σ b ≠ 0) ∧ (¬ NamedBy params pre b → σ a ≠ 0) := by
  simp only [mulOk, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hab : σ d ≠ 0 → σ a * σ b ≠ 0 := fun h0 ↦ by rw [← hm]; exact h0
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · rcases h1 with (ha | hb) | hd
    · exact absurd (hN a ha) hn
    · exact hK b hb
    · exact right_ne_zero_of_mul (hab (hK d hd))
  · rcases h2 with (hb | ha) | hd
    · exact absurd (hN b hb) hn
    · exact hK a ha
    · exact left_ne_zero_of_mul (hab (hK d hd))

theorem common_sub {N : VMap Unit} {v : V} : ∀ {as : List (List V)}, v ∈ common N as → ∀ {j : ℕ} {a : List V},
    as[j]? = some a → (nameAll N a).contains v = true
  | [], hv, _, _, _ => by simp [common] at hv
  | a0 :: rest, hv, 0, a, h => by
    obtain rfl := Option.some.inj h
    simp only [common, List.map_cons, List.mem_filter] at hv
    exact (contains_nameAll _ N v).mpr (Or.inl hv.1.1)
  | a0 :: rest, hv, j + 1, a, h => by
    simp only [common, List.map_cons, List.mem_filter, List.all_eq_true, List.mem_map] at hv
    have := hv.2 _ ⟨a, List.mem_of_getElem? h, rfl⟩
    simp only [List.contains_iff_mem, List.mem_filter] at this
    exact (contains_nameAll _ N v).mpr (Or.inl this.1)

theorem mnA_get {N K : VMap Unit} : ∀ {arms : List (List Stmt)} {j : ℕ} {arm : List Stmt}, arms[j]? = some arm →
    (mnA N K arms).1 = true → (mnL N K arm).1 = true ∧ (mnA N K arms).2[j]? = some (mnL N K arm).2.2
  | [], _, _, h, _ => by simp at h
  | a :: as, 0, arm, h, hb => by
    obtain rfl := Option.some.inj h
    rw [mnA_cons] at hb ⊢
    simp only [Bool.and_eq_true] at hb
    exact ⟨hb.1, rfl⟩
  | a :: as, j + 1, arm, h, hb => by
    rw [mnA_cons] at hb ⊢
    simp only [Bool.and_eq_true] at hb
    exact mnA_get (by simpa using h) hb.2

mutual
theorem walk1_mn : ∀ (s : Stmt) {N K : VMap Unit} {pre es : List Ev}, (mnS N K s).1 = true →
    NInv N params pre → KInv σ K → outEvs (walk1 σ s) = some es → (∀ e ∈ es, e.Holds rd σ) →
    GoodM params σ pre es ∧ ∀ es', walk1 σ s = .fall es' →
      KInv σ (mnS N K s).2.1 ∧ NInv (nameAll N (mnS N K s).2.2) params (pre ++ es')
  | .atom a, N, K, pre, es, hs, hN, hK, he, hh => by
    simp only [walk1, outEvs, Option.some.injEq] at he
    subst he
    have ha : a.Holds rd σ := hh _ (List.mem_singleton_self _)
    refine ⟨goodM_single fun d x y hd ↦ ?_, fun es' h ↦ ?_⟩
    · cases hd
      exact mulOk_sound hN hK hs ha
    · simp only [walk1, Out.fall.injEq] at h
      subst h
      exact ⟨kInv_mulNzAtom hK ha, hN.nameAll fun v hv ↦ ⟨.atom a, List.mem_singleton_self _, hv⟩⟩
  | .ite c z n, N, K, pre, es, hs, hN, hK, he, hh => by
    have hNc : NInv (N.insert c ()) params (pre ++ [.inK c]) :=
      hN.insert ⟨.inK c, List.mem_singleton_self _, List.mem_singleton_self _⟩
    rw [mnS_ite] at hs ⊢
    simp only [Bool.and_eq_true] at hs
    rw [walk1, outEvs_pre] at he
    obtain ⟨es1, h1, rfl⟩ := Option.map_eq_some_iff.mp he
    have hh1 : ∀ e ∈ es1, e.Holds rd σ := fun e he' ↦ hh e (List.mem_append_right _ he')
    have hb : GoodM params σ (pre ++ [.inK c]) es1 ∧ ∀ es', (if σ c = 0 then walk σ z else walk σ n) = .fall es' →
        NInv (nameAll N (c :: common (N.insert c ()) [(mnL (N.insert c ()) K z).2.2,
          (mnL (N.insert c ()) K n).2.2])) params (pre ++ [.inK c] ++ es') := by
      by_cases h0 : σ c = 0
      · rw [ite_eq_left h0] at h1 ⊢
        obtain ⟨hg, hf⟩ := walk_mn z hs.1 hNc hK h1 hh1
        refine ⟨hg, fun es' hw ↦ ?_⟩
        have hN' := (hf es' hw).2
        refine NInv.cons_insert (NInv.nameAll' (NInv.append hNc es') fun v hv ↦ hN' v ?_)
        exact common_sub hv (j := 0) rfl
      · rw [ite_eq_right h0] at h1 ⊢
        obtain ⟨hg, hf⟩ := walk_mn n hs.2 hNc hK h1 hh1
        refine ⟨hg, fun es' hw ↦ ?_⟩
        have hN' := (hf es' hw).2
        refine NInv.cons_insert (NInv.nameAll' (NInv.append hNc es') fun v hv ↦ hN' v ?_)
        exact common_sub hv (j := 1) rfl
    refine ⟨goodM_append (goodM_single fun _ _ _ h ↦ by cases h) hb.1, fun es' h ↦ ⟨hK, ?_⟩⟩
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
  | .match_ x arms, N, K, pre, es, hs, hN, hK, he, hh => by
    rw [mnS_match] at hs ⊢
    rw [walk1] at he
    obtain ⟨k, arm, hk, hwa, hg, hf⟩ := walkArms_mn x arms 0 hs hN hK he hh
    obtain ⟨-, hget⟩ := mnA_get (N := N) (K := K) hk hs
    refine ⟨hg, fun es' h ↦ ⟨hK, ?_⟩⟩
    rw [walk1, hwa] at h
    have hN' := hf es' h
    exact NInv.nameAll' (NInv.append hN es') fun v hv ↦ hN' v (common_sub hv hget)
  | .call f args rets, N, K, pre, es, _, hN, hK, he, _ => by
    simp only [walk1, outEvs, Option.some.injEq] at he
    subst he
    refine ⟨goodM_single (fun _ _ _ h ↦ by cases h), fun es' h ↦ ⟨hK, ?_⟩⟩
    simp only [walk1, Out.fall.injEq] at h
    subst h
    exact hN.nameAll fun v hv ↦ ⟨.call f args rets, List.mem_singleton_self _, hv⟩
  | .callIf c f args, N, K, pre, es, _, hN, hK, he, _ => by
    simp only [walk1, outEvs, Option.some.injEq] at he
    subst he
    refine ⟨goodM_none fun e he d a b ↦ ?_, fun es' h ↦ ⟨hK, ?_⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact fun h ↦ by cases h
      · split_ifs <;> exact fun h ↦ by cases h
    · simp only [walk1, Out.fall.injEq] at h
      subst h
      have h1 := hN.insert (c := c) (es := [.inK c]) ⟨.inK c, List.mem_singleton_self _, List.mem_singleton_self _⟩
      have h2 := h1.nameAll (vs := args) (es := [if σ c = 0 then .skip f args else .call f args []])
        fun v hv ↦ ⟨_, List.mem_singleton_self _, by split_ifs <;> simpa [Ev.names, Ev.uses] using hv⟩
      have hp : pre ++ [Ev.inK c, if σ c = 0 then Ev.skip f args else Ev.call f args []] =
          pre ++ [.inK c] ++ [if σ c = 0 then Ev.skip f args else Ev.call f args []] := by simp
      rw [hp]
      exact NInv.cons_insert h2
  | .dispatch x fs args rets, N, K, pre, es, _, hN, hK, he, _ => by
    rw [walk1] at he
    obtain ⟨f, hf⟩ := pick_evs fs 0 he
    rw [hf] at he
    simp only [outEvs, Option.some.injEq] at he
    subst he
    refine ⟨goodM_single (fun _ _ _ h ↦ by cases h), fun es' h ↦ ⟨hK, ?_⟩⟩
    rw [walk1, hf, Out.fall.injEq] at h
    subst h
    exact hN.nameAll fun v hv ↦ ⟨.call f args rets, List.mem_singleton_self _, hv⟩
  | .ret vs, N, K, pre, es, _, _, _, he, _ => by
    simp only [walk1, outEvs, Option.some.injEq] at he
    subst he
    exact ⟨goodM_nil pre, fun es' h ↦ by simp [walk1] at h⟩

theorem walk_mn : ∀ (ss : List Stmt) {N K : VMap Unit} {pre es : List Ev}, (mnL N K ss).1 = true →
    NInv N params pre → KInv σ K → outEvs (walk σ ss) = some es → (∀ e ∈ es, e.Holds rd σ) →
    GoodM params σ pre es ∧ ∀ es', walk σ ss = .fall es' →
      KInv σ (mnL N K ss).2.1 ∧ NInv (nameAll N (mnL N K ss).2.2) params (pre ++ es')
  | [], N, K, pre, es, _, hN, hK, he, _ => by
    simp only [walk, outEvs, Option.some.injEq] at he
    subst he
    refine ⟨goodM_nil pre, fun es' h ↦ ?_⟩
    simp only [walk, Out.fall.injEq] at h
    subst h
    rw [List.append_nil]
    exact ⟨hK, hN⟩
  | s :: ss, N, K, pre, es, hs, hN, hK, he, hh => by
    rw [mnL_cons] at hs ⊢
    simp only [Bool.and_eq_true] at hs
    rw [walk] at he
    cases h1 : walk1 σ s with
    | fall es1 =>
      rw [h1, Out.seq, outEvs_pre] at he
      obtain ⟨es2, h2, rfl⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨hg1, hf1⟩ := walk1_mn s hs.1 hN hK (by rw [h1]; rfl)
        fun e he' ↦ hh e (List.mem_append_left _ he')
      obtain ⟨hK1, hN1⟩ := hf1 es1 h1
      obtain ⟨hg2, hf2⟩ := walk_mn ss hs.2 hN1 hK1 h2 fun e he' ↦ hh e (List.mem_append_right _ he')
      refine ⟨goodM_append hg1 hg2, fun es' h ↦ ?_⟩
      rw [walk, h1, Out.seq] at h
      cases h3 : walk σ ss with
      | fall es3 =>
        rw [h3] at h
        simp only [Out.pre, Out.fall.injEq] at h
        subst h
        obtain ⟨hK2, hN2⟩ := hf2 es3 h3
        refine ⟨hK2, ?_⟩
        rw [nameAll_append, ← List.append_assoc]
        exact hN2
      | ret _ _ => rw [h3] at h; simp [Out.pre] at h
      | stuck => rw [h3] at h; simp [Out.pre] at h
    | ret es1 vs =>
      rw [h1, Out.seq] at he
      refine ⟨(walk1_mn s hs.1 hN hK (by rw [h1]; exact he) hh).1, fun es' h ↦ ?_⟩
      rw [walk, h1, Out.seq] at h
      cases h
    | stuck =>
      rw [h1, Out.seq] at he
      simp [outEvs] at he

theorem walkArms_mn (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ) {N K : VMap Unit} {pre es : List Ev},
    (mnA N K arms).1 = true → NInv N params pre → KInv σ K → outEvs (walkArms σ x j arms) = some es →
    (∀ e ∈ es, e.Holds rd σ) → ∃ (k : ℕ) (arm : List Stmt), arms[k]? = some arm ∧ walkArms σ x j arms = walk σ arm ∧
      GoodM params σ pre es ∧ ∀ es', walk σ arm = .fall es' → NInv (nameAll N (mnL N K arm).2.2) params (pre ++ es')
  | [], _, N, K, pre, es, _, _, _, he, _ => by simp [walkArms, outEvs] at he
  | a :: as, j, N, K, pre, es, hs, hN, hK, he, hh => by
    rw [mnA_cons] at hs
    simp only [Bool.and_eq_true] at hs
    by_cases hx : σ x = ofK (addressOfIndex j)
    · have hw : walkArms σ x j (a :: as) = walk σ a := by rw [walkArms, ite_eq_left hx]
      rw [hw] at he
      obtain ⟨hg, hf⟩ := walk_mn a hs.1 hN hK he hh
      exact ⟨0, a, rfl, hw, hg, fun es' h ↦ (hf es' h).2⟩
    · have hw : walkArms σ x j (a :: as) = walkArms σ x (j + 1) as := by rw [walkArms, ite_eq_right hx]
      rw [hw] at he
      obtain ⟨k, arm, hk, hwa, hg, hf⟩ := walkArms_mn x as (j + 1) hs.2 hN hK he hh
      exact ⟨k + 1, arm, by simpa using hk, hw.trans hwa, hg, hf⟩
end

/-- **The check is sound**: on a path the body returns along whose events hold, the listed values
nonzero, every `mul` back-solving a factor not named before it has its other factor nonzero. -/
theorem mulNzB_sound {nz : List V} {fn : Fn} (h : mulNzB nz fn = true) (hnz : ∀ v ∈ nz, σ v ≠ 0)
    {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) (hh : ∀ e ∈ es, e.Holds rd σ) :
    ∀ pre d a b rest, es = pre ++ .atom (.mul d a b) :: rest →
      (¬ NamedBy fn.params pre a → σ b ≠ 0) ∧ (¬ NamedBy fn.params pre b → σ a ≠ 0) := by
  intro pre d a b rest he
  have h0 : NInv (nameAll {} fn.params) fn.params [] := fun v hv => by
    rcases (contains_nameAll fn.params {} v).mp hv with hv | hv
    · exact Or.inl hv
    · simp [KMap.contains] at hv
  have hK0 : KInv σ (nameAll {} nz) := fun v hv => by
    rcases (contains_nameAll nz {} v).mp hv with hv | hv
    · exact hnz v hv
    · simp [KMap.contains] at hv
  simpa using (walk_mn fn.body h h0 hK0 (by rw [hw]; rfl) hh).1 pre d a b rest he

end Sound

end

end LeanVM.Guest.Res

/-- info: 'LeanVM.Guest.Res.mulNzB_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Res.mulNzB_sound
