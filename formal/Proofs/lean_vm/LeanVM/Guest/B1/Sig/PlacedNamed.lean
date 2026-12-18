/-
  LeanVM.Guest.B1.Sig.PlacedNamed

  A placed `KECCAK`'s outputs among a set of values are named before it, on every path: a kernel-checked pass over
  a function's body keeping the values of the set surely named.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZero
public import LeanVM.Compiler.StoresNamed

/-!
# Placed writes onto named values

`PlacedZero` shows a placed write's cells canonical slots outside a function's bad values (`badList`). A bad value's
cells are not fresh: `Tree.PlacedZero` asks nothing of an output named before its write (`Step.Named`), and each bad
value is, its grid hinted or its cell written before the chain's last step merges into it.

`nmL Bm S ss`: one pass over a block keeping the values of the set `Bm` surely named (`S`, a set as `PlacedZero`'s
`has`): each statement's events' names, a branch's blocks from the state before it with its condition named, the pass
going on with the values every block that falls through names (`meetO`). A placed `KECCAK` needs its outputs of `Bm`
named (`namedOk`). `nmL_sound`: on a path through the block, every placed `KECCAK`'s outputs of `Bm` are named before
it (`GoodN`). `nmL_chain` joins the passes of a block's chunks.
-/

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-! ## The pass -/

/-- `S` with the values of `vs` that `Bm` holds. -/
def putIn (Bm : ℕ) : ℕ → List V → ℕ
  | S, [] => S
  | S, v :: vs => putIn Bm (if has Bm v then put S v else S) vs

/-- A placed `KECCAK`'s outputs of `Bm` are in `S`. -/
def namedOk (Bm S : ℕ) : Atom → Bool
  | .keccak _ outs f => f.place.isNone || outs.all fun v ↦ !has Bm v || has S v
  | _ => true

mutual
/-- **A statement's pass** from the named values `S`: its check, and the values named after it on every path that
falls through it (`none`: none does). -/
def nm1 (Bm S : ℕ) : Stmt → Bool × Option ℕ
  | .atom a => (namedOk Bm S a, some (putIn Bm S (atomNames a)))
  | .ite c z n => match nmL Bm (putIn Bm S [c]) z, nmL Bm (putIn Bm S [c]) n with
    | (bz, oz), (bn, on) => (bz && bn, meetO oz on)
  | .match_ _ arms => nmA Bm S arms
  | .call _ args rets => (true, some (putIn Bm S (args ++ rets)))
  | .callIf c _ args => (true, some (putIn Bm S (c :: args)))
  | .dispatch _ _ args rets => (true, some (putIn Bm S (args ++ rets)))
  | .ret _ => (true, none)

/-- **A block's pass.** -/
def nmL (Bm S : ℕ) : List Stmt → Bool × Option ℕ
  | [] => (true, some S)
  | x :: xs => match nm1 Bm S x with
    | (b, none) => (b, none)
    | (b, some S1) => match nmL Bm S1 xs with
      | (b2, o2) => (b && b2, o2)

/-- **The arms' passes.** -/
def nmA (Bm S : ℕ) : List (List Stmt) → Bool × Option ℕ
  | [] => (true, none)
  | a :: as => match nmL Bm S a, nmA Bm S as with
    | (b, o), (bs, os) => (b && bs, meetO o os)
end

/-- **The check of a function**: its placed `KECCAK`s' outputs of `Bm` named before them, from its parameters. -/
def nmB (Bm : ℕ) (fn : Fn) : Bool := (nmL Bm (putIn Bm 0 fn.params) fn.body).1

theorem nm1_ite (Bm S : ℕ) (c : V) (z n : List Stmt) :
    nm1 Bm S (.ite c z n) = ((nmL Bm (putIn Bm S [c]) z).1 && (nmL Bm (putIn Bm S [c]) n).1,
      meetO (nmL Bm (putIn Bm S [c]) z).2 (nmL Bm (putIn Bm S [c]) n).2) := by
  simp only [nm1]

theorem nmA_cons (Bm S : ℕ) (a : List Stmt) (as : List (List Stmt)) :
    nmA Bm S (a :: as) = ((nmL Bm S a).1 && (nmA Bm S as).1, meetO (nmL Bm S a).2 (nmA Bm S as).2) := by
  simp only [nmA]

theorem nmL_cons_none {Bm S : ℕ} {x : Stmt} {xs : List Stmt} {b : Bool} (h : nm1 Bm S x = (b, none)) :
    nmL Bm S (x :: xs) = (b, none) := by
  simp only [nmL, h]

theorem nmL_cons_some {Bm S S1 : ℕ} {x : Stmt} {xs : List Stmt} {b : Bool} (h : nm1 Bm S x = (b, some S1)) :
    nmL Bm S (x :: xs) = (b && (nmL Bm S1 xs).1, (nmL Bm S1 xs).2) := by
  simp only [nmL, h]

/-! ## Chunks -/

/-- **The pass over a block in two parts**: the first falling through to `S1` with its check, the second's. -/
theorem nmL_append {Bm : ℕ} : ∀ {S S1 : ℕ} (xs ys : List Stmt), nmL Bm S xs = (true, some S1) →
    nmL Bm S (xs ++ ys) = nmL Bm S1 ys
  | S, S1, [], ys, h => by
    simp only [nmL, Prod.mk.injEq, Option.some.injEq, true_and] at h
    subst h
    rfl
  | S, S1, x :: xs, ys, h => by
    rcases h1 : nm1 Bm S x with ⟨b, _ | S2⟩
    · rw [nmL_cons_none h1] at h
      cases h
    · rw [nmL_cons_some h1, Prod.mk.injEq, Bool.and_eq_true] at h
      obtain ⟨⟨rfl, h2⟩, h3⟩ := h
      rw [List.cons_append, nmL_cons_some h1, nmL_append xs ys (Prod.ext h2 h3), Bool.true_and]

/-- **The pass over chunks**: chunk `i` from the state `St i` falls through to `St (i + 1)` with its check, and the
last block's check holds from `St cs.length`. -/
theorem nmL_chain {Bm : ℕ} (St : ℕ → ℕ) (last : List Stmt) :
    ∀ (cs : List (List Stmt)) (i : ℕ), (∀ k < cs.length, nmL Bm (St (i + k)) (cs.getD k []) = (true, some (St (i + k + 1)))) →
      (nmL Bm (St (i + cs.length)) last).1 = true → (nmL Bm (St i) (cs.flatten ++ last)).1 = true
  | [], i, _, hl => by simpa using hl
  | c :: cs, i, h, hl => by
    rw [List.flatten_cons, List.append_assoc, nmL_append c _ (by simpa using h 0 (by simp))]
    refine nmL_chain St last cs (i + 1) (fun k hk ↦ ?_) (by simpa [Nat.add_assoc, Nat.add_comm 1] using hl)
    have := h (k + 1) (by simp; omega)
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

/-! ## Soundness -/

section Sound

variable {Bm : ℕ} {params : List V} {σ : Val}

/-- Every value of `S` is named by the parameters or the events `pre`. -/
def NmInv (S : ℕ) (params : List V) (pre : List Ev) : Prop := ∀ v, has S v = true → NamedBy params pre v

theorem NmInv.append {S : ℕ} {pre : List Ev} (h : NmInv S params pre) (more : List Ev) :
    NmInv S params (pre ++ more) := fun v hv ↦
  Compiler.namedBy_append (h v hv) more

theorem NmInv.land_left {a : ℕ} {pre : List Ev} (h : NmInv a params pre) (b : ℕ) : NmInv (a &&& b) params pre :=
  fun v hv ↦ h v (has_land hv).1

theorem NmInv.land_right (a : ℕ) {b : ℕ} {pre : List Ev} (h : NmInv b params pre) : NmInv (a &&& b) params pre :=
  fun v hv ↦ h v (has_land hv).2

theorem has_putIn : ∀ (vs : List V) {S : ℕ} {v : V}, has (putIn Bm S vs) v = true → has S v = true ∨ v ∈ vs
  | [], S, v, h => Or.inl h
  | w :: ws, S, v, h => by
    rcases has_putIn ws h with h | h
    · split_ifs at h
      · rcases has_put h with h | rfl
        · exact Or.inl h
        · exact Or.inr List.mem_cons_self
      · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- The values of `vs` added, each named by an event of `es`. -/
theorem NmInv.putIn {S : ℕ} {pre : List Ev} (h : NmInv S params pre) {vs : List V} {es : List Ev}
    (hvs : ∀ v ∈ vs, ∃ e ∈ es, v ∈ e.names) : NmInv (PlacedZero.putIn Bm S vs) params (pre ++ es) := by
  intro v hv
  rcases has_putIn _ hv with hv | hv
  · exact Compiler.namedBy_append (h v hv) es
  · obtain ⟨e, he, hn⟩ := hvs v hv
    exact Or.inr ⟨e, List.mem_append_right _ he, hn⟩

/-- **Every placed `KECCAK` of `es` after `pre` has its outputs of `Bm` named before it.** -/
def GoodN (Bm : ℕ) (params : List V) (pre es : List Ev) : Prop :=
  ∀ pre1 ins outs f rest, es = pre1 ++ .atom (.keccak ins outs f) :: rest → f.place.isSome = true →
    ∀ v ∈ outs, has Bm v = true → NamedBy params (pre ++ pre1) v

theorem goodN_nil (pre : List Ev) : GoodN Bm params pre [] := fun pre1 _ _ _ _ h ↦ by
  cases pre1 <;> cases h

theorem goodN_single {pre : List Ev} {e : Ev}
    (h : ∀ ins outs f, e = .atom (.keccak ins outs f) → f.place.isSome = true →
      ∀ v ∈ outs, has Bm v = true → NamedBy params pre v) :
    GoodN Bm params pre [e] := fun pre1 ins outs f rest he ↦ by
  rcases pre1 with _ | ⟨x, pre1⟩
  · simp only [List.nil_append, List.cons.injEq] at he
    simpa using h ins outs f he.1
  · simp only [List.cons_append, List.cons.injEq] at he
    cases pre1 <;> cases he.2

theorem goodN_none {pre : List Ev} {e : Ev} (he : ∀ a, e ≠ .atom a) : GoodN Bm params pre [e] :=
  goodN_single fun _ _ _ h ↦ absurd h (he _)

theorem goodN_append {pre es1 es2 : List Ev} (h1 : GoodN Bm params pre es1)
    (h2 : GoodN Bm params (pre ++ es1) es2) : GoodN Bm params pre (es1 ++ es2) := by
  intro pre1 ins outs f rest h hp
  rcases List.append_eq_append_iff.mp h with ⟨a', rfl, h2'⟩ | ⟨c', rfl, h1'⟩
  · simpa [List.append_assoc] using h2 a' ins outs f rest h2' hp
  · rcases c' with _ | ⟨x, c''⟩
    · simp only [List.nil_append] at h1'
      simpa using h2 [] ins outs f rest h1'.symm hp
    · simp only [List.cons_append, List.cons.injEq] at h1'
      obtain ⟨rfl, -⟩ := h1'
      exact h1 pre1 ins outs f c'' rfl hp

/-- The pass' conclusion on a path from `pre`: its placed writes' outputs named, and on falling through the values
named after it. -/
def NmOk (Bm : ℕ) (params : List V) (pre : List Ev) (p : Bool × Option ℕ) (o : Out) : Prop :=
  ∀ es, Compiler.outEvs o = some es → GoodN Bm params pre es ∧
    ∀ es', o = .fall es' → ∃ S', p.2 = some S' ∧ NmInv S' params (pre ++ es')

theorem nmOk_meet_left {pre : List Ev} {o : Out} {b : Bool} {p : Option ℕ} (q : Option ℕ)
    (h : NmOk Bm params pre (b, p) o) : NmOk Bm params pre (b, meetO p q) o := fun es he ↦ by
  refine ⟨(h es he).1, fun es' hf ↦ ?_⟩
  obtain ⟨S', hS', hI⟩ := (h es he).2 es' hf
  simp only at hS'
  subst hS'
  cases q with
  | none => exact ⟨S', rfl, hI⟩
  | some q => exact ⟨_, rfl, hI.land_left q⟩

theorem nmOk_meet_right {pre : List Ev} {o : Out} {b : Bool} {q : Option ℕ} (p : Option ℕ)
    (h : NmOk Bm params pre (b, q) o) : NmOk Bm params pre (b, meetO p q) o := fun es he ↦ by
  refine ⟨(h es he).1, fun es' hf ↦ ?_⟩
  obtain ⟨S', hS', hI⟩ := (h es he).2 es' hf
  simp only at hS'
  subst hS'
  cases p with
  | none => exact ⟨S', rfl, hI⟩
  | some p => exact ⟨_, rfl, hI.land_right p⟩

theorem nmOk_pre {pre : List Ev} {o : Out} {p : Bool × Option ℕ} {e : Ev} (he : ∀ a, e ≠ .atom a)
    (h : NmOk Bm params (pre ++ [e]) p o) : NmOk Bm params pre p (o.pre [e]) := fun es hes ↦ by
  rw [Compiler.outEvs_pre] at hes
  obtain ⟨es1, h1, rfl⟩ := Option.map_eq_some_iff.mp hes
  refine ⟨goodN_append (goodN_none he) ((h es1 h1).1), fun es' hf ↦ ?_⟩
  cases o with
  | fall es2 =>
    simp only [Out.pre, Out.fall.injEq] at hf
    subst hf
    simpa [List.append_assoc] using (h es1 h1).2 es2 rfl
  | ret _ _ => simp [Out.pre] at hf
  | stuck => simp [Out.pre] at hf

mutual
/-- **A statement's pass is sound.** -/
theorem nm1_sound : ∀ (x : Stmt) {S : ℕ} {pre : List Ev}, (nm1 Bm S x).1 = true → NmInv S params pre →
    NmOk Bm params pre (nm1 Bm S x) (walk1 σ x)
  | .atom a, S, pre, hs, hN => by
    intro es he
    simp only [walk1, Compiler.outEvs, Option.some.injEq] at he
    subst he
    refine ⟨goodN_single fun ins outs f ha hp v hv hb ↦ ?_, fun es' h ↦ ?_⟩
    · simp only [Ev.atom.injEq] at ha
      subst ha
      simp only [nm1, namedOk, Bool.or_eq_true, Option.isNone_iff_eq_none, List.all_eq_true, Bool.not_eq_true',
        ] at hs
      rcases hs with hs | hs
      · rw [hs] at hp; cases hp
      · rcases hs v hv with h | h
        · rw [h] at hb; cases hb
        · simpa using hN v h
    · simp only [walk1, Out.fall.injEq] at h
      subst h
      exact ⟨_, rfl, hN.putIn fun v hv ↦ ⟨.atom a, List.mem_singleton_self _, by simpa [Ev.names] using hv⟩⟩
  | .ite c z n, S, pre, hs, hN => by
    have hNc : NmInv (putIn Bm S [c]) params (pre ++ [.inK c]) :=
      hN.putIn fun v hv ↦ ⟨.inK c, List.mem_singleton_self _, by simpa [Ev.names, Ev.uses] using hv⟩
    rw [nm1_ite] at hs ⊢
    simp only [Bool.and_eq_true] at hs
    rw [walk1]
    refine nmOk_pre (fun _ h ↦ by cases h) ?_
    by_cases h0 : σ c = 0
    · rw [ite_eq_left h0]
      exact nmOk_meet_left _ (nmL_sound z hs.1 hNc)
    · rw [ite_eq_right h0]
      exact nmOk_meet_right _ (nmL_sound n hs.2 hNc)
  | .match_ x arms, S, pre, hs, hN => by
    rw [walk1]
    exact nmA_sound x arms 0 hs hN
  | .call f args rets, S, pre, _, hN => by
    intro es he
    simp only [walk1, Compiler.outEvs, Option.some.injEq] at he
    subst he
    refine ⟨goodN_none (fun _ h ↦ by cases h), fun es' h ↦ ?_⟩
    simp only [walk1, Out.fall.injEq] at h
    subst h
    exact ⟨_, rfl, hN.putIn fun v hv ↦ ⟨.call f args rets, List.mem_singleton_self _, by
      simpa [Ev.names, Ev.uses] using hv⟩⟩
  | .callIf c f args, S, pre, _, hN => by
    intro es he
    simp only [walk1, Compiler.outEvs, Option.some.injEq] at he
    subst he
    refine ⟨goodN_append (es1 := [.inK c]) (goodN_none fun _ h ↦ by cases h)
      (goodN_none fun _ h ↦ by split_ifs at h), fun es' h ↦ ?_⟩
    simp only [walk1, Out.fall.injEq] at h
    subst h
    refine ⟨_, rfl, hN.putIn fun v hv ↦ ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨.inK v, List.mem_cons_self, by simp [Ev.names, Ev.uses]⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by split_ifs <;> simpa [Ev.names, Ev.uses] using hv⟩
  | .dispatch x fs args rets, S, pre, _, hN => by
    intro es he
    rw [walk1] at he
    obtain ⟨f, hf⟩ := Compiler.pick_evs fs 0 he
    rw [hf] at he
    simp only [Compiler.outEvs, Option.some.injEq] at he
    subst he
    refine ⟨goodN_none (fun _ h ↦ by cases h), fun es' h ↦ ?_⟩
    rw [walk1, hf, Out.fall.injEq] at h
    subst h
    exact ⟨_, rfl, hN.putIn fun v hv ↦ ⟨.call f args rets, List.mem_singleton_self _, by
      simpa [Ev.names, Ev.uses] using hv⟩⟩
  | .ret vs, S, pre, _, _ => by
    intro es he
    simp only [walk1, Compiler.outEvs, Option.some.injEq] at he
    subst he
    exact ⟨goodN_nil pre, fun es' h ↦ by simp [walk1] at h⟩

/-- **A block's pass is sound.** -/
theorem nmL_sound : ∀ (ss : List Stmt) {S : ℕ} {pre : List Ev}, (nmL Bm S ss).1 = true → NmInv S params pre →
    NmOk Bm params pre (nmL Bm S ss) (walk σ ss)
  | [], S, pre, _, hN => by
    intro es he
    simp only [walk, Compiler.outEvs, Option.some.injEq] at he
    subst he
    refine ⟨goodN_nil pre, fun es' h ↦ ?_⟩
    simp only [walk, Out.fall.injEq] at h
    subst h
    exact ⟨S, rfl, by simpa using hN⟩
  | x :: xs, S, pre, hs, hN => by
    intro es he
    rw [walk] at he ⊢
    rcases h1 : nm1 Bm S x with ⟨b, _ | S1⟩
    · rw [nmL_cons_none h1] at hs ⊢
      have hx := nm1_sound x (by rw [h1]; exact hs) hN
      rw [h1] at hx
      cases hw : walk1 σ x with
      | fall es1 =>
        obtain ⟨-, hf⟩ := hx es1 (by rw [hw]; rfl)
        obtain ⟨S', hS', -⟩ := hf es1 hw
        cases hS'
      | ret es1 vs =>
        rw [hw, Out.seq] at he
        exact ⟨(hx es (by rw [hw]; exact he)).1, fun es' h ↦ by simp [Out.seq] at h⟩
      | stuck => rw [hw] at he; simp [Out.seq, Compiler.outEvs] at he
    · rw [nmL_cons_some h1] at hs ⊢
      simp only [Bool.and_eq_true] at hs
      have hx := nm1_sound x (by rw [h1]; exact hs.1) hN
      rw [h1] at hx
      cases hw : walk1 σ x with
      | fall es1 =>
        obtain ⟨hg1, hf1⟩ := hx es1 (by rw [hw]; rfl)
        obtain ⟨S', hS', hI⟩ := hf1 es1 hw
        cases hS'
        rw [hw, Out.seq, Compiler.outEvs_pre] at he
        obtain ⟨es2, h2, rfl⟩ := Option.map_eq_some_iff.mp he
        obtain ⟨hg2, hf2⟩ := nmL_sound xs hs.2 hI es2 h2
        refine ⟨goodN_append hg1 hg2, fun es' h ↦ ?_⟩
        rw [Out.seq] at h
        cases h3 : walk σ xs with
        | fall es3 =>
          rw [h3] at h
          simp only [Out.pre, Out.fall.injEq] at h
          subst h
          simpa [List.append_assoc] using hf2 es3 h3
        | ret _ _ => rw [h3] at h; simp [Out.pre] at h
        | stuck => rw [h3] at h; simp [Out.pre] at h
      | ret es1 vs =>
        rw [hw, Out.seq] at he
        exact ⟨(hx es (by rw [hw]; exact he)).1, fun es' h ↦ by simp [Out.seq] at h⟩
      | stuck => rw [hw] at he; simp [Out.seq, Compiler.outEvs] at he

/-- **The arms' passes are sound** on the arm a path takes. -/
theorem nmA_sound (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ) {S : ℕ} {pre : List Ev},
    (nmA Bm S arms).1 = true → NmInv S params pre → NmOk Bm params pre (nmA Bm S arms) (walkArms σ x j arms)
  | [], _, S, pre, _, _ => by intro es he; simp [walkArms, Compiler.outEvs] at he
  | a :: as, j, S, pre, hs, hN => by
    rw [nmA_cons] at hs ⊢
    simp only [Bool.and_eq_true] at hs
    rw [walkArms]
    split_ifs
    · exact nmOk_meet_left _ (nmL_sound a hs.1 hN)
    · exact nmOk_meet_right _ (nmA_sound x as (j + 1) hs.2 hN)
end

/-- **The check is sound**: on a path a function's body returns along, each placed `KECCAK`'s outputs of `Bm` are
named before it. -/
theorem nmB_sound {fn : Fn} (h : nmB Bm fn = true) {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) :
    GoodN Bm fn.params [] es := by
  have h0 : NmInv (putIn Bm 0 fn.params) fn.params [] := fun v hv ↦ by
    rcases has_putIn _ hv with hv | hv
    · rw [not_has_zero] at hv; cases hv
    · exact Or.inl hv
  exact (nmL_sound (σ := σ) fn.body h h0 es (by rw [hw]; rfl)).1

end Sound

end

end LeanVM.Guest.B1.Sig.PlacedZero
