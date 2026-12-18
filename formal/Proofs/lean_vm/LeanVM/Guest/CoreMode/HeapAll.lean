/-
  LeanVM.Guest.CoreMode.HeapAll

  The heap certificates of every function, checked one function at a time: what
  `HeapModed.CertOk` asks of a function from its own data, and the lookups by id.
-/

module

public import LeanVM.Guest.CoreMode.HeapModed

/-!
# Every function's heap certificate

`scripts/core-mode/heapall.py --emit` writes each function's certificate (`Fn.«f».hcert`), its view of
its callees' signatures (`Fn.«f».csigs`, each its callee's own `CoreMode.HcSig.«g».sig`) and, per
function, `LocalOk`: the checks of `HeapModed.CertOk` that read only the function's own data
(`heapOkC` at its view with its own signature first, every callee listed, its powers of `g`, its
stores, hints and frame run cells). The guest's lookups (`Gen/Hc.lean`) are tries keyed by the
function's id (`idLook`); `certOk_of_local` adds the agreement
of the view with the callees' own signatures and gives `CertOk` at the view `(f, (hc f).sig) :: cs`.
The windowed checks (`GenW/`) state `heapOkC` at the signatures as `sigOfL` reads them;
`heap_of_sigOfL` turns that into the view's.
-/

namespace LeanVM.Guest.HeapAll

open LeanVM.Core LeanVM.Guest.CoreMode LeanVM.Guest.HeapModed
open LeanVM.Guest.Exec (PowTree Trie)
open LeanVM.Guest.Bridge (stmtsOf)

@[expose] public section

/-- **A function's own checks**: `heapOkC` at its view `cs` of its callees with its own signature
first, every callee listed, its powers' table, its stores of named values, its heap hints within
their counts, its frame run cells within their runs, no word at a cell, no frame run cell at a read or a call. -/
structure LocalOk (pows : PowTree) (H : HCert) (cs : List (FnId × HSig)) (fn : Fn) : Prop where
  heap : heapOkC pows (sigL ((fn.id, H.sig) :: cs)) fn H = true
  called : calledInB ((fn.id, H.sig) :: cs) fn.body = true
  powsOk : pows.Ok
  stores : Compiler.storesNamedB (fun d p off ↦ (H.readWit d p off).isSome) fn = true
  hints : hintsLenB fn = true
  fasIn : fasInRunB H fn = true
  ders : H.ders = []
  far : H.far = []
  fac : H.fac = []

theorem sigL_cons_self (n : FnId) (s : HSig) (cs : List (FnId × HSig)) : sigL ((n, s) :: cs) n = s := by
  simp [sigL]

theorem sigL_eq_lookup : ∀ (cs : List (FnId × HSig)) (g : FnId), sigL cs g = (cs.lookup g).getD {}
  | [], _ => rfl
  | (n, s) :: cs, g => by
    by_cases h : g = n
    · subst h
      simp [sigL, List.lookup]
    · have ih := sigL_eq_lookup cs g
      have h1 : (n == g) = false := by simpa [beq_iff_eq] using Ne.symm h
      have h2 : (g == n) = false := by simpa [beq_iff_eq] using h
      simp only [sigL, List.find?_cons, h1, List.lookup, h2] at ih ⊢
      exact ih

/-- **The view with its own signature first** is the signatures as `CFun.sigOf` reads them (the
windowed checks' form). -/
theorem sigL_cons_eq (n : FnId) (s : HSig) (cs : List (FnId × HSig)) :
    sigL ((n, s) :: cs) = fun g ↦ bif g == n then s else (cs.lookup g).getD {} := by
  funext g
  by_cases h : g = n
  · subst h
    simp [sigL]
  · have h1 : (n == g) = false := by simpa [beq_iff_eq] using Ne.symm h
    have h2 : (g == n) = false := by simpa [beq_iff_eq] using h
    rw [← sigL_eq_lookup]
    simp only [sigL, List.find?_cons, h1, h2, Bool.cond_false]

theorem sigLookup_eq : ∀ (cs : List (FnId × HSig)) (g : FnId), sigLookup cs g = (cs.lookup g).getD {}
  | [], _ => rfl
  | (n, s) :: cs, g => by
    by_cases h : n = g
    · subst h
      simp [sigLookup, List.lookup]
    · have h1 : Nat.beq n g = false := Nat.beq_eq_false_iff.mpr h
      have h2 : (g == n) = false := by simpa [beq_iff_eq] using Ne.symm h
      have ih := sigLookup_eq cs g
      simp only [sigLookup, h1, List.lookup, h2] at ih ⊢
      exact ih

/-- **The view with its own signature first** is the signatures as the windowed checks read them
(`sigOfL`, `heapwin.py`'s `sigW`). -/
theorem heap_of_sigOfL {pows : PowTree} {fn : Fn} {H : HCert} {cs : List (FnId × HSig)}
    (h : heapOkC pows (sigOfL fn.id H.sig cs) fn H = true) :
    heapOkC pows (sigL ((fn.id, H.sig) :: cs)) fn H = true := by
  have hfun : sigOfL fn.id H.sig cs = fun g ↦ bif g == fn.id then H.sig else (cs.lookup g).getD {} := by
    funext g
    by_cases hg : g = fn.id
    · subst hg
      simp [sigOfL]
    · have h1 : Nat.beq g fn.id = false := Nat.beq_eq_false_iff.mpr hg
      have h2 : (g == fn.id) = false := by simpa [beq_iff_eq] using hg
      simp only [sigOfL, h1, h2, Bool.cond_false, sigLookup_eq]
  rw [sigL_cons_eq, ← hfun]
  exact h

theorem agree_nil {hc : FnId → HCert} : ∀ p ∈ ([] : List (FnId × HSig)), (hc p.1).sig = p.2 := by
  simp

theorem agree_cons {hc : FnId → HCert} {g : FnId} {s : HSig} {l : List (FnId × HSig)}
    (h : (hc g).sig = s) (t : ∀ p ∈ l, (hc p.1).sig = p.2) : ∀ p ∈ (g, s) :: l, (hc p.1).sig = p.2 := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h
  · exact t p hp

/-- **`CertOk` from a function's own checks**: its certificate, powers and view of its callees the
lookups' (`hH`, `hP`, `hC`), each callee's entry its own signature (`hag`). -/
theorem certOk_of_local {hc : FnId → HCert} {P pows : PowTree} {C cs : List (FnId × HSig)} {f : FnId}
    {fn : Fn} {H : HCert} (hH : hc f = H) (hP : P = pows) (hC : C = cs) (hn : fn.id = f)
    (hl : LocalOk pows H cs fn) (hag : ∀ p ∈ cs, (hc p.1).sig = p.2) :
    CertOk P hc ((f, (hc f).sig) :: C) f fn := by
  subst hH hP hC hn
  exact { heap := hl.heap, self := sigL_cons_self _ _ _, agreeL := agree_cons rfl hag, called := hl.called,
          powsOk := hl.powsOk, stores := hl.stores, hints := hl.hints, fasIn := hl.fasIn, ders := hl.ders,
          far := hl.far, fac := hl.fac }

/-! ## Lookups by id -/

/-- **A function's entry**: its certificate, its powers of `g`, its view of its callees (without
itself), the runs its back-solved products' check is split into (`Res.mulNzC`, `[]` for one run). -/
structure HcEnt where
  hcert : HCert
  pows : PowTree
  csigs : List (FnId × HSig)
  mz : List (ℕ × List V × List V)

instance : Inhabited HcEnt := ⟨⟨default, .leaf, [], []⟩⟩

/-- The entry of a function in a trie keyed by its id. -/
noncomputable def idLook {α : Type} (t : Trie α) (d : α) (f : FnId) : α :=
  (t.get f).getD d

theorem idLook_eq {α : Type} {t : Trie α} {d x : α} {f : FnId} (ht : t.get f = some x) : idLook t d f = x := by
  simp [idLook, ht]

/-! ## Every function of a program -/

theorem all_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := by simp

theorem all_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (h : P a) (t : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x :=
  List.forall_mem_cons.mpr ⟨h, t⟩

theorem all_append {α : Type} {P : α → Prop} {l l' : List α} (h : ∀ x ∈ l, P x) (h' : ∀ x ∈ l', P x) :
    ∀ x ∈ l ++ l', P x := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · exact h' x hx

/-- **A property of every found function**, from one of every function of the program at its id. -/
theorem found_of_all {P : Program} {Q : FnId → Fn → Prop} (h : ∀ fn ∈ P, Q fn.id fn) :
    ∀ f fn, P.find? f = some fn → Q f fn := by
  intro f fn hf
  obtain rfl := Program.id_of_find? hf
  exact h fn (List.mem_of_find?_eq_some hf)

end

end LeanVM.Guest.HeapAll
