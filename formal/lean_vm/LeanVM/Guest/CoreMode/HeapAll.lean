/-
  LeanVM.Guest.CoreMode.HeapAll

  The heap certificates of every function, checked one function at a time: what
  `HeapModed.CertOk` asks of a function from its own data, and the lookups by name.
-/

module

public import LeanVM.Guest.CoreMode.HeapModed
public import LeanVM.Guest.NameIx

/-!
# Every function's heap certificate

`scripts/core-mode/heapall.py --emit` writes each function's certificate (`Fn.«f».hcert`), its view of
its callees' signatures (`Fn.«f».csigs`, each its callee's own `CoreMode.HcSig.«g».sig`) and, per
function, `LocalOk`: the checks of `HeapModed.CertOk` that read only the function's own data
(`heapOkC` at its view with its own signature first, every callee listed, its powers of `g`, its
stores, hints and frame run cells). The guest's lookups (`Gen/Hc.lean`) are tries keyed by a name's
code modulo the names' modulus (`nameLook`, `CoreNames.lean`); `certOk_of_local` adds the agreement
of the view with the callees' own signatures and gives `CertOk` at the view `(f, (hc f).sig) :: cs`.
The windowed checks (`GenW/`) state `heapOkC` at the callees' signatures as `CFun.sigOf` reads them;
`heap_of_sigW` turns that into the view's.
-/

namespace LeanVM.Guest.HeapAll

open LeanVM.Core LeanVM.Guest.CoreMode LeanVM.Guest.HeapModed
open LeanVM.Guest.Exec (PowTree Trie)
open LeanVM.Guest.Bridge (stmtsOf)

@[expose] public section

/-- **A function's own checks**: `heapOkC` at its view `cs` of its callees with its own signature
first, every callee listed, its powers' table, its stores of named values, its heap hints within
their counts, its frame run cells within their runs, no word at a cell. -/
structure LocalOk (pows : PowTree) (H : HCert) (cs : List (String × HSig)) (fn : Fn) : Prop where
  heap : heapOkC pows (sigL ((fn.name, H.sig) :: cs)) fn H = true
  called : calledInB ((fn.name, H.sig) :: cs) fn.body = true
  powsOk : pows.Ok
  stores : Compiler.storesNamedB (fun d p off ↦ (H.readWit d p off).isSome) fn = true
  hints : hintsLenB fn = true
  fasIn : fasInRunB H fn = true
  ders : H.ders = []

theorem sigL_cons_self (n : String) (s : HSig) (cs : List (String × HSig)) : sigL ((n, s) :: cs) n = s := by
  simp [sigL]

theorem sigL_eq_lookup : ∀ (cs : List (String × HSig)) (g : String), sigL cs g = (cs.lookup g).getD {}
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
theorem sigL_cons_eq (n : String) (s : HSig) (cs : List (String × HSig)) :
    sigL ((n, s) :: cs) = fun g ↦ bif g == n then s else (cs.lookup g).getD {} := by
  funext g
  by_cases h : g = n
  · subst h
    simp [sigL]
  · have h1 : (n == g) = false := by simpa [beq_iff_eq] using Ne.symm h
    have h2 : (g == n) = false := by simpa [beq_iff_eq] using h
    rw [← sigL_eq_lookup]
    simp only [sigL, List.find?_cons, h1, h2, Bool.cond_false]

theorem heap_of_sigW {pows : PowTree} {fn : Fn} {H : HCert} {cs : List (String × HSig)}
    (h : heapOkC pows (fun g ↦ bif g == fn.name then H.sig else (cs.lookup g).getD {}) fn H = true) :
    heapOkC pows (sigL ((fn.name, H.sig) :: cs)) fn H = true := by
  rw [sigL_cons_eq]
  exact h

theorem agree_nil {hc : String → HCert} : ∀ p ∈ ([] : List (String × HSig)), (hc p.1).sig = p.2 := by
  simp

theorem agree_cons {hc : String → HCert} {g : String} {s : HSig} {l : List (String × HSig)}
    (h : (hc g).sig = s) (t : ∀ p ∈ l, (hc p.1).sig = p.2) : ∀ p ∈ (g, s) :: l, (hc p.1).sig = p.2 := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h
  · exact t p hp

/-- **`CertOk` from a function's own checks**: its certificate, powers and view of its callees the
lookups' (`hH`, `hP`, `hC`), each callee's entry its own signature (`hag`). -/
theorem certOk_of_local {hc : String → HCert} {P pows : PowTree} {C cs : List (String × HSig)} {f : String}
    {fn : Fn} {H : HCert} (hH : hc f = H) (hP : P = pows) (hC : C = cs) (hn : fn.name = f)
    (hl : LocalOk pows H cs fn) (hag : ∀ p ∈ cs, (hc p.1).sig = p.2) :
    CertOk P hc ((f, (hc f).sig) :: C) f fn := by
  subst hH hP hC hn
  exact { heap := hl.heap, self := sigL_cons_self _ _ _, agreeL := agree_cons rfl hag, called := hl.called,
          powsOk := hl.powsOk, stores := hl.stores, hints := hl.hints, fasIn := hl.fasIn, ders := hl.ders }

/-! ## Lookups by name -/

/-- **A function's entry**: its certificate, its powers of `g`, its view of its callees (without
itself), the runs its back-solved products' check is split into (`Res.mulNzC`, `[]` for one run). -/
structure HcEnt where
  hcert : HCert
  pows : PowTree
  csigs : List (String × HSig)
  mz : List (ℕ × List V × List V)

instance : Inhabited HcEnt := ⟨⟨default, .leaf, [], []⟩⟩

/-- The entry of a name in a trie keyed by its code modulo `m` (`CoreNames.lean`'s `namesMod`). -/
noncomputable def nameLook {α : Type} (m : ℕ) (t : Trie α) (d : α) (f : String) : α :=
  (t.get (encS f % m)).getD d

theorem nameLook_eq {α : Type} {m n : ℕ} {t : Trie α} {d x : α} {f : String} (hk : encS f % m = n)
    (ht : t.get n = some x) : nameLook m t d f = x := by
  simp [nameLook, hk, ht]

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

/-- **A property of every found function**, from one of every function of the program at its name. -/
theorem found_of_all {P : Program} {Q : String → Fn → Prop} (h : ∀ fn ∈ P, Q fn.name fn) :
    ∀ f fn, P.find? f = some fn → Q f fn := by
  intro f fn hf
  obtain rfl := find_name hf
  exact h fn (List.mem_of_find?_eq_some hf)

end

end LeanVM.Guest.HeapAll
