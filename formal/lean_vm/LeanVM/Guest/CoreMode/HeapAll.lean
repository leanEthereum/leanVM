/-
  LeanVM.Guest.CoreMode.HeapAll

  The heap certificates of every function, checked one function at a time: what
  `HeapModed.CertOk` asks of a function from its own data, and the lookups by index.
-/

module

public import LeanVM.Guest.CoreMode.HeapModed
public import LeanVM.Guest.CoreMode.HeapLocPre
public import LeanVM.Guest.CoreMode.Fam.Down

/-!
# Every function's heap certificate

`scripts/core-mode/heapall.py --emit` writes each function's certificate (`Fn.«f».hcert`), its view of its callees'
signatures (`Fn.«f».csigs`, each its callee's own `CoreMode.HcSig.«g».sig`) and, per function, `LocalOk`: the checks
of `HeapModed.CertOk` that read only the function's own data (its heap check `HeapCSpec` at its view with its own
signature first, no ghost value, every callee listed, its powers of `g`, its stores, hints and frame run cells). The
guest's lookups (`Gen/Hc.lean`) are tries keyed by the function's index (`look`); `certOk_of_local` adds the
agreement of the view with the callees' own signatures and gives `CertOk` at the view `(f, (hc f).sig) :: cs`. The
heap checks (the lean heap items, `heapOkC` and its windows) state `HeapCSpec` at the callees' signatures as
`CFun.sigOf` reads them; `heap_of_sigW` turns that into the view's.
-/

namespace LeanVM.Guest.HeapAll

open LeanVM.Core LeanVM.Guest.CoreMode LeanVM.Guest.HeapModed
open LeanVM.Guest.Exec (PowTree Trie)
open LeanVM.Guest.Bridge (stmtsOf)

@[expose] public section

/-- **A function's own checks**: its heap check at its view `cs` of its callees with its own signature first, no
ghost value named, every callee listed, its powers' table, its stores of named values, its heap hints within their
counts, its frame run cells within their runs, no word at a cell. -/
structure LocalOk (pows : PowTree) (H : HCert) (cs : List (FnId × HSig)) (fn : Fn) : Prop where
  heap : HeapCSpec pows (sigL ((fn.id, H.sig) :: cs)) fn H
  noGhost : noGhost fn = true
  called : calledInB ((fn.id, H.sig) :: cs) fn.body = true
  powsOk : pows.Ok
  stores : ∃ runs, Res.namedC (Res.storeChk fun d p off ↦ (H.readWit d p off).isSome) [] fn runs = true
  hints : hintsLenB fn = true
  fasIn : fasInRunB H fn = true
  ders : H.ders = []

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

theorem heap_of_sigW {pows : PowTree} {fn : Fn} {H : HCert} {cs : List (FnId × HSig)}
    (h : HeapCSpec pows (fun g ↦ bif g == fn.id then H.sig else (cs.lookup g).getD {}) fn H) :
    HeapCSpec pows (sigL ((fn.id, H.sig) :: cs)) fn H := by
  rw [sigL_cons_eq]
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
  exact { heap := hl.heap, noGhost := hl.noGhost, self := sigL_cons_self _ _ _, agreeL := agree_cons rfl hag, called := hl.called,
          powsOk := hl.powsOk, stores := hl.stores, hints := hl.hints, fasIn := hl.fasIn, ders := hl.ders }

/-! ## The walks of `LocalOk`'s checks, for the kernel -/

/-- `hintsLenB`'s test of an atom, by the recursor. -/
def hintAtom (a : Atom) : Bool := Atom.casesOn (motive := fun _ ↦ Bool) a
  (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ ↦ true)
  (fun _ _ _ ↦ true) (fun _ _ _ _ _ ↦ true) (fun _ _ ↦ true) (fun _ _ _ _ ↦ true) (fun _ _ ↦ true) hintLenOk
  (fun _ _ ↦ true)

/-- **`hintsLenB` by the recursor** over the atoms (`HLoc.atomsAllL`). -/
theorem hintsLenB_eq (fn : Fn) : hintsLenB fn = HLoc.atomsAllL hintAtom fn.body :=
  (HLoc.atomsAllL_eq (fun a ↦ by cases a <;> rfl) (fun s hs ↦ by
    cases s with
    | atom a => exact absurd rfl (hs a)
    | _ => rfl) fn.body).symm

/-- `fasInRunB`'s test of an atom, the frame run cells `fas`, by the recursor. -/
def fasAtom (fas : List (ℕ × ℕ)) (a : Atom) : Bool := Atom.casesOn (motive := fun _ ↦ Bool) a
  (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ ↦ true)
  (fun _ _ _ ↦ true) (fun _ _ _ _ _ ↦ true) (fun _ _ ↦ true) (fun _ _ _ _ ↦ true)
  (fun p run ↦ fas.all fun q ↦ !(decide (p = V.n q.1)) || Nat.blt q.2 run.length) (fun _ ↦ true) (fun _ _ ↦ true)

/-- **`fasInRunB` by the recursor** over the atoms, each frame run's atom tested against every cell. -/
theorem fasInRunB_eq (H : HCert) (fn : Fn) : fasInRunB H fn = HLoc.atomsAllL (fasAtom H.fas) fn.body := by
  have hc : fasInRunB H fn = (stmtsOf fn.body).all fun s ↦ H.fas.all fun q ↦ match s with
      | .atom (.frameAddr p run) => !(decide (p = V.n q.1)) || Nat.blt q.2 run.length
      | _ => true := by
    unfold fasInRunB
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true]
    exact ⟨fun h s hs q hq ↦ h q hq s hs, fun h q hq s hs ↦ h s hs q hq⟩
  rw [hc]
  refine (HLoc.atomsAllL_eq (fun a ↦ ?_) (fun s hs ↦ ?_) fn.body).symm
  · cases a <;> simp [fasAtom]
  · cases s with
    | atom a => exact absurd rfl (hs a)
    | _ => simp

/-- **`calledInB` by the recursor** over the call sites (`Res.sitesB`). -/
theorem calledInB_eq (cs : List (FnId × HSig)) (ss : List Stmt) :
    calledInB cs ss = Res.sitesB (fun g _ _ ↦ cs.any (·.1 == g)) ss :=
  (Stmt.rec_1 (motive_1 := fun s ↦ Res.sitesS (fun g _ _ ↦ cs.any (·.1 == g)) s =
      (callIn cs s && (Bridge.stmtsSub s).all (callIn cs)))
    (motive_2 := fun ss ↦ Res.sitesB (fun g _ _ ↦ cs.any (·.1 == g)) ss = (stmtsOf ss).all (callIn cs))
    (motive_3 := fun as ↦ Res.sitesA (fun g _ _ ↦ cs.any (·.1 == g)) as = (Bridge.stmtsArms as).all (callIn cs))
    (fun _ ↦ by simp [callIn, Bridge.stmtsSub]; rfl)
    (fun _ z n hz hn ↦ by
      show (Res.sitesB _ z && Res.sitesB _ n) = _
      rw [hz, hn]; simp [callIn, Bridge.stmtsSub, List.all_append])
    (fun _ arms ha ↦ by
      show Res.sitesA _ arms = _
      rw [ha]; simp [callIn, Bridge.stmtsSub])
    (fun _ _ _ ↦ by simp [callIn, Bridge.stmtsSub]; rfl)
    (fun _ _ _ ↦ by simp [callIn, Bridge.stmtsSub]; rfl)
    (fun _ _ _ _ ↦ by simp [callIn, Bridge.stmtsSub]; rfl)
    (fun _ ↦ by simp [callIn, Bridge.stmtsSub]; rfl)
    (by simp [Bridge.stmtsOf]; rfl)
    (fun s ss hs hss ↦ by
      show (Res.sitesS _ s && Res.sitesB _ ss) = _
      rw [hs, hss]; simp [Bridge.stmtsOf, List.all_append, Bool.and_assoc])
    (by simp [Bridge.stmtsArms]; rfl)
    (fun a as ha has ↦ by
      show (Res.sitesB _ a && Res.sitesA _ as) = _
      rw [ha, has]; simp [Bridge.stmtsArms, List.all_append])
    ss).symm

/-! ## Lookups by index -/

/-- **A function's entry**: its certificate, its powers of `g`, its view of its callees (without
itself), the runs its passes over named values are split into (`Res.namedC`, `[]` for one run). -/
structure HcEnt where
  hcert : HCert
  pows : PowTree
  csigs : List (FnId × HSig)
  mz : List (ℕ × List V × List V)

instance : Inhabited HcEnt := ⟨⟨default, .leaf, [], []⟩⟩

/-- The entry of a function in a trie keyed by its index. -/
noncomputable def look {α : Type} (t : Trie α) (d : α) (f : FnId) : α := (t.get f).getD d

theorem look_eq {α : Type} {t : Trie α} {d x : α} {f : FnId} (ht : t.get f = some x) : look t d f = x := by
  simp [look, ht]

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

/-- **A property of every found function**, from one of every function of the program at its index. -/
theorem found_of_all {P : Program} {Q : FnId → Fn → Prop} (h : ∀ fn ∈ P, Q fn.id fn) :
    ∀ f fn, P.find? f = some fn → Q f fn := by
  intro f fn hf
  obtain rfl := Memory.fn_name_of_find hf
  exact h fn (List.mem_of_find?_eq_some hf)

end

end LeanVM.Guest.HeapAll
