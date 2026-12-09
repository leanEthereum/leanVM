/-
  LeanVM.Guest.Memory.RetokOwner

  The heap's token cells address by address: a call tree's token loads in the pass's order, each storing or reading,
  and what they give `Tree.TokHeapOk`.
-/

module

public import LeanVM.Guest.Memory.Retok

/-!
# The heap's token cells, address by address

`Tree.accs P tk t`: the token loads of `t` in the order of `Tree.flow` (a callee's at its call event), each with
whether it stores (its value is defined before it on its path) and its address. `AccsOk L0 L`: after the accesses
`L0`, each store of `L` is at an address no store before it took, each read at one a store before it took.

`tokHeapOk_of_accs`: on a typed program, a valid tree whose accesses agree (`AccsOk []`) and whose other reads of
the memory (`Tree.plainAddrs`) meet no stored address has `TokHeapOk`. The statement reads no creator: the pass's
heap holds, at each point, a creator at exactly the addresses stored before (`HStored`).

`accsOk_iff_at`: accesses agree exactly when, at each address, the accesses there agree (`accsAt`). So the
obligation splits by address, and an address's accesses are those of a subtree when every access outside it avoids
the address (`accsAt_of_split`): a subtree's accesses lie inside the tree's (`accs_sub`), and
`tokHeapOk_of_owners` asks, of each address, a subtree whose accesses there agree. `Tree.BufCells`: the cells a
subtree's `HeapBuf`s own; `mergeH`: heaps of disjoint supports made one, agreeing with each (`mergeH_of_mem`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

/-- A token access: whether it stores, and its address. -/
abbrev TokAcc := Bool × K

section Defs

variable (tk : FnId → V → Bool)

open Classical in
/-- An event's token accesses from the defined tokens `D`, with the callees' accesses `ks` left: a token load's,
or the next callee's at a call or a skip. -/
noncomputable def evAcc (f : FnId) (σ : Val) (D : List V) :
    Ev → List (List TokAcc) → List TokAcc × List (List TokAcc)
  | .atom (.load d p off), ks => (if tk f d = true then [(decide (d ∈ D), ldAddr σ p off)] else [], ks)
  | .call .., k :: ks => (k, ks)
  | .skip .., k :: ks => (k, ks)
  | _, ks => ([], ks)

/-- A node's token accesses along `es` from the defined tokens `D`, its callees' `ks` at their events. -/
noncomputable def evAccs (f : FnId) (σ : Val) : List V → List Ev → List (List TokAcc) → List TokAcc
  | _, [], _ => []
  | D, e :: es, ks => (evAcc tk f σ D e ks).1 ++ evAccs f σ (D ++ evDefs (tk f) D e) es (evAcc tk f σ D e ks).2

end Defs

variable (P : Core.Program) (tk : FnId → V → Bool)

mutual
/-- **A tree's token accesses**, in the order of its pass. -/
noncomputable def Tree.accs : Tree → List TokAcc
  | t@(.node f σ _ kids) =>
      evAccs tk f σ ((((P.find? f).map Fn.params).getD []).filter (tk f)) (t.events P) (Tree.accsKids kids)
  | .phantom .. => []

/-- `Tree.accs` of each. -/
noncomputable def Tree.accsKids : List Tree → List (List TokAcc)
  | [] => []
  | k :: ks => k.accs :: Tree.accsKids ks
end

/-- **Accesses agree after `L0`**: each store at an address no store before took, each read at one a store before
took. -/
def AccsOk : List TokAcc → List TokAcc → Prop
  | _, [] => True
  | L0, a :: L => (if a.1 = true then (true, a.2) ∉ L0 else (true, a.2) ∈ L0) ∧ AccsOk (L0 ++ [a]) L

/-- The accesses at address `A`. -/
def accsAt (A : K) (L : List TokAcc) : List TokAcc := L.filter fun a => decide (a.2 = A)

/-- The heap's token cells are the addresses the accesses `L0` stored. -/
def HStored (H : K → Option ℕ) (L0 : List TokAcc) : Prop := ∀ A, (H A).isSome = true ↔ (true, A) ∈ L0

variable {P tk}

/-! ## Accesses that agree -/

theorem accsOk_append : ∀ {L0 L1 L2 : List TokAcc}, AccsOk L0 (L1 ++ L2) ↔ AccsOk L0 L1 ∧ AccsOk (L0 ++ L1) L2
  | L0, [], L2 => by simp [AccsOk]
  | L0, a :: L1, L2 => by
      rw [List.cons_append, AccsOk, AccsOk, accsOk_append]
      simp only [List.append_assoc, List.singleton_append, and_assoc]

theorem mem_accsAt {A : K} {L : List TokAcc} {a : TokAcc} : a ∈ accsAt A L ↔ a ∈ L ∧ a.2 = A := by
  simp [accsAt]

theorem accsAt_append {A : K} {L1 L2 : List TokAcc} : accsAt A (L1 ++ L2) = accsAt A L1 ++ accsAt A L2 :=
  List.filter_append _ _

/-- **Accesses agree exactly when they agree at each address.** -/
theorem accsOk_iff_at : ∀ {L0 L : List TokAcc}, AccsOk L0 L ↔ ∀ A, AccsOk (accsAt A L0) (accsAt A L)
  | L0, [] => by simp [AccsOk, accsAt]
  | L0, a :: L => by
      have hc : ∀ A, a.2 = A → ((true, a.2) ∈ L0 ↔ (true, a.2) ∈ accsAt A L0) := fun A e => by
        rw [mem_accsAt]; simp [e]
      rw [AccsOk, accsOk_iff_at (L0 := L0 ++ [a])]
      constructor
      · rintro ⟨h1, h2⟩ A
        have h2A := h2 A
        rw [accsAt_append] at h2A
        by_cases e : a.2 = A
        · have ha : accsAt A [a] = [a] := by simp [accsAt, e]
          rw [ha] at h2A
          have hl : accsAt A (a :: L) = a :: accsAt A L := by simp [accsAt, e]
          rw [hl, AccsOk]
          refine ⟨?_, h2A⟩
          split <;> rename_i hb <;> simp only [hb, ↓reduceIte] at h1
          · exact fun h => h1 ((hc A e).mpr h)
          · exact (hc A e).mp h1
        · have ha : accsAt A [a] = [] := by simp [accsAt, e]
          rw [ha, List.append_nil] at h2A
          have hl : accsAt A (a :: L) = accsAt A L := by simp [accsAt, e]
          rw [hl]; exact h2A
      · intro h
        have hA := h a.2
        have hl : accsAt a.2 (a :: L) = a :: accsAt a.2 L := by simp [accsAt]
        rw [hl, AccsOk] at hA
        refine ⟨?_, fun A => ?_⟩
        · split <;> rename_i hb <;> simp only [hb, ↓reduceIte] at hA
          · exact fun h' => hA.1 ((hc a.2 rfl).mp h')
          · exact (hc a.2 rfl).mpr hA.1
        · rw [accsAt_append]
          by_cases e : a.2 = A
          · subst e
            have ha : accsAt a.2 [a] = [a] := by simp [accsAt]
            rw [ha]; exact hA.2
          · have ha : accsAt A [a] = [] := by simp [accsAt, e]
            have hl' : accsAt A (a :: L) = accsAt A L := by simp [accsAt, e]
            have hA' := h A
            rw [hl'] at hA'
            rw [ha, List.append_nil]; exact hA'

/-- **An address's accesses are a part's** when the accesses around the part avoid it. -/
theorem accsAt_of_split {A : K} {L L1 Li L2 : List TokAcc} (h : L = L1 ++ Li ++ L2) (h1 : ∀ a ∈ L1, a.2 ≠ A)
    (h2 : ∀ a ∈ L2, a.2 ≠ A) : accsAt A L = accsAt A Li := by
  have e1 : accsAt A L1 = [] := List.filter_eq_nil_iff.mpr fun a ha => by simpa using h1 a ha
  have e2 : accsAt A L2 = [] := List.filter_eq_nil_iff.mpr fun a ha => by simpa using h2 a ha
  rw [h, accsAt_append, accsAt_append, e1, e2, List.nil_append, List.append_nil]

/-! ## The pass's heap -/

theorem hInv_store {H : K → Option ℕ} {L0 : List TokAcc} {A : K} (c : ℕ) (hH : HStored H L0)
    (h : (true, A) ∉ L0) :
    H A = none ∧ HStored (setK H A c) (L0 ++ [(true, A)]) := by
  refine ⟨Option.not_isSome_iff_eq_none.mp fun h' => h ((hH A).mp h'), fun B => ?_⟩
  simp only [setK, List.mem_append, List.mem_singleton, Prod.mk.injEq, true_and]
  by_cases e : B = A
  · simp [e]
  · simp only [e, ↓reduceIte, or_false]; exact hH B

theorem hInv_read {H : K → Option ℕ} {L0 : List TokAcc} {A : K} (hH : HStored H L0) (h : (true, A) ∈ L0) :
    (H A).isSome = true ∧ HStored H (L0 ++ [(false, A)]) :=
  ⟨(hH A).mpr h, fun B => by simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]; simp [hH B]⟩

theorem hInv_nil {H : K → Option ℕ} {L0 : List TokAcc} (hH : HStored H L0) : HStored H (L0 ++ []) := by
  rw [List.append_nil]; exact hH

variable (P tk) in
/-- What the pass does with a subtree whose accesses agree: its checks pass, and its heap's token cells are the
addresses stored before and in it. -/
def FlowAccs (rd : Reader) (t : Tree) : Prop :=
  ∀ args rets pc n H L0, t.Valid P rd args rets → pc.length = args.length → HStored H L0 →
    AccsOk L0 (t.accs P tk) → (t.flow P tk pc n H).ok ∧ HStored (t.flow P tk pc n H).H (L0 ++ t.accs P tk)

section Run

variable {tr : FnId → ℕ → Bool} {rd : Reader} {f : FnId} {σ : Val}

theorem accs_phantom {g : FnId} {σ' : Val} : (Tree.phantom g σ').accs P tk = [] := by rw [Tree.accs]

theorem accsKids_cons {k : Tree} {ks : List Tree} :
    Tree.accsKids P tk (k :: ks) = k.accs P tk :: Tree.accsKids P tk ks := by rw [Tree.accsKids]

/-- An atom that is no token load keeps the pass's heap and checks. -/
theorem atomStep_plain {s : RSt} {a : Atom} (ha : ∀ d p off, a = .load d p off → tk f d = false) :
    (atomStep tk f σ s a).H = s.H ∧ (atomStep tk f σ s a).ok = s.ok := by
  cases a with
  | keccak => exact ⟨rfl, rfl⟩
  | copy d x => simp only [atomStep]; split <;> exact ⟨rfl, rfl⟩
  | load d p off => simp [atomStep, ha d p off rfl]
  | _ => exact ⟨rfl, rfl⟩

/-- **A node's typed pass**: its accesses agreeing, its checks pass and its heap's token cells are the addresses
stored before and along it. -/
theorem evs_accs (hTT : TokTyped P tk tr) :
    ∀ (es : List Ev) (s : RSt) (D : List V) (ks : List Tree) (vs : List V) (L0 : List TokAcc),
    PathTyped P tk tr f D es vs → DefsAs (tk f) s.m D → s.ks = Tree.flowKids P tk ks →
    Tree.KidsValid P rd σ (calls es) ks → (∀ k ∈ ks, FlowAccs P tk rd k) → s.ok → HStored s.H L0 →
    AccsOk L0 (evAccs tk f σ D es (Tree.accsKids P tk ks)) →
    (evsRun tk f σ s es).1.ok ∧ HStored (evsRun tk f σ s es).1.H (L0 ++ evAccs tk f σ D es (Tree.accsKids P tk ks))
  | [], s, D, ks, vs, L0, _, _, _, _, _, hok, hH, _ => by
      rw [evsRun, evAccs]; exact ⟨hok, hInv_nil hH⟩
  | e :: es, s, D, ks, vs, L0, ht, hD, hks, hk, hfa, hok, hH, hacc => by
      rw [evsRun, evAccs]
      rw [evAccs, accsOk_append] at hacc
      rw [← List.append_assoc]
      have hD1 := step_defsAs (σ := σ) ht.1 hD
      cases e with
      | atom a =>
          rw [calls_atom] at hk
          have hks1 : (evStep tk f σ s (.atom a)).1.ks = Tree.flowKids P tk ks := by
            simp only [evStep]; rw [atomStep_ks]; exact hks
          have hev : ∀ x, evAcc tk f σ D (.atom a) (Tree.accsKids P tk ks) = (x, Tree.accsKids P tk ks) →
              (evStep tk f σ s (.atom a)).1.ok ∧ HStored (evStep tk f σ s (.atom a)).1.H (L0 ++ x) →
              AccsOk (L0 ++ x) (evAccs tk f σ (D ++ evDefs (tk f) D (.atom a)) es (Tree.accsKids P tk ks)) →
              (evsRun tk f σ (evStep tk f σ s (.atom a)).1 es).1.ok ∧
                HStored (evsRun tk f σ (evStep tk f σ s (.atom a)).1 es).1.H (L0 ++ x ++
                  evAccs tk f σ (D ++ evDefs (tk f) D (.atom a)) es (Tree.accsKids P tk ks)) := fun x _ h1 h2 =>
            evs_accs hTT es _ _ ks vs (L0 ++ x) ht.2 hD1 hks1 hk hfa h1.1 h1.2 h2
          by_cases hl : ∃ d p off, a = .load d p off ∧ tk f d = true
          · obtain ⟨d, p, off, rfl, hd⟩ := hl
            have hp : tk f p = false := ht.1
            by_cases hdD : d ∈ D
            · have he : evAcc tk f σ D (.atom (.load d p off)) (Tree.accsKids P tk ks) =
                  ([(true, ldAddr σ p off)], Tree.accsKids P tk ks) := by
                simp [evAcc, hd, hdD]
              rw [he] at hacc ⊢
              simp only [AccsOk, ↓reduceIte] at hacc
              obtain ⟨c, hc⟩ : ∃ c, s.m d = some c := Option.isSome_iff_exists.mp ((hD.2 d hd).mpr hdD)
              obtain ⟨hn, hH'⟩ := hInv_store c hH hacc.1.1
              refine hev _ he ⟨?_, ?_⟩ hacc.2
              · simp only [evStep, atomStep, hd, ↓reduceIte, hc]; exact ⟨hok, Or.inl hn⟩
              · simp only [evStep, atomStep, hd, ↓reduceIte, hc]; exact hH'
            · have he : evAcc tk f σ D (.atom (.load d p off)) (Tree.accsKids P tk ks) =
                  ([(false, ldAddr σ p off)], Tree.accsKids P tk ks) := by
                simp [evAcc, hd, hdD]
              rw [he] at hacc ⊢
              simp only [AccsOk, Bool.false_eq_true, ↓reduceIte] at hacc
              have hc : s.m d = none := by
                cases h : s.m d with
                | none => rfl
                | some c => exact absurd ((hD.2 d hd).mp (by rw [h]; rfl)) hdD
              obtain ⟨hs, hH'⟩ := hInv_read hH hacc.1.1
              refine hev _ he ⟨?_, ?_⟩ hacc.2
              · simp only [evStep, atomStep, hd, ↓reduceIte, hc]; exact ⟨hok, hs⟩
              · simp only [evStep, atomStep, hd, ↓reduceIte, hc]; exact hH'
          · have hpl : ∀ d p off, a = .load d p off → tk f d = false := fun d p off e => by
              by_contra h'; exact hl ⟨d, p, off, e, by simpa using h'⟩
            have he : evAcc tk f σ D (.atom a) (Tree.accsKids P tk ks) = ([], Tree.accsKids P tk ks) := by
              cases a with
              | load d p off => simp [evAcc, hpl d p off rfl]
              | _ => rfl
            rw [he] at hacc ⊢
            obtain ⟨e1, e2⟩ := atomStep_plain (s := s) (σ := σ) hpl
            refine hev _ he ⟨?_, ?_⟩ hacc.2
            · simp only [evStep, e2]; exact hok
            · simp only [evStep, e1]; exact hInv_nil hH
      | inK c =>
          rw [calls_inK] at hk
          have he : evAcc tk f σ D (.inK c) (Tree.accsKids P tk ks) = ([], Tree.accsKids P tk ks) := rfl
          rw [he] at hacc ⊢
          rw [List.append_nil] at hacc ⊢
          exact evs_accs hTT es _ _ ks vs L0 ht.2 hD1 hks hk hfa hok hH hacc.2
      | call g args rets =>
          rw [calls_call] at hk
          cases ks with
          | nil => exact hk.elim
          | cons k ks =>
              obtain ⟨_, hc, hk'⟩ := hk
              have hkv : k.Valid P rd (args.map σ) (rets.map σ) := hc
              rw [flowKids_cons] at hks
              rw [accsKids_cons] at hacc ⊢
              have he : evAcc tk f σ D (.call g args rets) (k.accs P tk :: Tree.accsKids P tk ks) =
                  (k.accs P tk, Tree.accsKids P tk ks) := rfl
              rw [he] at hacc ⊢
              have hkf := hfa k List.mem_cons_self _ _ (args.map (crOf s.m)) s.n s.H L0 hkv
                (by rw [List.length_map, List.length_map]) hH hacc.1
              have e1 : evStep tk f σ s (.call g args rets) =
                  (⟨setVs s.m rets (k.flow P tk (args.map (crOf s.m)) s.n s.H).rc,
                    (k.flow P tk (args.map (crOf s.m)) s.n s.H).n, (k.flow P tk (args.map (crOf s.m)) s.n s.H).H,
                    s.ok ∧ (k.flow P tk (args.map (crOf s.m)) s.n s.H).ok, Tree.flowKids P tk ks⟩,
                    [(k.flow P tk (args.map (crOf s.m)) s.n s.H).t]) := by
                simp only [evStep, hks]
              have hD1' := hD1
              rw [e1] at hD1' ⊢
              exact evs_accs hTT es _ _ ks vs _ ht.2 hD1' rfl hk'
                (fun k' h => hfa k' (List.mem_cons_of_mem _ h)) ⟨hok, hkf.1⟩ hkf.2 hacc.2
      | skip g args =>
          rw [calls_skip] at hk
          cases ks with
          | nil => exact hk.elim
          | cons k ks =>
              obtain ⟨_, hc, hk'⟩ := hk
              have hc' : (∃ f σ', k = .phantom f σ') ∧ Phantom P k (args.map σ) := hc
              obtain ⟨⟨g', σk, rfl⟩, -⟩ := hc'
              rw [flowKids_cons] at hks
              rw [accsKids_cons, accs_phantom] at hacc ⊢
              have he : evAcc tk f σ D (.skip g args) ([] :: Tree.accsKids P tk ks) =
                  ([], Tree.accsKids P tk ks) := rfl
              rw [he] at hacc ⊢
              rw [List.append_nil] at hacc ⊢
              have e1 : evStep tk f σ s (.skip g args) =
                  (⟨s.m, s.n, s.H, s.ok ∧ True, Tree.flowKids P tk ks⟩,
                    [((Tree.phantom g' σk).flow P tk (args.map (crOf s.m)) s.n s.H).t]) := by
                simp only [evStep, hks, flow_phantom, phantomFlow]
              have hD1' := hD1
              rw [e1] at hD1' ⊢
              exact evs_accs hTT es _ _ ks vs _ ht.2 hD1' rfl hk'
                (fun k' h => hfa k' (List.mem_cons_of_mem _ h)) ⟨hok, trivial⟩ hH hacc.2

/-- **The pass with accesses that agree**, on a typed program. -/
theorem flow_accs (hTT : TokTyped P tk tr) : ∀ t, FlowAccs P tk rd t := by
  refine Tree.rec_mem (fun f σ bufs kids ih => ?_) (fun f σ => ?_)
  · intro args rets pc n H L0 hv hpc hH hacc
    obtain ⟨fn, hf, hp, es, vs, hw, -, -, hk⟩ := hv
    have hfP := List.mem_of_find?_eq_some hf
    have hid := Program.id_of_find? hf
    have hev : ∀ {bs ks'}, (Tree.node f σ bs ks').events P = es := events_node hf hw
    have ht := hTT.path fn hfP σ es vs hw
    rw [hid] at ht
    have hlp : fn.params.length = pc.length := by rw [hpc, ← hp, List.length_map]
    have hD0 := defsAs_params (tk := tk) hf hlp
    have ha : (Tree.node f σ bufs kids).accs P tk =
        evAccs tk f σ (fn.params.filter (tk f)) es (Tree.accsKids P tk kids) := by
      rw [Tree.accs, hev, hf]; rfl
    have ho : (Tree.node f σ bufs kids).flow P tk pc n H =
        let r := evsRun tk f σ ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩ es
        ⟨.node f σ (crOf r.1.m) bufs (r.2 ++ r.1.ks.map fun k => (k [] r.1.n r.1.H).t), r.1.n, r.1.H,
          vs.map (crOf r.1.m), r.1.ok⟩ := by
      rw [flow_node]
      simp only [nodeFlow, hev, retsOf_eq hf hw]
    rw [ha] at hacc ⊢
    rw [ho]
    exact evs_accs hTT es _ _ kids vs L0 ht hD0 rfl hk ih trivial hH hacc
  · intro _ _ _ _ _ _ hv
    exact hv.elim

end Run

/-- **The heap's token cells agree by their accesses**: on a typed program, a valid tree whose token accesses
agree and whose other reads of the memory meet no stored address. -/
theorem tokHeapOk_of_accs {tr : FnId → ℕ → Bool} (hTT : TokTyped P tk tr) {rd : Reader} {t : Tree}
    (hv : t.Valid P rd [] []) (hacc : AccsOk [] (t.accs P tk))
    (hpl : ∀ A ∈ t.plainAddrs P tk, (true, A) ∉ t.accs P tk) : t.TokHeapOk P tk := by
  have h := flow_accs (rd := rd) hTT t [] [] [] 0 (fun _ => none) [] hv rfl (fun A => by simp) hacc
  refine ⟨h.1, fun A hA => ?_⟩
  have h2 := h.2 A
  rw [List.nil_append] at h2
  exact Option.not_isSome_iff_eq_none.mp fun h' => hpl A hA (h2.mp h')

/-! ## Owners -/

/-- `I` is `t` or a subtree of one of its callees. -/
inductive Tree.Sub (I : Tree) : Tree → Prop
  | refl : Tree.Sub I I
  | kid {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {k : Tree} :
      k ∈ kids → Tree.Sub I k → Tree.Sub I (.node f σ bufs kids)

theorem kidsValid_mem {rd : Reader} {σ : Val} : ∀ {cs : List Call} {ks : List Tree} {k : Tree},
    Tree.KidsValid P rd σ cs ks → k ∈ ks → (∃ a r, k.Valid P rd a r) ∨ ∃ g σ', k = .phantom g σ'
  | [], [], _, _, h => (List.not_mem_nil h).elim
  | c :: cs, k' :: ks, k, hk, h => by
      obtain ⟨-, hc, hk'⟩ := hk
      rcases List.mem_cons.mp h with rfl | h
      · split at hc
        · exact .inl ⟨_, _, hc⟩
        · exact .inr hc.1
      · exact kidsValid_mem hk' h
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, _, h => (List.not_mem_nil h).elim

/-- A callee's accesses lie inside its caller's events'. -/
theorem evAccs_kid {rd : Reader} {f : FnId} {σ : Val} {k : Tree} : ∀ (es : List Ev) (D : List V) (ks : List Tree),
    Tree.KidsValid P rd σ (calls es) ks → k ∈ ks →
      ∃ L1 L2, evAccs tk f σ D es (Tree.accsKids P tk ks) = L1 ++ k.accs P tk ++ L2
  | [], _, ks, hk, h => by
      cases ks with
      | nil => exact (List.not_mem_nil h).elim
      | cons _ _ => exact hk.elim
  | e :: es, D, ks, hk, h => by
      rw [evAccs]
      cases e with
      | atom a =>
          obtain ⟨L1, L2, e1⟩ := evAccs_kid es (D ++ evDefs (tk f) D (.atom a)) ks hk h
          have he : (evAcc tk f σ D (.atom a) (Tree.accsKids P tk ks)).2 = Tree.accsKids P tk ks := by
            cases a <;> rfl
          refine ⟨(evAcc tk f σ D (.atom a) (Tree.accsKids P tk ks)).1 ++ L1, L2, ?_⟩
          rw [he, e1]; simp only [List.append_assoc]
      | inK c =>
          obtain ⟨L1, L2, e1⟩ := evAccs_kid es (D ++ evDefs (tk f) D (.inK c)) ks hk h
          exact ⟨L1, L2, by rw [show evAcc tk f σ D (.inK c) (Tree.accsKids P tk ks) = ([], _) from rfl, e1]; rfl⟩
      | call g args rets =>
          cases ks with
          | nil => exact (List.not_mem_nil h).elim
          | cons k0 ks =>
              obtain ⟨-, -, hk'⟩ := hk
              rw [accsKids_cons]
              rcases List.mem_cons.mp h with rfl | h
              · exact ⟨[], _, rfl⟩
              · obtain ⟨L1, L2, e1⟩ := evAccs_kid es (D ++ evDefs (tk f) D (.call g args rets)) ks hk' h
                exact ⟨k0.accs P tk ++ L1, L2, by
                  rw [show evAcc tk f σ D (.call g args rets) (k0.accs P tk :: Tree.accsKids P tk ks) =
                    (k0.accs P tk, Tree.accsKids P tk ks) from rfl, e1]; simp only [List.append_assoc]⟩
      | skip g args =>
          cases ks with
          | nil => exact (List.not_mem_nil h).elim
          | cons k0 ks =>
              obtain ⟨-, -, hk'⟩ := hk
              rw [accsKids_cons]
              rcases List.mem_cons.mp h with rfl | h
              · exact ⟨[], _, rfl⟩
              · obtain ⟨L1, L2, e1⟩ := evAccs_kid es (D ++ evDefs (tk f) D (.skip g args)) ks hk' h
                exact ⟨k0.accs P tk ++ L1, L2, by
                  rw [show evAcc tk f σ D (.skip g args) (k0.accs P tk :: Tree.accsKids P tk ks) =
                    (k0.accs P tk, Tree.accsKids P tk ks) from rfl, e1]; simp only [List.append_assoc]⟩

/-- **A subtree's accesses lie inside the tree's**, on a valid tree. -/
theorem accs_sub {rd : Reader} {I : Tree} : ∀ {t : Tree}, Tree.Sub I t → ∀ {args rets : List E},
    t.Valid P rd args rets → ∃ L1 L2, t.accs P tk = L1 ++ I.accs P tk ++ L2
  | _, .refl, _, _, _ => ⟨[], [], by simp⟩
  | .node f σ bufs kids, .kid (k := k) hk hs, args, rets, hv => by
      obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hv
      have hev : (Tree.node f σ bufs kids).events P = es := events_node hf hw
      obtain ⟨L1, L2, e1⟩ := evAccs_kid (f := f) (σ := σ) es ((((P.find? f).map Fn.params).getD []).filter (tk f))
        kids hkv hk
      have ht : (Tree.node f σ bufs kids).accs P tk = L1 ++ k.accs P tk ++ L2 := by rw [Tree.accs, hev, e1]
      rcases kidsValid_mem hkv hk with ⟨a, r, hkv'⟩ | ⟨g, σ', rfl⟩
      · obtain ⟨M1, M2, e2⟩ := accs_sub hs hkv'
        exact ⟨L1 ++ M1, M2 ++ L2, by rw [ht, e2]; simp only [List.append_assoc]⟩
      · cases hs with
        | refl => exact ⟨L1, L2, ht⟩

/-- **The heap's token cells agree, owner by owner**: on a typed program and a valid tree, each address `A` has a
subtree whose accesses at `A` agree, the tree's other accesses avoiding `A`; and the other reads of the memory meet
no stored address. -/
theorem tokHeapOk_of_owners {tr : FnId → ℕ → Bool} (hTT : TokTyped P tk tr) {rd : Reader} {t : Tree}
    (hv : t.Valid P rd [] [])
    (hown : ∀ A, ∃ (I : Tree) (L1 L2 : List TokAcc), t.accs P tk = L1 ++ I.accs P tk ++ L2 ∧
      (∀ a ∈ L1 ++ L2, a.2 ≠ A) ∧
      AccsOk [] (accsAt A (I.accs P tk)))
    (hpl : ∀ A ∈ t.plainAddrs P tk, (true, A) ∉ t.accs P tk) : t.TokHeapOk P tk := by
  refine tokHeapOk_of_accs hTT hv (accsOk_iff_at.mpr fun A => ?_) hpl
  change AccsOk [] (accsAt A (t.accs P tk))
  obtain ⟨I, L1, L2, e, ho, hI⟩ := hown A
  rw [accsAt_of_split e (fun a h => ho a (List.mem_append_left _ h)) (fun a h => ho a (List.mem_append_right _ h))]
  exact hI

/-! ## Owners' cells and their heaps -/

variable (P) in
variable (fs : FnId → ℕ) in
mutual
/-- **The cells a subtree owns**: the words of its instances' `HeapBuf`s, placed from `p` as `Tree.Placed` places
them. -/
def Tree.BufCells (p : ℕ × ℕ) : Tree → ℕ → Prop
  | .node f _ bufs kids, i => (∃ q ∈ bufs.zip (bases p.2 bufs), q.2 ≤ i ∧ i < q.2 + q.1) ∨
      Tree.BufCellsKids (kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop))) kids i
  | .phantom .., _ => False

/-- The cells the callees `ks` placed at `ps` own. -/
def Tree.BufCellsKids : List (ℕ × ℕ) → List Tree → ℕ → Prop
  | _, [], _ => False
  | [], _ :: _, _ => False
  | p :: ps, k :: ks, i => k.BufCells p i ∨ Tree.BufCellsKids ps ks i
end

/-- **Heaps of disjoint supports merged**: at each address, the first heap holding it. -/
def mergeH {α : Type} : List (K → Option α) → K → Option α
  | [], _ => none
  | H :: Hs, A => match H A with
    | some a => some a
    | none => mergeH Hs A

/-- **The merged heap agrees with each**, their supports pairwise disjoint. -/
theorem mergeH_of_mem {α : Type} :
    ∀ {Hs : List (K → Option α)}, Hs.Pairwise (fun H H' => ∀ A, H A = none ∨ H' A = none) →
    ∀ {H : K → Option α} {A : K} {a : α}, H ∈ Hs → H A = some a → mergeH Hs A = some a
  | [], _, _, _, _, h, _ => (List.not_mem_nil h).elim
  | H0 :: Hs, hp, H, A, a, h, hA => by
      rw [List.pairwise_cons] at hp
      rcases List.mem_cons.mp h with rfl | h
      · simp only [mergeH, hA]
      · have h0 : H0 A = none := by
          rcases hp.1 H h A with h0 | h0
          · exact h0
          · rw [h0] at hA; cases hA
        simp only [mergeH, h0]
        exact mergeH_of_mem hp.2 h hA

/-- **The heap's token cells agree address by address.** -/
theorem tokHeapOk_of_at {tr : FnId → ℕ → Bool} (hTT : TokTyped P tk tr) {rd : Reader} {t : Tree}
    (hv : t.Valid P rd [] []) (hacc : ∀ A, AccsOk [] (accsAt A (t.accs P tk)))
    (hpl : ∀ A ∈ t.plainAddrs P tk, (true, A) ∉ t.accs P tk) : t.TokHeapOk P tk :=
  tokHeapOk_of_accs hTT hv (accsOk_iff_at.mpr fun A => by simpa [accsAt] using hacc A) hpl

end

end LeanVM.Guest.Memory
