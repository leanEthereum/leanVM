/-
  LeanVM.Guest.CoreMode.Fam.RefOrder

  The re-tokening pass continues only earlier steps: a linked `KECCAK` occurrence's token was created by an
  occurrence before it (`before_flow`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefRank
public import LeanVM.Guest.CoreMode.Fam.RefRetokBound

/-!
# Continuations come from earlier steps

The pass (`Tree.flow`) creates a `more` output at the count of the `KECCAK` atoms before it; every other creator
is copied from a defined token value, an argument, a callee's returned value or a heap cell. So, with the counts
only growing, every creator the pass holds lies below its count (`MB`, `HB`), and a linked `KECCAK` names a token
value defined before it, unless it names its own `more` output, which `LinkNotMore` excludes. `Ordered`: a
subtree's pass keeps the bounds, and its `i`-th occurrence, if linked, continues a creator below the count before
the subtree plus `i`. `before_flow`: on a valid tree whose pass agrees, `contOf` continues only earlier steps.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

variable (P : Core.Program)

/-- **A linked `KECCAK` does not continue its own `more` output.** -/
def LinkNotMore : Prop :=
  ∀ fn ∈ P, ∀ σ es vs, walk σ fn.body = .ret es vs → ∀ msgs tok outs imm fl,
    Ev.atom (.keccak msgs tok outs imm fl) ∈ es → fl.linked = true → fl.more = true → tok ≠ outs.getD 2 default

/-- The creators of a node's token values lie below `n`. -/
def MB (tkf : V → Bool) (n : ℕ) (m : V → Option ℕ) : Prop := ∀ v c, tkf v = true → m v = some c → c < n

/-- The heap's creators lie below `n`. -/
def HB (n : ℕ) (H : K → Option ℕ) : Prop := ∀ A c, H A = some c → c < n

variable {P}

theorem MB.mono {tkf : V → Bool} {n n' : ℕ} {m : V → Option ℕ} (h : MB tkf n m) (hn : n ≤ n') : MB tkf n' m :=
  fun v c hv hc => (h v c hv hc).trans_le hn

theorem HB.mono {n n' : ℕ} {H : K → Option ℕ} (h : HB n H) (hn : n ≤ n') : HB n' H :=
  fun A c hc => (h A c hc).trans_le hn

section Order

variable {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool} {rd : Reader} {f : FnId} {σ : Val}

variable (P tk tr rd) in
/-- **A subtree's pass continues earlier creators**: from token arguments and a heap whose creators lie below the
count `n`, if it agrees, the heap's and the returned tokens' creators lie below the count after it, and its `i`-th
occurrence, if linked, continues a creator below `n + i`. -/
def Ordered (t : Tree) : Prop :=
  ∀ args rets, t.Valid P rd args rets → ∀ pc n H, pc.length = args.length → (t.flow P tk pc n H).ok →
    (∀ (i : ℕ) (p : V) (c : ℕ), (((P.find? t.name).map Fn.params).getD [])[i]? = some p → tk t.name p = true →
      pc[i]? = some c → c < n) → HB n H →
    HB (t.flow P tk pc n H).n (t.flow P tk pc n H).H ∧
      (∀ (i c : ℕ), (t.flow P tk pc n H).rc[i]? = some c → tr t.name i = true → c < (t.flow P tk pc n H).n) ∧
      ∀ i x, (cOccs P (t.flow P tk pc n H).t)[i]? = some x → x.1.flags.linked = true → x.2 x.1.tok < n + i

theorem rc_length {k : Tree} {a r : List E} (hv : k.Valid P rd a r) (pc : List ℕ) (n : ℕ) (H : K → Option ℕ) :
    (k.flow P tk pc n H).rc.length = r.length := by
  cases k with
  | node g σk bufs kids =>
    obtain ⟨fn, hf, -, es, vs, hw, hr, -, -⟩ := hv
    rw [flow_node]
    simp only [nodeFlow, retsOf_eq hf hw, List.length_map]
    rw [← hr, List.length_map]
  | phantom => exact hv.elim

/-- **An atom keeps the bounds**, its pass agreeing. -/
theorem atom_order {s : RSt} {D : List V} {a : Atom} (ht : AtomTyped (tk f) D a) (hD : DefsAs (tk f) s.m D)
    (hok : (atomStep tk f σ s a).ok) (hm : MB (tk f) s.n s.m) (hH : HB s.n s.H) :
    MB (tk f) (atomStep tk f σ s a).n (atomStep tk f σ s a).m ∧ HB (atomStep tk f σ s a).n (atomStep tk f σ s a).H := by
  cases a with
  | keccak msgs tok outs imm fl =>
      refine ⟨fun v c hv hc => ?_, (hH.mono (Nat.le_succ _))⟩
      simp only [atomStep] at hc ⊢
      split at hc
      · rw [setV_apply] at hc
        split at hc
        · cases hc; omega
        · exact (hm v c hv hc).trans (Nat.lt_succ_self _)
      · exact (hm v c hv hc).trans (Nat.lt_succ_self _)
  | copy d x =>
      simp only [atomStep]
      split
      · rename_i hd
        refine ⟨fun v c hv hc => ?_, hH⟩
        dsimp only at hc ⊢
        rw [setV_apply] at hc
        split at hc
        · cases hc
          have htx : tk f x = true := ht.1 ▸ hd
          obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp ((hD.2 x htx).mpr (ht.2 hd).1)
          rw [crOf, hc', Option.getD_some]
          exact hm x c' htx hc'
        · exact hm v c hv hc
      · exact ⟨hm, hH⟩
  | load d p off =>
      by_cases hd : tk f d = true
      · cases hc : s.m d with
        | some c =>
            simp only [atomStep, hd, ↓reduceIte, hc]
            refine ⟨hm, fun A c' hA => ?_⟩
            simp only [setK] at hA
            split at hA
            · cases hA; exact hm d c hd hc
            · exact hH A c' hA
        | none =>
            simp only [atomStep, hd, ↓reduceIte, hc] at hok ⊢
            refine ⟨fun v c' hv hc' => ?_, hH⟩
            rw [setV_apply] at hc'
            split at hc'
            · cases hc'
              obtain ⟨c'', he⟩ := Option.isSome_iff_exists.mp hok.2
              rw [he, Option.getD_some]
              exact hH _ c'' he
            · exact hm v c' hv hc'
      · simp only [atomStep, hd, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hm, hH⟩
  | _ => exact ⟨hm, hH⟩

/-- **The pass over a node's events keeps the bounds**, its callees' passes ordered, and each linked occurrence
continues a creator below the count at it. -/
theorem evs_order (hTT : TokTyped P tk tr) {mF : V → Option ℕ} :
    ∀ (es : List Ev) (s : RSt) (D : List V) (ks : List Tree) (vs : List V) (c : ℕ)
      (Dk : ℕ → List (B2C.KOcc × (V → ℕ))),
    PathTyped P tk tr f D es vs → DefsAs (tk f) s.m D → (evsRun tk f σ s es).1.m = mF →
    s.ks = Tree.flowKids P tk ks → Tree.KidsValid P rd σ (calls es) ks →
    (∀ k ∈ ks, Ordered P tk tr rd k) → (∀ k ∈ ks, Ranked P tk rd k) →
    (∀ i x, (evsRun tk f σ s es).2[i]? = some x → Dk (c + i) = cOccs P x) →
    (∀ msgs tok outs imm fl, Ev.atom (.keccak msgs tok outs imm fl) ∈ es → fl.linked = true → fl.more = true →
      tok ≠ outs.getD 2 default) →
    (evsRun tk f σ s es).1.ok → MB (tk f) s.n s.m → HB s.n s.H →
    MB (tk f) (evsRun tk f σ s es).1.n mF ∧ HB (evsRun tk f σ s es).1.n (evsRun tk f σ s es).1.H ∧
      ∀ i x, (cEvOccs f σ (crOf mF) Dk c es)[i]? = some x → x.1.flags.linked = true → x.2 x.1.tok < s.n + i
  | [], s, D, ks, vs, c, Dk, _, _, hmF, hks, hk, _, _, _, _, _, hm, hH => by
    cases ks with
    | nil =>
      rw [evsRun] at hmF ⊢
      subst hmF
      exact ⟨hm, hH, fun i x h ↦ by simp [cEvOccs] at h⟩
    | cons k ks => exact hk.elim
  | e :: es, s, D, ks, vs, c, Dk, ht, hD, hmF, hks, hk, hO, hR, hDk, hLN, hok, hm, hH => by
    have hagD : ∀ v ∈ D, mF v = s.m v := fun v hv ↦ by rw [← hmF]; exact run_agree ht hD v hv
    have hmono : ∀ k ∈ s.ks, FlowMono k := fun k h => by
      rw [hks] at h; obtain ⟨t, _, rfl⟩ := mem_flowKids h; exact flow_mono t
    have hLN' : ∀ msgs tok outs imm fl, Ev.atom (.keccak msgs tok outs imm fl) ∈ es → fl.linked = true →
        fl.more = true → tok ≠ outs.getD 2 default := fun msgs tok outs imm fl h ↦
      hLN msgs tok outs imm fl (List.mem_cons_of_mem _ h)
    rw [evsRun] at hmF hDk hok ⊢
    simp only [cEvOccs]
    have hok1 : (evStep tk f σ s e).1.ok := (run_mono (step_ks_mono hmono) hok).1
    cases e with
    | atom a =>
      have ht1 : AtomTyped (tk f) D a := ht.1
      obtain ⟨hm1, hH1⟩ := atom_order ht1 hD hok1 hm hH
      have ih := evs_order hTT es (evStep tk f σ s (.atom a)).1 _ ks vs c Dk ht.2 (step_defsAs ht.1 hD) hmF
        (by simp only [evStep]; rw [atomStep_ks]; exact hks) (by rw [calls_atom] at hk; exact hk) hO hR
        (fun i x h ↦ hDk i x (by simpa [evStep] using h)) hLN' hok hm1 hH1
      have hc : c + (calls [Ev.atom a]).length = c := rfl
      rw [hc]
      refine ⟨ih.1, ih.2.1, ?_⟩
      by_cases hkk : ∃ msgs tok outs imm fl, a = .keccak msgs tok outs imm fl
      · obtain ⟨msgs, tok, outs, imm, fl, rfl⟩ := hkk
        have hn : (evStep tk f σ s (.atom (.keccak msgs tok outs imm fl))).1.n = s.n + 1 := rfl
        intro i x h hl
        cases i with
        | zero =>
          simp only [cEvOcc, List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          simp only at hl ⊢
          have htk : tk f tok = true := ht1.2.1 hl
          have htD : tok ∈ D := by
            rcases ht1.2.2.1 tok (by simp) htk with h | ⟨hmo, he⟩
            · exact h
            · exact absurd he (hLN msgs tok outs imm fl List.mem_cons_self hl hmo)
          obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp ((hD.2 tok htk).mpr htD)
          rw [crOf, hagD tok htD, hc', Option.getD_some, Nat.add_zero]
          exact hm tok c' htk hc'
        | succ i =>
          simp only [cEvOcc, List.singleton_append, List.getElem?_cons_succ] at h
          have := ih.2.2 i x h hl
          rw [hn] at this
          omega
      · have hnk : ∀ msgs tok outs imm fl, a ≠ .keccak msgs tok outs imm fl := fun msgs tok outs imm fl e ↦
          hkk ⟨msgs, tok, outs, imm, fl, e⟩
        have hn : (evStep tk f σ s (.atom a)).1.n = s.n := atomStep_n_nk hnk
        rw [cEvOcc_atom hnk, List.nil_append]
        exact fun i x h hl ↦ by rw [← hn]; exact ih.2.2 i x h hl
    | inK c' =>
      have ih := evs_order hTT es (evStep tk f σ s (.inK c')).1 _ ks vs c Dk ht.2 (step_defsAs ht.1 hD) hmF hks
        (by rw [calls_inK] at hk; exact hk) hO hR (fun i x h ↦ hDk i x (by simpa [evStep] using h)) hLN' hok hm hH
      simp only [cEvOcc, List.nil_append, evStep] at ih ⊢
      exact ih
    | call g args rets =>
      rw [calls_call] at hk
      cases ks with
      | nil => exact hk.elim
      | cons k ks =>
        obtain ⟨hn, hc, hk'⟩ := hk
        have hkv : k.Valid P rd (args.map σ) (rets.map σ) := hc
        rw [flowKids_cons] at hks
        set o := k.flow P tk (args.map (crOf s.m)) s.n s.H with ho
        have e1 : (evStep tk f σ s (.call g args rets)) =
            (⟨setVs s.m rets o.rc, o.n, o.H, s.ok ∧ o.ok, Tree.flowKids P tk ks⟩, [o.t]) := by
          simp only [evStep, hks, ho]
        rw [e1] at hmF hDk hok1 hok ⊢
        obtain ⟨fng, hfg, hkind⟩ := ht.1.1
        have hname : k.name = g := hn
        have hle : s.n ≤ o.n := flow_n_le k _ _ _
        have hFl : o.rc.length = (rets.map σ).length := rc_length hkv _ _ _
        obtain ⟨hHo, hrc, hocc⟩ := hO k List.mem_cons_self _ _ hkv (args.map (crOf s.m)) s.n s.H (by simp) hok1.2
          (fun i p c hp htp hc => by
            rw [hname] at hp htp
            rw [hfg] at hp
            simp only [Option.map_some, Option.getD_some] at hp
            have hl : fng.params.length = args.length := by
              simpa using congrArg List.length hkind
            obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hp
            have hia : i < args.length := by omega
            have hta : tk f args[i] = true := by
              have := congrArg (·[i]?) hkind
              simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hia,
                Option.map_some, Option.some.injEq] at this
              rw [← this]; exact htp
            rw [List.getElem?_map, List.getElem?_eq_getElem hia, Option.map_some, Option.some.injEq] at hc
            obtain ⟨c', hc'⟩ :=
              Option.isSome_iff_exists.mp ((hD.2 _ hta).mpr (ht.1.2.1 _ (List.getElem_mem hia) hta))
            rw [crOf, hc', Option.getD_some] at hc
            subst hc
            exact hm _ c' hta hc') hH
        have hm1 : MB (tk f) o.n (setVs s.m rets o.rc) := by
          intro v c hv hc
          by_cases hr : v ∈ rets
          · rw [List.length_map] at hFl
            obtain ⟨i, hi, he⟩ := setVs_some (m := s.m) (cs := o.rc) hr hFl
            rw [he] at hc
            have hil : i < rets.length := (List.getElem?_eq_some_iff.mp hi).1
            have htr : tr k.name i = true := by
              rw [hname]
              have := congrArg (·[i]?) ht.1.2.2.1
              simp only [List.getElem?_map, hi, Option.map_some, List.getElem?_range hil,
                Option.some.injEq] at this
              rw [← this]; exact hv
            exact hrc i c hc htr
          · rw [setVs_of_not_mem hr] at hc
            exact (hm v c hv hc).trans_le hle
        have ih := evs_order hTT es _ _ ks vs (c + 1) Dk ht.2
          (by have := step_defsAs (σ := σ) ht.1 hD; rwa [e1] at this) hmF rfl hk'
          (fun k' h ↦ hO k' (List.mem_cons_of_mem _ h)) (fun k' h ↦ hR k' (List.mem_cons_of_mem _ h))
          (fun i x h ↦ by rw [show c + 1 + i = c + (i + 1) by omega]; exact hDk (i + 1) x (by simpa using h))
          hLN' hok hm1 hHo
        have hrk := hR k List.mem_cons_self _ _ hkv (args.map (crOf s.m)) s.n s.H (by simp)
        rw [← ho] at hrk
        have hD0 : Dk c = cOccs P o.t := hDk 0 o.t (by simp)
        simp only [cEvOcc, calls_call, calls_nil, List.length_cons, List.length_nil, Nat.zero_add, hD0] at ih ⊢
        refine ⟨ih.1, ih.2.1, fun i x h hl ↦ ?_⟩
        rcases Nat.lt_or_ge i (cOccs P o.t).length with hi | hi
        · rw [List.getElem?_append_left hi] at h
          exact hocc i x h hl
        · rw [List.getElem?_append_right hi] at h
          have := ih.2.2 _ x h hl
          rw [← hrk.1] at this
          omega
    | skip g args =>
      rw [calls_skip] at hk
      cases ks with
      | nil => exact hk.elim
      | cons k ks =>
        obtain ⟨-, hc, hk'⟩ := hk
        have hc' : (∃ f σ', k = .phantom f σ') ∧ Phantom P k (args.map σ) := hc
        obtain ⟨⟨g', σk, rfl⟩, -⟩ := hc'
        rw [flowKids_cons] at hks
        set o := (Tree.phantom g' σk).flow P tk (args.map (crOf s.m)) s.n s.H with ho
        have hon : o.n = s.n := by rw [ho, flow_phantom]; rfl
        have hoH : o.H = s.H := by rw [ho, flow_phantom]; rfl
        have e1 : evStep tk f σ s (.skip g args) = (⟨s.m, o.n, o.H, s.ok ∧ o.ok, Tree.flowKids P tk ks⟩, [o.t]) := by
          simp only [evStep, hks, ho]
        rw [e1] at hmF hDk hok ⊢
        have ih := evs_order hTT es _ _ ks vs (c + 1) Dk ht.2
          (by have := step_defsAs (σ := σ) ht.1 hD; rwa [e1] at this) hmF rfl hk'
          (fun k' h ↦ hO k' (List.mem_cons_of_mem _ h)) (fun k' h ↦ hR k' (List.mem_cons_of_mem _ h))
          (fun i x h ↦ by rw [show c + 1 + i = c + (i + 1) by omega]; exact hDk (i + 1) x (by simpa using h))
          hLN' hok (by rw [hon]; exact hm) (by rw [hon, hoH]; exact hH)
        have hph : cOccs P o.t = [] := by rw [ho, flow_phantom]; rfl
        simp only [cEvOcc, calls_skip, calls_nil, List.length_cons, List.length_nil, Nat.zero_add, List.nil_append,
          hon] at ih ⊢
        exact ih

/-- **Every subtree's pass continues earlier creators.** -/
theorem order_flow (hTT : TokTyped P tk tr) (hLN : LinkNotMore P) : ∀ t, Ordered P tk tr rd t := by
  refine Tree.rec_mem (fun f σ bufs kids ih => ?_) (fun f σ => fun _ _ hv ↦ hv.elim)
  intro args rets hv pc n H hpc hok hpar hH
  obtain ⟨fn, hf, hp, es, vs, hw, -, -, hk⟩ := hv
  have hfP := List.mem_of_find?_eq_some hf
  have ht := hTT.path fn hfP σ es vs hw
  rw [Program.id_of_find? hf] at ht
  have hlp : fn.params.length = pc.length := by rw [hpc, ← hp, List.length_map]
  have hD0 := defsAs_params (tk := tk) hf hlp
  have ho : (Memory.Tree.node f σ bufs kids).flow P tk pc n H =
      let r := evsRun tk f σ ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩ es
      ⟨.node f σ (crOf r.1.m) bufs (r.2 ++ r.1.ks.map fun k => (k [] r.1.n r.1.H).t), r.1.n, r.1.H,
        vs.map (crOf r.1.m), r.1.ok⟩ := by
    rw [flow_node]
    simp only [nodeFlow, events_node hf hw, retsOf_eq hf hw]
  rw [ho] at hok ⊢
  simp only at hok ⊢
  set r := evsRun tk f σ ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩ es with hr
  have hLNf : ∀ msgs tok outs imm fl, Ev.atom (.keccak msgs tok outs imm fl) ∈ es → fl.linked = true →
      fl.more = true → tok ≠ outs.getD 2 default := fun msgs tok outs imm fl h ↦
    hLN fn hfP σ es vs hw msgs tok outs imm fl h
  have hm0 : MB (tk f) n (paramCr P f pc) := fun v c hv hc => by
    simp only [paramCr, hf, Option.map_some, Option.getD_some] at hc
    obtain ⟨i, hi, hci⟩ := lookup_zip_some hc
    exact hpar i v c (by simp [Tree.name, hf, hi]) hv hci
  have h := evs_order (rd := rd) (mF := r.1.m) hTT es ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩ _
    kids vs 0 (fun i ↦ (cKidsOccs P (r.2 ++ r.1.ks.map fun k => (k [] r.1.n r.1.H).t)).getD i []) ht hD0 rfl rfl hk
    ih (fun k _ ↦ rank_flow hTT k)
    (fun i x h ↦ by
      rw [Nat.zero_add]
      exact cKidsOccs_getD (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h))
    hLNf hok hm0 hH
  refine ⟨h.2.1, fun i c hc htr => ?_, fun i x hx hl => ?_⟩
  · obtain ⟨D', hD'e, hDD'⟩ := run_defsAs (σ := σ) (s := ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩) ht hD0
    rw [List.getElem?_map] at hc
    cases hvi : vs[i]? with
    | none => rw [hvi] at hc; cases hc
    | some v =>
      rw [hvi, Option.map_some, Option.some.injEq] at hc
      have hil : i < vs.length := (List.getElem?_eq_some_iff.mp hvi).1
      have htk : tk f v = true := by
        have := congrArg (·[i]?) hD'e.1
        simp only [List.getElem?_map, hvi, Option.map_some, List.getElem?_range hil, Option.some.injEq] at this
        rw [this]; exact htr
      obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp ((hDD'.2 v htk).mpr (hD'e.2 v (List.mem_of_getElem? hvi) htk))
      rw [← hc, crOf, hc', Option.getD_some]
      exact h.1 v c' htk hc'
  · have he : (Memory.Tree.node f σ [] []).events P = es := events_node hf hw
    simp only [cOccs, he] at hx
    exact h.2.2 i x hx hl

end Order

/-- **A linked occurrence continues an earlier step**: on a typed program none of whose linked `KECCAK`s continues
its own `more` output, a valid tree whose pass agrees. -/
theorem before_flow {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool} {rd : Reader} (hTT : TokTyped P tk tr)
    (hLN : LinkNotMore P) {t : Tree} (hv : t.Valid P rd [] []) (hok : (t.retokOut P tk).ok) :
    ∀ j w, contOf P (t.retokOut P tk).t j = some w → w < j := by
  intro j w hj
  have h := (order_flow hTT hLN t [] [] hv [] 0 (fun _ => none) rfl hok (fun i p c _ _ hc => by simp at hc)
    (fun A c hc => by simp at hc)).2.2
  unfold contOf at hj
  cases hx : (cOccs P (t.retokOut P tk).t)[j]? with
  | none => rw [hx] at hj; cases hj
  | some x =>
    rw [hx, Option.bind_some] at hj
    split at hj
    · rename_i hl
      cases hj
      simpa using h j x hx hl
    · cases hj

end

end LeanVM.Guest.EndExec
