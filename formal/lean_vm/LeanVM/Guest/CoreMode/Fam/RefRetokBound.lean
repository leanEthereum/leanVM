/-
  LeanVM.Guest.CoreMode.Fam.RefRetokBound

  The pass's creators are below its count: every token value a path of a node names, and every token
  parameter of a phantom, has a creator below the number of `KECCAK` atoms the pass counts over the tree
  (`retokOut_named`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKSpecNamed
public import LeanVM.Guest.Memory.Twin

/-!
# Creators below the count

The pass (`Tree.flow`) creates a `more` output at the count `n` of the `KECCAK` atoms before it, and every
other creator is copied from a defined token value, an argument's, a callee's returned value's or a heap cell's.
So with the counts only growing (`flow_n_le`), every creator of a defined token value lies below the count at
the tree's end; the typing (`TokTyped`, `KeccakUsesTyped`) defines each token value a path names. `MInv` and
`HInv` of the named pass with one state for every creator are the bounds (`atomN`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.EndExec

@[expose] public section

variable {P : Core.Program} {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool}

/-! ## The counts grow -/

section Mono

variable {f : FnId} {σ : Val}

theorem step_n_le {s : RSt} (hk : ∀ k ∈ s.ks, ∀ pc n H, n ≤ (k pc n H).n) :
    ∀ e : Ev, s.n ≤ (evStep tk f σ s e).1.n ∧ ∀ k ∈ (evStep tk f σ s e).1.ks, ∀ pc n H, n ≤ (k pc n H).n
  | .atom a => by
      refine ⟨?_, by simp only [evStep]; rw [atomStep_ks]; exact hk⟩
      cases hka : a.isKeccak
      · simp only [evStep]; rw [atomStep_n hka]
      · cases a <;> simp_all [Atom.isKeccak, evStep, atomStep_n_keccak]
  | .inK _ => ⟨le_rfl, hk⟩
  | .call g args rets => by
      simp only [evStep]
      split
      · rename_i k ks he
        rw [he] at hk
        exact ⟨hk k List.mem_cons_self _ _ _, fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')⟩
      · exact ⟨le_rfl, hk⟩
  | .skip g args => by
      simp only [evStep]
      split
      · rename_i k ks he
        rw [he] at hk
        exact ⟨hk k List.mem_cons_self _ _ _, fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')⟩
      · exact ⟨le_rfl, hk⟩

theorem run_n_le : ∀ (es : List Ev) (s : RSt), (∀ k ∈ s.ks, ∀ pc n H, n ≤ (k pc n H).n) →
    s.n ≤ (evsRun tk f σ s es).1.n
  | [], s, _ => by rw [evsRun]
  | e :: es, s, hk => by
      rw [evsRun]
      obtain ⟨h1, h2⟩ := step_n_le (f := f) (σ := σ) hk e
      exact h1.trans (run_n_le es _ h2)

/-- **The pass's count grows.** -/
theorem flow_n_le : ∀ (t : Tree) (pc : List ℕ) (n : ℕ) (H : K → Option ℕ), n ≤ (t.flow P tk pc n H).n := by
  refine Tree.rec_mem (fun f σ bufs kids ih pc n H => ?_) (fun f σ pc n H => ?_)
  · rw [flow_node]
    show n ≤ (evsRun tk f σ ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩ _).1.n
    exact run_n_le (f := f) (σ := σ) _ ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩ fun k hk => by
      obtain ⟨t, ht, rfl⟩ := mem_flowKids (P := P) (tk := tk) (ks := kids) hk
      exact ih t ht
  · rw [flow_phantom]; exact le_rfl

end Mono

/-! ## Creators below the count -/

section Bound

variable (P tk tr) (N : ℕ)

/-- One state for every creator: `MInv` and `HInv` of it are bounds. -/
abbrev zS : ℕ → Option KeccakState := fun _ => some zeroState

/-- **A node's named token values and a phantom's token parameters have creators below `N`.** -/
def NamedB : Bool → FnId → Val → (V → ℕ) → Prop
  | true, f, σ, ci => ∃ fn es vs, P.find? f = some fn ∧ walk σ fn.body = .ret es vs ∧ ∀ p, tk f p = true →
      (p ∈ fn.params ∨ (∃ e ∈ es, p ∈ e.uses) ∨ p ∈ vs) → ci p < N
  | false, f, _, ci => ∀ fn, P.find? f = some fn → ∀ p ∈ fn.params, tk f p = true → ci p < N

/-- **What the pass gives a subtree below `N`**: from arguments' creators below `N`, if it agrees, from a heap
whose creators are below `N`, the heap after it, its returned values' creators and its named values' creators
are. -/
def FlowB (t : Tree) : Prop :=
  ∀ (rdm : Reader) (args rets : List E) (pc : List ℕ) (n : ℕ) (H : K → Option ℕ), t.Valid P rdm args rets →
    pc.length = args.length → (t.flow P tk pc n H).n ≤ N →
    (t.flow P tk pc n H).rc.length = rets.length ∧ ((t.flow P tk pc n H).ok →
    (∀ (i : ℕ) (p : V) (c : ℕ), (((P.find? t.name).map Fn.params).getD [])[i]? = some p → tk t.name p = true →
      pc[i]? = some c → c < N) →
    HInv zS N (fun _ => zeroState) H → HInv zS N (fun _ => zeroState) (t.flow P tk pc n H).H ∧
      (∀ (i c : ℕ), (t.flow P tk pc n H).rc[i]? = some c → tr t.name i = true → c < N) ∧
      (t.flow P tk pc n H).t.Every (NamedB P tk N))

variable {P tk tr N}

section Node

variable {f : FnId} {σ : Val}

/-- **A node's pass keeps its creators below `N`**: over its events from `s`, its callees' passes given by
`FlowB`, it enters every callee, and if it agrees, the creators of its values and the heap's cells stay below
`N` and the callees entered are below `N`. -/
theorem evsB (hTT : TokTyped P tk tr) {rdm : Reader} :
    ∀ (es : List Ev) (s : RSt) (D : List V) (ks : List Tree) (vs : List V),
    PathTyped P tk tr f D es vs → DefsAs (tk f) s.m D →
    s.ks = Tree.flowKids P tk ks → Tree.KidsValid P rdm σ (calls es) ks → (∀ k ∈ ks, FlowB P tk tr N k) →
    (evsRun tk f σ s es).1.n ≤ N →
    (evsRun tk f σ s es).1.ks = [] ∧
    ((evsRun tk f σ s es).1.ok → MInv tk zS N f (fun _ => zeroState) s.m → HInv zS N (fun _ => zeroState) s.H →
      MInv tk zS N f (fun _ => zeroState) (evsRun tk f σ s es).1.m ∧
        HInv zS N (fun _ => zeroState) (evsRun tk f σ s es).1.H ∧
        CTree.EveryKids (NamedB P tk N) (evsRun tk f σ s es).2)
  | [], s, D, ks, vs, _, _, hks, hkv, _, _ => by
    cases ks with
    | cons k ks => exact hkv.elim
    | nil =>
      rw [evsRun]
      exact ⟨by rw [hks, flowKids_nil], fun _ hm hH => ⟨hm, hH, by rw [CTree.EveryKids]; trivial⟩⟩
  | e :: es, s, D, ks, vs, ht, hD, hks, hkv, hfn, hN => by
    have hmono : ∀ k ∈ s.ks, FlowMono k := fun k h => by
      rw [hks] at h; obtain ⟨t, _, rfl⟩ := mem_flowKids h; exact flow_mono t
    have hnk : ∀ k ∈ s.ks, ∀ pc n H, n ≤ (k pc n H).n := fun k h => by
      rw [hks] at h; obtain ⟨t, _, rfl⟩ := mem_flowKids h; exact flow_n_le t
    have hD' := step_defsAs (σ := σ) (s := s) ht.1 hD
    rw [evsRun] at hN ⊢
    dsimp only at hN ⊢
    have hle : (evStep tk f σ s e).1.n ≤ (evsRun tk f σ (evStep tk f σ s e).1 es).1.n :=
      run_n_le es _ (step_n_le (f := f) (σ := σ) hnk e).2
    have rest : ∀ ks' : List Tree, (evStep tk f σ s e).1.ks = Tree.flowKids P tk ks' →
        Tree.KidsValid P rdm σ (calls es) ks' → (∀ k ∈ ks', FlowB P tk tr N k) →
        (evsRun tk f σ (evStep tk f σ s e).1 es).1.ks = [] ∧
        ((evsRun tk f σ (evStep tk f σ s e).1 es).1.ok →
          MInv tk zS N f (fun _ => zeroState) (evStep tk f σ s e).1.m →
          HInv zS N (fun _ => zeroState) (evStep tk f σ s e).1.H →
          MInv tk zS N f (fun _ => zeroState) (evsRun tk f σ (evStep tk f σ s e).1 es).1.m ∧
            HInv zS N (fun _ => zeroState) (evsRun tk f σ (evStep tk f σ s e).1 es).1.H ∧
            CTree.EveryKids (NamedB P tk N) (evsRun tk f σ (evStep tk f σ s e).1 es).2) :=
      fun ks' hks' hkv' hfn' => evsB hTT es _ _ ks' vs ht.2 hD' hks' hkv' hfn' hN
    have hev : ∀ (L : List CTree), CTree.EveryKids (NamedB P tk N) L →
        CTree.EveryKids (NamedB P tk N) (evsRun tk f σ (evStep tk f σ s e).1 es).2 →
        CTree.EveryKids (NamedB P tk N) (L ++ (evsRun tk f σ (evStep tk f σ s e).1 es).2) := by
      intro L hL hR
      induction L with
      | nil => exact hR
      | cons c L ih =>
        rw [CTree.EveryKids] at hL
        rw [List.cons_append, CTree.EveryKids]
        exact ⟨hL.1, ih hL.2⟩
    cases e with
    | atom a =>
      have hks' : (evStep tk f σ s (.atom a)).1.ks = Tree.flowKids P tk ks := by
        simp only [evStep]; rw [atomStep_ks]; exact hks
      obtain ⟨h2, h3⟩ := rest ks hks' hkv hfn
      refine ⟨h2, fun hok hm hH => ?_⟩
      have hm1 := run_mono (step_ks_mono (e := .atom a) (σ := σ) (f := f) hmono) hok
      obtain ⟨hmA, hHA⟩ := atomN (Hs := fun _ => zeroState) (sp := fun _ => zeroState) ht.1 hD
        (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
        (fun msgs tok outs imm fl e _ => by
          subst e
          have : (evStep tk f σ s (.atom (.keccak msgs tok outs imm fl))).1.n = s.n + 1 := rfl
          exact ⟨by omega, rfl⟩) hm1.1 hm hH
      obtain ⟨r1, r2, r3⟩ := h3 hok hmA hHA
      exact ⟨r1, r2, by simpa [evStep] using r3⟩
    | inK c =>
      obtain ⟨h2, h3⟩ := rest ks hks hkv hfn
      refine ⟨h2, fun hok hm hH => ?_⟩
      obtain ⟨r1, r2, r3⟩ := h3 hok hm hH
      exact ⟨r1, r2, by simpa [evStep] using r3⟩
    | call g args rets =>
      rw [calls_call] at hkv
      cases ks with
      | nil => exact hkv.elim
      | cons k ks =>
        obtain ⟨hn, hc, hkv'⟩ := hkv
        have hkV : k.Valid P rdm (args.map σ) (rets.map σ) := hc
        rw [flowKids_cons] at hks
        have e1 : evStep tk f σ s (.call g args rets) =
            (⟨setVs s.m rets (k.flow P tk (args.map (crOf s.m)) s.n s.H).rc,
              (k.flow P tk (args.map (crOf s.m)) s.n s.H).n, (k.flow P tk (args.map (crOf s.m)) s.n s.H).H,
              s.ok ∧ (k.flow P tk (args.map (crOf s.m)) s.n s.H).ok, Tree.flowKids P tk ks⟩,
              [(k.flow P tk (args.map (crOf s.m)) s.n s.H).t]) := by
          simp only [evStep, hks]
        obtain ⟨fng, hfg, hkind⟩ := ht.1.1
        have hname : k.name = g := hn
        have hks' : (evStep tk f σ s (.call g args rets)).1.ks = Tree.flowKids P tk ks := by rw [e1]
        obtain ⟨h2, h3⟩ := rest ks hks' hkv' (fun k' hk' => hfn k' (List.mem_cons_of_mem _ hk'))
        refine ⟨h2, fun hok hm hH => ?_⟩
        have hm1 := run_mono (step_ks_mono (e := .call g args rets) (σ := σ) (f := f) hmono) hok
        rw [e1] at hm1
        obtain ⟨hFl, hFk⟩ := hfn k List.mem_cons_self rdm (args.map σ) (rets.map σ) (args.map (crOf s.m)) s.n s.H
          hkV (by simp) (by have h := hle.trans hN; rw [e1] at h; exact h)
        have hFk := hFk hm1.1.2 (fun i p c hp htp hc => by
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
            exact (hm _ c' hta hc').1) hH
        obtain ⟨hHo, hrc, hnm⟩ := hFk
        have hmA : MInv tk zS N f (fun _ => zeroState) (evStep tk f σ s (.call g args rets)).1.m := by
          rw [e1]
          intro v c hv hc
          dsimp only at hc
          by_cases hr : v ∈ rets
          · rw [List.length_map] at hFl
            obtain ⟨i, hi, he⟩ := setVs_some (m := s.m)
              (cs := (k.flow P tk (args.map (crOf s.m)) s.n s.H).rc) hr hFl
            rw [he] at hc
            have hil : i < rets.length := (List.getElem?_eq_some_iff.mp hi).1
            have htr : tr k.name i = true := by
              rw [hname]
              have := congrArg (·[i]?) ht.1.2.2.1
              simp only [List.getElem?_map, hi, Option.map_some, List.getElem?_range hil,
                Option.some.injEq] at this
              rw [← this]; exact hv
            exact ⟨hrc i c hc htr, rfl⟩
          · rw [setVs_of_not_mem hr] at hc
            exact hm v c hv hc
        have hHA : HInv zS N (fun _ => zeroState) (evStep tk f σ s (.call g args rets)).1.H := by rw [e1]; exact hHo
        obtain ⟨r1, r2, r3⟩ := h3 hok hmA hHA
        refine ⟨r1, r2, ?_⟩
        have e2 : (evStep tk f σ s (.call g args rets)).2 = [(k.flow P tk (args.map (crOf s.m)) s.n s.H).t] := by
          rw [e1]
        rw [e2]
        exact hev _ (by rw [CTree.EveryKids, CTree.EveryKids]; exact ⟨hnm, trivial⟩) r3
    | skip g args =>
      rw [calls_skip] at hkv
      cases ks with
      | nil => exact hkv.elim
      | cons k ks =>
        obtain ⟨hn, hc, hkv'⟩ := hkv
        have hc' : (∃ f σ', k = .phantom f σ') ∧ Phantom P k (args.map σ) := hc
        obtain ⟨⟨g', σk, rfl⟩, -⟩ := hc'
        have hname : g' = g := hn
        rw [flowKids_cons] at hks
        have e1 : evStep tk f σ s (.skip g args) =
            (⟨s.m, s.n, s.H, s.ok ∧ True, Tree.flowKids P tk ks⟩,
              [.phantom g' σk (crOf (paramCr P g' (args.map (crOf s.m))))]) := by
          simp only [evStep, hks, flow_phantom, phantomFlow]
        have hks' : (evStep tk f σ s (.skip g args)).1.ks = Tree.flowKids P tk ks := by rw [e1]
        obtain ⟨h2, h3⟩ := rest ks hks' hkv' (fun k' hk' => hfn k' (List.mem_cons_of_mem _ hk'))
        refine ⟨h2, fun hok hm hH => ?_⟩
        have hmA : MInv tk zS N f (fun _ => zeroState) (evStep tk f σ s (.skip g args)).1.m := by rw [e1]; exact hm
        have hHA : HInv zS N (fun _ => zeroState) (evStep tk f σ s (.skip g args)).1.H := by rw [e1]; exact hH
        obtain ⟨r1, r2, r3⟩ := h3 hok hmA hHA
        refine ⟨r1, r2, ?_⟩
        have e2 : (evStep tk f σ s (.skip g args)).2 =
            [.phantom g' σk (crOf (paramCr P g' (args.map (crOf s.m))))] := by
          rw [e1]
        rw [e2]
        refine hev _ ?_ r3
        rw [CTree.EveryKids, CTree.EveryKids, CTree.Every]
        refine ⟨fun fn hfn' p hp htp => ?_, trivial⟩
        subst hname
        obtain ⟨fng, hfg, hkind⟩ := ht.1.1
        rw [hfg, Option.some.injEq] at hfn'
        subst hfn'
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
        have hil : i < fng.params.length := (List.getElem?_eq_some_iff.mp hi).1
        have hl : fng.params.length = args.length := by simpa using congrArg List.length hkind
        have hia : i < args.length := by omega
        have hta : tk f args[i] = true := by
          have := congrArg (·[i]?) hkind
          simp only [List.getElem?_map, hi, List.getElem?_eq_getElem hia, Option.map_some, Option.some.injEq] at this
          rw [← this]; exact htp
        obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp ((hD.2 _ hta).mpr (ht.1.2 _ (List.getElem_mem hia) hta))
        have hnd : fng.params.Nodup := hTT.params fng (List.mem_of_find?_eq_some hfg)
        have hmap := map_lookup_zip (cs := args.map (crOf s.m)) hnd (by rw [List.length_map]; exact hl)
        have h1 := congrArg (·[i]?) hmap
        simp only [List.getElem?_map, hi, List.getElem?_eq_getElem hia, Option.map_some, Option.some.injEq] at h1
        have hpc : paramCr P g' (args.map (crOf s.m)) = fun v => (fng.params.zip (args.map (crOf s.m))).lookup v := by
          funext v; simp only [paramCr, hfg, Option.map_some, Option.getD_some]
        rw [hpc, h1, crOf, hc', Option.getD_some]
        exact (hm _ c' hta hc').1

end Node

/-- **Every subtree's pass keeps its creators below `N`.** -/
theorem flowB_all (hTT : TokTyped P tk tr) (hU : KeccakUsesTyped P tk) : ∀ t, FlowB P tk tr N t := by
  refine Tree.rec_mem (fun f σ bufs kids ih => ?_) (fun f σ => ?_)
  · intro rdm args rets pc n H hv hpc hN
    obtain ⟨fn, hf, hp, es, vs, hw, hr, hes, hkv⟩ := hv
    have hfP := List.mem_of_find?_eq_some hf
    have hid := Program.id_of_find? hf
    have hev : ∀ {bs ks'}, (Tree.node f σ bs ks').events P = es := events_node hf hw
    have ht := hTT.path fn hfP σ es vs hw
    have hu := hU fn hfP σ es vs hw
    rw [hid] at ht hu
    have hlp : fn.params.length = pc.length := by rw [hpc, ← hp, List.length_map]
    have hD0 := defsAs_params (tk := tk) hf hlp
    have ho : (Tree.node f σ bufs kids).flow P tk pc n H =
        let r := evsRun tk f σ ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩ es
        ⟨.node f σ (crOf r.1.m) bufs (r.2 ++ r.1.ks.map fun k => (k [] r.1.n r.1.H).t), r.1.n, r.1.H,
          vs.map (crOf r.1.m), r.1.ok⟩ := by
      rw [flow_node]
      simp only [nodeFlow, hev, retsOf_eq hf hw]
    rw [ho] at hN ⊢
    dsimp only at hN ⊢
    obtain ⟨e2, e3⟩ := evsB (rdm := rdm) hTT es ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩ _ kids vs ht
      hD0 rfl hkv ih hN
    refine ⟨by rw [List.length_map, ← hr, List.length_map], fun hok hpar hH => ?_⟩
    have hm0 : MInv tk zS N f (fun _ => zeroState) (paramCr P f pc) := fun v c hv hc => by
      simp only [paramCr, hf, Option.map_some, Option.getD_some] at hc
      obtain ⟨i, hi, hci⟩ := lookup_zip_some hc
      exact ⟨hpar i v c (by simpa [Tree.name, hf] using hi) hv hci, rfl⟩
    obtain ⟨m1, m2, m3⟩ := e3 hok hm0 hH
    set r := evsRun tk f σ ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩ es with hr_def
    obtain ⟨D', hT', hD'⟩ := run_defsAs (σ := σ) (s := ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩) ht hD0
    have hU' := run_uses (σ := σ) (s := ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩) ht hu hD0
    have hvs : ∀ v ∈ vs, tk f v = true → (r.1.m v).isSome = true := fun v hv htv =>
      (hD'.2 v htv).mpr (hT'.2 v hv htv)
    refine ⟨m2, fun i c hc htr => ?_, ?_⟩
    · rw [List.getElem?_map] at hc
      obtain ⟨v, hvi, rfl⟩ := Option.map_eq_some_iff.mp hc
      have hil : i < vs.length := (List.getElem?_eq_some_iff.mp hvi).1
      have htv : tk f v = true := by
        have := congrArg (·[i]?) (pathTyped_rets ht)
        simp only [List.getElem?_map, hvi, Option.map_some, List.getElem?_range hil, Option.some.injEq] at this
        rw [this]; exact htr
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hvs v (List.mem_of_getElem? hvi) htv)
      rw [crOf, hc, Option.getD_some]
      exact (m1 v c htv hc).1
    · rw [e2, List.map_nil, List.append_nil, CTree.Every]
      refine ⟨⟨fn, es, vs, hf, hw, fun p htp hpu => ?_⟩, m3⟩
      have hs : (r.1.m p).isSome = true := by
        rcases hpu with hpp | ⟨e, he, hpe⟩ | hpv
        · exact hU'.1 p (List.mem_filter.mpr ⟨hpp, htp⟩)
        · exact hU'.2 e he p hpe htp
        · exact hvs p hpv htp
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
      rw [crOf, hc, Option.getD_some]
      exact (m1 p c htp hc).1
  · intro _ _ _ _ _ _ hv
    exact hv.elim

end Bound

/-- **The re-tokened tree's creators lie below the pass's count**: each node's named token values and each
phantom's token parameters, and the heap's token cells. -/
theorem retokOut_named (hTT : TokTyped P tk tr) (hU : KeccakUsesTyped P tk) {rd : Reader} {t : Tree}
    (hv : t.Valid P rd [] []) (hok : (t.retokOut P tk).ok) :
    (t.retokOut P tk).t.Every (NamedB P tk (t.retokOut P tk).n) ∧
      ∀ A c, (t.retokOut P tk).H A = some c → c < (t.retokOut P tk).n := by
  obtain ⟨-, h⟩ := flowB_all (N := (t.retokOut P tk).n) hTT hU t rd [] [] [] 0 (fun _ => none) hv rfl le_rfl
  obtain ⟨hH, -, hE⟩ := h hok (fun i p c _ _ hc => by simp at hc) (fun A c hc => by simp at hc)
  exact ⟨hE, fun A c hc => (hH A c hc).1⟩

end

end LeanVM.Guest.Memory
