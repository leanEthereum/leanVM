/-
  LeanVM.Guest.CoreMode.Fam.RefRank

  The creators the re-tokening pass gives are the ranks of the `KECCAK` occurrences: the `j`-th occurrence of
  the re-tokened tree (`B2C.treeOccs`, the run's `j`-th `KECCAK` step) creates the token `j` (`occTok_retok`).
-/

module

public import LeanVM.Guest.Memory.Retok
public import LeanVM.Guest.B2C.B2
public import LeanVM.Guest.CoreMode.Fam.RefTypedTrace

/-!
# Creators are ranks

The pass `Tree.flow` counts the `KECCAK` atoms in event order, a call's callee's at its call, and creates the
`more` output of each the count before it. `B2C.treeOccs` lists the same atoms in the same order. `cOccs`: the
occurrences of a tree with creators, each with its instance's creators, frames left out.

* `treeOccs_strip`: the occurrences of the re-tokened tree, frames left out, are `cOccs`' with the token values
  re-chosen (`occOf`).
* `rank_flow`: on a valid tree, the pass counts `cOccs`' occurrences, and the `i`-th's `more` output, a token, is
  created by the count before the subtree plus `i`.
* `occTok_retok`: `OccTok` of the re-tokened tree's occurrences, the continuation of the `j`-th `contOf` (its token
  value's creator), on a program whose `KECCAK`s create and continue token values (`KeccakKinds`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-! ## Occurrences with creators -/

/-- An occurrence with its frame left out. -/
def occStrip (o : B2C.KOcc) : B2C.KOcc := { o with fp := 0 }

/-- An occurrence with creators, its token values re-chosen: `W` of their creators. -/
def occOf (tk : FnId → V → Bool) (W : ℕ → E) (x : B2C.KOcc × (V → ℕ)) : B2C.KOcc :=
  { x.1 with σ := tokVal tk W x.1.j x.1.σ x.2 }

/-- The occurrences with creators of one event of `f`'s instance: a `KECCAK` atom its own, an entered call
its callee's, `Dk n` for its call index `n`. -/
def cEvOcc (f : FnId) (σ : Val) (ci : V → ℕ) (Dk : ℕ → List (B2C.KOcc × (V → ℕ))) (n : ℕ) :
    Ev → List (B2C.KOcc × (V → ℕ))
  | .atom (.keccak msgs tok outs imm flags) => [(⟨f, 0, σ, msgs, tok, outs, imm, flags⟩, ci)]
  | .call .. => Dk n
  | _ => []

/-- The occurrences with creators of events, their calls from the `n`-th on. -/
def cEvOccs (f : FnId) (σ : Val) (ci : V → ℕ) (Dk : ℕ → List (B2C.KOcc × (V → ℕ))) :
    ℕ → List Ev → List (B2C.KOcc × (V → ℕ))
  | _, [] => []
  | n, e :: es => cEvOcc f σ ci Dk n e ++ cEvOccs f σ ci Dk (n + (calls [e]).length) es

variable (P : Core.Program)

mutual
/-- **The `KECCAK` occurrences of a tree with creators**, each with its instance's creators, in event order, an
entered call's callee's at its call event. -/
noncomputable def cOccs : CTree → List (B2C.KOcc × (V → ℕ))
  | .node f σ ci _ kids =>
    cEvOccs f σ ci (fun i ↦ (cKidsOccs kids).getD i []) 0 ((Memory.Tree.node f σ [] []).events P)
  | .phantom .. => []

/-- `cOccs` of each. -/
noncomputable def cKidsOccs : List CTree → List (List (B2C.KOcc × (V → ℕ)))
  | [] => []
  | k :: ks => cOccs k :: cKidsOccs ks
end

variable {P}

theorem cKidsOccs_getD : ∀ {ks : List CTree} {i : ℕ} {x : CTree}, ks[i]? = some x →
    (cKidsOccs P ks).getD i [] = cOccs P x
  | [], _, _, h => by simp at h
  | k :: ks, 0, x, h => by
    obtain rfl : k = x := by simpa using h
    simp [cKidsOccs]
  | k :: ks, i + 1, x, h => by
    simp only [cKidsOccs, List.getD_cons_succ]
    exact cKidsOccs_getD (by simpa using h)

theorem cKidsOccs_getD_none : ∀ {ks : List CTree} {i : ℕ}, ks.length ≤ i → (cKidsOccs P ks).getD i [] = []
  | [], _, _ => by simp [cKidsOccs]
  | k :: ks, 0, h => by simp at h
  | k :: ks, i + 1, h => by
    simp only [cKidsOccs, List.getD_cons_succ]
    exact cKidsOccs_getD_none (by simp at h; omega)

/-! ## The re-tokened tree's occurrences -/

section Strip

variable {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool} {W : ℕ → E}

/-- Events' occurrences, frames left out, re-chosen. -/
theorem evOccs_strip {f : FnId} {fp : ℕ} {σ : Val} {ci : V → ℕ} {Dk : ℕ → List B2C.KOcc}
    {Dk' : ℕ → List (B2C.KOcc × (V → ℕ))}
    (hD : ∀ i, (Dk i).map occStrip = (Dk' i).map (occStrip ∘ occOf tk W)) :
    ∀ (n : ℕ) (es : List Ev), (B2C.evOccs f fp (tokVal tk W f σ ci) Dk n es).map occStrip =
      (cEvOccs f σ ci Dk' n es).map (occStrip ∘ occOf tk W)
  | _, [] => rfl
  | n, e :: es => by
    simp only [B2C.evOccs, cEvOccs, List.map_append, evOccs_strip hD (n + (calls [e]).length) es]
    congr 1
    cases e with
    | atom a => cases a <;> rfl
    | call => exact hD n
    | _ => rfl

end Strip

section Strip2

variable {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool} {W : ℕ → E}

mutual
/-- **The re-tokened tree's occurrences**, frames left out, are those with creators, re-chosen. -/
theorem treeOccs_strip (hTT : TokTyped coreProgram tk tr) :
    ∀ (c : CTree) (p : ℕ × ℕ), (B2C.treeOccs p (c.toTree tk W)).map occStrip =
      (cOccs coreProgram c).map (occStrip ∘ occOf tk W)
  | .node f σ ci bufs kids, p => by
    rw [toTree_node]
    simp only [B2C.treeOccs]
    rw [events_tokVal (bufs := []) (kids := []) hTT]
    refine evOccs_strip (fun i ↦ ?_) 0 _
    exact kidsOccs_strip hTT kids _ (by rw [length_kidPos, List.length_map, List.length_map]) i
  | .phantom .., p => by
    rw [toTree_phantom]
    show List.map _ [] = List.map _ []
    rfl

/-- `treeOccs_strip` of callees at their positions. -/
theorem kidsOccs_strip (hTT : TokTyped coreProgram tk tr) :
    ∀ (ks : List CTree) (ps : List (ℕ × ℕ)), ps.length = ks.length → ∀ i,
      ((B2C.kidsOccs ps (ks.map (CTree.toTree tk W))).getD i []).map occStrip =
        ((cKidsOccs coreProgram ks).getD i []).map (occStrip ∘ occOf tk W)
  | [], ps, h, i => by
    cases ps with
    | nil =>
      rw [show cKidsOccs coreProgram [] = [] from rfl]
      simp [B2C.kidsOccs]
    | cons => simp at h
  | k :: ks, [], h, i => by simp at h
  | k :: ks, q :: ps, h, i => by
    cases i with
    | zero => simpa [B2C.kidsOccs, cKidsOccs] using treeOccs_strip hTT k q
    | succ i =>
      simp only [List.map_cons, B2C.kidsOccs, List.getD_cons_succ]
      exact kidsOccs_strip hTT ks ps (by simpa using h) i
end

end Strip2

/-! ## Ranks -/

section Rank

variable {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool} {rd : Reader}

variable (P tk rd) in
/-- **A valid subtree's pass counts its occurrences**, from any count `n` and its arguments' creators, and the
`i`-th's `more` output, a token, is created by `n + i`. -/
def Ranked (t : Tree) : Prop :=
  ∀ args rets, t.Valid P rd args rets → ∀ pc n H, pc.length = args.length →
    n + (cOccs P (t.flow P tk pc n H).t).length = (t.flow P tk pc n H).n ∧
    ∀ i x, (cOccs P (t.flow P tk pc n H).t)[i]? = some x → x.1.flags.more = true →
      tk x.1.j (x.1.outs.getD 2 default) = true → x.2 (x.1.outs.getD 2 default) = n + i

/-- No call. -/
theorem calls_nil : calls [] = [] := rfl

theorem atomStep_n {f : FnId} {σ : Val} {s : RSt} :
    ∀ a : Atom, (atomStep tk f σ s a).n = s.n + match a with | .keccak .. => 1 | _ => 0 := by
  intro a
  cases a with
  | keccak => rfl
  | copy d x => simp only [atomStep]; split <;> rfl
  | load d p off =>
    simp only [atomStep]
    split
    · split <;> rfl
    · rfl
  | _ => rfl

/-- A non-`KECCAK` atom has no occurrence. -/
theorem cEvOcc_atom {f : FnId} {σ : Val} {ci : V → ℕ} {Dk : ℕ → List (B2C.KOcc × (V → ℕ))} {n : ℕ} {a : Atom}
    (h : ∀ msgs tok outs imm fl, a ≠ .keccak msgs tok outs imm fl) : cEvOcc f σ ci Dk n (.atom a) = [] := by
  cases a <;> first | rfl | exact absurd rfl (h _ _ _ _ _)

/-- A non-`KECCAK` atom counts none. -/
theorem atomStep_n_nk {f : FnId} {σ : Val} {s : RSt} {a : Atom}
    (h : ∀ msgs tok outs imm fl, a ≠ .keccak msgs tok outs imm fl) : (atomStep tk f σ s a).n = s.n := by
  have := atomStep_n (tk := tk) (f := f) (σ := σ) (s := s) a
  cases a <;> first | exact absurd rfl (h _ _ _ _ _) | simpa using this

/-- **The pass over a node's events counts their occurrences**, its callees' counted by their passes, and the
`i`-th's `more` output created by the count before plus `i`. -/
theorem evs_rank (hTT : TokTyped P tk tr) {f : FnId} {σ : Val} {mF : V → Option ℕ} :
    ∀ (es : List Ev) (s : RSt) (D : List V) (ks : List Tree) (vs : List V) (c : ℕ)
      (Dk : ℕ → List (B2C.KOcc × (V → ℕ))),
    PathTyped P tk tr f D es vs → DefsAs (tk f) s.m D → (evsRun tk f σ s es).1.m = mF →
    s.ks = Tree.flowKids P tk ks → Tree.KidsValid P rd σ (calls es) ks →
    (∀ k ∈ ks, Ranked P tk rd k) →
    (∀ i x, (evsRun tk f σ s es).2[i]? = some x → Dk (c + i) = cOccs P x) →
    s.n + (cEvOccs f σ (crOf mF) Dk c es).length = (evsRun tk f σ s es).1.n ∧
      ∀ i x, (cEvOccs f σ (crOf mF) Dk c es)[i]? = some x → x.1.flags.more = true →
        tk x.1.j (x.1.outs.getD 2 default) = true → x.2 (x.1.outs.getD 2 default) = s.n + i
  | [], s, D, ks, vs, c, Dk, _, _, _, hks, hk, _, _ => by
    cases ks with
    | nil => rw [evsRun]; exact ⟨by simp [cEvOccs], fun i x h ↦ by simp [cEvOccs] at h⟩
    | cons k ks => exact hk.elim
  | e :: es, s, D, ks, vs, c, Dk, ht, hD, hmF, hks, hk, hR, hDk => by
    have hag1 : ∀ v ∈ D ++ evDefs (tk f) D e, mF v = (evStep tk f σ s e).1.m v := fun v hv ↦ by
      rw [← hmF, evsRun]; exact run_agree ht.2 (step_defsAs ht.1 hD) v hv
    rw [evsRun] at hmF hDk ⊢
    simp only [cEvOccs]
    cases e with
    | atom a =>
      have ih := evs_rank hTT es (evStep tk f σ s (.atom a)).1 _ ks vs c Dk ht.2 (step_defsAs ht.1 hD) hmF
        (by simp only [evStep]; rw [atomStep_ks]; exact hks) (by rw [calls_atom] at hk; exact hk) hR
        (fun i x h ↦ hDk i x (by simpa [evStep] using h))
      have hc : c + (calls [Ev.atom a]).length = c := rfl
      rw [hc]
      by_cases hkk : ∃ msgs tok outs imm fl, a = .keccak msgs tok outs imm fl
      · obtain ⟨msgs, tok, outs, imm, fl, rfl⟩ := hkk
        have hn : (evStep tk f σ s (.atom (.keccak msgs tok outs imm fl))).1.n = s.n + 1 := rfl
        refine ⟨by simp only [cEvOcc, List.length_append, List.length_singleton]; omega, fun i x h hm htk ↦ ?_⟩
        cases i with
        | zero =>
          simp only [cEvOcc, List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          simp only at hm htk ⊢
          have hc' : fl.more = true ∧ tk f (outs.getD 2 default) = true := ⟨hm, htk⟩
          have hv : outs.getD 2 default ∈ D ++ evDefs (tk f) D (.atom (.keccak msgs tok outs imm fl)) :=
            List.mem_append_right _ (by simp only [evDefs, hc', and_self, ↓reduceIte, List.mem_singleton])
          rw [crOf, hag1 _ hv]
          simp only [evStep, atomStep, hc', and_self, ↓reduceIte, setV_self, Option.getD_some, Nat.add_zero]
        | succ i =>
          simp only [cEvOcc, List.singleton_append, List.getElem?_cons_succ] at h
          rw [ih.2 i x h hm htk, hn]
          omega
      · have hnk : ∀ msgs tok outs imm fl, a ≠ .keccak msgs tok outs imm fl := fun msgs tok outs imm fl e ↦
          hkk ⟨msgs, tok, outs, imm, fl, e⟩
        have hn : (evStep tk f σ s (.atom a)).1.n = s.n := atomStep_n_nk hnk
        rw [cEvOcc_atom hnk, List.nil_append]
        exact ⟨by rw [← hn]; exact ih.1, fun i x h hm htk ↦ by rw [ih.2 i x h hm htk, hn]⟩
    | inK c' =>
      have ih := evs_rank hTT es (evStep tk f σ s (.inK c')).1 _ ks vs c Dk ht.2 (step_defsAs ht.1 hD) hmF hks
        (by rw [calls_inK] at hk; exact hk) hR (fun i x h ↦ hDk i x (by simpa [evStep] using h))
      simp only [cEvOcc, List.nil_append, evStep] at ih ⊢
      exact ih
    | call g args rets =>
      rw [calls_call] at hk
      cases ks with
      | nil => exact hk.elim
      | cons k ks =>
        obtain ⟨-, hc, hk'⟩ := hk
        have hkv : k.Valid P rd (args.map σ) (rets.map σ) := hc
        rw [flowKids_cons] at hks
        set o := k.flow P tk (args.map (crOf s.m)) s.n s.H with ho
        have e1 : (evStep tk f σ s (.call g args rets)) =
            (⟨setVs s.m rets o.rc, o.n, o.H, s.ok ∧ o.ok, Tree.flowKids P tk ks⟩, [o.t]) := by
          simp only [evStep, hks, ho]
        rw [e1] at hmF hDk hag1 ⊢
        have ih := evs_rank hTT es _ _ ks vs (c + 1) Dk ht.2
          (by have := step_defsAs (σ := σ) ht.1 hD; rwa [e1] at this) hmF rfl hk'
          (fun k' h ↦ hR k' (List.mem_cons_of_mem _ h))
          (fun i x h ↦ by rw [show c + 1 + i = c + (i + 1) by omega]; exact hDk (i + 1) x (by simpa using h))
        have hrk := hR k List.mem_cons_self _ _ hkv (args.map (crOf s.m)) s.n s.H (by simp)
        rw [← ho] at hrk
        have hD0 : Dk c = cOccs P o.t := hDk 0 o.t (by simp)
        simp only [cEvOcc, calls_call, calls_nil, List.length_cons, List.length_nil, Nat.zero_add, hD0] at ih ⊢
        refine ⟨by rw [List.length_append, ← ih.1, ← hrk.1]; omega, fun i x h hm htk ↦ ?_⟩
        rcases Nat.lt_or_ge i (cOccs P o.t).length with hi | hi
        · rw [List.getElem?_append_left hi] at h
          exact hrk.2 i x h hm htk
        · rw [List.getElem?_append_right hi] at h
          rw [ih.2 _ x h hm htk, ← hrk.1]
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
        have e1 : evStep tk f σ s (.skip g args) = (⟨s.m, o.n, o.H, s.ok ∧ o.ok, Tree.flowKids P tk ks⟩, [o.t]) := by
          simp only [evStep, hks, ho]
        rw [e1] at hmF hDk hag1 ⊢
        have ih := evs_rank hTT es _ _ ks vs (c + 1) Dk ht.2
          (by have := step_defsAs (σ := σ) ht.1 hD; rwa [e1] at this) hmF rfl hk'
          (fun k' h ↦ hR k' (List.mem_cons_of_mem _ h))
          (fun i x h ↦ by rw [show c + 1 + i = c + (i + 1) by omega]; exact hDk (i + 1) x (by simpa using h))
        simp only [cEvOcc, calls_skip, calls_nil, List.length_cons, List.length_nil, Nat.zero_add, List.nil_append,
          hon] at ih ⊢
        exact ih

/-- **On a valid tree the pass counts its occurrences and creates by rank.** -/
theorem rank_flow (hTT : TokTyped P tk tr) : ∀ t : Tree, Ranked P tk rd t := by
  refine Tree.rec_mem (fun f σ bufs kids ih => ?_) (fun f σ => fun _ _ hv ↦ hv.elim)
  intro args rets hv pc n H hpc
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
  rw [ho]
  simp only
  set r := evsRun tk f σ ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩ es with hr
  have h := evs_rank (rd := rd) (mF := r.1.m) hTT es ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩ _ kids vs 0
    (fun i ↦ (cKidsOccs P (r.2 ++ r.1.ks.map fun k => (k [] r.1.n r.1.H).t)).getD i []) ht hD0 rfl rfl hk ih
    (fun i x h ↦ by
      rw [Nat.zero_add]
      exact cKidsOccs_getD (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h))
  have he : (Memory.Tree.node f σ [] []).events P = es := events_node hf hw
  simp only [cOccs, he]
  exact h

end Rank

/-! ## The re-tokened tree's occurrences hold their tokens -/

variable (P) in
/-- **The guest's `KECCAK`s create and continue token values**: on every path, a `KECCAK`'s `more` output and a
linked one's token value are token values. -/
def KeccakKinds (tk : FnId → V → Bool) : Prop :=
  ∀ fn ∈ P, ∀ σ es vs, walk σ fn.body = .ret es vs → ∀ msgs tok outs imm fl,
    Ev.atom (.keccak msgs tok outs imm fl) ∈ es →
      (fl.more = true → tk fn.id (outs.getD 2 default) = true) ∧ (fl.linked = true → tk fn.id tok = true)

variable (P) in
/-- **The continuation of the `j`-th occurrence** of a tree with creators: a linked one's token value's
creator. -/
noncomputable def contOf (c : CTree) (j : ℕ) : Option ℕ :=
  ((cOccs P c)[j]?).bind fun x ↦ if x.1.flags.linked then some (x.2 x.1.tok) else none

/-- The kinds of a `KECCAK` atom on an instance's path. -/
theorem kinds_of_mem {tk : FnId → V → Bool} (hKK : KeccakKinds P tk) {f : FnId} {σ : Val} {bufs : List ℕ}
    {kids : List Tree} {msgs : List V} {tok : V} {outs : List V} {imm : ℕ} {fl : KeccakFlags}
    (h : Ev.atom (.keccak msgs tok outs imm fl) ∈ (Memory.Tree.node f σ bufs kids).events P) :
    (fl.more = true → tk f (outs.getD 2 default) = true) ∧ (fl.linked = true → tk f tok = true) := by
  unfold Tree.events at h
  simp only [Tree.name, Tree.val] at h
  cases hf : P.find? f with
  | none => rw [hf] at h; cases h
  | some fn =>
    rw [hf] at h
    dsimp only at h
    cases hw : walk σ fn.body with
    | ret es vs =>
      rw [hw] at h
      have := hKK fn (List.mem_of_find?_eq_some hf) σ es vs hw msgs tok outs imm fl h
      rwa [Program.id_of_find? hf] at this
    | fall _ => rw [hw] at h; cases h
    | stuck => rw [hw] at h; cases h

/-- **The re-tokened tree's occurrences hold their tokens** (`OccTok`): on a typed program whose `KECCAK`s
create and continue token values, the `j`-th occurrence of a valid tree re-tokened by `W` creates `W j`, a linked
one continues `W` of its token value's creator (`contOf`). -/
theorem occTok_retok {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool} (hTT : TokTyped coreProgram tk tr)
    (hKK : KeccakKinds coreProgram tk) {rd : Reader} {t : Tree} (hv : t.Valid coreProgram rd [] []) (W : ℕ → E) :
    OccTok W (contOf coreProgram (t.retokOut coreProgram tk).t)
      (B2C.treeOccs (0, (t.retok coreProgram tk W).block B2C.fs coreProgram.loop) (t.retok coreProgram tk W)) := by
  intro j o ho
  set c := (t.retokOut coreProgram tk).t with hc
  have hR := (rank_flow (rd := rd) hTT t [] [] hv [] 0 (fun _ ↦ none) rfl).2
  have hs := treeOccs_strip (W := W) hTT c (0, (t.retok coreProgram tk W).block B2C.fs coreProgram.loop)
  have hs' := congrArg (·[j]?) hs
  simp only [List.getElem?_map] at hs'
  change (B2C.treeOccs (0, (t.retok coreProgram tk W).block B2C.fs coreProgram.loop) (c.toTree tk W))[j]? = some o
    at ho
  rw [ho] at hs'
  obtain ⟨x, hx, hxo⟩ : ∃ x, (cOccs coreProgram c)[j]? = some x ∧
      occStrip (occOf tk W x) = occStrip o := by
    cases h : (cOccs coreProgram c)[j]? with
    | none => rw [h] at hs'; cases hs'
    | some x => rw [h] at hs'; exact ⟨x, rfl, (Option.some.inj hs').symm⟩
  have hσ : o.σ = tokVal tk W x.1.j x.1.σ x.2 := (congrArg B2C.KOcc.σ hxo).symm
  have hfl : o.flags = x.1.flags := (congrArg B2C.KOcc.flags hxo).symm
  have hj : o.j = x.1.j := (congrArg B2C.KOcc.j hxo).symm
  have htok : o.tok = x.1.tok := (congrArg B2C.KOcc.tok hxo).symm
  have houts : o.outs = x.1.outs := (congrArg B2C.KOcc.outs hxo).symm
  -- the atom's kinds
  obtain ⟨I, -, bufs, kids, hIt, -, hmem⟩ := B2C.mem_treeOccs (hdr := (0, 0)) (List.mem_of_getElem? ho)
  rw [hIt] at hmem
  have hk := kinds_of_mem hKK hmem
  have hcx : contOf coreProgram c j = if x.1.flags.linked then some (x.2 x.1.tok) else none := by
    simp only [contOf, hx, Option.bind_some]
  refine ⟨fun hm ↦ ?_, fun hl ↦ ?_, fun hl ↦ ?_⟩
  · have htk : tk x.1.j (x.1.outs.getD 2 default) = true := by rw [← hj, ← houts]; exact hk.1 hm
    have hm' : x.1.flags.more = true := by rw [← hfl]; exact hm
    rw [hσ, houts, tokVal_of_true htk, hR j x hx hm' htk, Nat.zero_add]
  · refine ⟨x.2 x.1.tok, by rw [hcx, ← hfl, hl]; rfl, ?_⟩
    have htk : tk o.j o.tok = true := hk.2 hl
    rw [hσ, ← hj, tokVal_of_true htk, htok]
  · rw [hcx, ← hfl, hl]; rfl

end

end LeanVM.Guest.EndExec
