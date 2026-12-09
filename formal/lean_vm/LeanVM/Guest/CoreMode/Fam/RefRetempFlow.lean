/-
  LeanVM.Guest.CoreMode.Fam.RefRetempFlow

  The re-tokening pass does not see temporaries: on a tree with its temporaries re-chosen it counts, stores, reads,
  returns and continues as on the tree (`retemp_flow`), so the heap's agreement, its token cells and the
  continuations are kept (`retemp_retok`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefRank
public import LeanVM.Guest.Memory.RetokScope
public import LeanVM.Guest.Memory.RetokTmp
public import LeanVM.Guest.Memory.Twin

/-!
# The pass on re-chosen temporaries

The pass reads a valuation only at load pointers, which are no temporaries; the occurrences' continuations
(`contOf`) read only their flags, token values and creators (`occProj`). `OutSim`: two passes' outputs alike in all
that. `evs_sim`: two runs over the same events from alike states, valuations agreeing on the events' values, callee
passes alike, end alike. `retemp_flow`: a valid tree's pass and its re-chosen tree's are alike, their trees with
creators too (`CTree.SameT`: the same creators, the valuations agreeing off the temporaries). `retemp_retok`: the
re-chosen tree keeps `TokHeapOk`, the pass's heap and `contOf`. `twin_toTree_sameT`: two trees with creators alike to a
third, re-tokened, are twins.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Guest.Core

@[expose] public section

variable {P : Core.Program}

mutual
/-- **Two trees with creators alike**: the same shape and creators, each node's valuation agreeing off its function's
temporaries, each phantom's equal. -/
def CTree.SameT (P : Core.Program) : CTree → CTree → Prop
  | .node f σ ci b ks, .node f' σ' ci' b' ks' =>
    f' = f ∧ ci' = ci ∧ b' = b ∧ (∀ v, v ∉ P.temps f → σ' v = σ v) ∧ CTree.SameTKids P ks ks'
  | .phantom f σ ci, .phantom f' σ' ci' => f' = f ∧ σ' = σ ∧ ci' = ci
  | _, _ => False

/-- `CTree.SameT` of the callees, in order. -/
def CTree.SameTKids (P : Core.Program) : List CTree → List CTree → Prop
  | [], [] => True
  | k :: ks, k' :: ks' => k.SameT P k' ∧ CTree.SameTKids P ks ks'
  | _, _ => False
end

mutual
/-- A tree with creators is alike to itself. -/
theorem CTree.SameT.refl : ∀ c : CTree, c.SameT P c
  | .node f σ ci b ks => by
    rw [CTree.SameT]; exact ⟨rfl, rfl, rfl, fun _ _ => rfl, CTree.SameTKids.refl ks⟩
  | .phantom .. => by rw [CTree.SameT]; exact ⟨rfl, rfl, rfl⟩

/-- `CTree.SameT.refl` of the callees. -/
theorem CTree.SameTKids.refl : ∀ cs : List CTree, CTree.SameTKids P cs cs
  | [] => by rw [CTree.SameTKids]; trivial
  | c :: cs => by rw [CTree.SameTKids]; exact ⟨CTree.SameT.refl c, CTree.SameTKids.refl cs⟩
end

end

end LeanVM.Guest.Memory

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

variable {P : Core.Program} {tk : FnId → V → Bool}

/-- What `contOf` reads of an occurrence: its flags, its token value and its instance's creators. -/
def occProj (x : B2C.KOcc × (V → ℕ)) : KeccakFlags × V × (V → ℕ) := (x.1.flags, x.1.tok, x.2)

private theorem sameTKids_of_forall₂ : ∀ {cs cs' : List CTree}, List.Forall₂ (CTree.SameT P) cs cs' →
    CTree.SameTKids P cs cs'
  | [], [], .nil => by rw [CTree.SameTKids]; trivial
  | _ :: _, _ :: _, .cons h hs => by rw [CTree.SameTKids]; exact ⟨h, sameTKids_of_forall₂ hs⟩

variable (P) in
/-- Two trees with creators alike, and their occurrences as `contOf` reads them. -/
def CSim (c c' : CTree) : Prop := (cOccs P c').map occProj = (cOccs P c).map occProj ∧ c.SameT P c'

variable (P) in
/-- **Two passes' outputs alike**: counts, heaps, returned creators, agreement, trees with creators and their
occurrences as `contOf` reads them. -/
def OutSim (o o' : ROut) : Prop :=
  o'.n = o.n ∧ o'.H = o.H ∧ o'.rc = o.rc ∧ o'.ok = o.ok ∧ CSim P o.t o'.t

variable (P) in
/-- Two passes alike from any start. -/
def FlowSim (k k' : Flow) : Prop := ∀ pc n H, OutSim P (k pc n H) (k' pc n H)

variable (P) in
/-- Two pass states alike. -/
def StSim (s s' : RSt) : Prop :=
  s'.m = s.m ∧ s'.n = s.n ∧ s'.H = s.H ∧ s'.ok = s.ok ∧ List.Forall₂ (FlowSim P) s.ks s'.ks

theorem flowSim_refl (k : Flow) : FlowSim P k k := fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, CTree.SameT.refl _⟩

/-- Events' occurrences alike when the callees' are. -/
theorem cEvOccs_proj {f : FnId} {σ σ' : Val} {ci : V → ℕ} {Dk Dk' : ℕ → List (B2C.KOcc × (V → ℕ))}
    (hD : ∀ i, (Dk' i).map occProj = (Dk i).map occProj) : ∀ (c : ℕ) (es : List Ev),
    (cEvOccs f σ' ci Dk' c es).map occProj = (cEvOccs f σ ci Dk c es).map occProj
  | _, [] => rfl
  | c, e :: es => by
    rw [cEvOccs, cEvOccs, List.map_append, List.map_append, cEvOccs_proj hD _ es]
    congr 1
    cases e with
    | atom a => cases a <;> rfl
    | call => exact hD c
    | _ => rfl

theorem kidsOccs_proj : ∀ {L L' : List CTree}, List.Forall₂ (fun c c' => (cOccs P c').map occProj =
    (cOccs P c).map occProj) L L' →
    ∀ i, ((cKidsOccs P L').getD i []).map occProj = ((cKidsOccs P L).getD i []).map occProj
  | [], [], .nil, _ => rfl
  | _ :: _, _ :: _, .cons h hs, i => by
    cases i with
    | zero => simpa [cKidsOccs] using h
    | succ i => simpa [cKidsOccs] using kidsOccs_proj hs i

section Sim

variable {f : FnId} {σ σ' : Val}

theorem forall₂_app {α β : Type} {R : α → β → Prop} {a c : List α} {b d : List β} (h1 : List.Forall₂ R a b)
    (h2 : List.Forall₂ R c d) : List.Forall₂ R (a ++ c) (b ++ d) := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact .cons h ih

/-- **An event's step alike** from alike states, the valuations agreeing on its values. -/
theorem step_sim {s s' : RSt} (hs : StSim P s s') {e : Ev} (hu : ∀ v ∈ e.uses, σ' v = σ v) :
    StSim P (evStep tk f σ s e).1 (evStep tk f σ' s' e).1 ∧
      List.Forall₂ (CSim P) (evStep tk f σ s e).2
        (evStep tk f σ' s' e).2 := by
  obtain ⟨hm, hn, hH, hok, hk⟩ := hs
  obtain ⟨m, n, H, ok, ks⟩ := s
  obtain ⟨m', n', H', ok', ks'⟩ := s'
  simp only at hm hn hH hok hk
  subst hm hn hH hok
  cases e with
  | atom a =>
    refine ⟨?_, .nil⟩
    cases a with
    | load d p off =>
      have hp := hu p (by simp [Ev.uses, atomUses])
      simp only [evStep, atomStep, ldAddr, hp]
      split
      · split <;> exact ⟨rfl, rfl, rfl, rfl, hk⟩
      · exact ⟨rfl, rfl, rfl, rfl, hk⟩
    | keccak => exact ⟨rfl, rfl, rfl, rfl, hk⟩
    | copy d x =>
      simp only [evStep, atomStep]
      split <;> exact ⟨rfl, rfl, rfl, rfl, hk⟩
    | _ => exact ⟨rfl, rfl, rfl, rfl, hk⟩
  | inK _ => exact ⟨⟨rfl, rfl, rfl, rfl, hk⟩, .nil⟩
  | call g args rets =>
    cases hk with
    | nil => exact ⟨⟨rfl, rfl, rfl, rfl, .nil⟩, .nil⟩
    | cons hk1 hks =>
      obtain ⟨e1, e2, e3, e4, e5⟩ := hk1 (args.map (crOf m')) n' H'
      simp only [evStep]
      exact ⟨⟨by rw [e3], e1, e2, by rw [e4], hks⟩, .cons e5 .nil⟩
  | skip g args =>
    cases hk with
    | nil => exact ⟨⟨rfl, rfl, rfl, rfl, .nil⟩, .nil⟩
    | cons hk1 hks =>
      obtain ⟨e1, e2, e3, e4, e5⟩ := hk1 (args.map (crOf m')) n' H'
      simp only [evStep]
      exact ⟨⟨rfl, e1, e2, by rw [e4], hks⟩, .cons e5 .nil⟩

/-- **Runs alike** from alike states, the valuations agreeing on the events' values. -/
theorem evs_sim : ∀ (es : List Ev) {s s' : RSt}, StSim P s s' → EvAgree σ σ' es →
    StSim P (evsRun tk f σ s es).1 (evsRun tk f σ' s' es).1 ∧
      List.Forall₂ (CSim P) (evsRun tk f σ s es).2
        (evsRun tk f σ' s' es).2
  | [], _, _, hs, _ => by rw [evsRun, evsRun]; exact ⟨hs, .nil⟩
  | e :: es, s, s', hs, hu => by
    obtain ⟨h1, h2⟩ := step_sim (tk := tk) (f := f) hs (hu e List.mem_cons_self)
    obtain ⟨h3, h4⟩ := evs_sim es h1 fun e' he' => hu e' (List.mem_cons_of_mem _ he')
    rw [evsRun, evsRun]
    exact ⟨h3, forall₂_app h2 h4⟩

end Sim

theorem forall₂_map_flows {L L' : List Flow} (h : List.Forall₂ (FlowSim P) L L') (n : ℕ) (H : K → Option ℕ) :
    List.Forall₂ (CSim P) (L.map fun k => (k [] n H).t) (L'.map fun k => (k [] n H).t) := by
  induction h with
  | nil => exact .nil
  | cons hk _ ih => exact .cons (hk [] n H).2.2.2.2 ih

variable {fs : FnId → ℕ} {ν : ℕ → FnId → Val → V → E} {rd : Reader}

/-- The callees' passes alike, each entered one's by its own. -/
theorem kids_sim {σ : Val} : ∀ (ks : List Tree) (cs : List Call) (ps : List (ℕ × ℕ)), Tree.KidsValid P rd σ cs ks →
    ps.length = ks.length → (∀ k ∈ ks, ∀ (pos : ℕ × ℕ) {a r : List E}, k.Valid P rd a r →
      FlowSim P (k.flow P tk) ((k.retemp P fs ν pos).flow P tk)) →
    List.Forall₂ (FlowSim P) (Tree.flowKids P tk ks) (Tree.flowKids P tk (Tree.retempKids P fs ν ps ks))
  | [], _, _, _, _, _ => by rw [retempKids_nil, flowKids_nil]; exact .nil
  | k :: ks, c :: cs, p :: ps, ⟨_, hc, hks⟩, hl, ih => by
    rw [retempKids_cons, flowKids_cons, flowKids_cons]
    refine .cons ?_ (kids_sim ks cs ps hks (by simpa using hl) fun k' h => ih k' (List.mem_cons_of_mem _ h))
    by_cases ht : c.taken = true
    · rw [ite_eq_left ht] at hc; exact ih k List.mem_cons_self p hc
    · rw [ite_eq_right ht] at hc
      obtain ⟨⟨g, σk, rfl⟩, -⟩ := hc
      rw [retemp_phantom]; exact flowSim_refl _
  | _ :: _, [], _, h, _, _ => h.elim
  | _ :: _, _ :: _, [], _, hl, _ => by simp at hl

/-- **A valid tree's pass and its re-chosen tree's are alike.** -/
theorem retemp_flow (hF : P.Fresh) : ∀ (t : Tree) (pos : ℕ × ℕ) {args rets : List E}, t.Valid P rd args rets →
    FlowSim P (t.flow P tk) ((t.retemp P fs ν pos).flow P tk) := by
  refine Tree.rec_mem (fun f σ bufs kids ih => ?_) (fun f σ => fun _ _ _ hv => hv.elim)
  intro pos args rets hv pc n H
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hk⟩ := hv
  have hag := evAgree_retemp (ν := ν) hF hf (fp := pos.1) hw
  have hks := kids_sim (tk := tk) kids (calls es) (kidPos fs P.loop pos f bufs (kids.map (Tree.sz fs P.loop))) hk
    (by rw [length_kidPos, List.length_map]) ih
  have hw' : walk (retempVal P ν pos.1 f σ) fn.body = .ret es vs := by rw [walk_retemp hF hf]; exact hw
  have he1 : (Memory.Tree.node f σ bufs []).events P = es := events_node hf hw
  have he2 : (Memory.Tree.node f (retempVal P ν pos.1 f σ) bufs []).events P = es := events_node hf hw'
  have he3 : (Memory.Tree.node f σ [] []).events P = es := events_node hf hw
  have he4 : (Memory.Tree.node f (retempVal P ν pos.1 f σ) [] []).events P = es := events_node hf hw'
  rw [retemp_node, flow_node, flow_node]
  simp only [nodeFlow, he1, he2, retsOf_eq hf hw, retsOf_eq hf hw']
  set kf := Tree.flowKids P tk kids
  set kf' := Tree.flowKids P tk (Tree.retempKids P fs ν (kidPos fs P.loop pos f bufs (kids.map (Tree.sz fs P.loop)))
    kids)
  obtain ⟨⟨hm, hn, hH, hok, hk'⟩, hc⟩ := evs_sim (tk := tk) (f := f) (σ := σ) (σ' := retempVal P ν pos.1 f σ) es
    (s := ⟨paramCr P f pc, n, H, True, kf⟩) (s' := ⟨paramCr P f pc, n, H, True, kf'⟩) ⟨rfl, rfl, rfl, rfl, hks⟩ hag
  refine ⟨hn, hH, by rw [hm], hok, ?_, ?_⟩
  · simp only [cOccs, he3, he4]
    rw [hm]
    refine cEvOccs_proj (fun i => kidsOccs_proj ((forall₂_app hc ?_).imp fun _ _ h => h.1) i) 0 es
    rw [hn, hH]
    exact forall₂_map_flows hk' _ _
  · rw [CTree.SameT]
    refine ⟨rfl, by rw [hm], rfl, fun v hv => by simp only [retempVal, hv, ↓reduceIte],
      sameTKids_of_forall₂ ((forall₂_app hc ?_).imp fun _ _ h => h.2)⟩
    rw [hn, hH]
    exact forall₂_map_flows hk' _ _

/-- **The re-chosen tree keeps the heap's agreement, its token cells and the continuations.** -/
theorem retemp_retok (hF : P.Fresh) {t : Tree} {args rets : List E} (hv : t.Valid P rd args rets) (pos : ℕ × ℕ)
    (hok : t.TokHeapOk P tk) :
    (t.retemp P fs ν pos).TokHeapOk P tk ∧ ((t.retemp P fs ν pos).retokOut P tk).H = (t.retokOut P tk).H ∧
      contOf P ((t.retemp P fs ν pos).retokOut P tk).t = contOf P (t.retokOut P tk).t := by
  obtain ⟨_, hH, _, hok', hc, -⟩ := retemp_flow (tk := tk) (fs := fs) (ν := ν) hF t pos hv [] 0 (fun _ => none)
  have hc' : contOf P ((t.retemp P fs ν pos).retokOut P tk).t = contOf P (t.retokOut P tk).t := by
    funext j
    have h := congrArg (·[j]?) hc
    simp only [List.getElem?_map] at h
    unfold contOf
    change ((cOccs P ((t.retemp P fs ν pos).flow P tk [] 0 fun _ => none).t)[j]?).bind _ =
      ((cOccs P (t.flow P tk [] 0 fun _ => none).t)[j]?).bind _
    cases h1 : (cOccs P ((t.retemp P fs ν pos).flow P tk [] 0 fun _ => none).t)[j]? <;>
      cases h2 : (cOccs P (t.flow P tk [] 0 fun _ => none).t)[j]? <;> rw [h1, h2] at h <;>
      simp only [Option.map_some, Option.map_none, reduceCtorEq] at h
    simp only [Option.some.injEq, occProj, Prod.mk.injEq] at h
    simp only [Option.bind_some, h.1, h.2.1, h.2.2]
  refine ⟨⟨?_, fun A hA => ?_⟩, hH, hc'⟩
  · change ((t.retemp P fs ν pos).flow P tk [] 0 fun _ => none).ok
    rw [hok']; exact hok.1
  · rw [plainAddrs_retemp hF t pos hv] at hA
    change ((t.retemp P fs ν pos).flow P tk [] 0 fun _ => none).H A = none
    rw [hH]; exact hok.2 A hA

/-- **The pass over the re-chosen tree gives the tree's creators**, its tree with creators alike to the tree's. -/
theorem retokOut_sameT (hF : P.Fresh) {t : Tree} {args rets : List E} (hv : t.Valid P rd args rets) (pos : ℕ × ℕ) :
    (t.retokOut P tk).t.SameT P ((t.retemp P fs ν pos).retokOut P tk).t :=
  (retemp_flow (tk := tk) (fs := fs) (ν := ν) hF t pos hv [] 0 (fun _ => none)).2.2.2.2.2

/-- **The re-tokened tree, its temporaries re-read from the re-tokened reader, is valid on it**, on a typed program,
a free reader and a valid tree whose heap's token cells agree. -/
theorem valid_retok_retemp {tr : FnId → ℕ → Bool} (hF : P.Fresh) (hTT : TokTyped P tk tr) (hfree : rd.free = true)
    {t : Tree} (hv : t.Valid P rd [] []) (hok : t.TokHeapOk P tk) (W : ℕ → E) (pos : ℕ × ℕ) :
    ((t.retemp P fs (nuRead P (retokRd W (t.retokOut P tk).H rd)) pos).retok P tk W).Valid P
      (retokRd W (t.retokOut P tk).H rd) [] [] := by
  set rdN := retokRd W (t.retokOut P tk).H rd with hrdN
  obtain ⟨hok', hH, -⟩ := retemp_retok (fs := fs) (ν := nuRead P rdN) hF hv pos hok
  have hdef : ∀ A, (rd A).isSome → (rdN A).isSome := fun A h => by
    show (rdN.read A).isSome = true
    rw [hrdN]
    cases hA : (t.retokOut P tk).H A with
    | none => simpa [retokRd, hA] using h
    | some c => simp [retokRd, hA]
  have hvT := validT_retemp (fs := fs) hF hdef t pos hv
  have e : retokRd W ((t.retemp P fs (nuRead P rdN) pos).retokOut P tk).H rd = rdN := by rw [hH]
  have hvT' : (t.retemp P fs (nuRead P rdN) pos).ValidT P rd
      (retokRd W ((t.retemp P fs (nuRead P rdN) pos).retokOut P tk).H rd) [] [] := by rw [e]; exact hvT
  have := valid_retok (W := W) hTT hfree hvT' hok'
  rw [e] at this
  exact this

section ToTree

variable {S : Bool → FnId → Val → Val → Prop} {W1 W2 : ℕ → E} {Q : Bool → FnId → Val → (V → ℕ) → Prop}

mutual
/-- **Two trees with creators alike to a third, re-tokened, are twins**, related where the third's creators are:
`hQ` relates two valuations agreeing with the third's off the temporaries (equal to it at a phantom), re-tokened by
the third's creators. -/
theorem twin_toTree_sameT
    (hQ : ∀ b f σ σ1 σ2 ci, (∀ v, v ∉ P.temps f → σ1 v = σ v) → (∀ v, v ∉ P.temps f → σ2 v = σ v) →
      (b = false → σ1 = σ ∧ σ2 = σ) → Q b f σ ci → S b f (tokVal tk W1 f σ1 ci) (tokVal tk W2 f σ2 ci)) :
    ∀ c c1 c2 : CTree, c.SameT P c1 → c.SameT P c2 → c.Every Q → (c1.toTree tk W1).Twin S (c2.toTree tk W2)
  | .node _ _ _ _ ks, .node _ _ _ _ ks1, .node _ _ _ _ ks2, h1, h2, h => by
      rw [CTree.SameT] at h1 h2
      obtain ⟨rfl, rfl, rfl, ho1, hk1⟩ := h1
      obtain ⟨rfl, rfl, rfl, ho2, hk2⟩ := h2
      rw [CTree.Every] at h
      rw [toTree_node, toTree_node, twin_node]
      exact ⟨rfl, rfl, hQ true _ _ _ _ _ ho1 ho2 (fun h => by cases h) h.1,
        twinKids_toTree_sameT hQ ks ks1 ks2 hk1 hk2 h.2⟩
  | .phantom .., .phantom .., .phantom .., h1, h2, h => by
      rw [CTree.SameT] at h1 h2
      obtain ⟨rfl, rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl, rfl⟩ := h2
      rw [CTree.Every] at h
      rw [toTree_phantom, toTree_phantom, twin_phantom]
      exact ⟨rfl, hQ false _ _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => ⟨rfl, rfl⟩) h⟩
  | .node .., .phantom .., _, h1, _, _ => absurd h1 (by simp [CTree.SameT])
  | .phantom .., .node .., _, h1, _, _ => absurd h1 (by simp [CTree.SameT])
  | .node .., .node .., .phantom .., _, h2, _ => absurd h2 (by simp [CTree.SameT])
  | .phantom .., .phantom .., .node .., _, h2, _ => absurd h2 (by simp [CTree.SameT])

theorem twinKids_toTree_sameT
    (hQ : ∀ b f σ σ1 σ2 ci, (∀ v, v ∉ P.temps f → σ1 v = σ v) → (∀ v, v ∉ P.temps f → σ2 v = σ v) →
      (b = false → σ1 = σ ∧ σ2 = σ) → Q b f σ ci → S b f (tokVal tk W1 f σ1 ci) (tokVal tk W2 f σ2 ci)) :
    ∀ cs cs1 cs2 : List CTree, CTree.SameTKids P cs cs1 → CTree.SameTKids P cs cs2 → CTree.EveryKids Q cs →
      Tree.TwinKids S (cs1.map (CTree.toTree tk W1)) (cs2.map (CTree.toTree tk W2))
  | [], [], [], _, _, _ => by rw [List.map_nil, List.map_nil, Tree.TwinKids]; trivial
  | c :: cs, c1 :: cs1, c2 :: cs2, h1, h2, h => by
      rw [CTree.SameTKids] at h1 h2
      rw [CTree.EveryKids] at h
      rw [List.map_cons, List.map_cons, twinKids_cons]
      exact ⟨twin_toTree_sameT hQ c c1 c2 h1.1 h2.1 h.1, twinKids_toTree_sameT hQ cs cs1 cs2 h1.2 h2.2 h.2⟩
  | [], _ :: _, _, h1, _, _ => absurd h1 (by simp [CTree.SameTKids])
  | _ :: _, [], _, h1, _, _ => absurd h1 (by simp [CTree.SameTKids])
  | [], [], _ :: _, _, h2, _ => absurd h2 (by simp [CTree.SameTKids])
  | _ :: _, _ :: _, [], _, h2, _ => absurd h2 (by simp [CTree.SameTKids])
end

end ToTree

end

end LeanVM.Guest.EndExec
