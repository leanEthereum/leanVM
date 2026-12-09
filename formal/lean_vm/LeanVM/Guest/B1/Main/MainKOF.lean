/-
  LeanVM.Guest.B1.Main.MainKOF

  `main`'s tree decorated on its token-access cells with its fills (`KOF`): every node's free `KECCAK`s follow at once
  their hints, and the decoration's fills are given entries, stream by stream, from its callees'.
-/

module

public import LeanVM.Guest.B1.Main.MainKO
public import LeanVM.Guest.B1.Common.KSpecOnR
public import LeanVM.Guest.CoreMode.Fam.RefFills
public import LeanVM.Guest.CoreMode.Fam.RefKSpecFree
public import LeanVM.Guest.B1.Main.MainHonestBudgetBR
import LeanVM.Guest.CoreIds
import LeanVM.Guest.B1.Main.MainNoWit
import LeanVM.Guest.B2C.B2
import LeanVM.Guest.Budget.BoundedE
import LeanVM.Guest.Exact.FreeMain

/-!
# `main`'s fills

`Tree.everyD_of_kSpec`: a valid tree decorated by `Tree.KSpec` meets at every decorated node what each of its nodes
meets. So a valid tree of functions without free `KECCAK`s (`every_notFree`, on the functions `main` reaches but its
signature loops, `nfReach`) is `NoFree` at every decorated node: its decoration's fills are its pops
(`fills_eq_pops`) and `KO` gives `KOF` (`kof_of_ko`).

`FillsTo rd L t d`: every node's free `KECCAK`s follow at once their hints and the fills are `L`, stream by stream.
`KOF rd L t`: `KO` whose decorations meet `FillsTo rd L t`. `MainPredsR.withKOF p L2 L3`: `withKO`, the signature
loops `KOF` with `L2`, `L3` instead. `main_kof`: a valid node of `main`, placed at `(0, block)`, whose callees' trees
satisfy `withKOF` is `KOF` with `mainOwnPops` at the signature loops' `L2`, `L3`. `main_honest_budgetBREKF`: `main`'s
completeness on the honest run, its callees' trees satisfying `withExact.withKOF`.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.EndExec

public section

variable {P : Core.Program} {tk : FnId → V → Bool} {H : K → KeccakState} {rd : Reader}
  {Q : FnId → Val → Prop} {Q' : FnId → Val → (V → KeccakState) → List (List E) → Prop}

mutual
/-- **A valid decorated tree meets at every decorated node what each of its nodes meets.** -/
theorem Tree.everyD_of_kSpec (hQ : ∀ f σ sp fe, Q f σ → Q' f σ sp fe) :
    ∀ (t : Tree) (d : KDec) {args rets : List E} {ins outs : ℕ → KeccakState}, t.Valid P rd args rets →
      t.Every Q → t.KSpec P tk H d ins outs → t.EveryD Q' d
  | .node f σ b kids, .node sp fe ds, _, _, _, _, hv, he, hk => by
    obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hv
    obtain ⟨-, fn', es', vs', hf', hw', -, -, -, -, hks⟩ := hk
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    rw [hw] at hw'
    cases hw'
    rw [Tree.every_node] at he
    exact ⟨hQ _ _ _ _ he.1, Tree.everyDKids_of_kSpec hQ (calls es) kids ds hkv he.2 hks⟩
  | .phantom .., _, _, _, _, _, hv, _, _ => hv.elim

/-- `Tree.everyD_of_kSpec` of the callees. -/
theorem Tree.everyDKids_of_kSpec (hQ : ∀ f σ sp fe, Q f σ → Q' f σ sp fe) {σ : Val} {sp : V → KeccakState} :
    ∀ (cs : List Call) (ks : List Tree) (ds : List KDec), Tree.KidsValid P rd σ cs ks → Tree.EveryKids Q ks →
      Tree.KSpecKids P tk H sp cs ks ds → Tree.EveryDKids Q' ks ds
  | [], [], [], _, _, _ => trivial
  | c :: cs, k :: ks, d :: ds, ⟨_, hc, hv⟩, ⟨he, hes⟩, ⟨hk, hks⟩ => by
    refine ⟨?_, Tree.everyDKids_of_kSpec hQ cs ks ds hv hes hks⟩
    by_cases ht : c.taken = true
    · rw [ite_eq_left ht] at hc
      exact Tree.everyD_of_kSpec hQ k d hc he (hk ht)
    · rw [ite_eq_right ht] at hc
      obtain ⟨⟨g, σ', rfl⟩, -⟩ := hc
      trivial
  | [], _ :: _, _, hv, _, _ => hv.elim
  | _ :: _, [], _, hv, _, _ => hv.elim
  | [], [], _ :: _, _, _, hk => hk.elim
  | _ :: _, _ :: _, [], _, _, hk => hk.elim
end

/-- A node of no free `KECCAK` meets `FreeAdj`. -/
theorem freeAdj_of_noFree {f : FnId} {σ : Val} {sp : V → KeccakState} {fe : List (List E)}
    (h : NoFree P f σ sp fe) : FreeAdj P f σ fe := by
  intro A a B hes ha
  have hm : a ∈ freeAtoms ((Tree.node f σ [] []).events P) := by
    rw [hes, freeAtoms_append', freeAtoms_cons]
    simp [freeAtoms, ha]
  rw [show freeAtoms ((Tree.node f σ [] []).events P) = [] from h] at hm
  simp at hm

/-- A node's events read neither its buffers nor its callees. -/
theorem events_node_eq (f : FnId) (σ : Val) (bufs : List ℕ) (kids : List Tree) :
    (Tree.node f σ bufs kids).events P = (Tree.node f σ [] []).events P := rfl

theorem fills_phantom {f : FnId} {σ : Val} (d : KDec) : (Tree.phantom f σ).fills P rd d = [] := by
  rw [Tree.fills, Tree.marksE]; rfl

end

end LeanVM.Guest.Memory

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1 (coverIn subIn InL inMask inMask_sound coverIn_sound reachIdx LowDef DisjL Within
  CompleteAtDTBR Returns everyAll_exact)

@[expose] public section

/-- **The decoration's fills are `L`**, stream by stream, each node's free `KECCAK`s following at once their hints. -/
def FillsTo (rd : Reader) (L : List Pop) (t : Tree) (d : KDec) : Prop :=
  t.EveryD (fun f σ _ fe => FreeAdj coreProgram f σ fe) d ∧ SameStreams (t.fills coreProgram rd d) L

/-- **`KO`, the decorations filling `L`.** -/
def KOF (rd : Reader) (L : List Pop) (t : Tree) : Prop :=
  t.KSpecOnR coreProgram guestTk (accOwn guestTk t) (FillsTo rd L t) ∧ t.TokCover coreProgram guestTk

/-- `main_loop2`'s segment of the honest pushes: the raw leanXMSS signatures' hints. -/
noncomputable def xRawSeg (s : NodeStatement) (w : NodeWitness) : List Pop :=
  (w.xmssSignatures.zip (xPlan s w).directSlots).flatMap
    (fun (c, slot) ↦ ("raw_index", [Hints.count slot]) :: Hints.xmssHints c.1.1.fields c.1.2 c.2.fields)

/-- `main_loop3`'s segment of the honest pushes: the raw leanSPHINCS signatures' hints. -/
noncomputable def sRawSeg (s : NodeStatement) (w : NodeWitness) : List Pop :=
  (w.sphincsSignatures.zip (sPlan s w).directSlots).flatMap
    (fun (c, slot) ↦ ("sp_raw_index", [Hints.count slot]) :: Hints.sphincsHints c.1.1.fields c.1.2 c.2.fields)

theorem xRawSeg_nil {fs : FnId → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
    (h : (hm fs fp iv s w).nrx = 0) : xRawSeg s w = [] := by
  rw [xRawSeg, List.eq_nil_of_length_eq_zero (show w.xmssSignatures.length = 0 from h), List.zip_nil_left,
    List.flatMap_nil]

theorem sRawSeg_nil {fs : FnId → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
    (h : (hm fs fp iv s w).nrs = 0) : sRawSeg s w = [] := by
  rw [sRawSeg, List.eq_nil_of_length_eq_zero (show w.sphincsSignatures.length = 0 from h), List.zip_nil_left,
    List.flatMap_nil]

/-- **`p`'s predicates, each tree also `KO`**, the signature loops' `KOF` with `L2`, `L3`. -/
def MainPredsR.withKOF (p : MainPredsR) (L2 L3 : List Pop) : MainPredsR :=
  ⟨fun rd t => p.Px rd t ∧ KO t, fun rd t => p.Ps rd t ∧ KO t, fun rd t => p.P0 rd t ∧ KO t,
    fun rd t => p.P1 rd t ∧ KO t, fun rd t => p.P2 rd t ∧ KOF rd L2 t, fun rd t => p.P3 rd t ∧ KOF rd L3 t,
    fun rd t => p.Pd rd t ∧ KO t, fun rd t => p.P5 rd t ∧ KO t, fun rd t => p.Pa rd t ∧ KO t,
    fun rd t => p.Pst rd t ∧ KO t⟩

theorem KOF.ko {rd : Reader} {L : List Pop} {t : Tree} (h : KOF rd L t) : KO t := ⟨h.1.toOn, h.2⟩

theorem kof_phantom (rd : Reader) (f : FnId) (σ : Val) : KOF rd [] (.phantom f σ) :=
  ⟨Tree.KSpecOn.phantom.toR fun _ d _ => ⟨trivial, by rw [fills_phantom]; exact SameStreams.refl _⟩,
    (ko_phantom f σ).2⟩

/-- **A valid `KO` tree of functions without free `KECCAK`s is `KOF` with its pops.** -/
theorem kof_of_ko {t : Tree} {rd rd' : Reader} {args rets : List E} {L : List Pop} (hk : KO t)
    (hv : t.Valid coreProgram rd' args rets) (he : t.Every fun f _ => f ∉ freeFns)
    (hp : SameStreams (t.pops coreProgram rd) L) : KOF rd L t :=
  ⟨hk.1.toR fun _ d hd => by
    have hD : t.EveryD (NoFree coreProgram) d :=
      Tree.everyD_of_kSpec (fun f σ _ _ hf => freeAtoms_nil hf σ) t d hv he
        (hd (fun _ => zeroState) (fun _ => zeroState))
    exact ⟨hD.mono fun _ _ _ _ h => freeAdj_of_noFree h, by rw [fills_eq_pops t d hv hD]; exact hp⟩, hk.2⟩

/-! ## The functions `main` reaches but its signature loops -/

/-- `main`'s callees but its signature loops. -/
noncomputable def nfStart : List ℕ :=
  [idx% «exponent_tables», idx% «claim_list_digest», idx% «main_loop0», idx% «main_loop1», idx% «da_verify»,
    idx% «main_loop4», idx% «aggregate_claims», idx% «statement_digest»]

/-- The functions `nfStart` reaches, those included. -/
noncomputable def nfReach : List ℕ := reachIdx 24 nfStart (Count.idxMask nfStart) nfStart

/-- **No function of `L` has a free `KECCAK`, each lists only callees of `L`.** -/
noncomputable def noFreeIn (L : List ℕ) : Bool :=
  L.all fun i => !freeFns.contains (i + 1) && (Data.calleesJ i).all (inMask (Count.idxMask L))

theorem nf_cover : coverIn nfReach = true := by decide +kernel

theorem nf_sub : subIn nfReach nfReach = true := by decide +kernel

theorem nf_noFree : noFreeIn nfReach = true := by decide +kernel

theorem nf_start : subIn nfStart nfReach = true := by decide +kernel

/-- **The functions of a set within a covered one passing `noFreeIn` are call-closed, none in `freeFns`.** -/
theorem coreProgram_noFreeIn {L M : List ℕ} (hM : coverIn M = true) (hLM : subIn L M = true)
    (hL : noFreeIn L = true) (rd : Reader) : coreProgram.EveryIn rd (fun g _ => g ∉ freeFns) (InL L) := by
  rintro g ⟨i, hi, hlt, rfl⟩ fn hf
  rw [← coreProgram_getElem_id hlt, coreProgram_find_getElem hlt, Option.some.injEq] at hf
  subst hf
  have h := List.all_eq_true.mp hL i hi
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨hne, hcal⟩ := h
  have hne' : i + 1 ∉ freeFns := fun hm => by rw [List.contains_iff_mem.mpr hm] at hne; cases hne
  refine ⟨fun g hg => ?_, fun _ _ _ _ _ => hne'⟩
  have hc := (coverIn_sound hM ((inMask_sound (List.all_eq_true.mp hLM i hi)).1)).2 g
    (by rw [List.getElem?_eq_getElem hlt, Option.get!_some]; exact hg)
  obtain ⟨hk, hkl⟩ := inMask_sound (hcal _ hc.2)
  exact ⟨g - 1, hk, hkl, by omega⟩

/-- **A valid tree of a function `main` reaches but its signature loops has no free `KECCAK`.** -/
theorem every_notFree {t : Tree} {rd : Reader} {args rets : List E} (hv : t.Valid coreProgram rd args rets)
    (hn : InL nfReach t.name) : t.Every fun f _ => f ∉ freeFns :=
  every_of_everyIn (coreProgram_noFreeIn nf_cover nf_sub nf_noFree rd) t hv hn

theorem nf_inL {i : ℕ} (hi : i ∈ nfStart) : InL nfReach (i + 1) := by
  obtain ⟨h1, h2⟩ := inMask_sound (List.all_eq_true.mp nf_start i hi)
  exact ⟨i, h1, h2, rfl⟩

/-! ## `main`'s callees' fills -/

/-- **A call's fills**: its valid tree satisfying `T`, when entered, is `KOF` with `p`; `p` is `[]` when skipped. -/
def FillOk (rd : Reader) (σ : Val) (c : Call) (T : Tree → Prop) (p : List Pop) : Prop :=
  (c.taken = true → ∀ t : Tree, t.name = c.f → t.Valid coreProgram rd (c.args.map σ) (c.rets.map σ) → T t →
    KOF rd p t) ∧ (c.taken = false → p = [])

/-- **Each call's fills** (`FillOk`). -/
def FillsOf (rd : Reader) (σ : Val) : List Call → List (Tree → Prop) → List (List Pop) → Prop
  | c :: cs, T :: Ts, p :: pss => FillOk rd σ c T p ∧ FillsOf rd σ cs Ts pss
  | [], [], [] => True
  | _, _, _ => False

variable {rd : Reader} {σ : Val}

theorem FillsOf.append : ∀ {cs Ts pss cs' Ts' pss'}, FillsOf rd σ cs Ts pss → FillsOf rd σ cs' Ts' pss' →
    FillsOf rd σ (cs ++ cs') (Ts ++ Ts') (pss ++ pss')
  | [], [], [], _, _, _, _, h => h
  | _ :: _, _ :: _, _ :: _, _, _, _, ⟨h, hs⟩, h' => ⟨h, hs.append h'⟩
  | [], _ :: _, _, _, _, _, h, _ | [], [], _ :: _, _, _, _, h, _ | _ :: _, [], _, _, _, _, h, _
  | _ :: _, _ :: _, [], _, _, _, h, _ => h.elim

/-- **The callees are `KOF` with their fills.** -/
theorem kidsKOF_of_fillsOf : ∀ {cs : List Call} {Ts : List (Tree → Prop)} {pss : List (List Pop)} {ks : List Tree},
    Tree.KidsValid coreProgram rd σ cs ks → KidsT cs Ts ks → FillsOf rd σ cs Ts pss →
    List.Forall₂ (fun k p => KOF rd p k) ks pss
  | [], [], [], [], _, _, _ => .nil
  | c :: cs, T :: Ts, p :: pss, k :: ks, ⟨hn, hc, hv⟩, hT, ⟨⟨h1, h2⟩, ho⟩ => by
      refine .cons ?_ (kidsKOF_of_fillsOf hv hT.2 ho)
      by_cases ht : c.taken = true
      · rw [ite_eq_left ht] at hc
        exact h1 ht k hn hc (hT.1 ht)
      · rw [ite_eq_right ht] at hc
        obtain ⟨⟨f, σ', rfl⟩, -⟩ := hc
        rw [h2 (by simpa using ht)]
        exact kof_phantom rd f σ'
  | [], _, _, _ :: _, h, _, _ | _ :: _, _, _, [], h, _, _ => h.elim
  | [], _ :: _, _, [], _, _, h | [], [], _ :: _, [], _, _, h | _ :: _, [], _, _ :: _, _, _, h
  | _ :: _, _ :: _, [], _ :: _, _, _, h => h.elim

/-- A call of a function without free `KECCAK`s whose trees are `KO` fills as it pops. -/
theorem fillOk_of_popOk {c : Call} {T : Tree → Prop} {p : List Pop} (h : PopOk rd σ c T p)
    (hk : ∀ t : Tree, t.name = c.f → t.Valid coreProgram rd (c.args.map σ) (c.rets.map σ) → T t → KO t)
    (hn : InL nfReach c.f) : FillOk rd σ c T p :=
  ⟨fun ht t hn' hv hT =>
    kof_of_ko (hk t hn' hv hT) hv (every_notFree hv (by rw [hn']; exact hn)) (h.1 ht t hn' hv hT), h.2⟩

/-- A loop entered when its count is not zero, its trees `KOF` with `L`, `L` empty when the count is. -/
theorem fillOk_loopF {c : Call} {n : ℕ} {T : Tree → Prop} {L : List Pop} (hc : c.taken = decide (n ≠ 0))
    (hL : n = 0 → L = []) (h : ∀ t : Tree, T t → KOF rd L t) : FillOk rd σ c T L :=
  ⟨fun _ t _ _ hT => h t hT, fun ht => hL (by rw [hc, decide_eq_false_iff_not, not_not] at ht; exact ht)⟩

/-- **`main`'s calls fill their entries**, at a valuation with `main`'s honest values: the signature loops `L2`, `L3`,
the others their pops. -/
theorem main_fillsOf {m : MainIn} (hb : MainBounds (2 ^ 23) m) (hv : MVals rd σ m) (p : MainPreds) (q : MainPops)
    {L2 L3 : List Pop} (h2 : m.nrx = 0 → L2 = []) (h3 : m.nrs = 0 → L3 = []) :
    FillsOf rd σ (mCalls σ m) ((fun _ => True) :: mTsR m ((p.withPops q).withExact.withKOF L2 L3) rd)
      (mainKidPops m [] (q.px rd) (q.ps rd) (if m.nxd = 0 then [] else q.p0 rd) (if m.nsd = 0 then [] else q.p1 rd)
        L2 L3 (q.pd rd) (if m.nc = 0 then [] else q.p5 rd) (q.pa rd) []) := by
  have := hb.xd
  have := hb.sd
  have := hb.rx
  have := hb.rs
  have := hb.nc
  have e0 := taken_eq (a := m.nxd) (by omega) hv.g61
  have e1 := taken_eq (a := m.nsd) (by omega) hv.g64
  have e2 := taken_eq (a := m.nrx) (by omega) hv.g377
  have e3 := taken_eq (a := m.nrs) (by omega) hv.g380
  have e5 := taken_eq (a := m.nc) (by omega) hv.g434
  unfold mCalls mTsR mainKidPops
  refine ⟨fillOk_of_popOk (popOk_noWit exponent_tables_noWit) (fun _ hn hv' _ => ko_static hv' (Or.inl hn))
    (nf_inL (i := idx% «exponent_tables») (by simp [nfStart])), ?_⟩
  refine FillsOf.append (FillsOf.append (FillsOf.append (FillsOf.append ?_ ?_) ?_) ?_) ?_
  · exact ⟨fillOk_of_popOk (popOk_true rfl fun _ h => h.1.1.2) (fun _ _ _ h => h.2)
        (nf_inL (i := idx% «claim_list_digest») (by simp [nfStart])),
      fillOk_of_popOk (popOk_true rfl fun _ h => h.1.1.2) (fun _ _ _ h => h.2)
        (nf_inL (i := idx% «claim_list_digest») (by simp [nfStart])),
      fillOk_of_popOk (popOk_loop e0 fun _ h => h.1.1) (fun _ _ _ h => h.2)
        (nf_inL (i := idx% «main_loop0») (by simp [nfStart])),
      fillOk_of_popOk (popOk_loop e1 fun _ h => h.1.1) (fun _ _ _ h => h.2)
        (nf_inL (i := idx% «main_loop1») (by simp [nfStart])),
      fillOk_loopF e2 h2 fun _ h => h.2, fillOk_loopF e3 h3 fun _ h => h.2, trivial⟩
  · split
    · exact ⟨fillOk_of_popOk (popOk_true rfl fun _ h => h.1.1.2) (fun _ _ _ h => h.2)
        (nf_inL (i := idx% «da_verify») (by simp [nfStart])), trivial⟩
    · trivial
  · exact ⟨fillOk_of_popOk (popOk_loopS e5 fun _ h => h.1.1.2) (fun _ _ _ h => h.2)
      (nf_inL (i := idx% «main_loop4») (by simp [nfStart])), trivial⟩
  · split
    · trivial
    · exact ⟨fillOk_of_popOk (popOk_true rfl fun _ h => h.1.1.2) (fun _ _ _ h => h.2)
        (nf_inL (i := idx% «aggregate_claims») (by simp [nfStart])), trivial⟩
  · exact ⟨fillOk_of_popOk (popOk_noWit statement_digest_noWit) (fun _ _ _ h => h.2)
      (nf_inL (i := idx% «statement_digest») (by simp [nfStart])), trivial⟩

/-! ## `main`'s node -/

theorem forall₂_kspecOnR {ks : List Tree} {pss : List (List Pop)} (h : List.Forall₂ (fun k p => KOF rd p k) ks pss) :
    List.Forall₂ (fun k o => k.KSpecOnR coreProgram guestTk o.1 o.2) ks
      (List.zipWith (fun k p => (accOwn guestTk k, FillsTo rd p k)) ks pss) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h.1 ih

theorem zipWith_fst {ks : List Tree} {pss : List (List Pop)} (h : List.Forall₂ (fun k p => KOF rd p k) ks pss) :
    (List.zipWith (fun k p => (accOwn guestTk k, FillsTo rd p k)) ks pss).map Prod.fst = ks.map (accOwn guestTk) := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.zipWith_cons_cons, List.map_cons, ih]

/-- **The callees' decorations meeting their fills**: their nodes' free `KECCAK`s follow their hints, and their fills
are their entries. -/
theorem fillsTo_kids : ∀ {ks : List Tree} {pss : List (List Pop)}, List.Forall₂ (fun k p => KOF rd p k) ks pss →
    ∀ {ds : List KDec},
      List.Forall₂ (fun o d => o.2 d) (List.zipWith (fun k p => (accOwn guestTk k, FillsTo rd p k)) ks pss) ds →
      Tree.EveryDKids (fun f σ _ fe => FreeAdj coreProgram f σ fe) ks ds ∧
        List.Forall₂ SameStreams (Tree.fillsKids coreProgram rd ks ds) pss
  | [], [], .nil, [], _ => ⟨trivial, .nil⟩
  | [], [], .nil, _ :: _, h => nomatch h
  | _ :: _, _ :: _, .cons _ _, [], h => nomatch h
  | _ :: _, _ :: _, .cons _ hk, _ :: _, .cons h hs => by
    obtain ⟨h1, h2⟩ := fillsTo_kids hk hs
    exact ⟨⟨h.1, h1⟩, .cons h.2 h2⟩

/-- **`main`'s tree is `KOF`**, placed at `(0, block)` within the first `2^64 - 1` words, its callees' trees
satisfying `withKOF`: its fills are `mainOwnPops` with the signature loops' `L2`, `L3`. -/
theorem main_kof {fs : FnId → ℕ} {cert : FnId → V → ℕ} {m : MainIn} (hb : MainBounds (2 ^ 23) m) {bufs : List ℕ}
    {ks : List Tree} (hval : (Memory.Tree.node fn_idx% «main» σ bufs ks).Valid coreProgram rd [] [])
    (hbo : (Memory.Tree.node fn_idx% «main» σ bufs ks).BufsOk coreProgram)
    (hp : (Memory.Tree.node fn_idx% «main» σ bufs ks).Placed coreProgram fs cert
      (0, (Memory.Tree.node fn_idx% «main» σ bufs ks).block fs coreProgram.loop))
    (hbd : (Memory.Tree.node fn_idx% «main» σ bufs ks).block fs coreProgram.loop +
      (Memory.Tree.node fn_idx% «main» σ bufs ks).total fs ≤ 2 ^ 64 - 1)
    (hv : MVals rd σ m) (p : MainPreds) (q : MainPops) {L2 L3 : List Pop} (h2 : m.nrx = 0 → L2 = [])
    (h3 : m.nrs = 0 → L3 = [])
    (hT : KidsT (mCalls σ m) ((fun _ => True) :: mTsR m ((p.withPops q).withExact.withKOF L2 L3) rd) ks)
    (hc : calls (mEvs σ) = mCalls σ m) :
    KOF rd (mainOwnPops m [] (q.px rd) (q.ps rd) (if m.nxd = 0 then [] else q.p0 rd)
      (if m.nsd = 0 then [] else q.p1 rd) L2 L3 (q.pd rd) (if m.nc = 0 then [] else q.p5 rd) (q.pa rd) [])
      (Memory.Tree.node fn_idx% «main» σ bufs ks) := by
  have hval' := hval
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hval'
  rw [find_main] at hf
  cases hf
  rw [walk_main σ] at hw
  cases hw
  rw [hc] at hkv
  have hK := kidsKOF_of_fillsOf hkv hT (main_fillsOf hb hv p q h2 h3)
  have hko : ∀ k ∈ ks, KO k := fun k hk => by
    obtain ⟨_, _, h⟩ := LeanVM.Guest.Memory.forall₂_mem_left hK hk
    exact h.ko
  have hbd' : (0, (Memory.Tree.node fn_idx% «main» σ bufs ks).block fs coreProgram.loop).2 +
      (Memory.Tree.node fn_idx% «main» σ bufs ks).total fs ≤
        2 ^ 64 - 1 + (Memory.Tree.node fn_idx% «main» σ bufs ks).block fs coreProgram.loop := by
    simp only; generalize (2 : ℕ) ^ 64 - 1 = B at hbd ⊢; omega
  have hpb : (0, (Memory.Tree.node fn_idx% «main» σ bufs ks).block fs coreProgram.loop).1 +
      (Memory.Tree.node fn_idx% «main» σ bufs ks).block fs coreProgram.loop ≤
        (0, (Memory.Tree.node fn_idx% «main» σ bufs ks).block fs coreProgram.loop).2 := by simp
  have hn : ∀ e ∈ (Memory.Tree.node fn_idx% «main» σ bufs ks).events coreProgram,
      NoTokLoad (guestTk fn_idx% «main») e := fun e _ => by
    cases e with
    | atom a => cases a <;> simp [NoTokLoad, main_noTok]
    | _ => simp [NoTokLoad]
  have hown := kids_tokOwn hval hbo hp hpb hbd' fun k hk' => (hko k hk').2
  have hdis := accs_kids_pairwise hp hbo hpb hbd' fun k hk' => (hown k hk').1
  have hacc := accs_noLoad hval hn
  have he : (Memory.Tree.node fn_idx% «main» σ bufs ks).events coreProgram = mEvs σ :=
    Memory.events_node find_main (walk_main σ)
  have hnf0 := freeAtoms_nil main_not_free σ
  have hnf : freeAtoms ((Memory.Tree.node fn_idx% «main» σ bufs ks).events coreProgram) = [] := by
    rw [events_node_eq]; exact hnf0
  refine ⟨?_, (main_ko hval hbo hp hbd hv hko).2⟩
  refine (Tree.KSpecOnR.node hval main_noTok (main_knode main_keep_kinds hv.pair)
    (List.zipWith (fun k p => (accOwn guestTk k, FillsTo rd p k)) ks _) (forall₂_kspecOnR hK)
    (by rw [zipWith_fst hK]; exact hdis) (own := accOwn guestTk (Memory.Tree.node fn_idx% «main» σ bufs ks))
    fun o ho A hA => ?_).mono (fun _ h => h) fun d ⟨ds, hd, hds⟩ => ?_
  · have ho' : o.1 ∈ ks.map (accOwn guestTk) := by
      rw [← zipWith_fst hK]; exact List.mem_map_of_mem ho
    obtain ⟨k, hk', hko'⟩ := List.mem_map.mp ho'
    rw [← hko'] at hA
    obtain ⟨b, hA⟩ := hA
    exact ⟨b, by rw [hacc]; exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨k, hk', rfl⟩, hA⟩⟩
  · subst hd
    obtain ⟨hE, hS⟩ := fillsTo_kids hK hds
    refine ⟨⟨freeAdj_of_noFree (P := coreProgram) (sp := fun _ => zeroState) hnf0, hE⟩, ?_⟩
    have hs : ∀ k c, (calls ((Memory.Tree.node fn_idx% «main» σ bufs ks).events coreProgram))[k]? = some c →
        c.taken = false → (Tree.fillsKids coreProgram rd ks ds).getD k [] = [] := fun k c hc' ht => by
      rw [he, hc] at hc'
      obtain ⟨-, hget⟩ := LeanVM.Guest.B2C.kidsValid_get hkv
      obtain ⟨kid, hk, -, -⟩ := hget k c hc'
      obtain ⟨g, σg, rfl⟩ := kidsValid_skip hkv hc' hk ht
      exact fillsKids_phantom ks ds k hk
    rw [fills_node_noFree hnf hs, he, splice_mEvs]
    exact (spliceS_sameStreams _ hS).trans (SameStreams.of_eq (main_spliceS hb.nd hb.nc hv _ _ _ _ _ _ _ _ _ _ _))

/-! ## Threading `KOF` through `main`'s route -/

theorem mTsR_dropKOF (m : MainIn) (p : MainPredsR) (L2 L3 : List Pop) (rd : Reader) :
    List.Forall₂ (fun T T' => ∀ t, T t → T' t) (mTsR m (p.withKOF L2 L3) rd) (mTsR m p rd) := by
  unfold mTsR
  refine forall₂_append (forall₂_append (forall₂_append (forall₂_append ?_ ?_) ?_) ?_) ?_
  · exact .cons (fun _ h => h.1) (.cons (fun _ h => h.1) (.cons (fun _ h => h.1) (.cons (fun _ h => h.1)
      (.cons (fun _ h => h.1) (.cons (fun _ h => h.1) .nil)))))
  · split
    · exact .cons (fun _ h => h.1) .nil
    · exact .nil
  · exact .cons (fun _ h => h.1) .nil
  · split
    · exact .nil
    · exact .cons (fun _ h => h.1) .nil
  · exact .cons (fun _ h => h.1) .nil

theorem kidsT_dropKOF {cs : List Call} {m : MainIn} {p : MainPredsR} {L2 L3 : List Pop} {ks : List Tree}
    (h : KidsT cs ((fun _ => True) :: mTsR m (p.withKOF L2 L3) rd) ks) : KidsT cs ((fun _ => True) :: mTsR m p rd) ks :=
  kidsT_imp h (.cons (fun _ h => h) (mTsR_dropKOF m p L2 L3 rd))

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
  {bytecode : List K}

/-- **`main`'s callees on the honest run within their bounds, every node exact, every tree `KO`, the signature loops'
`KOF`**: route R's and `statement_digest`'s given so, `main_loop0`, `main_loop1` `KO` for free. -/
theorem mainGoalsTBR_honestEKF {SB SK : FnId → ℕ} {Pvs : ℕ → Tree → Prop} {Bv : ℕ → ℕ} {q : MainPops}
    {L2 L3 : List Pop} (hbl : bytecode.length = 2 ^ 23) (hr : NodeRelation bytecode iv s w) (hl : GuestLimits s w)
    (hS : MainStatics fs SB SK) (hPS : MainPopsS fs fp iv s w q)
    (hR : MainGoalsRR fs cert fp iv s w SK ((mainPredsHP fs SB SK Bv Pvs iv s w q).withExact.withKOF L2 L3)
      (mainBsH fs SB SK Bv s w))
    (hst : CompleteAtDTBR fs cert 20 fn_idx% «statement_digest» (hLmain fs fp iv s w)
      [(digestHalves (hm fs fp iv s w).iv).1, (digestHalves (hm fs fp iv s w).iv).2,
        (digestHalves (hm fs fp iv s w).xd).1, (digestHalves (hm fs fp iv s w).xd).2,
        (digestHalves (hm fs fp iv s w).sd).1, (digestHalves (hm fs fp iv s w).sd).2,
        (digestHalves (hm fs fp iv s w).dap).1, (digestHalves (hm fs fp iv s w).dap).2,
        (hm fs fp iv s w).a417] (Returns (digestCells (hm fs fp iv s w).sdg))
      ((mainPredsHP fs SB SK Bv Pvs iv s w q).withExact.withKOF L2 L3).Pst (SB fn_idx% «statement_digest»)) :
    MainGoalsTBR fs cert fp iv s w SB SK ((mainPredsHP fs SB SK Bv Pvs iv s w q).withExact.withKOF L2 L3)
      (mainBsH fs SB SK Bv s w) := by
  have hg : MainStaticGoalsB fs cert fp iv s w SB SK := mainStaticGoalsB_of hbl hr hl hS.main
  exact ⟨hR.clx, hR.cls,
    fun hn => ((((hg.l1 hn).toR.withPopsN fun rd hl hL t rets htn hv _ => hPS.l1 hn rd hl hL t rets htn hv).andEvery
      (everyAll_exact main_loop0_exactFree).everyOn).andValid fun _ _ _ htn hv => ko_static hv (Or.inr (Or.inl htn))
      ).mono le_rfl fun _ _ h => ⟨⟨h.1.1.2, h.1.2⟩, h.2⟩,
    fun hn => ((((hg.l2 hn).toR.withPopsN fun rd hl hL t rets htn hv _ => hPS.l2 hn rd hl hL t rets htn hv).andEvery
      (everyAll_exact main_loop1_exactFree).everyOn).andValid fun _ _ _ htn hv => ko_static hv (Or.inr (Or.inr htn))
      ).mono le_rfl fun _ _ h => ⟨⟨h.1.1.2, h.1.2⟩, h.2⟩,
    hR.l3, hR.l4, hR.dv, hR.l5, hR.ag, hst⟩

/-- **`main`'s completeness on the honest run within its words, every node exact, every callee `KO`, the signature
loops `KOF`.** -/
theorem main_honest_budgetBREKF {SB SK : FnId → ℕ} {Pvs : ℕ → Tree → Prop} {Bv : ℕ → ℕ} {q : MainPops}
    {L2 L3 : List Pop} (hbl : bytecode.length = 2 ^ 23) (hr : NodeRelation bytecode iv s w) (hl : GuestLimits s w)
    (hS : MainStatics fs SB SK) (hPS : MainPopsS fs fp iv s w q)
    (hR : MainGoalsRR fs cert fp iv s w SK ((mainPredsHP fs SB SK Bv Pvs iv s w q).withExact.withKOF L2 L3)
      (mainBsH fs SB SK Bv s w))
    (hst : CompleteAtDTBR fs cert 20 fn_idx% «statement_digest» (hLmain fs fp iv s w)
      [(digestHalves (hm fs fp iv s w).iv).1, (digestHalves (hm fs fp iv s w).iv).2,
        (digestHalves (hm fs fp iv s w).xd).1, (digestHalves (hm fs fp iv s w).xd).2,
        (digestHalves (hm fs fp iv s w).sd).1, (digestHalves (hm fs fp iv s w).sd).2,
        (digestHalves (hm fs fp iv s w).dap).1, (digestHalves (hm fs fp iv s w).dap).2,
        (hm fs fp iv s w).a417] (Returns (digestCells (hm fs fp iv s w).sdg))
      ((mainPredsHP fs SB SK Bv Pvs iv s w q).withExact.withKOF L2 L3).Pst (SB fn_idx% «statement_digest»)) :
    ∃ (n : ℕ) (L : B1.Main.Layout), n ≤ Bmain fs SB SK Bv fp iv s w ∧
      Within L fp n ∧ (∀ q ∈ L, fp + fs fn_idx% «main» ≤ q.1) ∧ DisjL L ∧
      (∀ q ∈ hLmain fs fp iv s w, q ∈ L) ∧
      ∀ rd, LowDef 23 rd → B1.Main.MemL rd L →
        LoadHolds rd 1 0 (digestHalves (statementDigest iv s)).1 →
        LoadHolds rd gen 0 (digestHalves (statementDigest iv s)).2 →
        RelAtInT coreProgram fs cert rd (fun i => i < 2) (fun _ => False) fp n fn_idx% «main» [] []
          (fun t => ∃ σ bufs ks, t = .node fn_idx% «main» σ bufs ks ∧ MVals rd σ (hm fs fp iv s w) ∧
            KidsT (mCalls σ (hm fs fp iv s w))
              ((fun _ => True) ::
                mTsR (hm fs fp iv s w) ((mainPredsHP fs SB SK Bv Pvs iv s w q).withExact.withKOF L2 L3) rd) ks ∧
            calls (mEvs σ) = mCalls σ (hm fs fp iv s w) ∧ bufs = mSizes (hData iv s w)) :=
  main_honest_relAtInTBR hbl hr hl (mainGoalsTBR_honestEKF hbl hr hl hS hPS hR hst)

end
end LeanVM.Guest.B1.Main
