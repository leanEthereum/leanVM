/-
  LeanVM.Guest.B1.Pcs.ObsNode

  A function with callees placed by its honest valuation: a tree of its node, its callees' trees
  in call order, popping its entries and its callees', exact at every node.
-/

module

public import LeanVM.Guest.B1.Pcs.Obs
public import LeanVM.Guest.B1.Digest.BrFlat
public import LeanVM.Guest.B1.Digest.PlacedPops
public import LeanVM.Guest.B1.Digest.KidsEvery
public import LeanVM.Guest.B1.Main.RelAtInP
public import LeanVM.Guest.Budget.FlatShape
public import LeanVM.Guest.Exact.Kids
import LeanVM.Guest.Memory.GuestWf

/-!
# A node placed by its honest valuation

`node_complete` is `Digest.completeAt_selDTBRR` for a valuation that holds of any call relation
(the callees' relations come from their placed trees), with the tree's pops and exactness: a
function whose walk at the valuation is that of a flat list `pre`, each entered callee complete
placed by a tree satisfying its predicate, popping its entries and exact, is complete placed by a
tree of its node with its callees' predicates in call order (`Budget.FlatShape`), popping its own
entries spliced with its callees' and exact at every node.

The valuation comes from `sem_obs` at a call relation that gives each callee's returns as a
function `H` of its arguments (`fun f as rs ↦ rs = H f as`), so the forward condition says what the
callees return:

* `rets_of_ok`: on a satisfied walk, each entered call holds of the call relation;
* `callsMatch_of`: the frames match the callees (`CallsMatch`) from the frames' conditions,
  callees and arguments in order, each entered callee returning `H` of its arguments;
* `flatCalls_noDisp`, `dispOk_noDisp`: a flat list without a dispatch;
* **`node_complete`**.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.Budget
open LeanVM.Guest.B1.Main (Layout MemL RegionL spliceS)

@[expose] public section

/-! ## Calls -/

/-- On a satisfied walk, each entered call holds of the call relation. -/
theorem rets_of_ok {C : CallRel} {rd : Reader} {σ : Val} {es : List Ev}
    (h : ∀ e ∈ es, e.Ok C rd σ) :
    ∀ c ∈ calls es, c.taken = true → C c.f (c.args.map σ) (c.rets.map σ) := by
  intro c hc ht
  obtain ⟨e, he, hce⟩ := List.mem_filterMap.mp hc
  cases e with
  | call f args rets =>
    simp only [Ev.call?, Option.some.injEq] at hce
    subst hce
    exact (h _ he).2 f args rets rfl
  | skip f args =>
    simp only [Ev.call?, Option.some.injEq] at hce
    subst hce
    exact absurd ht (by simp)
  | _ => simp [Ev.call?] at hce

/-- No dispatch. -/
def noDispB : Stmt → Bool
  | .dispatch .. => false
  | _ => true

theorem callSF_noDisp {σ : Val} : ∀ {s : Stmt}, noDispB s = true →
    Stmt.callSF σ s = Main.Stmt.callS s
  | .dispatch .., h => by simp [noDispB] at h
  | .atom _, _ | .ite .., _ | .match_ .., _ | .call .., _ | .callIf .., _ | .ret _, _ => rfl

/-- The frames of a flat list without a dispatch. -/
theorem flatCalls_noDisp {σ : Val} {pre : List Stmt} (h : pre.all noDispB = true) :
    flatCalls pre σ = (pre.filterMap Main.Stmt.callS).map (Main.mkCall σ) := by
  rw [flatCalls, List.filterMap_congr fun s hs ↦ callSF_noDisp (List.all_eq_true.mp h s hs)]

theorem dispOk_noDisp {σ : Val} {pre : List Stmt} (h : pre.all noDispB = true) :
    ∀ s ∈ pre, DispOk σ s := by
  intro s hs
  have := List.all_eq_true.mp h s hs
  cases s <;> first | exact True.intro | simp [noDispB] at this

/-- Whether a frame is entered: always, or at a nonzero condition. -/
noncomputable def takenOf (σ : Val) : Option V → Bool
  | none => true
  | some c => decide (σ c ≠ 0)

theorem mkCall_eq (σ : Val) (s : Option V × FnId × List V × List V) :
    Main.mkCall σ s = ⟨s.2.1, s.2.2.1, s.2.2.2, takenOf σ s.1⟩ := by
  obtain ⟨c, f, a, r⟩ := s
  cases c <;> rfl

/-- **The frames match the callees**: their callees, whether they are entered and their arguments,
in order, each entered callee returning `H` of its arguments, which the call relation says of the
frames' returns. -/
theorem callsMatch_of {σ : Val} {H : FnId → List E → List E} :
    ∀ (cl : List (Option V × FnId × List V × List V)) (kids : List Kid)
      (outs : List (List E × Layout)), OutsOk kids outs →
      (∀ c ∈ cl.map (Main.mkCall σ), c.taken = true → c.rets.map σ = H c.f (c.args.map σ)) →
      List.Forall₂ (fun (s : Option V × FnId × List V) (k : Kid) ↦ s.2.1 = k.f ∧
        takenOf σ s.1 = k.taken ∧ (k.taken = true → s.2.2.map σ = k.args ∧
          ∀ rs L, k.Out rs L → rs = H k.f k.args)) (cl.map fun c ↦ (c.1, c.2.1, c.2.2.1)) kids →
      CallsMatch σ (cl.map (Main.mkCall σ)) kids outs
  | [], [], [], _, _, _ => trivial
  | s :: cl, k :: kids, o :: outs, ho, hC, h => by
    rw [List.map_cons, List.forall₂_cons] at h
    obtain ⟨⟨hf, ht, ha⟩, hs⟩ := h
    have hc := hC (Main.mkCall σ s) List.mem_cons_self
    rw [List.map_cons, mkCall_eq] at hC ⊢
    rw [mkCall_eq] at hc
    refine ⟨hf, ht, fun hk ↦ ?_, callsMatch_of cl kids outs ho.2
      (fun c hc ↦ hC c (List.mem_cons_of_mem _ hc)) hs⟩
    obtain ⟨hargs, hout⟩ := ha hk
    refine ⟨hargs, ?_⟩
    have h1 : s.2.2.2.map σ = H s.2.1 (s.2.2.1.map σ) := hc (ht.trans hk)
    have h2 : s.2.2.1.map σ = k.args := hargs
    rw [h2, hf] at h1
    exact h1.trans (hout _ _ (ho.1 hk)).symm
  | [], _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | [], [], _ :: _, ho, _, _ => ho.elim
  | _ :: _, _ :: _, [], ho, _, _ => ho.elim

/-- A flat list without a dispatch, then a `ret`, walks every statement. -/
theorem walk_of_split {σ : Val} {body pre : List Stmt} {vs : List V} (hb : body = pre ⧺ [.ret vs])
    (hst : pre.all Core.Stmt.flat = true) (hnd : pre.all noDispB = true) :
    walk σ body = .ret (pre.flatMap (flEvs σ)) vs := by
  rw [hb]
  exact B1.walk_flat σ vs pre hst (dispOk_noDisp hnd)

/-- Frames that match entered callees are entered. -/
theorem callsMatch_taken {σ : Val} : ∀ {cs : List Call} {ks : List Kid}
    {outs : List (List E × Layout)}, CallsMatch σ cs ks outs → (∀ k ∈ ks, k.taken = true) →
    ∀ c ∈ cs, c.taken = true
  | c :: _, k :: _, _ :: _, ⟨_, ht, _, h⟩, hk => fun c' hc' ↦ by
    rcases List.mem_cons.mp hc' with rfl | h'
    · exact ht.trans (hk k List.mem_cons_self)
    · exact callsMatch_taken h (fun k' hk' ↦ hk k' (List.mem_cons_of_mem _ hk')) c' h'
  | [], _, _, _, _ => fun _ hc ↦ absurd hc List.not_mem_nil
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], h, _ => h.elim

/-- Entered frames with as many lists of entries. -/
theorem kidsPopsOk_taken : ∀ {cs : List Call} {pss : List (List Pop)}, cs.length = pss.length →
    (∀ c ∈ cs, c.taken = true) → KidsPopsOk cs pss
  | [], [], _, _ => trivial
  | c :: _, _ :: _, hl, ht => ⟨fun h ↦ absurd (ht c List.mem_cons_self) (by simp [h]),
      kidsPopsOk_taken (by simpa using hl) fun c' hc' ↦ ht c' (List.mem_cons_of_mem _ hc')⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- **The frames that match entered callees pop their callees' entries.** -/
theorem kidsPopsOk_of_match {σ : Val} {cs : List Call} {ks : List Kid}
    {outs : List (List E × Layout)} {pss : List (List Pop)} (h : CallsMatch σ cs ks outs)
    (hk : ∀ k ∈ ks, k.taken = true) (hl : ks.length = pss.length) : KidsPopsOk cs pss :=
  kidsPopsOk_taken ((B1.callsMatch_length h).trans hl) (callsMatch_taken h hk)

/-! ## Callees' predicates -/

theorem kidsT_mapImp {α : Type} {F G : α → Tree → Prop} (h : ∀ a t, F a t → G a t) :
    ∀ {cs : List Call} {l : List α} {ks : List Tree}, KidsT cs (l.map F) ks →
      KidsT cs (l.map G) ks
  | _ :: _, _ :: _, _ :: _, ⟨hT, hTs⟩ => ⟨fun ht ↦ h _ _ (hT ht), kidsT_mapImp h hTs⟩
  | [], _, _, _ => trivial
  | _ :: _, [], _, _ => trivial
  | _ :: _, _ :: _, [], _ => trivial

/-- Pops that agree with none stream by stream are none. -/
theorem sameStreams_nil {a : List Pop} (h : SameStreams a []) : a = [] := by
  cases a with
  | nil => rfl
  | cons p l =>
    have := h p.1
    simp at this

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- A callee's lemma that pops nothing, as a callee's predicate of `node_complete`. -/
theorem CompleteAtDTBR.ofPopsExactNil {κ : ℕ} {f : FnId} {Lin : Layout} {args : List E}
    {Out : List E → Layout → Prop} {B : ℕ}
    (h : CompleteAtDTBR fs cert κ f Lin args Out (PopsExact []) B) :
    CompleteAtDTBR fs cert κ f Lin args Out (fun rd t ↦ (True ∧ t.pops coreProgram rd = []) ∧
      t.Every (ExactAt coreProgram rd)) B :=
  h.mono le_rfl fun _ _ h ↦ ⟨⟨trivial, sameStreams_nil h.1⟩, h.2⟩

/-- A node's lemma as one that pops its entries and is exact. -/
theorem CompleteAtDTBR.toPopsExact {κ : ℕ} {f : FnId} {Lin : Layout} {args : List E}
    {Out : List E → Layout → Prop} {B : ℕ} {X : Tree → Prop} {ps : List Pop}
    (h : CompleteAtDTBR fs cert κ f Lin args Out (fun rd t ↦ (X t ∧ t.pops coreProgram rd = ps) ∧
      t.Every (ExactAt coreProgram rd)) B) :
    CompleteAtDTBR fs cert κ f Lin args Out (PopsExact ps) B :=
  h.mono le_rfl fun _ _ h ↦ ⟨by rw [h.1.2]; exact SameStreams.refl _, h.2⟩

/-! ## The node -/

/-- **A node placed by its honest valuation.** The function's computed hints pass `pinsAll`. Its
walk at the valuation is that of the flat list `pre`, with no `frameAddr`; its own `HeapBuf`s hold
`own`; each entered callee is complete placed by a tree satisfying its predicate `s.2`, popping
`s.1` and exact (`specs`, in call order). On each memory holding the callees' outputs, the
function's buffers and the caller's words, some valuation holds of the body at some call relation,
allocates the buffers, matches the callees, loads the caller's words and the buffers, and its
skeleton splices the callees' entries to `ps`. Then the function is complete placed by a tree of
its node, its callees' trees satisfying their predicates in call order, popping `ps`, exact at
every node, within its frame, its buffers and its callees' words. -/
theorem node_complete {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false)
    (hpin : Stmt.blockPinOk isComputed pinsAll [] fn.body = true) (κ : ℕ) (Lin : Layout)
    (args rets : List E) {pre : List Stmt} {vs : List V} (hst : pre.all Core.Stmt.flat = true)
    (hnd : pre.all Digest.flatND = true) (haddrs : pre.filterMap Main.Stmt.addrS = [])
    (sizes : List ℕ) (own : ℕ → List (List E))
    (hown : ∀ fp, List.Forall₂ (fun c s ↦ c.length ≤ s) (own fp) sizes) (kids : ℕ → List Kid)
    (specs : List (List Pop × (Tree → Prop))) (Bs : List ℕ) (KB : ℕ) (ps : List Pop)
    (hkc : ∀ fp, KidsDTBR fs cert κ (kids fp) (fun rd ↦ specs.map fun s t ↦
      (s.2 t ∧ t.pops coreProgram rd = s.1) ∧ t.Every (ExactAt coreProgram rd)) Bs)
    (hKB : ∀ fp, kidsBoundL fs (kids fp) Bs ≤ KB) (hkl : ∀ fp, (kids fp).length ≤ specs.length)
    (hkr : ∀ fp, ∀ k ∈ kids fp, k.taken = true → ∀ i, RegionL k.Lin i →
      RegionL Lin i ∨ RegionL (bufL (fp + fs f) sizes (own fp)) i)
    (hkm : ∀ fp rd, MemL rd (bufL (fp + fs f) sizes (own fp)) → MemL rd Lin → ∀ k ∈ kids fp,
      MemL rd k.Lin)
    (hσ : ∀ fp (outs : List (List E × Layout)), OutsOk (kids fp) outs → ∀ rd, LowDef κ rd →
      MemL rd (bufL (fp + fs f) sizes (own fp)) → MemL rd Lin →
      ∃ (C : CallRel) (σ : Val), fn.params.map σ = args ∧
        walk σ fn.body = .ret (pre.flatMap (flEvs σ)) vs ∧
        Stmt.HoldsList C rd σ fn.body False (fun r ↦ r = rets) ∧
        (pre.filterMap Main.Stmt.allocSz).map (fun x ↦ x.2.elim id fun s ↦ logG (σ s)) = sizes ∧
        ((pre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
          (bases (fp + fs f) sizes).map (fun b ↦ ofK (addressOfIndex b)) ∧
        CallsMatch σ (flatCalls pre σ) (kids fp) outs ∧
        (∀ q ∈ pre.flatMap (loadsEv σ), ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 =
            addressOfIndex i ∧
          (RegionL Lin i ∨ RegionL (bufL (fp + fs f) sizes (own fp)) i)) ∧
        KidsPopsOk (flatCalls pre σ) (specs.map (·.1)) ∧
        spliceS rd σ (pre.filterMap Digest.popSD) (specs.map (·.1)) = ps) :
    CompleteAtDTBR fs cert κ f Lin args (Returns rets)
      (fun rd t ↦ (FlatShape coreProgram f (specs.map (·.2)) t ∧ t.pops coreProgram rd = ps) ∧
        t.Every (ExactAt coreProgram rd)) (fs f + sizes.sum + KB) := by
  intro fp
  obtain ⟨N, L, outs, hNB, ho, hW, hD, -, hK⟩ := B1.kidsFromInT_of_kidsDTBR (fs := fs)
    (cert := cert) κ (kids fp) _ Bs (hkc fp) (fp + fs f + sizes.sum)
  refine ⟨fs f + sizes.sum + N, bufL (fp + fs f) sizes (own fp) ++ L, rets, [],
    by have := hKB fp; omega, ⟨rfl, rfl⟩, ?_,
    by simpa using B1.disj_append (B1.bufL_disj _ _ _ (hown fp)) hD
          (B1.bufL_within _ _ _ (hown fp)) hW le_rfl,
    fun rd hlow hL ↦ ?_⟩
  · simp only [List.nil_append, B1.within_append]
    exact ⟨(B1.bufL_within _ _ _ (hown fp)).mono (by omega) (by omega),
      hW.mono (by omega) (by omega)⟩
  simp only [List.nil_append] at hL
  obtain ⟨hLm, hLin⟩ := Main.memL_append.mp hL
  obtain ⟨hB, hLk⟩ := Main.memL_append.mp hLm
  obtain ⟨C, σ, hp, hw, hh, hsz, hbuf, hcm, hld, hpo, hsp⟩ := hσ fp outs ho rd hlow hB hLin
  obtain ⟨t, ht, ks, rfl, hkT⟩ := Digest.relAtInT_flatW (R := RegionL Lin) (D := RegionL []) hf hl
    hst haddrs (hown fp) hp hw hh hsz hbuf _
    (hK rd σ _ _ _ hcm hlow hLk (B1.memL_lins (hkm fp rd hB hLin))
      (B1.regionsOk_of fun k hk ht i hi ↦ Or.inl (hkr fp k hk ht i hi)))
    (fun q hq ↦ (hld q hq).imp fun _ h ↦ ⟨h.1, h.2.imp_right Or.inl⟩)
    (fun i hi ↦ by obtain ⟨q, hq, _⟩ := hi; simp at hq)
  have hv := ht.2.1
  have hcalls : calls (pre.flatMap (flEvs σ)) = flatCalls pre σ :=
    (B1.flat_parts σ pre hst).2.2.2.1
  have hkv : Tree.KidsValid coreProgram rd σ (flatCalls pre σ) ks := by
    obtain ⟨fn', hf', -, es, vs', hw', -, -, hk⟩ := hv
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    rw [hw, Out.ret.injEq] at hw'
    rw [← hw'.1, hcalls] at hk
    exact hk
  have hlen : (flatCalls pre σ).length ≤ specs.length :=
    (B1.callsMatch_length hcm).trans_le (hkl fp)
  refine ⟨_, ht, ⟨⟨σ, sizes, ks, rfl, fun fn' es' vs' hf' hw' ↦ ?_⟩, ?_⟩,
    Tree.every_node.mpr ⟨exactAt_of_pins hf hpin hv rd,
      Digest.everyKids_of_kidsT_and _ _ ks hkv hkT hlen⟩⟩
  · rw [hf, Option.some.injEq] at hf'
    subst hf'
    rw [hw, Out.ret.injEq] at hw'
    rw [← hw'.1, hcalls, List.length_map]
    exact ⟨hlen, kidsT_mapImp (fun _ _ h ↦ h.1.1) hkT⟩
  · have hkp : KidsT (flatCalls pre σ)
        ((specs.map (·.1)).map fun p t ↦ t.pops coreProgram rd = p) ks := by
      rw [List.map_map]
      exact kidsT_mapImp (G := fun s t ↦ t.pops coreProgram rd = s.1) (fun _ _ h ↦ h.1.2) hkT
    rw [Tree.pops_node hf hw, Digest.splice_flatND _ hnd, popsKids_of_kidsT hkv hkp hpo, hsp]

end
end LeanVM.Guest.B1.Pcs
