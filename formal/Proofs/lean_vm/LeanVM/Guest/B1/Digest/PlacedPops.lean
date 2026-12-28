/-
  LeanVM.Guest.B1.Digest.PlacedPops

  Tools for placing the child lists' walks with their pops: leaves of atoms, branch-flat bodies whose
  callees satisfy predicates of the memory, and kernel checks of a linked map's claim loads and index
  hints.
-/

module

public import LeanVM.Guest.B1.Digest.BrFlat
public import LeanVM.Guest.B1.Digest.ClaimSpecs
public import LeanVM.Guest.B1.Main.RelAtInP
public import LeanVM.Guest.B1.Main.SpliceS
public import LeanVM.Guest.B1.Da.AtBase
public import LeanVM.Guest.Ref.Link
import LeanVM.Guest.B1.Digest.ValidPops
import LeanVM.Guest.Memory.GuestWf
import Mathlib.Tactic.Ring

/-!
# Placing a walk with its pops

* `relAtInP_leaf`: a leaf of atoms, placed, by a tree popping its atoms' entries;
* `completeAt_selDTBRR`: `completeAt_selDTBR` with callees by trees satisfying predicates of the
  memory (`KidsDTBR`);
* `popSD`, `splice_flatND`: a run of atoms, calls, dispatches and empty branches splices as its
  skeleton, a dispatch's callee where it sits;
* `loadsB`, `loadsB_sound`: a linked map's loads are its claims' coverage slots and cells or given
  bases; `idxSkelB`, `idxSkelB_spliceS`: a skeleton of index hints, each its claim's offset, then
  callees.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (flEvs DispOk flatCalls bufL LowDef CompleteAtDTBR KidsDTBR kidsBoundL Kid OutsOk
  CallsMatch Returns)
open LeanVM.Guest.B1.Main (Layout MemL RegionL spliceS)
open LeanVM.Guest.B1.Da (RunIn)

@[expose] public section

/-! ## Leaves of atoms -/

/-- **A leaf of atoms, placed, by a tree popping its atoms' entries.** -/
theorem relAtInP_leaf {rd : Reader} {fs : FnId → ℕ} {cert : FnId → V → ℕ} {f : FnId} {fn : Fn}
    {as : List Atom} {vs : List V} (hf : coreProgram.find? f = some fn)
    (hb : fn.body = as.map Stmt.atom ⧺ [.ret vs]) (hl : coreProgram.loop f = false)
    (hna : as.all (fun a => !atomAllocB a) = true) {σ : Val} {args rets : List E} {fp : ℕ}
    {R D : ℕ → Prop} (hp : fn.params.map σ = args) (hh : ∀ a ∈ as, a.Holds rd σ) (hr : vs.map σ = rets)
    (haddr : ∀ q ∈ as.filterMap atomAddr?, σ q.1 = ofK (addressOfIndex (fp + cert f q.2)))
    (hload : ∀ q ∈ as.filterMap atomLoad?, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 =
        addressOfIndex i ∧ (R i ∨ RunIn cert fp f as i))
    (hD : ∀ i, D i → RunIn cert fp f as i) {ps : List Pop} (hps : as.flatMap (Atom.pops rd σ) = ps) :
    RelAtInP coreProgram fs cert rd R D fp (fs f) f args rets ps := by
  have hw := walk_atoms σ as vs
  rw [← hb] at hw
  have hown : ∀ i, RunIn cert fp f as i →
      ownData cert fp (fp + fs f) f (allocs σ (as.map Ev.atom)) (as.map Ev.atom) i := by
    rintro i ⟨q, hq, h1, h2⟩
    exact Or.inr ⟨q, by rw [runs_atoms]; exact hq, h1, h2⟩
  have h := relAtInP_of_walk (P := coreProgram) (fs := fs) (cert := cert) (R := R) (D := D)
    (Dk := fun _ => False) (N := 0) (fp := fp) (σ := σ) (rd := rd) (pss := []) (ps := ps) coreProgram_wf hf
    (Or.inl hl) hp hw hr (holds_atoms hh) (by rw [allocDsts_atoms hna, allocs_atoms σ hna]; rfl)
    (by rw [addrs_atoms]; exact haddr) (by rw [calls_atoms]; exact ⟨rfl, fun _ h => h⟩)
    (fun A hA => ?_) (fun i hi => Or.inl (hown i (hD i hi)))
    (by rw [splice_nil_of_calls _ (vp_calls_atoms as), vp_evPops_atoms, hps])
  · rw [allocs_atoms σ hna] at h
    simpa using h
  · rw [loadAddrs_atoms] at hA
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hA
    obtain ⟨i, hi, h⟩ := hload q hq
    exact ⟨i, hi, h.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (hown i h)⟩

/-! ## Branch-flat bodies, callees by predicates of the memory -/

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`completeAt_selDTBR` with callees by trees satisfying predicates of the memory**: the tree is
of honest shape with the callees' predicates on the memory it runs on. -/
theorem completeAt_selDTBRR {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) (κ : ℕ) (Lin : Layout) (args rets : List E)
    {pre : List Stmt} {vs : List V} (hst : pre.all Core.Stmt.flat = true)
    (haddrs : pre.filterMap Main.Stmt.addrS = []) (sizes : List ℕ) (own : ℕ → List (List E))
    (hown : ∀ fp, List.Forall₂ (fun c s => c.length ≤ s) (own fp) sizes) (kids : ℕ → List Kid)
    (Q : Reader → Val → Prop) (Ts : Reader → List (Tree → Prop)) (Bs : List ℕ) (KB : ℕ)
    (hkc : ∀ fp, KidsDTBR fs cert κ (kids fp) Ts Bs) (hKB : ∀ fp, kidsBoundL fs (kids fp) Bs ≤ KB)
    (hkl : ∀ fp rd, (kids fp).length ≤ (Ts rd).length)
    (hkr : ∀ fp, ∀ k ∈ kids fp, k.taken = true → ∀ i, RegionL k.Lin i →
      RegionL Lin i ∨ RegionL (bufL (fp + fs f) sizes (own fp)) i)
    (hkm : ∀ fp rd, MemL rd (bufL (fp + fs f) sizes (own fp)) → MemL rd Lin → ∀ k ∈ kids fp,
      MemL rd k.Lin)
    (hσ : ∀ fp (outs : List (List E × Layout)), OutsOk (kids fp) outs → ∀ rd, LowDef κ rd →
      MemL rd (bufL (fp + fs f) sizes (own fp)) → MemL rd Lin →
      ∃ σ : Val, fn.params.map σ = args ∧ walk σ fn.body = .ret (pre.flatMap (flEvs σ)) vs ∧
        Stmt.HoldsList (coreProgram.Rel rd) rd σ fn.body False (fun r => r = rets) ∧
        (pre.filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG (σ s)) = sizes ∧
        ((pre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
          (bases (fp + fs f) sizes).map (fun b => ofK (addressOfIndex b)) ∧
        CallsMatch σ (flatCalls pre σ) (kids fp) outs ∧
        (∀ q ∈ pre.flatMap (B1.loadsEv σ), ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 =
            addressOfIndex i ∧
          (RegionL Lin i ∨ RegionL (bufL (fp + fs f) sizes (own fp)) i)) ∧ Q rd σ) :
    CompleteAtDTBR fs cert κ f Lin args (Returns rets)
      (fun rd ↦ Budget.NodeHonest coreProgram f (Q rd) (flatCalls pre) (fun _ ↦ sizes) (Ts rd))
      (fs f + sizes.sum + KB) := by
  intro fp
  obtain ⟨N, L, outs, hNB, ho, hW, hD, -, hK⟩ := B1.kidsFromInT_of_kidsDTBR (fs := fs) (cert := cert) κ
    (kids fp) Ts Bs (hkc fp) (fp + fs f + sizes.sum)
  refine ⟨fs f + sizes.sum + N, bufL (fp + fs f) sizes (own fp) ++ L, rets, [],
    by have := hKB fp; omega, ⟨rfl, rfl⟩, ?_,
    by simpa using B1.disj_append (B1.bufL_disj _ _ _ (hown fp)) hD (B1.bufL_within _ _ _ (hown fp)) hW le_rfl,
    fun rd hlow hL => ?_⟩
  · simp only [List.nil_append, B1.within_append]
    exact ⟨(B1.bufL_within _ _ _ (hown fp)).mono (by omega) (by omega), hW.mono (by omega) (by omega)⟩
  simp only [List.nil_append] at hL
  obtain ⟨hLm, hLin⟩ := Main.memL_append.mp hL
  obtain ⟨hB, hLk⟩ := Main.memL_append.mp hLm
  obtain ⟨σ, hp, hw, hh, hsz, hbuf, hcm, hld, hQ⟩ := hσ fp outs ho rd hlow hB hLin
  obtain ⟨t, ht, ks, rfl, hkT⟩ := relAtInT_flatW (R := RegionL Lin) (D := RegionL []) hf hl hst haddrs
    (hown fp) hp hw hh hsz hbuf (Ts rd) (hK rd σ _ _ _ hcm hlow hLk (B1.memL_lins (hkm fp rd hB hLin))
      (B1.regionsOk_of fun k hk ht i hi => Or.inl (hkr fp k hk ht i hi)))
    (fun q hq => (hld q hq).imp fun _ h => ⟨h.1, h.2.imp_right Or.inl⟩)
    (fun i hi => by obtain ⟨q, hq, _⟩ := hi; simp at hq)
  refine ⟨_, ht, σ, ks, rfl, hQ, fun fn' es' vs' hf' hw' => ?_,
    (B1.callsMatch_length hcm).trans_le (hkl fp rd), hkT⟩
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  rw [hw, Out.ret.injEq] at hw'
  rw [← hw'.1]
  exact (B1.flat_parts σ pre hst).2.2.2.1

/-- **`completeAt_selDTBRR`, the valuation given the callees' placed trees**: on the memory, for every
valuation matching the calls, the callees' trees (`KidsFromInT`), whose relations the body's calls then
hold. -/
theorem completeAt_selDTBRK {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) (κ : ℕ) (Lin : Layout) (args rets : List E)
    {pre : List Stmt} {vs : List V} (hst : pre.all Core.Stmt.flat = true)
    (haddrs : pre.filterMap Main.Stmt.addrS = []) (sizes : List ℕ) (own : ℕ → List (List E))
    (hown : ∀ fp, List.Forall₂ (fun c s => c.length ≤ s) (own fp) sizes) (kids : ℕ → List Kid)
    (Q : Reader → Val → Prop) (Ts : Reader → List (Tree → Prop)) (Bs : List ℕ) (KB : ℕ)
    (hkc : ∀ fp, KidsDTBR fs cert κ (kids fp) Ts Bs) (hKB : ∀ fp, kidsBoundL fs (kids fp) Bs ≤ KB)
    (hkl : ∀ fp rd, (kids fp).length ≤ (Ts rd).length)
    (hkr : ∀ fp, ∀ k ∈ kids fp, k.taken = true → ∀ i, RegionL k.Lin i →
      RegionL Lin i ∨ RegionL (bufL (fp + fs f) sizes (own fp)) i)
    (hkm : ∀ fp rd, MemL rd (bufL (fp + fs f) sizes (own fp)) → MemL rd Lin → ∀ k ∈ kids fp,
      MemL rd k.Lin)
    (hσ : ∀ fp (outs : List (List E × Layout)), OutsOk (kids fp) outs → ∀ rd, LowDef κ rd →
      MemL rd (bufL (fp + fs f) sizes (own fp)) → MemL rd Lin →
      (∀ σ : Val, CallsMatch σ (flatCalls pre σ) (kids fp) outs → ∃ (R Dacc Dk : ℕ → Prop) (b N' : ℕ),
        KidsFromInT coreProgram fs cert rd σ R Dacc (flatCalls pre σ) (Ts rd) b N' Dk) →
      ∃ σ : Val, fn.params.map σ = args ∧ walk σ fn.body = .ret (pre.flatMap (flEvs σ)) vs ∧
        Stmt.HoldsList (coreProgram.Rel rd) rd σ fn.body False (fun r => r = rets) ∧
        (pre.filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG (σ s)) = sizes ∧
        ((pre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
          (bases (fp + fs f) sizes).map (fun b => ofK (addressOfIndex b)) ∧
        CallsMatch σ (flatCalls pre σ) (kids fp) outs ∧
        (∀ q ∈ pre.flatMap (B1.loadsEv σ), ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 =
            addressOfIndex i ∧
          (RegionL Lin i ∨ RegionL (bufL (fp + fs f) sizes (own fp)) i)) ∧ Q rd σ) :
    CompleteAtDTBR fs cert κ f Lin args (Returns rets)
      (fun rd ↦ Budget.NodeHonest coreProgram f (Q rd) (flatCalls pre) (fun _ ↦ sizes) (Ts rd))
      (fs f + sizes.sum + KB) := by
  intro fp
  obtain ⟨N, L, outs, hNB, ho, hW, hD, -, hK⟩ := B1.kidsFromInT_of_kidsDTBR (fs := fs) (cert := cert) κ
    (kids fp) Ts Bs (hkc fp) (fp + fs f + sizes.sum)
  refine ⟨fs f + sizes.sum + N, bufL (fp + fs f) sizes (own fp) ++ L, rets, [],
    by have := hKB fp; omega, ⟨rfl, rfl⟩, ?_,
    by simpa using B1.disj_append (B1.bufL_disj _ _ _ (hown fp)) hD (B1.bufL_within _ _ _ (hown fp)) hW le_rfl,
    fun rd hlow hL => ?_⟩
  · simp only [List.nil_append, B1.within_append]
    exact ⟨(B1.bufL_within _ _ _ (hown fp)).mono (by omega) (by omega), hW.mono (by omega) (by omega)⟩
  simp only [List.nil_append] at hL
  obtain ⟨hLm, hLin⟩ := Main.memL_append.mp hL
  obtain ⟨hB, hLk⟩ := Main.memL_append.mp hLm
  obtain ⟨σ, hp, hw, hh, hsz, hbuf, hcm, hld, hQ⟩ := hσ fp outs ho rd hlow hB hLin fun σ' hcm' =>
    ⟨_, _, _, _, _, hK rd σ' _ (fun i => RegionL Lin i ∨ RegionL (bufL (fp + fs f) sizes (own fp)) i)
      (fun _ => False) hcm' hlow hLk (B1.memL_lins (hkm fp rd hB hLin))
      (B1.regionsOk_of fun k hk ht i hi => Or.inl (hkr fp k hk ht i hi))⟩
  obtain ⟨t, ht, ks, rfl, hkT⟩ := relAtInT_flatW (R := RegionL Lin) (D := RegionL []) hf hl hst haddrs
    (hown fp) hp hw hh hsz hbuf (Ts rd) (hK rd σ _ _ _ hcm hlow hLk (B1.memL_lins (hkm fp rd hB hLin))
      (B1.regionsOk_of fun k hk ht i hi => Or.inl (hkr fp k hk ht i hi)))
    (fun q hq => (hld q hq).imp fun _ h => ⟨h.1, h.2.imp_right Or.inl⟩)
    (fun i hi => by obtain ⟨q, hq, _⟩ := hi; simp at hq)
  refine ⟨_, ht, σ, ks, rfl, hQ, fun fn' es' vs' hf' hw' => ?_,
    (B1.callsMatch_length hcm).trans_le (hkl fp rd), hkT⟩
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  rw [hw, Out.ret.injEq] at hw'
  rw [← hw'.1]
  exact (B1.flat_parts σ pre hst).2.2.2.1

/-! ## Skeletons with dispatches -/

/-- A statement's entry in a skeleton: a hint's, `none` for a frame (a call, a `callIf`, a
dispatch). -/
def popSD : Stmt → Option (Option (String × Dest))
  | .dispatch .. => some none
  | s => Main.Stmt.popS s

/-- An atom that hints nothing. -/
def quietAtom : Stmt → Bool
  | .atom (.hint _) => false
  | .atom _ => true
  | _ => false

/-- An atom, a call, a dispatch or a branch whose arms are atoms that hint nothing. -/
def flatND : Stmt → Bool
  | .atom _ => true
  | .call .. => true
  | .callIf .. => true
  | .dispatch .. => true
  | .ite _ z n => (z ++ n).all quietAtom
  | _ => false

/-- Atoms that hint nothing pop nothing. -/
theorem splice_atomsOf {rd : Reader} {σ : Val} : ∀ {l : List Stmt}, l.all quietAtom = true →
    ∀ (es : List Ev) (ks : List (List Pop)), splice rd σ (B1.atomsOf l ++ es) ks = splice rd σ es ks
  | [], _, _, _ => rfl
  | s :: l, h, es, ks => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    match s, h.1 with
    | .atom a, ha =>
      rw [show B1.atomsOf (.atom a :: l) = .atom a :: B1.atomsOf l from rfl, List.cons_append, splice,
        splice_atomsOf h.2]
      cases a with
      | hint x => cases ha
      | _ => rfl

/-- **A run of atoms, calls, dispatches and empty branches splices as its skeleton.** -/
theorem splice_flatND {rd : Reader} {σ : Val} : ∀ (l : List Stmt), l.all flatND = true →
    ∀ ks : List (List Pop), splice rd σ (l.flatMap (flEvs σ)) ks = spliceS rd σ (l.filterMap popSD) ks
  | [], _, _ => rfl
  | s :: l, h, ks => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.flatMap_cons]
    match s, h.1 with
    | .atom a, _ =>
      rw [show flEvs σ (.atom a) = [.atom a] from rfl, List.singleton_append, splice, splice_flatND l h.2]
      cases a with
      | hint x => cases x <;> rfl
      | _ => rfl
    | .call f args rets, _ =>
      show ks.headD [] ++ splice rd σ (l.flatMap (flEvs σ)) ks.tail = _
      rw [splice_flatND l h.2]
      rfl
    | .callIf c f args, _ =>
      have e : ∀ es, splice rd σ (.inK c :: (if σ c = 0 then Ev.skip f args else .call f args []) :: es) ks =
          ks.headD [] ++ splice rd σ es ks.tail := fun es => by split <;> rfl
      show splice rd σ (.inK c :: (if σ c = 0 then Ev.skip f args else .call f args []) ::
        l.flatMap (flEvs σ)) ks = _
      rw [e, splice_flatND l h.2]
      rfl
    | .dispatch x fs args rets, _ =>
      show ks.headD [] ++ splice rd σ (l.flatMap (flEvs σ)) ks.tail = _
      rw [splice_flatND l h.2]
      rfl
    | .ite c z n, hq =>
      have hq' : (if σ c = 0 then z else n).all quietAtom = true := by
        simp only [flatND, List.all_append, Bool.and_eq_true] at hq
        split
        · exact hq.1
        · exact hq.2
      rw [show flEvs σ (.ite c z n) = .inK c :: B1.atomsOf (if σ c = 0 then z else n) from rfl,
        List.cons_append, splice, splice_atomsOf hq', splice_flatND l h.2]
      rfl

/-- `r` frames splice their callees' entries in turn. -/
theorem spliceS_nones {rd : Reader} {σ : Val} : ∀ (r : ℕ) (ks : List (List Pop)),
    spliceS rd σ (List.replicate r none) ks = ((List.range r).map fun i => ks.getD i []).flatten
  | 0, _ => rfl
  | r + 1, ks => by
    rw [List.replicate_succ, spliceS, spliceS_nones r ks.tail, List.range_succ_eq_map, List.map_cons,
      List.flatten_cons, List.map_map]
    cases ks with
    | nil => simp
    | cons k ks => rfl

/-! ## A linked map's claim loads and index hints -/

variable {X : Type} [DecidableEq X]

/-- `q`, a load of claim `j < k`: a cell of its slot, `ent · off j`. -/
noncomputable def claimLoadB (m : Map X) (ent : X) (off : ℕ → X) (k : ℕ) (q : V × ℕ) : Bool :=
  (List.range k).any fun j =>
    Tm.eqb (m.h q.1) (.mul (.v ent) (.v (off j))) && decide (q.2 < slotCells)

/-- **Loads of `k` claims or at given bases**: each a claim's (`claimLoadB`) or one of `bs`, a term
and an offset. -/
noncomputable def loadsB (m : Map X) (ent : X) (off : ℕ → X) (k : ℕ) (bs : List (Tm X × ℕ))
    (ls : List (V × ℕ)) : Bool :=
  ls.all fun q => claimLoadB m ent off k q || bs.any fun b => Tm.eqb (m.h q.1) b.1 && q.2 == b.2

/-- **The loads' addresses** at a valuation of the names: claim `j`'s slot's cells,
from `g^(eP + SLOT_CELLS · o (s + j))`, or a base's. -/
theorem loadsB_sound {m : Map X} {ent : X} {off : ℕ → X} {k : ℕ} {bs : List (Tm X × ℕ)}
    {ls : List (V × ℕ)} (h : loadsB m ent off k bs ls = true) {ρ : X → E} {eP s : ℕ}
    {o : ℕ → ℕ} (hent : ρ ent = gen ^ eP)
    (hoff : ∀ j < k, ρ (off j) = gen ^ (slotCells * o (s + j))) {q : V × ℕ} (hq : q ∈ ls) :
    (∃ j < k, ∃ c < slotCells, (m.sig ρ q.1).limb 0 * addressOfIndex q.2 =
        addressOfIndex (eP + slotCells * o (s + j) + c)) ∨
      ∃ b ∈ bs, m.sig ρ q.1 = b.1.eval ρ ∧ q.2 = b.2 := by
  have hq' := List.all_eq_true.mp h q hq
  simp only [claimLoadB, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.mem_range] at hq'
  rcases hq' with ⟨j, hj, he, hc⟩ | ⟨b, hb, he, h2⟩
  · refine Or.inl ⟨j, hj, q.2, hc, ?_⟩
    rw [Map.sig, Tm.eqb_sound he, Tm.eval, Tm.eval, Tm.eval, hent, hoff j hj, ← pow_add, Da.limb0_gen_pow_mul]
  · exact Or.inr ⟨b, hb, by rw [Map.sig, Tm.eqb_sound he], h2⟩

/-- An index hint of the name `x`: `child_claim_index` into one value the map names `x`. -/
noncomputable def idxHintB (m : Map X) (x : X) : Option (String × Dest) → Bool
  | some (s, .stack [v]) => decide (s = "child_claim_index") && match m.e v.idx with
      | (.v y, _) => decide (y = x)
      | _ => false
  | _ => false

theorem idxHintB_sound {m : Map X} {x : X} {e : Option (String × Dest)} (h : idxHintB m x e = true) :
    ∃ v, e = some ("child_claim_index", .stack [v]) ∧ ∀ ρ, m.sig ρ v = ρ x := by
  match e, h with
  | some (s, .stack [v]), h =>
    simp only [idxHintB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    refine ⟨v, rfl, fun ρ => ?_⟩
    rw [Map.sig, Map.h]
    revert h
    rcases m.e v.idx with ⟨t, b⟩
    cases t with
    | v y => simp only [decide_eq_true_eq]; rintro rfl; rfl
    | _ => simp

/-- **A skeleton of `k` index hints, claim `j`'s of the name `off j`, then `r` frames.** -/
noncomputable def idxSkelB (m : Map X) (off : ℕ → X) (k r : ℕ) (sk : List (Option (String × Dest))) : Bool :=
  decide (sk.length = k + r) && (List.range k).all (fun j => idxHintB m (off j) (sk.getD j none)) &&
    (sk.drop k).all Option.isNone

theorem spliceS_idx {m : Map X} {rd : Reader} {ρ : X → E} (ks : List (List Pop)) : ∀ (k : ℕ) (off : ℕ → X)
    (sk : List (Option (String × Dest))), k ≤ sk.length → (∀ j < k, idxHintB m (off j) (sk.getD j none) = true) →
    spliceS rd (m.sig ρ) sk ks = (List.range k).map (fun j => ("child_claim_index", [ρ (off j)])) ++
      spliceS rd (m.sig ρ) (sk.drop k) ks
  | 0, _, _, _, _ => rfl
  | k + 1, off, e :: sk, hl, hh => by
    obtain ⟨v, rfl, hv⟩ := idxHintB_sound (hh 0 (by omega))
    rw [spliceS, spliceS_idx ks k (fun j => off (j + 1)) sk (by simp at hl; omega)
      (fun j hj => by simpa using hh (j + 1) (by omega)), List.range_succ_eq_map, List.map_cons, List.map_map,
      List.drop_succ_cons, List.cons_append]
    simp only [Dest.words, List.map_cons, List.map_nil, hv]
    rfl

/-- **The skeleton's entries**: the claims' offsets, then the `r` callees'. -/
theorem idxSkelB_spliceS {m : Map X} {off : ℕ → X} {k r : ℕ} {sk : List (Option (String × Dest))}
    (h : idxSkelB m off k r sk = true) (rd : Reader) (ρ : X → E) (ks : List (List Pop)) :
    spliceS rd (m.sig ρ) sk ks = (List.range k).map (fun j => ("child_claim_index", [ρ (off j)])) ++
      ((List.range r).map fun i => ks.getD i []).flatten := by
  simp only [idxSkelB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hl, hh⟩, hn⟩ := h
  have hd : sk.drop k = List.replicate r none := by
    refine List.eq_replicate_iff.mpr ⟨by simp [hl], fun x hx => ?_⟩
    have := hn x hx
    cases x <;> simp_all
  rw [spliceS_idx ks k off sk (by omega) hh, hd, spliceS_nones]

end
end LeanVM.Guest.B1.Digest
