/-
  LeanVM.Guest.B1.Fs.LeafPlaced

  Leaf callees, placed and bounded, from their `Rel`-level meaning and the kernel's
  check of their bodies (`LeafSpecOk`).
-/

module

public import LeanVM.Guest.Budget.LiftB
import LeanVM.Guest.B1.Bits.GrindPlaced
public import LeanVM.Guest.Lift.RegD
public import LeanVM.Core.Memory.Size
public import LeanVM.Guest.B1.Main.KidsT
public import LeanVM.Guest.B1.Fs.Templates
import LeanVM.Guest.Memory.GuestWf
public import LeanVM.Core.Memory.Retemp
import Spec.Schemes.LeanDa
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD
public import LeanVM.Core.Memory.Atoms

/-!
# Leaf callees, placed and bounded

`relAtInT_of_runLeafAt`: a straight body (`straightBody`: atoms, then a return) with no
`HeapBuf` and frame runs (`frameAddr`), its relation holding on each memory holding the caller's
words and the runs it returns, each valuation of it naming its runs at their frame cells and
loading the caller's words, is complete, placed, within its frame: the tree is the relation's.
It holds at one frame pointer, its size `fs f`, its own layout empty, so a caller knows where the
returned run lies before it fixes the leaf's arguments. `relAtInT_of_runLeafOkAt`: the same for a
leaf returning its one frame run; `completeAtDTB_of_runLeafOk`: that leaf at every frame pointer.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## Straight leaves with frame runs -/

/-- A body of atoms ending in a return: its atoms and returned values. -/
def straightBody : List Stmt → Option (List Atom × List V)
  | [.ret vs] => some ([], vs)
  | .atom a :: ss => (straightBody ss).map fun p => (a :: p.1, p.2)
  | _ => none

/-- No `HeapBuf` hint. -/
def Atom.noAlloc : Atom → Bool
  | .hint (.alloc _ _) | .hint (.allocDyn _ _) => false
  | _ => true

theorem walk_straightBody (σ : Val) : ∀ {ss : List Stmt} {as : List Atom} {vs : List V},
    straightBody ss = some (as, vs) → walk σ ss = .ret (as.map Ev.atom) vs
  | [], _, _, h => by simp [straightBody] at h
  | [.ret _], _, _, h => by
    simp only [straightBody, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | .ret _ :: _ :: _, _, _, h => by simp [straightBody] at h
  | .atom a :: ss, as, vs, h => by
    simp only [straightBody, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨as', vs', h', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [walk, walk_straightBody σ h']
    rfl
  | .ite .. :: _, _, _, h | .match_ .. :: _, _, _, h | .call .. :: _, _, _, h
  | .callIf .. :: _, _, _, h | .dispatch .. :: _, _, _, h => by simp [straightBody] at h

theorem blockAtoms_straight : ∀ {ss : List Stmt} {as : List Atom} {vs : List V},
    straightBody ss = some (as, vs) → blockAtoms ss = as
  | [], _, _, h => by simp [straightBody] at h
  | [.ret _], _, _, h => by
    simp only [straightBody, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | .ret _ :: _ :: _, _, _, h => by simp [straightBody] at h
  | .atom a :: ss, as, vs, h => by
    simp only [straightBody, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨as', vs', h', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [blockAtoms, stmtAtoms, blockAtoms_straight h', List.singleton_append]
  | .ite .. :: _, _, _, h | .match_ .. :: _, _, _, h | .call .. :: _, _, _, h
  | .callIf .. :: _, _, _, h | .dispatch .. :: _, _, _, h => by simp [straightBody] at h

theorem calls_atoms (as : List Atom) : calls (as.map Ev.atom) = [] := by
  rw [calls, List.filterMap_eq_nil_iff]
  intro e he
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp he
  rfl

theorem allocs_atoms {as : List Atom} (h : as.all Atom.noAlloc = true) (σ : Val) :
    allocs σ (as.map Ev.atom) = [] := by
  rw [allocs, List.filterMap_eq_nil_iff]
  intro e he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  have := List.all_eq_true.mp h a ha
  cases a with
  | hint x => cases x <;> simp_all [Atom.noAlloc, Ev.alloc?]
  | _ => rfl

theorem allocDsts_atoms {as : List Atom} (h : as.all Atom.noAlloc = true) :
    allocDsts (as.map Ev.atom) = [] := by
  rw [allocDsts, List.filterMap_eq_nil_iff]
  intro e he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  have := List.all_eq_true.mp h a ha
  cases a with
  | hint x => cases x <;> simp_all [Atom.noAlloc, Ev.allocDst?]
  | _ => rfl

/-- **A straight leaf with frame runs, at the frame pointer `fp`**: complete, placed, within its
frame, its size `fs f`, its own layout empty: the returned runs `Lout` covered by the body's runs at their frame
cells, the relation holding on each memory holding `Lout` and `Lin`, each valuation naming its runs at their cells
and loading the caller's words. -/
theorem relAtInT_of_runLeafAt {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    {as : List Atom} {vs : List V} (hs : straightBody fn.body = some (as, vs))
    (hna : as.all Atom.noAlloc = true) (κ : ℕ) {Lin : Layout} {args rets : List E} {Lout : Layout} (fp : ℕ)
    (hrun : ∀ i, RegionL Lout i → ∃ q ∈ runs (as.map Ev.atom), fp + cert f q.1 ≤ i ∧ i < fp + cert f q.1 + q.2)
    (hm : ∀ rd, LowDef κ rd → MemL rd (Lout ++ Lin) → coreProgram.Rel rd f args rets ∧
      ∀ σ : Val, fn.params.map σ = args → vs.map σ = rets → (∀ a ∈ as, a.Holds rd σ) →
        (∀ q ∈ addrs (as.map Ev.atom), σ q.1 = ofK (addressOfIndex (fp + cert f q.2))) ∧
        ∀ A ∈ loadAddrs σ (as.map Ev.atom), ∃ i, A = addressOfIndex i ∧ RegionL Lin i)
    (rd : Reader) (hl : LowDef κ rd) (hL : MemL rd (Lout ++ Lin)) :
    RelAtInT coreProgram fs cert rd (RegionL Lin) (RegionL Lout) fp (fs f) f args rets (fun _ => True) := by
  obtain ⟨hrel, hσ⟩ := hm rd hl hL
  obtain ⟨t, hn, hv, -⟩ := Program.Rel.tree coreProgram_wf hrel
  cases t with
  | phantom => exact hv.elim
  | node g σ bufs kids =>
    obtain ⟨fn', hf', hp, es, vs', hwk, hr, hes, -⟩ := hv
    simp only [Tree.name] at hn
    subst hn
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    rw [walk_straightBody σ hs, LeanVM.Core.Memory.Out.ret.injEq] at hwk
    obtain ⟨rfl, rfl⟩ := hwk
    obtain ⟨haddr, hld⟩ := hσ σ hp hr fun a ha => hes (.atom a) (List.mem_map_of_mem ha)
    obtain ⟨t, ht, -⟩ := relAtInWT_of_walk (R := RegionL Lin) (D := RegionL Lout) (Dk := fun _ => False)
      (N := 0) coreProgram_wf hf (Or.inr (calls_atoms as)) hp (walk_straightBody σ hs) hr hes
      (by rw [allocDsts_atoms hna, allocs_atoms hna]; rfl) haddr []
      (by rw [calls_atoms]; exact ⟨rfl, fun _ h => h⟩)
      (fun A hA => (hld A hA).imp fun i hi => ⟨hi.1, Or.inr (Or.inl hi.2)⟩)
      (fun i hi => Or.inl (Or.inr (hrun i hi)))
    rw [allocs_atoms hna, List.sum_nil, Nat.add_zero, Nat.add_zero] at ht
    exact ⟨t, ht, trivial⟩

/-- **A straight leaf returning its one frame run**: found, a body of atoms and a return without
a `HeapBuf`, loading only through the parameters `spec` names (`specLoad`), its one `frameAddr`
`.n P` of the run of `m` values from `.n R`, `.n P` copied to `.n D`, returned at `j`. -/
def RunLeafOk (f : FnId) (spec : List (ℕ × ℕ)) (P R D j m : ℕ) : Prop :=
  ∃ fn as vs, coreProgram.find? f = some fn ∧ straightBody fn.body = some (as, vs) ∧
    as.all Atom.noAlloc = true ∧ as.all (specLoad spec) = true ∧ (∀ q ∈ spec, fn.params[q.1]? = some (.n q.1)) ∧
    addrs (as.map Ev.atom) = [(.n P, .n R)] ∧ runs (as.map Ev.atom) = [(.n R, m)] ∧
    Atom.copy (.n D) (.n P) ∈ as ∧ vs[j]? = some (.n D)

/-- `RunLeafOk`'s body facts, decided. -/
def runLeafB (fn : Fn) (spec : List (ℕ × ℕ)) (P R D j m : ℕ) : Bool :=
  match straightBody fn.body with
  | some (as, vs) => as.all Atom.noAlloc && as.all (specLoad spec) &&
      spec.all (fun q => decide (fn.params[q.1]? = some (.n q.1))) &&
      decide (addrs (as.map Ev.atom) = [(.n P, .n R)]) && decide (runs (as.map Ev.atom) = [(.n R, m)]) &&
      decide (Atom.copy (.n D) (.n P) ∈ as) && decide (vs[j]? = some (.n D))
  | none => false

theorem runLeafOk_of {f : FnId} {fn : Fn} {spec : List (ℕ × ℕ)} {P R D j m : ℕ}
    (hf : coreProgram.find? f = some fn) (h : runLeafB fn spec P R D j m = true) :
    RunLeafOk f spec P R D j m := by
  unfold runLeafB at h
  split at h
  · rename_i as vs hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    exact ⟨fn, as, vs, hf, hs, List.all_eq_true.mpr h1, List.all_eq_true.mpr h2, h3, h4, h5, h6, h7⟩
  · cases h

/-- **A straight leaf returning its one frame run, at the frame pointer `fp`** (`completeAtDTB_of_runLeafOk` at one
frame pointer): the run at `fp + cert f (.n R)` within the frame, its size `fs f`, its own layout empty, the run's
pointer returned at `j`. -/
theorem relAtInT_of_runLeafOkAt {f : FnId} {spec : List (ℕ × ℕ)} {P R D j m : ℕ}
    (hok : RunLeafOk f spec P R D j m) (κ : ℕ) {Lin : Layout} {args rets cells : List E}
    (hreg : RegPtrs spec args (RegionL Lin)) (hfit : Lift.RunsFit fs cert) (fp : ℕ) (hl : cells.length = m)
    (hj : rets[j]? = some (ofK (addressOfIndex (fp + cert f (.n R)))))
    (hrel : ∀ rd, LowDef κ rd → MemL rd ((fp + cert f (.n R), cells) :: Lin) → coreProgram.Rel rd f args rets) :
    Within [(fp + cert f (.n R), cells)] fp (fs f) ∧
      ∀ rd, LowDef κ rd → MemL rd ([(fp + cert f (.n R), cells)] ++ Lin) →
        RelAtInT coreProgram fs cert rd (RegionL Lin) (RegionL [(fp + cert f (.n R), cells)]) fp (fs f) f args rets
          (fun _ => True) := by
  obtain ⟨fn, as, vs, hf, hs, hna, hsl, hpar, had, hru, hcp, hvj⟩ := hok
  have hfit : cert f (.n R) + m ≤ fs f := by
    have hm : (V.n R, m) ∈ runs (as.map Ev.atom) := by rw [hru]; exact List.mem_singleton_self _
    obtain ⟨e, he, hre⟩ := List.mem_filterMap.mp hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    cases a with
    | frameAddr p run =>
      cases run with
      | nil => simp [Ev.run?] at hre
      | cons r rs =>
        simp only [Ev.run?, Option.some.injEq, Prod.mk.injEq] at hre
        obtain ⟨rfl, rfl⟩ := hre
        exact hfit f fn hf p _ rs (by rw [blockAtoms_straight hs]; exact ha)
    | _ => simp [Ev.run?] at hre
  refine ⟨fun q hq => ?_, relAtInT_of_runLeafAt hf hs hna κ fp (fun i hi => ?_) fun rd hl' hm => ⟨hrel rd hl' hm,
    fun σ hp hr has => ⟨fun q hq => ?_, fun A hA => ?_⟩⟩⟩
  · rw [List.mem_singleton] at hq
    subst hq
    dsimp only
    omega
  · obtain ⟨q, hq, h1, h2⟩ := hi
    rw [List.mem_singleton] at hq
    subst hq
    rw [hru]
    exact ⟨_, List.mem_singleton_self _, h1, by dsimp only at h2 ⊢; omega⟩
  · rw [had, List.mem_singleton] at hq
    subst hq
    have hc : σ (.n D) = σ (.n P) := has _ hcp
    have hrj : rets[j]? = some (σ (.n D)) := by rw [← hr, List.getElem?_map, hvj]; rfl
    rw [hj, Option.some.injEq] at hrj
    show σ (.n P) = _
    rw [← hc, ← hrj]
  · have hall : ∀ e ∈ as.map Ev.atom, Lift.EvLeafOk (specLoad spec) e := fun e he => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
      exact List.all_eq_true.mp hsl a ha
    obtain ⟨q, hq, off, hoff, rfl⟩ := loads_spec hall A hA
    have hσ : σ (.n q.1) = args.getD q.1 0 := by
      have h2 : (fn.params.map σ)[q.1]? = args[q.1]? := by rw [hp]
      rw [List.getElem?_map, hpar q hq] at h2
      simp only [Option.map_some] at h2
      rw [List.getD_eq_getElem?_getD, ← h2]
      rfl
    rw [hσ]
    exact hreg q hq off hoff

/-- **A straight leaf returning its one frame run, complete, placed, within its frame**: its loads
in the caller's words (`RegPtrs`), and at each frame pointer results `rets` with the run's pointer at
`j` and cells `cells` whose memory makes the relation hold. -/
theorem completeAtDTB_of_runLeafOk {f : FnId} {spec : List (ℕ × ℕ)} {P R D j m : ℕ}
    (hok : RunLeafOk f spec P R D j m) (κ : ℕ) {B : ℕ} (hB : fs f ≤ B) {Lin : Layout} {args : List E}
    {Out : List E → Layout → Prop} (hreg : RegPtrs spec args (RegionL Lin)) (hfit : Lift.RunsFit fs cert)
    (h : ∀ fp, ∃ rets cells, Out rets [(fp + cert f (.n R), cells)] ∧ cells.length = m ∧
      rets[j]? = some (ofK (addressOfIndex (fp + cert f (.n R)))) ∧
      ∀ rd, LowDef κ rd → MemL rd ((fp + cert f (.n R), cells) :: Lin) → coreProgram.Rel rd f args rets) :
    CompleteAtDTB fs cert κ f Lin args Out (fun _ => True) B := by
  intro fp
  obtain ⟨rets, cells, ho, hl, hj, hrel⟩ := h fp
  obtain ⟨hw, hr⟩ := relAtInT_of_runLeafOkAt hok κ hreg hfit fp hl hj hrel
  refine ⟨fs f, [], rets, _, hB, ho, by rwa [List.append_nil], ?_, fun rd hl' hL => hr rd hl' (by
    rwa [List.append_nil] at hL)⟩
  rw [List.append_nil]
  exact List.pairwise_singleton _ _

/-! ## Straight leaves with a `HeapBuf` -/

/-- **A function's results with a pointer to its own run of `S`'s cells**: the words `pre`, the
pointer to a run `Lout` holds, then the words `post`. -/
def RunOut (S : KeccakState) (pre post : List E) : List E → Main.Layout → Prop := fun rets L =>
  ∃ q, rets = pre ++ ofK (addressOfIndex q) :: post ∧ L = [(q, cellsList S)]

end
end LeanVM.Guest.B1
