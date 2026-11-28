/-
  Rv64mc.Proof.Layout.FormAddG

  `<Form as Add>::add`'s functional contract (`FormAddF`) with its ghost values chosen by the state: a caller's run
  names the callee's contract once (`rv_autoT … using`), with no ghost to instantiate per call. The precondition
  says that some `f`, `os` (and regions) satisfy `FormAddF.PreF`'s value conjuncts (`Extra`); the postcondition
  gives `addRust f ⟨os⟩` for every such pair. Both are sealed (`AddScaledF.Hide`), so the executor keeps them whole.
  This needs the values to be determined by memory: a term (`termIn_unique`), a slice of terms (`elems_unique`) and
  a `Form` (`formIn_unique`) are, when their indices lie below `2^64` (`selfV_unique`, `othV_unique`).

  ## Main definitions

  * `Extra`, `PreG`, `PostG`, `SpecG`

  ## Main results

  * `HoldsT.exists_ghost`, `termIn_unique`, `elems_unique`, `formIn_unique`, `selfV_unique`, `othV_unique`,
    `specG_of`
-/

import Rv64mc.Proof.Layout.FormAddF
import Rv64mc.Proof.Layout.MemoryIfT

namespace Rv64mc.Proof.Layout.FormAddG

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.AddScaledF (OthV Hide hide_iff)
open Rv64mc.Proof.Layout.MemoryIfT (APre APost)
open LeanVM.Protocol.Verifier (Form)
open LeanVM.Parameters (E)

/-- **A ghost chosen by the state**: a family of total contracts gives one whose precondition is that some ghost
    satisfies its precondition, and whose postcondition is that one such ghost's. -/
theorem HoldsT.exists_ghost {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} {α : Type}
    {P : α → (Reg → Word) → MachineState → Prop}
    {R : α → (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Out : (Reg → Word) → MachineState → Word → Prop}
    {Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    (h : ∀ g, HoldsT env p i need (P g) (R g) Out Stop) :
    HoldsT env p i need (fun regs m => ∃ g, P g regs m) (fun regs m r' m' => ∃ g, P g regs m ∧ R g regs m r' m')
      Out Stop :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨g, hg⟩, hal⟩, hw⟩ hstop hk =>
    h g Q ret top rest regs m ⟨⟨he, hs, hst, hn, hg, hal⟩, hw⟩ hstop
      fun r' m' ⟨⟨ha, hf, hs', hR⟩, hc⟩ => hk r' m' ⟨⟨ha, hf, hs', ⟨g, hg, hR⟩⟩, hc⟩

/-! ## Values determined by memory -/

theorem nat_eq_of_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem limbs_inj {x y : E} (h : Model.limbs x = Model.limbs y) : x = y := by
  rw [← Model.ofLimbsW_limbs x, ← Model.ofLimbsW_limbs y, h]

/-- **A term is determined by memory**, its indices below `2^64`. -/
theorem termIn_unique {lo hi lo' hi' T : Word} {M : MachineState} {x y : List Nat × E} (hx : TermIn lo hi M T x)
    (hy : TermIn lo' hi' M T y) (bx : ∀ i ∈ x.1, i < 2 ^ 64) (by' : ∀ i ∈ y.1, i < 2 ^ 64) : x = y := by
  obtain ⟨q, cap, hv, -, he⟩ := hx
  obtain ⟨q', cap', hv', -, he'⟩ := hy
  have hq : q = q' := hv.ptr_eq.symm.trans hv'.ptr_eq
  have hl : x.1.length = y.1.length := by
    have e := hv.len_eq.symm.trans hv'.len_eq
    have := hv.len_le; have := hv.cap_lt; have := hv'.len_le; have := hv'.cap_lt
    exact nat_eq_of_ofNat (by omega) (by omega) e
  have h1 : x.1 = y.1 := by
    refine List.ext_getElem hl fun k h1 h2 => ?_
    have a := hv.elems.2 k (by simpa using h1)
    have b := hv'.elems.2 k (by simpa using h2)
    rw [← hq, a] at b
    simp only [List.getElem_map] at b
    exact nat_eq_of_ofNat (bx _ (List.getElem_mem _)) (by' _ (List.getElem_mem _)) b
  have h2 : x.2 = y.2 := by
    refine limbs_inj (Prod.ext ?_ ?_)
    · exact he.1.symm.trans he'.1
    · exact he.2.symm.trans he'.2
  exact Prod.ext h1 h2

/-- **A slice of terms is determined by memory and its length.** -/
theorem elems_unique {lo hi lo' hi' a : Word} {M : MachineState} {xs ys : List (List Nat × E)}
    (hx : ElemsAt Layouts.VecUsizeE.byteSize (TermIn lo hi) M a xs)
    (hy : ElemsAt Layouts.VecUsizeE.byteSize (TermIn lo' hi') M a ys) (hl : xs.length = ys.length)
    (bx : ∀ t ∈ xs, ∀ i ∈ t.1, i < 2 ^ 64) (by' : ∀ t ∈ ys, ∀ i ∈ t.1, i < 2 ^ 64) : xs = ys :=
  List.ext_getElem hl fun k h1 h2 =>
    termIn_unique (hx.2 k h1) (hy.2 k h2) (bx _ (List.getElem_mem _)) (by' _ (List.getElem_mem _))

/-- **A `Form` is determined by memory**, its indices below `2^64`. -/
theorem formIn_unique {lo hi lo' hi' a : Word} {M : MachineState} {xs ys : List (List Nat × E)}
    (hx : FormIn lo hi M a ⟨xs⟩) (hy : FormIn lo' hi' M a ⟨ys⟩)
    (bx : ∀ t ∈ xs, ∀ i ∈ t.1, i < 2 ^ 64) (by' : ∀ t ∈ ys, ∀ i ∈ t.1, i < 2 ^ 64) : xs = ys := by
  obtain ⟨q, cap, hv, -⟩ := hx
  obtain ⟨q', cap', hv', -⟩ := hy
  dsimp only at hv hv'
  have hq : q = q' := hv.ptr_eq.symm.trans hv'.ptr_eq
  have hl : xs.length = ys.length := by
    have e := hv.len_eq.symm.trans hv'.len_eq
    have := hv.len_le; have := hv.cap_lt; have := hv'.len_le; have := hv'.cap_lt
    exact nat_eq_of_ofNat (by omega) (by omega) e
  subst hq
  exact elems_unique hv.elems hv'.elems hl bx by'

theorem selfV_idx {env : Env} {lo a : Word} {M : MachineState} {acc : List (List Nat × E)}
    (h : SelfV env lo a M acc) : ∀ t ∈ acc, ∀ i ∈ t.1, i < 2 ^ 64 := by
  intro t ht
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
  exact (h.2 k hk).1

/-- **`self`'s value is determined by memory.** -/
theorem selfV_unique {env : Env} {lo lo' a : Word} {M : MachineState} {xs ys : List (List Nat × E)}
    (hx : SelfV env lo a M xs) (hy : SelfV env lo' a M ys) : xs = ys :=
  formIn_unique hx.1 hy.1 (selfV_idx hx) (selfV_idx hy)

/-- **`other`'s value is determined by memory and its length.** -/
theorem othV_unique {env : Env} {lo2 hi2 lo2' hi2' a a1 : Word} {M : MachineState} {xs ys : List (List Nat × E)}
    (hx : OthV env lo2 hi2 a a1 M xs) (hy : OthV env lo2' hi2' a a1 M ys) (hl : xs.length = ys.length) : xs = ys :=
  elems_unique hx.1 hy.1 hl hx.2.2.1 hy.2.2.1

/-! ## The contract -/

/-- `FormAddF.PreF`'s value conjuncts: `self` (`a1`) holding `f`'s terms in `[lo, NEXT)`, `other` (`a2`, `a3`)
    holding `os` in `[lo2, hi2)`. -/
def Extra (env : Env) (f : Form) (os : List (List Nat × E)) (lo lo2 hi2 : Word) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  SelfV env lo (regs .x11) m f.terms ∧ lo.toNat ≤ (env.next m).toNat ∧ OthV env lo2 hi2 (regs .x11) (regs .x12) m os ∧
    (regs .x13).toNat = os.length

/-- **The precondition**: `FormAddT.PreT`, and some values `Extra`. -/
def PreG (env : Env) (lo : Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  APre env regs m ∧ Hide (∃ f os lo2 hi2, Extra env f os lo lo2 hi2 regs m)

/-- **The postcondition**: `FormAddT.PostT`, and the result holding `addRust f ⟨os⟩` for all values `Extra`. -/
def PostG (env : Env) (lo : Word) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  APost env regs m r' m' ∧
    Hide (∀ f os lo2 hi2, Extra env f os lo lo2 hi2 regs m → SelfV env lo (regs .x10) m' (Model.addRust f ⟨os⟩).terms)

/-- **`<Form as Add>::add`'s functional contract, its ghosts chosen by the state.** -/
def SpecG (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ lo, HoldsT env p i need (PreG env lo) (PostG env lo) FormAddT.OutT AbortStop

theorem specG_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FormAddF.SpecF env p i need) :
    SpecG env p i need := by
  intro lo
  have hg := HoldsT.exists_ghost (env := env) (p := p) (i := i) (need := need)
    (P := fun (g : Form × List (List Nat × E) × Word × Word) => FormAddF.PreF env g.1 g.2.1 lo g.2.2.1 g.2.2.2)
    (R := fun g => FormAddF.PostF env g.1 g.2.1 lo) (Out := FormAddT.OutT) (Stop := AbortStop)
    fun g => h g.1 g.2.1 lo g.2.2.1 g.2.2.2
  refine Isa.TContract.mono hg (fun _ _ regs m ⟨⟨he, hs, hst, hn, ⟨hA, hX⟩, hal⟩, hw⟩ => ?_) ?_
    fun _ _ _ _ _ _ _ h => h
  · obtain ⟨f, os, lo2, hi2, hS, hlo, hO, hl⟩ := hide_iff.1 hX
    refine ⟨⟨he, hs, hst, hn, ⟨(f, os, lo2, hi2), ?_, hS, hlo, hO, hl⟩, hal⟩, hw⟩
    unfold APre at hA; exact hA
  · intro _ _ regs m r' m' _ ⟨⟨ha, hf, hs, ⟨g, hP, hT, hV⟩⟩, hc⟩
    refine ⟨⟨ha, hf, hs, ?_, hide_iff.2 fun f os lo2 hi2 hX => ?_⟩, hc⟩
    · unfold APost; exact hT
    · obtain ⟨hS, -, hO, hl⟩ := hX
      obtain ⟨-, hS0, -, hO0, hl0⟩ := hP
      have ef : f = g.1 := by
        cases f; cases hf' : g.1
        rw [hf'] at hS0
        congr 1
        exact selfV_unique hS hS0
      have eo : os = g.2.1 := othV_unique hO hO0 (by omega)
      rw [ef, eo]; exact hV

end Rv64mc.Proof.Layout.FormAddG
