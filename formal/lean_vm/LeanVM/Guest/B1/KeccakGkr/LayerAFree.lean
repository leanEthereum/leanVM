/-
  LeanVM.Guest.B1.KeccakGkr.LayerAFree

  A layer's head, product, projection check and grind before `s`, completely, on a free reader.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerCSpec
public import LeanVM.Guest.B1.KeccakGkr.LayerSecA
public import LeanVM.Guest.B1.KeccakGkr.LayerCBlock
public import LeanVM.Guest.B1.KeccakGkr.FsComplete
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.keccak_layer__L
import Mathlib.Tactic.IntervalCases

/-!
# A layer's first sections on a free reader

On an evaluated valuation (`Fwd.GoodS`, stores `S` through neither the cursor nor the claim) and a
free reader: the head and the product (`secA1`) hold once the claim's instance weights and the
product's coefficients are in memory (their loads and the permutations are the only atoms whose
relation the equations do not give, `residA1_ok`); the check (`checkT`) holds by the projection
check; `sqT_free`: the grind and the squeeze hold once the grind's word (the permutation's output
`layOff first + 417`, the oracle's) passes and the oracle gives the honest windows.
`layerA_free` composes them.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

/-- The head and the product. -/
def secA1 (first : ℕ) : List Stmt :=
  headT first ⧺ prodT (.n (valf% «keccak_layer» "cursor@1")) (muB first) (prodTab first)

/-- The check and the grind's squeeze. -/
def secA2 (first : ℕ) : List Stmt := checkT (accL first) ⧺ sqT first

/-- The residual atoms of the head and the product: the claim's instance weights, the product's
coefficients at the cursor, the permutations. -/
def residA1Ok : Atom → Bool
  | .load _ p off =>
      (p == .n (valf% «keccak_layer» "claim") && decide (6 ≤ off) && decide (off < 22)) ||
        (p == .n (valf% «keccak_layer» "cursor@1") && decide (off < 47))
  | .keccak .. => true
  | _ => false

theorem secA_atoms {first : ℕ} (hf : first < 2) :
    (secA1 first).all isAtom = true ∧ (checkT (accL first)).all isAtom = true := by
  interval_cases first
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩

theorem residA1_ok {first : ℕ} (hf : first < 2) :
    (resid (atomsL (secA1 first))).all residA1Ok = true := by
  interval_cases first <;> decide +kernel

/-- The residual atoms of the check. -/
def residC (first : ℕ) : List Atom :=
  [.load (.n (accL first + 1)) (.n (valf% «keccak_layer» "claim")) 1,
    .load (.n (accL first + 4)) (.n (valf% «keccak_layer» "claim")) 0,
    .assertEq (.n (accL first + 3)) (.n (accL first + 4))]

theorem secA_residC {first : ℕ} (hf : first < 2) :
    resid (atomsL (checkT (accL first))) = residC first := by
  interval_cases first <;> decide +kernel

theorem side_keccak_free (hf : rd.free = true) {msgs : List V} {tok : V} {outs : List V}
    {imm : ℕ} {flags : KeccakFlags} : Side rd S σ (.keccak msgs tok outs imm flags) :=
  Or.inl hf

/-- **The grind and the squeeze on a free reader**: from the nonce at the cursor's word `47`, the
grind's word passing and the oracle's windows the honest ones, `sqT` holds. -/
theorem sqT_free (hf : rd.free = true) {first : ℕ} (hfirst : first < 2)
    (hg : ∀ st ∈ sqT first, GoodS rd S w σ st)
    (hS3 : ∀ d off, Atom.load d (.n (valf% «keccak_layer» "cursor@1")) off ∉ S)
    {n : E} (hn : LoadHolds rd (σ (.n (valf% «keccak_layer» "cursor@1"))) 47 n)
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    (ht : WinTabs rd (σ (.n (valf% «keccak_layer» "tabs"))))
    (hSg : ∀ a ∈ S, loadInto (layOff first + 419) (layOff first + 419 + (gcLen 3 - 2)) a = false)
    (hlow : ((σ (.n (layOff first + 417))).limb 0).lane.toNat % 2 ^ 3 = 0)
    (hwin : ∀ j ≤ gcW 3, w (layOff first + 419 + j) = gcWin 3 (σ (.n (layOff first + 417))) j) :
    σ (.n (nonceV first)) = n ∧
      ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ (sqT first) next kret := by
  interval_cases first
  · have g1 : ∀ st ∈ fsNonceT (.n (valf% «keccak_layer» "cursor@1")) 47 413, GoodS rd S w σ st :=
      fun st h ↦ hg st (by simp [sqT, h])
    have gk : Good rd S w σ (.keccak (sqIns 0) (.n 394) [.n 416, .n 417, .n 418] 0 fsFlags) :=
      hg (.atom (.keccak (sqIns 0) (.n 394) [.n 416, .n 417, .n 418] 0 fsFlags))
        (by simp [sqT, permA])
    have e : σ (.n 413) = n := load_val (w := w) (g1 _ (List.mem_cons_self ..)) (hS3 _ _) hn
    have hp : FsPackOk σ (.n 413) (413 + 1) dsPowNonce :=
      fsPack_vals_of_good fun st h ↦ g1 st (List.mem_cons_of_mem _ h)
    refine ⟨e, fun {next kret} hnx ↦ ?_⟩
    have hgi : ∀ st ∈ gcInlineT 3 419 (.n 417) (.n (valf% «keccak_layer» "tabs")),
        GoodS rd S w σ st := fun st h ↦ hg st (by
          simp only [sqT, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
          exact List.mem_append_right _ h)
    have HG : Stmt.HoldsList C rd σ (gcInlineT 3 419 (.n 417) (.n (valf% «keccak_layer» "tabs")))
        next kret :=
      gcInline_holds_of_good (by decide) (by decide) (by decide) hgi hSg hrc ht hwin hlow hnx
    simp only [sqT, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, holdsList_append, holds_fsNonceT,
      permA, Stmt.HoldsList, Stmt.Holds]
    exact ⟨⟨by rw [e]; exact hn, hp⟩, keccakA_complete hf gk, HG⟩
  · have g1 : ∀ st ∈ fsNonceT (.n (valf% «keccak_layer» "cursor@1")) 47 418, GoodS rd S w σ st :=
      fun st h ↦ hg st (by simp [sqT, h])
    have gk1 : Good rd S w σ (.keccak (sqIns 1) (.n 391) [.n 415, .n 416, .n 417] 0 fsFlags) :=
      hg (.atom (.keccak (sqIns 1) (.n 391) [.n 415, .n 416, .n 417] 0 fsFlags))
        (by simp [sqT, permA])
    have gk2 : Good rd S w σ (.keccak (permIns 1 [.n 419, .n 420] 157) (.n 417)
        [.n 421, .n 422, .n 423] 0 fsFlags) :=
      hg (.atom (.keccak (permIns 1 [.n 419, .n 420] 157) (.n 417) [.n 421, .n 422, .n 423] 0
        fsFlags)) (by simp [sqT, permA])
    have e : σ (.n 418) = n := load_val (w := w) (g1 _ (List.mem_cons_self ..)) (hS3 _ _) hn
    have hp : FsPackOk σ (.n 418) (418 + 1) dsPowNonce :=
      fsPack_vals_of_good fun st h ↦ g1 st (List.mem_cons_of_mem _ h)
    refine ⟨e, fun {next kret} hnx ↦ ?_⟩
    have hgi : ∀ st ∈ gcInlineT 3 424 (.n 422) (.n (valf% «keccak_layer» "tabs")),
        GoodS rd S w σ st := fun st h ↦ hg st (by
          simp only [sqT, ↓reduceIte]
          exact List.mem_append_right _ h)
    have HG : Stmt.HoldsList C rd σ (gcInlineT 3 424 (.n 422) (.n (valf% «keccak_layer» "tabs")))
        next kret :=
      gcInline_holds_of_good (by decide) (by decide) (by decide) hgi hSg hrc ht hwin hlow hnx
    simp only [sqT, ↓reduceIte, holdsList_append, holds_fsNonceT, permA, Stmt.HoldsList,
      Stmt.Holds]
    exact ⟨keccakA_complete hf gk1, ⟨by rw [e]; exact hn, hp⟩, keccakA_complete hf gk2, HG⟩

/-- **A layer's first sections on a free reader**: the head, the product, the projection check
and the grind before `s` hold; the nonce and the product are the memory's. -/
theorem layerA_free (hf : rd.free = true) {first : ℕ} (hfirst : first < 2)
    (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ s ∈ secA1 first ++ secA2 first, GoodS rd S w σ s)
    (hS3 : ∀ d off, Atom.load d (.n (valf% «keccak_layer» "cursor@1")) off ∉ S)
    (hS7 : ∀ d off, Atom.load d (.n (valf% «keccak_layer» "claim")) off ∉ S)
    {c : KeccakClaim} (hmuL : c.mu.length = 16)
    (hval : LoadHolds rd (σ (.n (valf% «keccak_layer» "claim"))) 0 c.value)
    (hkap : LoadHolds rd (σ (.n (valf% «keccak_layer» "claim"))) 1 (sumE c.mu))
    (hmus : ∀ i < 16, LoadHolds rd (σ (.n (valf% «keccak_layer» "claim"))) (6 + i) (c.mu.getD i 0))
    {prod : List E} (hpl : prod.length = 47)
    (hprod : ReadsAt rd (σ (.n (valf% «keccak_layer» "cursor@1"))) prod)
    (hproj : projectedOf c prod + σ (.n (valf% «keccak_layer» "iota")) * sumE c.mu = c.value)
    {n : E} (hn : LoadHolds rd (σ (.n (valf% «keccak_layer» "cursor@1"))) 47 n)
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    (ht : WinTabs rd (σ (.n (valf% «keccak_layer» "tabs"))))
    (hSg : ∀ a ∈ S, loadInto (layOff first + 419) (layOff first + 419 + (gcLen 3 - 2)) a = false)
    (hlow : ((σ (.n (layOff first + 417))).limb 0).lane.toNat % 2 ^ 3 = 0)
    (hwin : ∀ j ≤ gcW 3, w (layOff first + 419 + j) = gcWin 3 (σ (.n (layOff first + 417))) j) :
    σ (.n (nonceV first)) = n ∧ (prodTab first).map (fun p ↦ σ (.n p.a)) = prod ∧
      ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList C rd σ (secA1 first ++ secA2 first) next kret := by
  obtain ⟨hall1, hallC⟩ := secA_atoms hfirst
  have hrC := secA_residC hfirst
  obtain ⟨hl, -, hacc, hlast, hallP, -, -⟩ := prodTab_facts first hfirst
  have hg1 : ∀ s ∈ secA1 first, GoodS rd S w σ s := fun s hs ↦ hg s (List.mem_append_left _ hs)
  have hg2 : ∀ s ∈ secA2 first, GoodS rd S w σ s := fun s hs ↦ hg s (List.mem_append_right _ hs)
  have hgC : ∀ s ∈ checkT (accL first), GoodS rd S w σ s :=
    fun s hs ↦ hg2 s (List.mem_append_left _ hs)
  have hgS : ∀ s ∈ sqT first, GoodS rd S w σ s := fun s hs ↦ hg2 s (List.mem_append_right _ hs)
  -- the head and the product
  have H1 : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (secA1 first) next kret := by
    refine block_holds hall1 hσ hg1 fun a ha ↦ Or.inr ?_
    have hok := List.all_eq_true.mp (residA1_ok hfirst) a ha
    cases a with
    | load d p off =>
      simp only [residA1Ok, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨rfl, h6⟩, h22⟩ | ⟨rfl, h47⟩
      · have := hmus (off - 6) (by omega)
        rw [show 6 + (off - 6) = off by omega] at this
        exact side_load (hS7 _ _) this
      · exact side_load (hS3 _ _) (hprod off (by omega))
    | keccak => exact side_keccak_free hf
    | _ => simp [residA1Ok] at hok
  -- the projection's value
  have hP := H1 (kret := fun _ ↦ True) trivial
  rw [secA1, holdsList_append] at hP
  obtain ⟨-, hmu, hR, hP⟩ := headT_holds hP
  obtain ⟨H, -⟩ := (holdsList_atoms (allAtoms_of_all hallP) _ _).1 hP
  have hrd : ReadsAt rd (σ (.n (valf% «keccak_layer» "cursor@1")))
      ((prodTab first).map fun p ↦ σ (.n p.a)) := fun k hk ↦ by
    simpa using prodTFrom_loads (prodTab first) 0 H k (by simpa using hk)
  have hacc' := accOk_sound (prodTab first) none 0 hacc H
  have hprodE : (prodTab first).map (fun p ↦ σ (.n p.a)) = prod := by
    apply List.ext_getElem (by simp [hl, hpl])
    intro k h1 h2
    exact loadHolds_unique (hrd k h1) (hprod k h2)
  have hμ : ∀ i < 16, σ (.n (muB first + i)) = c.mu.getD i 0 :=
    fun i hi ↦ loadHolds_unique (hmu i hi) (hmus i hi)
  have hp := proj_eq (muB := muB first) hl hmuL hμ
  rw [hlast, hl] at hacc'
  simp only [ov, zero_add] at hacc'
  have hacc'' : σ (.n (accL first)) = ((List.range 47).map fun j ↦
      ((projIdx j).map fun i ↦ σ (.n (muB first + i))).sum *
        σ (.n ((prodTab first).getD j default).a)).sum := by
    rw [hacc']
    refine congrArg List.sum (List.map_congr_left fun j hj ↦ ?_)
    rw [reader_proj hR (List.mem_range.1 hj)]
  rw [hl, ← hacc'', hprodE] at hp
  -- the check
  have HC : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (checkT (accL first)) next kret := by
    refine block_holds hallC hσ hgC ?_
    rw [hrC]
    have gc := hgC
    simp only [checkT, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, GoodS] at gc
    obtain ⟨g1, g2, g3, g4, -⟩ := gc
    have e1 := load_val g1 (hS7 _ _) hkap
    have e4 := load_val g4 (hS7 _ _) hval
    simp only [Good, V.n] at g2 g3
    have h13 : 13 < accL first := by unfold accL; split <;> omega
    rw [ite_pos' (by simp; omega)] at g2
    simp only [residC, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true]
    refine ⟨Or.inr (side_load (hS7 _ _) hkap), Or.inr (side_load (hS7 _ _) hval), Or.inl ?_⟩
    show σ (.n (accL first + 3)) + σ (.n (accL first + 4)) = 0
    rw [g3, g2, e1, e4, ← hproj, hp]
    exact e_add_self _
  -- the grind and the squeeze
  obtain ⟨en, HS⟩ := sqT_free (C := C) hf hfirst hgS hS3 hn hrc ht hSg hlow hwin
  refine ⟨en, hprodE, fun {next kret} hnx ↦ ?_⟩
  rw [secA2, ← List.append_assoc, holdsList_append, holdsList_append]
  exact H1 (HC (HS hnx))

end
end LeanVM.Guest.B1.VerifySub
