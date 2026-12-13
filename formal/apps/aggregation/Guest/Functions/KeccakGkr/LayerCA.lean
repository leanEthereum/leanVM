/-
  Guest.Functions.KeccakGkr.LayerCA

  `keccak_layer`'s first sections, completely: the head, the product read and absorbed, the
  projection check, the grind and the squeeze of `s`, on the honest valuation.
-/

module

public import Guest.Functions.KeccakGkr.LayerSecA
public import Guest.Functions.KeccakGkr.LayerCBlock
public import Guest.Functions.Bits.GrindFwd
import Guest.ValRef
import Guest.Data.ValNames.keccak_layer__L
import Guest.StmtsAppend
import Guest.Functions.KeccakGkr.FsComplete
import Guest.Value.Bits
import Mathlib.Tactic.IntervalCases

/-!
# The product and `s`, completely

`layerA_complete`: on a valuation satisfying the equations of `headT ++ prodT ++ checkT ++ sqT`,
with the waiting word's cells in the arguments, the sponge's pointer `sp` naming `S` in memory,
the claim's record, the product and the nonce in memory (no store through `claim`, `cur` or
`sp`), the honest projection check, the nonce passing the grind, a memory where the inlined
`grind_check`'s range checks pass and the tables at `tabs`, no store into its values and the
oracle at its windows the honest ones, the four sections hold (`sqT_complete`). The residual
atoms of the head and the product (`residA1Ok`) are the claim's, the stream's and the sponge's
loads and the permutations, which hold on the computing evaluator (`fsKec_holds`) once the
padding run's zeros are.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters Common.Transcript
open LeanVM.Guest.Functions.ForwardEval
open Common

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

/-- The head and the product. -/
def secA1 (first : ℕ) : List Stmt :=
  headT first ⧺ prodT (.n (valf% «keccak_layer» "sp@1")) (.n (valf% «keccak_layer» "cursor@1"))
    (muB first) (zeroV first) (prodTab first)

/-- The check and the grind's squeeze. -/
def secA2 (first : ℕ) : List Stmt := checkT (accL first) ⧺ sqT first

/-- The residual atoms of the head and the product: the claim's weights, the stream words, the
sponge's cells through `sp`, the permutations. -/
def residA1Ok (first : ℕ) (a : Atom) : Bool :=
  (match a with
    | .load _ p off =>
      (p == .n (valf% «keccak_layer» "claim") && decide (6 ≤ off) && decide (off < 22)) ||
        (p == .n (valf% «keccak_layer» "cursor@1") && decide (off < 47)) ||
        (p == .n (valf% «keccak_layer» "sp@1") && decide (8 ≤ off) && decide (off < 13))
    | _ => false) || fsKecB (zeroV first) a

/-- The residual atoms of the check. -/
def residC (first : ℕ) : List Atom :=
  [.load (.n (accL first + 1)) (.n (valf% «keccak_layer» "claim")) 1,
    .load (.n (accL first + 4)) (.n (valf% «keccak_layer» "claim")) 0,
    .assertEq (.n (accL first + 3)) (.n (accL first + 4))]

theorem secA_kernel {first : ℕ} (hf : first < 2) :
    (secA1 first).all isAtom = true ∧ (checkT (accL first)).all isAtom = true ∧
      (resid (atomsL (secA1 first))).all (residA1Ok first) = true ∧
      resid (atomsL (checkT (accL first))) = residC first ∧
      Atom.const (.n (zeroV first)) 0 ∈ atomsL (secA1 first) ∧
      Atom.const (.n (zeroV first + 1)) 0 ∈ atomsL (secA1 first) := by
  interval_cases first <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## The grind and the squeeze -/

/-- **The grind and the squeeze, completely**: from the cells the product leaves, the padding run's
zeros, the nonce at the cursor's word `47` passing the grind, and the inlined `grind_check`'s
conditions, `sqT` holds; the nonce's permutation's run is the nonce state's, `s` its challenge. -/
theorem sqT_complete {first : ℕ} (hf : first < 2) {s : Fs} (hs : SpOk σ s (capF first, pendF first))
    (hpad : PadRunOk σ (zeroV first - 1)) (hg : ∀ st ∈ sqT first, GoodS rd S w σ st)
    (hS7 : ∀ d off, Atom.load d (.n (valf% «keccak_layer» "cursor@1")) off ∉ S)
    {n : E} (hn : LoadHolds rd (σ (.n (valf% «keccak_layer» "cursor@1"))) 47 n)
    (hok : s.GrindOk sGrindBits n)
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    (ht : WinTabs rd (σ (.n (valf% «keccak_layer» "tabs"))))
    (hSg : ∀ a ∈ S, loadInto (layOff first + 546) (layOff first + 546 + (gcLen 3 - 2)) a = false)
    (hwin : ∀ j ≤ gcW 3, w (layOff first + 546 + j) = gcWin 3 (powCell (s.nonceState n)) j) :
    σ (.n (nonceV first)) = n ∧ σ (.n (layOff first + 533)) = (s.grindSqueeze sGrindBits n).1 ∧
      RunOf σ (vRun (layOff first + 533) 13) (s.nonceState n) ∧
      s.grindSqueeze sGrindBits n = (σ (.n (layOff first + 533)), ⟨s.nonceState n, []⟩) ∧
      σ (.n (layOff first + 534)) = powCell (s.nonceState n) ∧
      ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList C rd σ (sqT first) next kret := by
  have hlen := pendOk_length hs.2
  have hsq := Fs.grindSqueeze_pos s (bits := sGrindBits) (by rw [sGrindBits_eq]; decide) n
  have hpow : ((powCell (s.nonceState n)).limb 0).lane.toNat % 2 ^ 3 = 0 := by
    rw [← grindOk_iff (by decide : (3 : ℕ) ≠ 0), ← sGrindBits_eq]; exact hok
  interval_cases first
  · simp only [zeroV, nonceV, layOff, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at hpad hSg hwin ⊢
    have hz : σ (.n 165) = 0 ∧ σ (.n (165 + 1)) = 0 := ⟨hpad.2.1, hpad.2.2.1⟩
    have g1 : ∀ st ∈ fsNonceT (.n (valf% «keccak_layer» "cursor@1")) 47 530, GoodS rd S w σ st :=
      fun st h ↦ hg st (by simp [sqT, h])
    have gk : Good rd S w σ (.keccak (pendCellsV (pendF 0 ++ [(.n 531, .n 532)]) ++ capF 0 ++
        zeroSlots 165) (vRun 533 13) fsFlags) :=
      hg (.atom (.keccak (pendCellsV (pendF 0 ++ [(V.n 531, V.n 532)]) ++ capF 0 ++
        zeroSlots 165) (vRun 533 13) fsFlags)) (by simp [sqT, permA])
    have hk := keccakA_complete (by simp [pendCellsV, pendF, capF]) (by simp) gk hz
    have en : σ (.n 530) = n := load_val (w := w) (g1 _ (List.mem_cons_self ..)) (hS7 _ _) hn
    have hp : FsPackOk σ (.n 530) (530 + 1) dsPowNonce :=
      fsPack_vals_of_good fun st h ↦ g1 st (List.mem_cons_of_mem _ h)
    have hs' : SpOk σ (s.absorb (σ (.n 530)) dsPowNonce) (capF 0, pendF 0 ++ [(.n 531, .n 532)]) := by
      have hne : s.pend.length ≠ rateScalars := by rw [hlen]; decide
      simp only [Fs.absorb, hne, ↓reduceIte]
      exact ⟨hs.1, pendOk_append hs.2 (fsPackT_cells hp)⟩
    have hrun := spOk_perm_full hs' (by decide) hz hk
    rw [en] at hrun
    obtain ⟨h0, h1, -⟩ := runOf_vRun hrun
    refine ⟨en, by rw [hsq, h0]; rfl, hrun, by rw [hsq, h0]; rfl, by simpa [Fs.nonceState] using h1,
      fun {next kret} hnx ↦ ?_⟩
    have hgi : ∀ st ∈ gcInlineT 3 546 (.n 534) (.n (valf% «keccak_layer» "tabs")),
        GoodS rd S w σ st := fun st h ↦ hg st (by
          simp only [sqT, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
          exact List.mem_append_right _ h)
    have HG : Stmt.HoldsList C rd σ (gcInlineT 3 546 (.n 534) (.n (valf% «keccak_layer» "tabs")))
        next kret :=
      gcInline_holds_of_good (by decide) (by decide) (by decide) hgi hSg hrc ht
        (fun j hj ↦ by rw [h1]; exact hwin j hj) (by rw [h1]; exact hpow) hnx
    simp only [sqT, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, holdsList_append, holds_fsNonceT,
      permA, Stmt.HoldsList, Stmt.Holds]
    exact ⟨⟨by rw [en]; exact hn, hp⟩, hk, HG⟩
  · simp only [zeroV, nonceV, layOff, ↓reduceIte] at hpad hSg hwin ⊢
    have hz : σ (.n 162) = 0 ∧ σ (.n (162 + 1)) = 0 := ⟨hpad.2.1, hpad.2.2.1⟩
    have g1 : ∀ st ∈ fsNonceT (.n (valf% «keccak_layer» "cursor@1")) 47 545, GoodS rd S w σ st :=
      fun st h ↦ hg st (by simp [sqT, h])
    have gk1 : Good rd S w σ (.keccak (pendCellsV (pendF 1) ++ capF 1 ++ zeroSlots 162)
        (vRun 532 13) fsFlags) := hg (.atom (.keccak (pendCellsV (pendF 1) ++ capF 1 ++
        zeroSlots 162) (vRun 532 13) fsFlags)) (by simp [sqT, permA])
    have gk2 : Good rd S w σ (.keccak (rateIns 1 [.n 546, .n 547] 162 ++ vRun 540 5 ++
        zeroSlots 162) (vRun 548 13) fsFlags) := hg (.atom (.keccak (rateIns 1 [.n 546, .n 547]
        162 ++ vRun 540 5 ++ zeroSlots 162) (vRun 548 13) fsFlags)) (by simp [sqT, permA])
    have hk1 := keccakA_complete (by simp [pendCellsV, pendF, capF]) (by simp) gk1 hz
    have hk2 := keccakA_complete (by simp [rateIns]) (by simp) gk2 hz
    have en : σ (.n 545) = n := load_val (w := w) (g1 _ (List.mem_cons_self ..)) (hS7 _ _) hn
    have hp : FsPackOk σ (.n 545) (545 + 1) dsPowNonce :=
      fsPack_vals_of_good fun st h ↦ g1 st (List.mem_cons_of_mem _ h)
    have hrun1 := spOk_perm_full hs (by decide) hz hk1
    have hfull : s.pend.length = rateScalars := by rw [hlen]; decide
    have habs : s.absorb (σ (.n 545)) dsPowNonce = ⟨s.perm, [(σ (.n 545), dsPowNonce)]⟩ := by
      simp only [Fs.absorb, hfull, ↓reduceIte]
    have hr : (rateIns 1 [.n 546, .n 547] 162).map σ = rateOf [(σ (.n 545), dsPowNonce)] := by
      refine rateIns_words (ps := [(σ (.n 545), dsPowNonce)]) (by simp) (by simp) hpad
        (by omega) ?_
      simp only [List.length_singleton, List.take, List.map_cons, List.map_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.cons.injEq, and_true]
      exact ⟨hp.1, hp.2⟩
    have hrun := permV (s := s.absorb (σ (.n 545)) dsPowNonce) (by rw [habs]; exact hr)
      (by rw [habs]; exact (runOf_vRun hrun1).2.2) hz hk2
    rw [en] at hrun
    obtain ⟨h0, h1, -⟩ := runOf_vRun hrun
    refine ⟨en, by rw [hsq, h0]; rfl, hrun, by rw [hsq, h0]; rfl, by simpa [Fs.nonceState] using h1,
      fun {next kret} hnx ↦ ?_⟩
    have hgi : ∀ st ∈ gcInlineT 3 561 (.n 549) (.n (valf% «keccak_layer» "tabs")),
        GoodS rd S w σ st := fun st h ↦ hg st (by
          simp only [sqT, ↓reduceIte]
          exact List.mem_append_right _ h)
    have HG : Stmt.HoldsList C rd σ (gcInlineT 3 561 (.n 549) (.n (valf% «keccak_layer» "tabs")))
        next kret :=
      gcInline_holds_of_good (by decide) (by decide) (by decide) hgi hSg hrc ht
        (fun j hj ↦ by rw [h1]; exact hwin j hj) (by rw [h1]; exact hpow) hnx
    simp only [sqT, ↓reduceIte, holdsList_append, holds_fsNonceT, permA, Stmt.HoldsList,
      Stmt.Holds]
    exact ⟨hk1, ⟨by rw [en]; exact hn, hp⟩, hk2, HG⟩

/-! ## The four sections -/

/-- **The product and `s`, completely.** -/
theorem layerA_complete {first : ℕ} (hf : first < 2) (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ s ∈ secA1 first ++ secA2 first, GoodS rd S w σ s)
    (hS7 : ∀ d off, Atom.load d (.n (valf% «keccak_layer» "cursor@1")) off ∉ S)
    (hS11 : ∀ d off, Atom.load d (.n (valf% «keccak_layer» "claim")) off ∉ S)
    (hS0 : ∀ d off, Atom.load d (.n (valf% «keccak_layer» "sp@1")) off ∉ S)
    {T : KeccakState} (hpa : PtrAt rd (σ (.n (valf% «keccak_layer» "sp@1"))) T)
    {w0 : E} (hw : first = 1 → (σ (.n (valf% «keccak_layer» "p0")),
      σ (.n (valf% «keccak_layer» "p1"))) = Keccak.scalarCells w0 dsObserve)
    {c : KeccakClaim} (hmuL : c.mu.length = 16)
    (hval : LoadHolds rd (σ (.n (valf% «keccak_layer» "claim"))) 0 c.value)
    (hkap : LoadHolds rd (σ (.n (valf% «keccak_layer» "claim"))) 1 (sumE c.mu))
    (hmus : ∀ i < 16, LoadHolds rd (σ (.n (valf% «keccak_layer» "claim"))) (6 + i) (c.mu.getD i 0))
    {prod : List E} (hpl : prod.length = 47)
    (hprod : ReadsAt rd (σ (.n (valf% «keccak_layer» "cursor@1"))) prod)
    (hproj : projectedOf c prod + σ (.n (valf% «keccak_layer» "iota")) * sumE c.mu = c.value)
    {n : E} (hn : LoadHolds rd (σ (.n (valf% «keccak_layer» "cursor@1"))) 47 n)
    (hok : ((plainStart first T w0).absorbAll prod dsObserve).GrindOk sGrindBits n)
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    (ht : WinTabs rd (σ (.n (valf% «keccak_layer» "tabs"))))
    (hSg : ∀ a ∈ S, loadInto (layOff first + 546) (layOff first + 546 + (gcLen 3 - 2)) a = false)
    (hwin : ∀ j ≤ gcW 3, w (layOff first + 546 + j) =
      gcWin 3 (powCell (((plainStart first T w0).absorbAll prod dsObserve).nonceState n)) j) :
    σ (.n (nonceV first)) = n ∧ (prodTab first).map (fun p ↦ σ (.n p.a)) = prod ∧
      (layerSq (plainStart first T w0) prod n).1 = σ (.n (layOff first + 533)) ∧
      (layerSq (plainStart first T w0) prod n).2.pend = [] ∧
      RunOf σ (vRun (layOff first + 533) 13) (layerSq (plainStart first T w0) prod n).2.state ∧
      (σ (.n (zeroV first)) = 0 ∧ σ (.n (zeroV first + 1)) = 0) ∧
      σ (.n (layOff first + 534)) =
        powCell (((plainStart first T w0).absorbAll prod dsObserve).nonceState n) ∧
      ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList C rd σ (secA1 first ++ secA2 first) next kret := by
  obtain ⟨hall1, hallC, hr1, hrC, hz0m, hz1m⟩ := secA_kernel hf
  obtain ⟨hl, hch0, hacc, hlast, hallP, hld⟩ := prodTab_facts first hf
  have hg1 : ∀ s ∈ secA1 first, GoodS rd S w σ s := fun s hs ↦ hg s (List.mem_append_left _ hs)
  have hg2 : ∀ s ∈ secA2 first, GoodS rd S w σ s := fun s hs ↦ hg s (List.mem_append_right _ hs)
  have hgC : ∀ s ∈ checkT (accL first), GoodS rd S w σ s :=
    fun s hs ↦ hg2 s (List.mem_append_left _ hs)
  have hgS : ∀ s ∈ sqT first, GoodS rd S w σ s := fun s hs ↦ hg2 s (List.mem_append_right _ hs)
  have hz : σ (.n (zeroV first)) = 0 ∧ σ (.n (zeroV first + 1)) = 0 :=
    ⟨by simpa [GoodS, Good] using hg1 _ (mem_atomsL.mp hz0m),
      by simpa [GoodS, Good] using hg1 _ (mem_atomsL.mp hz1m)⟩
  -- the head and the product
  have H1 : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (secA1 first) next kret := by
    refine block_holds hall1 hσ hg1 fun a ha ↦ ?_
    have hok := List.all_eq_true.mp hr1 a ha
    have hga : Good rd S w σ a := hg1 (.atom a) (mem_atomsL.mp (List.mem_filter.mp ha).1)
    cases a with
    | load d p off =>
      right
      simp only [residA1Ok, fsKecB, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hok
      rcases hok with (⟨⟨rfl, h6⟩, h22⟩ | ⟨rfl, h47⟩) | ⟨⟨rfl, h8⟩, h13⟩
      · have := hmus (off - 6) (by omega)
        rw [show 6 + (off - 6) = off by omega] at this
        exact side_load (hS11 _ _) this
      · exact side_load (hS7 _ _) (hprod off (by omega))
      · have := hpa (off - 8) (by omega)
        rw [show 8 + (off - 8) = off by omega] at this
        exact side_load (hS0 _ _) this
    | keccak ins outs fl =>
      left
      simp only [residA1Ok, Bool.false_or] at hok
      exact fsKec_holds hok hga hz
    | _ => simp [residA1Ok, fsKecB] at hok
  -- the projection's value and the sponge after the product
  have hP := H1 (kret := fun _ ↦ True) trivial
  rw [secA1, holdsList_append] at hP
  obtain ⟨hcp, hmu, hR, hP⟩ := headT_holds hP
  have hs : (∀ p ∈ prodTab first, ∀ b, p.ld = some b →
      StLoadOk rd σ (.n (valf% «keccak_layer» "sp@1")) b) →
      SpOk σ (plainStart first T w0) (vRun (ldV first) 5, pend0 first) := by
    intro hL
    obtain ⟨p, hp, hpe⟩ := List.any_eq_true.1 hld
    refine ⟨capV_of_load (hL p hp _ (by simpa using hpe)) hpa.ptrOf, ?_⟩
    interval_cases first
    · simp [plainStart, pend0, PendOk]
    · simp only [plainStart, pend0, ↓reduceIte, PendOk, and_true]
      rw [hcp 0 (by omega), hcp 1 (by omega)]
      exact hw rfl
  obtain ⟨p, hp, hpe⟩ := List.any_eq_true.1 hld
  obtain ⟨hrd, hsp, hacc', hpad, -⟩ := prodT_sound (C := C) hch0 hacc hallP
    (by interval_cases first <;> decide) ⟨p, hp, _, by simpa using hpe⟩ hs hP
  have hprodE : (prodTab first).map (fun p ↦ σ (.n p.a)) = prod := by
    apply List.ext_getElem (by simp [hl, hpl])
    intro k h1 h2
    exact loadHolds_unique (hrd k h1) (hprod k h2)
  rw [hprodE] at hsp
  have hμ : ∀ i < 16, σ (.n (muB first + i)) = c.mu.getD i 0 :=
    fun i hi ↦ loadHolds_unique (hmu i hi) (hmus i hi)
  have hpj := proj_eq (muB := muB first) hl hmuL hμ
  rw [hlast, hl] at hacc'
  have hacc'' : ov σ (some (accL first)) = ((List.range 47).map fun j ↦
      ((projIdx j).map fun i ↦ σ (.n (muB first + i))).sum *
        σ (.n ((prodTab first).getD j default).a)).sum := by
    rw [hacc']
    refine congrArg List.sum (List.map_congr_left fun j hj ↦ ?_)
    rw [reader_proj hR (List.mem_range.1 hj)]
  rw [hl, ← hacc'', hprodE] at hpj
  simp only [ov] at hpj
  -- the check
  have HC : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (checkT (accL first)) next kret := by
    refine block_holds hallC hσ hgC ?_
    rw [hrC]
    have gc := hgC
    simp only [checkT, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, GoodS] at gc
    obtain ⟨g1, g2, g3, g4, -⟩ := gc
    have e1 := load_val g1 (hS11 _ _) hkap
    have e4 := load_val g4 (hS11 _ _) hval
    simp only [Good, V.n] at g2 g3
    have h13 : 13 < accL first := by unfold accL; split <;> norm_num
    rw [ite_pos' (by simp; omega)] at g2
    simp only [residC, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true]
    refine ⟨Or.inr (side_load (hS11 _ _) hkap), Or.inr (side_load (hS11 _ _) hval), Or.inl ?_⟩
    show σ (.n (accL first + 3)) + σ (.n (accL first + 4)) = 0
    rw [g3, g2, e1, e4, ← hproj, hpj]
    exact e_add_self _
  -- the grind and the squeeze
  obtain ⟨en, h533, hrun, hsq, h534, HS⟩ := sqT_complete (C := C) hf hsp hpad hgS hS7 hn hok hrc ht
    hSg hwin
  refine ⟨en, hprodE, by rw [layerSq, hsq], by rw [layerSq, hsq], by rw [layerSq, hsq]; exact hrun,
    hz, h534, fun {next kret} hnx ↦ ?_⟩
  rw [secA2, ← List.append_assoc, holdsList_append, holdsList_append]
  exact H1 (HC (HS hnx))

end
end LeanVM.Guest.Functions.VerifySub
