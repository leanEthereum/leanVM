/-
  LeanVM.Guest.B1.KeccakGkr.LayerCA

  `keccak_layer`'s first sections, completely: the head, the product read and absorbed, the
  projection check and the squeeze of `s`, on the honest valuation.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerSecA
public import LeanVM.Guest.B1.KeccakGkr.LayerCBlock
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.keccak_layer__L
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.KeccakGkr.FsComplete
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.IntervalCases
import LeanVM.Guest.B1.Digest.PairComplete

/-!
# The product and `s`, completely

`layerA_complete`: on a valuation satisfying the equations of `headT ++ prodT ++ checkT ++ sqT`,
with the waiting word's cells in the arguments, the sponge's pointer `sp` naming `S` in memory,
the claim's record and the product in memory (no store through `claim`, `cur` or `sp`) and the
honest projection check, the four sections hold. The residual atoms (`residA1Ok`) are the claim's,
the stream's and the sponge's loads and the permutations; the permutations read `KECCAK` cells
(`secABase`: each position's first packed cell, the state's cells loaded through `sp`, the waiting
word's cells, then what the chain adds, `kecChain_holds`), so they hold on the computing evaluator
once the padding run's zeros are; the sections' values then follow from their soundness
(`prodT_sound`, `sqT_holds`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

/-- The head and the product. -/
def secA1 (first : ℕ) : List Stmt :=
  headT first ⧺ prodT (.n (valf% «keccak_layer» "sp@1")) (.n (valf% «keccak_layer» "cursor@1"))
    (muB first) (zeroV first) (prodTab first)

/-- The check and the squeeze of `s`. -/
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

/-- The `KECCAK` cells the sections' permutations start from: each position's first packed cell,
the state's cells loaded through `sp`, and at the first layer the waiting word's cells `p0`, `p1`. -/
def secABase (first : ℕ) : List ℕ :=
  (prodTab first).map (·.fb + 5) ++
    ((prodTab first).filterMap (·.ld)).flatMap (fun b ↦ (List.range 5).map (b + ·)) ++
    (if first = 1 then [valf% «keccak_layer» "p0", valf% «keccak_layer» "p1"] else [])

theorem secA_kernel {first : ℕ} (hf : first < 2) :
    (secA1 first).all isAtom = true ∧ (checkT (accL first)).all isAtom = true ∧
      (sqT first).all isAtom = true ∧
      (resid (atomsL (secA1 first))).all (residA1Ok first) = true ∧
      resid (atomsL (checkT (accL first))) = residC first ∧
      (resid (atomsL (sqT first))).all (fsKecB (zeroV first)) = true ∧
      kecChainB (zeroV first) (secABase first) (atomsL (secA1 first ++ sqT first)) = true ∧
      (prodTab first).all (fun p ↦ decide (p.a < p.fb)) = true ∧
      Atom.const (.n (zeroV first)) 0 ∈ atomsL (secA1 first) ∧
      Atom.const (.n (zeroV first + 1)) 0 ∈ atomsL (secA1 first) := by
  interval_cases first <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem atomsL_append (A B : List Stmt) : atomsL (A ++ B) = atomsL A ++ atomsL B := by
  simp [atomsL, List.filterMap_append]

/-- A position's statements lie in the section. -/
theorem prodTFrom_pos_mem {fs cur : V} {muB z : ℕ} : ∀ (ps : List PPos) (k : ℕ), ∀ p ∈ ps,
    ∃ k', ∀ s ∈ prodPosT fs cur muB z k' p, s ∈ prodTFrom fs cur muB z k ps
  | [], _, _, hp => absurd hp (by simp)
  | q :: ps, k, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨k, fun s hs ↦ by rw [prodTFrom]; exact List.mem_append_left _ hs⟩
    · obtain ⟨k', hk'⟩ := prodTFrom_pos_mem ps (k + 1) p hp
      exact ⟨k', fun s hs ↦ by rw [prodTFrom]; exact List.mem_append_right _ (hk' s hs)⟩

theorem capOf_limb2 (T : KeccakState) (j : ℕ) : ((capOf T).getD j 0).limb 2 = 0 := by
  rcases j with _ | _ | _ | _ | _ | j <;> rfl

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
    (hproj : projectedOf c prod + σ (.n (valf% «keccak_layer» "iota")) * sumE c.mu = c.value) :
    (prodTab first).map (fun p ↦ σ (.n p.a)) = prod ∧
      (layerSq (plainStart first T w0) prod).1 = σ (.n (layOff first + 828)) ∧
      (layerSq (plainStart first T w0) prod).2.pend = [] ∧
      RunOf σ (vRun (layOff first + 813) 13) (layerSq (plainStart first T w0) prod).2.state ∧
      (σ (.n (zeroV first)) = 0 ∧ σ (.n (zeroV first + 1)) = 0) ∧
      ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList C rd σ (secA1 first ++ secA2 first) next kret := by
  obtain ⟨hall1, hallC, hallS, hr1, hrC, hrS, hch, hfb, hz0m, hz1m⟩ := secA_kernel hf
  obtain ⟨hl, hch0, hacc, hlast, hallP, hld⟩ := prodTab_facts first hf
  have hg1 : ∀ s ∈ secA1 first, GoodS rd S w σ s := fun s hs ↦ hg s (List.mem_append_left _ hs)
  have hg2 : ∀ s ∈ secA2 first, GoodS rd S w σ s := fun s hs ↦ hg s (List.mem_append_right _ hs)
  have hgC : ∀ s ∈ checkT (accL first), GoodS rd S w σ s :=
    fun s hs ↦ hg2 s (List.mem_append_left _ hs)
  have hgS : ∀ s ∈ sqT first, GoodS rd S w σ s := fun s hs ↦ hg2 s (List.mem_append_right _ hs)
  have hz : σ (.n (zeroV first)) = 0 ∧ σ (.n (zeroV first + 1)) = 0 :=
    ⟨by simpa [GoodS, Good] using hg1 _ (mem_atomsL.mp hz0m),
      by simpa [GoodS, Good] using hg1 _ (mem_atomsL.mp hz1m)⟩
  -- the permutations read `KECCAK` cells
  have hbase : ∀ v ∈ secABase first, (σ (.n v)).limb 2 = 0 := by
    intro v hv
    simp only [secABase, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filterMap,
      List.mem_range] at hv
    rcases hv with (⟨p, hp, rfl⟩ | ⟨b, ⟨p, hp, hpb⟩, j, hj, rfl⟩) | hv
    · obtain ⟨k', hk'⟩ := prodTFrom_pos_mem (fs := .n (valf% «keccak_layer» "sp@1"))
        (cur := .n (valf% «keccak_layer» "cursor@1")) (muB := muB first) (z := zeroV first)
        (prodTab first) 0 p hp
      have hpk : ∀ s ∈ fsPackT (.n p.a) p.fb dsObserve, GoodS rd S w σ s := fun s hs ↦
        hg1 s (List.mem_append_right _ (hk' s (by simp [prodPosT, hs])))
      have hx : p.a < p.fb := by simpa using List.all_eq_true.mp hfb p hp
      exact (fsPack_cells_limb2 hx hpk).1
    · obtain ⟨k', hk'⟩ := prodTFrom_pos_mem (fs := .n (valf% «keccak_layer» "sp@1"))
        (cur := .n (valf% «keccak_layer» "cursor@1")) (muB := muB first) (z := zeroV first)
        (prodTab first) 0 p hp
      have hga : GoodS rd S w σ (.atom (.load (.n (b + j)) (.n (valf% «keccak_layer» "sp@1")) (8 + j))) :=
        hg1 _ (List.mem_append_right _ (hk' _ (by
          interval_cases j <;> simp [prodPosT, hpb, stLoadT])))
      simp only [GoodS, Good] at hga
      rcases hga with h | h
      · exact absurd h (hS0 _ _)
      · rw [h, Digest.rdAt_of_load (hpa j hj)]
        exact capOf_limb2 T j
    · split at hv
      · rename_i h1
        subst h1
        have e := hw rfl
        have hc := scalarCells_limb2 w0 dsObserve
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · rw [show σ (.n (valf% «keccak_layer» "p0")) = _ from congrArg Prod.fst e]; exact hc.1
        · rw [show σ (.n (valf% «keccak_layer» "p1")) = _ from congrArg Prod.snd e]; exact hc.2
      · simp at hv
  have hgK : ∀ a ∈ atomsL (secA1 first ++ sqT first), Good rd S w σ a := fun a ha ↦ by
    rw [mem_atomsL, List.mem_append] at ha
    rcases ha with ha | ha
    · exact hg1 _ ha
    · exact hgS _ ha
  have hK := kecChain_holds hσ hz _ _ hch hbase hgK
  -- the head and the product
  have H1 : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (secA1 first) next kret := by
    refine block_holds hall1 hσ hg1 fun a ha ↦ ?_
    have hok := List.all_eq_true.mp hr1 a ha
    have ham : a ∈ atomsL (secA1 first) := (List.mem_filter.mp ha).1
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
      exact hK ins outs fl (by rw [atomsL_append]; exact List.mem_append_left _ ham)
    | _ => simp [residA1Ok, fsKecB] at hok
  -- the check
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
      exact fun _ ↦ hw rfl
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
  -- the squeeze of `s`
  have HS : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (sqT first) next kret := by
    refine block_holds hallS hσ hgS fun a ha ↦ ?_
    have hok := List.all_eq_true.mp hrS a ha
    have ham : a ∈ atomsL (sqT first) := (List.mem_filter.mp ha).1
    cases a with
    | keccak ins outs fl =>
      left
      exact hK ins outs fl (by rw [atomsL_append]; exact List.mem_append_right _ ham)
    | _ => simp [fsKecB] at hok
  obtain ⟨hsq1, hsq2, hsq3, -⟩ := sqT_holds (C := C) hf hsp hpad (HS (kret := fun _ ↦ True) trivial)
  refine ⟨hprodE, by rw [layerSq]; exact hsq1, by rw [layerSq]; exact hsq2,
    by rw [layerSq]; exact hsq3, hz, fun {next kret} hnx ↦ ?_⟩
  rw [secA2, ← List.append_assoc, holdsList_append, holdsList_append]
  exact H1 (HC (HS hnx))

end
end LeanVM.Guest.B1.VerifySub
