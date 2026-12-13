/-
  Guest.Functions.KeccakGkr.LayerCC

  `keccak_layer`'s pack rounds' setup and last record, completely.
-/

module

import Guest.ValRef
import Guest.Data.ValNames.keccak_layer__L
public import Guest.Functions.KeccakGkr.LayerCBlock
public import Guest.Functions.KeccakGkr.LayerT
import Guest.Functions.KeccakGkr.LayerSecB
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The pack rounds' setup and the last record, completely

* `packSetup_complete`: with the claim's point pointer in its record, the address of `s`'s run
  (`addrT`, which the frame being memory gives), the first round record in memory, and the
  eight-round and remainder loops' relations, the setup holds.
* `last_complete`: with the last record in memory, `lastT` reads it and holds.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters
open LeanVM.Guest.Functions.ForwardEval

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

theorem goodS_mul_lt {d x y : ℕ} (hx : x < d) (hy : y < d)
    (h : GoodS rd S w σ (.atom (.mul (.n d) (.n x) (.n y)))) : σ (.n d) = σ (.n x) * σ (.n y) := by
  simp only [GoodS, Good] at h
  rwa [ite_pos' ⟨hx, hy⟩] at h

set_option maxRecDepth 20000 in
/-- The setup's equations. -/
theorem packSetup_goods {o first : ℕ} (hg : ∀ s ∈ packSetupT o first, GoodS rd S w σ s) :
    Good rd S w σ (.load (.n (o + 783)) (.n (valf% «keccak_layer» "claim")) 2) ∧
    σ (.n (o + 787)) = word 281474976710656 0 ∧
    σ (.n (o + 788)) = σ (.n (valf% «keccak_layer» "cursor@1")) * σ (.n (o + 787)) ∧
    σ (.n (o + 789)) = word 1 0 ∧
    σ (.n (o + 790)) = σ (.n (o + 789)) + σ (.n (valf% «keccak_layer» "step_g")) ∧
    σ (.n (o + 791)) = word 1 0 ∧
    σ (.n (o + 792)) = σ (.n (o + 785)) * σ (.n (valf% «keccak_layer» "step_g")) ∧
    σ (.n (o + 793)) = σ (.n (valf% «keccak_layer» "step_g")) * σ (.n (valf% «keccak_layer» "step_g")) ∧
    σ (.n (o + 794)) = σ (.n (o + 793)) * σ (.n (o + 793)) ∧
    σ (.n (o + 795)) = σ (.n (o + 794)) * σ (.n (o + 794)) ∧
    σ (.n (o + 796)) = σ (.n (o + 783)) * σ (.n (o + 795)) ∧
    σ (.n (o + 797)) = σ (.n (valf% «keccak_layer» "step_g")) * σ (.n (valf% «keccak_layer» "step_g")) ∧
    σ (.n (o + 798)) = σ (.n (o + 797)) * σ (.n (o + 797)) ∧
    σ (.n (o + 799)) = σ (.n (o + 798)) * σ (.n (o + 798)) ∧
    σ (.n (o + 800)) = σ (.n (o + 784)) * σ (.n (o + 799)) ∧ σ (.n (o + 801)) = word 1 0 ∧
    σ (.n (o + 802)) = σ (.n (o + 801)) + σ (.n (valf% «keccak_layer» "rem_g")) ∧
    σ (.n (o + 803)) = word 1 0 := by
  simp only [packSetupT, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hg
  obtain ⟨g783, -, -, -, -, g787, g788, -, -, g789, g790, g791, -, g792, g793, g794, g795, g796,
    g797, g798, g799, g800, g801, g802, g803, -⟩ := hg
  exact ⟨g783, g787, goodS_mul_lt (by omega) (by omega) g788, g789, g790, g791,
    goodS_mul_lt (by omega) (by omega) g792, goodS_mul_lt (by omega) (by omega) g793,
    goodS_mul_lt (by omega) (by omega) g794, goodS_mul_lt (by omega) (by omega) g795,
    goodS_mul_lt (by omega) (by omega) g796, goodS_mul_lt (by omega) (by omega) g797,
    goodS_mul_lt (by omega) (by omega) g798, goodS_mul_lt (by omega) (by omega) g799,
    goodS_mul_lt (by omega) (by omega) g800, g801, g802, g803⟩

set_option maxRecDepth 20000 in
/-- **The pack rounds' setup, completely**: with the claim's point pointer in its record, the
address of `s`'s run, the first round record in memory (its pointer that address, the cursor `48`
words on, the product at `s`), and the two loops' relations, the setup holds. -/
theorem packSetup_complete {o first : ℕ} (hg : ∀ s ∈ packSetupT o first, GoodS rd S w σ s)
    (hS : Atom.load (.n (o + 783)) (.n (valf% «keccak_layer» "claim")) 2 ∉ S) {pp : E}
    (hpp : LoadHolds rd (σ (.n (valf% «keccak_layer» "claim"))) 2 pp)
    (hA : (Atom.frameAddr (.n (o + 786)) (vRun (o + 533) 13)).Holds rd σ)
    (hrec : RoundRec rd (σ (.n (o + 785))) 0 (σ (.n (o + 786)))
      (σ (.n (valf% «keccak_layer» "cursor@1")) * gen ^ 48) (σ (.n (o + 782))))
    (hik : IsInK (1 + σ (.n (valf% «keccak_layer» "step_g"))))
    (hcall : 1 + σ (.n (valf% «keccak_layer» "step_g")) ≠ 0 →
      C (packLoopName first) [1, σ (.n (valf% «keccak_layer» "step_g")), σ (.n (o + 785)), pp,
        σ (.n (o + 784)), σ (.n (valf% «keccak_layer» "tabs"))] [])
    (hik' : IsInK (1 + σ (.n (valf% «keccak_layer» "rem_g"))))
    (hcall' : 1 + σ (.n (valf% «keccak_layer» "rem_g")) ≠ 0 →
      C (remLoopName first) [1, σ (.n (valf% «keccak_layer» "rem_g")),
        σ (.n (o + 785)) * σ (.n (valf% «keccak_layer» "step_g")),
        pp * σ (.n (valf% «keccak_layer» "step_g")) ^ 8, σ (.n (valf% «keccak_layer» "tabs")),
        σ (.n (o + 784)) * σ (.n (valf% «keccak_layer» "step_g")) ^ 8] []) :
    σ (.n (o + 783)) = pp ∧
      σ (.n (o + 792)) = σ (.n (o + 785)) * σ (.n (valf% «keccak_layer» "step_g")) ∧
      ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList C rd σ (packSetupT o first) next kret := by
  obtain ⟨g783, e787, e788, e789, e790, e791, e792, e793, e794, e795, e796, e797, e798, e799,
    e800, e801, e802, e803⟩ := packSetup_goods hg
  have epp := load_val (w := w) g783 hS hpp
  obtain ⟨lt, lcur, lcl⟩ := hrec
  have e790' : σ (.n (o + 790)) = 1 + σ (.n (valf% «keccak_layer» "step_g")) := by
    rw [e790, e789, word_one]
  have e802' : σ (.n (o + 802)) = 1 + σ (.n (valf% «keccak_layer» "rem_g")) := by
    rw [e802, e801, word_one]
  refine ⟨epp, e792, fun {next kret} hn ↦ ?_⟩
  simp only [packSetupT, addrT, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil]
  refine ⟨by rw [epp]; exact hpp, trivial, trivial, hA, lt, e787, e788, ?_, ?_, e789, e790, e791,
    by rw [e790']; exact hik, fun hne ↦ ?_, e792, e793, e794, e795, e796, e797, e798, e799, e800,
    e801, e802, e803, by rw [e802']; exact hik', fun hne ↦ ?_, hn⟩
  · simpa [krCap, e788, e787, gen48] using lcur
  · simpa [krCap] using lcl
  · rw [e791, word_one, epp]
    exact hcall (by rw [← e790']; exact hne)
  · have h8 : σ (.n (o + 795)) = σ (.n (valf% «keccak_layer» "step_g")) ^ 8 :=
      gen_pow_eight_of _ _ _ _ e793 e794 e795
    have h8' : σ (.n (o + 799)) = σ (.n (valf% «keccak_layer» "step_g")) ^ 8 :=
      gen_pow_eight_of _ _ _ _ e797 e798 e799
    rw [e803, word_one, e792, e796, e800, h8, h8', epp]
    exact hcall' (by rw [← e802']; exact hne)

theorem last_kernel {first : ℕ} (hf : first < 2) :
    (lastT (layOff first)).all isAtom = true ∧
      resid (atomsL (lastT (layOff first))) = (List.range 3).map (fun j ↦
        .load (.n (layOff first + 805 + j)) (.n (layOff first + 804)) (11 * j)) := by
  interval_cases first <;> exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 20000 in
/-- **The last record, completely**: with the record `rounds·step_g·rem_g` in memory, its
pointer, cursor and claim are read, and `lastT` holds. -/
theorem last_complete {first : ℕ} (hf : first < 2) (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ s ∈ lastT (layOff first), GoodS rd S w σ s)
    (hS : ∀ d off, Atom.load d (.n (layOff first + 804)) off ∉ S) {tL curL vL : E}
    (hrec : RoundRec rd (σ (.n (layOff first + 792)) * σ (.n (valf% «keccak_layer» "rem_g"))) 0
      tL curL vL) :
    σ (.n (layOff first + 804)) =
        σ (.n (layOff first + 792)) * σ (.n (valf% «keccak_layer» "rem_g")) ∧
      σ (.n (layOff first + 805)) = tL ∧ σ (.n (layOff first + 806)) = curL ∧
      σ (.n (layOff first + 807)) = vL ∧ ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList C rd σ (lastT (layOff first)) next kret := by
  obtain ⟨hall, hr⟩ := last_kernel hf
  have g804 : σ (.n (layOff first + 804)) =
      σ (.n (layOff first + 792)) * σ (.n (valf% «keccak_layer» "rem_g")) :=
    good_mul ⟨idx_lt (by unfold layOff; omega), idx_lt (by unfold layOff; omega)⟩
      (show Good rd S w σ (.mul (.n (layOff first + 804)) (.n (layOff first + 792))
        (.n (valf% «keccak_layer» "rem_g"))) from
      hg (.atom (.mul (.n (layOff first + 804)) (.n (layOff first + 792))
        (.n (valf% «keccak_layer» "rem_g")))) (by simp [lastT]))
  obtain ⟨lt, lcur, lv⟩ := hrec
  rw [← g804] at lt lcur lv
  have gl : ∀ j < 3, Good rd S w σ
      (.load (.n (layOff first + 805 + j)) (.n (layOff first + 804)) (11 * j)) :=
    fun j hj ↦ hg (.atom (.load _ _ _))
      (by
        unfold lastT
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))
  have lt' : LoadHolds rd (σ (.n (layOff first + 804))) (11 * 0) tL := by simpa using lt
  have lcur' : LoadHolds rd (σ (.n (layOff first + 804))) (11 * 1) curL := by
    simpa [krCap] using lcur
  have lv' : LoadHolds rd (σ (.n (layOff first + 804))) (11 * 2) vL := by simpa [krCap] using lv
  refine ⟨g804, by simpa using load_val (w := w) (gl 0 (by norm_num)) (hS _ _) lt',
    by simpa using load_val (w := w) (gl 1 (by norm_num)) (hS _ _) lcur',
    by simpa using load_val (w := w) (gl 2 (by norm_num)) (hS _ _) lv', ?_⟩
  refine block_holds hall hσ hg ?_
  rw [hr]
  intro a ha
  right
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  have hj' := List.mem_range.mp hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · exact side_load (hS _ _) lt'
  · exact side_load (hS _ _) lcur'
  · exact side_load (hS _ _) lv'

end
end LeanVM.Guest.Functions.VerifySub
