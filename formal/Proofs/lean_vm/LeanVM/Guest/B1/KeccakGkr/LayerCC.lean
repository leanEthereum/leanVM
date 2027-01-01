/-
  LeanVM.Guest.B1.KeccakGkr.LayerCC

  `keccak_layer`'s pack rounds' setup and last record, completely.
-/

module

import LeanVM.Guest.ValRef
public import LeanVM.Guest.B1.KeccakGkr.LayerCBlock
public import LeanVM.Guest.B1.KeccakGkr.LayerT
import LeanVM.Guest.B1.KeccakGkr.LayerSecB
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import LeanVM.Guest.Data.ValNames.«keccak_layer__L1»

/-!
# The pack rounds' setup and the last record, completely

* `packSetup_complete`: with the claim's point pointer in its record, the address of `s`'s run
  (`addrT`, which the frame being memory gives), the first round record in memory, and the
  eight-round and remainder loops' relations, the setup holds.
* `last_complete`: with the last record in memory, `lastT` reads it and holds.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "keccak_layer__L1"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

theorem goodS_mul_lt {d x y : ℕ} (hx : x < d) (hy : y < d)
    (h : GoodS rd S w σ (.atom (.mul (.n d) (.n x) (.n y)))) : σ (.n d) = σ (.n x) * σ (.n y) := by
  simp only [GoodS, Good] at h
  rwa [ite_pos' ⟨hx, hy⟩] at h

set_option maxRecDepth 20000 in
/-- The setup's equations. -/
theorem packSetup_goods {o first : ℕ} (hg : ∀ s ∈ packSetupT o first, GoodS rd S w σ s) :
    Good rd S w σ (.load (.n (o + v% "prev_point")) (.n v% "claim") 2) ∧
    σ (.n (o + v% "rec_cursor~0")) = word 140737488355328 0 ∧
    σ (.n (o + v% "rec_cursor")) = σ (.n v% "cursor@1") * σ (.n (o + v% "rec_cursor~0")) ∧
    σ (.n (o + v% "pack_more~0")) = word 1 0 ∧
    σ (.n (o + v% "pack_more")) = σ (.n (o + v% "pack_more~0")) + σ (.n v% "step_g") ∧
    σ (.n (o + v% "pack_one")) = word 1 0 ∧
    σ (.n (o + v% "rem_rounds")) = σ (.n (o + v% "rounds")) * σ (.n v% "step_g") ∧
    σ (.n (o + v% "rem_prev~0")) = σ (.n v% "step_g") * σ (.n v% "step_g") ∧
    σ (.n (o + v% "rem_prev~1")) = σ (.n (o + v% "rem_prev~0")) * σ (.n (o + v% "rem_prev~0")) ∧
    σ (.n (o + v% "rem_prev~2")) = σ (.n (o + v% "rem_prev~1")) * σ (.n (o + v% "rem_prev~1")) ∧
    σ (.n (o + v% "rem_prev")) = σ (.n (o + v% "prev_point")) * σ (.n (o + v% "rem_prev~2")) ∧
    σ (.n (o + v% "rem_point~0")) = σ (.n v% "step_g") * σ (.n v% "step_g") ∧
    σ (.n (o + v% "rem_point~1")) = σ (.n (o + v% "rem_point~0")) * σ (.n (o + v% "rem_point~0")) ∧
    σ (.n (o + v% "rem_point~2")) = σ (.n (o + v% "rem_point~1")) * σ (.n (o + v% "rem_point~1")) ∧
    σ (.n (o + v% "rem_point")) = σ (.n (o + v% "points")) * σ (.n (o + v% "rem_point~2")) ∧
        σ (.n (o + v% "rem_more~0")) = word 1 0 ∧
    σ (.n (o + v% "rem_more")) = σ (.n (o + v% "rem_more~0")) + σ (.n v% "rem_g") ∧
    σ (.n (o + v% "rem_one")) = word 1 0 := by
  simp only [packSetupT, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hg
  obtain ⟨g1002, -, -, -, -, g1006, g1007, -, -, g1008, g1009, g1010, -, g1011, g1012, g1013, g1014, g1015,
    g1016, g1017, g1018, g1019, g1020, g1021, g1022, -⟩ := hg
  exact ⟨g1002, g1006, goodS_mul_lt (by omega) (by omega) g1007, g1008, g1009, g1010,
    goodS_mul_lt (by omega) (by omega) g1011, goodS_mul_lt (by omega) (by omega) g1012,
    goodS_mul_lt (by omega) (by omega) g1013, goodS_mul_lt (by omega) (by omega) g1014,
    goodS_mul_lt (by omega) (by omega) g1015, goodS_mul_lt (by omega) (by omega) g1016,
    goodS_mul_lt (by omega) (by omega) g1017, goodS_mul_lt (by omega) (by omega) g1018,
    goodS_mul_lt (by omega) (by omega) g1019, g1020, g1021, g1022⟩

set_option maxRecDepth 20000 in
/-- **The pack rounds' setup, completely**: with the claim's point pointer in its record, the
address of `s`'s run, the first round record in memory (its pointer that address, the cursor `47`
words on, the product at `s`), and the two loops' relations, the setup holds. -/
theorem packSetup_complete {o first : ℕ} (hg : ∀ s ∈ packSetupT o first, GoodS rd S w σ s)
    (hS : Atom.load (.n (o + v% "prev_point")) (.n v% "claim") 2 ∉ S) {pp : E}
    (hpp : LoadHolds rd (σ (.n v% "claim")) 2 pp)
    (hA : (Atom.frameAddr (.n (o + v% "s_addr")) (vRun (o + v% "s_run") 13)).Holds rd σ)
    (hrec : RoundRec rd (σ (.n (o + v% "rounds"))) 0 (σ (.n (o + v% "s_addr")))
      (σ (.n v% "cursor@1") * gen ^ 47) (σ (.n (o + v% "prod_s"))))
    (hik : IsInK (1 + σ (.n v% "step_g")))
    (hcall : 1 + σ (.n v% "step_g") ≠ 0 →
      C (packLoopName first) [1, σ (.n v% "step_g"), σ (.n (o + v% "rounds")), pp,
        σ (.n (o + v% "points"))] [])
    (hik' : IsInK (1 + σ (.n v% "rem_g")))
    (hcall' : 1 + σ (.n v% "rem_g") ≠ 0 →
      C (remLoopName first) [1, σ (.n v% "rem_g"),
        σ (.n (o + v% "rounds")) * σ (.n v% "step_g"),
        pp * σ (.n v% "step_g") ^ 8,
        σ (.n (o + v% "points")) * σ (.n v% "step_g") ^ 8] []) :
    σ (.n (o + v% "prev_point")) = pp ∧
      σ (.n (o + v% "rem_rounds")) = σ (.n (o + v% "rounds")) * σ (.n v% "step_g") ∧
      ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList C rd σ (packSetupT o first) next kret := by
  obtain ⟨g1002, e1006, e1007, e1008, e1009, e1010, e1011, e1012, e1013, e1014, e1015, e1016, e1017, e1018,
    e1019, e1020, e1021, e1022⟩ := packSetup_goods hg
  have epp := load_val (w := w) g1002 hS hpp
  obtain ⟨lt, lcur, lcl⟩ := hrec
  have e1009' : σ (.n (o + v% "pack_more")) = 1 + σ (.n v% "step_g") := by
    rw [e1009, e1008, word_one]
  have e1021' : σ (.n (o + v% "rem_more")) = 1 + σ (.n v% "rem_g") := by
    rw [e1021, e1020, word_one]
  refine ⟨epp, e1011, fun {next kret} hn ↦ ?_⟩
  simp only [packSetupT, addrT, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil]
  refine ⟨by rw [epp]; exact hpp, trivial, trivial, hA, lt, e1006, e1007, ?_, ?_, e1008, e1009, e1010,
    by rw [e1009']; exact hik, fun hne ↦ ?_, e1011, e1012, e1013, e1014, e1015, e1016, e1017, e1018, e1019,
    e1020, e1021, e1022, by rw [e1021']; exact hik', fun hne ↦ ?_, hn⟩
  · simpa [krCap, e1007, e1006, gen47] using lcur
  · simpa [krCap] using lcl
  · rw [e1010, word_one, epp]
    exact hcall (by rw [← e1009']; exact hne)
  · have h8 : σ (.n (o + v% "rem_prev~2")) = σ (.n v% "step_g") ^ 8 :=
      gen_pow_eight_of _ _ _ _ e1012 e1013 e1014
    have h8' : σ (.n (o + v% "rem_point~2")) = σ (.n v% "step_g") ^ 8 :=
      gen_pow_eight_of _ _ _ _ e1016 e1017 e1018
    rw [e1022, word_one, e1011, e1015, e1019, h8, h8', epp]
    exact hcall' (by rw [← e1021']; exact hne)

theorem last_kernel {first : ℕ} (hf : first < 2) :
    (lastT (layOff first)).all isAtom = true ∧
      resid (atomsL (lastT (layOff first))) = (List.range 3).map (fun j ↦
        .load (.n (layOff first + v% "last_fs" + j)) (.n (layOff first + v% "last_rec")) (11 * j)) := by
  interval_cases first <;> exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 20000 in
/-- **The last record, completely**: with the record `rounds·step_g·rem_g` in memory, its
pointer, cursor and claim are read, and `lastT` holds. -/
theorem last_complete {first : ℕ} (hf : first < 2) (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ s ∈ lastT (layOff first), GoodS rd S w σ s)
    (hS : ∀ d off, Atom.load d (.n (layOff first + v% "last_rec")) off ∉ S) {tL curL vL : E}
    (hrec : RoundRec rd (σ (.n (layOff first + v% "rem_rounds")) * σ (.n v% "rem_g")) 0
      tL curL vL) :
    σ (.n (layOff first + v% "last_rec")) =
        σ (.n (layOff first + v% "rem_rounds")) * σ (.n v% "rem_g") ∧
      σ (.n (layOff first + v% "last_fs")) = tL ∧ σ (.n (layOff first + v% "last_cursor")) = curL ∧
      σ (.n (layOff first + v% "last_value")) = vL ∧ ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList C rd σ (lastT (layOff first)) next kret := by
  obtain ⟨hall, hr⟩ := last_kernel hf
  have g1023 : σ (.n (layOff first + v% "last_rec")) =
      σ (.n (layOff first + v% "rem_rounds")) * σ (.n v% "rem_g") :=
    good_mul ⟨idx_lt (by unfold layOff; omega), idx_lt (by unfold layOff; omega)⟩
      (show Good rd S w σ (.mul (.n (layOff first + v% "last_rec")) (.n (layOff first + v% "rem_rounds"))
        (.n v% "rem_g")) from
      hg (.atom (.mul (.n (layOff first + v% "last_rec")) (.n (layOff first + v% "rem_rounds"))
        (.n v% "rem_g"))) (by simp [lastT]))
  obtain ⟨lt, lcur, lv⟩ := hrec
  rw [← g1023] at lt lcur lv
  have gl : ∀ j < 3, Good rd S w σ
      (.load (.n (layOff first + v% "last_fs" + j)) (.n (layOff first + v% "last_rec")) (11 * j)) :=
    fun j hj ↦ hg (.atom (.load _ _ _))
      (by
        unfold lastT
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))
  have lt' : LoadHolds rd (σ (.n (layOff first + v% "last_rec"))) (11 * 0) tL := by simpa using lt
  have lcur' : LoadHolds rd (σ (.n (layOff first + v% "last_rec"))) (11 * 1) curL := by
    simpa [krCap] using lcur
  have lv' : LoadHolds rd (σ (.n (layOff first + v% "last_rec"))) (11 * 2) vL := by simpa [krCap] using lv
  refine ⟨g1023, by simpa using load_val (w := w) (gl 0 (by norm_num)) (hS _ _) lt',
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
end LeanVM.Guest.B1.VerifySub
