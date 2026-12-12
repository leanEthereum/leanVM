/-
  LeanVM.Guest.B1.KeccakGkr.VkCU1

  `verify_keccak` on its layout: the values its head and steps compute.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCN
public import LeanVM.Guest.B1.KeccakGkr.VkCQ
public import LeanVM.Guest.B1.KeccakGkr.VkCF
public import LeanVM.Guest.B1.KeccakGkr.VkCX
import LeanVM.Guest.B1.KeccakGkr.VkChecks
import LeanVM.Guest.B1.KeccakGkr.VkCE
import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Guest.B1.KeccakGkr.FsComplete
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The head and the steps on the layout

On the layout (`Ctx`), with the callees' words in memory, for `σ = D.σA …`:

* `u_w`, `u_mems`: the oracle's buffers and frame runs, the atoms that set them;
* `u_head`: `pack_g`, `step_g`, `rem_g`, the committed word, its `fs_pack` and its cells, the padding run;
* `layer_lin_mem`, `step_rec`: layer `k`'s words in memory, claim `s`'s record;
* `u_step0`, `u_step`: each step's `ι` term and the arguments its call computes; the claims'
  records' pointers are `claims·g^(22 s)` (`u_chain`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The atoms the head and the steps' values come from. -/
theorem u_mems :
    Stmt.atom (.hint (.allocDyn (.n 53) (.n 52))) ∈ vkT ∧ Stmt.atom (.hint (.alloc (.n 92) 286)) ∈ vkT ∧
    addrT step0I (vRun 67 13) ∈ vkT ∧ addrT 679 (vRun 658 13) ∈ vkT ∧
    Stmt.atom (.hint (.bitsExp (.n 13) 5 (.stack [.n 14, .n 15, .n 16, .n 17, .n 18]))) ∈ vkT ∧
    Stmt.atom (.load (.n 167) (.n 56) 0) ∈ vkT ∧ Stmt.atom (.const (.n 168) (word 1 0)) ∈ vkT ∧
    Stmt.atom (.add (.n 169) (.n 168) (.n 167)) ∈ vkT ∧ Stmt.atom (.copy (.n 170) (.n 167)) ∈ vkT := by
  have h : [Stmt.atom (.hint (.allocDyn (.n 53) (.n 52))), .atom (.hint (.alloc (.n 92) 286)),
      addrT step0I (vRun 67 13), addrT 679 (vRun 658 13),
      .atom (.hint (.bitsExp (.n 13) 5 (.stack [.n 14, .n 15, .n 16, .n 17, .n 18]))),
      .atom (.load (.n 167) (.n 56) 0), .atom (.const (.n 168) (word 1 0)),
      .atom (.add (.n 169) (.n 168) (.n 167)), .atom (.copy (.n 170) (.n 167))].all
        (fun t ↦ vkT.any fun s ↦ stmtEqb s t) = true := by
    decide +kernel
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  exact ⟨mem_of_any h.1, mem_of_any h.2.1, mem_of_any h.2.2.1, mem_of_any h.2.2.2.1,
    mem_of_any h.2.2.2.2.1, mem_of_any h.2.2.2.2.2.1, mem_of_any h.2.2.2.2.2.2.1,
    mem_of_any h.2.2.2.2.2.2.2.1, mem_of_any h.2.2.2.2.2.2.2.2⟩

theorem cu_mem_vkT_head {s : Stmt} (hs : s ∈ vkHeadT) : s ∈ vkT := by
  unfold vkT
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ hs)))))

theorem cu_mem_vkT_steps {s : Stmt} (hs : s ∈ vkStepsT) : s ∈ vkT := by
  unfold vkT
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ hs))))

theorem cu_mem_vkT_open {s : Stmt} (hs : s ∈ vkOpenT) : s ∈ vkT := by
  unfold vkT
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs)))

theorem steps_noPin : vkStepsT.all (fun s ↦ !pinB s) = true := by decide +kernel

theorem cu_noPin_steps {s : Stmt} (hs : s ∈ vkStepsT) : pinB s = false := by
  simpa using List.all_eq_true.mp steps_noPin s hs

theorem mem_stepS {s : ℕ} (h1 : 1 ≤ s) (hs : s < 12) {st : Stmt} (h : st ∈ stepS s) : st ∈ vkStepsT := by
  rw [vkStepsT_eq]
  interval_cases s <;>
    repeat (first | exact List.mem_append_right _ h | apply List.mem_append_left)

theorem mem_stepT0 {st : Stmt} (h : st ∈ stepT0) : st ∈ vkStepsT := by
  rw [vkStepsT_eq]
  iterate 11 apply List.mem_append_left
  exact h

theorem take_succ_dropLast {l : List ℕ} {k : ℕ} (hk : k < l.length) :
    (l.take (k + 1)).dropLast = l.take k := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.dropLast_concat]

theorem getD_take_lt {l : List ℕ} {n k : ℕ} (h : k < n) : (l.take n).getD k 0 = l.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ↓reduceIte]

namespace VkData

variable {D : VkData} {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {rd : Reader} {A : VkAt} {fp : ℕ}
  {fps : List ℕ} {outs : List (List E × Main.Layout)} {dems : List Main.Layout}

theorem u_w :
    D.w fs cert fp outs 53 = ptr (vkB53 fs fp) ∧ D.w fs cert fp outs 92 = ptr (D.b92 fs fp) ∧
    D.w fs cert fp outs step0I = ptr (fp + cert fn_idx% «verify_keccak» (.n 67)) ∧
    D.w fs cert fp outs 679 = ptr (fp + cert fn_idx% «verify_keccak» (.n 658)) := by
  simp (config := { decide := true }) [w]

/-- The buffers' bases and the frame runs' addresses. -/
theorem u_bases :
    D.σA fs cert rd A fp outs (.n 53) = ptr (vkB53 fs fp) ∧
    D.σA fs cert rd A fp outs (.n 92) = ptr (D.b92 fs fp) ∧
    D.σA fs cert rd A fp outs (.n step0I) = ptr (fp + cert fn_idx% «verify_keccak» (.n 67)) ∧
    D.σA fs cert rd A fp outs (.n 679) = ptr (fp + cert fn_idx% «verify_keccak» (.n 658)) := by
  obtain ⟨m53, m92, mS, m679, -⟩ := u_mems
  obtain ⟨w54, w84, wS, w668⟩ := u_w (D := D) (fs := fs) (cert := cert) (fp := fp) (outs := outs)
  have eS : D.σA fs cert rd A fp outs (.n step0I) = D.w fs cert fp outs step0I := σA_good mS rfl
  have e679 : D.σA fs cert rd A fp outs (.n 679) = D.w fs cert fp outs 679 := σA_good m679 rfl
  exact ⟨(σA_allocDyn m53).trans w54, (σA_alloc m92).trans w84, eS.trans wS, e679.trans w668⟩

/-! ## The caller's words -/

theorem lin_fs (hc : D.Ctx fs cert κ rd A fp fps outs dems) : ReadsAt rd (ptr A.fsE) (cellsList D.S) :=
  memL_entry hc.lin (by simp [linA, vkLin])

theorem lin_cur (hc : D.Ctx fs cert κ rd A fp fps outs dems) : ReadsAt rd (ptr A.curE) D.xs :=
  memL_entry hc.lin (by simp [linA, vkLin])

theorem lin_rho (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    ReadsAt rd (ptr A.rhoE) (D.chis.take D.τ ++ ((⟨D.S, []⟩ : Fs).squeezeN 1).1) :=
  memL_entry hc.lin (by simp [linA, vkLin])

theorem lin_wts (hc : D.Ctx fs cert κ rd A fp fps outs dems) : ReadsAt rd (ptr A.wtsE) (D.cs ++ D.es) :=
  memL_entry hc.lin (by simp [linA, vkLin])

theorem lin_zv (hc : D.Ctx fs cert κ rd A fp fps outs dems) : ReadsAt rd (ptr A.zvE) D.point :=
  memL_entry hc.lin (by simp [linA, vkLin])

/-! ## The head -/

theorem σA_hσ : ∀ v, D.σA fs cert rd A fp outs v = D.σA fs cert rd A fp outs (.n v.idx) := σA_idx

/-- **The head's values.** -/
theorem u_head (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    D.σA fs cert rd A fp outs (.n 11) = gen ^ (D.τ - 4) ∧
    D.σA fs cert rd A fp outs (.n 27) = gen ^ ((D.τ - 3) / krStep) ∧
    D.σA fs cert rd A fp outs (.n 41) = gen ^ ((D.τ - 3) % krStep) ∧
    D.σA fs cert rd A fp outs (.n 56) = D.σA fs cert rd A fp outs (.n 3) * gen ^ D.τ ∧
    PadRunOk (D.σA fs cert rd A fp outs) 62 ∧ D.σA fs cert rd A fp outs (.n 83) = D.committed ∧
    FsPackOk (D.σA fs cert rd A fp outs) (.n 83) 84 dsObserve ∧
    (D.σA fs cert rd A fp outs (.n 89), D.σA fs cert rd A fp outs (.n 91)) =
      Keccak.scalarCells D.committed dsObserve := by
  obtain ⟨-, -, -, -, mB, -⟩ := u_mems
  obtain ⟨p0, p1, p2, -⟩ := σA_params (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp)
    (outs := outs)
  have hbits : ∀ j < 5, D.σA fs cert rd A fp outs (.n (14 + j)) = bitE ((D.τ - 3).testBit j) := by
    intro j hj
    have hg := σA_good (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp) (outs := outs)
      mB rfl
    have := hg (.n (14 + j)) (by interval_cases j <;> simp)
    rw [this]
    exact w_bits hj
  have hfs : ∀ j < 5, LoadHolds rd (D.σA fs cert rd A fp outs (.n 0)) (8 + j) ((capOf D.S).getD j 0) := by
    rw [p0]; exact ptrAt_of_readsAt (lin_fs hc)
  have hcur : LoadHolds rd (D.σA fs cert rd A fp outs (.n 1)) 0 D.committed := by
    rw [p1]; exact lin_cur hc 0 (by simp [xs])
  obtain ⟨h11, -, h27, h41, h56, hpad, -, -, h83, hp81, -⟩ :=
    vkHead_complete (C := fun _ _ _ ↦ True) (fun s hs hp ↦ σA_good (cu_mem_vkT_head hs) hp) h.1 h.2.1 p2
      hbits hfs hcur
  have gP : ∀ s ∈ fsPackT (.n 83) 84 dsObserve,
      GoodS rd vkSt (D.w fs cert fp outs) (D.σA fs cert rd A fp outs) s := fun s hs ↦ by
    have hm : s ∈ vkRoundsT ++ vkSegT := by simp [vkSegT, fsNextT, hs]
    have hH : s ∈ vkHeadT := by
      unfold vkHeadT
      rcases List.mem_append.mp hm with h' | h'
      · exact List.mem_append_left _ (List.mem_append_right _ h')
      · exact List.mem_append_right _ h'
    exact σA_good (cu_mem_vkT_head hH) (by simpa using List.all_eq_true.mp vkHeadRest_noPin s hm)
  have hcl := fsNext_scalar (b := 83) hp81 (fsPack_cells_limb2 (by simp) gP).1
  rw [h83] at hcl
  exact ⟨h11, h27, h41, h56, hpad, h83, hp81, hcl⟩

/-! ## The callees' words -/

/-- **Layer `k`'s words are in memory.** -/
theorem layer_lin_mem (hc : D.Ctx fs cert κ rd A fp fps outs dems)
    (hl : Main.MemL rd (Kid.lins (D.kidsAt fs cert A fp fps outs dems))) {k : ℕ} (hk : k < 12) :
    Main.MemL rd (layerLin (D.layer k) (firstOf k) (D.CL fs fp A.rhoE A.wtsE (fps.take k) k)
      (layerSp cert fp (fps.take k) k) (A.curE + D.lcur k) (D.b92 fs fp + 22 * (k + 1))
      (fps.getD k 0 + fs (layerName (firstOf k)))) := by
  have hfl : k < fps.length := by rw [hc.fps_len]; omega
  intro q hq
  refine hl q (lins_atAllO_get (D.kidsA fs cert A fp) [] [] [] fps outs dems k
    (by rw [kidsA_length]; omega) hfl (by rw [hc.outs_len]; omega) (by rw [hc.dems_len]; omega) q ?_)
  simp only [List.nil_append, kidsA, kids_layer _ _ _ _ _ _ hk, layKid, take_succ_dropLast hfl,
    lastFp_take hfl]
  exact hq

/-- **Claim `s ≥ 1`'s record**, at `claims·g^(22 s)`. -/
theorem step_rec (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems)
    (hl : Main.MemL rd (Kid.lins (D.kidsAt fs cert A fp fps outs dems))) {s : ℕ} (h1 : 1 ≤ s)
    (hs : s < 12) :
    ClaimRec rd false (D.σA fs cert rd A fp outs (.n 92) * gen ^ (22 * s)) (D.layer s).c (D.τ - 3) := by
  have hm := layer_lin_mem hc hl hs
  have hCL : Main.MemL rd ((D.CL fs fp A.rhoE A.wtsE (fps.take s) s).L (firstOf s) (D.layer s).c) :=
    fun q hq ↦ hm q (by simp only [layerLin, List.mem_append]; exact Or.inr hq)
  have hr := ClaimLay.claimRec (CL_ok h fp A.rhoE A.wtsE (fps.take s) (k := s) (by omega)) hCL
  rw [D.layer_y h (by omega)] at hr
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  rw [u_bases.2.1, ptr_mul_gen_pow]
  simpa [CL, firstOf] using hr

/-! ## The steps -/

/-- **The first step's values**: its `ι` term, and its call's cursor, `y_g` and next record. -/
theorem u_step0 (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    D.σA fs cert rd A fp outs (.n (step0I - 1)) = keccakIota D.τ 0 D.c0 ∧
    D.σA fs cert rd A fp outs (.n (step0I + 1 + 1)) = D.σA fs cert rd A fp outs (.n 1) * gen ∧
    D.σA fs cert rd A fp outs (.n (step0I + 1 + 3)) = gen ^ (D.τ - 3) ∧
    D.σA fs cert rd A fp outs (.n (step0I + 1 + 5)) = D.σA fs cert rd A fp outs (.n 92) * gen ^ (22 * 1) := by
  obtain ⟨h11, -, -, h56, -⟩ := u_head h hc
  obtain ⟨-, -, -, -, -, m167, m168, m169, m170⟩ := u_mems
  obtain ⟨-, -, -, p3, p4, -⟩ := σA_params (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp)
    (outs := outs)
  have gd : ∀ a, Stmt.atom a ∈ vkT → pinB (.atom a) = false →
      Good rd vkSt (D.w fs cert fp outs) (D.σA fs cert rd A fp outs) a := fun a h hp ↦ σA_good h hp
  have hτ1 := h.1
  have hchL := h.2.2.1
  -- the segment `r0` at `rho·g^τ`
  set r0 := (D.q.1).getD 0 0 with hr0
  have hseg : LoadHolds rd (D.σA fs cert rd A fp outs (.n 56)) 0 r0 := by
    rw [h56, p3, loadHolds_mul_gen_pow]
    have := lin_rho hc (D.τ + 0) (by simp [Fs.squeezeN]; omega)
    simpa [List.getElem_append_right, hchL, Nat.min_eq_left hchL, hr0, q, s0, Fs.squeezeN] using this
  have l167 : D.σA fs cert rd A fp outs (.n 167) = r0 :=
    load_val (gd _ m167 rfl) (not_mem_of_noneIn first_st _ (by simp [firstReads])) hseg
  have c168 : D.σA fs cert rd A fp outs (.n 168) = word 1 0 := gd _ m168 rfl
  have a169 : D.σA fs cert rd A fp outs (.n 169) = _ := gd _ m169 rfl
  have p170 : D.σA fs cert rd A fp outs (.n 170) = _ := gd _ m170 rfl
  have hpt : D.c0.point.getD (D.τ - 4) 0 = r0 := by
    have hl : (D.inst.drop 4).length = D.τ - 4 := by simp [inst]; omega
    simp only [c0, keccakFirstClaim]
    rw [List.getD_append_right _ _ _ _ (by rw [hl]), hl, Nat.sub_self]
  have hptL := c0_point h
  have hg0 : D.σA fs cert rd A fp outs (.n 169) = (eqKernel [D.c0.point.getD (D.τ - 4) 0]).getD 0 0 := by
    rw [hpt, (eqKernel1 r0).1, a169, c168, l167, word_one]
  have hg1 : D.σA fs cert rd A fp outs (.n 170) = (eqKernel [D.c0.point.getD (D.τ - 4) 0]).getD 1 0 := by
    rw [hpt, (eqKernel1 r0).2, p170, l167]
  -- the flips and the `ι` term
  have gC : ∀ st ∈ stepCore0, GoodS rd vkSt (D.w fs cert fp outs) (D.σA fs cert rd A fp outs) st :=
    fun st hst ↦ σA_good (cu_mem_vkT_steps (mem_stepT0 (by rw [stepT0_split]; exact List.mem_append_left _ hst)))
      (cu_noPin_steps (mem_stepT0 (by rw [stepT0_split]; exact List.mem_append_left _ hst)))
  have hcs : ReadsAt rd (D.σA fs cert rd A fp outs (.n 4)) D.cs := by
    rw [p4]; exact (readsAt_append.mp (lin_wts hc)).1
  have hw0 : ∀ i < 7, D.c0.weights.getD (2 ^ i - 1) 0 = flip0W D.cs (2 ^ i - 1) * gen ^ (2 ^ i - 1) := by
    intro i hi
    have : 2 ^ i ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [c0, keccakFirstClaim, output]
    exact flip0_eq D.cs (by omega)
  obtain ⟨hF, HF⟩ := flips0_complete (C := fun _ _ _ ↦ True) σA_hσ gC h.2.2.2.1 hcs hw0
  obtain ⟨hio, -⟩ := stepCore0_of_flips (C := fun _ _ _ ↦ True) σA_hσ gC hτ1 hptL hg0 hg1 hF HF
  -- the call's arguments
  have gT : ∀ st ∈ stepTailT 0 (step0I + 1) step0I 0 0 0 (step0I - 1),
      GoodS rd vkSt (D.w fs cert fp outs) (D.σA fs cert rd A fp outs) st := fun st hst ↦ by
    have hm : st ∈ vkStepsT := mem_stepT0 (by
      rw [stepT0_split]; exact List.mem_append_right _ (List.mem_append_right _ hst))
    exact σA_good (cu_mem_vkT_steps hm) (cu_noPin_steps hm)
  obtain ⟨t1, t3, t5, -⟩ := tail0_complete (by have := step_nums0.2.2; omega) gT h11 (by omega)
  exact ⟨hio, t1, t3, t5⟩

/-- **Step `s ≥ 1`'s values**, on the pointers to its claims' records. -/
theorem u_stepK (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems)
    (hl : Main.MemL rd (Kid.lins (D.kidsAt fs cert A fp fps outs dems))) {s : ℕ} (h1 : 1 ≤ s)
    (hs : s < 12) :
    D.σA fs cert rd A fp outs (.n (stepTI s (stepB s) - 1)) = keccakIota D.τ s (D.layer s).c ∧
    D.σA fs cert rd A fp outs (.n (stepTI s (stepB s))) = 0 ∧
    D.σA fs cert rd A fp outs (.n (stepTI s (stepB s) + 1)) = 0 ∧
    D.σA fs cert rd A fp outs (.n (stepTI s (stepB s) + 3)) = gen ^ (D.τ - 3) ∧
    D.σA fs cert rd A fp outs (.n (stepTI s (stepB s) + 5)) =
      D.σA fs cert rd A fp outs (.n (stepArgs s).2.2.1) * gen ^ 22 ∧
    D.σA fs cert rd A fp outs (.n (stepTI s (stepB s) + 7)) =
      D.σA fs cert rd A fp outs (.n (stepArgs s).2.2.2) * gen ^ 22 := by
  obtain ⟨h11, -⟩ := u_head h hc
  obtain ⟨-, -, hcb, hpn, -⟩ := step_nums s h1 hs
  obtain ⟨hio, h0, h1', h3, h5, h7, -⟩ := step_complete h1 hs hcb hpn σA_hσ
    (fun st hst ↦ σA_good (cu_mem_vkT_steps (mem_stepS h1 hs hst)) (cu_noPin_steps (mem_stepS h1 hs hst)))
    h.1 h11 (step_rec h hc hl h1 hs)
  exact ⟨hio, h0, h1', h3, h5, h7⟩

/-- **The claims' records' pointers the steps pass on.** -/
theorem u_chain (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems)
    (hl : Main.MemL rd (Kid.lins (D.kidsAt fs cert A fp fps outs dems))) :
    ∀ s, 1 ≤ s → s < 12 →
      D.σA fs cert rd A fp outs (.n (stepArgs s).2.2.1) =
        D.σA fs cert rd A fp outs (.n 92) * gen ^ (22 * (s - 1)) ∧
      D.σA fs cert rd A fp outs (.n (stepArgs s).2.2.2) = D.σA fs cert rd A fp outs (.n 92) * gen ^ (22 * s)
  | 0, h1, _ => absurd h1 (by norm_num)
  | 1, _, _ => by
    obtain ⟨e92, e262, -⟩ := step_nums0
    obtain ⟨-, -, -, t5⟩ := u_step0 h hc
    refine ⟨by rw [e92]; simp, ?_⟩
    rw [e262]
    exact t5
  | k + 2, h1, hs => by
    obtain ⟨-, -, -, -, hnext⟩ := step_nums (k + 1) (by omega) (by omega)
    obtain ⟨ecb, epn⟩ := hnext (by omega)
    obtain ⟨-, IH⟩ := u_chain h hc hl (k + 1) (by omega) (by omega)
    obtain ⟨-, -, -, -, -, h7⟩ := u_stepK h hc hl (s := k + 1) (by omega) (by omega)
    refine ⟨by rw [ecb, IH, show k + 2 - 1 = k + 1 by omega], ?_⟩
    rw [epn, h7, IH, mul_assoc, ← pow_add, show 22 * (k + 1) + 22 = 22 * (k + 2) by ring]

end VkData

end
end LeanVM.Guest.B1.VerifySub
