/-
  LeanVM.Guest.B1.KeccakGkr.VkPFin

  `verify_keccak`'s final check and return, placed: its loads read placed words, its check holds.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkPlace
public import LeanVM.Guest.B1.KeccakGkr.VkPFinK
import LeanVM.Guest.B1.KeccakGkr.LayerW
import LeanVM.Guest.B1.KeccakGkr.Algebra
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.StmtsAppend
import LeanVM.Protocol.Whir.Complete.Tables
import Mathlib.Data.List.GetD

/-!
# The final check, placed

On an honest run `D` placed at `P`, a free reader whose memory holds the placed words:

* `fin_loads`: every load of `vkFinPre` reads a placed word: the slot point, the last claim's
  point, record and buffers (layer `11`'s), the slices, the pack's point, the opening's last
  record, the segment, the weights;
* `fin_ok`: the check's value `3337` is `dot (vkWeights …) slices` (`vkFinA_holds`, `vk_check`),
  the opening's claim `689`, by `D.Ok`; the returned token and cursor.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

public section

/-- `vkFinA` holds on a valuation satisfying its equations whose loads read words in memory and
are not stores. -/
theorem finA_holds_gen {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}
    (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ s ∈ vkFinA, GoodS rd S w σ s)
    (hL : ∀ d p off, Stmt.atom (.load d p off) ∈ vkFinA → Atom.load d p off ∉ S ∧
      ∃ v, LoadHolds rd (σ p) off v) {kret : List E → Prop} :
    Stmt.HoldsList C rd σ vkFinA True kret := by
  refine block_holds vkFinA_atoms hσ hg (fun a ha ↦ Or.inr ?_) trivial
  have hl := List.all_eq_true.mp vkFinA_resid a ha
  have hm := mem_atomsL.mp (List.mem_filter.mp ha).1
  cases a with
  | load d p off =>
    obtain ⟨hS, v, hv⟩ := hL d p off hm
    exact side_load hS hv
  | _ => simp [isLoadB] at hl

theorem vkFinA_sub_pre {s : Stmt} (h : s ∈ vkFinA) : s ∈ vkFinPre := by
  rw [vkFinPre, vkFinT_split, List.dropLast_append_of_ne_nil (by simp [vkFinTail])]
  exact List.mem_append_left _ h

theorem vkFinPre_sub {s : Stmt} (h : s ∈ vkFinPre) : s ∈ vkFinT := List.dropLast_subset _ h

namespace VkData

variable {D : VkData} {P : VkPlace} {rd : Reader}

theorem good_fin {a : Atom} (ha : Stmt.atom a ∈ vkFinT) :
    Good rd vkSt (D.orc P) (D.val P rd) a := by
  have := val_good (D := D) (P := P) (rd := rd) (mem_vkT_fin ha)
    (by simpa using List.all_eq_true.mp vkFinT_noPin _ ha)
  exact this

theorem notSt {d p : V} {off : ℕ} (h : Stmt.atom (.load d p off) ∈ vkFinPre) :
    Atom.load d p off ∉ vkSt := by
  intro hS
  have := List.all_eq_true.mp vkFinPre_noSt _ (mem_atomsL.mpr h)
  rw [show vkSt.contains (Atom.load d p off) = true from List.contains_iff_mem.mpr hS] at this
  simp [isLoadB] at this

theorem ldGood_load {d p : V} {off : ℕ} (hS : Atom.load d p off ∉ vkSt) {b : ℕ} {ws : List E}
    {j : ℕ} (hq : (b, ws) ∈ D.VL P) (hp : D.val P rd p = ptr b * gen ^ j)
    (hl : j + off < ws.length) : D.LdGood P (D.val P rd) (.load d p off) :=
  ⟨_, ldAt_of hq hp hl, fun h ↦ absurd h hS⟩

/-! ## The words placed -/

/-- Record `12`'s words: layer `11`'s next claim. -/
theorem recW_rec (h : D.Ok) {e : ℕ} (he : e < 22) :
    (D.recW P.fs P.rhoE P.wtsE P.fps).getD (264 + e) 0 = (D.outRec 11 (P.lbs 11)).getD e 0 := by
  rw [recW, List.getD_append_right _ _ _ _ (by rw [cw0_length D h]; omega), cw0_length D h,
    show 264 + e - 22 = 22 * 11 + e by omega,
    flatMap_range_getD (fun k ↦ D.outRec k (lb P.fs k (P.fps.getD k 0))) 22
      (fun _ ↦ outRec_length D _ _) 12 11 e (by norm_num) he]
  rfl

theorem rec267 (h : D.Ok) :
    (D.recW P.fs P.rhoE P.wtsE P.fps).getD 267 0 = ptr (P.lbs 11 + (D.τ - 3) + 44) := by
  rw [show 267 = 264 + 3 from rfl, recW_rec h (by norm_num)]
  simp [outRec, LayerData.outW]

theorem rec268 (h : D.Ok) :
    (D.recW P.fs P.rhoE P.wtsE P.fps).getD 268 0 = ptr (P.lbs 11 + (D.τ - 3) + 33) := by
  rw [show 268 = 264 + 4 from rfl, recW_rec h (by norm_num)]
  simp [outRec, LayerData.outW]

/-- Layer `11`'s buffers. -/
theorem lay11 (h : D.Ok) :
    layerBufs (D.layer 11) (firstOf 11) (ptr (P.curE + D.lcur 11)) (P.lbs 11) =
      [(P.lbs 11, (D.layer 11).chs (firstOf 11)),
        (P.lbs 11 + (D.τ - 3), (D.layer 11).recWords (firstOf 11) (ptr (P.curE + D.lcur 11))
          (fun _ ↦ 0)),
        (P.lbs 11 + (D.τ - 3) + 33, (D.layer 11).locPt (firstOf 11)),
        (P.lbs 11 + (D.τ - 3) + 44, (D.layer 11).lanes (firstOf 11)),
        (P.lbs 11 + (D.τ - 3) + 69, (D.layer 11).flips (firstOf 11))] := by
  rw [layerBufs_eq, D.layer_y h (by norm_num)]

theorem mem_chs (h : D.Ok) : (P.lbs 11, (D.layer 11).chs (firstOf 11)) ∈ D.VL P :=
  mem_lay (k := 11) (by norm_num) (by rw [lay11 h]; simp)
theorem mem_locPt (h : D.Ok) :
    (P.lbs 11 + (D.τ - 3) + 33, (D.layer 11).locPt (firstOf 11)) ∈ D.VL P :=
  mem_lay (k := 11) (by norm_num) (by rw [lay11 h]; simp)
theorem mem_lanes (h : D.Ok) :
    (P.lbs 11 + (D.τ - 3) + 44, (D.layer 11).lanes (firstOf 11)) ∈ D.VL P :=
  mem_lay (k := 11) (by norm_num) (by rw [lay11 h]; simp)
theorem mem_flips (h : D.Ok) :
    (P.lbs 11 + (D.τ - 3) + 69, (D.layer 11).flips (firstOf 11)) ∈ D.VL P :=
  mem_lay (k := 11) (by norm_num) (by rw [lay11 h]; simp)

theorem L_point_length (h : D.Ok) : D.L.1.point.length = D.τ - 3 := by
  rw [L_eq h]; exact D.chain_point h le_rfl

theorem chs11_length (h : D.Ok) : ((D.layer 11).chs (firstOf 11)).length = D.τ - 3 := by
  rw [← L_point h]; exact L_point_length h

theorem L_next (h : D.Ok) : D.L.1 = (D.layer 11).next (firstOf 11) := by
  rw [L_eq h, D.layer_succ h (by norm_num : 11 < 12)]

/-- Record `12`'s layout: the last claim's record and buffers. -/
noncomputable def CL12 (D : VkData) (P : VkPlace) : ClaimLay :=
  ⟨D.recB P + 22 * 12, D.outRec 11 (P.lbs 11), P.lbs 11, P.lbs 11 + (D.τ - 3) + 44,
    (D.layer 11).lanes (firstOf 11), P.lbs 11 + (D.τ - 3) + 33, (D.layer 11).locPt (firstOf 11),
    P.lbs 11 + (D.τ - 3) + 69⟩

theorem CL12_ok (h : D.Ok) : (D.CL12 P).Ok 0 D.L.1 (D.τ - 3) := by
  have hc := L_next h
  have hpt := L_point_length h
  have hlocL := locPt_length h (k := 11) (by norm_num)
  have hmu : ((D.layer 11).next (firstOf 11)).mu.length = 16 := keccakInstanceWeights_length _
  rw [hc] at hpt ⊢
  simp only [CL12, ClaimLay.Ok, outRec, LayerData.outW]
  refine ⟨by simp [hmu], hmu, hpt, by simp, by simp, by simp, by simp,
    fun i hi ↦ by simp [show 6 + i = i + 1 + 1 + 1 + 1 + 1 + 1 by omega], ?_⟩
  simp only [show (0 : ℕ) = 1 ↔ False by decide, ↓reduceIte]
  refine ⟨lanesOut_length _ _, by simp, by simp, hlocL, ?_⟩
  simp only [LayerData.next, layerClaim]
  rw [laterWeights]
  exact congrArg keccakLinearTranspose (batch_factor _ hlocL _)

theorem CL12_mem (h : D.Ok) (hm : MemL rd (D.VL P)) : MemL rd ((D.CL12 P).L 0 D.L.1) := by
  have hw := (CL12_ok (P := P) h).2.2.2.2.2.2.2.2.2.2.2.2
  intro q hq
  simp only [ClaimLay.L, CL12, show (0 : ℕ) = 1 ↔ False by decide, ↓reduceIte, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · have hr := memL_entry hm mem_rec
    intro k hk
    rw [outRec_length] at hk
    show LoadHolds rd (ptr (D.recB P + 22 * 12)) k _
    rw [← ptr_gen_pow, loadHolds_mul_gen_pow]
    have := ClaimLay.getD_load hr (k := 22 * 12 + k) (by rw [recW_length h]; omega)
    rwa [recW_rec h hk, List.getD_eq_getElem _ _ (by rw [outRec_length]; exact hk)] at this
  · rw [L_point h]; exact memL_entry hm (mem_chs h)
  · exact memL_entry hm (mem_lanes h)
  · exact memL_entry hm (mem_locPt h)
  · have e : flipsOf D.L.1.weights = (D.layer 11).flips (firstOf 11) := by
      simp only [CL12] at hw
      rw [hw]; rfl
    rw [e]; exact memL_entry hm (mem_flips h)

/-! ## The pointers -/

theorem mem_fin_mul1063 : Stmt.atom (.mul (.n 1063) (.n 670) (.n 12)) ∈ vkFinA := by
  simp only [vkFinA, List.mem_append, List.mem_singleton, true_or, or_true]

theorem mem_fin_ld1168 : Stmt.atom (.load (.n 1168) (.n 69) 268) ∈ vkFinA := by
  simp only [vkFinA, List.mem_append, List.mem_singleton, true_or, or_true]

theorem mem_fin_ld2421 : Stmt.atom (.load (.n 2421) (.n 69) 267) ∈ vkFinA := by
  simp only [vkFinA, List.mem_append, List.mem_cons, true_or, or_true]

theorem v1063 (hd : D.HeadOk P rd) (op : D.OpenOk P rd) :
    D.val P rd (.n 1063) = ptr (P.lbs 11) * gen ^ (D.τ - 4) := by
  have g := good_fin (D := D) (P := P) (rd := rd) (vkFinPre_sub (vkFinA_sub_pre mem_fin_mul1063))
  rw [good_mul ⟨idx_lt (by norm_num), idx_lt (by norm_num)⟩ g, op.v670, hd.v12]

theorem v1168 (h : D.Ok) (hm : MemL rd (D.VL P)) (fi : D.FirstOk P rd) :
    D.val P rd (.n 1168) = ptr (P.lbs 11 + (D.τ - 3) + 33) := by
  have hmem := vkFinA_sub_pre mem_fin_ld1168
  rw [load_val (good_fin (vkFinPre_sub hmem)) (notSt hmem)
    (v := (D.recW P.fs P.rhoE P.wtsE P.fps).getD 268 0) ?_, rec268 h]
  rw [fi.v69]
  exact ClaimLay.getD_load (memL_entry hm mem_rec) (by rw [recW_length h]; norm_num)

theorem v2421 (h : D.Ok) (hm : MemL rd (D.VL P)) (fi : D.FirstOk P rd) :
    D.val P rd (.n 2421) = ptr (P.lbs 11 + (D.τ - 3) + 44) := by
  have hmem := vkFinA_sub_pre mem_fin_ld2421
  rw [load_val (good_fin (vkFinPre_sub hmem)) (notSt hmem)
    (v := (D.recW P.fs P.rhoE P.wtsE P.fps).getD 267 0) ?_, rec267 h]
  rw [fi.v69]
  exact ClaimLay.getD_load (memL_entry hm mem_rec) (by rw [recW_length h]; norm_num)

/-! ## The loads -/

/-- **Every load of the final check reads a placed word.** -/
theorem fin_loads (h : D.Ok) (hm : MemL rd (D.VL P)) (hd : D.HeadOk P rd) (fi : D.FirstOk P rd)
    (op : D.OpenOk P rd) : D.LoadsOk P rd vkFinPre := by
  intro a ha
  have hb := List.all_eq_true.mp vkFinPre_lds a (mem_atomsL.mpr ha)
  have hτ1 := h.1
  have hτ2 := h.2.1
  cases a with
  | load d p off =>
    have hS := notSt ha
    simp only [finLdB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
    rcases hb with (((((((((⟨hp, ho⟩ | ⟨hp, ho⟩) | ⟨hp, ho⟩) | ⟨hp, ho⟩) | ⟨hp, ho⟩) | ⟨hp, ho⟩) |
      ⟨hp, ho⟩) | ⟨hp, ho⟩) | ⟨hp, ho⟩) | ⟨hp, ho⟩)
    · exact ldGood_load hS mem_point (j := D.τ) (by rw [val_idx p, hp, op.v683])
        (by rw [point_length h]; omega)
    · exact ldGood_load hS (mem_chs h) (j := D.τ - 4) (by rw [val_idx p, hp, v1063 hd op])
        (by rw [chs11_length h]; omega)
    · exact ldGood_load hS mem_rec (j := 0) (by rw [val_idx p, hp, fi.v69, pow_zero, mul_one])
        (by rw [recW_length h]; omega)
    · have hsl : D.slices.length = 64 := h.2.2.2.2.2.2.2.1
      exact ldGood_load hS mem_slices (j := 0) (by rw [val_idx p, hp, val_8, pow_zero, mul_one])
        (by rw [hsl]; omega)
    · exact ldGood_load hS (mem_locPt h) (j := 0)
        (by rw [val_idx p, hp, v1168 h hm fi, pow_zero, mul_one])
        (by rw [locPt_length h (by norm_num)]; omega)
    · exact ldGood_load hS mem_point (j := 0) (by rw [val_idx p, hp, val_7, pow_zero, mul_one])
        (by rw [point_length h]; omega)
    · exact ldGood_load hS mem_open (j := 5 * (D.τ - 4)) (by rw [val_idx p, hp, op.v682])
        (by rw [openW_length]; omega)
    · exact ldGood_load hS (mem_lanes h) (j := 0)
        (by rw [val_idx p, hp, v2421 h hm fi, pow_zero, mul_one])
        (by rw [show ((D.layer 11).lanes (firstOf 11)).length = 25 from lanesOut_length _ _]; omega)
    · exact ldGood_load hS mem_rho (j := D.τ) (by rw [val_idx p, hp, hd.v59, ptr_gen_pow])
        (by simp [inst_length h, q, Fs.squeezeN]; omega)
    · exact ldGood_load hS mem_wts (j := 0) (by rw [val_idx p, hp, val_4, pow_zero, mul_one])
        (by rw [List.length_append, h.2.2.2.1, h.2.2.2.2.1]; omega)
  | _ => trivial

/-! ## The check and the return -/

theorem call_ret {f : FnId} {args rets : List V} (hc : (none, f, args, rets) ∈ vkCalls) :
    ∀ v ∈ rets, D.val P rd v = D.orc P v.idx := by
  rw [← vk_calls] at hc
  obtain ⟨s, hs, he⟩ := List.mem_filterMap.mp hc
  cases s with
  | call f' args' rets' =>
    simp only [Main.Stmt.callS, Option.some.injEq, Prod.mk.injEq, true_and] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact val_good (mem_vkPre hs) rfl
  | callIf c f' args' => simp [Main.Stmt.callS] at he
  | _ => simp [Main.Stmt.callS] at he

theorem v688_689 : D.val P rd (.n 688) = D.orc P 688 ∧ D.val P rd (.n 689) = D.orc P 689 := by
  have H := call_ret (D := D) (P := P) (rd := rd)
    (f := plainName 6) (args := [.n 684, .n 685, .n 686, .n 683, .n 9])
    (rets := [.n 687, .n 688, .n 689]) (by simp [vkCalls])
  exact ⟨H _ (by simp), H _ (by simp)⟩

theorem mem_tail {a : Atom} (h : Stmt.atom a ∈ vkFinTail) : Stmt.atom a ∈ vkFinT := by
  rw [vkFinT_split]; exact List.mem_append_right _ h

/-- **The final check and the return.** -/
theorem fin_ok (h : D.Ok) (_hf : rd.free = true) (hm : MemL rd (D.VL P)) (hd : D.HeadOk P rd)
    (fi : D.FirstOk P rd) (op : D.OpenOk P rd) (sl : D.SlicesOk P rd) : D.FinOk P rd := by
  have hτ1 := h.1
  have hτ2 := h.2.1
  have hsl : D.slices.length = 64 := h.2.2.2.2.2.2.2.1
  have hptL := point_length h
  have loads := fin_loads h hm hd fi op
  -- the tail's values
  have g3338 := good_fin (D := D) (P := P) (rd := rd) (mem_tail (a := .copy (.n 3338) (.n 929))
    (by simp [vkFinTail]))
  have g3339 := good_fin (D := D) (P := P) (rd := rd) (mem_tail (a := .const (.n 3339) (word 27 0))
    (by simp [vkFinTail]))
  have g3340 := good_fin (D := D) (P := P) (rd := rd)
    (mem_tail (a := .mul (.n 3340) (.n 688) (.n 3339)) (by simp [vkFinTail]))
  have g3341 := good_fin (D := D) (P := P) (rd := rd) (mem_tail (a := .copy (.n 3341) (.n 3340))
    (by simp [vkFinTail]))
  simp only [Good] at g3338 g3339 g3341
  have e3340 := good_mul ⟨idx_lt (by norm_num), idx_lt (by norm_num)⟩ g3340
  obtain ⟨v688, v689⟩ := v688_689 (D := D) (P := P) (rd := rd)
  refine ⟨loads, ?_, by rw [g3338, sl.v929], ?_⟩
  rotate_left
  · rw [g3341, e3340, g3339, word_g64, v688, orc_688, ptr_gen_pow, ptr_gen_pow, ptr_gen_pow,
      xs_length h]
    exact congrArg ptr (by simp only [lcur]; omega)
  -- the check's value
  obtain ⟨seg, hseg⟩ : ∃ a, D.q.1 = [a] :=
    List.length_eq_one_iff.mp (by simp [q, Fs.squeezeN])
  have hLd : ∀ d p off, Stmt.atom (.load d p off) ∈ vkFinA → Atom.load d p off ∉ vkSt ∧
      ∃ v, LoadHolds rd (D.val P rd p) off v := by
    intro d p off hs
    have hs' := vkFinA_sub_pre hs
    obtain ⟨v, hv, -⟩ := loads _ hs'
    exact ⟨notSt hs', v, ldAt_load hm hv⟩
  have hA := finA_holds_gen (C := fun _ _ _ ↦ True) (S := vkSt) (w := D.orc P) (kret := fun _ ↦ True)
    val_idx (fun s hs ↦ val_good (mem_vkT_fin (vkFinPre_sub (vkFinA_sub_pre hs)))
      (by simpa using List.all_eq_true.mp vkFinT_noPin _ (vkFinPre_sub (vkFinA_sub_pre hs)))) hLd
  have hcr := ClaimLay.claimRec (CL12_ok (P := P) h) (CL12_mem h hm)
  rw [show (D.CL12 P).bclaim = D.recB P + 22 * 12 from rfl, ← ptr_gen_pow, ← fi.v69] at hcr
  have hpR := memL_entry hm (mem_point (D := D) (P := P))
  have hrho := memL_entry hm (mem_rho (D := D) (P := P))
  rw [readsAt_append, inst_length h, hseg] at hrho
  have hwts := memL_entry hm (mem_wts (D := D) (P := P))
  rw [readsAt_append, h.2.2.2.1] at hwts
  have hslR := memL_entry hm (mem_slices (D := D) (P := P))
  obtain ⟨lanes, loc, hlen, hlocL, hw, l2419, l3332, h3337, -⟩ :=
    vkFinA_holds (C := fun _ _ _ ↦ True) (c := D.L.1) (s := fun z ↦ D.slices.getD z 0)
      (zA := D.point.take 4) (sp := D.point.drop D.τ) (r0 := seg) (cs := D.cs) (es := D.es)
      hτ1 hτ2 hd.v12 (by simp [hptL]) (by rw [op.v683]; exact (list_split (by omega) hpR).2) hcr
      (by rw [op.v670, L_point h]; exact memL_entry hm (mem_chs h))
      (fun z hz ↦ by rw [val_8]; exact ClaimLay.getD_load hslR (by omega)) (by simp [hptL])
      (by rw [val_7]; exact (list_split (by omega) hpR).1)
      (by rw [hd.v59, ← ptr_gen_pow]; exact ClaimLay.getD_load (ws := [seg]) hrho.2 (by simp))
      h.2.2.2.1 (by rw [val_4]; exact hwts.1) h.2.2.2.2.1 (by rw [val_4]; exact hwts.2) hA
  -- the opening's last record
  have hOW := memL_entry hm (mem_open (D := D) (P := P))
  have e4 : 4 + (D.τ - 4) = D.τ := by omega
  have r3 := openW_load hOW (j := D.τ - 4) (i := 3) (by omega) (by norm_num)
  have r4 := openW_load hOW (j := D.τ - 4) (i := 4) (by omega) (by norm_num)
  rw [← op.v682] at r3 r4
  rw [loadHolds_unique l2419 r3, loadHolds_unique l3332 r4] at h3337
  simp only [openRec, List.getD_cons_succ, List.getD_cons_zero, e4, run_take h (n := D.τ) (by omega),
    List.take_take, Nat.min_eq_left (by omega : 4 ≤ D.τ)] at h3337
  rw [h3337, v689, orc_689, ← h.2.2.2.2.2.2.2.2, op.v636]
  have e1 : D.inst.take 4 ++ (D.inst.drop 4).take (D.τ - 4) = D.inst := by
    rw [List.take_of_length_le (show (D.inst.drop 4).length ≤ D.τ - 4 by simp [inst_length h])]
    exact List.take_append_drop 4 D.inst
  have e2 : D.point.take 4 ++ (D.point.take D.τ).drop 4 = D.point.take D.τ := by
    conv_rhs => rw [← List.take_append_drop 4 (D.point.take D.τ)]
    rw [List.take_take, Nat.min_eq_left (by omega : 4 ≤ D.τ)]
  rw [← LeanVM.Protocol.Whir.Complete.eqEval_append _ _ _ _ (by simp [inst_length h, hptL]; omega), e1, e2]
  have hc0 : D.c0 = keccakFirstClaim D.inst [seg] (keccakOutputWeights D.cs, D.outv) D.committed := by
    rw [c0, hseg]; rfl
  rw [hc0, vk_check hτ1 (inst_length h) D.inputs D.outv D.committed seg (L_point_length h) hcr.1
    hlocL hw D.g.1 hptL hsl]
  rfl

end VkData

end
end LeanVM.Guest.B1.VerifySub
