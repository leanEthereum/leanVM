/-
  LeanVM.Guest.B1.KeccakGkr.VkObl

  `verify_keccak`'s obligation in `completeAt_flatGBE`, from its sections' facts.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkPlace
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.KeccakGkr.VkCW
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B2C.Cells
import LeanVM.Guest.B1.KeccakGkr.FlatGI
import LeanVM.Guest.B1.KeccakGkr.VkBody
import LeanVM.Guest.Memory.Straight
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# `verify_keccak`'s obligation

* `SubIn L q`: the words `q` lie within an entry of `L`: a memory holding `L` holds them, their
  addresses are `L`'s.
* `kid_in`: each callee's words lie within the caller's words, the buffers or an earlier layer's
  buffers (`KidIn`): layer `k`'s stream in the caller's, its claim's record in the claims'
  records, a later claim's point, lanes, local point and flips in the previous layer's buffers.
* `SecsOk`: the six sections' facts (`VkPlace`).
* `vk_oblP`, `vk_obl`: on an honest run whose sections' facts hold on every free reader holding
  the placed words, `completeAt_flatGBE`'s obligation holds for `verify_keccak`: the callees'
  words in memory and in the regions it holds, the honest valuation (`VkData.val`) its
  parameters, its body holding (`vk_holds_of`), its buffers' sizes and bases, its calls (the
  layers' and the plain rounds' returns the oracle's) and its loads (`vk_loadsIn_of`).
* `verify_keccak_completeAtBE_of`: `VkCompleteAtBKE` at `B2C.fs` and `vkBound`, given the sections'
  facts on every honest run (`completeAt_flatGBE`, the callees by `kids_complete`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-! ## Words within an entry -/

/-- The words `q` lie within an entry of `L`. -/
def SubIn (L : Main.Layout) (q : ℕ × List E) : Prop :=
  ∃ b A C, (b, A ++ q.2 ++ C) ∈ L ∧ q.1 = b + A.length

theorem subIn_of_mem {L : Main.Layout} {q : ℕ × List E} (h : q ∈ L) : SubIn L q :=
  ⟨q.1, [], [], by simpa using h, by simp⟩

theorem subIn_infix {L : Main.Layout} {b : ℕ} {ws : List E} (hq : (b, ws) ∈ L) {A B C : List E}
    (he : ws = A ++ B ++ C) {b' : ℕ} (hb : b' = b + A.length) : SubIn L (b', B) :=
  ⟨b, A, C, he ▸ hq, hb⟩

theorem SubIn.mono {L L' : Main.Layout} (hL : ∀ e ∈ L, e ∈ L') {q : ℕ × List E}
    (h : SubIn L q) : SubIn L' q :=
  let ⟨b, A, C, hm, he⟩ := h
  ⟨b, A, C, hL _ hm, he⟩

theorem SubIn.reads {rd : Reader} {L : Main.Layout} (hm : MemL rd L) {q : ℕ × List E}
    (h : SubIn L q) : ReadsAt rd (ptr q.1) q.2 := by
  obtain ⟨b, A, C, hq, he⟩ := h
  have := (Main.readsAt_append'.mp (Main.readsAt_append'.mp (memL_entry hm hq)).1).2
  rwa [ptr_gen_pow, ← he] at this

theorem SubIn.region {L : Main.Layout} {q : ℕ × List E} (h : SubIn L q) {x : ℕ} (h1 : q.1 ≤ x)
    (h2 : x < q.1 + q.2.length) : RegionL L x := by
  obtain ⟨b, A, C, hq, he⟩ := h
  exact ⟨_, hq, by simp only; omega, by simp only [List.length_append]; omega⟩

theorem flatMap_range_infix {α : Type} (f : ℕ → List α) {n k : ℕ} (hk : k < n) :
    (List.range n).flatMap f = (List.range k).flatMap f ++ f k ++
      (List.range (n - (k + 1))).flatMap fun j ↦ f (k + 1 + j) := by
  conv_lhs => rw [show n = k + 1 + (n - (k + 1)) by omega, List.range_add, List.range_succ]
  simp [List.flatMap_append, List.flatMap_map]

theorem flatMap_range_len {α : Type} (f : ℕ → List α) {m : ℕ} (hf : ∀ j, (f j).length = m)
    (k : ℕ) : ((List.range k).flatMap f).length = k * m := by
  simp [List.length_flatMap, hf]

theorem take_getLast {fps : List ℕ} {k : ℕ} (hk : k < fps.length) :
    (fps.take (k + 1)).getLast?.getD 0 = fps.getD k 0 := by
  rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left (by omega), Nat.add_sub_cancel,
    List.getElem?_take]
  simp [List.getD_eq_getElem?_getD]

theorem take_dropLast {fps : List ℕ} {k : ℕ} (hk : k < fps.length) :
    (fps.take (k + 1)).dropLast = fps.take k := by
  rw [List.dropLast_eq_take, List.take_take, List.length_take]
  congr 1
  omega

namespace VkData

variable {D : VkData}

/-! ## The words the callees read -/

/-- **Layer `k`'s words, in the stream** from `lcur k`. -/
theorem xs_layer (h : D.Ok) {k : ℕ} (hk : k < 12) :
    ∃ A C, D.xs = A ++ (D.layer k).xs ++ C ∧ A.length = D.lcur k := by
  have hT := ok_Ts h
  have hc : ∀ T ∈ D.Ts, (ltXs T).length = 84 + 2 * (D.τ - 3) := by
    intro T hT'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT'
    have hi' : i < 12 := by rw [← hT]; exact hi
    have hok := D.layer_ok h hi'
    have e : (D.layer i).xs = ltXs D.Ts[i] := by
      rw [show D.Ts[i] = D.T i by
        simp only [T, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]]
      rfl
    rw [← e, LayerData.xs_length hok.product_len hok.pack_len hok.local_len, D.layer_y h hi'.le]
    omega
  have hk' : k < D.Ts.length := by omega
  have e : D.Ts = D.Ts.take k ++ D.Ts[k] :: D.Ts.drop (k + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have hTk : (D.layer k).xs = ltXs D.Ts[k] := by
    rw [show D.Ts[k] = D.T k by
      simp only [T, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]]
    rfl
  refine ⟨[D.committed] ++ (D.Ts.take k).flatMap ltXs,
    (D.Ts.drop (k + 1)).flatMap ltXs ++ D.ms.flatMap (fun m ↦ [m.1, m.2]) ++ D.slices, ?_, ?_⟩
  · rw [hTk, xs]
    conv_lhs => rw [e]
    simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  · have hl : ((D.Ts.take k).flatMap ltXs).length = k * (84 + 2 * (D.τ - 3)) := by
      rw [List.length_flatMap, List.map_congr_left (fun T hT' ↦ hc T (List.mem_of_mem_take hT')),
        List.map_const', List.sum_replicate, List.length_take, smul_eq_mul, Nat.min_eq_left (by omega)]
    simp only [List.length_append, List.length_singleton, hl, lcur]

/-- **Claim `k + 1`'s record, in the claims' records** from `22 (k + 1)`. -/
theorem recW_out (h : D.Ok) (fs : FnId → ℕ) (rhoE wtsE : ℕ) (fps : List ℕ) {k : ℕ} (hk : k < 12) :
    ∃ A C, D.recW fs rhoE wtsE fps = A ++ D.outRec k (lb fs k (fps.getD k 0)) ++ C ∧
      A.length = 22 * (k + 1) := by
  refine ⟨D.cw0 rhoE wtsE ++ (List.range k).flatMap fun j ↦ D.outRec j (lb fs j (fps.getD j 0)),
    (List.range (12 - (k + 1))).flatMap fun j ↦ D.outRec (k + 1 + j) (lb fs (k + 1 + j)
      (fps.getD (k + 1 + j) 0)), ?_, ?_⟩
  · rw [recW, flatMap_range_infix _ hk]
    simp only [List.append_assoc]
  · rw [List.length_append, cw0_length D h, flatMap_range_len _ (fun j ↦ outRec_length D _ _)]
    ring

variable (D) (P : VkPlace)

/-- **The calls, placed.** -/
noncomputable def kidsP : List KidG :=
  D.kids P.fs P.OB P.curE P.rhoE P.wtsE P.zvE P.slE P.tbE P.stream

/-- Layer `k`'s buffers, placed. -/
noncomputable def layB (k : ℕ) : Main.Layout :=
  layerBufs (D.layer k) (firstOf k) (ptr (P.curE + D.lcur k)) (P.lbs k)

/-- **Where callee `i`'s words lie**: in the caller's words, the buffers or layer `j`'s buffers,
`j < i`. -/
def KidIn (i : ℕ) (q : ℕ × List E) : Prop :=
  SubIn (D.lin P.curE P.rhoE P.wtsE P.zvE P.slE P.tbE) q ∨ SubIn (D.bufs P) q ∨
    ∃ j < i, j < 12 ∧ SubIn (D.layB P j) q

variable {D P}

theorem kidsP_length : (D.kidsP P).length = 15 := by simp [kidsP, kids]

theorem kidsP_lay {i : ℕ} (hi : i < 12) (h' : i < (D.kidsP P).length) :
    (D.kidsP P)[i] = D.layKid P.fs (D.recB P) P.rhoE P.wtsE P.curE P.tbE P.stream i := by
  simp only [kidsP, kids]
  rw [List.getElem_append_left (by simpa using hi)]
  simp [recB]

theorem kidsP_taken {i : ℕ} (h' : i < (D.kidsP P).length) : (D.kidsP P)[i].taken = true := by
  have hm := List.getElem_mem h'
  generalize (D.kidsP P)[i] = k at hm
  simp only [kidsP, kids, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hm
  rcases hm with ⟨s, -, rfl⟩ | rfl | rfl | rfl <;> rfl

theorem rec_mem : (D.recB P, D.recW P.fs P.rhoE P.wtsE P.fps) ∈ D.bufs P := by rw [bufs_eq]; simp

/-- **Claim `k`'s record and buffers**: the first in the claims' records, the caller's
coordinates and weights; a later one in the claims' records and the previous layer's buffers. -/
theorem CL_in (h : D.Ok) (hfl : P.fps.length = 15) {k : ℕ} (hk : k < 12) :
    ∀ q ∈ (D.CLk P.fs (D.recB P) P.rhoE P.wtsE k ((P.fps.take k).getLast?.getD 0)).L (firstOf k)
      (D.layer k).c, D.KidIn P k q := by
  intro q hq
  rcases k with _ | k
  · simp only [CLk, ClaimLay.L, firstOf, ↓reduceIte, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Or.inr (Or.inl (subIn_infix rec_mem (A := [])
        (C := (List.range 12).flatMap fun j ↦ D.outRec j (lb P.fs j (P.fps.getD j 0))) rfl (by simp)))
    · have hil := inst_length h
      have h1 := h.1
      refine Or.inl (subIn_infix (b := P.rhoE) (ws := D.inst ++ D.q.1) (by simp [lin])
        (A := D.inst.take 4) (C := []) ?_ ?_)
      · show _ = _ ++ (D.inst.drop 4 ++ D.q.1) ++ []
        rw [List.append_nil, ← List.append_assoc, List.take_append_drop]
      · simp only [List.length_take]; omega
    · exact Or.inl (subIn_infix (b := P.wtsE) (ws := D.cs ++ D.es) (by simp [lin]) (A := [])
        (C := D.es) (by simp) (by simp))
  · have hk' : k < 12 := by omega
    have hy := D.layer_y h hk'.le
    have hlast : (P.fps.take (k + 1)).getLast?.getD 0 = P.fps.getD k 0 := take_getLast (by omega)
    have hc := layer_succ_c h hk'
    have hw := (CLk_ok h P.fs (D.recB P) P.rhoE P.wtsE (k := k + 1) hk
      ((P.fps.take (k + 1)).getLast?.getD 0)).2.2.2.2.2.2.2.2
    simp only [CLk, show firstOf (k + 1) = 0 from rfl, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte,
      hlast] at hw
    simp only [CLk, ClaimLay.L, show firstOf (k + 1) = 0 from rfl, show (0 : ℕ) ≠ 1 by decide,
      ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hlast] at hq
    have lay : ∀ {q}, q ∈ D.layB P k → D.KidIn P (k + 1) q :=
      fun hq ↦ Or.inr (Or.inr ⟨k, by omega, hk', subIn_of_mem hq⟩)
    have hL : D.layB P k = [(P.lbs k, (D.layer k).chs (firstOf k)),
        (P.lbs k + (D.τ - 3), (D.layer k).recWords (firstOf k) (ptr (P.curE + D.lcur k)) fun _ ↦ 0),
        (P.lbs k + (D.τ - 3) + 33, (D.layer k).locPt (firstOf k)),
        (P.lbs k + (D.τ - 3) + 44, (D.layer k).lanes (firstOf k)),
        (P.lbs k + (D.τ - 3) + 69, (D.layer k).flips (firstOf k))] := by
      rw [layB, layerBufs_eq, hy]
    rcases hq with (rfl | rfl | rfl) | rfl | rfl
    · obtain ⟨A, C, he, hA⟩ := recW_out h P.fs P.rhoE P.wtsE P.fps hk'
      exact Or.inr (Or.inl (subIn_infix rec_mem he (by rw [hA])))
    · rw [hc, show ((D.layer k).next (firstOf k)).point = (D.layer k).chs (firstOf k) from rfl]
      exact lay (by rw [hL]; simp [VkPlace.lbs])
    · exact lay (by rw [hL]; simp [VkPlace.lbs])
    · exact lay (by rw [hL]; simp [VkPlace.lbs])
    · rw [hw.2.2.2.2]
      exact lay (by rw [hL]; simp [VkPlace.lbs, LayerData.flips])

/-- **Layer `k`'s words**: its next claim's record in the claims' records, its stream in the
caller's, its claim's layout (`CL_in`), the window tables. -/
theorem layKid_in (h : D.Ok) (hfl : P.fps.length = 15) {k : ℕ} (hk : k < 12) :
    ∀ q ∈ (D.layKid P.fs (D.recB P) P.rhoE P.wtsE P.curE P.tbE P.stream k).Lin
      (P.fps.take (k + 1)), D.KidIn P k q := by
  have hy := D.layer_y h hk.le
  have hlast : (P.fps.take (k + 1)).getLast?.getD 0 = P.fps.getD k 0 := take_getLast (by omega)
  have hdl : (P.fps.take (k + 1)).dropLast = P.fps.take k := take_dropLast (by omega)
  intro q hq
  simp only [layKid, hlast, hdl, layerLin, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with ((rfl | rfl) | hq) | rfl
  · obtain ⟨A, C, he, hA⟩ := recW_out h P.fs P.rhoE P.wtsE P.fps hk
    have e : (D.layer k).outW (firstOf k) (ptr (lb P.fs k (P.fps.getD k 0)))
        (ptr (lb P.fs k (P.fps.getD k 0) + (D.layer k).y + 44))
        (ptr (lb P.fs k (P.fps.getD k 0) + (D.layer k).y + 33))
        (ptr (lb P.fs k (P.fps.getD k 0) + (D.layer k).y + 69)) =
        D.outRec k (lb P.fs k (P.fps.getD k 0)) := by
      rw [hy]; rfl
    rw [e]
    exact Or.inr (Or.inl (subIn_infix rec_mem he (by rw [hA])))
  · obtain ⟨A, C, he, hA⟩ := xs_layer h hk
    exact Or.inl (subIn_infix (b := P.curE) (ws := D.xs) (by simp [lin]) he (by rw [hA]))
  · exact CL_in h hfl hk q hq
  · exact Or.inl (subIn_of_mem (by simp [lin]))

theorem kidsP_12 (h' : 12 < (D.kidsP P).length) :
    (D.kidsP P)[12] = D.plain4K P.curE P.rhoE P.wtsE P.zvE P.slE P.tbE := by
  simp [kidsP, kids]

theorem kidsP_13 (h' : 13 < (D.kidsP P).length) :
    (D.kidsP P)[13] = D.loop0K P.fs P.OB P.curE P.rhoE P.zvE P.tbE := by
  simp [kidsP, kids]

theorem kidsP_14 (h' : 14 < (D.kidsP P).length) :
    (D.kidsP P)[14] = D.plain6K P.curE P.rhoE P.wtsE P.zvE P.slE P.tbE := by
  simp [kidsP, kids]

/-- **Callee `i`'s words lie where `KidIn` says.** -/
theorem kid_in (h : D.Ok) (hfl : P.fps.length = 15) (i : ℕ) (hi : i < (D.kidsP P).length) :
    ∀ q ∈ (D.kidsP P)[i].Lin (P.fps.take (i + 1)), D.KidIn P i q := by
  have hkl := kidsP_length (D := D) (P := P)
  rcases Nat.lt_or_ge i 12 with h12 | h12
  · rw [kidsP_lay h12]; exact layKid_in h hfl h12
  · obtain rfl | rfl | rfl : i = 12 ∨ i = 13 ∨ i = 14 := by omega
    · rw [kidsP_12]; exact fun q hq ↦ Or.inl (subIn_of_mem hq)
    · rw [kidsP_13]
      intro q hq
      have hg : (P.fps.take (13 + 1)).dropLast.getD 11 0 = P.fps.getD 11 0 := by
        rw [take_dropLast (by omega)]
        simp [List.getD_eq_getElem?_getD]
      simp only [loop0K, hg, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl (subIn_of_mem (by rw [bufs_eq]; simp)))
      · exact Or.inl (subIn_of_mem (by simp [lin]))
      · exact Or.inl (subIn_of_mem (by simp [lin]))
      · exact Or.inl (subIn_of_mem (by simp [lin]))
      · exact Or.inr (Or.inr ⟨11, by omega, by omega, subIn_of_mem (by
          simp [layB, layerBufs_eq, VkPlace.lbs])⟩)
    · rw [kidsP_14]; exact fun q hq ↦ Or.inl (subIn_of_mem hq)

/-- Callee `i`'s words in a memory holding the placed words. -/
theorem KidIn.reads {rd : Reader} (hm : MemL rd (D.VL P)) {i : ℕ} {q : ℕ × List E}
    (h : D.KidIn P i q) : ReadsAt rd (ptr q.1) q.2 := by
  rcases h with h | h | ⟨j, -, hj, h⟩
  · exact (h.mono fun _ ↦ mem_lin).reads hm
  · exact (h.mono fun _ ↦ mem_bufs).reads hm
  · exact (h.mono fun _ ↦ mem_lay hj).reads hm

/-- **The placed words in memory**: the caller's, the buffers, the layers' returned buffers. -/
theorem memL_VL {rd : Reader} (hB : MemL rd (D.bufs P))
    (hLin : MemL rd (D.lin P.curE P.rhoE P.wtsE P.zvE P.slE P.tbE))
    (hL : ∀ k < 12, MemL rd (D.layB P k)) : MemL rd (D.VL P) := by
  intro q hq
  simp only [VL, List.mem_append] at hq
  rcases hq with (hq | hq) | hq
  · exact hLin q hq
  · exact hB q hq
  · obtain ⟨k, hk, hq⟩ := List.mem_flatMap.mp hq
    exact hL k (List.mem_range.mp hk) q hq

/-! ## The calls -/

variable {rd : Reader}

/-- **A call's returns are the oracle's.** -/
theorem val_callRet {f : FnId} {args rets : List V} (hc : (none, f, args, rets) ∈ vkCalls) {r : ℕ}
    (hv : V.n r ∈ rets) : D.val P rd (.n r) = D.orc P r := by
  rw [← vk_calls] at hc
  obtain ⟨s, hs, hsc⟩ := List.mem_filterMap.mp hc
  cases s with
  | call f' args' rets' =>
    simp only [Main.Stmt.callS, Option.some.injEq, Prod.mk.injEq] at hsc
    obtain ⟨-, -, -, rfl⟩ := hsc
    have g : GoodS rd vkSt (D.orc P) (D.val P rd) (.call f' args' rets') :=
      val_good (mem_vkPre hs) rfl
    exact g _ hv
  | callIf c f' args' => simp [Main.Stmt.callS] at hsc
  | _ => simp [Main.Stmt.callS] at hsc

theorem vk_callSF (σ : Val) : vkPre.filterMap (Stmt.callSF σ) = vkCalls := by
  rw [← vk_calls]
  refine List.filterMap_congr fun s hs ↦ ?_
  have h := List.all_eq_true.mp vkPre_flat.2 s hs
  cases s with
  | dispatch => simp [vkNoDispB] at h
  | _ => rfl

theorem vkCalls_length : vkCalls.length = 15 := by simp [vkCalls]

theorem vkCalls_lay {i : ℕ} (hi : i < 12) (h' : i < vkCalls.length) :
    vkCalls[i] = (none, layerName (firstOf i), stepArgs i, stepRets i) := by
  simp only [vkCalls]
  rw [List.getElem_append_left (by simpa using hi)]
  simp

theorem vkCalls_12 (h' : 12 < vkCalls.length) :
    vkCalls[12] = (none, plainName 4, [.n 638, .n 635, .n 643, .n 7, .n 9], [.n 644, .n 645, .n 646]) := by
  simp [vkCalls]

theorem vkCalls_13 (h' : 13 < vkCalls.length) :
    vkCalls[13] = (some (.n 673), fn_idx% «verify_keccak_loop0»,
      [.n 674, .n 12, .n 54, .n 9, .n 676, .n 670, .n 678], []) := by
  simp [vkCalls]

theorem vkCalls_14 (h' : 14 < vkCalls.length) :
    vkCalls[14] = (none, plainName 6, [.n 684, .n 685, .n 686, .n 683, .n 9], [.n 687, .n 688, .n 689]) := by
  simp [vkCalls]

theorem orc_tok {i : ℕ} (hi : i < 12) : D.orc P (curRets.getD i 0 - 1) = 0 := by
  interval_cases i <;> simp [orc, curRets]

/-- Layer `k` returns the cursor past its words. -/
theorem lay_cur (h : D.Ok) {k : ℕ} (hk : k < 12) :
    ptr (P.curE + D.lcur k) * gen ^ (D.layer k).xs.length = ptr (P.curE + D.lcur (k + 1)) := by
  have hok := D.layer_ok h hk
  rw [ptr_gen_pow, LayerData.xs_length hok.product_len hok.pack_len hok.local_len,
    D.layer_y h hk.le]
  congr 1
  simp only [lcur]
  ring

/-! ## The obligation -/

/-- **The six sections' facts.** -/
structure SecsOk (D : VkData) (P : VkPlace) (rd : Reader) : Prop where
  hd : D.HeadOk P rd
  fi : D.FirstOk P rd
  st : D.StepsOk P rd
  op : D.OpenOk P rd
  sl : D.SlicesOk P rd
  fn : D.FinOk P rd

theorem vk_allocs : vkPre.filterMap Main.Stmt.allocSz =
    [(.n 54, .inr (.n 53)), (.n 69, .inl 286), (.n 73, .inl 30), (.n 144, .inl 2)] := by
  decide +kernel

/-- **`completeAt_flatGBE`'s obligation for `verify_keccak`, placed at `P`**, on an honest run
whose sections' facts hold once the memory holds the placed words. -/
theorem vk_oblP (h : D.Ok) (P : VkPlace) (outs : List (List E × Main.Layout))
    (hfl : P.fps.length = (D.kidsP P).length)
    (hout : OutsOk (atAllG [] (D.kidsP P) P.fps) outs) (rd : Reader) (hf : rd.free = true)
    (hB : MemL rd (D.bufs P)) (hLin : MemL rd (D.lin P.curE P.rhoE P.wtsE P.zvE P.slE P.tbE))
    (hto : MemL rd (takenOuts (atAllG [] (D.kidsP P) P.fps) outs))
    (hS : MemL rd (D.VL P) → D.SecsOk P rd) :
    MemL rd (Kid.lins (atAllG [] (D.kidsP P) P.fps)) ∧
    RegionsOk (fun i ↦ RegionL (D.lin P.curE P.rhoE P.wtsE P.zvE P.slE P.tbE) i ∨
        RegionL (D.bufs P) i) (fun _ ↦ False) (atAllG [] (D.kidsP P) P.fps) outs ∧
    ∃ σ : Val, (fn% «verify_keccak»).params.map σ = D.args' P ∧ (∀ s ∈ vkPre, DispOk σ s) ∧
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (fn% «verify_keccak»).body False
        (fun r ↦ r = [P.tok, ptr P.curE * gen ^ D.xs.length]) ∧
      (vkPre.filterMap Main.Stmt.allocSz).map (fun x ↦ x.2.elim id fun s ↦ logG (σ s)) = D.sizes ∧
      ((vkPre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
        (bases P.OB D.sizes).map (fun b ↦ ofK (addressOfIndex b)) ∧
      CallsMatch σ ((vkPre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ))
        (atAllG [] (D.kidsP P) P.fps) outs ∧
      ∀ q ∈ vkPre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 =
          addressOfIndex i ∧
        (RegionL (D.lin P.curE P.rhoE P.wtsE P.zvE P.slE P.tbE) i ∨ RegionL (D.bufs P) i ∨
          outRegion (atAllG [] (D.kidsP P) P.fps) outs i) := by
  have hτ1 := h.1
  have hτ2 := h.2.1
  have hkl : (D.kidsP P).length = 15 := kidsP_length
  have hfl' : P.fps.length = 15 := hfl.trans hkl
  have hksl : (atAllG [] (D.kidsP P) P.fps).length = 15 := by rw [atAllG_length, hkl, hfl']; rfl
  obtain ⟨hol, hoi⟩ := outsOk_getElem hout
  have hol' : outs.length = 15 := hol.trans hksl
  have hkI : ∀ i (hi : i < (atAllG [] (D.kidsP P) P.fps).length),
      (atAllG [] (D.kidsP P) P.fps)[i] = ⟨((D.kidsP P)[i]'(by omega)).f,
        ((D.kidsP P)[i]'(by omega)).taken, ((D.kidsP P)[i]'(by omega)).args (P.fps.take i),
        ((D.kidsP P)[i]'(by omega)).Lin (P.fps.take (i + 1)),
        ((D.kidsP P)[i]'(by omega)).Out (P.fps.take (i + 1))⟩ := by
    intro i hi
    rw [atAllG_getElem]
    simp only [List.nil_append]
  have hkt : ∀ i (hi : i < (atAllG [] (D.kidsP P) P.fps).length),
      (atAllG [] (D.kidsP P) P.fps)[i].taken = true := fun i hi ↦ by
    rw [hkI i hi]; exact kidsP_taken _
  -- the layers' returned buffers
  have hlayO : ∀ k (hk : k < 12) (h2 : k < outs.length), outs[k].2 = D.layB P k := by
    intro k hk h2
    have := hoi k (by omega) h2 (hkt k (by omega))
    rw [hkI k (by omega), kidsP_lay hk] at this
    obtain ⟨-, hb⟩ := this
    rw [hb, take_getLast (by omega)]
    rfl
  have hVL : MemL rd (D.VL P) := memL_VL hB hLin fun k hk ↦ by
    have := memL_takenOuts hto k (by omega) (by omega) (hkt k (by omega))
    rwa [hlayO k hk (by omega)] at this
  obtain ⟨hd, fi, st, op, sl, fo⟩ := hS hVL
  have hL := loadsOk_pre D P rd hd fi st op sl fo
  refine ⟨memL_lins_of fun i hi ↦ ?_, regionsOk_ofI fun i hi ht x hx ↦ ?_, D.val P rd, ?_,
    vkPre_disp _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hkI i hi]
    exact fun q hq ↦ (kid_in h hfl' i (by omega) q hq).reads hVL
  · rw [hkI i hi] at hx
    obtain ⟨q, hq, h1, h2⟩ := hx
    rcases kid_in h hfl' i (by omega) q hq with hs | hs | ⟨j, hji, hj, hs⟩
    · exact Or.inl (Or.inl (hs.region h1 h2))
    · exact Or.inl (Or.inr (hs.region h1 h2))
    · refine Or.inr (Or.inr ⟨j, by omega, by omega, hji, hkt j (by omega), ?_⟩)
      rw [hlayO j hj (by omega)]
      exact hs.region h1 h2
  · -- the parameters
    rw [show (fn% «verify_keccak»).params = (List.range 11).map V.n from rfl, List.map_map]
    apply List.ext_getElem (by simp [args'_length])
    intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range, Function.comp_apply, val_param h1,
      List.getD_eq_getElem _ _ h2]
  · -- the body
    rw [vk_body]
    exact vk_holds_of hVL hf hL hd.chk fo.chk op.inK673 (by rw [fo.v3338, fo.v3341])
  · -- the buffers' sizes
    rw [vk_allocs]
    simp only [List.map_cons, List.map_nil, Sum.elim_inl, Sum.elim_inr, id_eq]
    rw [hd.v53, logG_gen_pow (by omega)]
    rfl
  · -- the buffers' bases
    rw [vk_allocs]
    simp only [List.map_cons, List.map_nil]
    rw [hd.v54, fi.v69, fi.v73, fi.v144]
    simp [sizes, bases, recB, Nat.add_assoc]
  · -- the calls
    rw [vk_callSF]
    refine callsMatch_ofI (by rw [List.length_map, vkCalls_length, hksl]) (hol) fun i h1 hc ho ↦ ?_
    rw [List.getElem_map, hkI i h1]
    rcases Nat.lt_or_ge i 12 with hi | hi
    · rw [vkCalls_lay hi, kidsP_lay hi]
      refine ⟨rfl, rfl, fun _ ↦ ⟨st.args i hi, ?_⟩⟩
      have hO := hoi i h1 ho (hkt i h1)
      rw [hkI i h1, kidsP_lay hi] at hO
      obtain ⟨hO1, -⟩ := hO
      have hmem : (none, layerName (firstOf i), stepArgs i, stepRets i) ∈ vkCalls := by
        rw [← vkCalls_lay hi (by rw [vkCalls_length]; omega)]; exact List.getElem_mem _
      show (stepRets i).map (D.val P rd) = _
      rw [hO1, stepRets, List.map_cons, List.map_cons, List.map_nil,
        val_callRet (r := curRets.getD i 0 - 1) hmem (by simp [stepRets]),
        val_callRet (r := curRets.getD i 0) hmem (by simp [stepRets]), orc_tok hi, orc_curRet D P hi,
        lay_cur h hi]
    · obtain rfl | rfl | rfl : i = 12 ∨ i = 13 ∨ i = 14 := by omega
      · have hO := hoi 12 h1 ho (hkt 12 h1)
        rw [hkI 12 h1, kidsP_12] at hO
        obtain ⟨hO1, -⟩ := hO
        have hmem : (none, plainName 4, [V.n 638, .n 635, .n 643, .n 7, .n 9],
            [V.n 644, .n 645, .n 646]) ∈ vkCalls := by simp [vkCalls]
        rw [kidsP_12, vkCalls_12]
        refine ⟨rfl, rfl, fun _ ↦ ⟨op.plain4, ?_⟩⟩
        show [V.n 644, .n 645, .n 646].map (D.val P rd) = _
        rw [hO1, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
          val_callRet (r := 644) hmem (by simp), val_callRet (r := 645) hmem (by simp),
          val_callRet (r := 646) hmem (by simp), orc_645, orc_646,
          orc_zero D P (i := 644) (by omega) (by decide) (by decide)]
      · have hO := hoi 13 h1 ho (hkt 13 h1)
        rw [hkI 13 h1, kidsP_13] at hO
        obtain ⟨hO1, -⟩ := hO
        rw [kidsP_13, vkCalls_13]
        refine ⟨rfl, by simp [Main.mkCall, op.ne673, loop0K], fun _ ↦ ⟨?_, ?_⟩⟩
        · show [V.n 674, .n 12, .n 54, .n 9, .n 676, .n 670, .n 678].map (D.val P rd) = _
          rw [op.loop]
          simp [loop0K, VkPlace.lbs, List.getD_eq_getElem?_getD]
        · simp [hO1, Main.mkCall]
      · have hO := hoi 14 h1 ho (hkt 14 h1)
        rw [hkI 14 h1, kidsP_14] at hO
        obtain ⟨hO1, -⟩ := hO
        have hmem : (none, plainName 6, [V.n 684, .n 685, .n 686, .n 683, .n 9],
            [V.n 687, .n 688, .n 689]) ∈ vkCalls := by simp [vkCalls]
        rw [kidsP_14, vkCalls_14]
        refine ⟨rfl, rfl, fun _ ↦ ⟨op.plain6, ?_⟩⟩
        show [V.n 687, .n 688, .n 689].map (D.val P rd) = _
        rw [hO1, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
          val_callRet (r := 687) hmem (by simp), val_callRet (r := 688) hmem (by simp),
          val_callRet (r := 689) hmem (by simp), orc_688, orc_689,
          orc_zero D P (i := 687) (by omega) (by decide) (by decide)]
  · -- the loads
    intro q hq
    obtain ⟨i, hi, e, he, h1, h2⟩ := vk_loadsIn_of hL q hq
    refine ⟨i, hi, ?_⟩
    simp only [VL, List.mem_append] at he
    rcases he with (he | he) | he
    · exact Or.inl ⟨e, he, h1, h2⟩
    · exact Or.inr (Or.inl ⟨e, he, h1, h2⟩)
    · obtain ⟨k, hk, he⟩ := List.mem_flatMap.mp he
      have hk := List.mem_range.mp hk
      refine Or.inr (Or.inr (outRegion_ofI k (by omega) (by omega) (hkt k (by omega)) ?_))
      rw [hlayO k hk (by omega)]
      exact ⟨e, he, h1, h2⟩

/-- **`completeAt_flatGBE`'s obligation for `verify_keccak`**: its buffers at
`fp + fs verify_keccak`, its callees at `fps`, on an honest run whose sections' facts hold on every
free reader holding the placed words. -/
theorem vk_obl (h : D.Ok) (fs : FnId → ℕ) (curE rhoE wtsE zvE slE tbE : ℕ) (fs0 stream tok : E)
    (hS : ∀ (P : VkPlace) (rd : Reader), rd.free = true → MemL rd (D.VL P) → D.SecsOk P rd)
    {κ : ℕ} (fp : ℕ) (fps : List ℕ) (outs : List (List E × Main.Layout))
    (hlen : fps.length =
      (D.kids fs (fp + fs fn_idx% «verify_keccak») curE rhoE wtsE zvE slE tbE stream).length)
    (hout : OutsOk (atAllG [] (D.kids fs (fp + fs fn_idx% «verify_keccak») curE rhoE wtsE zvE slE
      tbE stream) fps) outs)
    (rd : Reader) (hlow : LowDef κ rd)
    (hB : MemL rd (bufL (fp + fs fn_idx% «verify_keccak») D.sizes (D.own fs curE rhoE wtsE fps)))
    (hLin : MemL rd (D.lin curE rhoE wtsE zvE slE tbE))
    (hto : MemL rd (takenOuts (atAllG [] (D.kids fs (fp + fs fn_idx% «verify_keccak») curE rhoE
      wtsE zvE slE tbE stream) fps) outs)) :
    MemL rd (Kid.lins (atAllG [] (D.kids fs (fp + fs fn_idx% «verify_keccak») curE rhoE wtsE zvE
      slE tbE stream) fps)) ∧
    RegionsOk (fun i ↦ RegionL (D.lin curE rhoE wtsE zvE slE tbE) i ∨
        RegionL (bufL (fp + fs fn_idx% «verify_keccak») D.sizes (D.own fs curE rhoE wtsE fps)) i)
      (fun _ ↦ False) (atAllG [] (D.kids fs (fp + fs fn_idx% «verify_keccak») curE rhoE wtsE zvE
        slE tbE stream) fps) outs ∧
    ∃ σ : Val, (fn% «verify_keccak»).params.map σ =
        D.args fs0 stream curE rhoE wtsE zvE slE tbE ∧ (∀ s ∈ vkPre, DispOk σ s) ∧
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (fn% «verify_keccak»).body False
        (fun r ↦ r = [tok, ptr curE * gen ^ D.xs.length]) ∧
      (vkPre.filterMap Main.Stmt.allocSz).map (fun x ↦ x.2.elim id fun s ↦ logG (σ s)) = D.sizes ∧
      ((vkPre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
        (bases (fp + fs fn_idx% «verify_keccak») D.sizes).map (fun b ↦ ofK (addressOfIndex b)) ∧
      CallsMatch σ ((vkPre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ))
        (atAllG [] (D.kids fs (fp + fs fn_idx% «verify_keccak») curE rhoE wtsE zvE slE tbE stream)
          fps) outs ∧
      ∀ q ∈ vkPre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 =
          addressOfIndex i ∧
        (RegionL (D.lin curE rhoE wtsE zvE slE tbE) i ∨
          RegionL (bufL (fp + fs fn_idx% «verify_keccak») D.sizes (D.own fs curE rhoE wtsE fps)) i ∨
          outRegion (atAllG [] (D.kids fs (fp + fs fn_idx% «verify_keccak») curE rhoE wtsE zvE slE
            tbE stream) fps) outs i) :=
  vk_oblP h ⟨fs, fp + fs fn_idx% «verify_keccak», curE, rhoE, wtsE, zvE, slE, tbE, fs0, stream,
    tok, fps⟩ outs hlen hout rd hlow.free_eq hB hLin hto (hS _ rd hlow.free_eq)

end VkData

/-! ## `verify_keccak`, exact, from its sections -/

theorem find_vkO : coreProgram.find? fn_idx% «verify_keccak» = some fn% «verify_keccak» :=
  coreProgram_find?_at (j := idx% «verify_keccak») rfl

theorem vk_loopF : coreProgram.loop fn_idx% «verify_keccak» = false := by decide +kernel

theorem vkPre_noLoadIte : vkPre.all noLoadIte = true := by decide +kernel

theorem vkPre_addrs : vkPre.filterMap Main.Stmt.addrS = [] := by decide +kernel

/-- **The callees' bounds at `B2C.fs`** are within `vkKidsW`. -/
theorem vkKidsB_le (τ : ℕ) : (vkKidsB LeanVM.Guest.B2C.fs τ 148 40 50 62 86).sum ≤ vkKidsW τ := by
  obtain ⟨l1, l0⟩ := layer_fs
  have p0 := (packLoop_totalLeOn_fs fn_idx% «keccak_layer__L0_loop0» (by simp)).2
  have p1 := (packLoop_totalLeOn_fs fn_idx% «keccak_layer__L1_loop0» (by simp)).2
  have r0 := (remLoop_totalLeOn_fs fn_idx% «keccak_layer__L0_loop1» (by simp)).2
  have r1 := (remLoop_totalLeOn_fs fn_idx% «keccak_layer__L1_loop1» (by simp)).2
  have c := vkLoop_fs
  simp only [vkKidsB, List.range_succ, List.range_zero, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, layerWords, firstOf,
    packLoopName, remLoopName, layerName, vkKidsW, layerW]
  simp only [↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero]
  omega

variable {cert : FnId → V → ℕ}

open VkData in
/-- **`verify_keccak` is complete, placed, within `vkBound` words at `B2C.fs`, by a tree exact at
every node**, given its sections' facts on every honest run. -/
theorem verify_keccak_completeAtBE_of {κ : ℕ} (hκ : 11 ≤ κ)
    (hS : ∀ D : VkData, D.Ok → ∀ (P : VkPlace) (rd : Reader), rd.free = true →
      MemL rd (D.VL P) → D.SecsOk P rd) :
    VkCompleteAtBKE LeanVM.Guest.B2C.fs cert κ vkBound := by
  intro τ S chis cs es xs pt slices outv inv fs0 tok stream s' curE rhoE wtsE zvE slE tbE hτ1 hτ2
    hchis hcs hes hc hrun
  obtain ⟨D, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h, rfl, rfl, rfl⟩ :=
    vkData_of_run hτ1 hτ2 hchis hcs hes hc hrun
  have hP : ∀ first < 2, TotalLeOn coreProgram LeanVM.Guest.B2C.fs (packLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * 148 + LeanVM.Guest.B2C.fs (packLoopName first) := fun first hf ↦
    (packLoop_totalLeOn_fs _ (by interval_cases first <;> simp [packLoopName])).1
  have hR : ∀ first < 2, TotalLeOn coreProgram LeanVM.Guest.B2C.fs (remLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * 40 + LeanVM.Guest.B2C.fs (remLoopName first) := fun first hf ↦
    (remLoop_totalLeOn_fs _ (by interval_cases first <;> simp [remLoopName])).1
  refine (completeAt_flatGBE (fs := LeanVM.Guest.B2C.fs) (cert := cert) find_vkO vk_loopF
    vk_pathExact κ (D.lin curE rhoE wtsE zvE slE tbE) (D.args fs0 stream curE rhoE wtsE zvE slE tbE)
    [tok, ptr curE * gen ^ D.xs.length] (vk_body.trans vkT_pre) vkPre_flat.1 vkPre_addrs
    vkPre_noLoadIte D.sizes (fun _ fps ↦ D.own LeanVM.Guest.B2C.fs curE rhoE wtsE fps)
    (fun _ fps ↦ own_fit D h _ _ _ _ fps)
    (fun fp ↦ D.kids LeanVM.Guest.B2C.fs (fp + LeanVM.Guest.B2C.fs fn_idx% «verify_keccak») curE rhoE
      wtsE zvE slE tbE stream)
    (vkKidsB LeanVM.Guest.B2C.fs D.τ 148 40 50 62 86)
    (vkKidsB LeanVM.Guest.B2C.fs D.τ 148 40 50 62 86).sum
    (fun _ ↦ kids_complete h hκ hP hR vkLoop_totalLeOn_fs plain4_totalLe_fs plain6_totalLe_fs
      LeanVM.Guest.B2C.fs_tailKey_le _ curE rhoE wtsE zvE slE tbE stream)
    (fun _ ↦ kids_bound _ _ curE rhoE wtsE zvE slE tbE stream 148 40 50 62 86)
    (fun fp fps outs hlen _ hout rd hlow hB hLin hto ↦
      vk_obl h LeanVM.Guest.B2C.fs curE rhoE wtsE zvE slE tbE fs0 stream tok (hS D h) fp fps outs hlen
        hout rd hlow hB hLin hto)).mono ?_ fun _ _ h ↦ h
  have h1 := vkKidsB_le D.τ
  have h2 := vkWords_le h.1 h.2.1
  rw [sizes_sum D]
  unfold vkBound
  unfold vkBufW at h2
  omega

end
end LeanVM.Guest.B1.VerifySub
