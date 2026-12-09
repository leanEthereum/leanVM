/-
  LeanVM.Guest.B1.KeccakGkr.VkPSteps

  `verify_keccak`'s twelve steps on its honest valuation, placed: their loads read placed words and
  each layer is called with the arguments its completeness takes.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkPStepsK
import LeanVM.Guest.B1.KeccakGkr.VkStep
import LeanVM.Guest.B1.KeccakGkr.VkWin
import LeanVM.Guest.StmtsAppend
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The twelve steps, placed

On an honest run `D` placed at `P`, the valuation `D.val P rd`, a free reader whose memory holds
the placed words, the head's and the first claim's values:

* `steps_loads`: each step's loads read placed words: claim `s`'s record (`recW`, word `22 s + 2`
  its point, `22 s + 5` its flips), the point's coordinate `τ - 4` (the instance's segment for the
  first claim, layer `s - 1`'s pack challenges for a later one), the output words' weights (the
  first claim's flips) or layer `s - 1`'s flips;
* `step_iota`: the `ι` term step `s` passes is `keccakIota τ s` of claim `s`, by the soundness
  lemmas on the free reader (`block_of`);
* `steps_ok`: the loads and each layer's arguments (`layKid`): the tokens `0` (the head's, then the
  previous layer's), the cursors (the stream past the committed word, then the previous layer's),
  `g^y`, `step_g`, `rem_g`, the claims' records `22` words apart, the `ι` term, the tables, the
  stream.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

public section

/-- **A block of atoms on an evaluated valuation holds**, its atoms that need a side condition
loads that are not stores, each through a pointer with a word in memory. -/
theorem block_of {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {B : List Stmt}
    (hall : B.all isAtom = true) (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ x ∈ B, GoodS rd S w σ x)
    (hside : ∀ a, Stmt.atom a ∈ B → needsSide a = true →
      ∃ d p off, a = .load d p off ∧ a ∉ S ∧ ∃ v, LoadHolds rd (σ p) off v)
    {next : Prop} {kret : List E → Prop} (hn : next) : Stmt.HoldsList C rd σ B next kret := by
  refine block_holds hall hσ hg (fun a ha ↦ Or.inr ?_) hn
  obtain ⟨ha, hns⟩ := List.mem_filter.mp ha
  simp only [Bool.and_eq_true] at hns
  obtain ⟨d, p, off, rfl, hS, v, hl⟩ := hside a (mem_atomsL.mp ha) hns.1
  exact side_load hS hl

namespace VkData

/-! ## The templates' loads -/

theorem segT_loads {s b : ℕ} {d p : V} {off : ℕ} (h : Stmt.atom (.load d p off) ∈ segT s b) :
    (d = .n b ∧ p = .n 69 ∧ off = 22 * s + 2) ∨ (d = .n (b + 2) ∧ p = .n (b + 1) ∧ off = 0) := by
  simp [segT, eqfLevel0T] at h
  exact h

theorem flip0T_loads {i b : ℕ} {d p : V} {off : ℕ} (h : Stmt.atom (.load d p off) ∈ flip0T i b) :
    p = .n 4 ∧ off < keccakOutputWords := by
  simp only [flip0T, List.mem_append, List.mem_cons, List.mem_flatten, List.mem_map,
    List.mem_range, List.not_mem_nil, or_false] at h
  rcases h with (h | ⟨l, ⟨j, hj, rfl⟩, h⟩) | h
  · simp only [Stmt.atom.injEq, Atom.load.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact ⟨rfl, by decide⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq, Atom.load.injEq,
      reduceCtorEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    have hk : (owinsAt (2 ^ i - 1)).getD j 0 ∈ owinsAt (2 ^ i - 1) := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
    exact ⟨rfl, owinWord_lt _ (owinsAt_lt hk)⟩
  · simp at h

theorem flipT_loadsL {s i b : ℕ} (hs : s ≠ 0) {d p : V} {off : ℕ}
    (h : Stmt.atom (.load d p off) ∈ flipT s i b) :
    (d = .n b ∧ p = .n 69 ∧ off = 22 * s + 5) ∨ (d = .n (b + 1) ∧ p = .n b ∧ off = i) := by
  simp [flipT, hs] at h
  exact h

theorem iotaSegT_noLoad {s b c w0 w1 : ℕ} {d p : V} {off : ℕ}
    (h : Stmt.atom (.load d p off) ∈ iotaSegT s b c w0 w1) : False := by
  simp [iotaSegT, addChainT] at h

theorem stepTailT_noLoad {s b tok cur cb pn io : ℕ} {d p : V} {off : ℕ}
    (h : Stmt.atom (.load d p off) ∈ stepTailT s b tok cur cb pn io) : False := by
  unfold stepTailT at h
  split at h <;> simp at h

variable {D : VkData} {P : VkPlace} {rd : Reader}

/-! ## The steps in the body -/

theorem stepT_eq (s b tok cur cb pn : ℕ) : stepT s b tok cur cb pn =
    segT s b ⧺ flipsT s (b + 6) ⧺ iotaSegT s (b + 6) (flipsEnd s (b + 6)) (b + 4) (b + 5) ⧺
      stepTailT s (iotaSegEnd s (flipsEnd s (b + 6))) tok cur cb pn
        (iotaSegEnd s (flipsEnd s (b + 6)) - 1) := rfl

theorem steps_cases {x : Stmt} (hx : x ∈ vkStepsT) :
    ∃ s < 12, x ∈ stepT s (stB s) (stTok s) (stCur s) (stCb s) (stPn s) := by
  simp only [vkStepsT, List.mem_append, or_assoc] at hx
  rcases hx with h | h | h | h | h | h | h | h | h | h | h | h
  exacts [⟨0, by norm_num, h⟩, ⟨1, by norm_num, h⟩, ⟨2, by norm_num, h⟩, ⟨3, by norm_num, h⟩,
    ⟨4, by norm_num, h⟩, ⟨5, by norm_num, h⟩, ⟨6, by norm_num, h⟩, ⟨7, by norm_num, h⟩,
    ⟨8, by norm_num, h⟩, ⟨9, by norm_num, h⟩, ⟨10, by norm_num, h⟩, ⟨11, by norm_num, h⟩]

theorem mem_steps {s : ℕ} (hs : s < 12) {x : Stmt}
    (hx : x ∈ stepT s (stB s) (stTok s) (stCur s) (stCb s) (stPn s)) : x ∈ vkStepsT := by
  simp only [vkStepsT, List.mem_append]
  interval_cases s
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl hx))))))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr hx))))))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr hx)))))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr hx))))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr hx)))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr hx))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr hx)))))
  · exact .inl (.inl (.inl (.inl (.inr hx))))
  · exact .inl (.inl (.inl (.inr hx)))
  · exact .inl (.inl (.inr hx))
  · exact .inl (.inr hx)
  · exact .inr hx

theorem seg_mem {s : ℕ} (hs : s < 12) {x : Stmt} (hx : x ∈ segT s (stB s)) : x ∈ vkStepsT :=
  mem_steps hs (by
    rw [stepT_eq]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))

theorem flips_mem {s : ℕ} (hs : s < 12) {x : Stmt} (hx : x ∈ flipsT s (stB s + 6)) :
    x ∈ vkStepsT :=
  mem_steps hs (by
    rw [stepT_eq]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))

theorem iota_mem {s : ℕ} (hs : s < 12) {x : Stmt}
    (hx : x ∈ iotaSegT s (stB s + 6) (flipsEnd s (stB s + 6)) (stB s + 4) (stB s + 5)) :
    x ∈ vkStepsT :=
  mem_steps hs (by
    rw [stepT_eq]
    exact List.mem_append_left _ (List.mem_append_right _ hx))

theorem tail_mem {s : ℕ} (hs : s < 12) {x : Stmt}
    (hx : x ∈ stepTailT s (stepTailB s) (stTok s) (stCur s) (stCb s) (stPn s) (stepTailB s - 1)) :
    x ∈ vkStepsT :=
  mem_steps hs (by rw [stepT_eq]; exact List.mem_append_right _ hx)

theorem flipT_mem {s : ℕ} (hs : s < 12) {j : ℕ} (hj : j < (iotaUsed s).length) {x : Stmt}
    (hx : x ∈ flipT s ((iotaUsed s).getD j 0) (flipB s (stB s + 6) j)) : x ∈ vkStepsT :=
  flips_mem hs (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, hx⟩)

/-! ## The steps' equations -/

theorem steps_good {x : Stmt} (hx : x ∈ vkStepsT) : GoodS rd vkSt (D.orc P) (D.val P rd) x :=
  val_good (mem_vkT_steps hx) (by simpa using List.all_eq_true.mp steps_noPin x hx)

theorem steps_notSt {a : Atom} (ha : Stmt.atom a ∈ vkStepsT) : a ∉ vkSt := by
  simpa using List.all_eq_true.mp steps_noStore a (mem_atomsL.mpr ha)

theorem steps_isLoad {a : Atom} (ha : Stmt.atom a ∈ vkStepsT) (hn : needsSide a = true) :
    ∃ d p off, a = .load d p off := by
  have := List.all_eq_true.mp steps_side a (mem_atomsL.mpr ha)
  rw [hn] at this
  cases a with
  | load d p off => exact ⟨d, p, off, rfl⟩
  | _ => simp [isLoadB] at this

theorem steps_val (hm : MemL rd (D.VL P)) {d p : V} {off : ℕ}
    (ha : Stmt.atom (.load d p off) ∈ vkStepsT) {v : E} (h : D.LdAt P (D.val P rd) p off v) :
    D.val P rd d = v :=
  load_val (S := vkSt) (w := D.orc P) (steps_good ha) (steps_notSt ha) (ldAt_load hm h)

theorem steps_ldGood {d p : V} {off : ℕ} (ha : Stmt.atom (.load d p off) ∈ vkStepsT) {v : E}
    (h : D.LdAt P (D.val P rd) p off v) : D.LdGood P (D.val P rd) (.load d p off) :=
  ⟨v, h, fun hs ↦ absurd hs (steps_notSt ha)⟩

theorem steps_mul {d x y : ℕ} (ha : Stmt.atom (.mul (.n d) (.n x) (.n y)) ∈ vkStepsT) (h1 : x < d)
    (h2 : y < d) : D.val P rd (.n d) = D.val P rd (.n x) * D.val P rd (.n y) :=
  good_mul (rd := rd) (S := vkSt) (w := D.orc P) ⟨idx_lt h1, idx_lt h2⟩ (steps_good ha)

theorem steps_const {d : ℕ} {e : E} (ha : Stmt.atom (.const (.n d) e) ∈ vkStepsT) :
    D.val P rd (.n d) = e :=
  steps_good ha

/-- An atom block of the steps holds, once the steps' loads are `LdGood`. -/
theorem steps_block (hm : MemL rd (D.VL P)) (hL : D.LoadsOk P rd vkStepsT) {B : List Stmt}
    (hB : ∀ x ∈ B, x ∈ vkStepsT) (hall : B.all isAtom = true) {C : CallRel} {next : Prop}
    {kret : List E → Prop} (hn : next) : Stmt.HoldsList C rd (D.val P rd) B next kret := by
  refine block_of hall val_idx (fun x hx ↦ steps_good (hB x hx)) (fun a ha hns ↦ ?_) hn
  have ha' := hB _ ha
  obtain ⟨d, p, off, rfl⟩ := steps_isLoad ha' hns
  obtain ⟨v, hv, -⟩ := hL _ ha'
  exact ⟨d, p, off, rfl, steps_notSt ha', v, ldAt_load hm hv⟩

/-- **A layer's returns are the oracle's.** -/
theorem val_ret {s : ℕ} (hs : s < 12) {v : V} (hv : v ∈ stepRets s) :
    D.val P rd v = D.orc P v.idx := by
  have hmem : (none, layerName (firstOf s), stepArgs s, stepRets s) ∈ vkCalls :=
    List.mem_append_left _ (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩)
  rw [← vk_calls] at hmem
  obtain ⟨x, hx, hcx⟩ := List.mem_filterMap.mp hmem
  cases x with
  | call f args rets =>
    simp only [Main.Stmt.callS, Option.some.injEq, Prod.mk.injEq] at hcx
    obtain ⟨-, -, -, rfl⟩ := hcx
    exact (val_good (D := D) (P := P) (rd := rd) (mem_vkPre hx) rfl) v hv
  | callIf c f args => simp [Main.Stmt.callS] at hcx
  | _ => simp [Main.Stmt.callS] at hcx

/-! ## The claims' records -/

theorem recW_getD0 (h : D.Ok) {fs : FnId → ℕ} {rhoE wtsE : ℕ} {fps : List ℕ} {w : ℕ} (hw : w < 22) :
    (D.recW fs rhoE wtsE fps).getD w 0 = (D.cw0 rhoE wtsE).getD w 0 := by
  rw [recW, List.getD_append _ _ _ _ (by rw [cw0_length D h]; exact hw)]

theorem recW_getDS (h : D.Ok) {fs : FnId → ℕ} {rhoE wtsE : ℕ} {fps : List ℕ} {k w : ℕ}
    (hk : k < 12) (hw : w < 22) :
    (D.recW fs rhoE wtsE fps).getD (22 * (k + 1) + w) 0 =
      (D.outRec k (lb fs k (fps.getD k 0))).getD w 0 := by
  rw [recW, List.getD_append_right _ _ _ _ (by rw [cw0_length D h]; omega), cw0_length D h,
    show 22 * (k + 1) + w - 22 = 22 * k + w by omega]
  exact flatMap_range_getD _ 22 (fun j ↦ outRec_length D j _) 12 k w hk hw

/-- Word `off` of the claims' records, through `claims` (`69`). -/
theorem ldAt_rec (h : D.Ok) (fi : D.FirstOk P rd) {off : ℕ} (hoff : off < 286) :
    D.LdAt P (D.val P rd) (.n 69) off ((D.recW P.fs P.rhoE P.wtsE P.fps).getD off 0) := by
  have := ldAt_of (σ := D.val P rd) (mem_rec (D := D) (P := P)) (p := .n 69) (j := 0) (off := off)
    (by rw [fi.v69, pow_zero, mul_one]) (by rw [recW_length h]; omega)
  rwa [Nat.zero_add] at this

/-- Claim `k + 1`'s flips are layer `k`'s. -/
theorem flips_eq (h : D.Ok) {k : ℕ} (hk : k < 11) (fs : FnId → ℕ) (B rhoE wtsE pp : ℕ) :
    flipsOf (D.layer (k + 1)).c.weights = (D.layer k).flips (firstOf k) := by
  obtain ⟨-, -, -, -, -, -, -, -, hw⟩ := CLk_ok h fs B rhoE wtsE (k := k + 1) (by omega) pp
  simp only [show firstOf (k + 1) = 0 from rfl, show (0 : ℕ) = 1 ↔ False by decide,
    ↓reduceIte] at hw
  rw [hw.2.2.2.2]
  rfl

/-- **Claim `s`'s point**: its record's word `2` points at it, and its coordinate `τ - 4` is a
placed word. -/
theorem step_pt (h : D.Ok) (hm : MemL rd (D.VL P)) {s : ℕ} (hs : s < 12) :
    ReadsAt rd ((D.recW P.fs P.rhoE P.wtsE P.fps).getD (22 * s + 2) 0) (D.layer s).c.point ∧
      ∃ b ws j, (b, ws) ∈ D.VL P ∧
        (D.recW P.fs P.rhoE P.wtsE P.fps).getD (22 * s + 2) 0 * gen ^ (D.τ - 4) =
          ptr b * gen ^ j ∧ j < ws.length := by
  have hτ := h.1
  rcases s with _ | k
  · rw [Nat.mul_zero, Nat.zero_add, recW_getD0 h (by norm_num),
      show (D.cw0 P.rhoE P.wtsE).getD 2 0 = ptr (P.rhoE + 4) by simp [cw0]]
    have hr := memL_entry hm (mem_rho (D := D) (P := P))
    have hl : 4 ≤ (D.inst ++ D.q.1).length := by simp [inst_length h]; omega
    refine ⟨?_, P.rhoE, _, D.τ, mem_rho, ?_, ?_⟩
    · have := (list_split hl hr).2
      rw [ptr_gen_pow, List.drop_append_of_le_length (by rw [inst_length h]; omega)] at this
      rw [show (D.layer 0).c = D.c0 from rfl]
      exact this
    · rw [ptr_gen_pow, ptr_gen_pow, show P.rhoE + 4 + (D.τ - 4) = P.rhoE + D.τ by omega]
    · simp [inst_length h, q, Fs.squeezeN]
  · have hk' : k < 12 := by omega
    rw [recW_getDS h hk' (by norm_num),
      show (D.outRec k (lb P.fs k (P.fps.getD k 0))).getD 2 0 = ptr (P.lbs k) by
        simp [outRec, LayerData.outW, VkPlace.lbs]]
    refine ⟨?_, P.lbs k, (D.layer k).chs (firstOf k), D.τ - 4,
      mem_lay hk' (by rw [layerBufs_eq]; simp), rfl, ?_⟩
    · rw [layer_succ_c h hk']
      exact memL_entry hm (mem_lay hk' (q := (P.lbs k, (D.layer k).chs (firstOf k)))
        (by rw [layerBufs_eq]; simp))
    · rw [LayerData.chs_length (D.layer_ok h hk').pack_len, D.layer_y h hk'.le]
      omega

/-- **Claim `k + 1`'s flips**: its record's word `5` points at layer `k`'s flips. -/
theorem step_fl (h : D.Ok) (hm : MemL rd (D.VL P)) {k : ℕ} (hk : k < 11) :
    ReadsAt rd ((D.recW P.fs P.rhoE P.wtsE P.fps).getD (22 * (k + 1) + 5) 0)
        (flipsOf (D.layer (k + 1)).c.weights) ∧
      ∃ b ws, (b, ws) ∈ D.VL P ∧ (D.recW P.fs P.rhoE P.wtsE P.fps).getD (22 * (k + 1) + 5) 0 =
        ptr b ∧ 7 ≤ ws.length := by
  have hk' : k < 12 := by omega
  have hy := D.layer_y h hk'.le
  have hq : (P.lbs k + (D.layer k).y + 69, (D.layer k).flips (firstOf k)) ∈ D.VL P :=
    mem_lay hk' (by rw [layerBufs_eq]; simp)
  have hw : (D.recW P.fs P.rhoE P.wtsE P.fps).getD (22 * (k + 1) + 5) 0 =
      ptr (P.lbs k + (D.layer k).y + 69) := by
    rw [recW_getDS h hk' (by norm_num), hy]
    simp [outRec, LayerData.outW, VkPlace.lbs]
  refine ⟨?_, _, _, hq, hw, by simp [LayerData.flips, flipsOf]⟩
  rw [hw, flips_eq h hk P.fs (D.recB P) P.rhoE P.wtsE (P.fps.getD k 0)]
  exact memL_entry hm hq

/-! ## The loads -/

/-- **The steps' loads read placed words.** -/
theorem steps_loads (h : D.Ok) (hm : MemL rd (D.VL P)) (hd : D.HeadOk P rd)
    (fi : D.FirstOk P rd) : D.LoadsOk P rd vkStepsT := by
  intro a ha
  cases a with
  | load d p off =>
    obtain ⟨s, hs, hx⟩ := steps_cases ha
    rw [stepT_eq] at hx
    simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · rcases segT_loads hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact steps_ldGood ha (ldAt_rec h fi (by omega))
      · have hb := steps_val (d := .n (stB s)) hm (seg_mem hs (by simp [segT])) (ldAt_rec h fi (off := 22 * s + 2)
          (by omega))
        have hmul := steps_mul (D := D) (P := P) (rd := rd) (d := stB s + 1) (x := stB s) (y := 12)
          (seg_mem hs (by simp [segT]))
          (by omega) (by have := (steps_idx s hs).1; omega)
        obtain ⟨-, b, ws, j, hq, he, hj⟩ := step_pt h hm hs
        exact steps_ldGood ha (ldAt_of hq (by rw [hmul, hb, hd.v12]; exact he) (by omega))
    · simp only [flipsT, List.mem_flatten, List.mem_map, List.mem_range] at hx
      obtain ⟨l, ⟨j, hj, rfl⟩, hx⟩ := hx
      rcases s with _ | k
      · simp only [flipT, ↓reduceIte] at hx
        obtain ⟨rfl, hoff⟩ := flip0T_loads hx
        refine steps_ldGood ha (ldAt_of (j := 0) mem_wts (by rw [val_4, pow_zero, mul_one]) ?_)
        simp only [List.length_append, h.2.2.2.1]
        omega
      · rcases flipT_loadsL (Nat.succ_ne_zero k) hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact steps_ldGood ha (ldAt_rec h fi (by omega))
        · have hb := steps_val (d := .n (flipB (k + 1) (stB (k + 1) + 6) j)) hm (flipT_mem hs hj (by simp [flipT]))
            (ldAt_rec h fi (off := 22 * (k + 1) + 5) (by omega))
          obtain ⟨-, b, ws, hq, he, hl⟩ := step_fl h hm (k := k) (by omega)
          have hi : (iotaUsed (k + 1)).getD j 0 < 7 := by
            refine iotaUsed_lt (s := k + 1) ?_
            rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
          exact steps_ldGood ha (ldAt_of (j := 0) hq (by rw [hb, he, pow_zero, mul_one]) (by omega))
    · exact (iotaSegT_noLoad hx).elim
    · exact (stepTailT_noLoad hx).elim
  | _ => trivial

/-! ## The `ι` term -/

/-- **Step `s`'s `ι` term is `keccakIota τ s` of claim `s`.** -/
theorem step_iota (h : D.Ok) (hm : MemL rd (D.VL P)) (hd : D.HeadOk P rd) (fi : D.FirstOk P rd)
    (hL : D.LoadsOk P rd vkStepsT) {s : ℕ} (hs : s < 12) :
    D.val P rd (.n (stepTailB s - 1)) = keccakIota D.τ s (D.layer s).c := by
  have hτ : 4 ≤ D.τ := by have := h.1; omega
  have hptL : (D.layer s).c.point.length = D.τ - 3 := D.layer_y h hs.le
  obtain ⟨⟨a1, a2⟩, a3⟩ : ((segT s (stB s)).all isAtom = true ∧
      (flipsT s (stB s + 6)).all isAtom = true) ∧
      (iotaSegT s (stB s + 6) (flipsEnd s (stB s + 6)) (stB s + 4) (stB s + 5)).all isAtom = true := by
    simpa only [Bool.and_eq_true] using steps_atoms s hs
  have b1 := steps_block (C := fun _ _ _ ↦ True) (next := True) (kret := fun _ ↦ True) hm hL
    (fun x hx ↦ seg_mem hs hx) a1 trivial
  have b2 := steps_block (C := fun _ _ _ ↦ True) (next := True) (kret := fun _ ↦ True) hm hL
    (fun x hx ↦ flips_mem hs hx) a2 trivial
  have b3 := steps_block (C := fun _ _ _ ↦ True) (next := True) (kret := fun _ ↦ True) hm hL
    (fun x hx ↦ iota_mem hs hx) a3 trivial
  have h69 := ldAt_load hm (ldAt_rec h fi (P := P) (off := 22 * s + 2) (by omega))
  obtain ⟨⟨g0, g1⟩, -⟩ := stepSeg_holds hτ hptL (step_pt h hm hs).1 hd.v12 h69 b1
  have hF : ∀ i ∈ iotaUsed s, D.val P rd (.n (flipOf s (stB s + 6) i)) =
      (D.layer s).c.weights.getD (2 ^ i - 1) 0 := by
    rcases s with _ | k
    · have hcs : ReadsAt rd (D.val P rd (.n 4)) D.cs := by
        rw [val_4]; exact (readsAt_append.mp (memL_entry hm (mem_wts (D := D) (P := P)))).1
      obtain ⟨hfl, -⟩ := flipsT_holds0 h.2.2.2.1 hcs b2
      intro i hi
      have hz : 2 ^ i - 1 < 64 := by
        have := iotaUsed_lt hi
        have : 2 ^ i ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hw0 : (D.layer 0).c.weights = keccakOutputWeights D.cs := by
        simp only [show (D.layer 0).c = D.c0 from rfl, c0, keccakFirstClaim, output]
      rw [hfl i hi, hw0, flip0_eq D.cs hz]
    · have hfl := step_fl h hm (k := k) (by omega)
      exact (flipsT_holdsL (Nat.succ_ne_zero k)
        (ldAt_load hm (ldAt_rec h fi (P := P) (off := 22 * (k + 1) + 5) (by omega))) hfl.1 b2).1
  obtain ⟨hio, -⟩ := iotaSegT_holds hs hF g0 g1 b3
  rw [← keccakIota_eq hs hτ hptL] at hio
  exact hio

/-! ## The arguments -/

theorem stepPs_eq (s : ℕ) : stepPs s = (stB s, stTok s, stCur s, stCb s, stPn s) := rfl

/-- **The claims' pointers**: step `s` passes claim `s + 1`'s record, `22 (s + 1)` words on. -/
theorem pn_val (fi : D.FirstOk P rd) :
    ∀ s < 12, D.val P rd (.n (pnV s)) = ptr (D.recB P + 22 * (s + 1))
  | 0, _ => by
    obtain ⟨i0, i1, -⟩ := steps_idx 0 (by norm_num)
    have e4 : D.val P rd (.n (stepTailB 0 + 4)) = word 4194304 0 :=
      steps_const (tail_mem (s := 0) (by norm_num) (by simp [stepTailT]))
    have e5 := steps_mul (D := D) (P := P) (rd := rd) (d := stepTailB 0 + 5) (x := 69)
      (y := stepTailB 0 + 4) (tail_mem (s := 0) (by norm_num) (by simp [stepTailT])) (by omega)
      (by omega)
    rw [show pnV 0 = stepTailB 0 + 5 from rfl, e5, e4, fi.v69, word_g22, ptr_gen_pow]
  | s + 1, hs => by
    have ih := pn_val fi s (by omega)
    obtain ⟨-, -, -, hpn, -⟩ := steps_idx (s + 1) hs
    have hp := ((steps_idx s (by omega)).2.2.2.2.1 (by omega)).2.2.1
    have e6 : D.val P rd (.n (stepTailB (s + 1) + 6)) = word 4194304 0 :=
      steps_const (tail_mem (s := s + 1) hs (by simp [stepTailT]))
    have e7 := steps_mul (D := D) (P := P) (rd := rd) (d := stepTailB (s + 1) + 7)
      (x := stPn (s + 1)) (y := stepTailB (s + 1) + 6)
      (tail_mem (s := s + 1) hs (by simp [stepTailT])) (by omega) (by omega)
    rw [show pnV (s + 1) = stepTailB (s + 1) + 7 from rfl, e7, e6, hp, ih, word_g22, ptr_gen_pow,
      show D.recB P + 22 * (s + 1) + 22 = D.recB P + 22 * (s + 1 + 1) by omega]

/-- **Step `s`'s arguments** are layer `s`'s. -/
theorem step_args (h : D.Ok) (hm : MemL rd (D.VL P)) (hd : D.HeadOk P rd) (fi : D.FirstOk P rd)
    (hL : D.LoadsOk P rd vkStepsT) {s : ℕ} (hs : s < 12) :
    (stepArgs s).map (D.val P rd) =
      (D.layKid P.fs (D.recB P) P.rhoE P.wtsE P.curE P.tbE P.stream s).args [] := by
  have hτ := h.1
  have hio := step_iota h hm hd fi hL hs
  obtain ⟨i0, i1, i2, i3, -⟩ := steps_idx s hs
  have e2 : D.val P rd (.n (stepTailB s + 2)) = gen := by
    rw [← word_gen]
    refine steps_const (tail_mem hs ?_)
    unfold stepTailT
    split <;> simp
  have e3 : D.val P rd (.n (stepTailB s + 3)) = gen ^ (D.τ - 3) := by
    have e := steps_mul (D := D) (P := P) (rd := rd) (d := stepTailB s + 3) (x := 12)
      (y := stepTailB s + 2) (tail_mem hs (by unfold stepTailT; split <;> simp)) (by omega)
      (by omega)
    rw [e, e2, hd.v12, ← pow_succ, show D.τ - 4 + 1 = D.τ - 3 by omega]
  rcases s with _ | k
  · have e0 : D.val P rd (.n (stepTailB 0)) = gen := by
      rw [← word_gen]; exact steps_const (tail_mem (s := 0) hs (by simp [stepTailT]))
    have e1 := steps_mul (D := D) (P := P) (rd := rd) (d := stepTailB 0 + 1) (x := 1)
      (y := stepTailB 0) (tail_mem (s := 0) hs (by simp [stepTailT])) (by omega) (by omega)
    have hc : ptr P.curE * gen = ptr (P.curE + D.lcur 0) := by
      have := ptr_gen_pow P.curE 1
      rw [pow_one] at this
      rw [this, show D.lcur 0 = 1 by simp [lcur]]
    have hp := pn_val fi 0 (by norm_num)
    rw [show pnV 0 = stepTailB 0 + 5 from rfl] at hp
    simp only [stepArgs, stepPs_eq, ↓reduceIte, layKid, List.map_cons, List.map_nil,
      List.cons.injEq, and_true]
    refine ⟨hd.v65, hd.v67, hd.v68, by rw [e1, e0, val_1, hc], e3, hd.v28, hd.v42, ?_, hp, hio,
      val_9, val_10⟩
    rw [fi.v69, Nat.mul_zero, Nat.add_zero]
  · obtain ⟨itok, icur, ipn, icb⟩ := (steps_idx k (by omega)).2.2.2.2.1 (by omega)
    obtain ⟨-, -, -, -, -, n1, n2, n3⟩ := steps_idx k (by omega)
    have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
    have z0 : D.val P rd (.n (stepTailB (k + 1))) = 0 := by
      rw [← word_zero]; exact steps_const (tail_mem hs (by simp [stepTailT]))
    have z1 : D.val P rd (.n (stepTailB (k + 1) + 1)) = 0 := by
      rw [← word_zero]; exact steps_const (tail_mem hs (by simp [stepTailT]))
    have e4 : D.val P rd (.n (stepTailB (k + 1) + 4)) = word 4194304 0 :=
      steps_const (tail_mem hs (by simp [stepTailT]))
    have e5 := steps_mul (D := D) (P := P) (rd := rd) (d := stepTailB (k + 1) + 5)
      (x := stCb (k + 1)) (y := stepTailB (k + 1) + 4) (tail_mem hs (by simp [stepTailT]))
      (by omega) (by omega)
    have hcb : D.val P rd (.n (stCb (k + 1))) = ptr (D.recB P + 22 * k) := by
      rw [icb]
      rcases k with _ | k
      · simp only [↓reduceIte]
        rw [fi.v69, Nat.mul_zero, Nat.add_zero]
      · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [pn_val fi k (by omega)]
    have hp := pn_val fi (k + 1) hs
    rw [show pnV (k + 1) = stepTailB (k + 1) + 7 from rfl] at hp
    have htok : D.val P rd (.n (stTok (k + 1))) = 0 := by
      rw [itok, val_ret (s := k) (by omega) (by simp [stepRets])]
      exact orc_zero D P n1 n2 n3
    have hcur : D.val P rd (.n (stCur (k + 1))) = ptr (P.curE + D.lcur (k + 1)) := by
      rw [icur, val_ret (s := k) (by omega) (by simp [stepRets])]
      exact orc_curRet D P (by omega)
    simp only [stepArgs, stepPs_eq, hne, ↓reduceIte, layKid, List.map_cons, List.map_nil,
      List.cons.injEq, and_true]
    refine ⟨htok, z0, z1, hcur, e3, hd.v28, hd.v42, ?_, hp, hio, val_9, val_10⟩
    rw [e5, e4, hcb, word_g22, ptr_gen_pow,
      show D.recB P + 22 * k + 22 = D.recB P + 22 * (k + 1) by omega]

/-- **The twelve steps**: their loads read placed words, and each layer's arguments are the ones
`layKid` gives it. -/
theorem steps_ok (h : D.Ok) (_hf : rd.free = true) (hm : MemL rd (D.VL P)) (hd : D.HeadOk P rd)
    (fi : D.FirstOk P rd) : D.StepsOk P rd :=
  have hL := steps_loads h hm hd fi
  ⟨hL, fun _ hs ↦ step_args h hm hd fi hL hs⟩

end VkData

end
end LeanVM.Guest.B1.VerifySub
