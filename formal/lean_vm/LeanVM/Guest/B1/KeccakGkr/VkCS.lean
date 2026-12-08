/-
  LeanVM.Guest.B1.KeccakGkr.VkCS

  `verify_keccak`'s callees' words, in memory and within the regions it holds.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCQ
import LeanVM.Protocol.Verifier.EqKernel
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# The callees' words

`kids_lin_mem`: on the layout, the memory holds each callee's words (`KidG.Lin` at the frame
pointers so far); `kids_lin_region`: they lie in the caller's words, the buffers or the earlier
layers' buffers.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-- A sub-entry's addresses are the entry's. -/
theorem region_sub {L : Main.Layout} {b b' : ℕ} {ws ws' : List E} (hq : (b, ws) ∈ L)
    (h1 : b ≤ b') (h2 : b' + ws'.length ≤ b + ws.length) {x : ℕ} (hx : RegionL [(b', ws')] x) :
    RegionL L x := by
  obtain ⟨q, hq', hx1, hx2⟩ := hx
  simp only [List.mem_singleton] at hq'
  subst hq'
  exact ⟨(b, ws), hq, by simp at hx1 ⊢; omega, by simp at hx2 ⊢; omega⟩

namespace VkData

variable {D : VkData}

theorem CL_congr (B chiE : ℕ) {ls ls' : ℕ → ℕ} {s : ℕ} (h : ∀ k, k + 1 = s → ls k = ls' k) :
    D.CL B chiE ls s = D.CL B chiE ls' s := by
  rcases s with _ | k
  · rfl
  · simp only [CL, outWs, h k rfl]

theorem lsOf_take (fs : FnId → ℕ) (ps : List ℕ) {n k : ℕ} (hk : k < n) :
    D.lsOf fs (ps.take n) k = D.lsOf fs ps k := by
  simp only [lsOf, List.getD_eq_getElem?_getD, List.getElem?_take, hk, ↓reduceIte]

variable {rd : Reader} {B curE chiE owE ipE slE tbE stE : ℕ} {fs : FnId → ℕ} {fps : List ℕ}

theorem take_last {s : ℕ} (hl : s + 1 ≤ fps.length) :
    (fps.take (s + 1)).getLast?.getD 0 = fps.getD s 0 := by
  rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left hl, Nat.add_sub_cancel,
    List.getElem?_take]
  simp [List.getD_eq_getElem?_getD]

theorem layKid_lin_eq {s : ℕ} (hl : s + 1 ≤ fps.length) :
    (D.layKid fs B chiE curE tbE stE s).Lin (fps.take (s + 1)) =
      layerLin (D.layer s) (firstOf s) (D.CL B chiE (D.lsOf fs fps) s) (curE + D.lcur s)
        (B + 6 + 22 * (s + 1)) tbE (D.lsOf fs fps s) := by
  have hdl : (fps.take (s + 1)).dropLast = fps.take s := by
    rw [List.dropLast_eq_take, List.take_take, List.length_take]
    congr 1; omega
  have hCL : D.CL B chiE (D.lsOf fs (fps.take s)) s = D.CL B chiE (D.lsOf fs fps) s :=
    CL_congr B chiE fun k hk ↦ lsOf_take fs fps (by omega)
  have hlast : (fps.take (s + 1)).getLast?.getD 0 + fs (D.lname s) = D.lsOf fs fps s := by
    rw [take_last hl]; rfl
  simp only [layKid, hdl, hCL, hlast]

/-- **Layer `s`'s words, in memory.** -/
theorem layKid_lin_mem (h : D.Ok) (hm : D.Mem rd B curE chiE owE ipE slE tbE (D.lsOf fs fps))
    {s : ℕ} (hs : s < 24) (hl : s + 1 ≤ fps.length) :
    MemL rd ((D.layKid fs B chiE curE tbE stE s).Lin (fps.take (s + 1))) := by
  rw [layKid_lin_eq hl]
  obtain ⟨-, mC, -⟩ := own_mem hm.own
  obtain ⟨hlx, -⟩ := xs_reads h (memL_entry hm.lin (b := curE) (ws := D.xs) (by simp [lin]))
  intro q hq
  simp only [layerLin, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with ((rfl | rfl) | hq) | rfl
  · exact claims_slice h hs mC
  · rw [layer_xs]; exact hlx s hs
  · exact CL_mem h hm hs.le q hq
  · exact memL_entry hm.lin (by simp [lin])

/-- **Layer `s`'s words lie in the caller's words, the buffers or the previous layer's buffers.** -/
theorem layKid_lin_region (h : D.Ok) {s : ℕ} (hs : s < 24) (hl : s + 1 ≤ fps.length)
    {T : ℕ → Prop} (hLin : ∀ i, RegionL (D.lin curE chiE owE ipE slE tbE) i → T i)
    (hOwn : ∀ i, RegionL (bufL B D.sizes (D.own B chiE (D.lsOf fs fps))) i → T i)
    (hPrev : ∀ k, k + 1 = s → ∀ i, RegionL (layerBufs (D.layer k) (ptr (curE + D.lcur k))
      (D.lsOf fs fps k)) i → T i) :
    ∀ x, RegionL ((D.layKid fs B chiE curE tbE stE s).Lin (fps.take (s + 1))) x → T x := by
  rw [layKid_lin_eq hl]
  have hO := bufL_eq (D := D) B chiE (D.lsOf fs fps)
  have own : ∀ {b ws}, (b, ws) ∈ bufL B D.sizes (D.own B chiE (D.lsOf fs fps)) → ∀ {b' ws'},
      b ≤ b' → b' + ws'.length ≤ b + ws.length → ∀ x, RegionL [(b', ws')] x → T x :=
    fun hq _ _ h1 h2 x hx ↦ hOwn x (region_sub hq h1 h2 hx)
  have inLin : ∀ {b ws}, (b, ws) ∈ D.lin curE chiE owE ipE slE tbE → ∀ {b' ws'},
      b ≤ b' → b' + ws'.length ≤ b + ws.length → ∀ x, RegionL [(b', ws')] x → T x :=
    fun hq _ _ h1 h2 x hx ↦ hLin x (region_sub hq h1 h2 hx)
  have hcl := claims_length (D := D) (B := B) (chiE := chiE) (ls := D.lsOf fs fps) h
  have hτ1 := h.τ_ge
  intro x ⟨q, hq, hx⟩
  have hx' : RegionL [q] x := ⟨q, List.mem_singleton_self _, hx⟩
  simp only [layerLin, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with ((rfl | rfl) | hq) | rfl
  · exact own (b := B + 6) (ws := D.claims B chiE (D.lsOf fs fps)) (by rw [hO]; simp) (by omega)
      (by rw [hcl, ← outWs, outWs_length]; omega) x hx'
  · refine inLin (b := curE) (ws := D.xs) (by simp [lin]) (by omega) ?_ x hx'
    rw [xs_length h, layer_xs, ltXs_length h hs]
    have : D.lcur s + D.lw ≤ D.lcur 24 := by
      simp only [lcur]; nlinarith
    omega
  · rcases s with _ | k
    · simp only [CL, ClaimLay.L, firstOf, ↓reduceIte, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact own (b := B + 6) (ws := D.claims B chiE (D.lsOf fs fps)) (by rw [hO]; simp)
          (by omega) (by rw [hcl, cw0_length h]; omega) x hx'
      · refine inLin (b := chiE) (ws := D.chis) (by simp [lin]) (by omega) ?_ x hx'
        rw [layer_zero_c, c0_point h]
        have := h.chis_len
        omega
      · refine own (b := B + 586) (ws := eqLevels D.wp 6) (by rw [hO]; simp) (by omega) ?_ x hx'
        rw [eqLevels_length (by rw [wp_length])]
        simp [eqKernel_length, wp_length]
    · have hk : k < 24 := by omega
      have hL := hPrev k rfl
      have lay : ∀ {b ws}, (b, ws) ∈ layerBufs (D.layer k) (ptr (curE + D.lcur k)) (D.lsOf fs fps k) →
          ∀ {b' ws'}, b ≤ b' → b' + ws'.length ≤ b + ws.length → ∀ x, RegionL [(b', ws')] x → T x :=
        fun hq _ _ h1 h2 x hx ↦ hL x (region_sub hq h1 h2 hx)
      have hc : (D.layer (k + 1)).c = (D.layer k).next := by
        show (D.chain (k + 1)).1 = _
        rw [D.layer_succ h hk]
      have hw := (D.CL_ok h B chiE (D.lsOf fs fps) (s := k + 1) (by omega)).2.2.2.2.2.2.2.2
      simp only [show firstOf (k + 1) = 0 from rfl, zero_ne_one, ↓reduceIte] at hw
      simp only [CL, ClaimLay.L, show firstOf (k + 1) = 0 from rfl, show (0 : ℕ) ≠ 1 by decide,
        ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hc] at hq
      rcases hq with (rfl | rfl | rfl) | rfl | rfl
      · exact own (b := B + 6) (ws := D.claims B chiE (D.lsOf fs fps)) (by rw [hO]; simp)
          (by omega) (by rw [hcl, outWs_length]; omega) x hx'
      · exact lay (b := D.lsOf fs fps k) (ws := (D.layer k).chs)
          (by simp [layerBufs_eq]) le_rfl le_rfl x hx'
      · exact lay (by simp [layerBufs_eq]) le_rfl le_rfl x hx'
      · exact lay (by simp [layerBufs_eq]) le_rfl le_rfl x hx'
      · rw [hc] at hw
        rw [hw.2.2.2.2] at hx'
        exact lay (by simp [layerBufs_eq, CL]) le_rfl le_rfl x hx'
  · exact inLin (b := tbE) (ws := winTabWords) (by simp [lin]) le_rfl le_rfl x hx'

/-- **The callees' words, in memory.** -/
theorem kids_lin_mem (h : D.Ok) (hm : D.Mem rd B curE chiE owE ipE slE tbE (D.lsOf fs fps))
    (hfl : fps.length = 27) :
    ∀ i (hi : i < (D.kids fs B curE chiE owE ipE slE tbE stE).length),
      MemL rd ((D.kids fs B curE chiE owE ipE slE tbE stE)[i].Lin (fps.take (i + 1))) := by
  intro i hi
  rw [kids_length] at hi
  rcases Nat.lt_or_ge i 24 with hs | hs
  · have e : (D.kids fs B curE chiE owE ipE slE tbE stE)[i]'(by rw [kids_length]; omega) =
        D.layKid fs B chiE curE tbE stE i := by
      simp [kids, List.getElem_append_left (by simpa using hs : i < ((List.range 24).map _).length)]
    rw [e]
    exact layKid_lin_mem h hm hs (by omega)
  · have hL23 := hm.lay 23 (by norm_num)
    rw [layerBufs_eq] at hL23
    obtain rfl | rfl | rfl : i = 24 ∨ i = 25 ∨ i = 26 := by omega
    · exact hm.lin
    · exact hm.lin
    · show MemL rd [(ipE, D.point), (D.lsOf fs (fps.take 27).dropLast 23, (D.layer 23).chs)]
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact memL_entry hm.lin (by simp [lin])
      · rw [List.dropLast_eq_take, List.length_take, List.take_take, hfl, lsOf_take fs fps (by norm_num)]
        exact memL_entry hL23 (by simp)

/-- **The callees' words lie in the caller's words, the buffers or the earlier layers' buffers.** -/
theorem kids_lin_region (h : D.Ok) (hfl : fps.length = 27) {T : ℕ → ℕ → Prop}
    (hLin : ∀ j x, RegionL (D.lin curE chiE owE ipE slE tbE) x → T j x)
    (hOwn : ∀ j x, RegionL (bufL B D.sizes (D.own B chiE (D.lsOf fs fps))) x → T j x)
    (hPrev : ∀ k < 24, ∀ j, k < j → ∀ x, RegionL (layerBufs (D.layer k)
      (ptr (curE + D.lcur k)) (D.lsOf fs fps k)) x → T j x) :
    ∀ i (hi : i < (D.kids fs B curE chiE owE ipE slE tbE stE).length), ∀ x,
      RegionL ((D.kids fs B curE chiE owE ipE slE tbE stE)[i].Lin (fps.take (i + 1))) x → T i x := by
  intro i hi
  rw [kids_length] at hi
  rcases Nat.lt_or_ge i 24 with hs | hs
  · have e : (D.kids fs B curE chiE owE ipE slE tbE stE)[i]'(by rw [kids_length]; omega) =
        D.layKid fs B chiE curE tbE stE i := by
      simp [kids, List.getElem_append_left (by simpa using hs : i < ((List.range 24).map _).length)]
    rw [e]
    exact layKid_lin_region h hs (by omega) (hLin i) (hOwn i)
      (fun k hk x hx ↦ hPrev k (by omega) i (by omega) x hx)
  · have one : ∀ {L : Main.Layout} {b ws}, (b, ws) ∈ L → ∀ {U : ℕ → Prop},
        (∀ x, RegionL L x → U x) → ∀ x, RegionL [(b, ws)] x → U x :=
      fun hq U hU x hx ↦ hU x (region_sub hq le_rfl le_rfl hx)
    obtain rfl | rfl | rfl : i = 24 ∨ i = 25 ∨ i = 26 := by omega
    · exact hLin 24
    · exact hLin 25
    · show ∀ x, RegionL [(ipE, D.point), (D.lsOf fs (fps.take 27).dropLast 23, (D.layer 23).chs)] x → T 26 x
      intro x ⟨q, hq, hx⟩
      have hx' : RegionL [q] x := ⟨q, List.mem_singleton_self _, hx⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact one (L := D.lin curE chiE owE ipE slE tbE) (by simp [lin]) (hLin 26) x hx'
      · rw [List.dropLast_eq_take, List.length_take, List.take_take, hfl,
          lsOf_take fs fps (by norm_num)] at hx'
        exact one (L := layerBufs (D.layer 23) (ptr (curE + D.lcur 23)) (D.lsOf fs fps 23))
          (by simp [layerBufs_eq]) (hPrev 23 (by norm_num) 26 (by norm_num)) x hx'

end VkData

end
end LeanVM.Guest.B1.VerifySub
