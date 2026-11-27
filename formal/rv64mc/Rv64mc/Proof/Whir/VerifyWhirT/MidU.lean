/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidU

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6c2: the first glued claim pushed (template steps 537 to
  554, program counters 1074 to 1110): the `Ood` claim's seven words at `ptr + 80 len` (its tag the niche, its point
  the ood point spilled at `sp + 0x50`, `sp + 0x58`), then `glued`'s length bumped (`push1_mem`: `kg_heap` for each
  store past the elements, `kg_len` for the length, with `gluedT_push`).

  ## Main definitions

  * `KB`

  ## Main results

  * `gm_buf`, `kg_heap`, `kg_len`, `ghdr_eq`, `gelem_ood`, `push1_mem`, `el_toNat`, `el_win`, `p1_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidT

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `glued`'s buffer facts: capacity above the length, so its buffer allocated since the entry, live, in a window,
    aligned. -/
theorem gm_buf {env : Env} {top : Word} {m M : MachineState} (h : GM env top m M)
    (hlt : (vecLen M (top + 18446744073709551320#64)).toNat < (vecCap M (top + 18446744073709551320#64)).toNat) :
    (env.next m).toNat ≤ (vecPtr M (top + 18446744073709551320#64)).toNat ∧
      (vecPtr M (top + 18446744073709551320#64)).toNat + 80 * (vecCap M (top + 18446744073709551320#64)).toNat ≤
        (env.next M).toNat ∧ 0x10000000 ≤ (vecPtr M (top + 18446744073709551320#64)).toNat ∧
      (vecPtr M (top + 18446744073709551320#64)).toNat % 8 = 0 ∧
      80 * (vecCap M (top + 18446744073709551320#64)).toNat < 2 ^ 63 := by
  obtain ⟨⟨⟨-, ⟨-, -, hb, hc⟩, -⟩, -⟩, gF, -⟩ := h
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
  rw [Runtime.GrowOne.rvCapAt_eq, ← vecCap_eq] at hc
  rcases hb with hb | ⟨h0, hb, ha⟩
  · omega
  unfold Env.Live at hb
  unfold FreshV at gF
  rcases gF with gF | gF
  · rw [gF] at hlt; simp at hlt
  exact ⟨gF, by omega, h0, ha, by omega⟩

/-- **`KM`, `GM` across a store into `glued`'s buffer** past its elements. -/
theorem kg_heap {env : Env} {ret top a v : Word} {regs : Reg → Word} {m M : MachineState} {lv : Nat}
    (hK : KM env ret top regs m lv M) (hG : GM env top m M) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (ha1 : (vecPtr M (top + 18446744073709551320#64)).toNat + 80 * (vecLen M (top + 18446744073709551320#64)).toNat
      ≤ a.toNat)
    (ha2 : a.toNat + 8 ≤ (vecPtr M (top + 18446744073709551320#64)).toNat +
      80 * (vecCap M (top + 18446744073709551320#64)).toNat) :
    KM env ret top regs m lv (M.setMem a v) ∧ GM env top m (M.setMem a v) ∧
      ∀ c : Word, 18446744073709550912 ≤ c.toNat → (M.setMem a v).getMem (top + c) = M.getMem (top + c) := by
  have hlay := env.layout
  have hlt : (vecLen M (top + 18446744073709551320#64)).toNat < (vecCap M (top + 18446744073709551320#64)).toNat := by
    omega
  obtain ⟨b1, b2, -, -, -⟩ := gm_buf hG hlt
  have hnM := hK.1.1.1.2.1
  obtain ⟨B1, n1⟩ := base_fresh (a := a) (v := v) hK.1 hO0 hlim (by omega) (by omega)
  have kf : ∀ c : Word, 18446744073709550912 ≤ c.toNat → (M.setMem a v).getMem (top + c) = M.getMem (top + c) :=
    fun c h1 => by
      have e := fr_toNat' (top := top) h1 (by omega)
      exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  refine ⟨km_keep hK B1 (by rw [n1]) fun c h1 _ => kf c h1, ?_, kf⟩
  obtain ⟨⟨gV, gE⟩, gF, ag⟩ := hG
  obtain ⟨-, -, -, pM, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  obtain ⟨-, -, -, pX, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 (M.setMem a v)
  obtain ⟨-, -, cM, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  obtain ⟨-, -, cX, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 (M.setMem a v)
  obtain ⟨-, -, cMa, pMa, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
  obtain ⟨-, -, cXa, pXa, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 (M.setMem a v)
  simp only [BitVec.reduceAdd] at pM lM pX lX cMa pMa cXa pXa
  have g0 := kf 18446744073709551320#64 (by decide)
  have g8 := kf 18446744073709551328#64 (by decide)
  have g16 := kf 18446744073709551336#64 (by decide)
  refine ⟨⟨vecT_of3 gV (by rw [n1]) g0 g8 g16, fun k hk => ?_⟩, ?_, ?_⟩
  · rw [lX, g16, ← lM] at hk
    rw [pX, g8, ← pM]
    have e : (vecPtr M (top + 18446744073709551320#64) + BitVec.ofNat 64 (80 * k)).toNat =
        (vecPtr M (top + 18446744073709551320#64)).toNat + 80 * k := toNat_add_ofNat (by omega)
    exact gElem_keep (gE k hk) (by rw [n1]) fun b h1 h2 =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e] at h1 h2; omega))
  · unfold FreshV at gF ⊢; rw [cX, pX, g0, g8, ← cM, ← pM]; exact gF
  · unfold ApartV at ag ⊢
    rw [cXa, pXa, kf _ (by decide), kf _ (by decide), ← cMa, ← pMa, cX, pX, g0, g8, ← cM, ← pM]; exact ag

/-- **`KM`, `GM` across `glued`'s length bumped** over a new element. -/
theorem kg_len {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {lv : Nat}
    (hK : KM env ret top regs m lv M) (hG : GM env top m M) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (hlt : (vecLen M (top + 18446744073709551320#64)).toNat < (vecCap M (top + 18446744073709551320#64)).toNat)
    (hnew : GElemT env M top (vecPtr M (top + 18446744073709551320#64) +
      BitVec.ofNat 64 (80 * (vecLen M (top + 18446744073709551320#64)).toNat))) :
    KM env ret top regs m lv (M.setMem (top + 18446744073709551336#64)
        (vecLen M (top + 18446744073709551320#64) + 1#64)) ∧
      GM env top m (M.setMem (top + 18446744073709551336#64) (vecLen M (top + 18446744073709551320#64) + 1#64)) ∧
      vecLen (M.setMem (top + 18446744073709551336#64) (vecLen M (top + 18446744073709551320#64) + 1#64))
        (top + 18446744073709551320#64) = vecLen M (top + 18446744073709551320#64) + 1#64 ∧
      vecCap (M.setMem (top + 18446744073709551336#64) (vecLen M (top + 18446744073709551320#64) + 1#64))
        (top + 18446744073709551320#64) = vecCap M (top + 18446744073709551320#64) ∧
      vecPtr (M.setMem (top + 18446744073709551336#64) (vecLen M (top + 18446744073709551320#64) + 1#64))
        (top + 18446744073709551320#64) = vecPtr M (top + 18446744073709551320#64) := by
  have hlay := env.layout
  have hnM := hK.1.1.1.2.1
  have hn0 := hK.1.1.1.1
  obtain ⟨-, b2, -, -, b5⟩ := gm_buf hG hlt
  set l := vecLen M (top + 18446744073709551320#64) + 1#64 with hl
  have e := fr_toNat' (top := top) (c := 18446744073709551336#64) (by decide) (by omega)
  obtain ⟨B1, n1⟩ := base_slot (a := top + 18446744073709551336#64) (v := l) hK.1 hO0 hlim (le_trans hn0 hnM)
    (by simp only [BitVec.toNat_ofNat] at e; omega) (by simp only [BitVec.toNat_ofNat] at e; omega)
  have kf : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat ≠ 18446744073709551336 →
      (M.setMem (top + 18446744073709551336#64) l).getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    have e' := fr_toNat' (top := top) h1 (by omega)
    exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by simp only [BitVec.toNat_ofNat] at e; omega))
  have kh : ∀ b : Word, b.toNat < (env.next M).toNat →
      (M.setMem (top + 18446744073709551336#64) l).getMem b = M.getMem b := fun b hb =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by simp only [BitVec.toNat_ofNat] at e; omega))
  obtain ⟨-, -, cM, pM, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  obtain ⟨-, -, cX, pX, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64
    (M.setMem (top + 18446744073709551336#64) l)
  obtain ⟨-, -, cMa, pMa, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
  obtain ⟨-, -, cXa, pXa, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64
    (M.setMem (top + 18446744073709551336#64) l)
  simp only [BitVec.reduceAdd] at cM pM lM cX pX lX cMa pMa cXa pXa
  have g0 := kf 18446744073709551320#64 (by decide) (by decide)
  have g8 := kf 18446744073709551328#64 (by decide) (by decide)
  have eL : vecLen (M.setMem (top + 18446744073709551336#64) l) (top + 18446744073709551320#64) = l := by
    rw [lX, MachineState.getMem_setMem_eq]
  have eC : vecCap (M.setMem (top + 18446744073709551336#64) l) (top + 18446744073709551320#64) =
      vecCap M (top + 18446744073709551320#64) := by rw [cX, cM, g0]
  have hgl := gm_live hG
  obtain ⟨gT, gF, ag⟩ := hG
  have eg : (vecPtr M (top + 18446744073709551320#64) +
      BitVec.ofNat 64 (80 * (vecLen M (top + 18446744073709551320#64)).toNat)).toNat =
      (vecPtr M (top + 18446744073709551320#64)).toNat + 80 * (vecLen M (top + 18446744073709551320#64)).toNat :=
    toNat_add_ofNat (by omega)
  refine ⟨km_keep hK B1 (by rw [n1]) fun c h1 h2 => kf c h1 fun he => h2 (by unfold KW; omega),
    ⟨gluedT_push gT hlt (by rw [← cX, ← cM, eC]) (by rw [BitVec.add_assoc]; exact kf _ (by decide) (by decide))
      (by rw [eL, hl, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega) (by rw [n1])
      (fun b h1 h2 => kh b (by omega))
      (gElem_keep hnew (by rw [n1]) fun b h1 h2 => kh b (by omega)), ?_, ?_⟩, eL, eC, by rw [pX, g8, ← pM]⟩
  · unfold FreshV at gF ⊢; rw [eC, pX, g8, ← pM]; exact gF
  · unfold ApartV at ag ⊢
    rw [cXa, pXa, kf _ (by decide) (by decide), kf _ (by decide) (by decide), ← cMa, ← pMa, eC, pX, g8, ← pM]
    exact ag

/-- `glued`'s header read through frame words kept. -/
theorem ghdr_eq {top : Word} {M X : MachineState}
    (h : ∀ c : Word, 18446744073709550912 ≤ c.toNat → X.getMem (top + c) = M.getMem (top + c)) :
    vecPtr X (top + 18446744073709551320#64) = vecPtr M (top + 18446744073709551320#64) ∧
      vecLen X (top + 18446744073709551320#64) = vecLen M (top + 18446744073709551320#64) ∧
      vecCap X (top + 18446744073709551320#64) = vecCap M (top + 18446744073709551320#64) := by
  obtain ⟨-, -, cM, pM, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  obtain ⟨-, -, cX, pX, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 X
  simp only [BitVec.reduceAdd] at cM pM lM cX pX lX
  rw [cM, pM, lM, cX, pX, lX, h _ (by decide), h _ (by decide), h _ (by decide)]
  exact ⟨rfl, rfl, rfl⟩

/-- An `Ood` glued claim at `g`: its tag the niche, its point `OwnSlice`. -/
theorem gelem_ood {env : Env} {X : MachineState} {top g a l : Word} (hw : InWin env g 80) (ha : g.toNat % 8 = 0)
    (h0 : X.getMem g = 18446744073709551615#64) (h16 : X.getMem (g + BitVec.ofNat 64 16) = a)
    (h24 : X.getMem (g + BitVec.ofNat 64 24) = l) (hO : OwnSlice env X top a l.toNat) : GElemT env X top g :=
  ⟨hw, ha, fun _ => by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl,
    show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, h16, h24]; exact hO, fun e => (e h0).elim⟩

/-- **The first glued claim pushed** (the `Ood` claim): seven words of the element at `g = ptr + 80 len`, its tag the
    niche and its point the ood point's, then the length bumped. -/
theorem push1_mem {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv : Nat}
    {g v1 v2 v3 v4 v5 v6 : Word}
    (hK : KM env ret top regs m lv M) (hG : GM env top m M) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (hlt : (vecLen M (top + 18446744073709551320#64)).toNat < (vecCap M (top + 18446744073709551320#64)).toNat)
    (hg : g = M.getMem (top + 18446744073709551328#64) +
      (vecLen M (top + 18446744073709551320#64) <<< 6 + vecLen M (top + 18446744073709551320#64) <<< 4))
    (hv2 : v2 = M.getMem (top + 18446744073709550992#64)) (hv3 : v3 = M.getMem (top + 18446744073709551000#64))
    (hX : X = (((((((M.setMem g 18446744073709551615#64).setMem (g + 8#64) v1).setMem (g + 16#64) v2).setMem
      (g + 24#64) v3).setMem (g + 56#64) v4).setMem (g + 64#64) v5).setMem (g + 72#64) v6).setMem
        (top + 18446744073709551336#64) (vecLen M (top + 18446744073709551320#64) + 1#64)) :
    KM env ret top regs m lv X ∧ GM env top m X ∧
      vecLen X (top + 18446744073709551320#64) = vecLen M (top + 18446744073709551320#64) + 1#64 ∧
      vecCap X (top + 18446744073709551320#64) = vecCap M (top + 18446744073709551320#64) ∧
      vecPtr X (top + 18446744073709551320#64) = vecPtr M (top + 18446744073709551320#64) := by
  have hlay := env.layout
  obtain ⟨b1, b2, b3, b4, b5⟩ := gm_buf hG hlt
  obtain ⟨-, -, -, pM, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  simp only [BitVec.reduceAdd] at pM
  set n := vecLen M (top + 18446744073709551320#64) with hn
  set q := vecPtr M (top + 18446744073709551320#64) with hq
  have hqn : q.toNat = (vecPtr M (top + 18446744073709551320#64)).toNat := by rw [hq]
  have hnn : n.toNat = (vecLen M (top + 18446744073709551320#64)).toNat := by rw [hn]
  have h80 : n <<< 6 + n <<< 4 = BitVec.ofNat 64 (80 * n.toNat) := by
    rw [shl_m, shl_m, BitVec.ofNat_add_ofNat]; congr 1; omega
  have hg' : g = q + BitVec.ofNat 64 (80 * n.toNat) := by rw [hg, h80, ← pM]
  have eg : g.toNat = q.toNat + 80 * n.toNat := by rw [hg']; exact toNat_add_ofNat (by omega)
  have eo : ∀ c : Nat, c < 80 → (g + BitVec.ofNat 64 c).toNat = g.toNat + c := fun c hc =>
    toNat_add_ofNat (by omega)
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl,
    show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, show (56#64 : Word) = BitVec.ofNat 64 56 from rfl,
    show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, show (72#64 : Word) = BitVec.ofNat 64 72 from rfl] at hX
  -- the seven stores
  have step : ∀ {N : MachineState} (c : Nat) (w : Word), c + 8 ≤ 80 → KM env ret top regs m lv N →
      GM env top m N →
      (∀ c' : Word, 18446744073709550912 ≤ c'.toNat → N.getMem (top + c') = M.getMem (top + c')) →
      KM env ret top regs m lv (N.setMem (g + BitVec.ofNat 64 c) w) ∧
        GM env top m (N.setMem (g + BitVec.ofNat 64 c) w) ∧
        ∀ c' : Word, 18446744073709550912 ≤ c'.toNat →
          (N.setMem (g + BitVec.ofNat 64 c) w).getMem (top + c') = M.getMem (top + c') := by
    intro N c w hc hKN hGN hfN
    obtain ⟨p1, l1, c1⟩ := ghdr_eq hfN
    obtain ⟨k1, g1, f1⟩ := kg_heap (a := g + BitVec.ofNat 64 c) (v := w) hKN hGN hO0 hlim
      (by rw [p1, l1, eo c (by omega)]; omega) (by rw [p1, c1, eo c (by omega)]; omega)
    exact ⟨k1, g1, fun c' h => (f1 c' h).trans (hfN c' h)⟩
  have S0 := step (N := M) 0 18446744073709551615#64 (by omega) hK hG fun _ _ => rfl
  rw [show g + BitVec.ofNat 64 0 = g from BitVec.add_zero g] at S0
  have S1 := step 8 v1 (by omega) S0.1 S0.2.1 S0.2.2
  have S2 := step 16 v2 (by omega) S1.1 S1.2.1 S1.2.2
  have S3 := step 24 v3 (by omega) S2.1 S2.2.1 S2.2.2
  have S4 := step 56 v4 (by omega) S3.1 S3.2.1 S3.2.2
  have S5 := step 64 v5 (by omega) S4.1 S4.2.1 S4.2.2
  have S6 := step 72 v6 (by omega) S5.1 S5.2.1 S5.2.2
  obtain ⟨p6, l6, c6⟩ := ghdr_eq S6.2.2
  have hnM := hK.1.1.1.2.1
  have e8 := eo 8 (by omega)
  have e16 := eo 16 (by omega)
  have e24 := eo 24 (by omega)
  have e56 := eo 56 (by omega)
  have e64 := eo 64 (by omega)
  have e72 := eo 72 (by omega)
  refine (fun L => ?_) (kg_len S6.1 S6.2.1 hO0 hlim (by rw [l6, c6]; exact hlt) ?_)
  · rw [l6] at L
    subst hX
    exact ⟨L.1, L.2.1, by rw [L.2.2.1], by rw [L.2.2.2.1, c6], by rw [L.2.2.2.2, p6]⟩
  rw [p6, l6, ← hg']
  refine gelem_ood (a := M.getMem (top + 18446744073709550992#64)) (l := M.getMem (top + 18446744073709551000#64))
    (.inl ⟨by omega, by omega⟩) (by omega) ?_ ?_ ?_ ?_
  · simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_ne,
      MachineState.getMem_setMem_eq]
  · simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_ne,
      MachineState.getMem_setMem_eq]
    exact hv2
  · simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_ne,
      MachineState.getMem_setMem_eq]
    exact hv3
  · have hop := S6.1.2.2.2.2.2.1
    unfold OP at hop
    rw [S6.2.2 _ (by decide), S6.2.2 _ (by decide)] at hop
    exact hop

/-- The element at `len` of `glued`, as the code addresses it (`ptr + (len << 6) + (len << 4)`), as a number. -/
theorem el_toNat {env : Env} {top : Word} {m M : MachineState} (hG : GM env top m M)
    (hlt : (vecLen M (top + 18446744073709551320#64)).toNat < (vecCap M (top + 18446744073709551320#64)).toNat) :
    (M.getMem (top + 18446744073709551328#64) + (vecLen M (top + 18446744073709551320#64) <<< 6 +
      vecLen M (top + 18446744073709551320#64) <<< 4)).toNat =
      (vecPtr M (top + 18446744073709551320#64)).toNat + 80 * (vecLen M (top + 18446744073709551320#64)).toNat := by
  obtain ⟨-, b2, -, -, b5⟩ := gm_buf hG hlt
  obtain ⟨-, -, -, pM, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  simp only [BitVec.reduceAdd] at pM
  rw [shl_m, shl_m, BitVec.ofNat_add_ofNat, ← pM]
  rw [show 2 ^ 6 * (vecLen M (top + 18446744073709551320#64)).toNat +
      2 ^ 4 * (vecLen M (top + 18446744073709551320#64)).toNat =
      80 * (vecLen M (top + 18446744073709551320#64)).toNat by omega]
  exact toNat_add_ofNat (by omega)

/-- A word `c` of the element at `len` of `glued` passes the access check, aligned. -/
theorem el_win {env : Env} {top : Word} {m M : MachineState} (hG : GM env top m M) (hW : Windows env top m)
    (hlt : (vecLen M (top + 18446744073709551320#64)).toNat < (vecCap M (top + 18446744073709551320#64)).toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) {a : Word}
    (ha : a.toNat = (vecPtr M (top + 18446744073709551320#64)).toNat +
      80 * (vecLen M (top + 18446744073709551320#64)).toNat) (c : Nat) (hc : c + 8 ≤ 80) (hc8 : c % 8 = 0) :
    inWindow (a + BitVec.ofNat 64 c) 8 = true ∧ (a + BitVec.ofNat 64 c).toNat % 8 = 0 := by
  obtain ⟨-, b2, b3, b4, b5⟩ := gm_buf hG hlt
  have e : (a + BitVec.ofNat 64 c).toNat = a.toNat + c := toNat_add_ofNat (by omega)
  have hw : InWin env (a + BitVec.ofNat 64 c) 8 := .inl ⟨by omega, by omega⟩
  exact ⟨hw.inWindow hW, by omega⟩

/-- **After the first push** (step 555): the stack pointer, `glued`'s length `x25`, one more than `x9`, its
    capacity `x26` and pointer `x20`, `alphas`' length `x27` read from `sp + 0x130`, `KM`, `GM`. -/
def KB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (X : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ R .x25 = vecLen X (top + 18446744073709551320#64) ∧
    R .x25 = R .x9 + 1#64 ∧ R .x26 = vecCap X (top + 18446744073709551320#64) ∧
    R .x20 = vecPtr X (top + 18446744073709551320#64) ∧ R .x27 = X.getMem (top + 18446744073709551216#64) ∧
    KM env ret top regs m lv X ∧ GM env top m X

set_option rv_sym.heap true in
/-- **The `Ood` claim pushed** (steps 537 to 554). -/
theorem p1_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hok : ∀ R X, KB env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1110, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, KA env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1074, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨h2, h19, h9, h26, hlt, hK, hG⟩
  have hB := hK.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h19 h9)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := hstk
  have hX := PLift.up (And.intro hK hG)
  clear hK hG
  rv_symT hp stop [1110] with [hlim]
  all_goals
    obtain ⟨hK, hG⟩ := hX.down
    have hlay := env.layout
    have eg := el_toNat hG hlt
    have W := el_win hG hW hlt hnM eg
    obtain ⟨-, b2, -, -, b5⟩ := gm_buf hG hlt
    have w0 := W 0 (by omega) (by omega)
    rw [BitVec.add_zero] at w0
  · exact w0.1
  · exact w0.2
  · exact (W 8 (by omega) (by omega)).1
  · exact (W 8 (by omega) (by omega)).2
  · exact (W 16 (by omega) (by omega)).1
  · exact (W 16 (by omega) (by omega)).2
  · exact (W 24 (by omega) (by omega)).1
  · exact (W 24 (by omega) (by omega)).2
  · exact (W 56 (by omega) (by omega)).1
  · exact (W 56 (by omega) (by omega)).2
  · exact (W 64 (by omega) (by omega)).1
  · exact (W 64 (by omega) (by omega)).2
  · exact (W 72 (by omega) (by omega)).1
  · exact (W 72 (by omega) (by omega)).2
  set g := M.getMem (top + 18446744073709551328#64) + (vecLen M (top + 18446744073709551320#64) <<< 6 +
    vecLen M (top + 18446744073709551320#64) <<< 4) with hg
  gen_mem
  have hb : ∀ c : Word, c.toNat ≤ 72 → (g + c).toNat < env.stackLimit.toNat := fun c hc =>
    lt_of_le_of_lt (b := g.toNat + c.toNat) (by rw [BitVec.toNat_add]; exact Nat.mod_le _ _) (by omega)
  have e992 : (top + 18446744073709550992#64).toNat = top.toNat - 624 := by tn
  have e1000 : (top + 18446744073709551000#64).toNat = top.toNat - 616 := by tn
  have hg0 : g.toNat < env.stackLimit.toNat := by omega
  obtain ⟨K1, G1, l1, c1, p1⟩ := push1_mem hK hG hO0 hlim hlt hg
    (by rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by have := hb 8#64 (by decide); omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))])
    (by rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by have := hb 16#64 (by decide); omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by have := hb 8#64 (by decide); omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))])
    hXe.symm
  obtain ⟨-, -, -, pM, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  simp only [BitVec.reduceAdd] at pM
  have e1216 : (top + 18446744073709551216#64).toNat = top.toNat - 400 := by tn
  have hb8 := hb 8#64 (by decide)
  have hb16 := hb 16#64 (by decide)
  have hb24 := hb 24#64 (by decide)
  have hb56 := hb 56#64 (by decide)
  have hb64 := hb 64#64 (by decide)
  have hb72 := hb 72#64 (by decide)
  have e1336 : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
  refine hok _ _ ⟨rfl, l1.symm, rfl, by rw [c1]; exact h26, by rw [p1, pM]; rfl, ?_, K1, G1⟩
  show _ = X.getMem (top + 18446744073709551216#64)
  rw [← hXe]
  simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_ne]
  rfl

end Rv64mc.Proof.Whir.VerifyWhirT
