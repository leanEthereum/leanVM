/-
  Rv64mc.Proof.Bus.BusBalW.Block.P5

  The facts `add_scaled` into the owner's `Form` `k` (template labels 727 to 741) needs with values, for a re-run
  of `BusBalT.b1_4`. Its
  functional precondition: `self` the owner's `Form` `k`, a `self` value by the forms' values and `FormsSep` (`VB`,
  carried from label 692 by `Low`), `other` the constant form's terms (a `self` value over `[NEXT Ms, NEXT)`,
  apart from `self`, a piece below `NEXT Ms`), the weight `T2[j]`'s limbs in `x27`, `x25`. After it, `VB` with the
  forms updated at `(owner, k)` (`vb_740`: `Forms740.formsV_740`, the four buffers apart from the pieces before and
  below `NEXT`, so apart from the pieces after) and the constant form's value kept (`selfV_foot`).

  ## Main definitions

  * `BGInvG`

  ## Main results

  * `selfV_foot`, `vb_740`
-/

import Rv64mc.Proof.Bus.BusBalW.Block.P4
import Rv64mc.Proof.Bus.BusBalW.Block.Forms740

namespace Rv64mc.Proof.Bus.BusBalW.Block

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.AddScaledF (Hide hide_iff ExtraF OthV)
open Rv64mc.Proof.Layout.PairT (KeptOrFresh)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)
open LeanVM.Parameters (E)
open LeanVM.Protocol.Verifier (Form BusBlock)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- At label 741 with values: `BGInv`; `VB` of the forms `fs`; the constant form holding the block's form `bf` over
    `[lo, NEXT)`. -/
def BGInvG (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat)
    (M1 : MachineState) (t1 t2 t3 cnt : Word) (j : Nat) (x : Fix) (fs : List (List Form)) (lo : Word) (bf : Form)
    (R : Reg → Word) (M : MachineState) : Prop :=
  BGInv env ret top regs m k M1 t1 t2 t3 cnt j R M ∧ VB env a top k M1 t1 t2 x fs M ∧
    SelfV env lo (CC top) M bf.terms

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **A `self` value kept** by a memory agreeing on its header and its heap, `NEXT` no lower. -/
theorem selfV_foot {lo h : Word} {M X : MachineState} {ts : List (List Nat × E)} (hS : SelfV env lo h M ts)
    (hhd : ∀ j, j < 3 → X.getMem (h + BitVec.ofNat 64 (8 * j)) = M.getMem (h + BitVec.ofNat 64 (8 * j)))
    (hft : ∀ b, FormFoot M h b → X.getMem b = M.getMem b) (hN : (env.next M).toNat ≤ (env.next X).toNat) :
    SelfV env lo h X ts := by
  obtain ⟨hF, hsep⟩ := hS
  obtain ⟨el, hle, hcb⟩ := form_parts hF
  have hle' : ts.length ≤ (vecCap M h).toNat := hle
  have ep : vecPtr X h = vecPtr M h := hhd 1 (by omega)
  have ec : vecCap X h = vecCap M h := by have := hhd 0 (by omega); simpa [vecCap, Layouts.Vec.cap] using this
  refine ⟨Layout.AddScaledVals.formIn_mono (formIn_foot hF hhd hft) hN, fun t ht => ?_⟩
  rw [ep, ec]
  have hnx := (env.next M).isLt
  have hq : (vecPtr M h).toNat + 40 * (vecCap M h).toNat < 2 ^ 64 := by
    rcases hcb with h0 | ⟨-, h2⟩
    · omega
    · omega
  have eT : (vecPtr M h + BitVec.ofNat 64 (40 * t) + 8#64).toNat = (vecPtr M h).toNat + 40 * t + 8 := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have k8 := hft (vecPtr M h + BitVec.ofNat 64 (40 * t) + 8#64) (.inl (by unfold InRange; rw [eT]; omega))
  have := hsep t ht
  unfold Layout.AddScaledVals.Sep at this ⊢
  rw [k8]
  exact this

/-- **`VB` across `add_scaled` into the `Form` `s0` of the `Vec<Form>` `o`**, its value after `g`: the forms
    updated there, the four buffers and the frame's words kept. -/
theorem vb_740 {out' : Word → Prop} {a : Arg} {k : Nat} {M1 M X : MachineState} {t1 t2 t3 : Word} {x : Fix}
    {fs : List (List Form)} {o s0 : Nat} {g : Form} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : DMem env ret top regs m k M1 t1 t2 t3 M)
    (hV : VB env a top k M1 t1 t2 x fs M) (ho : o < fs.length) (hs : s0 < fs[o].length)
    (hf : env.Frame (top + 18446744073709550464#64) out' M X) (hc : X.code = M.code) (hst : env.Static X)
    (hout : ∀ a, out' a → InRange (FS top M o s0) 24 a ∨
      InRange (vecPtr M (FS top M o s0)) (40 * (vecCap M (FS top M o s0)).toNat) a)
    (hk : ∀ a : Word, top + 18446744073709550464#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hF' : FormT env X (FS top M o s0)) (hkf : KeptOrFresh env M X (FS top M o s0))
    (hg : Layout.AddScaledFreshT.Ghost env M (FS top M o s0) X) (hSV : SelfV env 0#64 (FS top M o s0) X g.terms)
    (hSB : SB env a top k M1 t1 t2 x) :
    VB env a top k M1 t1 t2 x (fs.set o (fs[o].set s0 g)) X ∧ DMem env ret top regs m k M1 t1 t2 t3 X ∧
      (∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ a.toNat) → ¬ out' a →
        X.getMem a = M.getMem a) ∧ KO env top M X := by
  obtain ⟨d1, d2, d3, d4, e0, e1, hfv, hsep⟩ := hV
  obtain ⟨en, -, eo, bo, -⟩ := forms_get hfv ho hs
  have ho' : o < (vecLen M (FH top)).toNat := by rw [en]; exact ho
  have hs' : s0 < (vecLen M (vecPtr M (FH top) + BitVec.ofNat 64 (24 * o))).toNat := by rw [eo]; exact hs
  obtain ⟨hD', kk⟩ := dmem_add hC hlim h ho' hs' hf hc hst hout hk hF' hkf hg
  have hnM := h.1.1.1.2.1
  obtain ⟨-, -, -, -, -, -, -, M0, -, hS0, -, -, hFS, hBF, -⟩ := h
  have hlay := env.layout
  have hnx := (env.next M).isLt
  obtain ⟨-, -, hpp⟩ := fsep_add hFS hBF (by have := hS0.1; omega) ho' hs' hf.1
    (fun c hc h1 h2 => kk c (.inl hc) fun h => (hout c h).elim h1 h2) hF' hkf hg
  have hpc : ∀ c, out' c → FPiece M (vecPtr M (FH top)) (vecLen M (FH top)).toNat c := fun c h => by
    rcases hout c h with h | h
    · refine .inr (.inl ⟨o, ho', ?_⟩)
      have e : (FS top M o s0).toNat = (vecPtr M (vecPtr M (FH top) + BitVec.ofNat 64 (24 * o))).toNat + 24 * s0 :=
        toNat_add_ofNat (by have := bo; simp only [FH] at this; omega)
      unfold InRange at h ⊢; rw [eo]; omega
    · exact .inr (.inr ⟨o, s0, ho', hs', .inl h⟩)
  have hlo : ∀ c, out' c → c.toNat < (env.next M).toNat := fun c h => (hFS.1 c (hpc c h)).2
  have hfr : ∀ c : Word, top.toNat - 1152 ≤ c.toNat → X.getMem c = M.getMem c := fun c hc =>
    kk c (.inr hc) fun h => by have := hlo c h; omega
  have hH : ∀ jj, jj < 3 →
      X.getMem (FH top + BitVec.ofNat 64 (8 * jj)) = M.getMem (FH top + BitVec.ofNat 64 (8 * jj)) :=
    fun jj hj => hfr _ (by
      simp only [FH]; rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
  have ePX : vecPtr X (FH top) = vecPtr M (FH top) := hH 1 (by omega)
  have eLX : vecLen X (FH top) = vecLen M (FH top) := hH 2 (by omega)
  have hfs : ∀ c : Word, env.heapEnd.toNat ≤ c.toNat → c.toNat < env.stackLimit.toNat → c ≠ env.nextAddr →
      X.getMem c = M.getMem c := fun c h1 h2 h3 =>
    frame_static hf (fun c h => .inl (by have := hlo c h; omega)) h1 h2 h3
  have hdat : ∀ q (xs : List E), DataAt env top M q xs → (∀ b, InRange q (16 * xs.length) b →
      env.heapEnd.toNat ≤ b.toNat → b.toNat < env.stackLimit.toNat ∧ b ≠ env.nextAddr) →
      DataAt env top X q xs := fun q xs hd hs' => by
    obtain ⟨h1, h2, h3⟩ := hd
    have hX1 := hf.2.1
    refine ⟨h1.keep fun b hb => ?_, h2.imp_left fun h => by unfold Env.Live at h ⊢; have := hf.1; omega,
      fun b hb hb' => ?_⟩
    · have hb2 : InRange q (16 * xs.length) b := by simpa [Layouts.E.byteSize] using hb
      by_cases hh : env.heapEnd.toNat ≤ b.toNat
      · exact hfs b hh (hs' b hb2 hh).1 (hs' b hb2 hh).2
      rcases h2 with h2 | h2
      · unfold Env.Live at h2
        exact kk b (.inl (by unfold InRange at hb2; omega)) fun h => h3 b hb2 (hpc b h)
      · unfold InRange at hb2; omega
    rw [ePX, eLX] at hb'
    rcases hpp b hb' with h' | h'
    · exact h3 b hb h'
    · unfold InRange at hb
      rcases h2 with h2 | h2
      · unfold Env.Live at h2; omega
      · omega
  obtain ⟨hfv', hsep'⟩ := formsV_740 hfv hsep hFS ho hs hf.1 hH
    (fun c hc h1 h2 => kk c (.inl hc) fun h => (hout c h).elim h1 h2) hSV
  refine ⟨⟨hdat _ _ d1 fun b hb => hSB b (.inl hb), hdat _ _ d2 fun b hb => hSB b (.inr (.inl hb)),
    hdat _ _ d3 fun b hb => hSB b (.inr (.inr (.inl hb))), hdat _ _ d4 fun b hb => hSB b (.inr (.inr (.inr hb))),
    ?_, ?_, hfv', hsep'⟩, hD', kk,
    ⟨hf.1, fun c hc hp => kk c (.inl hc) fun h => hp (hpc c h), fun c hc => hfr c (by omega), fun b hb => ?_, hfs⟩⟩
  rotate_left 2
  · rw [ePX, eLX] at hb
    exact (hpp b hb).imp id fun h => h.1
  · rw [hfr _ (by tn)]; exact e0
  · rw [hfr _ (by tn)]; exact e1

end Rv64mc.Proof.Bus.BusBalW.Block

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Block.vb_740' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Block.vb_740
