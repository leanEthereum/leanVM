/-
  Rv64mc.Proof.Bus.BusBalB.PCB7

  `add_scaled` into one of the forms with no abort (template labels 727 to 741): `BusBalT.SideB9`'s `b1_4` through
  `add_scaled`'s no-abort contract over lengths at `lo = NEXT` at the entry, `D = 2`. `self` is the owner's form
  `k` (`FormsM`, at most `FB k j` terms, so at most `258`), `other` the block form (at or above `Nc`, at most `81`
  terms), the heap `asB 258 81 2`, closing the block's budget `blkB` (`pre740B`). After it the block carries
  `BX9`: `BXC` at block `j + 1` (the forms by `formsM_add`, the target's bound by `form_step`) with the bound `NEXT`
  after the call, and the block form's Model value (`post740B`).

  ## Main definitions

  * `AS9PreB`, `BX9`, `BGInvB`

  ## Main results

  * `outer_fit`, `own_eq`, `pre740B`, `b1_4B`
-/

import Rv64mc.Proof.Bus.BusBalB.PCB6

namespace Rv64mc.Proof.Bus.BusBalB.PC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx BMem BB RW BKeep FR CC CnMem NCm CPm OW OWm FS GMem BGInv blk_at cmem_bmem cc_buf
  base_m ow_m own_k fs_at pre740 gmem_740 self740)
open Rv64mc.Proof.Layout.AddScaledBG (asB asBS PreBG PostBG SpecBG)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PairT (KeptOrFresh)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- `add_scaled`'s precondition into one of the forms, sealed so that the executor leaves it as one goal. -/
@[irreducible] def AS9PreB (env : Env) (lo : Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreBG env lo 2 regs m

/-- **The outer `add_scaled` within the budget**: it closes block `j`'s `blkB`. -/
theorem outer_fit {k j F O : Nat} (hk : k < 3) (hj : j < 51) (hF : F ≤ 258) (hO : O ≤ 81) :
    bud k j + 47 + 16 * asB 81 5 2 + asB F O 2 ≤ bbB := by
  have h0 := bud_fit hk hj
  unfold blkB at h0
  have h1 := outer_le hF hO
  omega

/-- **After block `j`'s `add_scaled` into its owner's form** (labels 741 on): `BXC` at block `j + 1`, its bound
    `N` at most `NEXT`, block `j` the Model's, and the block form at `sp + 0x3d0` its Model value in `[Nc, N)`. -/
def BX9 (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState) (j : Nat)
    (M : MachineState) : Prop :=
  ∃ (l : Model.LayoutRust) (N Nc : Word) (bf : LeanVM.Protocol.Verifier.Form) (hj : j < (sideBl l k).length),
    BXC env top regs m (bud k (j + 1)) k (j + 1) N.toNat l M ∧ N.toNat ≤ (env.next M).toNat ∧
    Spec.Bus.BusBlockAt env m (BB top k M1 j) (sideBl l k)[j] ∧ Spec.Layout.FormIn Nc N M (CC top) bf ∧
    Layout.LayoutOkB.FormIdxOk (wOf (sideBl l k)[j].owner) bf ∧ (env.next m).toNat ≤ Nc.toNat

/-- At label 741: `BGInv` and `BX9`. -/
def BGInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  BGInv env ret top regs m k M1 t1 t2 t3 cnt j R M ∧ BX9 env top regs m k M1 j M

variable {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **Block `j`'s owner word is the Model owner** of the layout `CX` names, and the block's coordinates are its
    Model coordinates' count. -/
theorem own_eq {k j c i : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word} {l : Model.LayoutRust} {Nc : Word}
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hk3 : k < 3)
    (hM : CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc.toNat M) (hX : CX env top regs m k M1 j c l Nc i M) :
    ∃ hj : j < (sideBl l k).length, (OWm top k M1 j m).toNat = (sideBl l k)[j].owner ∧
      (sideBl l k)[j].owner < 6 ∧ (NCm top k M1 j m).toNat = (sideBl l k)[j].coordinates.length := by
  obtain ⟨⟨-, -, -, -, ⟨bc, -, hLa, hOk, -⟩, -⟩, hj, hb, -⟩ := hX
  obtain ⟨_, -, how⟩ := own_l hC hlim hk3 (cmem_bmem hM) hLa
  have eo := ow_m hC hlim hk3 (cmem_bmem hM)
  have hown := (blk_bounds hOk hj).1
  refine ⟨hj, ?_, hown, ?_⟩
  · rw [← eo]; show (M.getMem (BB top k M1 j + 40#64)).toNat = _
    rw [how, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨⟨ptr, cap, hv, -⟩, -⟩ := hb
    simp only [Layouts.BusBlock.coordinates, BitVec.add_zero] at hv
    show (m.getMem (BB top k M1 j + 16#64)).toNat = _
    rw [← Runtime.VecHdrT.vecLen_eq, hv.len_eq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := hv.len_le; have := hv.cap_lt; omega)

/-- **The block form is `add_scaled`'s `other`** at label 740: its terms in `[Nc, NEXT)`, `self`'s header and
    buffer below `Nc`. -/
theorem othV740 {a : Word} {M : MachineState} {Nc : Word} {acc : List (List Nat × LeanVM.Parameters.E)} {w : Nat}
    (hS : SelfV env Nc (CC top) M acc) (hidx : ∀ t ∈ acc, ∀ i ∈ t.1, i < w) (hw : w ≤ 2 ^ 64)
    (ha : a.toNat + 24 ≤ Nc.toNat)
    (hb : (vecCap M a).toNat = 0 ∨ (vecPtr M a).toNat + 40 * (vecCap M a).toNat ≤ Nc.toNat) :
    Layout.AddScaledF.OthV env Nc (env.next M) a (vecPtr M (CC top)) M acc := by
  obtain ⟨⟨q, cap, hv, -⟩, -⟩ := hS
  rw [hv.ptr_eq]
  exact ⟨hv.elems, Nat.le_refl _, fun t ht i hi => lt_of_lt_of_le (hidx t ht i hi) hw, .inr ha,
    hb.imp id fun h => .inr h⟩

/-- **`add_scaled`'s precondition at label 740**, its heap closing the block's budget. -/
theorem pre740B {k j : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word} {l : Model.LayoutRust} {Nc : Word}
    {R : Reg → Word} (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hCB : CtxB env top regs m) (hk3 : k < 3) (hM : CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc.toNat M)
    (hX : CX env top regs m k M1 j (bud k j + 47 + 16 * asB 81 5 2) l Nc (NCm top k M1 j m).toNat M)
    (h2 : R .x2 = top + 18446744073709550464#64) (h10 : R .x10 = FS top M (OWm top k M1 j m).toNat k)
    (h11 : R .x11 = vecPtr M (CC top)) (h12 : R .x12 = vecLen M (CC top)) : AS9PreB env (env.next m) R M := by
  obtain ⟨hj, eo, hown, en⟩ := own_eq hC hlim hk3 hM hX
  obtain ⟨hXC, _, -, bf, hS, hbl, hbm, hbx⟩ := hX
  have hOk := hXC.2.2.2.2.1.choose_spec.choose_spec.2.1
  obtain ⟨-, hcs16, hcs⟩ := blk_bounds hOk hj
  obtain ⟨ho, hkl⟩ := own_k hlim hM
  obtain ⟨-, g2, g3⟩ := fs_at hM.1 ho hkl
  obtain ⟨Wf, -, hF⟩ := hXC.2.2.2.2.2.2.2.1
  have hFk := hF.2.2 _ hown k hk3
  rw [← eo] at hFk
  obtain ⟨f, hSf, -, hfl, hfm, -⟩ := hFk
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := hM.1.1.1.1.1
  have hT := hXC.1.2
  have hfit := hCB.fit
  have hF1 : (vecLen M (R .x10)).toNat ≤ 258 := by
    rw [h10, (Layout.AddScaledVals.selfV_parts hSf).1]
    exact le_trans hfl (by rw [eo]; exact FB_le hown hk3)
  have hO1 : (R .x12).toNat ≤ 81 := by
    rw [h12, (Layout.AddScaledVals.selfV_parts hS).1, en] at *
    exact le_trans hbl (ct_le (fun c hc => (hcs c hc).1) hcs16)
  have hb := outer_fit hk3 (lt_of_lt_of_le hj (by rw [sideBl_length hOk]; exact shp_len k)) hF1 hO1
  unfold AS9PreB PreBG
  refine ⟨pre740 hlim hM h2 h10 h11 h12, Layout.AddScaledF.hide_iff.mpr ⟨f, bf.terms,
    Model.ofLimbsW (R .x13, R .x14), Nc, env.next M, ⟨by rw [h10]; exact hSf, hnm,
      by rw [h10, h11]; exact othV740 hS (fun t ht i hi => hbx t ht i hi) (wOf_le _) g2 (g3.imp id fun h => h.1),
      by rw [h12, (Layout.AddScaledVals.selfV_parts hS).1], by rw [Model.limbs_ofLimbsW],
      by rw [Model.limbs_ofLimbsW]⟩, Layout.AddScaledBG.monoBound_le hfm hbm⟩, ?_⟩
  unfold Fits asBS
  generalize asB (vecLen M (R .x10)).toNat (R .x12).toNat 2 = X at *
  generalize 16 * asB 81 5 2 = P at *
  omega

/-- **`BXC` across `add_scaled` into form `(o0, s0)`**: the frame words and the ground word kept, every other word
    below `NEXT` but the target's header and buffer; the forms at the next block's bounds below the new `NEXT`. -/
theorem bxc_add {c c' k j N : Nat} {l : Model.LayoutRust} {M X : MachineState} {o0 s0 : Nat}
    (h : BXC env top regs m c k j N l M) (hNM : N ≤ (env.next M).toNat) (hK : BKeep top M X)
    (hh : FR (top.toNat - 512) (top.toNat - 488) M X) (h68 : FR (top.toNat - 1048) (top.toNat - 1040) M X)
    (hg : X.getMem (regs .x12) = M.getMem (regs .x12)) (ho0 : o0 < 6) (hs0 : s0 < 3)
    (hk : ∀ c : Word, c.toNat < (env.next M).toNat → ¬ InRange (FH M (vecPtr M (FHt top)) o0 s0) 24 c →
      ¬ InRange (vecPtr M (FH M (vecPtr M (FHt top)) o0 s0))
        (40 * (vecCap M (FH M (vecPtr M (FHt top)) o0 s0)).toNat) c → X.getMem c = M.getMem c)
    (hN : (env.next M).toNat ≤ (env.next X).toNat) (hc : (env.next X).toNat ≤ (env.next m).toNat + c')
    (hF' : FormT env X (FH M (vecPtr M (FHt top)) o0 s0))
    (hkf : KeptOrFresh env M X (FH M (vecPtr M (FHt top)) o0 s0))
    (hgh : Layout.AddScaledFreshT.Ghost env M (FH M (vecPtr M (FHt top)) o0 s0) X)
    (hT : FormM env (env.next m) (env.next X) X (FH M (vecPtr M (FHt top)) o0 s0) (wOf o0) (FB k (j + 1) o0 s0))
    (hB : ∀ o s, (o ≠ o0 ∨ s ≠ s0) → FB k j o s ≤ FB k (j + 1) o s) (hlim : 1152 ≤ top.toNat) :
    BXC env top regs m c' k (j + 1) (env.next X).toNat l X := by
  obtain ⟨⟨hG, -⟩, hV, hD, hP, ⟨bc, W, hL, hI, hR, hB', hPL, hWN, hPc⟩, hX, h6, ⟨Wf, hWf, hF⟩, hlo⟩ := h
  have hFp : vecPtr X (FHt top) = vecPtr M (FHt top) := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]; exact hK.2.2.2 _ (by tn) (by tn)
  have hFl : vecLen X (FHt top) = vecLen M (FHt top) := by
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]; exact hK.2.2.2 _ (by tn) (by tn)
  have hs3 : s0 < (vecLen M (vecPtr M (FHt top) + BitVec.ofNat 64 (24 * o0))).toNat := by
    rw [(hF.2.1 o0 ho0).1]; exact hs0
  have ho6 : o0 < (vecLen M (FHt top)).toNat := by rw [h6]; exact ho0
  have hW1 : ∀ b : Word, InRange (FH M (vecPtr M (FHt top)) o0 s0) 24 b ∨
      InRange (vecPtr M (FH M (vecPtr M (FHt top)) o0 s0))
        (40 * (vecCap M (FH M (vecPtr M (FHt top)) o0 s0)).toNat) b → W.toNat ≤ b.toNat := by
    intro b hb
    refine (hPc.1.1 b ?_).1
    rcases hb with hb | hb
    · have hb8 : (vecPtr M (vecPtr M (FHt top) + BitVec.ofNat 64 (24 * o0))).toNat + 72 < 2 ^ 64 := by
        have := (hF.2.1 o0 ho0).2; have := Wf.isLt; omega
      have e := fh_toNat (M := M) (P := vecPtr M (FHt top)) (o := o0) hb8 hs0
      unfold InRange at hb
      exact .inr (.inl ⟨o0, ho6, ⟨by omega, by rw [(hF.2.1 o0 ho0).1]; omega⟩⟩)
    · exact .inr (.inr ⟨o0, s0, ho6, hs3, .inl hb⟩)
  have hkW : ∀ b : Word, b.toNat < W.toNat → X.getMem b = M.getMem b := fun b hb =>
    hk b (by omega) (fun h => by have := hW1 b (.inl h); omega) (fun h => by have := hW1 b (.inr h); omega)
  obtain ⟨hB2, hP2⟩ := blm_keep hB' hPL hK hkW hlim
  obtain ⟨hFS', hBF', hpp⟩ := BusBalT.fsep_add hPc.1 hPc.2.1 (by omega) ho6 hs3 hN hk hF' hkf hgh
  have hh' : ∀ c : Word, (top + 18446744073709551104#64).toNat ≤ c.toNat →
      c.toNat < (top + 18446744073709551104#64).toNat + 24 → X.getMem c = M.getMem c := fun x h1 h2 =>
    hh x (by revert h1; tn) (by revert h2; tn)
  have h68' : X.getMem (top + 18446744073709550568#64) = M.getMem (top + 18446744073709550568#64) :=
    h68 _ (by tn) (by tn)
  have hTO := BusBalT.totOk_keep hPc.2.2 hN hh' h68' fun b hb => (hpp b hb).imp id fun h => h.1
  have hF6 := hPc.1
  have hB6 := hPc.2.1
  rw [h6] at hF6 hB6
  obtain ⟨hFM, -⟩ := formsM_add hF hF6 hB6 (by omega) ho0 hs0 hk hN hT hB
  obtain ⟨k1, k2, k3, k4⟩ := hK
  refine ⟨⟨by unfold Transcript.TranscriptOkB.Ground at hG ⊢; rw [hg]; exact hG, hc⟩, ?_, ?_, ?_,
    ⟨bc, W, hL, hI, hR, hB2, hP2, by omega, ?_⟩, fun i hi => ?_, by rw [hFl]; exact h6,
    ⟨env.next X, Nat.le_refl _, by rw [hFp]; exact hFM⟩, fun b hb => ?_⟩
  · unfold ValLenW at hV ⊢; rw [k1 _ (by tn) (by tn)]; exact hV
  · unfold DepthW at hD ⊢; rw [k3 _ (by tn) (by tn)]; exact hD
  · unfold PtLenW at hP ⊢; rw [k2 _ (by tn) (by tn), k3 _ (by tn) (by tn)]; exact hP
  · rw [hFp, hFl]; exact ⟨hFS', hBF', hTO⟩
  · obtain ⟨x1, x2⟩ := hX i hi
    have e : ∀ c, c ≤ 216 → (top + 18446744073709551192#64 + BitVec.ofNat 64 c).toNat = top.toNat - 424 + c :=
      fun c hc => by rw [toNat_add_ofNat (by tn)]; tn
    have r : ∀ c, c ≤ 216 → X.getMem (top + 18446744073709551192#64 + BitVec.ofNat 64 c) =
        M.getMem (top + 18446744073709551192#64 + BitVec.ofNat 64 c) := fun c hc =>
      k4 _ (by rw [e c hc]; omega) (by rw [e c hc]; omega)
    have e16 : top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * i) + 16#64 =
        top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * i + 16) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨?_, by rw [r _ (by omega)]; exact x2⟩
    rw [Runtime.VecHdrT.vecLen_eq, e16, r _ (by omega), ← e16, ← Runtime.VecHdrT.vecLen_eq]; exact x1
  · rw [hFp, hFl] at hb
    rcases hpp b hb with h1 | h1
    · have := hlo b h1; omega
    · omega

/-- **After `add_scaled` into the owner's `Form` `k`** (label 740): `BX9`. -/
theorem post740B {k j : Nat} {M1 M X : MachineState} {t1 t2 t3 cnt : Word} {l : Model.LayoutRust} {Nc : Word}
    {R : Reg → Word} (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hk3 : k < 3)
    (hM : CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc.toNat M)
    (hX : CX env top regs m k M1 j (bud k j + 47 + 16 * asB 81 5 2) l Nc (NCm top k M1 j m).toNat M)
    (h10 : R .x10 = FS top M (OWm top k M1 j m).toNat k)
    (h11 : R .x11 = vecPtr M (CC top)) (h12 : R .x12 = vecLen M (CC top))
    (hf : env.Frame (top + 18446744073709550464#64) (Layout.AddScaledT.OutT R M) M X)
    (hFT : FormT env X (R .x10)) (hkf : KeptOrFresh env M X (R .x10))
    (hgh : Layout.AddScaledFreshT.Ghost env M (R .x10) X)
    (hb : (env.next X).toNat ≤ (env.next M).toNat + asBS 2 R M)
    (hS : Layout.AddScaledF.Hide (∀ f os w lo2 hi2, Layout.AddScaledF.ExtraF env f os w (env.next m) lo2 hi2 R M →
      SelfV env (env.next m) (R .x10) X (Model.addScaledRust f ⟨os⟩ w).terms))
    (hk2 : ∀ a : Word, a.toNat < (env.next M).toNat ∨ (top + 18446744073709550464#64).toNat ≤ a.toNat →
      ¬ Layout.AddScaledT.OutT R M a → X.getMem a = M.getMem a) :
    BX9 env top regs m k M1 j X := by
  obtain ⟨hj, eo, hown, en⟩ := own_eq hC hlim hk3 hM hX
  obtain ⟨hXC, _, hbb, bf, hSb, hbl, hbm, hbx⟩ := hX
  have hOk := hXC.2.2.2.2.1.choose_spec.choose_spec.2.1
  have hlay := env.layout
  obtain ⟨-, hcs16, hcs⟩ := blk_bounds hOk hj
  obtain ⟨ho, hkl⟩ := own_k hlim hM
  obtain ⟨-, g2, g3⟩ := fs_at hM.1 ho hkl
  obtain ⟨Wf, -, hF⟩ := id hXC.2.2.2.2.2.2.2.1
  have hFk := hF.2.2 _ hown k hk3
  obtain ⟨f, hSf, -, hfl, hfm, hfx⟩ := hFk
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := hM.1.1.1.1.1
  have hmN : (env.next m).toNat ≤ Nc.toNat := hM.2.2.2.2.2.2.1
  have hNM : Nc.toNat ≤ (env.next M).toNat := hM.2.2.2.2.2.2.2.1
  have hhe : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.1.1.1.2.1
  have hE : Layout.AddScaledF.ExtraF env f bf.terms (Model.ofLimbsW (R .x13, R .x14)) (env.next m) Nc
      (env.next M) R M :=
    ⟨by rw [h10, eo]; exact hSf, hnm,
      by rw [h10, h11]; exact othV740 hSb (fun t ht i hi => hbx t ht i hi) (wOf_le _) g2 (g3.imp id fun h => h.1),
      by rw [h12, (Layout.AddScaledVals.selfV_parts hSb).1], by rw [Model.limbs_ofLimbsW],
      by rw [Model.limbs_ofLimbsW]⟩
  have hSV := Layout.AddScaledF.hide_iff.mp hS _ _ _ _ _ hE
  have hjs : j < (shp k).length := by rw [← sideBl_length hOk]; exact hj
  have hsh := blk_shape hOk hj
  have hbl' : bf.terms.length ≤ CT (sideBl l k)[j].coordinates (sideBl l k)[j].coordinates.length := by
    rw [← en]; exact hbl
  obtain ⟨s1, s2, s3⟩ := form_step hjs hsh hfl hbl' hfm hbm hfx hbx (Model.ofLimbsW (R .x13, R .x14))
  rw [h10] at hFT hkf hgh hSV
  rw [eo] at hFT hkf hgh hSV
  have esp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  have eC : (CC top).toNat = top.toNat - 176 := by tn
  have hout : ∀ a, Layout.AddScaledT.OutT R M a → a.toNat < Nc.toNat := fun a h => by
    unfold Layout.AddScaledT.OutT at h
    rw [h10] at h
    rcases h with h | h <;> unfold InRange at h
    · omega
    · rcases g3 with h0 | ⟨h0, -⟩ <;> omega
  have kx : ∀ a : Word, top.toNat - 1152 ≤ a.toNat → X.getMem a = M.getMem a := fun a ha =>
    hk2 a (.inr (by omega)) fun h => by have := hout a h; omega
  have fr : ∀ {a b : Nat}, top.toNat - 1152 ≤ a → FR a b M X := fun ha x h1 _ => kx x (by omega)
  have hgT := hC.hT
  have hnX := hf.1
  have hA := outer_le (F := (vecLen M (R .x10)).toNat) (O := (R .x12).toNat) (by
      rw [h10, eo, (Layout.AddScaledVals.selfV_parts hSf).1]
      exact le_trans hfl (FB_le hown hk3))
    (by rw [h12, (Layout.AddScaledVals.selfV_parts hSb).1]; exact le_trans hbl (by
      rw [en]; exact ct_le (fun c hc => (hcs c hc).1) hcs16))
  have hT := hXC.1.2
  have hXC' := bxc_add (c' := bud k (j + 1)) (o0 := (sideBl l k)[j].owner) (s0 := k) hXC hNM
    ⟨fr (by omega), fr (by omega), fr (by omega), fr (by omega)⟩ (fr (by omega)) (fr (by omega))
    (kx _ (by omega)) hown hk3 (fun c hc h1 h2 => hk2 c (.inl hc) fun h => by
      unfold Layout.AddScaledT.OutT at h; rw [h10, eo] at h; exact h.elim h1 h2) hnX (by
      unfold asBS at hb; unfold bud blkB at *
      generalize asB (vecLen M (R .x10)).toNat (R .x12).toNat 2 = Y at *
      generalize 16 * asB 81 5 2 = P at *
      rw [Nat.add_mul] at *
      omega)
    hFT hkf hgh ⟨_, hSV, hSV.1, s1, s2, s3⟩ (fun o s h => by
      by_cases hs : s = k
      · subst hs; exact fb_le_succ hjs
      · exact fb_le_succ hjs) (by omega)
  have hSb' := selfV_congr (env := env) hSb (fun i hi => kx _ (by
      have : (CC top + BitVec.ofNat 64 (8 * i)).toNat = top.toNat - 176 + 8 * i := by
        rw [toNat_add_ofNat (by omega)]; omega
      omega))
    (fun b hb => hk2 b (.inl (BusBalT.foot_of_formIn hSb.1 b hb).2) fun h => by
      have := hout b h; have := (BusBalT.foot_of_formIn hSb.1 b hb).1; omega) hnX
  exact ⟨l, env.next X, Nc, bf, hj, hXC', Nat.le_refl _, hbb, hSb'.1, hbx, hmN⟩

set_option rv_sym.heap true in
/-- **`add_scaled` into the owner's `Form` `k`** (labels 727 to 741), `BX9` after. -/
theorem b1_4B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nS : Nat} (hnS : 1152 + nS ≤ need)
    (hadd : SpecBG env p L.addScaled.idx nS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word)
    (j : Nat)
    (hnext : ∀ R M, BGInvB env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1482, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BFInvB env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1454, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, hk3, h24, h9, h20, Nc, l, hM, hCX⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hadd' : HoldsT env p L.addScaled.idx nS (AS9PreB env (env.next m)) (PostBG env (env.next m) 2)
      Layout.AddScaledT.OutT := by unfold AS9PreB; exact hadd (env.next m) 2
  have hB := hM.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x24 = BitVec.ofNat 64 j ∧
      R .x9 = BitVec.ofNat 64 k ∧ R .x20 = BB top k M1 j := ⟨h2, h8, h24, h9, h20⟩
  have eS := self740 hlim hM hk3
  have hX := PLift.up (And.intro hM hCX)
  clear hB h2 h8 h24 h9 h20 hM hCX
  generalize hBd : BB top k M1 j = B at hR
  rv_introT hR
  rv_symT hp stop [1482] with [hL, hlim, hnS] using [hadd']
  all_goals subst hBd
  · refine pre740B hC hlim hCB hk3 hX.down.1 hX.down.2 ?_ ?_ ?_ ?_ <;>
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
        ite_false]
    · exact eS
    · rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl
    · rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
  · have hb9 := post740B hC hlim hk3 hX.down.1 hX.down.2
      (by simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false]; exact eS)
      (by simp only [updReg, Tactic.rf_get_x11, reduceCtorEq, ite_false]
          rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl)
      (by simp only [updReg, Tactic.rf_get_x12, reduceCtorEq, ite_false]
          rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl)
      hret1_14 ⟨⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, hret1_22⟩ hret1_23 hret1_24
      hret1_25 hret1_26 keep1_2
    rw [eS] at hret1_16 hret1_17 hret1_18 hret1_19 hret1_20 hret1_21 hret1_22 hret1_23 hret1_24
    obtain ⟨hG, ep, el⟩ := gmem_740 hC hW hlim hX.down.1 hret1_14 hret1_27 hret1_15 (fun a h => by
        have h' := h
        simp only [Layout.AddScaledT.OutT, updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at h'
        rw [eS] at h'
        exact h') keep1_1
      ⟨⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, hret1_22⟩ hret1_23 hret1_24
    refine hnext _ _ ⟨⟨rfl, rfl, hk3, rfl, rfl, rfl, rfl, ?_, ?_, hG⟩, hb9⟩
    · simp only [Tactic.rf_get_x22]; rw [ep, Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl
    · simp only [Tactic.rf_get_x21]; rw [el, Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl

end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.b1_4B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.b1_4B
