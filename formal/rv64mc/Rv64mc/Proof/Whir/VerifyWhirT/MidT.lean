/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidT

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6c1: the level's end, to the first glued claim's push
  (template steps 518 to 536, program counters 1036 to 1074): `E::mul`, the two spills, `glued`'s capacity and
  length, `RawVec<GluedClaim>::grow_one` when full. `KM` is what the level's end keeps besides `glued`, `GM` the
  glued claims' facts; `kg_st`, `kg_call0`, `kg_grow` carry both across a spill, a call writing nothing of the
  caller's, and `glued`'s `grow_one`.

  ## Main definitions

  * `KW`, `KM`, `GM`, `KA`

  ## Main results

  * `km_of_qm`, `km_keep`, `gm_keep`, `gm_live`, `kg_st`, `kg_call0`, `kg_grow`, `gl1_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidS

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

/-- The frame words (offsets `k` from `sp`) the level's end writes besides `glued`'s header: `sp + 0x118`,
    `sp + 0x128`, and `glued`'s header `[sp + 0x198, sp + 0x1b0)`. -/
def KW (k : Nat) : Prop := k = 280 ∨ k = 296 ∨ (408 ≤ k ∧ k < 432)

instance (k : Nat) : Decidable (KW k) := by unfold KW; infer_instance

/-- **What the level's end keeps besides `glued`**: `BaseM`, `LvW`, `alphas` (its vector, cached pointer,
    freshness), the ood point (`OP`), the query weights (`WS`), the queries' capacity not the niche, the queries'
    slice, `alphas`' length at `sp + 0x130`. -/
def KM (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (X : MachineState) : Prop :=
  BaseM env ret top regs m X ∧ LvW env top regs lv X ∧ VecT env X (top + 18446744073709551296#64) 16 ∧
    X.getMem (top + 18446744073709551168#64) = vecPtr X (top + 18446744073709551296#64) ∧
    FreshV env m X (top + 18446744073709551296#64) ∧ OP env top X ∧ WS env top X ∧
    X.getMem (top + 18446744073709550960#64) ≠ 18446744073709551615#64 ∧
    InducedWeightT.SliceN env (X.getMem (top + 18446744073709550936#64)) (X.getMem (top + 18446744073709550928#64))
      8 ∧
    X.getMem (top + 18446744073709551216#64) = vecLen X (top + 18446744073709551296#64)

/-- **`glued`'s facts**: `GluedT`, its buffer allocated since the entry, apart from `alphas`'. -/
def GM (env : Env) (top : Word) (m X : MachineState) : Prop :=
  GluedT env X top (top + 18446744073709551320#64) ∧ FreshV env m X (top + 18446744073709551320#64) ∧
    ApartV X (top + 18446744073709551296#64) 16 (top + 18446744073709551320#64) 80

/-- `QM` gives `KM` and `GM`. -/
theorem km_of_qm {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState} {lv : Nat} {X : MachineState}
    (h : QM env ret top regs m lv X) : KM env ret top regs m lv X ∧ GM env top m X := by
  obtain ⟨hN, -, hOP, hWS, h30, hq, hV⟩ := h
  exact ⟨⟨hN.lv.base, hN.lv.w, hN.lv.aV, hN.lv.aP, hN.lv.aF, hOP, hWS, h30, hq, hV⟩, hN.lv.g, hN.lv.gF, hN.lv.ag⟩

/-- **`KM` kept** by a memory with `BaseM`, `NEXT` no lower, agreeing on the frame words outside `KW`. -/
theorem km_keep {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv : Nat}
    (h : KM env ret top regs m lv M) (hB : BaseM env ret top regs m X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ c : Word, 18446744073709550912 ≤ c.toNat → ¬ KW (c.toNat - 18446744073709550912) →
      X.getMem (top + c) = M.getMem (top + c)) : KM env ret top regs m lv X := by
  obtain ⟨-, w, aV, aP, aF, hOP, hWS, h30, hq, hV⟩ := h
  have k : ∀ c : Word, 18446744073709550912 ≤ c.toNat → ¬ KW (c.toNat - 18446744073709550912) →
      X.getMem (top + c) = M.getMem (top + c) := hk
  obtain ⟨-, -, cX, pX, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  obtain ⟨-, -, cM, pM, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
  simp only [BitVec.reduceAdd] at cX pX lX cM pM lM
  have a0 := k 18446744073709551296#64 (by decide) (by decide)
  have a8 := k 18446744073709551304#64 (by decide) (by decide)
  have a16 := k 18446744073709551312#64 (by decide) (by decide)
  refine ⟨hB, ?_, vecT_of3 aV hn a0 a8 a16, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · rw [k 18446744073709551168#64 (by decide) (by decide), pX, a8, ← pM]; exact aP
  · unfold FreshV at aF ⊢; rw [cX, pX, a0, a8, ← cM, ← pM]; exact aF
  rotate_right
  · unfold LvW at w ⊢
    rw [k 18446744073709551152#64 (by decide) (by decide), k 18446744073709551016#64 (by decide) (by decide),
      k 18446744073709551112#64 (by decide) (by decide), k 18446744073709551040#64 (by decide) (by decide),
      k 18446744073709551024#64 (by decide) (by decide), k 18446744073709551104#64 (by decide) (by decide),
      k 18446744073709551120#64 (by decide) (by decide), k 18446744073709551096#64 (by decide) (by decide),
      k 18446744073709551032#64 (by decide) (by decide), k 18446744073709551160#64 (by decide) (by decide),
      k 18446744073709551080#64 (by decide) (by decide)]
    exact w
  · unfold OP at hOP ⊢
    rw [k 18446744073709550992#64 (by decide) (by decide), k 18446744073709551000#64 (by decide) (by decide)]
    exact ownSlice_mono hOP hn
  · unfold WS at hWS ⊢
    rw [k 18446744073709551496#64 (by decide) (by decide), k 18446744073709551504#64 (by decide) (by decide)]
    exact hWS
  · rw [k 18446744073709550960#64 (by decide) (by decide)]; exact h30
  · rw [k 18446744073709550936#64 (by decide) (by decide), k 18446744073709550928#64 (by decide) (by decide)]
    exact hq
  · rw [k 18446744073709551216#64 (by decide) (by decide), lX, a16, ← lM]; exact hV

/-- **`GM` kept** by a memory agreeing on `glued`'s header and buffer and `alphas`' capacity and pointer, `NEXT` no
    lower. -/
theorem gm_keep {env : Env} {top : Word} {m M X : MachineState} (h : GM env top m M)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ c : Word, (c = 18446744073709551296#64 ∨ c = 18446744073709551304#64 ∨ c = 18446744073709551320#64 ∨
      c = 18446744073709551328#64 ∨ c = 18446744073709551336#64) → X.getMem (top + c) = M.getMem (top + c))
    (hg : ∀ b : Word, (vecPtr M (top + 18446744073709551320#64)).toNat ≤ b.toNat →
      b.toNat < (vecPtr M (top + 18446744073709551320#64)).toNat +
        80 * (vecCap M (top + 18446744073709551320#64)).toNat → X.getMem b = M.getMem b) : GM env top m X := by
  obtain ⟨g, gF, ag⟩ := h
  obtain ⟨-, -, cX, pX, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  obtain ⟨-, -, cM, pM, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
  obtain ⟨-, -, cX', pX', -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 X
  obtain ⟨-, -, cM', pM', -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  simp only [BitVec.reduceAdd] at cX pX cM pM cX' pX' cM' pM'
  have a0 := hk _ (.inl rfl)
  have a8 := hk _ (.inr (.inl rfl))
  have g0 := hk _ (.inr (.inr (.inl rfl)))
  have g8 := hk _ (.inr (.inr (.inr (.inl rfl))))
  have g16 := hk _ (.inr (.inr (.inr (.inr rfl))))
  refine ⟨gluedT_keep g hn g0 g8 g16 hg, ?_, ?_⟩
  · unfold FreshV at gF ⊢; rw [cX', pX', g0, g8, ← cM', ← pM']; exact gF
  · unfold ApartV at ag ⊢; rw [cX, pX, a0, a8, ← cM, ← pM, cX', pX', g0, g8, ← cM', ← pM']; exact ag

/-- `glued`'s buffer lies below `NEXT`. -/
theorem gm_live {env : Env} {top : Word} {m M : MachineState} (h : GM env top m M) :
    ∀ b : Word, (vecPtr M (top + 18446744073709551320#64)).toNat ≤ b.toNat →
      b.toNat < (vecPtr M (top + 18446744073709551320#64)).toNat +
        80 * (vecCap M (top + 18446744073709551320#64)).toNat → b.toNat < (env.next M).toNat := by
  intro b h1 h2
  obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := h.1.1
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
  rcases hb with hb | ⟨-, hb, -⟩
  · omega
  · unfold Env.Live at hb; omega

/-- **`KM`, `GM` across a store** into the frame at `sp + 0x118` or `sp + 0x128`. -/
theorem kg_st {env : Env} {ret top c v : Word} {regs : Reg → Word} {m M : MachineState} {lv : Nat}
    (hK : KM env ret top regs m lv M) (hG : GM env top m M) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (hc : c.toNat = 18446744073709551192 ∨ c.toNat = 18446744073709551208) :
    KM env ret top regs m lv (M.setMem (top + c) v) ∧ GM env top m (M.setMem (top + c) v) := by
  have hlay := env.layout
  have hnM := hK.1.1.1.2.1
  have hn0 := hK.1.1.1.1
  have e := fr_toNat' (top := top) (c := c) (by omega) (by omega)
  obtain ⟨b1, n1⟩ := base_slot (a := top + c) (v := v) hK.1 hO0 hlim (le_trans hn0 hnM) (by omega) (by omega)
  have kf : ∀ c' : Word, 18446744073709550912 ≤ c'.toNat → c'.toNat ≠ c.toNat →
      (M.setMem (top + c) v).getMem (top + c') = M.getMem (top + c') := fun c' h1 h2 => by
    have e' := fr_toNat' (top := top) h1 (by omega)
    exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  refine ⟨km_keep hK b1 (by rw [n1]) fun c' h1 h2 => kf c' h1 fun he => h2 (by unfold KW; omega),
    gm_keep hG (by rw [n1]) (fun c' hc' => kf c' (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> (simp only [BitVec.toNat_ofNat]; omega)))
      fun b h1 h2 => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)⟩
  have := gm_live hG b h1 h2
  omega

/-- **`KM`, `GM` across a call** from `sp` writing nothing of the caller's. -/
theorem kg_call0 {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv : Nat}
    (hK : KM env ret top regs m lv M) (hG : GM env top m M) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (htr : top.toNat ≤ (regs .x10).toNat)
    (hro : top.toNat ≤ (regs .x15).toNat)
    (hf : env.Frame (top + 18446744073709550912#64) (fun _ => False) M X) (hc : X.code = M.code)
    (hs : env.Static X) (hk : ∀ a : Word, top + 18446744073709550912#64 ≤ a → X.getMem a = M.getMem a) :
    KM env ret top regs m lv X ∧ GM env top m X := by
  have hlay := env.layout
  have hT := tr_frame hK.1 hO0 (by tn) (by omega) hf fun _ h => h.elim
  obtain ⟨b1, -⟩ := base_call hK.1 hlim htr hro hf hc hs (fun _ h => h.elim) (fun a ha _ => hk a ha) hT.1 hT.2
  have kf : ∀ c : Word, 18446744073709550912 ≤ c.toNat → X.getMem (top + c) = M.getMem (top + c) := fun c h1 => by
    have e := fr_toNat' (top := top) h1 (by omega)
    have e2 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
    exact hk _ (Tactic.le_of_toNat (by omega))
  refine ⟨km_keep hK b1 hf.1 fun c h1 _ => kf c h1, gm_keep hG hf.1
    (fun c hc' => kf c (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> decide)) fun b h1 h2 => ?_⟩
  have hb := gm_live hG b h1 h2
  have hnM := hK.1.1.1.2.1
  refine hf.2.2 b fun hw => ?_
  rcases hw with hw | hw | hw | hw
  · omega
  · omega
  · subst hw; omega
  · exact hw

/-- **`KM`, `GM` across `glued`'s `grow_one`** from `sp`, writing its header's capacity and pointer: the length
    kept, the capacity above the old one. -/
theorem kg_grow {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv : Nat}
    {out' : Word → Prop} (hK : KM env ret top regs m lv M) (hG : GM env top m M)
    (hO0 : OwnedT env m top (regs .x10)) (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (htr : top.toNat ≤ (regs .x10).toNat) (hro : top.toNat ≤ (regs .x15).toNat)
    (hf : env.Frame (top + 18446744073709550912#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → a = top + 18446744073709551320#64 ∨ a = top + 18446744073709551328#64)
    (hk : ∀ a : Word, top + 18446744073709550912#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hGr : Grown env M X (top + 18446744073709551320#64)
      ((M.getMem (rvCapAt (top + 18446744073709551320#64))).toNat + 1) 80)
    (hR : RawVecT env X (top + 18446744073709551320#64) 80) :
    KM env ret top regs m lv X ∧ GM env top m X ∧
      vecLen X (top + 18446744073709551320#64) = vecLen M (top + 18446744073709551320#64) ∧
      (vecCap M (top + 18446744073709551320#64)).toNat < (vecCap X (top + 18446744073709551320#64)).toNat := by
  have hlay := env.layout
  have hnM := hK.1.1.1.2.1
  have hn0 := hK.1.1.1.1
  have e1320 : (top + 18446744073709551320#64).toNat + 296 = top.toNat := by tn
  have e1328 : (top + 18446744073709551328#64).toNat + 288 = top.toNat := by tn
  have hout' : ∀ a, out' a → top.toNat ≤ a.toNat + 296 ∧ a.toNat + 288 ≤ top.toNat := fun a ha => by
    rcases hout a ha with rfl | rfl
    · omega
    · omega
  have hT := tr_frame hK.1 hO0 (by tn) (by omega) hf fun a ha => by have := hout' a ha; omega
  obtain ⟨b1, -⟩ := base_call hK.1 hlim htr hro hf hc hs (fun a ha => .inl (by have := hout' a ha; omega))
    hk hT.1 hT.2
  have kf : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat ≠ 18446744073709551320 →
      c.toNat ≠ 18446744073709551328 → X.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 h3 => by
    have e := fr_toNat' (top := top) h1 (by omega)
    have e2 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
    refine hk _ (Tactic.le_of_toNat (by omega)) fun ho => ?_
    rcases hout _ ho with h | h
    · have := congrArg BitVec.toNat h; omega
    · have := congrArg BitVec.toNat h; omega
  obtain ⟨hgv, gF, ag⟩ := hG
  obtain ⟨hcap, ⟨hfr1, hfr2⟩, -⟩ := id hGr
  obtain ⟨-, -, cX, pX, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 X
  obtain ⟨-, -, cM, pM, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  obtain ⟨-, -, cXa, pXa, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  obtain ⟨-, -, cMa, pMa, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
  simp only [BitVec.reduceAdd] at cX pX lX cM pM lM cXa pXa cMa pMa
  simp only [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, BitVec.add_assoc,
    BitVec.reduceAdd] at hcap hfr1 hfr2
  have kl : X.getMem (top + 18446744073709551336#64) = M.getMem (top + 18446744073709551336#64) :=
    kf _ (by decide) (by decide) (by decide)
  have ka0 := kf 18446744073709551296#64 (by decide) (by decide) (by decide)
  have ka8 := kf 18446744073709551304#64 (by decide) (by decide) (by decide)
  refine ⟨km_keep hK b1 hf.1 fun c h1 h2 => kf c h1 (fun he => h2 (by unfold KW; omega))
    (fun he => h2 (by unfold KW; omega)), ⟨gluedT_grown hgv hGr hR (by rw [BitVec.add_assoc]; exact kl) hf.1
    hf.2.1 (by rw [cX, cM]; omega), ?_, ?_⟩, by rw [lX, lM, kl], by rw [cX, cM]; omega⟩
  · unfold FreshV; rw [pX]; exact .inr (by omega)
  · unfold ApartV Apart
    rw [cXa, pXa, ka0, ka8, ← cMa, ← pMa, cX, pX]
    obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hK.2.2.1
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
    rcases hb with hb | ⟨-, hb, -⟩
    · exact .inl (BitVec.eq_of_toNat_eq (by rw [hb]; rfl))
    · unfold Env.Live at hb; exact .inr (.inr (.inl (by omega)))

/-- **Before the first push** (step 537): the stack pointer, the niche `x19`, `glued`'s length `x9` below its
    capacity `x26`, `KM`, `GM`. -/
def KA (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (X : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ R .x19 = 18446744073709551615#64 ∧
    R .x9 = vecLen X (top + 18446744073709551320#64) ∧ R .x26 = vecCap X (top + 18446744073709551320#64) ∧
    (vecLen X (top + 18446744073709551320#64)).toNat < (vecCap X (top + 18446744073709551320#64)).toNat ∧
    KM env ret top regs m lv X ∧ GM env top m X

open Rv64mc.Proof.Runtime.GrowOneT (GrowOneSpecT)

set_option rv_sym.heap true in
/-- **To the first push** (steps 518 to 536). -/
theorem gl1_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needG : Nat} (hnM : 704 + needM ≤ need) (hnG : 704 + needG ≤ need)
    (hmu : Field.EMulT.specT env p L.mul.idx needM)
    (hgo : GrowOneSpecT env Layouts.GluedClaim.byteAlign Layouts.GluedClaim.byteSize p
      L.rawVecGluedClaim_GrowOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hok : ∀ R X, KA env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1074, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, QE env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1036, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨h2, h19, hQ⟩
  obtain ⟨hK, hG⟩ := km_of_qm hQ
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hB := hK.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hP := PLift.up hpre
  clear hpre hQ
  have hR := And.intro h2 h19
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hK hG)
  clear hK hG
  rv_symT hp stop [1074] with [hL, hlim] using [hmu, hgo]
  all_goals
    obtain ⟨hK, hG⟩ := hX.down
    have hlay := env.layout
    obtain ⟨K0, G0⟩ := kg_st (c := 18446744073709551208#64) (v := R .x25) hK hG hO0 hlim (.inr rfl)
    obtain ⟨K1, G1⟩ := kg_call0 K0 G0 hO0 hlim htr hro hret1_14 hret1_18 hret1_15 keep1_1
    have KG2 := fun v => kg_st (c := 18446744073709551192#64) (v := v) K1 G1 hO0 hlim (.inl rfl)
    have e912 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
    have kw : ∀ v : Word, ∀ c : Word, (c = 18446744073709551320#64 ∨ c = 18446744073709551336#64) →
        (m1.setMem (top + 18446744073709551192#64) v).getMem (top + c) = M.getMem (top + c) := by
      rintro v c (rfl | rfl) <;>
        rw [getMem_setMem_off (by decide), keep1_1 _ (Tactic.le_of_toNat (by rw [e912]; tn)),
          getMem_setMem_off (by decide)]
    obtain ⟨-, -, cM, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
    simp only [BitVec.reduceAdd] at cM lM
    have hle := hG.1.1.2.2
    rw [cM, lM] at hle
    have G2 := (KG2 (Model.eMul (M.getMem (top + 18446744073709550952#64), M.getMem (top + 18446744073709550944#64))
          (M.getMem (top + 18446744073709550984#64), M.getMem (top + 18446744073709550976#64))).1).2
    obtain ⟨⟨-, ⟨-, -, hb2, hb2'⟩, -⟩, -⟩ := G2.1
  · obtain ⟨-, -, cX, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64
      (m1.setMem (top + 18446744073709551192#64)
        (Model.eMul (M.getMem (top + 18446744073709550952#64), M.getMem (top + 18446744073709550944#64))
          (M.getMem (top + 18446744073709550984#64), M.getMem (top + 18446744073709550976#64))).1)
    simp only [BitVec.reduceAdd] at cX lX
    refine hok _ _ ⟨rfl, rfl, by rw [lX, kw _ _ (.inr rfl)]; rfl, by rw [cX, kw _ _ (.inl rfl)]; rfl, ?_, (KG2 _).1, G2⟩
    rw [lX, cX, kw _ _ (.inr rfl), kw _ _ (.inl rfl)]
    exact Nat.lt_of_le_of_ne hle fun h => hc (BitVec.eq_of_toNat_eq h)
  all_goals try rw [show Layouts.GluedClaim.byteSize = 80 from rfl]
  · exact hb2.imp id fun ⟨_, h, _⟩ => h
  · exact hb2'
  · exact hb2
  · exact hb2'
  · obtain ⟨K3, G3, l3, c3⟩ := kg_grow (KG2 (Model.eMul (M.getMem (top + 18446744073709550952#64), M.getMem (top + 18446744073709550944#64))
          (M.getMem (top + 18446744073709550984#64), M.getMem (top + 18446744073709550976#64))).1).1 G2 hO0 hlim htr hro hret2_14 hret2_23
      hret2_15 (fun a ha => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
          Runtime.GrowOne.rvPtrAt_eq, BitVec.add_assoc, BitVec.reduceAdd] at ha
        exact ha) keep2_1 ⟨hret2_16, hret2_17, hret2_18⟩ ⟨hret2_19, hret2_20, hret2_21, hret2_22⟩
    obtain ⟨-, -, cX, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64
      (m1.setMem (top + 18446744073709551192#64) (Model.eMul (M.getMem (top + 18446744073709550952#64), M.getMem (top + 18446744073709550944#64))
          (M.getMem (top + 18446744073709550984#64), M.getMem (top + 18446744073709550976#64))).1)
    obtain ⟨-, -, cY, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 m2
    simp only [BitVec.reduceAdd] at cX lX cY
    refine hok _ _ ⟨rfl, rfl, by rw [l3, lX, kw _ _ (.inr rfl)]; rfl, by rw [cY]; rfl, ?_, K3, G3⟩
    rw [l3, lX, kw _ _ (.inr rfl), hc, ← kw _ _ (.inl rfl), ← cX]
    exact c3

end Rv64mc.Proof.Whir.VerifyWhirT
