/-
  LeanVM.Guest.B1.Sig.XmssComplete

  `verify_lean_xmss`, completely: a verifying signature's honest words satisfy its commands, its
  statements hold at them inline in `main_loop2`, and they pop the signature's hints.
-/

module

public import LeanVM.Guest.B1.Sig.XmssPops
public import LeanVM.Guest.B1.Sig.XmssHonestTop
public import LeanVM.Guest.B1.Sig.XmssLinksAll
public import LeanVM.Guest.B1.Sig.TopPops
public import LeanVM.Guest.B1.Sig.Frame
public import LeanVM.Guest.B1.Sig.XmssFrame
public import LeanVM.Guest.B1.Sig.XmssSegPops
public import LeanVM.Guest.B1.Sig.BlockPops
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2
import LeanVM.Guest.B1.Sig.Codeword
import Mathlib.Tactic.NormNum
import LeanVM.Guest.Value.Bits

/-!
# `verify_lean_xmss`, completely

On a memory holding its first `256` words and, at the claim's pointer, the claim of a key and a
message, a signature that verifies makes `xmssRef` hold at the honest words (`xmssRef_honest`).

The statements `xSeg` name the pointer and the values they define, `xLo ..< xHi`
(`XmssFrame.x_frame`), so names satisfying the commands make them hold of `xPatch σ ρ`
(`xmss_complete_of_sat`, on the link's `xmss_bwd`). Their pops are their items, each dispatch its
arm's (`TopPops.topPopsV`), which the link's map reads as the honest names' words
(`XmssSegPops`): the signature's hints in the guest's order (`xmss_fallPops`, `xmssPops`). Hence
`verify_lean_xmss_complete`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Node LeanVM.Guest.Prover

@[expose] public section

/-! ## The segment -/

/-- The first value `xSeg` defines, the claim's first hinted cell. -/
def xLo : ℕ := val% «main_loop2» "h[0]"

/-- The first value after it, the counter's step. -/
def xHi : ℕ := val% «main_loop2» "s5#0"

/-- The valuation taking `xMap.sig ρ` on `xLo ..< xHi` and `σ` elsewhere. -/
noncomputable def xPatch (σ : Val) (ρ : XName → E) : Val := fun v =>
  if v.path = [] ∧ v.tag = 0 ∧ xLo ≤ v.idx ∧ v.idx < xHi then xMap.sig ρ v else σ v

theorem x_signer_mem : (xSigner.idx, XName.signer) ∈ xPreOwners := by decide +kernel

/-- **`verify_lean_xmss` is complete, given names satisfying its commands**: with the pointer's word
the claim's, the statements hold of `xPatch σ ρ`, which changes `σ` only on
`xLo ..< xHi`. -/
theorem xmss_complete_of_sat {C : CallRel} {rd : Reader} {σ : Val} {ρ : XName → E}
    (hs : Cmd.SatList rd ρ xmssRef) (hsg : ρ .signer = σ xSigner) :
    Completes C rd xLo xHi xSeg σ (fun σ' => σ' = xPatch σ ρ) := by
  refine ⟨xPatch σ ρ, fun v hv => ?_, rfl, fun next kret hn => ?_⟩
  · refine ite_eq_right fun ⟨h1, h2, h3, h4⟩ => hv v.idx h3 h4 ?_
    cases v
    simp_all [V.n]
  · have hb := xmss_bwd (C := C) (rest := []) (next := next) (kret := kret) hs
      (by rw [Stmt.HoldsList]; exact hn)
    rw [List.append_nil] at hb
    refine (holdsList_congr xSeg (fun v hv => ?_) next kret).mp hb
    have hok := x_frame v hv
    obtain ⟨p, tg, k⟩ := v
    simp only [xValOkN, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, Nat.beq_eq, Nat.ble_eq,
      Nat.blt_eq] at hok
    obtain ⟨⟨rfl, rfl⟩, rfl | ⟨h3, h4⟩⟩ := hok
    · rw [xPatch, ite_eq_right fun h => absurd h.2.2.1 (by decide), ← hsg]
      exact xmss_sig_pre _ x_signer_mem
    · rw [xPatch, ite_eq_left ⟨rfl, rfl, h3, h4⟩]

/-! ## The segment's pops -/

/-- The exponent of `g^a`, `a < 256`. -/
theorem xc_logG_gen_pow_256 {a : ℕ} (ha : a < 256) : logG (gen ^ a) 256 = a :=
  logG_eq ha (by norm_num) (gen_pow_eq_ofK a)

section SegPops

variable {read : Reader} {p : E} {pk : LeanXmss.PublicKey} {e : LeanXmss.LeafIndex} {m : HashSig.Message}
  {sig : LeanXmss.Signature}

/-- **`verify_lean_xmss` pops its signature's hints** under a valuation agreeing below `xHi` with
the honest one. -/
theorem xmss_fallPops {σ σ'' : Val} (hag : AgreeBelow xHi (xPatch σ (xHonest read p pk e m sig)) σ'') :
    FallPops read σ'' xSeg (xmssPops pk e m sig) := by
  set ρ := xHonest read p pk e m sig with hρ
  have hσ : ∀ k, xLo ≤ k → k < xHi → σ'' (.n k) = xMap.sig ρ (.n k) := by
    intro k h1 h2
    rw [← hag k h2, xPatch, ite_eq_left ⟨rfl, rfl, h1, h2⟩]
  have hs := x_selOk
  rw [Bool.and_eq_true] at hs
  have hs1 := List.all_eq_true.mp hs.1
  have hs2 := List.all_eq_true.mp hs.2
  have hgrp : ∀ g < 20, σ'' (.n (xvGrp + g)) = gen ^ xdByte pk e m sig g := fun g hg =>
    valOk_sound (hs1 g (List.mem_range.mpr hg)) ρ hσ
  have hwin : ∀ w < 4, σ'' (.n (xvWin + w)) = gen ^ (e.val / 2 ^ (8 * w) % 256) := fun w hw =>
    valOk_sound (hs2 w (List.mem_range.mpr hw)) ρ hσ
  set sel : V → ℕ := fun x => logG (σ'' x) 256 with hsel
  have hselG : ∀ g < 20, sel (.n (xvGrp + g)) = xdByte pk e m sig g := fun g hg => by
    rw [hsel]; dsimp only; rw [hgrp g hg, xc_logG_gen_pow_256 (xdByte_lt g)]
  have hsp := topOkV_splicePops (rd := read) (σ := σ'') sel xSeg [] x_topOk (by rw [x_calls]; rfl) (by
    rw [x_matches]
    intro q hq
    simp only [List.mem_append, List.mem_map, List.mem_range] at hq
    rcases hq with ⟨g, hg, rfl⟩ | ⟨w, hw, rfl⟩
    · have hb := xdByte_lt (pk := pk) (e := e) (m := m) (sig := sig) g
      refine ⟨by rw [hselG g hg]; exact hb, by rw [hselG g hg]; omega, ?_⟩
      rw [hselG g hg, hgrp g hg, gen_pow_eq_ofK]
    · have hw' : e.val / 2 ^ (8 * w) % 256 < 256 := Nat.mod_lt _ (by decide)
      have e' : sel (.n (xvWin + w)) = e.val / 2 ^ (8 * w) % 256 := by
        rw [hsel]; dsimp only; rw [hwin w hw, xc_logG_gen_pow_256 hw']
      refine ⟨by rw [e']; exact hw', by rw [e']; omega, ?_⟩
      rw [e', hwin w hw, gen_pow_eq_ofK])
  have hf := fallPops_of_splicePops hsp
  rw [topPopsV_eq sel xSeg [] x_calls, flatMap_selItems sel _ (by rw [x_shape]; exact x_nodup), x_shape] at hf
  refine FallPops.congr_pops hf ?_
  set A := armsAt (topItemsS xSeg)
  -- the four parts of the shape
  simp only [xShape, List.flatMap_append, List.map_append, List.flatMap_map]
  have hid : ∀ l : List (String × Dest), l.flatMap (fun a ↦ shapeItems sel A (Sum.inl a)) = l := fun l => by
    induction l <;> simp_all [shapeItems]
  have hpre := itemsOk_pops (rd := read) ρ hσ _ _ x_preOk
  have hpost := itemsOk_pops (rd := read) ρ hσ _ _ x_postOk
  -- a dispatch whose arms pop nothing pops nothing: the groups' and the windows'
  have hnil : ∀ x, ((A x).all fun a => armItems a == some []) = true → shapeItems sel A (.inr x) = [] := by
    intro x hx
    simp only [shapeItems]
    rw [List.getD_eq_getElem?_getD]
    cases e : (A x)[sel x]? with
    | none => rfl
    | some a => rw [Option.getD_some, beq_iff_eq.mp (List.all_eq_true.mp hx a (List.mem_of_getElem? e))]; rfl
  have hwins : (List.range 4).flatMap (fun w => shapeItems sel A (.inr (.n (xvWin + w)))) = [] :=
    List.flatMap_eq_nil_iff.mpr fun w hw => hnil _ (List.all_eq_true.mp x_winOk w hw)
  have hgroups : (List.range 20).flatMap (fun g => shapeItems sel A (.inr (.n (xvGrp + g)))) = [] :=
    List.flatMap_eq_nil_iff.mpr fun g hg => hnil _ (List.all_eq_true.mp x_groupOk g hg)
  rw [hwins, hgroups]
  simp only [List.map_nil, List.append_nil]
  rw [hid, hid, hpre, hpost]
  simp only [xPreExp, xPostExp, List.map_cons, List.map_nil, List.map_map, Function.comp_def, Tm.eval]
  rw [xh_claimHint, xh_randHint, xh_edgeHint, xh_indexHint, xh_windowsHint, xh_digitsHint, xh_startsHint,
    xh_gridHint, xh_sibsHint, xh_qHint]
  rfl

/-- **`verify_lean_xmss` is complete**: on a memory holding its first `256` words and, at
`σ xSigner`, the claim of `(pk, m)`, when `sig` verifies `m` at the leaf index `e` under `pk`, its
statements hold of `xPatch σ (xHonest ..)`, which changes `σ` only on `xLo ..< xHi`, and under any
valuation agreeing with it below `xHi` they pop exactly `xmssPops pk e m sig`, the signature's hints
stream by stream (`xmssPops_sameStreams`). -/
theorem verify_lean_xmss_complete {C : CallRel} {read : Reader} {σ : Val} {pk : LeanXmss.PublicKey}
    {e : LeanXmss.LeafIndex} {m : HashSig.Message} {sig : LeanXmss.Signature}
    (hm : ∀ i < 256, (read (addressOfIndex i)).isSome = true)
    (hc : ∀ i < 5, LoadHolds read (σ xSigner) i ((cellsOfBytes (LeanXmssClaim.bytes (pk, m))).getD i 0))
    (hv : LeanXmss.verifyWithKeccak pk e m sig = true) :
    Completes C read xLo xHi xSeg σ fun σ' =>
      σ' = xPatch σ (xHonest read (σ xSigner) pk e m sig) ∧
        ∀ σ'', AgreeBelow xHi σ' σ'' → FallPops read σ'' xSeg (xmssPops pk e m sig) :=
  (xmss_complete_of_sat (xmssRef_honest hm hc hv) rfl).mono le_rfl le_rfl fun σ' h =>
    ⟨h, fun σ'' hag => by subst h; exact xmss_fallPops hag⟩

end SegPops

end
end LeanVM.Guest.B1.Sig
