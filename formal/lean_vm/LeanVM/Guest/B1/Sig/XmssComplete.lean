/-
  LeanVM.Guest.B1.Sig.XmssComplete

  `verify_lean_xmss`, completely: a verifying signature's honest words satisfy its commands, its
  statements hold at them inline in `main_loop2`, and they pop the signature's hints.
-/

module

public import LeanVM.Guest.B1.Sig.XmssPops
public import LeanVM.Guest.B1.Sig.XmssMeaning
public import LeanVM.Guest.B1.Sig.XmssLinksAll
public import LeanVM.Guest.B1.Sig.TopPops
public import LeanVM.Guest.B1.Sig.Frame
public import LeanVM.Guest.B1.Sig.XmssFrame
public import LeanVM.Guest.B1.Sig.XmssSegPops
public import LeanVM.Guest.B1.Sig.BlockPops
import LeanXmss.Codec
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2
import LeanVM.Guest.B1.Sig.Codeword
import LeanVM.Guest.Value.Bits

/-!
# `verify_lean_xmss`, completely

On a memory holding its first `256` words, `main`'s byte table and, at the claim's pointer, the
claim of a key and a message, a signature that verifies makes `xmssRef` hold at the honest words
(`xmssRef_honest`): the rows' prefixes are the key's parameter and the scheme's addresses
(`xTt_pre`, `xTc_pre`, `xTpk_pre` at the honest claim cells, `xh_claimHint`), the root the path
writes is the claim's (`xCells_root`), the grid holds the chains' ends (`xh_gridValue`), the claim's
sponge and the digest's row hold (`xh_claimSponge`, `xh_digest`).

The statements `xSeg` name the two pointers and the values they define, `xLo ..< xHi`
(`XmssFrame.x_frame`), so names satisfying the commands make them hold of `xPatch σ ρ`
(`xmss_complete_of_sat`, on the link's `xmss_bwd`). Their pops are their items, each dispatch its
arm's (`TopPops.topPopsV`), which the link's map reads as the honest names' words
(`XmssSegPops`): the signature's hints in the guest's order (`xmss_fallPops`, `xmssPops`). Hence
`verify_lean_xmss_complete`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Guest.Memory LeanVM.Guest.Value

@[expose] public section

variable {rd : Reader} {bb p : E} {pk : LeanXmss.PublicKeyFields} {m : HashSig.Message}
  {sig : LeanXmss.SignatureFields}

/-- The honest claim cells are the claim's. -/
theorem xh_xCs : xCs (xHonest rd bb p pk m sig) = Node.LeanXmssClaim.cells (pk.toPublicKey, m) :=
  xh_claimHint

/-- **`verify_lean_xmss`'s commands hold at the honest words** of a verifying signature. -/
theorem xmssRef_honest (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true) (hb : ByteBits rd bb)
    (hc : ClaimAt rd p (Node.cellsDigest (Node.LeanXmssClaim.cells (pk.toPublicKey, m))))
    (hv : Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    Cmd.SatList rd (xHonest rd bb p pk m sig) xmssRef := by
  have hsp := xh_claimSponge (bb := bb) (sig := sig) hc
  have hdig := xh_digest (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (sig := sig)
  have hcs := xh_xCs (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (sig := sig)
  have hidx : sig.leafIndex.val < 2 ^ 32 := sig.leafIndex.isLt
  have hh : ∀ w < 4, xHonest rd bb p pk m sig (.his w) = eOfNat (sig.leafIndex.val / 2 ^ (8 * w)) :=
    fun _ _ => rfl
  have hf := LeanXmss.PublicKeyFields.toPublicKey_fields pk
  have hpreT : ∀ z j, z < 256 → j < 2 ^ 32 → _ := fun z j hz hj => by
    have e := xTt_pre hcs hz hj
    rw [hf] at e
    exact e
  have hpreC : ∀ i j, i < 256 → j < 256 → _ := fun i j hi hj => by
    have e := xTc_pre hcs hh hidx hi hj
    rw [hf] at e
    exact e
  have hpreK : ∀ a : E, a.limb 0 = 0 → _ := fun a ha => by
    have e := xTpk_pre hcs hh hidx ha
    rw [hf] at e
    exact e
  have hroot := xCells_root hcs
  rw [hf] at hroot
  have hranges : Cmd.SatList rd (xHonest rd bb p pk m sig) (unroll 0 18 fun g => [xGroupRange g]) := by
    rw [Cmd.satList_unroll]
    exact fun g _ _ => ⟨xh_groupRange hm g, trivial⟩
  have hpro : Cmd.SatList rd (xHonest rd bb p pk m sig) xPrologue := by
    rw [xPrologue, xClaim]
    simp only [Cmd.satList_append]
    exact ⟨⟨⟨⟨⟨⟨(xh_claimLoads (bb := bb) (sig := sig) hc).1, hsp⟩, ⟨xh_edges_inK, trivial⟩⟩,
      xh_randByte (p := p) (pk := pk) (m := m) (sig := sig) hm hb (j := 0) (by decide)⟩,
      xh_randByte (p := p) (pk := pk) (m := m) (sig := sig) hm hb (j := 1) (by decide)⟩, ⟨hdig, trivial⟩⟩, hranges⟩
  rw [xmssRef]
  simp only [Cmd.satList_append]
  exact ⟨⟨⟨hpro, xh_groups hpreC (fun i h => xh_gridValue h) hv⟩, xh_key hpreK⟩, xh_windows hm hpreT hroot hv⟩

/-! ## The segment -/

/-- The first value `xSeg` defines, the claim's first hinted cell. -/
def xLo : ℕ := val% «main_loop2» "c[0]"

/-- The first value after it, the counter's step. -/
def xHi : ℕ := val% «main_loop2» "s5#0"

theorem xLo_eq : xLo = 15 := rfl

theorem xHi_eq : xHi = 140192 := rfl

/-- The valuation taking `xMap.sig ρ` on `xLo ..< xHi` and `σ` elsewhere. -/
noncomputable def xPatch (σ : Val) (ρ : XName → E) : Val := fun v =>
  if v.path = [] ∧ v.tag = 0 ∧ xLo ≤ v.idx ∧ v.idx < xHi then xMap.sig ρ v else σ v

theorem x_signer_mem : (xSigner.idx, XName.signer) ∈ xPreOwners := by decide +kernel

theorem x_bb_mem : (xBb.idx, XName.bb) ∈ xPreOwners := by decide +kernel

/-- **`verify_lean_xmss` is complete, given names satisfying its commands**: with the pointers' words
the claim's and the table's, the statements hold of `xPatch σ ρ`, which changes `σ` only on
`xLo ..< xHi`. -/
theorem xmss_complete_of_sat {C : CallRel} {rd : Reader} {σ : Val} {ρ : XName → E}
    (hs : Cmd.SatList rd ρ xmssRef) (hsg : ρ .signer = σ xSigner) (hbb : ρ .bb = σ xBb) :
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
    obtain ⟨⟨rfl, rfl⟩, (rfl | rfl) | ⟨h3, h4⟩⟩ := hok
    · rw [xPatch, ite_eq_right fun h => absurd h.2.2.1 (by rw [xLo_eq]; decide), ← hsg]
      exact xmss_sig_pre _ x_signer_mem
    · rw [xPatch, ite_eq_right fun h => absurd h.2.2.1 (by rw [xLo_eq]; decide), ← hbb]
      exact xmss_sig_pre _ x_bb_mem
    · rw [xPatch, ite_eq_left ⟨rfl, rfl, by rw [xLo_eq]; exact h3, by rw [xHi_eq]; exact h4⟩]

/-! ## The segment's pops -/

section SegPops

variable {read : Reader} {bb p : E} {pk : LeanXmss.PublicKeyFields} {m : HashSig.Message}
  {sig : LeanXmss.SignatureFields}

/-- **The window table's reads** at the honest words: `tabs · g^v`, `v` a byte. -/
theorem xHonest_tab {rd : Reader} {bb p : E} {pk : LeanXmss.PublicKeyFields} {m : HashSig.Message}
    {sig : LeanXmss.SignatureFields}
    (_hv : Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    ∀ k ∈ xTabPtrs, ∃ v < 256, xMap.sig (xHonest rd bb p pk m sig) (.n k) = bb * gen ^ v := by
  have hσ : ∀ k, xLo ≤ k → k < xHi → xMap.sig (xHonest rd bb p pk m sig) (.n k) =
      xMap.sig (xHonest rd bb p pk m sig) (.n k) := fun _ _ _ => rfl
  have hb : xHonest rd bb p pk m sig .bb = bb := rfl
  intro k hk
  simp only [xTabPtrs, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · have e := valOk_sound x_tabOk0 (xHonest rd bb p pk m sig) hσ
    simp only [Tm.eval, hb, xh_rand1] at e
    exact ⟨_, UInt8.toNat_lt ((xhRand sig).getD 16 0), e⟩
  · have e := valOk_sound x_tabOk1 (xHonest rd bb p pk m sig) hσ
    simp only [Tm.eval, hb, xh_rand2] at e
    exact ⟨_, UInt8.toNat_lt ((xhRand sig).getD 17 0), e⟩

/-- **`verify_lean_xmss` pops its signature's hints** under a valuation agreeing below `xHi` with
the honest one: each group's dispatch the starts of its walked chains. -/
theorem xmss_fallPops {σ σ'' : Val} (hag : AgreeBelow xHi (xPatch σ (xHonest read bb p pk m sig)) σ'') :
    FallPops read σ'' xSeg (xmssPops pk m sig) := by
  set ρ := xHonest read bb p pk m sig with hρ
  have hσ : ∀ k, xLo ≤ k → k < xHi → σ'' (.n k) = xMap.sig ρ (.n k) := by
    intro k h1 h2
    rw [← hag k h2, xPatch, ite_eq_left ⟨rfl, rfl, h1, h2⟩]
  have hs := x_selOk
  rw [Bool.and_eq_true] at hs
  have hs1 := List.all_eq_true.mp hs.1
  have hs2 := List.all_eq_true.mp hs.2
  have hgrp : ∀ g < 18, σ'' (.n (xvGrp + g)) = gen ^ xhByte pk m sig g := fun g hg =>
    valOk_sound (hs1 g (List.mem_range.mpr hg)) ρ hσ
  have hwin : ∀ w < 4, σ'' (.n (xvWin + w)) = gen ^ xhWin sig w := fun w hw =>
    valOk_sound (hs2 w (List.mem_range.mpr hw)) ρ hσ
  set sel : V → ℕ := fun x => logG (σ'' x) 256 with hsel
  have hselG : ∀ g < 18, sel (.n (xvGrp + g)) = xhByte pk m sig g := fun g hg => by
    rw [hsel]; dsimp only; rw [hgrp g hg, logG_gen_pow_256 (xhByte_lt g)]
  have hsp := topOkV_splicePops (rd := read) (σ := σ'') sel xSeg [] x_topOk (by rw [x_calls]; rfl) (by
    rw [x_matches]
    intro q hq
    simp only [List.mem_append, List.mem_map, List.mem_range] at hq
    rcases hq with ⟨g, hg, rfl⟩ | ⟨w, hw, rfl⟩
    · refine ⟨by rw [hselG g hg]; exact xhByte_lt g, by rw [hselG g hg]; have := xhByte_lt (pk := pk) (m := m) (sig := sig) g; omega, ?_⟩
      rw [hselG g hg, hgrp g hg, gen_pow_eq_ofK]
    · have hw' : xhWin sig w < 256 := Nat.mod_lt _ (by decide)
      have e : sel (.n (xvWin + w)) = xhWin sig w := by
        rw [hsel]; dsimp only; rw [hwin w hw, logG_gen_pow_256 hw']
      refine ⟨by rw [e]; exact hw', by rw [e]; omega, ?_⟩
      rw [e, hwin w hw, gen_pow_eq_ofK])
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
  have hwins : (List.range 4).flatMap (fun w => shapeItems sel A (.inr (.n (xvWin + w)))) = [] := by
    have hw := List.all_eq_true.mp x_winOk
    refine List.flatMap_eq_nil_iff.mpr fun w hw' => ?_
    have hwa := List.all_eq_true.mp (hw w hw')
    simp only [shapeItems]
    rw [List.getD_eq_getElem?_getD]
    cases e : (A (.n (xvWin + w)))[sel (.n (xvWin + w))]? with
    | none => rfl
    | some a => rw [Option.getD_some, beq_iff_eq.mp (hwa a (List.mem_of_getElem? e))]; rfl
  have hgroups : ((List.range 18).flatMap fun g => shapeItems sel A (.inr (.n (xvGrp + g)))).map (itemPop read σ'') =
      (List.range 18).flatMap (chainPops pk m sig) := by
    rw [List.map_flatMap]
    refine List.flatMap_congr fun g hg => ?_
    have hg := List.mem_range.mp hg
    have hok := List.all_eq_true.mp (x_groupOk hg)
    simp only [shapeItems, hselG g hg]
    rw [armOk_pops ρ hσ (hok _ (List.mem_range.mpr (xhByte_lt g))), chainNames, chainPops, List.map_filterMap]
    refine List.filterMap_congr fun r hr => ?_
    have hr := List.mem_range.mp hr
    have hi : 4 * g + r < LeanXmss.chainCount := by show 4 * g + r < 72; omega
    have hc := xh_chainHint (rd := read) (bb := bb) (p := p) (pk := pk) (m := m) (sig := sig) hi
    rw [show (4 * g + r) / 4 = g by omega] at hc
    split
    · simp only [Option.map_some, List.map_cons, List.map_nil, Tm.eval]
      rw [hc]
      simp [xhChainVal, hi]
    · rfl
  rw [hwins, List.map_nil, List.append_nil, hgroups, hid, hid, hpre, hpost]
  simp only [xPreExp, xPostExp, List.map_cons, List.map_nil, List.map_map, Function.comp_def, Tm.eval]
  rw [xh_claimHint, xh_indexHint, xh_windowsHint, xh_gridHint, xh_edgesHint, xh_randHint, xh_digitsHint,
    xh_sibsHint, xh_qHint]
  rfl

/-- **`verify_lean_xmss` is complete**: on a memory holding its first `256` words, the window table
at `σ xBb` and, at `σ xSigner`, the claim of `(pk, m)`, when `sig` verifies `m` under `pk`, its
statements hold of `xPatch σ (xHonest ..)`, which changes `σ` only on `xLo ..< xHi`, and under any
valuation agreeing with it below `xHi` they pop exactly `xmssPops pk m sig`, the signature's hints
stream by stream (`xmssPops_sameStreams`). -/
theorem verify_lean_xmss_complete {C : CallRel} {read : K → Option E} {σ : Val}
    (hm : ∀ i < 256, (read (addressOfIndex i)).isSome = true) (hb : ByteBits read (σ xBb))
    (hc : ClaimAt read (σ xSigner) (Node.cellsDigest (Node.LeanXmssClaim.cells (pk.toPublicKey, m))))
    (hv : Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    Completes C read xLo xHi xSeg σ fun σ' =>
      σ' = xPatch σ (xHonest read (σ xBb) (σ xSigner) pk m sig) ∧
        ∀ σ'', AgreeBelow xHi σ' σ'' → FallPops read σ'' xSeg (xmssPops pk m sig) :=
  (xmss_complete_of_sat (xmssRef_honest hm hb hc hv) rfl rfl).mono le_rfl le_rfl fun σ' h =>
    ⟨h, fun σ'' hag => by subst h; exact xmss_fallPops hag⟩

end SegPops

end
end LeanVM.Guest.B1.Sig
