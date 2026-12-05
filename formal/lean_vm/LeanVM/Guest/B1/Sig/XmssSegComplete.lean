/-
  LeanVM.Guest.B1.Sig.XmssSegComplete

  `verify_lean_xmss`, inline in `main_loop2`, is complete: for a claim held at the pointer in its
  canonical cells and a signature that verifies it, the check holds of a valuation changing only
  its own values (`verify_lean_xmss_complete_holds`).
-/

module

public import LeanVM.Guest.B1.Sig.XmssSegCoreC
public import LeanVM.Guest.B1.Sig.XmssSegPathC
public import LeanVM.Guest.B1.Sig.XmssSegEnds
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main_loop2»
import LeanVM.Guest.StmtsAppend

/-!
# `verify_lean_xmss` in `main_loop2`, complete

The valuation: the prologue loads `P`, hints the leaf index's shifts and windows; then the check
hints the signature's randomizer, its digest's digits (which decode, since the signature verifies:
`otsLeaf_decode`), its chains' starts and its siblings. The root is then read off the valuation by
soundness (`xBody_sound`): the valuation holds the signature (`xmssSigOf_eq`), so the root is the
scheme's, the key's, and the final check holds.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

attribute [local irreducible] kMsg sCodewordT lxWindowT

variable {C : CallRel} {rd : Reader}

theorem xSeg_split : xSeg = sPrologue ++ ((sDigest (val% «main_loop2» "rho") ++ sCore (val% «main_loop2» "rho")) ++
    [loadS (.n xEnd) sSigner 0, .atom (.assertEq (.n xRoot) (.n xEnd))]) := by
  have h := xPath_snd
  simp only [xSeg]
  rw [h, xBody_eq]
  simp only [List.append_assoc]

/-- The digest the signature signs `m` under, as a number. -/
def xDigestN (pk : HashSig.PublicKey) (m : HashSig.Message) (sig : LeanXmss.Signature) : Nat :=
  (@LeanXmss.Verification.messageDigestWithHash Id _ ⟨Node.keccakBits⟩ pk.parameter sig.leafIndex m
    sig.randomizer).toNat

/-- **What the check holds where it hints**, for the signature `sig` of `m` under `pk`: the leaf
index's shifts and windows, the randomizer, the digit words (the groups of the digest's number),
the chains' starts and the siblings. -/
def XSegVals (pk : HashSig.PublicKey) (m : HashSig.Message) (sig : LeanXmss.Signature) (σ : Val) : Prop :=
  (∀ v < 4, σ (sHis v) = eOfNat (sig.leafIndex.val >>> (8 * v))) ∧
    (∀ w < 4, σ (sWin w) = ofK (addressOfIndex (lxWin sig.leafIndex.val w))) ∧
    σ (sRho (val% «main_loop2» "rho")) = cellOf128 sig.randomizer ∧
    (∀ q < 16, σ (.n (sA (val% «main_loop2» "rho") + 6 + q)) = ofK (addressOfIndex (lxK (xDigestN pk m sig) q))) ∧
    (∀ i < 64, σ (sStart (sW (val% «main_loop2» "rho")) σ (sA (val% «main_loop2» "rho") + 6) (sA (val% «main_loop2» "rho") + 6 + 75) i) = xVals sig i) ∧
    ∀ l < 32, sSibAt σ (val% «main_loop2» "rho") l = xSibs sig l

/-- **The check after its prologue completes**, given the path windows' completeness: the
randomizer and the message's cells where the digest holds them, and, on every valuation agreeing
below its end, the digit words, the chains' starts and the siblings of `sig`. -/
theorem xBody_complete (hW : LxWindowsC) (σ : Val) (pk : HashSig.PublicKey) (m : HashSig.Message)
    (sig : LeanXmss.Signature) (hm : MemOK rd 256)
    (hldLo : LoadHolds rd (σ sSigner) 2 (cellOf128 (m.extractLsb' 0 128)))
    (hldHi : LoadHolds rd (σ sSigner) 3 (cellOf128 (m.extractLsb' 128 128)))
    (hP : σ sLxPP = cellOf128 pk.parameter)
    (hhis : ∀ v < 4, σ (sHis v) = eOfNat (sig.leafIndex.val >>> (8 * v)))
    (hwin : ∀ w < 4, σ (sWin w) = ofK (addressOfIndex (lxWin sig.leafIndex.val w)))
    (hpow : ∀ s < 13, σ (sPower s) = gen ^ s)
    (hv : LeanXmss.verifyWithKeccak pk m sig = true) :
    NumBelow xEnd (Stmt.valsList (sDigest (val% «main_loop2» "rho") ++ sCore (val% «main_loop2» "rho"))) ∧
    Completes C rd (val% «main_loop2» "rho") xEnd (sDigest (val% «main_loop2» "rho") ++ sCore (val% «main_loop2» "rho")) σ
      (fun σ' => σ' (sRho (val% «main_loop2» "rho")) = cellOf128 sig.randomizer ∧
        σ' (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#2")) = cellOf128 (m.extractLsb' 0 128) ∧
        σ' (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#3")) = cellOf128 (m.extractLsb' 128 128) ∧
        ∀ σ'', AgreeBelow xEnd σ' σ'' →
          (∀ q < 16, σ'' (.n (sA (val% «main_loop2» "rho") + 6 + q)) = ofK (addressOfIndex (lxK (xDigestN pk m sig) q))) ∧
          (∀ i < 64, σ'' (sStart (sW (val% «main_loop2» "rho")) σ'' (sA (val% «main_loop2» "rho") + 6) (sA (val% «main_loop2» "rho") + 6 + 75) i) = xVals sig i) ∧
          ∀ l < 32, sSibAt σ'' (val% «main_loop2» "rho") l = xSibs sig l) := by
  obtain ⟨leaf, hleaf, -⟩ := Option.map_eq_some_iff.mp ((xmssVerify_iff pk m sig).mp hv)
  set L := sig.leafIndex.val with hLdef
  have hL : L < 2 ^ 32 := sig.leafIndex.isLt
  have hxpp : xpp (cellOf128 pk.parameter) = pk.parameter := cellVal_cellOf128 _
  have e0 : (xPath (val% «main_loop2» "rho")).2.1 = xEnd := congrArg (·.1) xPath_snd
  have hend : NumBelow xEnd (Stmt.valsList (sCore (val% «main_loop2» "rho"))) ∧ sA (val% «main_loop2» "rho") + 88 ≤ xEnd := by
    rw [← e0]
    exact sCore_numBelow C hW hm (by decide)
  refine ⟨by
    rw [valsList_append]
    exact (sDigest_nb.mono (by have := hend.2; simp only [sA] at this; omega)).append hend.1, ?_⟩
  -- the digest
  refine Completes.append (m := (val% «main_loop2» "s3.i3:verify_lean_xmss.s12.u0.s0#0")) (by norm_num)
    (by have := hend.2; simp only [sA] at this; omega) sDigest_nb
    (sDigest_complete (C := C) (rd := rd) σ (rho := cellOf128 sig.randomizer)
      (c := cellOf128 (m.extractLsb' 0 128)) (d := cellOf128 (m.extractLsb' 128 128)) hldLo hldHi).withHolds
    (fun σ2 he2 ⟨⟨hrho, hlo, hhi⟩, hh2⟩ => ?_)
  obtain ⟨-, -, hpad2, hmsg, hdig⟩ := sDigest_sound (atomsHold_of_holdsList (sDigest_atoms (val% «main_loop2» "rho")) hh2)
  have t2 : ∀ k < (val% «main_loop2» "rho"), σ2 (.n k) = σ (.n k) := fun k hk => he2.apply (Or.inl hk)
  have hP2 : σ2 sLxPP = cellOf128 pk.parameter := by
    rw [show sLxPP = V.n (val% «main_loop2» "pp") from rfl, t2 (val% «main_loop2» "pp") (by norm_num)]; exact hP
  have hhis2 : ∀ v < 4, σ2 (sHis v) = eOfNat (L >>> (8 * v)) := fun v hv => by
    rw [show sHis v = V.n ((val% «main_loop2» "his[0]") + v) from rfl, t2 _ (by omega)]; exact hhis v hv
  have hwin2 : ∀ w < 4, σ2 (sWin w) = ofK (addressOfIndex (lxWin L w)) := fun w hw => by
    rw [show sWin w = V.n ((val% «main_loop2» "windows[0]") + w) from rfl, t2 _ (by omega)]; exact hwin w hw
  have hpow2 : ∀ s < 13, σ2 (sPower s) = gen ^ s := fun s hs => by
    rw [show sPower s = V.n ((val% «main_loop2» "powers[0]") + s) from rfl, t2 _ (by omega)]; exact hpow s hs
  -- the digest decodes
  have hidx : σ2 (sHis 0) = eOfNat L := hhis2 0 (by norm_num)
  have hM : HashSig.littleEndianBytes 32 m =
      [σ2 (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#2")),
        σ2 (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#3"))].flatMap cellBytes := by
    rw [hlo, hhi]
    calc HashSig.littleEndianBytes 32 m = HashSig.littleEndianBytes 32 (cellPairVal (cellOf128
          (m.extractLsb' 0 128)) (cellOf128 (m.extractLsb' 128 128))) := by rw [cellPairVal_cellOf128]
      _ = _ := by rw [bytesLE_cellPairVal]; simp
  have ha : cellBytes (σ2 (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#1"))) =
      LeanXmss.tweakBytes (.message ⟨L, hL⟩) := by
    rw [hmsg, hidx]
    exact xMsgAdr_bytes hL
  obtain ⟨enc, hdec⟩ := otsLeaf_decode hleaf
  have hmd := messageDigest_cells xq_keccak (pp := cellOf128 pk.parameter) (rho := cellOf128 sig.randomizer)
    ha hM
  rw [hxpp, show xv (cellOf128 sig.randomizer) = sig.randomizer from cellVal_cellOf128 _] at hmd
  have hD : σ2 (sD0 (val% «main_loop2» "rho")) = (hcell (cellOf128 pk.parameter ::
      σ2 (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#1")) ::
      [σ2 (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#2")),
        σ2 (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#3"))] ++ [cellOf128 sig.randomizer])).1 := by
    show σ2 (.n (val% «main_loop2» "digest[0]")) = _
    rw [hdig, hP2, hrho]; rfl
  have hx : xv (σ2 (sD0 (val% «main_loop2» "rho"))) = @LeanXmss.Verification.messageDigestWithHash Id _ ⟨Node.keccakBits⟩
      pk.parameter sig.leafIndex m sig.randomizer := by
    rw [hD]; exact hmd.symm
  have hdec' : LeanXmss.Codeword.decode (xv (σ2 (sD0 (val% «main_loop2» "rho")))) = some enc := by rw [hx]; exact hdec
  obtain ⟨hN, hs⟩ := digest_digits hdec'
  have hNx : (xv (σ2 (sD0 (val% «main_loop2» "rho")))).toNat = xDigestN pk m sig := congrArg BitVec.toNat hx
  rw [hNx] at hN hs
  -- after the digest
  have hc := sCore_complete_digits (C := C) (rd := rd) hW (b := (val% «main_loop2» "rho")) (by decide) hm σ2 hpad2
    hpow2 hL hhis2 hwin2 hN hs (xVals sig) (xSibs sig)
  rw [e0] at hc
  exact (hc.keep (Q := fun σ => σ (sRho (val% «main_loop2» "rho")) = cellOf128 sig.randomizer ∧
      σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#2")) = cellOf128 (m.extractLsb' 0 128) ∧
      σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#3")) = cellOf128 (m.extractLsb' 128 128))
    (Q' := fun σ => σ (sRho (val% «main_loop2» "rho")) = cellOf128 sig.randomizer ∧
      σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#2")) = cellOf128 (m.extractLsb' 0 128) ∧
      σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#3")) = cellOf128 (m.extractLsb' 128 128))
    ⟨hrho, hlo, hhi⟩
    (fun σ' he' ⟨q1, q2, q3⟩ => ⟨by
        rw [show sRho (val% «main_loop2» "rho") = V.n (val% «main_loop2» "rho") from rfl, he'.apply (Or.inl (by simp only [sA]; omega))]; exact q1,
      by rw [he'.apply (Or.inl (by simp only [sA]; omega))]; exact q2,
      by rw [he'.apply (Or.inl (by simp only [sA]; omega))]; exact q3⟩)).mono le_rfl le_rfl
    (fun σ' ⟨h1, h2, h3, h4⟩ => ⟨h2, h3, h4, h1⟩)

/-- **`verify_lean_xmss` is complete**, given the path windows' completeness: on every valuation
agreeing below its end, the check holds the values it hints (`XSegVals`). -/
theorem verify_lean_xmss_complete_vals_of (hW : LxWindowsC) (C : CallRel) (rd : Reader) (σ : Val)
    (pk : HashSig.PublicKey) (m : HashSig.Message) (sig : LeanXmss.Signature) (hm : MemOK rd 256)
    (hat : ClaimAt rd (σ sSigner) (cellOf128 pk.root) (cellOf128 pk.parameter)
      (cellOf128 (m.extractLsb' 0 128)) (cellOf128 (m.extractLsb' 128 128)))
    (hv : LeanXmss.verifyWithKeccak pk m sig = true) :
    Completes C rd (val% «main_loop2» "pp") (xEnd + 1) xSeg σ (fun σ' => ∀ σ'', AgreeBelow (xEnd + 1) σ' σ'' → XSegVals pk m sig σ'') := by
  have hroot := (xmssVerify_iff pk m sig).mp hv
  obtain ⟨hldR, hldP, hldLo, hldHi⟩ := hat
  set L := sig.leafIndex.val with hLdef
  have hL : L < 2 ^ 32 := sig.leafIndex.isLt
  have hxpp : xpp (cellOf128 pk.parameter) = pk.parameter := cellVal_cellOf128 _
  rw [xSeg_split]
  -- the prologue
  refine Completes.append (m := (val% «main_loop2» "rho")) (by norm_num) (by norm_num) sPrologue_nb
    (sPrologue_complete σ hldP (fun w => eOfNat (L >>> (8 * w))) (fun w => ofK (addressOfIndex (lxWin L w))))
    (fun σ1 he1 ⟨hP1, hhis1, hwin1, hpow1⟩ => ?_)
  have hs1 : σ1 sSigner = σ sSigner := he1.apply (Or.inl (by norm_num))
  -- the digest, the codeword, the leaf and the path
  obtain ⟨hnb, hbody⟩ := xBody_complete (C := C) (rd := rd) hW σ1 pk m sig hm (by rw [hs1]; exact hldLo)
    (by rw [hs1]; exact hldHi) hP1 hhis1 hwin1 hpow1 hv
  refine Completes.append (m := xEnd) (by norm_num) (by norm_num) hnb hbody.withHolds
    (fun σ3 he3 ⟨⟨hrho, hlo, hhi, hk3⟩, hh3⟩ => ?_)
  have t3 : ∀ k < (val% «main_loop2» "rho"), σ3 (.n k) = σ1 (.n k) := fun k hk => he3.apply (Or.inl hk)
  have hs3 : σ3 sSigner = σ sSigner := by
    rw [show sSigner = V.n (val% «main_loop2» "s3#2") from rfl, t3 (val% «main_loop2» "s3#2") (by norm_num)]; exact hs1
  have hP3 : σ3 sLxPP = cellOf128 pk.parameter := by
    rw [show sLxPP = V.n (val% «main_loop2» "pp") from rfl, t3 (val% «main_loop2» "pp") (by norm_num)]; exact hP1
  have hhis3 : ∀ v < 4, σ3 (sHis v) = eOfNat (L >>> (8 * v)) := fun v hv => by
    rw [show sHis v = V.n ((val% «main_loop2» "his[0]") + v) from rfl, t3 _ (by omega)]; exact hhis1 v hv
  have hwin3 : ∀ w < 4, σ3 (sWin w) = ofK (addressOfIndex (lxWin L w)) := fun w hw => by
    rw [show sWin w = V.n ((val% «main_loop2» "windows[0]") + w) from rfl, t3 _ (by omega)]; exact hwin1 w hw
  have hpow3 : ∀ s < 13, σ3 (sPower s) = gen ^ s := fun s hs => by
    rw [show sPower s = V.n ((val% «main_loop2» "powers[0]") + s) from rfl, t3 _ (by omega)]; exact hpow1 s hs
  have hkw3 : ∀ w < 4, sKw σ3 w = lxWin L w := fun w hw =>
    logG_eq (lxWin_lt L w) (by norm_num) (hwin3 w hw)
  -- the root is the scheme's
  obtain ⟨hd3, hst3, hsb3⟩ := hk3 σ3 (fun _ _ => rfl)
  have hsig3 : xmssSigOf σ3 = sig := xmssSigOf_eq hkw3 hrho hst3 hsb3
  obtain ⟨-, -, -, hpad3, hr⟩ := xBody_sound (rest := []) hpow3 (by
    rw [List.append_nil, xBody_eq]; exact hh3)
  have hr' := hr
  rw [hsig3, hP3, hxpp, hlo, hhi, cellPairVal_cellOf128] at hr'
  have hr1 : xv (σ3 (.n xRoot)) = pk.root := by
    have e0' : (xPath (val% «main_loop2» "rho")).2.2 = .n xRoot := congrArg (·.2) xPath_snd
    rw [e0'] at hr'
    exact Option.some.inj (hr'.symm.trans hroot)
  have hR3 : σ3 (.n xRoot) = cellOf128 pk.root :=
    cellVal_inj (by
      show xv (σ3 (.n xRoot)) = _
      rw [hr1]; exact (cellVal_cellOf128 _).symm)
  -- the key's root
  refine Completes.load ⟨(val% «main_loop2» "s3#2"), by norm_num, rfl⟩ (w := cellOf128 pk.root) (by rw [hs3]; exact hldR) le_rfl
    (fun σ6 he6 e6 => ?_)
  refine completes_atoms rfl (Ext.refl _ _ _) (fun σ'' hag => ?_) (fun a ha => ?_)
  · have a3 : AgreeBelow xEnd σ3 σ'' := fun k hk => (he6.agree k hk).trans (hag k (by omega))
    obtain ⟨d0, s0, p0⟩ := hk3 σ'' a3
    refine ⟨fun v hv => ?_, fun w hw => ?_, ?_, d0, s0, p0⟩
    · rw [show sHis v = V.n ((val% «main_loop2» "his[0]") + v) from rfl, ← a3 ((val% «main_loop2» "his[0]") + v) (by simp only [xEnd] at *; omega)]
      exact hhis3 v hv
    · rw [show sWin w = V.n ((val% «main_loop2» "windows[0]") + w) from rfl, ← a3 ((val% «main_loop2» "windows[0]") + w) (by simp only [xEnd] at *; omega)]
      exact hwin3 w hw
    · rw [show sRho (val% «main_loop2» "rho") = V.n (val% «main_loop2» "rho") from rfl, ← a3 (val% «main_loop2» "rho") (by norm_num)]; exact hrho
  simp only [List.mem_singleton, Stmt.atom.injEq] at ha
  subst ha
  show σ6 (.n xRoot) + σ6 (.n xEnd) = 0
  rw [he6.apply (Or.inl (by norm_num)), hR3, e6]
  exact e_add_self _

/-- **`verify_lean_xmss` is complete**, given the path windows' completeness. -/
theorem verify_lean_xmss_complete_holds_of (hW : LxWindowsC) : verify_lean_xmss_complete_Spec :=
  fun C rd σ pk m sig hm hat hv =>
    (verify_lean_xmss_complete_vals_of hW C rd σ pk m sig hm hat hv).mono le_rfl le_rfl fun _ _ => trivial

/-- **`verify_lean_xmss` is complete**, inline in `main_loop2`. -/
theorem verify_lean_xmss_complete_holds : verify_lean_xmss_complete_Spec :=
  verify_lean_xmss_complete_holds_of lxWindowsC

end
end LeanVM.Guest.B1.Sig
