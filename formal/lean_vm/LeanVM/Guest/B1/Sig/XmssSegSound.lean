/-
  LeanVM.Guest.B1.Sig.XmssSegSound

  The leanXMSS check inline in `main_loop2` (`verify_lean_xmss`, `lean_ethereum.py`) is
  sound: whenever its statements hold, the rest holds, and the signature its valuation holds
  verifies the claim at its pointer (`verify_lean_xmss_sound_holds`).
-/

module

public import LeanVM.Guest.B1.Sig.XmssSegArms
public import LeanVM.Guest.B1.Sig.XmssSegPath
import LeanVM.Guest.B1.Sig.XmssAddr
public import LeanVM.Guest.B1.Sig.InterfaceP
import Common.Codec
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2
import LeanVM.Guest.B1.Sig.Digest80
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits

/-!
# The leanXMSS check of `main_loop2`, sound

`xmssSigOf σ`: the leaf index of the four windows the path's dispatches take (`sKw`, `lxIndex`),
the randomizer, the chain starts in the codeword's arms taken (`sStart`) and the hinted siblings in
the windows' arms taken (`sSibAt`).

`verify_lean_xmss_sound_holds : verify_lean_xmss_sound_Spec xmssSigOf`: the prologue gives `P` and
the powers; then the digest, the step addresses, the codeword, the leaf and the four windows, each
window an arm `k < 256` and its pin; the four pins make the hinted shifts the windows' index
(`lx_his`); then the root the path reaches from the one-time leaf is the scheme's, asserted to be
the claim's first cell.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The signature the valuation holds -/

/-- The hinted sibling of level `l` of the path: in the arm its window's dispatch takes. -/
noncomputable def sSibAt (σ : Val) (b l : Nat) : E :=
  lxSibF σ (l / 8) (lxArmB (l / 8) 0 (sKw σ (l / 8)) ((sWinIn b (l / 8)).1 + 5)) (l % 8)

/-- **The leanXMSS signature the check of `main_loop2` verifies**, read off the loop's valuation:
the leaf index of the windows' arms, the randomizer, the chain values (each chain's hinted start,
in the arm its group's dispatch takes) and the path (each level's hinted sibling, in the arm its
window's dispatch takes). -/
noncomputable def xmssSigOf (σ : Val) : LeanXmss.SignatureFields :=
  ⟨⟨lxIndex (sKw σ), lxIndex_lt fun w _ => sKw_lt σ w⟩, xv (σ (sRho (val% «main_loop2» "rho"))),
    fun i => xv (σ (sStart (sW (val% «main_loop2» "rho")) σ (sA (val% «main_loop2» "rho") + 6) (sA (val% «main_loop2» "rho") + 6 + 75) i.val)),
    fun l => xv (sSibAt σ (val% «main_loop2» "rho") l.val)⟩

theorem lxWin_lxIndex {K : Nat → Nat} (hk : ∀ w < 4, K w < 256) {w : Nat} (hw : w < 4) :
    lxWin (lxIndex K) w = K w := by
  have := hk 0 (by omega); have := hk 1 (by omega); have := hk 2 (by omega); have := hk 3 (by omega)
  simp only [lxWin, lxIndex, Nat.shiftRight_eq_div_pow]
  interval_cases w <;> norm_num <;> omega

/-! ## The prologue and the digest -/

variable {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop}

attribute [local irreducible] kMsg sCodewordT lxWindowT

theorem sPrologue_atoms : atomsOnly sPrologue = true := by decide

theorem sPrologue_sound (h : AtomsHold rd σ sPrologue) :
    LoadHolds rd (σ sSigner) 1 (σ sLxPP) ∧ ∀ s < 13, σ (sPower s) = gen ^ s := by
  refine ⟨h.atom (a := .load sLxPP sSigner 1) (by simp [sPrologue, loadS]), fun s hs => ?_⟩
  have e := h.atom (a := .const (.n ((val% «main_loop2» "powers[0]") + s)) (word (2 ^ s) 0)) (by
    simp only [sPrologue, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨s, hs, rfl⟩)
  simp only [Atom.Holds] at e
  rw [sPower, e, word_eq_eOfNat, Value.gen_pow_eq_eOfNat (by omega)]

theorem sDigest_atoms (b : Nat) : atomsOnly (sDigest b) = true := rfl

theorem sDigest_pad (b k : Nat) (hk : k < 5) :
    cst (b + 10 + k) (word (if k = 0 then 1 else 0) 0) ∈ sDigest b := by
  simp only [sDigest, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inr ⟨k, hk, rfl⟩)

/-- **The digest**: the message's cells loaded, the padding run set, the digest of `P`, the
message's address, the two cells and the randomizer. -/
theorem sDigest_sound (h : AtomsHold rd σ (sDigest (val% «main_loop2» "rho"))) :
    LoadHolds rd (σ sSigner) 2 (σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#2"))) ∧ LoadHolds rd (σ sSigner) 3 (σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#3"))) ∧
      PadOK σ sLxPad ∧ σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#1")) = σ (sHis 0) + word (tw 12) 0 ∧
      σ (.n (val% «main_loop2» "digest[0]")) = (hcell [σ sLxPP, σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#1")), σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#2")), σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#3")), σ (.n (val% «main_loop2» "rho"))]).1 := by
  have ld2 := h.atom (a := .load (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#2")) sSigner 2) (by simp [sDigest, loadS])
  have ld3 := h.atom (a := .load (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#3")) sSigner 3) (by simp [sDigest, loadS])
  have ad := h.atom (a := .add (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#1")) (sHis 0) (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#0"))) (by simp [sDigest, addS])
  have cA := h.atom (a := .const (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#0")) (word (tw 12) 0)) (by simp [sDigest, cst])
  have cp := h.atom (a := .copy (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#4")) (.n (val% «main_loop2» "rho"))) (by simp [sDigest, copyS])
  have c1 := h.atom (a := .const (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#4[1]")) (word 1 0)) (by simp [sDigest, cst])
  have c2 := h.atom (a := .const (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#4[2]")) (word 0 0)) (by simp [sDigest, cst])
  have c3 := h.atom (a := .const (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#4[3]")) (word 0 0)) (by simp [sDigest, cst])
  have c4 := h.atom (a := .const (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#5")) (word (2 ^ 63) 0)) (by simp [sDigest, cst])
  have p0 : σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#6")) = word (if 0 = 0 then 1 else 0) 0 := h.atom (sDigest_pad (val% «main_loop2» "rho") 0 (by norm_num))
  have p1 : σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#6[1]")) = word (if 1 = 0 then 1 else 0) 0 := h.atom (sDigest_pad (val% «main_loop2» "rho") 1 (by norm_num))
  have p2 : σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#6[2]")) = word (if 2 = 0 then 1 else 0) 0 := h.atom (sDigest_pad (val% «main_loop2» "rho") 2 (by norm_num))
  have p3 : σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#6[3]")) = word (if 3 = 0 then 1 else 0) 0 := h.atom (sDigest_pad (val% «main_loop2» "rho") 3 (by norm_num))
  have p4 : σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#6[4]")) = word (if 4 = 0 then 1 else 0) 0 := h.atom (sDigest_pad (val% «main_loop2» "rho") 4 (by norm_num))
  simp only [Atom.Holds, word_zero] at ad cA cp c1 c2 c3 c4
  simp only [↓reduceIte, word_zero, one_ne_zero, OfNat.ofNat_ne_zero] at p0 p1 p2 p3 p4
  refine ⟨ld2, ld3, ⟨p0, p1, p2, p3, p4⟩, by rw [ad, cA], ?_⟩
  have hk : AtomsHold rd σ [kecS [sLxPP, .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#1"), .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#2"), .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#3"), .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#4"), .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#4[1]"), .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#4[2]"), .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#4[3]"), .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#5"),
      .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#6[1]"), .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#6[2]"), .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#6[3]"), .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#6[4]")] (runV (val% «main_loop2» "digest[0]") 1) false false] :=
    h.sub fun x hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      simp [sDigest]
  have := kec80_sound hk c1 c2 c3 c4 p1 p2 p3 p4
  rw [← cp]
  exact this

/-! ## The codeword and the leaf -/

theorem sW_atoms (b : Nat) : StepAtoms (sW b) := fun i _ _ _ _ => by
  show atomsOnly (if i = 0 then _ else _) = true
  split <;> rfl

/-- **The chain step**: the hash of `P`, the step's address, the value and the chain's index, the
zero cell's word for chain `0`, its own constant's for another. -/
theorem sStep_sound (hpad : PadOK σ sLxPad) (b : Nat) :
    StepSound rd σ (sW b)
      (fun i s y => (hcell [σ sLxPP, σ (.n (sA b + 2 * s + 1)), y, eOfNat i]).1) := by
  intro i s v c o h
  show σ (.n o) = (hcell [σ sLxPP, σ (.n (sA b + 2 * s + 1)), σ v, eOfNat i]).1
  by_cases hi : i = 0
  · subst hi
    have hst : (sW b).step 0 s v c o =
        k64 sLxPad sLxPP (.n (sA b + 2 * s + 1)) v (.n (sLxPad + 1)) c o := rfl
    rw [hst] at h
    rw [k64_sound hpad h, hpad.2.1, eOfNat_zero]
  · have hst : (sW b).step i s v c o =
        cst c (word i 0) :: k64 sLxPad sLxPP (.n (sA b + 2 * s + 1)) v (.n c) (c + 1) o := by
      show (if i = 0 then _ else _) = _
      simp only [hi, ↓reduceIte]
    rw [hst] at h
    have e : σ (.n c) = word i 0 := h.atom (List.mem_cons_self ..)
    rw [k64_sound hpad (h.sub fun x hx => List.mem_cons_of_mem _ hx), e, word_eq_eOfNat]

theorem sCodewordT_tips (W : WotsT) (target : E) (d0 : V) (dg : Nat) :
    (sCodewordT W target d0 dg).2.2 = (List.range 64).map (sTip W (dg + 75)) := by
  have hgs := sGroupsT_eq W dg (dg + 75) 16 0
  simp only [Nat.zero_add] at hgs
  have hgs' : (sGroupsT W dg 16 0 (.n (val% «main_loop2» "xi")) (.n (val% «main_loop2» "xi")) (dg + 75)).2 = _ := hgs
  unfold sCodewordT
  simp only
  rw [hgs']
  rfl

theorem sLeafK_atoms (b : Nat) : atomsOnly (sLeafK b).1 = true := kMsg_atoms ..

theorem xBody_split (b : Nat) : xBody b =
    sDigest b ++ (xStepAddrs (sHis 0) (sA b) ++ ((sCw b).1 ++ (sLeafAddr b ++
      ((sLeafK b).1 ++ (xPath b).1)))) := by
  simp only [xBody, List.append_assoc]

theorem xPath_snd_eq (b : Nat) : (xPath b).2 = sWinIn b 4 :=
  lxWindowsT_snd 4 0 (.n (sLeafK b).2.2) (sLeafK b).2.1

/-! ## The check -/

/-- **The check after its prologue, sound**: the rest holds, the message's cells are loaded, and
the root the path reaches is the scheme's: the fold of the signature's path over the leaf its
one-time signature recovers from the message. -/
theorem xBody_sound (hpow : ∀ s < 13, σ (sPower s) = gen ^ s) {rest : List Stmt} {next : Prop}
    (h : Stmt.HoldsList C rd σ (xBody (val% «main_loop2» "rho") ++ rest) next kret) :
    Stmt.HoldsList C rd σ rest next kret ∧
      LoadHolds rd (σ sSigner) 2 (σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#2"))) ∧
      LoadHolds rd (σ sSigner) 3 (σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#3"))) ∧
      PadOK σ sLxPad ∧
      (@LeanXmss.Verification.otsLeafWithHash Id _ ⟨Node.keccakBits⟩ (xpp (σ sLxPP))
          (xmssSigOf σ).leafIndex
          (HashSig.Message.ofValue
            (cellPairVal (σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#2")))
              (σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#3")))))
          (xmssSigOf σ).randomizer (xmssSigOf σ).chainValues).map
        (fun leaf => @LeanXmss.Verification.treeFoldWithHash Id _ ⟨Node.keccakBits⟩ (xpp (σ sLxPP))
          (xmssSigOf σ).leafIndex (xmssSigOf σ).authenticationPath LeanXmss.logLifetime leaf) =
        some (xv (σ (xPath (val% «main_loop2» "rho")).2.2)) := by
  rw [xBody_split] at h
  simp only [List.append_assoc] at h
  -- the digest
  have s2 := holdsList_split_atoms (sDigest_atoms (val% «main_loop2» "rho")) h
  obtain ⟨hld2, hld3, hpad, hmsg, hdig⟩ := sDigest_sound (atomsHold_of_holdsList (sDigest_atoms (val% «main_loop2» "rho")) s2.1)
  -- the step addresses
  have s3 := holdsList_split_atoms (xs := xStepAddrs (sHis 0) (sA (val% «main_loop2» "rho"))) (xStepAddrs_atoms _ _) s2.2
  have hsteps := xStepAddrs_sound (atomsHold_of_holdsList (xStepAddrs_atoms _ _) s3.1)
  -- the codeword
  obtain ⟨s4, htips, hsum, hd⟩ := sCodewordT_sound (W := sW (val% «main_loop2» "rho")) (sW_atoms (val% «main_loop2» "rho"))
    (sStep_sound hpad (val% «main_loop2» "rho")) hpow (target := xTarget) (d0 := sD0 (val% «main_loop2» "rho")) (dg := sA (val% «main_loop2» "rho") + 6) s3.2
  -- the leaf
  have s5 := holdsList_split_atoms (xs := sLeafAddr (val% «main_loop2» "rho")) (atomsOnly_cst_addS _ _ _ _ _) s4
  have hla := atomsHold_of_holdsList (atomsOnly_cst_addS _ _ _ _ _) s5.1
  have e1 : σ (.n (sCw (val% «main_loop2» "rho")).2.1) = word (tw 2) 0 := hla.atom (List.mem_cons_self ..)
  have e2 : σ (.n ((sCw (val% «main_loop2» "rho")).2.1 + 1)) = σ (sHis 0) + σ (.n (sCw (val% «main_loop2» "rho")).2.1) :=
    hla.atom (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have s6 := holdsList_split_atoms (xs := (sLeafK (val% «main_loop2» "rho")).1) (sLeafK_atoms (val% «main_loop2» "rho")) s5.2
  have hlk := atomsHold_of_holdsList (sLeafK_atoms (val% «main_loop2» "rho")) s6.1
  -- the path
  obtain ⟨s7, hwin⟩ := lxWindowsT_sound hpad 4 0 (.n (sLeafK (val% «main_loop2» "rho")).2.2) (sLeafK (val% «main_loop2» "rho")).2.1 s6.2
  refine ⟨s7, hld2, hld3, hpad, ?_⟩
  -- the index
  have hk : ∀ w < 4, sKw σ w < 256 := fun w _ => sKw_lt σ w
  set L := lxIndex (sKw σ) with hLdef
  have hL : L < 2 ^ 32 := lxIndex_lt hk
  have hpin : ∀ w < 4, LxPin σ w (sKw σ w) := fun w hw => by
    have := (hwin w hw).1
    rwa [Nat.zero_add] at this
  have hp8 : σ (sPower 8) = eOfNat (2 ^ 8) := by
    rw [hpow 8 (by norm_num), Value.gen_pow_eq_eOfNat (by norm_num)]
  have hhis : ∀ w < 4, σ (sHis w) = eOfNat (L >>> (8 * w)) := lx_his (h := fun w => σ (sHis w)) hk
    (by rw [hpin 3 (by norm_num)]; rfl) (fun w hw => by
      rw [hpin w (by omega)]; simp only [show ¬ (w + 1 = 4) by omega, ↓reduceIte, hp8])
  have hwk : ∀ w < 4, sKw σ w = lxWin L w := fun w hw => (lxWin_lxIndex hk hw).symm
  have hidx : σ (sHis 0) = eOfNat L := hhis 0 (by norm_num)
  -- the values
  set W := sW (val% «main_loop2» "rho") with hW
  set dg := sA (val% «main_loop2» "rho") + 6 with hdg
  set dig := lxDigit (sK σ dg) with hdigdef
  have hdig4 : ∀ j, dig j < 4 := fun j => lxDigit_lt _ j
  have hsum64 : ∑ i ∈ Finset.range 64, dig i = 133 := by
    have h133 : gen ^ (∑ i ∈ Finset.range 64, dig i) = gen ^ 133 := by rw [hsum, xTarget_eq]
    have hle : ∑ i ∈ Finset.range 64, dig i ≤ ∑ _i ∈ Finset.range 64, 3 :=
      Finset.sum_le_sum fun j _ => by have := hdig4 j; omega
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    exact Value.gen_pow_inj (by omega) (by norm_num) h133
  have hsum' : ∑ i ∈ Finset.range LeanXmss.chainCount, dig i = LeanXmss.targetSum := hsum64
  have hd' : σ (sD0 (val% «main_loop2» "rho")) = lit (∑ j ∈ Finset.range LeanXmss.chainCount, dig j * 4 ^ j) := hd
  -- the addresses
  have hadr : ∀ st : HashSig.ChainStep, cellBytes (σ (.n (sA (val% «main_loop2» "rho") + 2 * st.val + 1))) =
      LeanXmss.tweakBytes (.chain ⟨L, hL⟩ st) := by
    intro st
    rw [hsteps st.val st.isLt, hidx]
    exact xStepAdr_bytes hL st.isLt
  have haLeaf : cellBytes (σ (.n ((sCw (val% «main_loop2» "rho")).2.1 + 1))) = LeanXmss.tweakBytes (.leaf ⟨L, hL⟩) := by
    rw [e2, e1, hidx]
    exact xLeafAdr_bytes hL
  have haMsg : cellBytes (σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#1"))) =
      LeanXmss.tweakBytes (.message ⟨L, hL⟩) := by
    rw [hmsg, hidx]
    exact xMsgAdr_bytes hL
  -- the leaf
  have htipsL : (sCw (val% «main_loop2» "rho")).2.2 = (List.range 64).map (sTip W (dg + 75)) := sCodewordT_tips ..
  have hcells : ((sLeafCells (val% «main_loop2» "rho")).map KC.cell).map (KC.val σ) =
      σ sLxPP :: σ (.n ((sCw (val% «main_loop2» "rho")).2.1 + 1)) :: (List.range 64).map (fun i => σ (sTip W (dg + 75) i)) := by
    simp only [sLeafCells, List.map_cons, List.map_map]
    rw [htipsL]
    simp [KC.val]
  have hleaf := kMsg_sound (out := none) hpad (by simp) hlk (by
    rw [List.length_map, sLeafCells, List.length_cons, List.length_cons, htipsL, List.length_map,
      List.length_range]) (fun j hj => by
      rw [hcells]
      exact cellsBytes_getD_past (by simp; omega))
  rw [hcells, List.take_of_length_le (by rw [length_cellsBytes]; simp)] at hleaf
  have hlo : σ (.n (sLeafK (val% «main_loop2» "rho")).2.2) = (hcell (σ sLxPP :: σ (.n ((sCw (val% «main_loop2» "rho")).2.1 + 1)) ::
      List.map (fun i => σ (sTip W (dg + 75) i)) (List.range LeanXmss.chainCount))).1 := hleaf
  -- the scheme
  have hM : (HashSig.Message.ofValue (cellPairVal
        (σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#2")))
        (σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#3"))))).bytes.toList =
      [σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#2")),
        σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#3"))].flatMap cellBytes := by
    rw [HashSig.Message.ofValue_bytes, bytesLE_cellPairVal]; simp
  have hdig' : σ (sD0 (val% «main_loop2» "rho")) = (hcell (σ sLxPP :: σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#1")) ::
      [σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#2")),
        σ (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#3"))] ++ [σ (sRho (val% «main_loop2» "rho"))])).1 := hdig
  show (@LeanXmss.Verification.otsLeafWithHash Id _ ⟨Node.keccakBits⟩ (xpp (σ sLxPP)) ⟨L, hL⟩ _
      (xv (σ (sRho (val% «main_loop2» "rho")))) (fun i => xv (σ (sStart W σ dg (dg + 75) i.val)))).map
    (fun leaf => @LeanXmss.Verification.treeFoldWithHash Id _ ⟨Node.keccakBits⟩ (xpp (σ sLxPP)) ⟨L, hL⟩
      (fun l => xv (sSibAt σ (val% «main_loop2» "rho") l.val)) LeanXmss.logLifetime leaf) = _
  rw [otsLeaf_id, messageDigest_cells xq_keccak haMsg hM, ← hdig', hd', decode_lit hdig4 hsum',
    Option.map_some, Option.map_some]
  refine congrArg some ?_
  have hrc : ∀ i : LeanXmss.ChainIndex, @LeanXmss.Verification.recoverChainWithHash Id _ ⟨Node.keccakBits⟩
      (xpp (σ sLxPP)) ⟨L, hL⟩ i ⟨dig i.val, hdig4 _⟩ (xv (σ (sStart W σ dg (dg + 75) i.val))) =
      xv (σ (sTip W (dg + 75) i.val)) := by
    intro i
    rw [recoverChain_cells xq_keccak (pp := σ sLxPP) (adr := fun s => σ (.n (sA (val% «main_loop2» "rho") + 2 * s + 1))) hadr,
      htips i.val i.isLt, chainT_eq_xChain' (fun s y => rfl)]
  rw [show (fun i : LeanXmss.ChainIndex => @LeanXmss.Verification.recoverChainWithHash Id _
      ⟨Node.keccakBits⟩ (xpp (σ sLxPP)) ⟨L, hL⟩ i ⟨dig i.val, hdig4 _⟩
        (xv (σ (sStart W σ dg (dg + 75) i.val)))) = fun i => xv (σ (sTip W (dg + 75) i.val)) from funext hrc,
    leafHash_cells xq_keccak (fun i => σ (sTip W (dg + 75) i)) haLeaf, ← hlo]
  -- the path
  have hA : ∀ l < LeanXmss.logLifetime, cellBytes (lxNodeAddr L (l / 8) (l % 8)) =
      LeanXmss.tweakBytes (.node (l + 1) ((⟨L, hL⟩ : LeanXmss.LeafIndex).val / 2 ^ (l + 1))) :=
    fun l hl => xNodeAdr_bytes hL (by simpa [LeanXmss.logLifetime] using hl)
  rw [treeFold_cells xq_keccak hA (sSibAt σ (val% «main_loop2» "rho")) LeanXmss.logLifetime le_rfl]
  refine congrArg xv ?_
  have hpw : ∀ r < 8, σ (sPower (7 - r)) = eOfNat (2 ^ (7 - r)) := fun r _ => by
    rw [hpow _ (by omega), Value.gen_pow_eq_eOfNat (by omega)]
  have hX : ∀ w < 4, σ (sWinIn (val% «main_loop2» "rho") (w + 1)).2 = mFold (σ sLxPP) (fun l => lxNodeAddr L (l / 8) (l % 8))
      (fun l => L.testBit l) (sSibAt σ (val% «main_loop2» "rho")) 8 (8 * w) (σ (sWinIn (val% «main_loop2» "rho") w).2) := by
    intro w hw
    have hw' := (hwin w hw).2
    rw [Nat.zero_add] at hw'
    refine hw'.trans (mFold_congr' 8 (8 * w) 0 _ fun j hj => ⟨?_, ?_, ?_⟩).symm
    · show lxNodeAddr L ((8 * w + j) / 8) ((8 * w + j) % 8) = lxAtF σ w (sKw σ w) (0 + j)
      rw [show (8 * w + j) / 8 = w by omega, show (8 * w + j) % 8 = j by omega, Nat.zero_add, hwk w hw]
      unfold lxAtF
      rw [hpw j hj]
      exact (lx_at hL hhis hw hj).symm
    · show L.testBit (8 * w + j) = lxBitF (sKw σ w) (0 + j)
      rw [Nat.zero_add, hwk w hw, lxBitF]
      have hb := lx_bit L w j hj
      by_cases ht : L.testBit (8 * w + j) = true
      · rw [ht]; exact (decide_eq_true (hb.mpr ht)).symm
      · rw [Bool.not_eq_true] at ht
        rw [ht]
        exact (decide_eq_false fun h => by rw [hb.mp h] at ht; exact Bool.noConfusion ht).symm
    · show sSibAt σ (val% «main_loop2» "rho") (8 * w + j) = _
      simp only [sSibAt, show (8 * w + j) / 8 = w by omega, show (8 * w + j) % 8 = j by omega,
        Nat.zero_add]
      rfl
  rw [xPath_snd_eq]
  exact xFold_windows (X := fun w => σ (sWinIn (val% «main_loop2» "rho") w).2) 4 hX

/-- **The leanXMSS check of `main_loop2` is sound**, for the signature its valuation holds. -/
theorem verify_lean_xmss_sound_holds : verify_lean_xmss_sound_Spec xmssSigOf := by
  intro C rd σ rest next kret h
  simp only [xSeg, List.append_assoc] at h
  -- the prologue
  have s0 := holdsList_split_atoms sPrologue_atoms h
  obtain ⟨hld1, hpow⟩ := sPrologue_sound (atomsHold_of_holdsList sPrologue_atoms s0.1)
  -- the digest, the codeword, the leaf and the path
  obtain ⟨s1, hld2, hld3, hpad, hroot⟩ := xBody_sound hpow s0.2
  -- the root
  have s2 := holdsList_split_atoms (xs := [loadS (.n (xPath (val% «main_loop2» "rho")).2.1) sSigner 0,
      .atom (.assertEq (xPath (val% «main_loop2» "rho")).2.2 (.n (xPath (val% «main_loop2» "rho")).2.1))]) rfl s1
  refine ⟨s2.2, ?_⟩
  have hend := atomsHold_of_holdsList (ss := [loadS _ sSigner 0, .atom (.assertEq _ _)]) rfl s2.1
  have hld0 := hend.atom (List.mem_cons_self ..)
  have he := hend.atom (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  simp only [Atom.Holds] at he
  rw [e_add_eq_zero_iff] at he
  have hr := hroot
  rw [he] at hr
  refine ⟨σ (.n (xPath (val% «main_loop2» "rho")).2.1), σ sLxPP, _, _, ⟨hld0, hld1, hld2, hld3⟩, ?_⟩
  simp only [xmssClaimOf]
  rw [xmssVerify_iff]
  exact hr

end
end LeanVM.Guest.B1.Sig
