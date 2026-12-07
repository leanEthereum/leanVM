/-
  LeanVM.Guest.B1.Sig.XmssSegCoreC

  leanXMSS's check inline in `main_loop2`, after its message digest, completes, given the path
  windows' completeness (`LxWindowsC`), and reads the signature back (`xmssSigOf_eq`).
-/

module

public import LeanVM.Guest.B1.Sig.XmssSegLeafC
public import LeanVM.Guest.B1.Sig.XmssSegWinSpec
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2
public import LeanVM.Guest.B1.Sig.XmssSegSound
public import LeanVM.Guest.B1.Sig.KMsgComplete
import LeanVM.Guest.B1.Sig.XmssCore
import LeanVM.Guest.B1.Sig.CompleteKit
import LeanVM.Guest.B1.Sig.CodewordComplete

/-!
# The check after its digest, complete

* `LxWindowsC`: what the path windows' completeness establishes (`XmssSegPathC`): the four windows
  complete from the leaf, the hinted siblings the given ones;
* `sCore_numBelow`, `sCore_complete_digits`: the step addresses, the codeword, the leaf and the
  path are numbered below their end and complete;
* `xVals`, `xSibs`, `xmssSigOf_eq`: the signature as cells, read back off the valuation;
* `digest_digits`, `otsLeaf_decode`, `cellPairVal_cellOf128`: the scheme's side.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader}

attribute [local irreducible] kMsg sCodewordT lxWindowT

/-! ## The scheme's side -/

/-- **A digest that decodes** is the literal of its `64` digits, which sum to `133`. -/
theorem digest_digits {x : E} {enc : LeanXmss.Encoding}
    (hd : LeanXmss.Codeword.decode (xv x) = some enc) :
    x = lit (∑ i ∈ Finset.range 64, (xv x).toNat / 4 ^ i % 4 * 4 ^ i) ∧
      ∑ i ∈ Finset.range 64, (xv x).toNat / 4 ^ i % 4 = 133 := by
  obtain ⟨-, hs, he⟩ := decode_some hd
  refine ⟨?_, hs⟩
  have he' : (xv x).toNat = ∑ i ∈ Finset.range 64, (xv x).toNat / 4 ^ i % 4 * 4 ^ i := he
  rw [← he']
  apply cellVal_inj
  rw [cellVal_lit]
  show cellVal x = BitVec.ofNat 128 (cellVal x).toNat
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem cellPairVal_cellOf128 (m : BitVec 256) :
    cellPairVal (cellOf128 (m.extractLsb' 0 128)) (cellOf128 (m.extractLsb' 128 128)) = m := by
  apply BitVec.eq_of_toNat_eq
  have hm : m.toNat < 2 ^ 256 := m.isLt
  rw [cellPairVal, BitVec.toNat_append, cellVal_cellOf128, cellVal_cellOf128, BitVec.extractLsb'_toNat,
    BitVec.extractLsb'_toNat, Nat.shiftLeft_eq, mul_comm, two_pow_mul_or (Nat.mod_lt _ (by positivity)),
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_zero, Nat.mod_eq_of_lt (a := m.toNat / 2 ^ 128) (by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; simpa using hm)]
  exact Nat.div_add_mod _ _

/-- A message's two cells hold its value. -/
theorem cellPairVal_msgLo (m : HashSig.Message) : cellPairVal (msgLo m) (msgHi m) = m.value :=
  cellPairVal_cellOf128 _

/-- **A one-time leaf exists only when the message digest decodes.** -/
theorem otsLeaf_decode {P : HashSig.PublicParameter} {key : LeanXmss.LeafIndex} {M : HashSig.Message}
    {R : HashSig.Randomizer} {vals : LeanXmss.ChainIndex → HashSig.Digest} {leaf : HashSig.Digest}
    (h : @LeanXmss.Verification.otsLeafWithHash Id _ ⟨Node.keccakBits⟩ P key M R vals = some leaf) :
    ∃ enc, LeanXmss.Codeword.decode
      (@LeanXmss.Verification.messageDigestWithHash Id _ ⟨Node.keccakBits⟩ P key M R) = some enc := by
  rw [otsLeaf_id] at h
  cases hd : LeanXmss.Codeword.decode
      (@LeanXmss.Verification.messageDigestWithHash Id _ ⟨Node.keccakBits⟩ P key M R) with
  | none => rw [hd] at h; simp at h
  | some enc => exact ⟨enc, rfl⟩

/-- The signature's chains' starts as cells. -/
def xVals (sig : LeanXmss.SignatureFields) (i : Nat) : E :=
  if h : i < 64 then cellOf128 (sig.chainValues ⟨i, h⟩) else 0

/-- The signature's siblings as cells. -/
def xSibs (sig : LeanXmss.SignatureFields) (l : Nat) : E :=
  if h : l < 32 then cellOf128 (sig.authenticationPath ⟨l, h⟩) else 0

/-- **The valuation holds the signature** when its windows' arms spell the leaf index and it holds
the randomizer, the starts and the siblings. -/
theorem xmssSigOf_eq {σ : Val} {sig : LeanXmss.SignatureFields}
    (hi : ∀ w < 4, sKw σ w = lxWin sig.leafIndex.val w)
    (hr : σ (sRho (val% «main_loop2» "rho")) = cellOf128 sig.randomizer)
    (hs : ∀ i < 64, σ (sStart (sW (val% «main_loop2» "rho")) σ (sA (val% «main_loop2» "rho") + 6) (sA (val% «main_loop2» "rho") + 6 + 75) i) = xVals sig i)
    (hp : ∀ l < 32, sSibAt σ (val% «main_loop2» "rho") l = xSibs sig l) :
    xmssSigOf σ = sig := by
  have hidx : lxIndex (sKw σ) = sig.leafIndex.val := by
    simp only [lxIndex, hi 0 (by norm_num), hi 1 (by norm_num), hi 2 (by norm_num), hi 3 (by norm_num)]
    exact lxIndex_lxWin sig.leafIndex.isLt
  cases sig with
  | mk idx r cv pa =>
    simp only [xmssSigOf, LeanXmss.SignatureFields.mk.injEq]
    refine ⟨Fin.ext hidx, by rw [hr]; exact cellVal_cellOf128 _, funext fun i => ?_, funext fun l => ?_⟩
    · have hi : i.val < 64 := i.isLt
      rw [hs i.val hi]
      simp only [xVals, hi, ↓reduceDIte]
      exact cellVal_cellOf128 _
    · have hl : l.val < 32 := l.isLt
      rw [hp l.val hl]
      simp only [xSibs, hl, ↓reduceDIte]
      exact cellVal_cellOf128 _

/-! ## The check after its digest -/

/-- The check after its digest: the step addresses, the codeword, the leaf and the path. -/
def sCore (b : Nat) : List Stmt :=
  xStepAddrs (sHis 0) (sA b) ++ ((sCw b).1 ++ (sLeafAddr b ++ ((sLeafK b).1 ++ (xPath b).1)))

theorem xBody_eq (b : Nat) : xBody b = sDigest b ++ sCore b := xBody_split b

theorem sLeafCells_nb (b : Nat) :
    ∀ c ∈ (sLeafCells b).map KC.cell, KCb ((sCw b).2.1 + 2) c := by
  have b1 := sCw_snd_ge b
  have htips : (sCw b).2.2 = (List.range 64).map (sTip (sW b) (sA b + 6 + 75)) :=
    sCodewordT_tips _ _ _ _
  intro c hc
  simp only [sLeafCells, List.map_cons, List.mem_cons, htips, List.map_map, List.mem_map,
    List.mem_range, Function.comp_apply] at hc
  rcases hc with rfl | rfl | ⟨i, hi, rfl⟩
  · exact ⟨(val% «main_loop2» "pp"), by omega, rfl⟩
  · exact ⟨_, by omega, rfl⟩
  · exact (sTip_nb b hi).mono' (by omega)

theorem sLeafK_ge {b : Nat} (hA : (val% «main_loop2» "digest[0]") ≤ sA b) : (sCw b).2.1 + 2 ≤ (sLeafK b).2.1 := by
  have := sCw_snd_ge b
  exact kMsg_le (show sLxPad + 5 ≤ (sCw b).2.1 + 2 by simp [sLxPad]; omega) (sLeafCells_nb b)

theorem sLeafPart_nb {b : Nat} (hA : (val% «main_loop2» "digest[0]") ≤ sA b) :
    NumBelow (sLeafK b).2.1 (Stmt.valsList (xStepAddrs (sHis 0) (sA b) ++ ((sCw b).1 ++
      (sLeafAddr b ++ (sLeafK b).1)))) := by
  have hidx := sHis_nb hA
  have b1 := sCw_snd_ge b
  have b2 := sLeafK_ge hA
  have hseq : SeqOK (sCw b).2.1 (sLeafAddr b) ((sCw b).2.1 + 2) :=
    ⟨rfl, ⟨rfl, hidx.mono' (by omega), ⟨_, by omega, rfl⟩⟩, rfl⟩
  have hcw : NumBelow (sCw b).2.1 (Stmt.valsList (sCw b).1) := by
    rw [sCw_eq]
    exact sCodewordT_numBelow (sWc_shape hA) le_rfl (sWc_pw b hA) ((sD0_nb b).mono' (by omega))
  simp only [valsList_append]
  exact ((xStepAddrs_seq hidx).numBelow.mono (by omega)).append ((hcw.mono (by omega)).append
    ((hseq.numBelow.mono b2).append (kMsg_numBelow (by simp [sLxPad]; omega) (sLeafCells_nb b))))

/-- **The check after its digest is numbered below its end**, which is past its codeword. -/
theorem sCore_numBelow (C : CallRel) (hW : LxWindowsC) (hm : MemOK rd 256) {b : Nat} (hA : (val% «main_loop2» "digest[0]") ≤ sA b) :
    NumBelow (xPath b).2.1 (Stmt.valsList (sCore b)) ∧ sA b + 88 ≤ (xPath b).2.1 := by
  have b1 := sCw_snd_ge b
  have b2 := sLeafK_ge hA
  have hout : (sLeafK b).2.2 + 1 ≤ (sLeafK b).2.1 :=
    kMsg_out sLxPad ((sLeafCells b).map KC.cell) 1056 false ((sCw b).2.1 + 2)
  obtain ⟨hwe, hwnb, -⟩ := hW C rd (.n (sLeafK b).2.2) (sLeafK b).2.1 0 hm (by norm_num)
    ⟨_, by omega, rfl⟩ (by omega)
  unfold sCore xPath
  refine ⟨?_, by omega⟩
  rw [show ∀ (A B C' D P : List Stmt), A ++ (B ++ (C' ++ (D ++ P))) = (A ++ (B ++ (C' ++ D))) ++ P from
    fun _ _ _ _ _ => by simp, valsList_append]
  exact ((sLeafPart_nb hA).mono hwe).append hwnb

/-- **The check after its digest completes**, given the path windows' completeness: its codeword at
the digest's digits `N`, its chains' starts `vals`, its siblings `sibs`: on any valuation agreeing
below its end the digit words are `N`'s groups and the starts and siblings read off are `vals` and
`sibs`. -/
theorem sCore_complete_digits (hW : LxWindowsC) {b : Nat} (hA : (val% «main_loop2» "digest[0]") ≤ sA b)
    (hm : MemOK rd 256) (σ : Val) (hpad : PadOK σ sLxPad) (hpow : ∀ s < 13, σ (sPower s) = gen ^ s)
    {L : Nat} (hL : L < 2 ^ 32) (hhis : ∀ v < 4, σ (sHis v) = eOfNat (L >>> (8 * v)))
    (hwin : ∀ w < 4, σ (sWin w) = ofK (addressOfIndex (lxWin L w))) {N : Nat}
    (hN : σ (sD0 b) = lit (∑ i ∈ Finset.range 64, N / 4 ^ i % 4 * 4 ^ i))
    (hs : ∑ i ∈ Finset.range 64, N / 4 ^ i % 4 = 133) (vals : Nat → E) (sibs : Nat → E) :
    Completes C rd (sA b) (xPath b).2.1 (sCore b) σ
      (fun σ' => ∀ σ'', AgreeBelow (xPath b).2.1 σ' σ'' →
        (∀ q < 16, σ'' (.n (sA b + 6 + q)) = ofK (addressOfIndex (lxK N q))) ∧
        (∀ i < 64, σ'' (sStart (sW b) σ'' (sA b + 6) (sA b + 6 + 75) i) = vals i) ∧
        ∀ l < 32, sSibAt σ'' b l = sibs l) := by
  have b1 := sCw_snd_ge b
  have b2 := sLeafK_ge hA
  have hout : (sLeafK b).2.2 + 1 ≤ (sLeafK b).2.1 :=
    kMsg_out sLxPad ((sLeafCells b).map KC.cell) 1056 false ((sCw b).2.1 + 2)
  obtain ⟨hwe, -, hwc⟩ := hW C rd (.n (sLeafK b).2.2) (sLeafK b).2.1 L hm hL
    ⟨_, by omega, rfl⟩ (by omega)
  unfold sCore xPath
  rw [show ∀ (A B C' D P : List Stmt), A ++ (B ++ (C' ++ (D ++ P))) = (A ++ (B ++ (C' ++ D))) ++ P from
    fun _ _ _ _ _ => by simp]
  refine Completes.append (m := (sLeafK b).2.1) (by omega) hwe (sLeafPart_nb hA)
    (sLeaf_complete (C := C) (rd := rd) hA hm σ hpad hpow hN hs vals)
    (fun σ4 he4 hk4 => ?_)
  have hag4 : AgreeBelow (sA b) σ σ4 := fun k hk => he4.agree k hk
  have t : ∀ k < (val% «main_loop2» "rho"), σ4 (.n k) = σ (.n k) := fun k hk => hag4.apply ⟨k, by omega, rfl⟩
  have hc := hwc σ4 (hpad.congr (b := sA b) (by simp [sLxPad]; omega) hag4)
    (fun v hv => by rw [show sHis v = V.n ((val% «main_loop2» "his[0]") + v) from rfl, t _ (by omega)]; exact hhis v hv)
    (fun w hw => by rw [show sWin w = V.n ((val% «main_loop2» "windows[0]") + w) from rfl, t _ (by omega)]; exact hwin w hw)
    (fun s hs => by rw [show sPower s = V.n ((val% «main_loop2» "powers[0]") + s) from rfl, t _ (by omega)]; exact hpow s hs) sibs
  refine (hc.keep (Q := fun σ => (∀ w < 4, σ (sWin w) = ofK (addressOfIndex (lxWin L w))) ∧
      ∀ σ'', AgreeBelow (sLeafK b).2.1 σ σ'' →
      (∀ q < 16, σ'' (.n (sA b + 6 + q)) = ofK (addressOfIndex (lxK N q))) ∧
      ∀ i < 64, σ'' (sStart (sW b) σ'' (sA b + 6) (sA b + 6 + 75) i) = vals i)
    (Q' := fun σ => (∀ w < 4, σ (sWin w) = ofK (addressOfIndex (lxWin L w))) ∧
      ∀ σ'', AgreeBelow (sLeafK b).2.1 σ σ'' →
      (∀ q < 16, σ'' (.n (sA b + 6 + q)) = ofK (addressOfIndex (lxK N q))) ∧
      ∀ i < 64, σ'' (sStart (sW b) σ'' (sA b + 6) (sA b + 6 + 75) i) = vals i)
    ⟨fun w hw => by rw [show sWin w = V.n ((val% «main_loop2» "windows[0]") + w) from rfl, t _ (by omega)]; exact hwin w hw, hk4⟩
    (fun σ' he' ⟨hq1, hq2⟩ => ⟨fun w hw => by
        rw [show sWin w = V.n ((val% «main_loop2» "windows[0]") + w) from rfl, he'.apply (Or.inl (by omega))]; exact hq1 w hw,
      fun σ'' hag => hq2 σ'' (fun k hk => (he'.agree k hk).trans (hag k hk))⟩)).mono le_rfl le_rfl
    (fun σ5 ⟨hs5, hw5, hq5⟩ σ'' hag => ⟨(hq5 σ'' (hag.mono hwe)).1, (hq5 σ'' (hag.mono hwe)).2,
      fun l hl => ?_⟩)
  have hkw : sKw σ'' (l / 8) = lxWin L (l / 8) := by
    unfold sKw
    rw [show sWin (l / 8) = V.n ((val% «main_loop2» "windows[0]") + l / 8) from rfl, hag.apply ⟨(val% «main_loop2» "windows[0]") + l / 8, by omega, rfl⟩]
    exact logG_eq (lxWin_lt L _) (by norm_num) (hw5 _ (by omega))
  have := hs5 σ'' hag (l / 8) (by omega) (l % 8) (Nat.mod_lt _ (by norm_num))
  rw [show 8 * (l / 8) + l % 8 = l by omega] at this
  unfold sSibAt
  rw [hkw]
  exact this

end
end LeanVM.Guest.B1.Sig
