/-
  LeanVM.Guest.B1.Sig.SphLayerHonest

  `verify_sig_lean_sphincs`'s layers hold on the honest valuation: each counter's bytes, the
  encoding hash, the `sp_wots` call's meaning, the side and the path.
-/

module

public import LeanVM.Guest.B1.Sig.SphForsHonest
public import LeanVM.Guest.B1.Sig.SphLayers
public import LeanVM.Guest.B1.Sig.SphByte
import LeanVM.Guest.Value.Bits

/-!
# The layers, complete

On the honest valuation `X.val` of a run, on a memory of at least `256` words holding the byte
table at `X.bb`:

* `byteRead_honest`: a byte read holds at a mark `g^e`, `e < 256`, with its range check's words;
* `counterT_honest`: the counter's term is the word of `ctrRev`, its bytes back to front;
* `layerPre_honest`: layer `l`'s counter bytes and encoding hash hold;
* `layerOk_honest`: the words layer `l` passes `sp_wots` and gets back are `SpWotsOk` at the arms of
  its encoding (`encArm`) and the signature's chain values, when the encoding's digits sum to `142`;
* `layerPost_honest`: the side's bit and the path's windows hold (`sph_path_honest`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-- **A byte read, honest**: the mark `g^e`, `e < 256`, its range check's complement and memory
words, the byte table's word of `e`. -/
theorem byteRead_honest (hm : MemOK rd 256) (hbb : ByteBits rd (ρ .byteBits)) {mark byte : SphName}
    {rc : ℕ → SphName} {e : ℕ} (he : e < 256) (hmk : ρ mark = ofK (addressOfIndex e))
    (h0 : ρ (rc 0) = ofK (addressOfIndex (255 - e))) (h1 : ρ (rc 1) = spMemW rd e)
    (h2 : ρ (rc 2) = spMemW rd (255 - e)) (hbyte : ρ byte = word e 0) :
    Cmd.SatList rd ρ (byteRead mark rc byte) := by
  unfold byteRead
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true]
  refine ⟨sat_range_mem hm (B := 256) le_rfl he (by simp [Tm.eval, vT, hmk])
    (by simp [Tm.eval, vT, h0]) (by simp [Tm.eval, vT, h1]) (by simp [Tm.eval, vT, h2])
    (by simp [Tm.eval, word_g255]), ?_⟩
  show LoadHolds rd (ρ .byteBits * ρ mark) 0 (ρ byte)
  rw [hmk, hbyte, ← Value.gen_pow_eq_ofK, B1.loadHolds_mul_gen_pow, Nat.add_zero]
  exact hbb e he

private theorem step256 {a v : ℕ} (ha : a < 256) (hv : v < 2 ^ 56) :
    eOfNat a + eOfNat v * lit 256 = eOfNat (a + 256 * v) := by
  rw [eOfNat_mul_lit256 hv, add_comm, eOfNat_add_of_lt (s := 8) ha]
  congr 1
  ring

namespace SpIn

variable (X : SpIn)

theorem ctrB_lt (l t : ℕ) : X.ctrB l t < 256 := Nat.mod_lt _ (by norm_num)

theorem ctrRev_lt (l : ℕ) : X.ctrRev l < 2 ^ 32 := by
  have := X.ctrB_lt l 0
  have := X.ctrB_lt l 1
  have := X.ctrB_lt l 2
  have := X.ctrB_lt l 3
  unfold ctrRev
  omega

/-- The counter's term is the word of its bytes back to front. -/
theorem counterT_honest (l : ℕ) : (counterT l).eval X.val = eOfNat (X.ctrRev l) := by
  have h0 := X.ctrB_lt l 0
  have h1 := X.ctrB_lt l 1
  have h2 := X.ctrB_lt l 2
  have h3 := X.ctrB_lt l 3
  simp only [counterT, Tm.eval, vT, cT, val, word_eq_eOfNat']
  rw [step256 h2 (by omega), step256 h1 (by omega), step256 h0 (by omega)]
  rfl

/-- **Layer `l`'s counter bytes and encoding hash hold.** -/
theorem layerPre_honest (hm : MemOK X.rd 256) (hbb : ByteBits X.rd X.bb) {l : ℕ} (hl : l < 3) :
    Cmd.SatList X.rd X.val (layerPre l) := by
  have hb := X.val_bits
  have hlay : (lay l).val = l := Nat.mod_eq_of_lt hl
  simp only [layerPre, appR_eq, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨fun t _ ht => byteRead_honest hm hbb (X.ctrB_lt l (3 - t)) rfl rfl rfl rfl rfl, ?_⟩
  -- the value signed
  have hsig : ∀ j < 2, (layerSigned l j).eval X.val = wcell 1 (X.signed l) j := by
    intro j _
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
  have hM : X.signed l < 2 ^ 144 := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl
    · exact hashV_lt _ _
    · exact spPathV_lt (fun _ _ _ => hashV_lt _ _) (hashV_lt _ _) _
    · exact spPathV_lt (fun _ _ _ => hashV_lt _ _) (hashV_lt _ _) _
  have hc1 := sp_layerC1 hb X.val_seedTail (lay l)
  have hc2 := sp_encAdr hb (lay l)
  rw [hlay] at hc1 hc2
  have e4 : (Tm.add (layerSigned l 1) (.mul (counterT l) (cT (2 ^ 32)))).eval X.val =
      wcell 1 (X.signed l) 1 + eOfNat128 (X.ctrRev l * 2 ^ 32) := by
    have hr := X.ctrRev_lt l
    show (layerSigned l 1).eval X.val + (counterT l).eval X.val * lit (2 ^ 32) = _
    rw [hsig 1 (by norm_num), X.counterT_honest, show lit (2 ^ 32) = eOfNat (2 ^ 32) by
      simp [lit, word_eq_eOfNat'], mul_comm, eOfNat_two_pow_mul (by omega),
      ← eOfNat128_of_lt (by omega), mul_comm]
  have hmsg : (encMsg l).map (Tm.eval X.val) = X.encCells l (X.signed l) := by
    simp only [encMsg, List.map_cons, List.map_nil]
    rw [show (vT SphName.seedLo).eval X.val = spSeedLo X.seed from rfl, hc1, hc2,
      hsig 0 (by norm_num), e4]
    rfl
  have hx : cellNat (wcell 1 (X.signed l) 1 + eOfNat128 (X.ctrRev l * 2 ^ 32)) < 256 ^ 8 := by
    rw [wcell, cellNat_add_eOfNat128]
    have hr := X.ctrRev_lt l
    have ha : X.signed l * 2 ^ (16 * 1) / 2 ^ (128 * 1) < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; norm_num; omega
    have hb' : X.ctrRev l * 2 ^ 32 < 2 ^ 64 := by omega
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by
      have := Nat.xor_lt_two_pow ha hb'; norm_num at this ⊢; exact this)
  have hz : ∀ j, 72 ≤ j → (cellsBytes ((encMsg l).map (Tm.eval X.val))).getD j 0 = 0 := by
    intro j hj
    rw [hmsg, show X.encCells l (X.signed l) = [spSeedLo X.seed, spC1 X.seed l (X.tree l),
      spC2 (X.tree l) 7 (X.leaf l) 0, wcell 1 (X.signed l) 0] ++
        [wcell 1 (X.signed l) 1 + eOfNat128 (X.ctrRev l * 2 ^ 32)] ++ List.replicate 3 0 from rfl]
    exact getD_cellsBytes_zeros _ hx j (by simp; omega)
  refine (satList_spongeW_hash (fun _ _ => (.const 0 : T)) (encMsg l) 72 (spWin 2)
    [vT (.enc l 0), vT (.enc l 1)] rfl (by simp [encMsg]) hz).mpr ⟨fun b h0 h1 => ?_, ?_⟩
  · exact absurd h1 (by simp only [LeanVM.Protocol.KeccakHash.rate]; omega)
  · simp only [hmsg, List.map_cons, List.map_nil, Tm.eval, vT, val, encN, spWin]

/-- The node hash of layer `l`'s path at the names' words is `lH`. -/
theorem pathH_layer {l : ℕ} (hl : l < 3) {z : ℕ} (hz : z < layerHeightN l) (A B : ℕ) :
    pathH X.val (layerPath l) z A B = X.lH l z A B := by
  have hb := X.val_bits
  have hlay : (lay l).val = l := Nat.mod_eq_of_lt hl
  have h1 := sp_layerC1 hb X.val_seedTail (lay l)
  have h2 := sp_layerC2s hb (lay l) (z := z + 1) (by omega) (by rw [hlay]; omega)
  have h3 := sp_layerIdx hb (lay l) (z := z + 1) (by rw [hlay]; omega)
  rw [hlay] at h1 h2 h3
  simp only [pathH, layerPath, lH, X.val_seedLo, h1, h2, h3, c1E, tree, leaf]

theorem lsibN_lt (l z : ℕ) : X.lsibN l z < 2 ^ 144 := BitVec.isLt _

theorem leafN_lt (l M : ℕ) : X.leafN l M < 2 ^ 144 := hashV_lt _ _

theorem layerHeightN_cases' (l : ℕ) : layerHeightN l = 8 ∨ layerHeightN l = 10 := by
  unfold layerHeightN; split <;> simp

/-- **Layer `l`'s side and path hold.** -/
theorem layerPost_honest (hm : MemOK X.rd 256) {l : ℕ} (hl : l < 3) :
    Cmd.SatList X.rd X.val (layerPost l) := by
  have hb := X.val_bits
  have hlay : (lay l).val = l := Nat.mod_eq_of_lt hl
  have hpv : ∀ z ≤ layerHeightN l, spPathV (pathH X.val (layerPath l)) (X.leaf l) (X.lsibN l)
      (X.leafN l (X.signed l)) z = X.lnode l (X.signed l) z := fun z hz =>
    spPathV_congr z fun z' hz' A B => X.pathH_layer hl (by omega) A B
  have hsp : ∀ w < 3, (spelledT lval (layerOff l) 0 (layerHeightN l) w).eval X.val =
      lit (pathK (layerPath l).height (X.leaf l) w) := by
    intro w hw
    have := sp_spelled_layer hb (lay l) hw
    rw [hlay] at this
    exact this
  have hrc : ∀ w < 3, X.val (.lwinRc l w 0) = ofK (addressOfIndex
        (2 ^ winBits (layerPath l).height w - 1 - pathK (layerPath l).height (X.leaf l) w)) ∧
      X.val (.lwinRc l w 1) = spMemW X.rd (pathK (layerPath l).height (X.leaf l) w) ∧
      X.val (.lwinRc l w 2) = spMemW X.rd (2 ^ winBits (layerPath l).height w - 1 -
        pathK (layerPath l).height (X.leaf l) w) :=
    fun w _ => ⟨rfl, rfl, rfl⟩
  have hnv : ∀ z, 1 ≤ z → z < (layerPath l).height → ∀ j < 2,
      X.val ((layerPath l).nodeN z j) = wcell (1 + X.leaf l / 2 ^ z % 2)
        (spPathV (pathH X.val (layerPath l)) (X.leaf l) (X.lsibN l) (X.leafN l (X.signed l)) z) j := by
    intro z _ hz j _
    rw [hpv z (by simp only [layerPath] at hz; omega)]
    rfl
  have hroot : ∀ j < 2, X.val ((layerPath l).rootN j) = wcell (layerPath l).rootW
      (spPathV (pathH X.val (layerPath l)) (X.leaf l) (X.lsibN l) (X.leafN l (X.signed l))
        (layerPath l).height) j := by
    intro j _
    rw [show (layerPath l).height = layerHeightN l from rfl, hpv _ le_rfl]
    rfl
  have h0 : ∀ j, ((layerPath l).node 0 j).eval X.val =
      wcell (1 + X.leaf l % 2) (X.leafN l (X.signed l)) j := fun j => rfl
  have hw := sph_path_honest hm (layerPath l) (layerHeightN_cases' l) (L := X.leaf l)
    (V0 := X.leafN l (X.signed l)) (S := X.lsibN l) (X.leafN_lt _ _) (X.lsibN_lt l)
    (by simp only [layerPath]; split <;> norm_num)
    (win := fun w => .lwin l w) (rc := fun w => .lwinRc l w)
    (spelled := fun w => spelledT lval (layerOff l) 0 (layerHeightN l) w)
    (lead := fun _ _ => []) hsp (fun _ _ => rfl) hrc (fun _ _ => trivial)
    (h0 0) (h0 1) (fun z _ => valueOf_vcell _) (fun z _ j _ => rfl)
    (fun z j hz => by simp only [layerPath, show z ≠ 0 by omega, ↓reduceIte]) hnv hroot
  unfold layerPost
  rw [Cmd.satList_cons, Cmd.satList_unroll]
  refine ⟨?_, fun w _ hw3 => hw w hw3⟩
  have := sp_sideT hb (lay l)
  rw [hlay] at this
  show (sideT l).eval X.val = X.val (.lbit l)
  rw [this]
  rfl

end SpIn

end
end LeanVM.Guest.B1.Sig
