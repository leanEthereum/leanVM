/-
  LeanVM.Guest.B1.Sig.SphForsHonest

  `verify_sig_lean_sphincs`'s FORS part holds on the honest valuation: each tree's windows and
  leaf, then `T_k` over the roots.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonest

/-!
# FORS, complete

On the honest valuation `X.val` of a run (`SpIn`), on a memory of at least `256` words:

* `forsLeaf_honest`: a FORS leaf's commands hold when the secret's cells, its placed window and the
  leaf's cells hold the honest words (`F` of the secret at the leaf's address);
* `forsTree_honest`: FORS tree `c`'s three windows hold (`sph_path_honest`), its node hashes at the
  statement's address cells (`fH`, `pathH_fors`);
* `forsPk_honest`: `T_k` over the roots' windows holds, its states the absorbed blocks'.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.Verifier

@[expose] public section

/-- An 18-byte value's two cells hold it. -/
theorem valueOf_vcell (v : BitVec 144) : valueOf (vcell v 0) (vcell v 1) = v := by
  show valueOf (valueCellsOf v).1 (valueCellsOf v).2 = v
  apply BitVec.eq_of_toNat_eq
  simp only [toNat_valueOf, valueCellsOf, cellNat_cellOf128, BitVec.extractLsb'_toNat,
    BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  have hv := v.isLt
  norm_num at hv ⊢
  omega

/-- `spPathV` reads its hash at the heights below its own. -/
theorem spPathV_congr {H H' : ℕ → ℕ → ℕ → ℕ} {L : ℕ} {S : ℕ → ℕ} {V0 : ℕ} :
    ∀ n, (∀ z < n, ∀ A B, H z A B = H' z A B) → spPathV H L S V0 n = spPathV H' L S V0 n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [spPathV, spPathV_congr n fun z hz => h z (by omega), h n (by omega)]

variable {rd : Reader} {ρ : SphName → E}

/-- **A FORS leaf, honest**: the secret `s` hinted in its cells and placed at byte `2`, the leaf's
cells the window `1 + k mod 2` of `F` of it. -/
theorem forsLeaf_honest {c k s : ℕ} (hs : s < 2 ^ 144)
    (hsec : valueOf (ρ (.fsec c k 0)) (ρ (.fsec c k 1)) = BitVec.ofNat 144 s)
    (hsw : ∀ j < 2, ρ (.fsecw c k j) = wcell 1 s j)
    (hleaf : ∀ j < 2, ρ (.fpath c 0 j) = wcell ((1 + k % 2) % 8)
      (leafHV (ρ .seedLo) (c1b.eval ρ) ((forsC2 0).eval ρ) ((forsIdx c 0).eval ρ) s) j) :
    Cmd.SatList rd ρ (forsLeaf c k) := by
  have hsv : (valueOf (ρ (.fsec c k 0)) (ρ (.fsec c k 1))).toNat = s := by
    rw [hsec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
  unfold forsLeaf
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true]
  refine ⟨sat_placeS_iff.mpr ?_, ?_⟩
  · simp only [Tm.eval, vT, hsv, hsw 0 (by norm_num), hsw 1 (by norm_num)]
  · have e : ([vT .seedLo, c1b, forsC2 0, .add (forsIdx c 0) (vT (.fsecw c k 0)),
        .add (vT (.fsecw c k 1)) (cT (2 ^ 32)), .const 0, .const 0, .const 0] ++ capT).map (Tm.eval ρ) =
        [ρ .seedLo, c1b.eval ρ, (forsC2 0).eval ρ, (forsIdx c 0).eval ρ + wcell 1 s 0] ++
          [wcell 1 s 1 + byteCell (16 * 4 + 4) 1] ++ List.replicate (7 - 4) 0 ++
          [byteCell 135 0x80, 0, 0, 0, 0] := by
      have hb1 : byteCell (16 * 4 + 4) 1 = lit (2 ^ 32) := by simp [byteCell, lit]
      have hb2 : byteCell 135 0x80 = lit (2 ^ 63) := by simp [byteCell, lit]
      rw [hb1, hb2]
      simp [capT, Tm.eval, vT, cT, hsw 0 (by norm_num), hsw 1 (by norm_num)]
    rw [Cmd.Sat, e]
    refine (keccakWordsM_short [ρ .seedLo, c1b.eval ρ, (forsC2 0).eval ρ,
      (forsIdx c 0).eval ρ + wcell 1 s 0] (wcell 1 s 1) 4 (spWin (1 + k % 2))
      (by simp) (by norm_num) (lt_of_lt_of_le (wcell_lt hs (by norm_num)) (by norm_num))).mpr ?_
    simp only [List.map_cons, List.map_nil, vT, Tm.eval, hleaf 0 (by norm_num),
      hleaf 1 (by norm_num), spWin]
    rfl

namespace SpIn

variable (X : SpIn)

theorem ftree_val {c : ℕ} (hc : c < 28) : (ftree c).val = c := Nat.mod_eq_of_lt hc

theorem fL_lt (c : ℕ) : X.fL c < 2 ^ 10 := spLeafF_lt (ftree c)

theorem fsibN_lt (c z : ℕ) : X.fsibN c z < 2 ^ 144 := by
  unfold fsibN
  split
  · exact BitVec.isLt _
  · positivity

theorem fsecN_lt (c : ℕ) : X.fsecN c < 2 ^ 144 := BitVec.isLt _

/-- **FORS tree `c`'s node hash at the names' words** is `fH`, the statement's address cells. -/
theorem pathH_fors {c : ℕ} (hc : c < 28) {z : ℕ} (hz : z < 10) (A B : ℕ) :
    pathH X.val (forsPath c) z A B = X.fH c z A B := by
  have hb := X.val_bits
  have h1 := sp_c1b hb (seed := X.seed) X.val_seedTail
  have h2 := sp_forsC2 hb (N := X.N) (h' := z + 1) (by omega)
  have h3 := sp_forsIdx hb (ftree c) (z := z + 1) (by omega)
  rw [ftree_val hc] at h3
  simp only [pathH, forsPath, fH, X.val_seedLo, h1, h2, h3, tree, leaf, fL]
  rfl

/-- **FORS tree `c`'s leaf value at the names' words** is `fV0`. -/
theorem leafH_fors {c : ℕ} (hc : c < 28) :
    leafHV (X.val .seedLo) (c1b.eval X.val) ((forsC2 0).eval X.val) ((forsIdx c 0).eval X.val)
      (X.fsecN c) = X.fV0 c := by
  have hb := X.val_bits
  have h1 := sp_c1b hb (seed := X.seed) X.val_seedTail
  have h2 := sp_forsC2 hb (N := X.N) (h' := 0) (by omega)
  have h3 := sp_forsIdx hb (ftree c) (z := 0) (by omega)
  rw [ftree_val hc] at h3
  rw [X.val_seedLo, h1, h2, h3]
  rfl

/-- **FORS tree `c` holds** on the honest valuation. -/
theorem forsTree_honest (hm : MemOK X.rd 256) {c : ℕ} (hc : c < 28) :
    Cmd.SatList X.rd X.val (forsTree c) := by
  have hb := X.val_bits
  have hpv : ∀ z ≤ 10, spPathV (pathH X.val (forsPath c)) (X.fL c) (X.fsibN c) (X.fV0 c) z =
      X.fnode c z := fun z hz => spPathV_congr z fun z' hz' A B => X.pathH_fors hc (by omega) A B
  have hsp : ∀ w < 3, (spelledT vals (10 * c) c 10 w).eval X.val = lit (pathK 10 (X.fL c) w) := by
    intro w hw
    have := sp_spelled_fors hb (ftree c) hw
    rw [ftree_val hc] at this
    exact this
  have hrc : ∀ w < 3, X.val (.fwinRc c w 0) =
        ofK (addressOfIndex (2 ^ winBits 10 w - 1 - pathK 10 (X.fL c) w)) ∧
      X.val (.fwinRc c w 1) = spMemW X.rd (pathK 10 (X.fL c) w) ∧
      X.val (.fwinRc c w 2) = spMemW X.rd (2 ^ winBits 10 w - 1 - pathK 10 (X.fL c) w) :=
    fun w _ => ⟨rfl, rfl, rfl⟩
  have hk : pathK 10 (X.fL c) 0 % 2 = X.fL c % 2 := by
    have := bit_window (X.fL c) 0 (winBits 10 0) 0 (by decide)
    simpa [pathK] using this
  have h2 := Nat.mod_lt (X.fL c) (show 2 > 0 by norm_num)
  have hf0 : X.fnode c 0 = X.fV0 c := rfl
  have hn0 : ∀ j, X.val (.fpath c 0 j) = wcell (1 + X.fL c % 2) (X.fV0 c) j := fun j => by
    show wcell (1 + X.fL c / 2 ^ 0 % 2) (X.fnode c 0) j = _
    rw [pow_zero, Nat.div_one, hf0]
  have hlead : ∀ w < 3, Cmd.SatList X.rd X.val
      ((fun w k => if w = 0 then forsLeaf c k else []) w (pathK 10 (X.fL c) w)) := by
    intro w hw
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · refine forsLeaf_honest (X.fsecN_lt c) ?_ (fun j _ => rfl) fun j _ => ?_
      · exact (valueOf_vcell (X.sig.forsOpening (ftree c)).secret).trans
          (ofNat_toNat_digest _).symm
      rw [X.leafH_fors hc, hk, hn0, Nat.mod_eq_of_lt (show 1 + X.fL c % 2 < 8 by omega)]
    · show Cmd.SatList X.rd X.val (if w = 0 then forsLeaf c _ else [])
      split
      · omega
      · trivial
  have hnv : ∀ z, 1 ≤ z → z < (forsPath c).height → ∀ j < 2,
      X.val ((forsPath c).nodeN z j) = wcell (1 + X.fL c / 2 ^ z % 2)
        (spPathV (pathH X.val (forsPath c)) (X.fL c) (X.fsibN c) (X.fV0 c) z) j := by
    intro z _ hz j _
    rw [hpv z (by simp only [forsPath] at hz; omega)]
    rfl
  have hroot : ∀ j < 2, X.val ((forsPath c).rootN j) = wcell (forsPath c).rootW
      (spPathV (pathH X.val (forsPath c)) (X.fL c) (X.fsibN c) (X.fV0 c) (forsPath c).height) j := by
    intro j _
    rw [show (forsPath c).height = 10 from rfl, hpv 10 le_rfl]
    rfl
  have h0 : ∀ j, ((forsPath c).node 0 j).eval X.val = wcell (1 + X.fL c % 2) (X.fV0 c) j :=
    fun j => hn0 j
  have hw := sph_path_honest hm (forsPath c) (.inr rfl) (L := X.fL c) (V0 := X.fV0 c)
    (S := X.fsibN c) (hashV_lt _ _) (X.fsibN_lt c) (Nat.mod_lt _ (by norm_num))
    (win := fun w => .fwin c w) (rc := fun w => .fwinRc c w)
    (spelled := fun w => spelledT vals (10 * c) c 10 w)
    (lead := fun w k => if w = 0 then forsLeaf c k else []) hsp (fun _ _ => rfl) hrc hlead
    (h0 0) (h0 1) (fun z _ => valueOf_vcell _) (fun z _ j _ => rfl) (fun _ _ _ => rfl) hnv hroot
  unfold forsTree
  rw [Cmd.satList_unroll]
  exact fun w _ hw3 => hw w hw3

/-- The roots' cells at the names' words are `rootsCells`. -/
theorem rootsMsg_eval : rootsMsg.map (Tm.eval X.val) = X.rootsCells := by
  have hb := X.val_bits
  simp only [rootsMsg, List.map_cons, List.map_map]
  rw [show (vT SphName.seedLo).eval X.val = X.val .seedLo from rfl, X.val_seedLo,
    sp_c1b hb (seed := X.seed) X.val_seedTail, sp_rootsAdr hb]
  unfold rootsCells tree leaf
  congr 3

/-- **`T_k` over the roots holds** on the honest valuation. -/
theorem forsPk_honest : Cmd.SatList X.rd X.val forsPkCmds := by
  have hR : ∀ i, X.froot i < 2 ^ 144 := fun i => spPathV_lt (fun _ _ _ => hashV_lt _ _) (hashV_lt _ _) _
  have hsplit : (List.range 32).map (valueCellE (fun i j => wcell ((1 + i) % 8) (X.froot i) j) 28) =
      (List.range 31).map (valueCellE (fun i j => wcell ((1 + i) % 8) (X.froot i) j) 28) ++
        [wcell 4 (X.froot 27) 1] := by
    rw [List.range_succ, List.map_append]
    simp [valueCellE]
  have hz : ∀ j, 554 ≤ j → (cellsBytes (rootsMsg.map (Tm.eval X.val))).getD j 0 = 0 := by
    intro j hj
    rw [X.rootsMsg_eval, rootsCells, hsplit, ← List.cons_append, ← List.cons_append,
      ← List.cons_append]
    refine getD_cellsBytes_last _ (m := 10) ?_ j (by simp; omega)
    exact lt_of_lt_of_le (wcell_lt (hR 27) (by norm_num)) (by norm_num)
  refine (satList_spongeW_hash (fun blk c => vT (.fst blk c)) rootsMsg 554 (spWin 1)
    [vT (.fpk 0), vT (.fpk 1)] rfl (by simp [rootsMsg]) hz).mpr ⟨fun b _ _ c => ?_, ?_⟩
  · simp only [Tm.eval, vT, val, c.isLt, ↓reduceDIte, X.rootsMsg_eval]
  · simp only [List.map_cons, List.map_nil, Tm.eval, vT, val, X.rootsMsg_eval, fpkN, spWin]

end SpIn

end
end LeanVM.Guest.B1.Sig
