/-
  LeanVM.Guest.B1.Sig.SphFors

  `verify_sig_lean_sphincs`'s FORS part is sound: each tree's opening climbed to its root, then
  `T_k` over the roots, the statement's `forsRecover`.
-/

module

public import LeanVM.Guest.B1.Sig.SphPath
public import LeanVM.Guest.B1.Sig.SphHashes
public import LeanVM.Guest.B1.Sig.SphincsTerms
public import LeanVM.Guest.B1.Sig.SpOts

/-!
# FORS, on the names

On the names' words `ρ` of a digest number `N` (`SpBits`) and the key's `PK.seed`:

* `sat_forsLeaf`: arm `k` of a tree's first window hashes its hinted secret into the leaf;
* `sph_fors_tree`: tree `c`'s root cells hold the window `(1 + c) mod 8` of the root the statement's
  `forsTreeRecover` reaches from the opening `sphForsOpening` reads (`sph_path`);
* `sph_fors_pk`: `T_k` over the roots' windows is the statement's `forsPublicKey`;
* `sph_fors`: the FORS key's cells hold the window at byte `2` of `forsRecover`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak

@[expose] public section

/-- **A leaf's hash `F`** of the value `v`, at the address cells and the index cell. -/
def leafHV (s0 c1 c2 ix : E) (v : ℕ) : ℕ := hashV [s0, c1, c2, ix + wcell 1 v 0, wcell 1 v 1] 68

/-- Tree `c`'s secret hinted in arm `k`, as a number. -/
def secV (ρ : SphName → E) (c k : ℕ) : ℕ := (valueOf (ρ (.fsec c k 0)) (ρ (.fsec c k 1))).toNat

variable {rd : Reader} {ρ : SphName → E}

/-- **A FORS leaf**: arm `k`'s secret placed, then `F` of it into the leaf's cells, at the window of
`k`'s low bit. -/
theorem sat_forsLeaf {c k : ℕ} (h : Cmd.SatList rd ρ (forsLeaf c k)) :
    ρ (.fpath c 0 0) = wcell ((1 + k % 2) % 8)
        (leafHV (ρ .seedLo) (c1b.eval ρ) ((forsC2 0).eval ρ) ((forsIdx c 0).eval ρ) (secV ρ c k)) 0 ∧
      ρ (.fpath c 0 1) = wcell ((1 + k % 2) % 8)
        (leafHV (ρ .seedLo) (c1b.eval ρ) ((forsC2 0).eval ρ) ((forsIdx c 0).eval ρ) (secV ρ c k)) 1 := by
  unfold forsLeaf at h
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true] at h
  obtain ⟨hp, hk⟩ := h
  have hp' := sat_placeS_iff.mp hp
  simp only [List.cons.injEq, and_true, vT, Tm.eval] at hp'
  have hv : secV ρ c k < 2 ^ 144 := BitVec.isLt _
  have e : ([vT .seedLo, c1b, forsC2 0, .add (forsIdx c 0) (vT (.fsecw c k 0)),
      .add (vT (.fsecw c k 1)) (cT (2 ^ 32)), .const 0, .const 0, .const 0] ++ capT).map (Tm.eval ρ) =
      [ρ .seedLo, c1b.eval ρ, (forsC2 0).eval ρ, (forsIdx c 0).eval ρ + wcell 1 (secV ρ c k) 0] ++
        [wcell 1 (secV ρ c k) 1 + byteCell (16 * 4 + 4) 1] ++ List.replicate (7 - 4) 0 ++
        [byteCell 135 0x80, 0, 0, 0, 0] := by
    have hb1 : byteCell (16 * 4 + 4) 1 = lit (2 ^ 32) := by simp [byteCell, lit]
    have hb2 : byteCell 135 0x80 = lit (2 ^ 63) := by simp [byteCell, lit]
    rw [hb1, hb2]
    simp [capT, Tm.eval, vT, cT, hp'.1, hp'.2, secV]
  rw [Cmd.Sat, e] at hk
  have hk' := (keccakWordsM_short [ρ .seedLo, c1b.eval ρ, (forsC2 0).eval ρ,
    (forsIdx c 0).eval ρ + wcell 1 (secV ρ c k) 0] (wcell 1 (secV ρ c k) 1) 4 (spWin (1 + k % 2))
    (by simp) (by norm_num) (lt_of_lt_of_le (wcell_lt hv (by norm_num)) (by norm_num))).mp hk
  simp only [List.map_cons, List.map_nil, vT, Tm.eval, List.cons.injEq, and_true] at hk'
  simpa [leafHV, spWin] using hk'

theorem forsTreeIndex_lt (c : Sphincs.ForsTreeIndex) {z L : ℕ} (hz : z ≤ 10) (hL : L < 2 ^ 10) :
    Sphincs.forsTreeIndex c z (L / 2 ^ z) < 2 ^ 16 := by
  unfold Sphincs.forsTreeIndex Sphincs.forsTreeHeight
  have hc : c.val ≤ 27 := by have := c.isLt; simp [Sphincs.forsTreeCount] at this; omega
  have hp : 2 ^ (10 - z) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : c.val * 2 ^ (10 - z) ≤ 27 * 2 ^ 10 := Nat.mul_le_mul hc hp
  have h2 : L / 2 ^ z ≤ L := Nat.div_le_self _ _
  omega

theorem pathK_lt {h L w : ℕ} (hh : h = 8 ∨ h = 10) (hw : w < 3) : pathK h L w < 16 :=
  lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
    (le_trans (Nat.pow_le_pow_right (by norm_num) (winBits_le hh hw)) (by norm_num))

/-- The arm a window's word is `g` to: its exponent. -/
theorem logG_pathK {x : E} {h L w : ℕ} (hh : h = 8 ∨ h = 10) (hw : w < 3) {bound : ℕ}
    (hb : 16 ≤ bound) (hb' : bound ≤ 2 ^ 64 - 1) (hx : x = ofK (addressOfIndex (pathK h L w))) :
    logG x bound = pathK h L w :=
  logG_eq (lt_of_lt_of_le (pathK_lt hh hw) hb) hb' hx

theorem forsTreeRecover_eq (seed : BitVec 144) (idx : Sphincs.Index) (c : Sphincs.ForsTreeIndex)
    (leaf : Sphincs.ForsLeafIndex) (op : Sphincs.ForsTreeOpening) :
    Sphincs.Verification.forsTreeRecover (m := Id) keccakF1600 seed idx c leaf op =
      Sphincs.foldPath (m := Id)
        (fun level node => Sphincs.Verification.tweakableHash (m := Id) keccakF1600 seed
          (.forsNode idx c (level + 1) node))
        leaf.val (fun level => if h : level < Sphincs.forsTreeHeight then op.path ⟨level, h⟩ else 0)
        Sphincs.forsTreeHeight (Sphincs.Verification.forsLeafHash (m := Id) keccakF1600 seed idx c leaf
          op.secret) := rfl

/-- **FORS tree `c`**: its root's cells hold the window `(1 + c) mod 8` of the root the statement
reaches from the opening the signature reads, at the digest's leaf. -/
theorem sph_fors_tree {N : ℕ} (hb : SpBits ρ N) (seed : BitVec 144) (hseed : ρ .seedLo = spSeedLo seed)
    (htail : ρ .seedTail = eOfNat128 (seed.toNat / 2 ^ 128)) (c : Sphincs.ForsTreeIndex)
    (h : Cmd.SatList rd ρ (forsTree c.val)) :
    ρ (.root c.val 0) = wcell ((1 + c.val) % 8) (Sphincs.Verification.forsTreeRecover (m := Id)
        keccakF1600 seed (spIdx N) c (Sphincs.digestForsLeaves (spDigestOf N) c)
        (sphForsOpening ρ c.val)).toNat 0 ∧
      ρ (.root c.val 1) = wcell ((1 + c.val) % 8) (Sphincs.Verification.forsTreeRecover (m := Id)
        keccakF1600 seed (spIdx N) c (Sphincs.digestForsLeaves (spDigestOf N) c)
        (sphForsOpening ρ c.val)).toNat 1 := by
  have hL : spLeafF N c < 2 ^ 10 := spLeafF_lt (N := N) c
  have hwin : ∀ w < 3, Cmd.SatList rd ρ (spWindow (forsPath c.val) (.fwin c.val w) (.fwinRc c.val w)
      (spelledT vals (10 * c.val) c.val 10 w) (fun k => if w = 0 then forsLeaf c.val k else []) w) := by
    unfold forsTree at h
    rw [Cmd.satList_unroll] at h
    exact fun w hw => h w (Nat.zero_le _) hw
  have hh : (forsPath c.val).height = 8 ∨ (forsPath c.val).height = 10 := .inr rfl
  have h10 : (10 : ℕ) = 8 ∨ (10 : ℕ) = 10 := .inr rfl
  set L := spLeafF N c with hLdef
  set k0 := pathK 10 L 0
  set V0 := leafHV (ρ .seedLo) (c1b.eval ρ) ((forsC2 0).eval ρ) ((forsIdx c.val 0).eval ρ) (secV ρ c.val k0)
  have hk0 : k0 % 2 = L % 2 := by
    have := bit_window L 0 (winBits 10 0) 0 (by decide)
    simpa [k0, pathK] using this
  obtain ⟨hwins, r0, r1⟩ := sph_path (forsPath c.val) hh (L := L) (V0 := V0) (hashV_lt _ _)
    (Nat.mod_lt _ (by norm_num)) (win := fun w => .fwin c.val w) (rc := fun w => .fwinRc c.val w)
    (spelled := fun w => spelledT vals (10 * c.val) c.val 10 w)
    (lead := fun w k => if w = 0 then forsLeaf c.val k else []) hwin
    (fun w hw => sp_spelled_fors hb c hw) (fun hl => by
      simp only [ite_true] at hl
      obtain ⟨g0, g1⟩ := sat_forsLeaf hl
      have g0' : ρ (.fpath c.val 0 0) = wcell ((1 + k0 % 2) % 8) V0 0 := g0
      have g1' : ρ (.fpath c.val 0 1) = wcell ((1 + k0 % 2) % 8) V0 1 := g1
      have e : (1 + k0 % 2) % 8 = 1 + L % 2 := by rw [hk0]; omega
      rw [e] at g0' g1'
      exact ⟨g0', g1'⟩) (fun _ _ _ => rfl)
  -- the leaf and the siblings, as the signature reads them
  have hlog : ∀ w < 3, logG (ρ (.fwin c.val w)) 16 = pathK 10 L w := fun w hw =>
    logG_pathK h10 hw (le_refl _) (by norm_num) (hwins w hw)
  have hsec : (sphForsOpening ρ c.val).secret = dgN (secV ρ c.val k0) := by
    rw [secV, dgN_valueOf]
    show valueOf (ρ (.fsec c.val (logG (ρ (.fwin c.val 0)) 16) 0))
      (ρ (.fsec c.val (logG (ρ (.fwin c.val 0)) 16) 1)) = _
    rw [hlog 0 (by norm_num)]
  have htree : spTree N 0 < 2 ^ 18 := by
    rw [spTree_val0]; have := spB_lt N 35; have := spB_lt N 36; have := spB_lt N 37; omega
  have hleaf0 : spLeafL N 0 < 2 ^ 16 :=
    lt_of_lt_of_le (spLeafL_lt (N := N) 0) (Nat.pow_le_pow_right (by norm_num) (by decide))
  have hix : (forsIdx c.val 0).eval ρ = eOfNat128 (ofLE (spAdrsHiBytes (Sphincs.forsTreeIndex c 0 L))) := by
    have := sp_forsIdx hb c (z := 0) (by norm_num)
    simpa using this
  have hv : V0 = leafHV (spSeedLo seed) (spC1 seed 0 (spTree N 0)) (spC2 (spTree N 0) 3 (spLeafL N 0) 0)
      (eOfNat128 (ofLE (spAdrsHiBytes (Sphincs.forsTreeIndex c 0 L)))) (secV ρ c.val k0) := by
    simp only [V0]
    rw [hseed, sp_c1b hb htail, sp_forsC2 hb (by norm_num), hix]
  have e := hashV_leaf seed .forsTree (layer := 0) (tree := spTree N 0) (keyPair := spLeafL N 0)
    (chainOrHeight := 0) (idx := Sphincs.forsTreeIndex c 0 L) (by norm_num) (by omega)
    hleaf0 (by norm_num) (by simpa using forsTreeIndex_lt c (z := 0) (by norm_num) hL)
    (v := secV ρ c.val k0) (BitVec.isLt _)
  have hw3 : Sphincs.AddressType.forsTree.word = 3 := rfl
  rw [hw3] at e
  have hfl : Sphincs.Verification.forsLeafHash (m := Id) keccakF1600 seed (spIdx N) c
      (Sphincs.digestForsLeaves (spDigestOf N) c) (dgN (secV ρ c.val k0)) =
      Sphincs.Verification.addressedHash (m := Id) keccakF1600 seed
        (Sphincs.makeAddress 0 (spTree N 0) .forsTree (spLeafL N 0) 0 (Sphincs.forsTreeIndex c 0 L))
        (leBytes (secV ρ c.val k0) 18) := by
    have hadr : Sphincs.hashDomainFields (.forsLeaf (spIdx N) c (Sphincs.digestForsLeaves (spDigestOf N) c)) =
        Sphincs.makeAddress 0 (spTree N 0) .forsTree (spLeafL N 0) 0 (Sphincs.forsTreeIndex c 0 L) := rfl
    show Sphincs.Verification.addressedHash (m := Id) keccakF1600 seed
      (Sphincs.hashDomainFields (.forsLeaf (spIdx N) c (Sphincs.digestForsLeaves (spDigestOf N) c)))
      (HashSig.littleEndianBytes 18 (dgN (secV ρ c.val k0))) = _
    rw [hadr]
    exact congrArg _ (bytesLE_dgN (BitVec.isLt _))
  have hnum : (Sphincs.Verification.forsLeafHash (m := Id) keccakF1600 seed (spIdx N) c
      (Sphincs.digestForsLeaves (spDigestOf N) c) (sphForsOpening ρ c.val).secret).toNat = V0 := by
    rw [hsec, hfl, hv, leafHV, e]
  have hV0 : (Sphincs.Verification.forsLeafHash (m := Id) keccakF1600 seed (spIdx N) c
      (Sphincs.digestForsLeaves (spDigestOf N) c) (sphForsOpening ρ c.val).secret) = dgN V0 := by
    rw [← hnum, dgN_toNat]
  -- the fold
  have hfold := foldPath_spPathV (n0 := 10) (V0 := V0) (H := pathH ρ (forsPath c.val)) (L := L)
    (S := fun z => sibV ρ (forsPath c.val) z (pathK 10 L (pathWin z)))
    (node := fun level node => Sphincs.Verification.tweakableHash (m := Id) keccakF1600 seed
      (.forsNode (spIdx N) c (level + 1) node))
    (sib := fun level => if h : level < Sphincs.forsTreeHeight then
      (sphForsOpening ρ c.val).path ⟨level, h⟩ else 0)
    (fun z hz => by
      have hz' : z < Sphincs.forsTreeHeight := hz
      simp only [hz', ↓reduceDIte]
      show valueOf _ _ = _
      rw [sibV, dgN_valueOf]
      have hpw : pathWin z < 3 := by unfold pathWin; omega
      show valueOf (ρ (.fsib c.val z (logG (ρ (.fwin c.val (pathWin z))) 16) 0))
        (ρ (.fsib c.val z (logG (ρ (.fwin c.val (pathWin z))) 16) 1)) = _
      rw [hlog _ hpw]
      rfl)
    (fun _ => BitVec.isLt _)
    (fun z hz A B hA hB => by
      have e := hashV_node seed .forsTree (layer := 0) (tree := spTree N 0) (keyPair := spLeafL N 0)
        (height := z + 1) (idx := Sphincs.forsTreeIndex c (z + 1) (L / 2 ^ (z + 1))) (by norm_num)
        (by omega) hleaf0 (by omega) (forsTreeIndex_lt c (by omega) hL) hA hB
      have hp : pathH ρ (forsPath c.val) z A B = nodeHV (spSeedLo seed) (spC1 seed 0 (spTree N 0))
          (spC2 (spTree N 0) 3 (spLeafL N 0) (z + 1))
          (eOfNat128 (ofLE (spAdrsHiBytes (Sphincs.forsTreeIndex c (z + 1) (L / 2 ^ (z + 1)))))) A B := by
        rw [← hseed, ← sp_c1b hb htail, ← sp_forsC2 hb (by omega), ← sp_forsIdx hb c (by omega)]
        rfl
      rw [hp, nodeHV]
      exact e)
    (fun _ _ _ => hashV_lt _ _) (hashV_lt _ _) 10 (le_refl _)
  have hrec : (Sphincs.Verification.forsTreeRecover (m := Id) keccakF1600 seed (spIdx N) c
      (Sphincs.digestForsLeaves (spDigestOf N) c) (sphForsOpening ρ c.val)).toNat =
      spPathV (pathH ρ (forsPath c.val)) L
        (fun z => sibV ρ (forsPath c.val) z (pathK 10 L (pathWin z))) V0 10 := by
    rw [forsTreeRecover_eq, hV0]
    exact hfold
  rw [hrec]
  exact ⟨r0, r1⟩

/-! ## The FORS key -/

theorem eval_valueCellS {R : ℕ → ℕ}
    (ht : ∀ i < 28, ρ (.root i 0) = wcell ((1 + i) % 8) (R i) 0 ∧
      ρ (.root i 1) = wcell ((1 + i) % 8) (R i) 1) {r : ℕ} (hr : r < 32) :
    (valueCellS (fun i j => vT (.root i j)) 28 r).eval ρ =
      valueCellE (fun i j => wcell ((1 + i) % 8) (R i) j) 28 r := by
  have ha : (16 * r + 15) / 18 ≤ 28 := by omega
  unfold valueCellS valueCellE
  simp only
  split_ifs with h0 h1 h2 h3
  · simp only [vT, Tm.eval, (ht 0 (by norm_num)).1]
  · simp only [vT, Tm.eval, (ht ((16 * r + 15) / 18 - 1) (by omega)).2]
  · simp only [vT, Tm.eval, (ht ((16 * r + 15) / 18 - 1) (by omega)).2]
  · simp only [vT, Tm.eval, (ht ((16 * r + 15) / 18) (by omega)).1]
  · simp only [vT, Tm.eval, (ht ((16 * r + 15) / 18) (by omega)).1,
      (ht ((16 * r + 15) / 18 - 1) (by omega)).2]

/-- **`T_k` over the roots**: from the roots' windows, the FORS key's cells hold the window at byte
`2` of the statement's `forsPublicKey`. -/
theorem sph_fors_pk {N : ℕ} (hb : SpBits ρ N) (seed : BitVec 144) (hseed : ρ .seedLo = spSeedLo seed)
    (htail : ρ .seedTail = eOfNat128 (seed.toNat / 2 ^ 128)) {R : ℕ → ℕ} (hR : ∀ i, R i < 2 ^ 144)
    (hroot : ∀ c < 28, ρ (.root c 0) = wcell ((1 + c) % 8) (R c) 0 ∧
      ρ (.root c 1) = wcell ((1 + c) % 8) (R c) 1)
    (h : Cmd.SatList rd ρ forsPkCmds) :
    ρ (.fpk 0) = wcell 1 (Sphincs.Verification.forsPublicKey (m := Id) keccakF1600 seed (spIdx N)
        (fun c => dgN (R c.val))).toNat 0 ∧
      ρ (.fpk 1) = wcell 1 (Sphincs.Verification.forsPublicKey (m := Id) keccakF1600 seed (spIdx N)
        (fun c => dgN (R c.val))).toNat 1 := by
  have hm : rootsMsg.map (Tm.eval ρ) = spSeedLo seed :: spC1 seed 0 (spTree N 0) ::
      spC2 (spTree N 0) 4 (spLeafL N 0) 0 ::
        (List.range 32).map (valueCellE (fun i j => wcell ((1 + i) % 8) (R i) j) 28) := by
    simp only [rootsMsg, List.map_cons, List.map_map]
    rw [show (vT SphName.seedLo).eval ρ = ρ .seedLo from rfl, hseed, sp_c1b hb htail,
      sp_rootsAdr hb]
    congr 3
    exact List.map_congr_left fun r hr => eval_valueCellS hroot (List.mem_range.mp hr)
  have hsplit : (List.range 32).map (valueCellE (fun i j => wcell ((1 + i) % 8) (R i) j) 28) =
      (List.range 31).map (valueCellE (fun i j => wcell ((1 + i) % 8) (R i) j) 28) ++
        [wcell 4 (R 27) 1] := by
    rw [List.range_succ, List.map_append]
    simp [valueCellE]
  have hz : ∀ j, 554 ≤ j → (cellsBytes (rootsMsg.map (Tm.eval ρ))).getD j 0 = 0 := by
    intro j hj
    rw [hm, hsplit, ← List.cons_append, ← List.cons_append, ← List.cons_append]
    refine getD_cellsBytes_last _ (m := 10) ?_ j (by simp; omega)
    exact lt_of_lt_of_le (wcell_lt (hR 27) (by norm_num)) (by norm_num)
  have hs := (satList_spongeW_hash (fun blk c => vT (.fst blk c)) rootsMsg 554 (spWin 1)
    [vT (.fpk 0), vT (.fpk 1)] rfl (by simp [rootsMsg]) hz).mp h
  have hleaf0 : spLeafL N 0 < 2 ^ 16 :=
    lt_of_lt_of_le (spLeafL_lt (N := N) 0) (Nat.pow_le_pow_right (by norm_num) (by decide))
  have hv := hashV_payload seed .forsRoots (layer := 0) (tree := spTree N 0) (keyPair := spLeafL N 0)
    (chainOrHeight := 0) (by norm_num) (by rw [spTree_val0]; have := spB_lt N 35; have := spB_lt N 36; have := spB_lt N 37; omega) hleaf0 (by norm_num)
    (n := 28) (m := 32) (by norm_num) R hR (by norm_num) (by norm_num)
  rw [hm, show (554 : ℕ) = 50 + 18 * 28 from rfl] at hs
  have hk : (Sphincs.Verification.forsPublicKey (m := Id) keccakF1600 seed (spIdx N)
      (fun c => dgN (R c.val))).toNat = hashV (spSeedLo seed :: spC1 seed 0 (spTree N 0) ::
        spC2 (spTree N 0) 4 (spLeafL N 0) 0 ::
          (List.range 32).map (valueCellE (fun i j => wcell ((1 + i) % 8) (R i) j) 28)) (50 + 18 * 28) := by
    have hw4 : Sphincs.AddressType.forsRoots.word = 4 := rfl
    rw [hw4] at hv
    rw [hv]
    have hpk : Sphincs.Verification.forsPublicKey (m := Id) keccakF1600 seed (spIdx N) (fun c => dgN (R c.val)) =
        Sphincs.Verification.addressedHash (m := Id) keccakF1600 seed
          (Sphincs.makeAddress 0 (spTree N 0) .forsRoots (spLeafL N 0) 0 0)
          (Sphincs.digestsPayload fun i : Fin 28 => (BitVec.ofNat 144 (R i.val) : Sphincs.Digest)) := rfl
    rw [hpk]
  rw [hk]
  simpa [vT, Tm.eval, spWin] using hs.2

theorem forsRecover_eq (seed : BitVec 144) (idx : Sphincs.Index)
    (leaves : Sphincs.ForsTreeIndex → Sphincs.ForsLeafIndex)
    (op : Sphincs.ForsTreeIndex → Sphincs.ForsTreeOpening) :
    Sphincs.Verification.forsRecover (m := Id) keccakF1600 seed idx leaves op =
      Sphincs.Verification.forsPublicKey (m := Id) keccakF1600 seed idx (fun c =>
        Sphincs.Verification.forsTreeRecover (m := Id) keccakF1600 seed idx c (leaves c) (op c)) := by
  show Sphincs.Verification.forsPublicKey (m := Id) keccakF1600 seed idx
    (HashSig.OverPermutation.sequenceFin fun c =>
      Sphincs.Verification.forsTreeRecover (m := Id) keccakF1600 seed idx c (leaves c) (op c)) = _
  rw [sequenceFin_id']

/-- **FORS**: the trees and `T_k` hold, so the FORS key's cells hold the window at byte `2` of the
statement's `forsRecover` of the openings the signature reads, at the digest's leaves. -/
theorem sph_fors {N : ℕ} (hb : SpBits ρ N) (seed : BitVec 144) (hseed : ρ .seedLo = spSeedLo seed)
    (htail : ρ .seedTail = eOfNat128 (seed.toNat / 2 ^ 128))
    (htrees : ∀ c < 28, Cmd.SatList rd ρ (forsTree c)) (hpk : Cmd.SatList rd ρ forsPkCmds) :
    ρ (.fpk 0) = wcell 1 (Sphincs.Verification.forsRecover (m := Id) keccakF1600 seed (spIdx N)
        (Sphincs.digestForsLeaves (spDigestOf N)) (fun c => sphForsOpening ρ c.val)).toNat 0 ∧
      ρ (.fpk 1) = wcell 1 (Sphincs.Verification.forsRecover (m := Id) keccakF1600 seed (spIdx N)
        (Sphincs.digestForsLeaves (spDigestOf N)) (fun c => sphForsOpening ρ c.val)).toNat 1 := by
  let R : ℕ → ℕ := fun i => if h : i < 28 then
    (Sphincs.Verification.forsTreeRecover (m := Id) keccakF1600 seed (spIdx N) ⟨i, h⟩
      (Sphincs.digestForsLeaves (spDigestOf N) ⟨i, h⟩) (sphForsOpening ρ i)).toNat else 0
  have hR : ∀ i, R i < 2 ^ 144 := fun i => by
    simp only [R]
    split
    · exact BitVec.isLt _
    · positivity
  have hroot : ∀ c < 28, ρ (.root c 0) = wcell ((1 + c) % 8) (R c) 0 ∧
      ρ (.root c 1) = wcell ((1 + c) % 8) (R c) 1 := fun c hc => by
    simp only [R, hc, ↓reduceDIte]
    exact sph_fors_tree hb seed hseed htail ⟨c, hc⟩ (htrees c hc)
  rw [forsRecover_eq]
  have e : (fun c : Sphincs.ForsTreeIndex => Sphincs.Verification.forsTreeRecover (m := Id) keccakF1600
      seed (spIdx N) c (Sphincs.digestForsLeaves (spDigestOf N) c) (sphForsOpening ρ c.val)) =
      fun c => dgN (R c.val) := by
    funext c
    have hc : c.val < 28 := c.isLt
    simp only [R, hc, ↓reduceDIte, dgN_toNat]
  rw [e]
  exact sph_fors_pk hb seed hseed htail hR hroot hpk

end
end LeanVM.Guest.B1.Sig
