/-
  LeanVM.Guest.B1.Sig.SphincsHonestRef

  `verify_lean_sphincs`'s commands hold at the honest words of a verifying signature.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestVerify
public import LeanVM.Guest.B1.Sig.SphincsDigestHonest
import LeanVM.Guest.B1.Sig.SpValues
import LeanVM.Guest.B1.Sig.SpRows
import LeanVM.Facts.Lanes
import LeanVM.Protocol.KeccakHash
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# `verify_lean_sphincs`, honestly

On a memory holding its first `256` words, the byte table at `bb` and the claim's raw cells at `p`,
a signature that verifies (`Sphincs.OverPermutation.verifyWithKeccak`) gives `verify_lean_sphincs`'s names words
(`sphHonest`) at which every command holds (`sphincsRef_honest`), and each layer's call its callee's
(`sph_layer_honest`):

* the digest's bytes `20` to `23` are the index's pieces, which the index windows and the hinted
  pieces hold (`sph_pieces`, `sph_leaf`);
* the steps' values are the windows' and the FORS halves' arms (`sph_kv`), whose accumulators the
  hints sum (`sphAcc`);
* a FORS tree's slots hold its opening and its nodes (`sph_fors_slots`), a layer's path's its
  siblings and its nodes (`sph_path_slots`);
* verification by parts (`sph_verify_parts`) gives each layer's digit sum and the top root.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## Bytes -/

/-- Bytes `20` to `22`, big endian. -/
theorem toNat_three (D : List UInt8) (h : 23 ≤ D.length) :
    Sphincs.OverPermutation.toNat ((D.drop 20).take 3) =
      (D.getD 20 0).toNat * 2 ^ 16 + (D.getD 21 0).toNat * 2 ^ 8 + (D.getD 22 0).toNat := by
  have e : (D.drop 20).take 3 = [D.getD 20 0, D.getD 21 0, D.getD 22 0] := by
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp only [List.length_cons, List.length_nil] at h2
    simp only [List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show 20 < D.length by omega), List.getElem?_eq_getElem (show 21 < D.length by omega),
      List.getElem?_eq_getElem (show 22 < D.length by omega), Option.getD_some]
    interval_cases i <;> rfl
  rw [e]
  simp only [Sphincs.OverPermutation.toNat, List.foldl_cons, List.foldl_nil]
  omega

/-- A digest's lane `3` is its fourth word. -/
theorem lane3_digestBytes (D : LeanVM.Protocol.Digest256) : littleEndianLane (digestBytes D) 3 = D[3] := by
  rcases D with ⟨⟨l⟩, hl⟩
  simp only [List.size_toArray] at hl
  match l, hl with
  | [a, b, c, d], _ =>
    rw [littleEndianLane_eq_drop]
    exact littleEndianLane_wordBytes_append d []

/-- A value's slot cells, at a slot's two names `2 z`, `2 z + 1` read as `v (k / 2)`'s cell `k mod 2`. -/
theorem slotCell_pair {f : ℕ → List UInt8} {z : ℕ} (h : (f z).length = 18) :
    slotValue (slotCell (f (2 * z / 2)) (2 * z % 2)) (slotCell (f ((2 * z + 1) / 2)) ((2 * z + 1) % 2)) = f z ∧
      SlotTail (slotCell (f ((2 * z + 1) / 2)) ((2 * z + 1) % 2)) := by
  rw [show 2 * z / 2 = z by omega, show 2 * z % 2 = 0 by omega, show (2 * z + 1) / 2 = z by omega,
    show (2 * z + 1) % 2 = 1 by omega]
  exact bytesCells_slot h

section Facts

variable {rd : Reader} {bb p : E} {pk : Sphincs.PublicKey} {m : HashSig.Message} {σ : Sphincs.Signature}

/-! ## The digest and the index -/

theorem shDigest_eq : shDigest pk m σ = digestBytes (keccak256 (shInput pk m σ)) := rfl

theorem length_shDigest : (shDigest pk m σ).length = 32 := by
  rw [shDigest_eq]; exact digestBytes_length _

theorem shIndex_bytes :
    shIndex pk m σ = spIndexOfBytes (shByte pk m σ 20) (shByte pk m σ 21) (shByte pk m σ 22) (shByte pk m σ 23) := by
  rw [shIndex, spMdOf, toNat_three _ (by rw [length_shDigest]; omega)]
  rfl

/-- **The index's pieces are the windows'.** -/
theorem sph_pieces : shIndex pk m σ % 2 ^ 5 = shWin pk m σ 0 % 2 ^ 5 ∧
    shIndex pk m σ / 2 ^ 5 % 2 ^ 5 = shWin pk m σ 1 ∧ shIndex pk m σ / 2 ^ 10 % 2 ^ 3 = shWin pk m σ 2 ∧
    shIndex pk m σ / 2 ^ 10 / 2 ^ 3 % 2 ^ 8 = shWin pk m σ 3 ∧
    shIndex pk m σ / 2 ^ 10 / 2 ^ 11 = shWin pk m σ 4 % 2 ^ 7 := by
  have H := @spIndex_bytes (shByte pk m σ 20) (shByte pk m σ 21) (shByte pk m σ 22) (shByte pk m σ 23)
    (UInt8.toNat_lt _) (UInt8.toNat_lt _)
  dsimp only at H
  rw [← shIndex_bytes] at H
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := H
  exact ⟨h0, h1, h2, h3, h4⟩

theorem shWin_lt {j : ℕ} (hj : j < 5) : shWin pk m σ j < spWinArms j := by
  have b20 : shByte pk m σ 20 < 256 := UInt8.toNat_lt _
  have b21 : shByte pk m σ 21 < 256 := UInt8.toNat_lt _
  have b22 : shByte pk m σ 22 < 256 := UInt8.toNat_lt _
  have b23 : shByte pk m σ 23 < 256 := UInt8.toNat_lt _
  interval_cases j
  · exact (b23 : shByte pk m σ 23 < 256)
  · show shByte pk m σ 22 % 2 ^ 5 < 32; omega
  · show shByte pk m σ 22 / 2 ^ 5 < 8; omega
  · exact (b21 : shByte pk m σ 21 < 256)
  · exact (b20 : shByte pk m σ 20 < 256)

theorem shWin_le {j : ℕ} (hj : j < 5) : shWin pk m σ j ≤ spWinMax j := by
  have := shWin_lt (pk := pk) (m := m) (σ := σ) hj
  unfold spWinArms at this
  unfold spWinMax
  split_ifs at this ⊢ <;> omega

theorem shS_lt {ch : ℕ} (hch : ch < 16) : shS pk m σ ch < 2 ^ 10 := by
  simp only [shS, shIndices, spMdOf, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show ch < Sphincs.forsTreeCount from hch), Option.map_some, Option.getD_some]
  exact Nat.mod_lt _ (by positivity)

theorem shFw_even (ch : ℕ) : shFw pk m σ (2 * ch) = shS pk m σ ch % 2 ^ 5 := by
  rw [shFw, ite_eq_left (by omega), show 2 * ch / 2 = ch by omega]

theorem shFw_odd (ch : ℕ) : shFw pk m σ (2 * ch + 1) = shS pk m σ ch / 2 ^ 5 := by
  rw [shFw, ite_eq_right (by omega), show (2 * ch + 1) / 2 = ch by omega]

theorem shFw_lt {i : ℕ} (hi : i < 32) : shFw pk m σ i < 32 := by
  obtain ⟨ch, rfl | rfl⟩ : ∃ ch, i = 2 * ch ∨ i = 2 * ch + 1 := ⟨i / 2, by omega⟩
  · rw [shFw_even]; omega
  · rw [shFw_odd]; have := shS_lt (pk := pk) (m := m) (σ := σ) (ch := ch) (by omega); omega

theorem shKv_lt {s : ℕ} (hs : s < 37) : shKv pk m σ s < 2 ^ spN s := by
  unfold shKv spN
  by_cases h32 : s < 32
  · rw [ite_eq_left h32, ite_eq_left h32]; exact shFw_lt h32
  · rw [ite_eq_right h32, ite_eq_right h32]
    have := shWin_lt (pk := pk) (m := m) (σ := σ) (j := s - 32) (by omega)
    unfold spWinArms at this
    split_ifs at this ⊢ <;> omega

theorem shLLeaf_eq : shLLeaf pk m σ 0 = shIndex pk m σ % 2 ^ 5 ∧
    shLLeaf pk m σ 1 = shIndex pk m σ / 2 ^ 5 % 2 ^ 5 ∧ shLLeaf pk m σ 2 = shIndex pk m σ / 2 ^ 10 := by
  have hi := shIndex_lt (pk := pk) (m := m) (σ := σ)
  refine ⟨by simp [shLLeaf, Sphincs.position, Sphincs.layerHeights], ?_, ?_⟩
  · simp only [shLLeaf, Sphincs.position, Sphincs.layerHeights]
    norm_num [Nat.div_div_eq_div_mul]
  · simp only [shLLeaf, Sphincs.position, Sphincs.layerHeights]
    norm_num [Nat.div_div_eq_div_mul]
    omega

theorem shLTree_lt {l : ℕ} (hl : l < 3) : shLTree pk m σ l < 2 ^ 24 := by
  have hi := shIndex_lt (pk := pk) (m := m) (σ := σ)
  interval_cases l
  · simp [shLTree, Sphincs.position, Sphincs.layerHeights]; omega
  · simp only [shLTree, Sphincs.position, Sphincs.layerHeights]
    norm_num [Nat.div_div_eq_div_mul]
    omega
  · simp only [shLTree, Sphincs.position, Sphincs.layerHeights]
    norm_num [Nat.div_div_eq_div_mul]
    omega

/-! ## Lengths -/

theorem length_shP : (shP pk).length = 18 := by simp [shP, Sphincs.OverPermutation.valueBytes]

theorem length_slKey (D : SlData) : D.key.length = 18 := by
  rw [SlData.key, kHash]; simp [digestBytes_length]

theorem length_shSigned (l : ℕ) : (shSigned pk m σ l).length = 18 := by
  cases l with
  | zero => simp [shSigned, shForsKey, kHash, digestBytes_length]
  | succ l => exact length_pathAt (length_slKey _) _

theorem length_shSec {ch : ℕ} (hch : ch < 16) : (shSec σ ch).length = 18 := by
  rw [shSec, List.length_take, length_shOpen hch]; rfl

theorem length_shFsib {ch z : ℕ} (hch : ch < 16) (hz : z < 10) : (shFsib σ ch z).length = 18 := by
  have e := congrArg (fun L => (L.getD z []).length) (shOpen_chunks (σ := σ) hch)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hz, Option.map_some,
    Option.getD_some] at e
  rw [← e]
  apply length_chunks_getD <;> rw [List.length_drop, length_shOpen hch] <;> simp [Sphincs.OverPermutation.valueBytes] <;> omega

theorem length_shPathSib {l z : ℕ} (hl : l < 3) (hz : z < shHeight l) : (shPathSib σ l z).length = 18 := by
  have e := congrArg (fun L => (L.getD z []).length) (shPath_chunks (σ := σ) hl)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hz, Option.map_some,
    Option.getD_some] at e
  rw [← e]
  have h := length_shPart (σ := σ) hl
  unfold shHeight at hz
  apply length_chunks_getD <;> rw [List.length_drop, h] <;> simp only [Sphincs.OverPermutation.valueBytes, Sphincs.chainCount] <;>
    split_ifs at hz ⊢ <;> omega

/-! ## The honest words -/

theorem sph_slot (v : List UInt8) (hv : v.length = 18) :
    slotValue (slotCell v 0) (slotCell v 1) = v ∧ SlotTail (slotCell v 1) := bytesCells_slot hv

theorem logG_gpow {k N : ℕ} (hk : k < N) (hN : N ≤ 256) : logG (gpow k) N = k :=
  logG_eq hk (by omega) (gpow_eq k)

/-- **The steps' values** at the honest words are the FORS halves and the index windows. -/
theorem sph_kv : ∀ s < 37, spKv (sphHonest rd bb p pk m σ) s = shKv pk m σ s := by
  intro s hs
  unfold spKv shKv
  by_cases h32 : s < 32
  · rw [ite_eq_left h32, ite_eq_left h32]
    exact logG_gpow (shFw_lt h32) (by decide)
  · rw [ite_eq_right h32, ite_eq_right h32]
    refine logG_gpow (shWin_lt (by omega)) ?_
    unfold spWinArms; split_ifs <;> omega

theorem sph_fwArm {i : ℕ} (hi : i < 32) : spFwArm (sphHonest rd bb p pk m σ) i = shFw pk m σ i := by
  have := sph_kv (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (σ := σ) i (by omega)
  rwa [spKv, ite_eq_left hi, shKv, ite_eq_left hi] at this

theorem sph_winArm {j : ℕ} (hj : j < 5) : spWinArm (sphHonest rd bb p pk m σ) j = shWin pk m σ j := by
  have := sph_kv (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (σ := σ) (32 + j) (by omega)
  rwa [spKv, ite_eq_right (by omega), shKv, ite_eq_right (by omega), Nat.add_sub_cancel_left] at this

theorem sph_acc : ∀ q < 2, ∀ s < 37, spWrites q s = true →
    sphHonest rd bb p pk m σ (.acc q s) = spAccH (shKv pk m σ) q s := fun _ _ _ _ _ => rfl

theorem sph_re_inK (j : ℕ) : IsInK (sphHonest rd bb p pk m σ (.re j)) := by
  have hl := length_shRoots (pk := pk) (m := m) (σ := σ)
  show IsInK ((Prover.keyGrid (shRoots pk m σ)).2.getD j 0)
  simp only [Prover.keyGrid, hl, show (8 + 18 * 16) % 16 = 8 from rfl, ↓reduceIte]
  rcases j with _ | _ | j
  · exact Value.ofK_isInK _
  · exact Value.ofK_isInK _
  · exact (isInK_iff _).mpr ⟨0, rfl⟩

/-! ## The prologue -/

/-- **`canonical_claim`'s rows and rebuilds, the check row A and `c[7]`'s rebuild hold at the
honest words** (`sp_canon_complete`): the state and A's output are Keccak-f of the rows' inputs. -/
theorem sph_canon : Cmd.SatList rd (sphHonest rd bb p pk m σ) spCanon := by
  obtain ⟨⟨s, hV, hQ⟩, ⟨sA, hA⟩, h4, h7, -⟩ :=
    sp_canon_complete (pk, m) (c := fun i => sphHonest rd bb p pk m σ (.c i)) fun _ => rfl
  have e : shCanonIn pk m = s := by
    rw [shCanonIn, show canonV1 (shHint pk m) = canonV1 (fun i => sphHonest rd bb p pk m σ (.c i)) from rfl, hV]
    rfl
  have eA : shCanonAIn pk m = sA := by
    rw [shCanonAIn, show spCanonA (shHint pk m) = spCanonA (fun i => sphHonest rd bb p pk m σ (.c i)) from rfl,
      hA]
    rfl
  have hst : ∀ c : Fin 13, (((List.range 13).map spSt).map (Tm.eval (sphHonest rd bb p pk m σ))).getD c 0 =
      cellsOfState (keccakF1600 s) false c := fun c => by
    rw [List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range c.isLt,
      Option.map_some, Option.getD_some, Function.comp_apply]
    exact (sph_tmp c.isLt).trans (by rw [e])
  refine ⟨⟨rfl, rfl, s, hV, fun c _ => hst c⟩, ⟨rfl, rfl, s, hQ, fun c _ => hst c⟩, h4,
    ⟨rfl, rfl, sA, hA, fun c hc => ?_⟩, h7, trivial⟩
  have hc0 : c = 0 := Fin.ext (by have : c.val < 1 := hc; omega)
  subst hc0
  show sphHonest rd bb p pk m σ (.tmp 13) = _
  rw [sph_tmpA, eA]

theorem sph_prologue (hm : MemOK rd 256) (hbb : ByteBits rd bb)
    (hc : ClaimAt rd p (spRaw (Node.LeanSphincsClaim.cells (pk, m)))) :
    Cmd.SatList rd (sphHonest rd bb p pk m σ) spPrologue := by
  have hR : (shR σ).length = 18 := by
    simp only [shR, List.length_take, length_shSig]; rfl
  have hr := fun j (_ : j < 2) => UInt8.toNat_lt ((shR σ).getD (16 + j) 0)
  have hcl := sp_claim_honest (rd := rd) (ρ := sphHonest rd bb p pk m σ) hc
  unfold spPrologue
  simp only [Cmd.satList_append]
  refine ⟨⟨⟨⟨⟨⟨sph_canon, hcl⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact sph_win_ranges hm (fun j hj => shWin_le hj) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  · refine sph_rand hm hbb hr (fun j hj => ?_) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    interval_cases j <;> rfl
  · exact ⟨sp_dig_honest sph_cs hR rfl rfl rfl rfl, trivial⟩
  · exact sph_fors_ranges hm (fun i hi => shFw_lt hi) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  · exact ⟨⟨sph_re_inK 0, sph_re_inK 1⟩, trivial⟩

/-! ## FORS -/

/-- **FORS tree `ch`'s slots** at the honest words. -/
theorem sph_fors_slots {ch : ℕ} (hch : ch < 16) :
    ForsSlots (sphHonest rd bb p pk m σ) (shP pk) (shTree pk m σ) (shLeaf pk m σ) ch (shS pk m σ ch) (shSec σ ch)
      (shFsib σ ch) where
  secV := (sph_slot _ (length_shSec hch)).1
  secT := (sph_slot _ (length_shSec hch)).2
  sibV _ hz := (slotCell_pair (f := shFsib σ ch) (length_shFsib hch hz)).1
  sibT _ hz := (slotCell_pair (f := shFsib σ ch) (length_shFsib hch hz)).2
  cur z _ := (slotCell_pair (f := shFors pk m σ ch) (length_forsAt z)).1
  curT z _ := (slotCell_pair (f := shFors pk m σ ch) (length_forsAt z)).2
  secZ _ := slotCell_limb2 _ _
  sibZ _ := slotCell_limb2 _ _
  curZ _ := slotCell_limb2 _ _
  root := by
    have hl := length_shRoots (pk := pk) (m := m) (σ := σ)
    have e : gridValue (fun k => (spRoot k).eval (sphHonest rd bb p pk m σ)) ch =
        gridValue (honestGrid (shRoots pk m σ)) ch := by
      unfold gridValue
      dsimp only
      rw [sph_root_grid (k := (8 + 18 * ch) / 16) (by omega), sph_root_grid (k := (8 + 18 * ch) / 16 + 1) (by omega)]
    rw [e, gridValue_honest hl hch]
    exact drop_take_flatMap (f := fun ch => shFors pk m σ ch 10) (fun _ => length_forsAt _) 16 ch hch

/-- **FORS tree `ch`'s dispatches** at the honest words. -/
theorem sph_fors_tree {ch : ℕ} (hch : ch < 16) :
    Cmd.SatList rd (sphHonest rd bb p pk m σ) (spForsTree ch) := by
  have hs := shS_lt (pk := pk) (m := m) (σ := σ) hch
  have e : 32 * (shS pk m σ ch / 2 ^ 5) + shS pk m σ ch % 2 ^ 5 = shS pk m σ ch := by omega
  have hS := sph_fors_slots (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (σ := σ) hch
  rw [← e] at hS
  have hK := sph_kv (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (σ := σ)
  have hA := sph_acc (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (σ := σ)
  obtain ⟨h0, h0', h1⟩ := sp_acc_fors_honest hK (fun s hs => shKv_lt hs) hA hch
  rw [sph_fwArm (by omega), shFw_even] at h0 h0'
  rw [sph_fwArm (by omega), shFw_odd] at h1
  refine sph_fors_tree_holds hch length_shP
    (sph_tcell_fors (T := spForsType) (t := 3) rfl (by norm_num)) (by omega) (by omega) hS
    (by show gpow (shFw pk m σ (2 * ch)) = _; rw [shFw_even])
    (by show gpow (shFw pk m σ (2 * ch + 1)) = _; rw [shFw_odd])
    (fun z _ => forsQ_honest _ z) h0 h0' h1 (sph_c_top 0) (sph_T0_top _) sph_root_top

/-! ## The hypertree -/

/-- **Layer `l`'s path's slots** at the honest words. -/
theorem sph_path_slots {l : ℕ} (hl : l < 3) :
    PathSlots (sphHonest rd bb p pk m σ) l (shHeight l) (shP pk) (shLTree pk m σ l) (shLLeaf pk m σ l)
      (shD pk m σ l).key (shPathSib σ l) where
  leafV := (sph_slot _ (length_slKey _)).1
  leafT := (sph_slot _ (length_slKey _)).2
  sibV _ hz := (slotCell_pair (f := shPathSib σ l) (length_shPathSib hl hz)).1
  sibT _ hz := (slotCell_pair (f := shPathSib σ l) (length_shPathSib hl hz)).2
  curV z _ _ := (slotCell_pair (f := shPath pk m σ l) (length_pathAt (length_slKey _) z)).1
  curT z _ _ := (slotCell_pair (f := shPath pk m σ l) (length_pathAt (length_slKey _) z)).2
  leafZ _ := slotCell_limb2 _ _
  sibZ _ := slotCell_limb2 _ _
  curZ _ := slotCell_limb2 _ _

/-- **Layer `l`'s call holds**, given its digits sum to the target. -/
theorem sph_call (hm : MemOK rd 256) (hbb : ByteBits rd bb) {l : ℕ} (hl : l < 3)
    (hsum : (shD pk m σ l).digits.sum = Sphincs.targetSum) :
    Cmd.Sat rd (sphHonest rd bb p pk m σ) (spLayerCall l) := by
  have hep := sp_ep_bytes (sph_cs (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (σ := σ)) hl
  refine sph_call_holds (shD pk m σ l) rfl hm hbb length_shP ?_ (length_shSigned l) (sp_c0_bytes sph_cs) hep.1 hep.2
    (sph_key hl) (shLTree_lt hl) (sph_slot _ (length_shSigned l)).1 (sph_slot _ (length_shSigned l)).2 hsum
    (sph_c_top 0) (sph_ep_top l) (slotCell_limb2 _ _) (slotCell_limb2 _ _) (fun _ _ => rfl)
  show 652 ≤ (shPart σ l).length
  rw [length_shPart hl]
  split_ifs <;> omega

/-- **Layer `l`'s callee** at the honest words of its call. -/
theorem sph_call_sat (hm : MemOK rd 256) (hbb : ByteBits rd bb) {l : ℕ} (hl : l < 3)
    (hsum : (shD pk m σ l).digits.sum = Sphincs.targetSum) :
    Cmd.SatList rd (slHonest rd (shD pk m σ l) ((spLayerArgs l).map (Tm.eval (sphHonest rd bb p pk m σ))))
      spLayerRef.body := by
  have hep := sp_ep_bytes (sph_cs (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (σ := σ)) hl
  refine sph_call_body (shD pk m σ l) rfl hm hbb length_shP ?_ (length_shSigned l) (sp_c0_bytes sph_cs) hep.1 hep.2
    (sph_key hl) (shLTree_lt hl) (sph_slot _ (length_shSigned l)).1 (sph_slot _ (length_shSigned l)).2 hsum
    (sph_c_top 0) (sph_ep_top l) (slotCell_limb2 _ _) (slotCell_limb2 _ _)
  show 652 ≤ (shPart σ l).length
  rw [length_shPart hl]
  split_ifs <;> omega

/-- **A lower layer's window** at the honest words. -/
theorem sph_low {l : ℕ} (hl : l < 2) {nArms : ℕ} (hn : nArms = if l = 0 then 256 else 32) :
    Cmd.Sat rd (sphHonest rd bb p pk m σ) (.match_ (sv (.win l)) ((List.range nArms).map (spLowArm l))) := by
  obtain ⟨p0, p1, -, -, -⟩ := sph_pieces (pk := pk) (m := m) (σ := σ)
  obtain ⟨l0, l1, -⟩ := shLLeaf_eq (pk := pk) (m := m) (σ := σ)
  have hidx : shWin pk m σ l % 32 = shLLeaf pk m σ l := by interval_cases l <;> omega
  have hb : shWin pk m σ l < nArms := by
    have := shWin_lt (pk := pk) (m := m) (σ := σ) (j := l) (by omega)
    subst hn; interval_cases l <;> simpa [spWinArms] using this
  have hS := sph_path_slots (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (σ := σ) (show l < 3 by omega)
  have hh : shHeight l = 5 := by unfold shHeight; rw [ite_eq_right (by omega)]
  rw [hh, ← hidx] at hS
  have hacc := sp_acc_low_honest (sph_kv (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (σ := σ))
    (fun s hs => shKv_lt hs) sph_acc hl
  rw [sph_winArm (by omega)] at hacc
  refine sph_low_arm_holds hb length_shP (sph_tcell_path (by omega)) (length_slKey _) hS ?_ rfl ?_ hacc
    (sph_c_top 0) (sph_Tl_top (by omega)) (slotCell_limb2 _ _) (slotCell_limb2 _ _)
  · show slotValue (slotCell (shSigned pk m σ (l + 1)) 0) (slotCell (shSigned pk m σ (l + 1)) 1) = _
    rw [hidx, (sph_slot _ (length_shSigned (l + 1))).1]
    show shSigned pk m σ (l + 1) = pathAt _ l _ _ _ _ 5
    rw [shSigned, ← hh]
    rfl
  · show Prover.lowWord (shHx pk m σ l) = word (shWin pk m σ l % 32) 0
    rw [lowWord_eq]
    congr 1
    interval_cases l
    · show shIndex pk m σ % 2 ^ 5 = _; omega
    · show shIndex pk m σ / 2 ^ 5 % 2 ^ 5 = _; omega

/-- The index piece window `w` returns, at the honest words. -/
theorem sph_hx_top {w : ℕ} (hw : w < 3) :
    sphHonest rd bb p pk m σ (.hx (w + 2)) = (spTopIdx w (shWin pk m σ (w + 2))).eval (sphHonest rd bb p pk m σ) := by
  obtain ⟨-, -, p2, p3, p4⟩ := sph_pieces (pk := pk) (m := m) (σ := σ)
  have hi := shIndex_lt (pk := pk) (m := m) (σ := σ)
  have w2 : shWin pk m σ 2 < 8 := shWin_lt (pk := pk) (m := m) (σ := σ) (j := 2) (by decide)
  have w3 : shWin pk m σ 3 < 256 := shWin_lt (pk := pk) (m := m) (σ := σ) (j := 3) (by decide)
  interval_cases w
  · show Prover.lowWord (shIndex pk m σ / 2 ^ 10) = (spTopIdx 0 (shWin pk m σ 2)).eval _
    rw [lowWord_split 3 (by omega)]
    unfold spTopIdx
    dsimp only
    rw [ite_eq_right (by decide)]
    have hv : shWin pk m σ 2 % 2 ^ spTopN 0 = shIndex pk m σ / 2 ^ 10 % 2 ^ 3 := by
      rw [show spTopN 0 = 3 from rfl]; omega
    rw [hv]
    split_ifs with h0
    · rw [h0]; show _ = Prover.lowWord (shIndex pk m σ / 2 ^ 10 / 2 ^ 3) * word (2 ^ 3) 0
      rw [lowWord_eq 0, word_zero, add_zero]
    · rfl
  · show Prover.lowWord (shIndex pk m σ / 2 ^ 10 / 2 ^ 3) = (spTopIdx 1 (shWin pk m σ 3)).eval _
    rw [lowWord_split 8 (by omega), show shIndex pk m σ / 2 ^ 10 / 2 ^ 3 / 2 ^ 8 = shIndex pk m σ / 2 ^ 10 / 2 ^ 11 by omega]
    unfold spTopIdx
    dsimp only
    rw [ite_eq_right (by decide)]
    have hv : shWin pk m σ 3 % 2 ^ spTopN 1 = shIndex pk m σ / 2 ^ 10 / 2 ^ 3 % 2 ^ 8 := by
      rw [show spTopN 1 = 8 from rfl]; omega
    rw [hv]
    split_ifs with h0
    · rw [h0]; show _ = Prover.lowWord (shIndex pk m σ / 2 ^ 10 / 2 ^ 11) * word (2 ^ 8) 0
      rw [lowWord_eq 0, word_zero, add_zero]
    · rfl
  · show Prover.lowWord (shIndex pk m σ / 2 ^ 10 / 2 ^ 11) = (spTopIdx 2 (shWin pk m σ 4)).eval _
    unfold spTopIdx
    dsimp only
    rw [ite_eq_left rfl]
    show word _ 0 = word _ 0
    congr 1

/-- **The top layer's windows** at the honest words, the top root the key's. -/
theorem sph_top_win (hroot : shSigned pk m σ 3 = shRoot pk) {w : ℕ} (hw : w < 3) :
    Cmd.Sat rd (sphHonest rd bb p pk m σ)
      (.match_ (sv (.win (w + 2))) ((List.range (spTopArms w)).map (spTopArm w))) := by
  obtain ⟨-, -, p2, p3, p4⟩ := sph_pieces (pk := pk) (m := m) (σ := σ)
  have hi := shIndex_lt (pk := pk) (m := m) (σ := σ)
  have w2 : shWin pk m σ 2 < 8 := shWin_lt (pk := pk) (m := m) (σ := σ) (j := 2) (by decide)
  have w3 : shWin pk m σ 3 < 256 := shWin_lt (pk := pk) (m := m) (σ := σ) (j := 3) (by decide)
  have w4 : shWin pk m σ 4 < 256 := shWin_lt (pk := pk) (m := m) (σ := σ) (j := 4) (by decide)
  set l₂ := shIndex pk m σ / 2 ^ 10 with hl₂
  have hleaf : topLeaf (l₂ % 2 ^ 3) (l₂ / 2 ^ 3 % 2 ^ 8) (l₂ / 2 ^ 11 % 2 ^ 7) = shLLeaf pk m σ 2 := by
    rw [shLLeaf_eq.2.2, topLeaf]; omega
  have hpins : ∀ v < 3, ∀ b, b % 2 ^ spTopN v =
      (if v = 0 then l₂ % 2 ^ 3 else if v = 1 then l₂ / 2 ^ 3 % 2 ^ 8 else l₂ / 2 ^ 11 % 2 ^ 7) →
      (v = 1 → b < 2 ^ 8) → _ := fun v hv b hb hb8 =>
    sph_top_pins (rd := rd) (ρ := sphHonest rd bb p pk m σ) (l₂ := l₂) (fun _ _ => rfl) (fun _ _ => rfl) hv hb hb8
  have hq1 : ∀ z, 1 ≤ z → z ≤ 3 → sphHonest rd bb p pk m σ (.qt (z - 1)) = word (beWordN (l₂ / 2 ^ 3 % 2 ^ 8) 3 z) 0 := by
    intro z h1 h3
    have H := hpins 1 (by decide) (l₂ / 2 ^ 3 % 2 ^ 8)
      (by rw [show spTopN 1 = 8 from rfl, ite_eq_right (by decide), ite_eq_left rfl]; omega) (fun _ => by omega)
    rw [Cmd.satList_append, ite_eq_left rfl, Cmd.satList_unroll] at H
    exact (H.2 z h1 (by omega)).1
  have hq2 : ∀ z, 1 ≤ z → z ≤ 11 → sphHonest rd bb p pk m σ (.qt (z + 2)) = word (beWordN (l₂ / 2 ^ 11 % 2 ^ 7) 11 z) 0 := by
    intro z h1 h3
    have H := hpins 2 (by decide) (l₂ / 2 ^ 11 % 2 ^ 7)
      (by rw [show spTopN 2 = 7 from rfl, ite_eq_right (by decide), ite_eq_right (by decide)]; omega)
      (fun h => absurd h (by decide))
    rw [Cmd.satList_append, ite_eq_right (by decide), ite_eq_left rfl, Cmd.satList_unroll,
      Nat.mod_eq_of_lt (show l₂ / 2 ^ 11 % 2 ^ 7 < 128 by omega)] at H
    exact (H.2 z h1 (by omega)).1
  have hbw : shWin pk m σ (w + 2) % 2 ^ spTopN w =
      if w = 0 then l₂ % 2 ^ 3 else if w = 1 then l₂ / 2 ^ 3 % 2 ^ 8 else l₂ / 2 ^ 11 % 2 ^ 7 := by
    interval_cases w
    · show shWin pk m σ 2 % 2 ^ 3 = l₂ % 2 ^ 3; omega
    · show shWin pk m σ 3 % 2 ^ 8 = l₂ / 2 ^ 3 % 2 ^ 8; omega
    · show shWin pk m σ 4 % 2 ^ 7 = l₂ / 2 ^ 11 % 2 ^ 7; omega
  have hS := sph_path_slots (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (σ := σ) (show 2 < 3 by decide)
  rw [show shHeight 2 = 18 from rfl, ← hleaf] at hS
  have hacc := sp_acc_top_honest (sph_kv (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (σ := σ))
    (fun s hs => shKv_lt hs) sph_acc hw
  rw [sph_winArm (by omega), show 2 + w = w + 2 by omega] at hacc
  refine sph_top_arm_holds hw (b := shWin pk m σ (w + 2)) ?_ (by omega) (by omega) (by omega) hbw length_shP
    (sph_tcell_path (by decide)) (length_slKey _) hS ?_ hq1 hq2 (hpins w hw _ hbw ?_) rfl (sph_hx_top hw) hacc
    (sph_c_top 0) (sph_Tl_top (by decide)) (sph_c_top 3) (sph_c_top 4)
  · interval_cases w
    · exact w2
    · exact w3
    · exact w4
  · rw [sp_root_canon sph_cs, hleaf]
    exact hroot.symm
  · intro h; subst h; exact w3

/-- **The hypertree** at the honest words of a verifying signature. -/
theorem sph_layers (hm : MemOK rd 256) (hbb : ByteBits rd bb)
    (hsum : ∀ l < 3, (shD pk m σ l).digits.sum = Sphincs.targetSum) (hroot : shSigned pk m σ 3 = shRoot pk) :
    Cmd.SatList rd (sphHonest rd bb p pk m σ) spLayers := by
  unfold spLayers
  rw [Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨⟨sph_call hm hbb (by decide) (hsum 0 (by decide)), sph_low (by decide) rfl,
    sph_call hm hbb (by decide) (hsum 1 (by decide)), sph_low (by decide) rfl,
    sph_call hm hbb (by decide) (hsum 2 (by decide)), trivial⟩, fun w _ hw => ⟨sph_top_win hroot hw, trivial⟩⟩

/-! ## The digest -/

theorem sph_digest : Cmd.SatList rd (sphHonest rd bb p pk m σ) spDigest := by
  have hD : (cellBytes (sphHonest rd bb p pk m σ (.d 0))) ++ (cellBytes (sphHonest rd bb p pk m σ (.d 1))) =
      shDigest pk m σ := by
    rw [shDigest_eq, digestBytes_eq]
    rfl
  refine sp_digest_honest (sph_kv (rd := rd) (bb := bb) (p := p)) rfl rfl ?_ sph_acc ?_
  · intro s hs
    rw [hD]
    refine sp_fields_honest (shDigest pk m σ) (by rw [length_shDigest]; omega) (fun j hj => ?_) (fun c hc => ?_) s hs
    · show shKv pk m σ (32 + j) = _
      rw [shKv, ite_eq_right (by omega), Nat.add_sub_cancel_left]
      rfl
    · show shKv pk m σ (2 * c) = _ ∧ shKv pk m σ (2 * c + 1) = _
      rw [shKv, ite_eq_left (by omega), shKv, ite_eq_left (by omega), shFw_even, shFw_odd]
      exact ⟨rfl, rfl⟩
  · show ofK (K.ofLane (littleEndianLane (shDigest pk m σ) 3)) = ofK ((digestHalves (keccak256 (shInput pk m σ))).2.limb 1)
    rw [shDigest_eq, lane3_digestBytes]
    rfl

/-! ## `verify_lean_sphincs` -/

/-- **`verify_lean_sphincs`'s commands hold at the honest words** of a verifying signature, on a
memory holding its first `256` words, the byte table at `bb` and the claim's raw cells at `p`. -/
theorem sphincsRef_honest (hm : MemOK rd 256) (hbb : ByteBits rd bb)
    (hc : ClaimAt rd p (spRaw (Node.LeanSphincsClaim.cells (pk, m))))
    (hv : Sphincs.OverPermutation.verifyWithKeccak pk m σ = true) :
    Cmd.SatList rd (sphHonest rd bb p pk m σ) sphincsRef := by
  obtain ⟨hsum, hroot⟩ := sph_verify_parts hv
  unfold sphincsRef
  simp only [Cmd.satList_append, Cmd.satList_unroll]
  exact ⟨⟨⟨⟨sph_prologue hm hbb hc, fun ch _ hch => sph_fors_tree hch⟩, sph_fors_key⟩,
    sph_layers hm hbb hsum hroot⟩, sph_digest⟩

/-- **Layer `l`'s callee holds at its honest words** in a verifying signature's run, its returns
the callee's leaf. -/
theorem sph_layer_honest (hm : MemOK rd 256) (hbb : ByteBits rd bb)
    (hv : Sphincs.OverPermutation.verifyWithKeccak pk m σ = true) {l : ℕ} (hl : l < 3) :
    Cmd.SatList rd (slHonest rd (shD pk m σ l) ((spLayerArgs l).map (Tm.eval (sphHonest rd bb p pk m σ))))
        spLayerRef.body ∧
      ((spLayerRetNames l).map Tm.v).map (Tm.eval (sphHonest rd bb p pk m σ)) =
        [slHonest rd (shD pk m σ l) ((spLayerArgs l).map (Tm.eval (sphHonest rd bb p pk m σ))) (.leaf 0),
          slHonest rd (shD pk m σ l) ((spLayerArgs l).map (Tm.eval (sphHonest rd bb p pk m σ))) (.leaf 1)] :=
  ⟨sph_call_sat hm hbb hl ((sph_verify_parts hv).1 l hl), rfl⟩

end Facts

end
end LeanVM.Guest.B1.Sig
