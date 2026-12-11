/-
  LeanVM.Guest.B1.Sig.XmssMeaning

  What `verify_lean_xmss`'s claim cells and T cells mean: the claim's digest at the pointer, `P`
  and the root in the cells, and every row's prefix `P ‖ A`.
-/

module

public import LeanVM.Guest.B1.Sig.XmssSig
public import LeanVM.Guest.B1.Sig.XmssPath
public import LeanVM.Guest.B1.Sig.ThPre
public import LeanVM.Guest.B1.Sig.XmssWots
public import LeanVM.Guest.B1.Sig.KDigest
public import LeanVM.Guest.B1.Sig.ByteValue
import LeanVM.Guest.Value.Tower
import Common.Lanes
import LeanVM.Guest.B1.Sig.XmssFold
import LeanVM.Guest.B1.Sig.KBlock
import Common.Codec
import LeanVM.Guest.Value.KeccakSponge
import Mathlib.Tactic.IntervalCases
import LeanVM.Guest.B1.Sig.ThRow
public import LeanVM.Guest.B1.Sig.ClaimCanon

/-!
# The claim's cells and the rows' prefixes

* `xClaim_sound`: the two words at the pointer are the digest of the eight cells the check hashes.
* `xCanon_claim`: `canonical_claim`'s rows and the value reads make those cells a claim's.
* A key's and a message's cells (`LeanXmssClaim.cells`) hold `P` in cells `0` and `1`, the even
  layout's `EP0` and `EP1` (`xCells_P`), and the root at byte `4` of cells `3` and `4`
  (`xCells_root`).
* The T cells `tc`, `tpk`, `tt` are `EP1` plus `y` times their lane `3`'s high half: the type, then
  `BE32` of the keypair (`xTc_limbs`, …), so each row's prefix is `P ‖ A`, `A` its
  `LeanXmss.addressFields` (`xTc_pre`, `xTpk_pre`, `xTt_pre`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {ρ : XName → E}

/-! ## The claim -/

/-- **The claim at the pointer is the digest of the cells the check hashes.** -/
theorem xClaim_sound (hs : Cmd.SatList rd ρ xClaim) :
    ClaimAt rd (ρ .signer) (Node.cellsDigest (xCs ρ)) := by
  rw [xClaim, Cmd.satList_append] at hs
  obtain ⟨⟨hl0, hl1, -⟩, hk⟩ := hs
  have hd := sponge_digest (fun _ => .const 0) xClaimCells (m := 8) (by simp [xClaimCells])
    [.v (.sk 0), .v (.sk 1)] (Or.inr rfl) hk
  have hcs : xClaimCells.map (Tm.eval ρ) = xCs ρ := by simp [xClaimCells, xCs, Tm.eval]
  have hb : cellsBytes (xCs ρ) = (xCs ρ).flatMap E.toBytes := rfl
  rw [hcs, hb] at hd
  simp only [List.map_cons, List.map_nil, Tm.eval, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.cons.injEq, and_true] at hd
  change LoadHolds rd (ρ .signer) 0 (ρ (.sk 0)) at hl0
  change LoadHolds rd (ρ .signer) 1 (ρ (.sk 1)) at hl1
  refine ⟨?_, ?_⟩
  · simp only [digestCells, Node.cellsDigest, List.getD_cons_zero]
    rw [← hd.1]; exact hl0
  · simp only [digestCells, Node.cellsDigest, List.getD_cons_succ, List.getD_cons_zero]
    rw [← hd.2]; exact hl1

/-- **The cells the check hashes are a claim's**: rows `V1` and `Q1` write the same output, the value
reads range check the pieces, and cells `4`, `5`, `7` are rebuilt from them (`lx_canon_claim`). -/
theorem xCanon_claim (hc : Cmd.SatList rd ρ xCanon) (hp : Cmd.SatList rd ρ xPieces) :
    ∃ cl : Node.LeanXmssClaim, cl.cells = xCs ρ := by
  obtain ⟨⟨-, -, hV⟩, ⟨-, -, hQ⟩, h4, -⟩ := hc
  obtain ⟨⟨-, -, hA⟩, ⟨-, -, hB⟩, h5, h7, -⟩ := hp
  exact lx_canon_claim (c := fun i => ρ (.c i)) hV hQ hA hB h4 h5 h7

/-! ## A key's and a message's cells -/

/-- A canonical claim's cell `i` but the third, read. -/
theorem xCells_eq {pk : LeanXmss.PublicKey} {m : HashSig.Message}
    (h : xCs ρ = Node.LeanXmssClaim.cells (pk, m)) {i : ℕ} (hi : i < 8) (h2 : i ≠ 2) :
    ρ (.c i) = (Node.LeanXmssClaim.cells (pk, m)).getD i 0 := by
  rw [← h]
  interval_cases i <;> first | omega | rfl

/-- A canonical claim's third cell, read: the hinted cell plus `c[15]`. -/
theorem xCells_c2 {pk : LeanXmss.PublicKey} {m : HashSig.Message}
    (h : xCs ρ = Node.LeanXmssClaim.cells (pk, m)) : xC2.eval ρ = (Node.LeanXmssClaim.cells (pk, m)).getD 2 0 := by
  rw [← h]
  rfl

/-- Eight bytes of a lane read from bytes. -/
theorem toBytes_ofLane_leLane (bs : List UInt8) (l : ℕ) :
    K.toBytes (K.ofLane (littleEndianLane bs l)) = (List.range 8).map fun k => bs.getD (8 * l + k) 0 := by
  rw [K.toBytes, lane_ofLane, LeanVM.RpmVcv.wordBytes_leLane]

/-- **`P` in the claim's cells**: cell `0` holds its first sixteen bytes, cell `1`'s low limb its
last two then zeros, its high limb zero. -/
theorem xCells_P {pk : LeanXmss.PublicKey} {m : HashSig.Message}
    (h : xCs ρ = Node.LeanXmssClaim.cells (pk, m)) :
    cellBytes (ρ (.c 0)) = (HashSig.littleEndianBytes 18 pk.fields.parameter).take 16 ∧
    K.toBytes ((ρ (.c 1)).limb 0) = (HashSig.littleEndianBytes 18 pk.fields.parameter).drop 16 ++
      Sphincs.bigEndian 1 0 ++ List.replicate 5 0 ∧
    (ρ (.c 1)).limb 1 = 0 := by
  set p := HashSig.littleEndianBytes 18 pk.fields.parameter with hp
  have hl : p.length = 18 := by simp [hp, HashSig.littleEndianBytes]
  have c0 : ρ (.c 0) = E.ofLimbs (K.ofLane (littleEndianLane p 0)) (K.ofLane (littleEndianLane p 1)) := by
    rw [xCells_eq h (by omega) (by omega)]; rfl
  have c1 : ρ (.c 1) = E.ofLimbs (K.ofLane (littleEndianLane p 2)) 0 := by
    rw [xCells_eq h (by omega) (by omega)]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [c0, cellBytes, ofLimbs_limb0, ofLimbs_limb1, toBytes_ofLane_leLane, toBytes_ofLane_leLane]
    apply ext_getD (by simp [hl])
    intro j hj
    simp only [List.length_append, List.length_map, List.length_range] at hj
    interval_cases j <;> simp [List.getD_eq_getElem?_getD, hl]
  · rw [c1, ofLimbs_limb0, toBytes_ofLane_leLane]
    apply ext_getD (by simp [hl, Sphincs.bigEndian])
    intro j hj
    simp only [List.length_map, List.length_range] at hj
    interval_cases j <;> simp [List.getD_eq_getElem?_getD, hl, Sphincs.bigEndian]
  · rw [c1, ofLimbs_limb1]

/-- Two lanes of bytes as a cell: the bytes from `8 a`, sixteen of them. -/
theorem toBytes_lanes (B : List UInt8) {a : ℕ} (ha : a = 4 ∨ a = 6) (h : 8 * a + 16 ≤ B.length) :
    (E.ofLimbs (K.ofLane (littleEndianLane B a)) (K.ofLane (littleEndianLane B (a + 1)))).toBytes =
      (B.drop (8 * a)).take 16 := by
  rw [E.toBytes, ofLimbs_limb0, ofLimbs_limb1, toBytes_ofLane_leLane, toBytes_ofLane_leLane]
  apply ext_getD (by simp; omega)
  intro j hj
  simp only [List.length_append, List.length_map, List.length_range] at hj
  rcases ha with rfl | rfl <;> interval_cases j <;>
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- **The root in the claim's cells**: cells `3` and `4` from byte `4` are the root's bytes. -/
theorem xCells_root {pk : LeanXmss.PublicKey} {m : HashSig.Message}
    (h : xCs ρ = Node.LeanXmssClaim.cells (pk, m)) :
    placedBytes 2 (ρ (.c 3)) (ρ (.c 4)) = HashSig.littleEndianBytes 18 pk.fields.root := by
  set x := LeanXmss.claimDigestInput pk.fields m with hx
  have hxl : x.length = 122 := by
    simp [hx, LeanXmss.claimDigestInput, LeanXmss.digestInput, LeanXmss.framedMessage,
      HashSig.littleEndianBytes, HashSig.bigEndianBytes, LeanXmss.context]
  set B := padBlock x with hB
  have hBl : B.length = 136 := by rw [hB, padBlock_short (by omega)]; simp [hxl]
  have c3 : ρ (.c 3) = E.ofLimbs (K.ofLane (littleEndianLane B 4)) (K.ofLane (littleEndianLane B (4 + 1))) := by
    rw [xCells_eq h (by omega) (by omega)]
    simp [Node.LeanXmssClaim.cells, Node.packedClaimCells, ← hx, hxl, rate, ← hB]
  have c4 : ρ (.c 4) = E.ofLimbs (K.ofLane (littleEndianLane B 6)) (K.ofLane (littleEndianLane B (6 + 1))) := by
    rw [xCells_eq h (by omega) (by omega)]
    simp [Node.LeanXmssClaim.cells, Node.packedClaimCells, ← hx, hxl, rate, ← hB]
  rw [placedBytes, c3, c4, toBytes_lanes B (Or.inl rfl) (by omega), toBytes_lanes B (Or.inr rfl) (by omega),
    show 8 * 6 = 32 + 16 by rfl, ← List.drop_drop, ← List.take_add, List.drop_take, List.take_take,
    List.drop_drop, hB, padBlock_short (by omega), List.append_assoc,
    List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  simp only [Fin.val_two, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.min_def]
  rw [hx, LeanXmss.claimDigestInput, LeanXmss.digestInput]
  simp [HashSig.littleEndianBytes, List.take_append_of_le_length]

/-! ## The T cells -/

theorem y_mul_eOfNat (n : ℕ) : wordN 18446744073709551616 * eOfNat n = E.ofLimbs 0 (K.ofBits n) := by
  have hy : wordN 18446744073709551616 = y := by
    rw [wordN, y_eq, show 18446744073709551616 % 2 ^ 64 = 0 by norm_num,
      show 18446744073709551616 / 2 ^ 64 = 1 by norm_num, word, K.ofBits_zero, K.ofBits_one]
  rw [hy, mul_comm, eOfNat_eq_ofLimbs, ofLimbs_mul_y, mul_zero, add_zero]

/-- A T cell `c[1] + y·(type x^24 + BE32(kp) x^32)`: its low limb `c[1]`'s, its high limb the type
and the keypair, when `c[1]`'s high limb is zero. -/
theorem xTcell_limbs {c1 : E} (h1 : c1.limb 1 = 0) (n : ℕ) :
    (c1 + wordN 18446744073709551616 * eOfNat n).limb 0 = c1.limb 0 ∧
      (c1 + wordN 18446744073709551616 * eOfNat n).limb 1 = K.ofBits n := by
  rw [y_mul_eOfNat]
  refine ⟨?_, ?_⟩
  · rw [limb_add]; simp [E.limb]
  · have h1' : c1.c1 = 0 := by simpa [E.limb] using h1
    rw [limb_add]; simp [E.limb, h1']

/-- **A T cell's prefix**: `EP0`, a T cell whose limbs are `EP1`'s and `type x^24 + BE32(kp) x^32`,
and an address word `w2 ‖ w3` are `P ‖ A`. -/
theorem tcell_pre {c0 t a : E} {P : HashSig.PublicParameter} {type kp w2 w3 : ℕ}
    (hty : type < 256) (hkp : kp < 2 ^ 32) (hw2 : w2 < 2 ^ 32) (hw3 : w3 < 2 ^ 32)
    (h0 : cellBytes c0 = (HashSig.littleEndianBytes 18 P).take 16)
    (h1 : K.toBytes (t.limb 0) =
      (HashSig.littleEndianBytes 18 P).drop 16 ++ Sphincs.bigEndian 1 0 ++ List.replicate 5 0)
    (ht : t.limb 1 = K.ofBits (type * 2 ^ 24 + be32 kp))
    (ha : K.toBytes (a.limb 0) = Sphincs.bigEndian 4 w2 ++ Sphincs.bigEndian 4 w3) :
    thPre c0 t a = HashSig.littleEndianBytes 18 P ++
      LeanXmss.addressBytes (LeanXmss.addressFields type kp w2 w3) := by
  refine thPre_xmss (by omega) hkp hw2 hw3 h0 h1 ?_ ha
  have e := toBytes_nodeAddr hty hkp
  rw [show (word (type * 2 ^ 24 + beWordN kp 0 0) 0).limb 0 = K.ofBits (type * 2 ^ 24 + be32 kp) from rfl,
    ← ht] at e
  rw [e, bigEndian_four, bigEndian_three, bigEndian_one]
  simp [Nat.div_eq_of_lt (show type < 16777216 by omega), Nat.div_eq_of_lt (show type < 65536 by omega),
    Nat.div_eq_of_lt (show type < 256 by omega)]

variable {pk : LeanXmss.PublicKey} {m : HashSig.Message} {idx : ℕ}

/-- **A chain step's prefix**: `P` and chain `i`'s step `j` of key `idx`. -/
theorem xTc_pre (h : xCs ρ = Node.LeanXmssClaim.cells (pk, m))
    (hh : ∀ w < 4, ρ (.his w) = eOfNat (idx / 2 ^ (8 * w))) (hidx : idx < 2 ^ 32) {i j : ℕ}
    (hi : i < 256) (hj : j < 256) :
    thPre (ρ (.c 0)) (xTc.eval ρ) (word (chainAddr i j) 0) =
      HashSig.littleEndianBytes 18 pk.fields.parameter ++
        LeanXmss.addressBytes (LeanXmss.addressFields 0 idx i j) := by
  obtain ⟨h0, h1, h1h⟩ := xCells_P h
  have hl := xTcell_limbs h1h (be32 idx)
  have ht : xTc.eval ρ = ρ (.c 1) + wordN 18446744073709551616 * eOfNat (be32 idx) := by
    simp only [xTc, Tm.eval, xKeypair_eval hh hidx]
  refine tcell_pre (type := 0) (by omega) hidx (by omega) (by omega) h0 ?_ ?_ (toBytes_chainAddr hi hj)
  · rw [ht, hl.1]; exact h1
  · rw [ht, hl.2, Nat.zero_mul, Nat.zero_add]

/-- **The one-time key's prefix**: `P` and key `idx`'s `WOTS_PK` address, under an address word
whose low limb is zero (the grid's cell `0`, `y·edges[0]`). -/
theorem xTpk_pre (h : xCs ρ = Node.LeanXmssClaim.cells (pk, m))
    (hh : ∀ w < 4, ρ (.his w) = eOfNat (idx / 2 ^ (8 * w))) (hidx : idx < 2 ^ 32) {a : E}
    (ha : a.limb 0 = 0) :
    thPre (ρ (.c 0)) (xTpk.eval ρ) a =
      HashSig.littleEndianBytes 18 pk.fields.parameter ++
        LeanXmss.addressBytes (LeanXmss.addressFields 1 idx 0 0) := by
  obtain ⟨h0, h1, h1h⟩ := xCells_P h
  have e : eOfNat (be32 idx) + word 16777216 0 = eOfNat (1 * 2 ^ 24 + be32 idx) := by
    rw [word_eOfNat, ← eOfNat_xor, node_const_xor 1 (by omega)]
    rfl
  have hl := xTcell_limbs h1h (1 * 2 ^ 24 + be32 idx)
  have ht : xTpk.eval ρ = ρ (.c 1) + wordN 18446744073709551616 * eOfNat (1 * 2 ^ 24 + be32 idx) := by
    simp only [xTpk, Tm.eval, xKeypair_eval hh hidx, e]
  refine tcell_pre (by omega) hidx (by omega) (by omega) h0 ?_ ?_ (by rw [ha]; rfl)
  · rw [ht, hl.1]; exact h1
  · rw [ht, hl.2]

/-- **A node's prefix**: `P` and node `z`'s `TREE` address at index `j`. -/
theorem xTt_pre (h : xCs ρ = Node.LeanXmssClaim.cells (pk, m)) {z j : ℕ} (hz : z < 256) (hj : j < 2 ^ 32) :
    thPre (ρ (.c 0)) (xTt.eval ρ) (word (z * 2 ^ 24 + be32 j) 0) =
      HashSig.littleEndianBytes 18 pk.fields.parameter ++
        LeanXmss.addressBytes (LeanXmss.addressFields 2 0 z j) := by
  obtain ⟨h0, h1, h1h⟩ := xCells_P h
  have ht0 : (xTt.eval ρ).limb 0 = (ρ (.c 1)).limb 0 := by
    simp only [xTt, Tm.eval, limb_add]
    show _ + K.ofBits 0 = _
    rw [K.ofBits_zero, add_zero]
  have ht1 : (xTt.eval ρ).limb 1 = K.ofBits (2 * 2 ^ 24 + be32 0) := by
    simp only [xTt, Tm.eval, limb_add, h1h, zero_add]
    rfl
  refine tcell_pre (by omega) (by omega) (by omega) hj h0 (by rw [ht0]; exact h1) ht1 (toBytes_nodeAddr hz hj)

/-! ## The one-time key -/

/-- The grid's values, `72` of them. -/
noncomputable def xValues (ρ : XName → E) : List UInt8 :=
  (List.range 72).flatMap (gridValue fun k => (xGrid k).eval ρ)

theorem length_xValues (ρ : XName → E) : (xValues ρ).length = 1296 := by
  simp [xValues, List.length_flatMap, length_gridValue]

/-- **The one-time key's rows, sound**: with the edge `edges[1]` in `K`, the leaf's slot holds the
truncated hash of `EP0`, `tpk` and grid cell `0`'s low limb, then the grid's `72` values. -/
theorem xKey_sound (hs : Cmd.SatList rd ρ xKey) (he : IsInK (ρ (.edge 1))) :
    slotValue (ρ (.cur 0)) (ρ (.cur 1)) =
      kHash (thPre (ρ (.c 0)) (xTpk.eval ρ) ((xGrid 0).eval ρ) ++ xValues ρ) := by
  rw [xKey, Cmd.satList_append] at hs
  obtain ⟨hb, ⟨-, -, hK⟩, -⟩ := hs
  have hG : ∀ k < 17 * 9 / 2 + 7, (xmssKeyCells fun k => (xGrid k).eval ρ).getD k 0 = (xGrid k).eval ρ :=
    fun k hk => getD_map_range _ (by omega)
  have hLin := (keyIns_keyBlock (c0 := .v (.c 0)) (t := xTpk) (state := xS) hG).congr_prev
    (prev' := fun c => (xS (13 * (9 - 1) + c)).eval ρ) fun c _ => rfl
  have h := keyRows_sound (n := 9) (by omega) hG hb (by decide) (by decide) (by decide) hK hLin
  have h81 : ((xGrid 81).eval ρ).limb 1 = K.ofBits 1 := by
    simp only [xGrid, show (81 : ℕ) ≠ 0 by omega, ↓reduceIte, Tm.eval, limb_add]
    rw [show (ρ (.edge 1)).limb 1 = 0 from he, zero_add]
    rfl
  have h82 : (xGrid 82).eval ρ = word 0 (2 ^ 63) := by
    simp only [xGrid, show (82 : ℕ) ≠ 0 by omega, show (82 : ℕ) ≠ 81 by omega, ↓reduceIte, Tm.eval]
    rfl
  have hin := xmssKey_input (st := fun k => (xGrid k).eval ρ) (Tm.eval ρ (.v (.c 0))) (xTpk.eval ρ) h81 h82
  have hl : (thPre (ρ (.c 0)) (xTpk.eval ρ) ((xGrid 0).eval ρ) ++ xValues ρ).length / rate + 1 = 10 := by
    rw [List.length_append, length_thPre, length_xValues]; rfl
  rw [keyHash hin hl] at h
  exact h

/-- **`Th`, truncated, is `kHash` of its input.** -/
theorem kHash_th (P : HashSig.PublicParameter) (A : LeanXmss.AddressFields) (payload : List UInt8) :
    kHash (HashSig.littleEndianBytes 18 P ++ LeanXmss.addressBytes A ++ payload) =
      HashSig.littleEndianBytes 18 (Id.run (LeanXmss.th (m := Id) keccakF1600 P A payload)) :=
  (le18_keccakHash _).symm

/-! ## The path -/

/-- **A node's row**: node `z = 8 w + s` hashes its address's prefix and its two children, the
slot the node below wrote and the sibling, ordered by bit `s - 1` of the arm `b`; below the root
it writes its slot, the root `place_4` into the claim's cells `3` and `4`. -/
theorem xNode_meaning {w b s : ℕ} (h : Cmd.Sat rd ρ (xNode w b s)) :
    (if 8 * w + s = 32 then placedBytes 2 (ρ (.c 3)) (ρ (.c 4))
      else slotValue (ρ (.cur (2 * (8 * w + s)))) (ρ (.cur (2 * (8 * w + s) + 1)))) =
      kstep (thPre (ρ (.c 0)) (xTt.eval ρ) ((xNodeAddr w b s).eval ρ))
        (if b / 2 ^ (s - 1) % 2 = 0 then
          slotValue (ρ (.cur (2 * (8 * w + s) - 2))) (ρ (.cur (2 * (8 * w + s) - 1))) ++
            slotValue (ρ (.sib (2 * (8 * w + s) - 2))) (ρ (.sib (2 * (8 * w + s) - 1)))
        else slotValue (ρ (.sib (2 * (8 * w + s) - 2))) (ρ (.sib (2 * (8 * w + s) - 1))) ++
            slotValue (ρ (.cur (2 * (8 * w + s) - 2))) (ρ (.cur (2 * (8 * w + s) - 1)))) := by
  unfold xNode at h
  dsimp only at h
  split_ifs at h ⊢ <;> (have e := th_two_sat h; exact e)

/-- The leaf index's window `w`, from its four windows. -/
theorem idx_window {k : ℕ → ℕ} (hk : ∀ w < 4, k w < 256) {w : ℕ} (hw : w < 4) :
    (k 0 + 2 ^ 8 * k 1 + 2 ^ 16 * k 2 + 2 ^ 24 * k 3) / 2 ^ (8 * w) % 256 = k w := by
  have := hk 0 (by omega); have := hk 1 (by omega); have := hk 2 (by omega); have := hk 3 (by omega)
  interval_cases w
  · show (k 0 + 256 * k 1 + 65536 * k 2 + 16777216 * k 3) / 1 % 256 = k 0; omega
  · show (k 0 + 256 * k 1 + 65536 * k 2 + 16777216 * k 3) / 256 % 256 = k 1; omega
  · show (k 0 + 256 * k 1 + 65536 * k 2 + 16777216 * k 3) / 65536 % 256 = k 2; omega
  · show (k 0 + 256 * k 1 + 65536 * k 2 + 16777216 * k 3) / 16777216 % 256 = k 3; omega

/-- The path's sibling at level `z`, read off its hinted slot. -/
noncomputable def xPathOf (ρ : XName → E) : Fin LeanXmss.logLifetime → HashSig.Digest :=
  fun z => HashSig.ofLittleEndianBytes 18 (slotValue (ρ (.sib (2 * z.val))) (ρ (.sib (2 * z.val + 1))))

theorem le18_xPathOf (ρ : XName → E) (z : Fin LeanXmss.logLifetime) :
    HashSig.littleEndianBytes 18 (xPathOf ρ z) = slotValue (ρ (.sib (2 * z.val))) (ρ (.sib (2 * z.val + 1))) :=
  HashSig.littleEndianBytes_ofLittleEndianBytes (length_slotValue _ _)

/-- **Node `z + 1`**, in window `z / 8` at `z % 8 + 1`: the tree's hash at its level and index of its
children, ordered by the index's bit `z`. -/
theorem xNode_step (h : xCs ρ = Node.LeanXmssClaim.cells (pk, m)) {k : ℕ → ℕ}
    (hk : ∀ w < 4, k w < 256) (harm : ∀ w < 4, Cmd.SatList rd ρ (xWindowArm w (k w)))
    {idx : ℕ} (hidx : k 0 + 2 ^ 8 * k 1 + 2 ^ 16 * k 2 + 2 ^ 24 * k 3 = idx) {z : ℕ} (hz : z < 32) :
    (if z + 1 = 32 then placedBytes 2 (ρ (.c 3)) (ρ (.c 4))
      else slotValue (ρ (.cur (2 * (z + 1)))) (ρ (.cur (2 * (z + 1) + 1)))) =
    HashSig.littleEndianBytes 18 (Id.run (LeanXmss.Verification.tweakableHash (m := Id) keccakF1600
      pk.fields.parameter (.node (z + 1) (idx / 2 ^ (z + 1)))
      (if idx.testBit z then
        slotValue (ρ (.sib (2 * z))) (ρ (.sib (2 * z + 1))) ++ slotValue (ρ (.cur (2 * z))) (ρ (.cur (2 * z + 1)))
      else slotValue (ρ (.cur (2 * z))) (ρ (.cur (2 * z + 1))) ++
        slotValue (ρ (.sib (2 * z))) (ρ (.sib (2 * z + 1)))))) := by
  have hlt : idx < 2 ^ 32 := by
    have := hk 0 (by omega); have := hk 1 (by omega); have := hk 2 (by omega); have := hk 3 (by omega)
    omega
  have hq : ∀ m', 1 ≤ m' → m' < 4 → ∀ s, 1 ≤ s → s ≤ 8 →
      ρ (.q (8 * (m' - 1) + s - 1)) = word (beWordN (k m') (8 * m') s) 0 :=
    fun m' h1 h4 s hs1 hs8 => xWindowArm_pin (harm m' h4) (by omega) hs1 hs8
  have hw : z / 8 < 4 := by omega
  have hn := xNode_meaning (xWindowArm_node (harm (z / 8) hw) (s := z % 8 + 1) (by omega) (by omega))
  rw [xNodeAddr_eval hk hq hw (by omega) (by omega), hidx,
    show 8 * (z / 8) + (z % 8 + 1) = z + 1 by omega, show z % 8 + 1 - 1 = z % 8 by omega,
    show 2 * (z + 1) - 2 = 2 * z by omega, show 2 * (z + 1) - 1 = 2 * z + 1 by omega,
    xTt_pre h (by omega) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlt)] at hn
  rw [hn]
  have hbit : k (z / 8) / 2 ^ (z % 8) % 2 = 0 ↔ idx.testBit z = false := by
    rw [← idx_window hk hw, hidx, windowBit (by omega), show 8 * (z / 8) + z % 8 = z by omega]
  have hl : ∀ x : List UInt8, x.length = 36 → (HashSig.littleEndianBytes 18 pk.fields.parameter ++
      LeanXmss.addressBytes (LeanXmss.addressFields 2 0 (z + 1) (idx / 2 ^ (z + 1))) ++ x).length < 136 :=
    fun x hx => by simp [hx, HashSig.littleEndianBytes, LeanXmss.addressBytes, HashSig.bigEndianBytes]
  by_cases hb : idx.testBit z
  · have hb' : ¬ (k (z / 8) / 2 ^ (z % 8) % 2 = 0) := by rw [hbit]; simp [hb]
    simp only [hb, hb', ↓reduceIte]
    exact kstep_th _ _ _ rfl (hl _ (by simp))
  · have hb' : k (z / 8) / 2 ^ (z % 8) % 2 = 0 := by rw [hbit]; simpa using hb
    simp only [hb, hb', ↓reduceIte, Bool.false_eq_true]
    exact kstep_th _ _ _ rfl (hl _ (by simp))

/-- **The path, sound**: with the windows' arms `k w` holding (their nodes and their `q` pins),
from the leaf's slot, the nodes fold the leaf into the root the top node writes into the claim's
cells: `LeanXmss.Verification.treeFold` along the leaf index the windows spell, the siblings the
hinted slots. -/
theorem xPath_sound (h : xCs ρ = Node.LeanXmssClaim.cells (pk, m)) {k : ℕ → ℕ}
    (hk : ∀ w < 4, k w < 256) (harm : ∀ w < 4, Cmd.SatList rd ρ (xWindowArm w (k w)))
    {key : LeanXmss.LeafIndex} (hkey : k 0 + 2 ^ 8 * k 1 + 2 ^ 16 * k 2 + 2 ^ 24 * k 3 = key.val)
    {leaf : HashSig.Digest}
    (hleaf : slotValue (ρ (.cur 0)) (ρ (.cur 1)) = HashSig.littleEndianBytes 18 leaf) :
    placedBytes 2 (ρ (.c 3)) (ρ (.c 4)) = HashSig.littleEndianBytes 18
      (Id.run (LeanXmss.Verification.treeFold (m := Id) keccakF1600 pk.fields.parameter key (xPathOf ρ)
        32 leaf)) := by
  have step := fun z (hz : z < 32) => xNode_step h hk harm hkey hz
  have hcur : ∀ z < 32, slotValue (ρ (.cur (2 * z))) (ρ (.cur (2 * z + 1))) =
      HashSig.littleEndianBytes 18 (Id.run (LeanXmss.Verification.treeFold (m := Id) keccakF1600
        pk.fields.parameter key (xPathOf ρ) z leaf)) := by
    intro z hz
    induction z with
    | zero => exact hleaf
    | succ z ih =>
      have e := step z (by omega)
      simp only [show ¬ (z + 1 = 32) by omega, ↓reduceIte] at e
      rw [e]
      refine congrArg (HashSig.littleEndianBytes 18) (Eq.trans ?_ (treeFold_succ pk.fields.parameter key
        (xPathOf ρ) (show z < LeanXmss.logLifetime by show z < 32; omega) leaf).symm)
      simp only [HashSig.OverPermutation.nodePayload, le18_xPathOf]
      rw [ih (by omega)]
      rfl
  have e := step 31 (by omega)
  simp only [show 31 + 1 = 32 from rfl, ↓reduceIte] at e
  rw [e]
  refine congrArg (HashSig.littleEndianBytes 18) (Eq.trans ?_ (treeFold_succ pk.fields.parameter key
    (xPathOf ρ) (show 31 < LeanXmss.logLifetime by show 31 < 32; omega) leaf).symm)
  simp only [HashSig.OverPermutation.nodePayload, le18_xPathOf]
  rw [hcur 31 (by omega)]
  rfl

/-! ## What the check establishes -/

/-- **The claim's cells as its block's lane pairs**: cells `2` to `4` the block's lanes `2` to `7`,
cells `5` to `7` its lanes `10` to `15`. -/
theorem xCells_lanes (h : xCs ρ = Node.LeanXmssClaim.cells (pk, m)) :
    xC2.eval ρ = lanePair (xBlock pk.fields m) 1 ∧ ρ (.c 3) = lanePair (xBlock pk.fields m) 2 ∧
      ρ (.c 4) = lanePair (xBlock pk.fields m) 3 ∧ ρ (.c 5) = lanePair (xBlock pk.fields m) 5 ∧
      ρ (.c 6) = lanePair (xBlock pk.fields m) 6 ∧ ρ (.c 7) = lanePair (xBlock pk.fields m) 7 := by
  have hl : (LeanXmss.claimDigestInput pk.fields m).length < rate := by
    rw [length_claimDigestInput]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (first | rw [xCells_c2 h] | rw [xCells_eq h (by omega) (by omega)]) <;>
    simp [Node.LeanXmssClaim.cells, Node.packedClaimCells, hl, xBlock, lanePair]

theorem wordN_y : wordN 18446744073709551616 = y := by
  rw [wordN, y_eq, show 18446744073709551616 % 2 ^ 64 = 0 by norm_num,
    show 18446744073709551616 / 2 ^ 64 = 1 by norm_num, word, K.ofBits_zero, K.ofBits_one]

/-- The grid's cell `0`, `y·edges[0]`, has a zero low limb when `edges[0]` is in `K`. -/
theorem xGrid0_limb (he : IsInK (ρ (.edge 0))) : ((xGrid 0).eval ρ).limb 0 = 0 := by
  rw [xGrid, ite_eq_left rfl]
  show (wordN 18446744073709551616 * ρ (.edge 0)).limb 0 = 0
  rw [wordN_y, mul_comm, ← ofLimbs_of_isInK he, ofLimbs_mul_y, ofLimbs_limb0]

/-- **A chain's end in the grid**: with the groups' arms holding, the digest `D`'s bytes the arms'
and every chain step's prefix `P` and its address, the grid's value `i` is chain `i`'s end,
recovered from the signature's value at `D`'s digit. -/
theorem xGrid_tip (hgrp : ∀ g < 18, Cmd.SatList rd ρ (lxGroup g (xArm ρ g))) {D : HashSig.Digest}
    (hD : ∀ g < 18, D.toNat / 2 ^ (8 * g) % 256 = xArm ρ g) {P : HashSig.PublicParameter}
    (hpre : ∀ i < 72, ∀ j < 3, chainPre (ρ (.c 0)) (xTc.eval ρ) i j = HashSig.littleEndianBytes 18 P ++
      LeanXmss.addressBytes (LeanXmss.addressFields 0 (xSigOf ρ).leafIndex.val i j))
    (i : LeanXmss.ChainIndex) :
    gridAt xGrid ρ i = HashSig.littleEndianBytes 18 (xmssTip P (xSigOf ρ) D i) := by
  have hi : i.val < 72 := i.isLt
  have hd : (HashSig.digestDigits D i).val = xDigit ρ i := by
    refine (digestDigits_val D hi).trans ?_
    rw [hD _ (by omega)]
    rfl
  rw [xmssTip, LeanXmss.Verification.recoverChain]
  by_cases h3 : xDigit ρ i = 3
  · have hv : (xSigOf ρ).chainValues i = HashSig.ofLittleEndianBytes 18 (gridAt xGrid ρ i) := by
      show HashSig.ofLittleEndianBytes 18 (xChainValue ρ i) = _
      rw [xChainValue, ite_eq_left h3]
    rw [hd, h3, hv]
    exact (HashSig.littleEndianBytes_ofLittleEndianBytes (length_gridValue _ _)).symm
  · have hlt : xDigit ρ i < 3 := by have : xDigit ρ i < 4 := byteDigit_lt _ _; omega
    have hc := (group_eqs (hgrp (i.val / 4) (by omega))).1 (i.val % 4) (Nat.mod_lt _ (by omega))
    rw [show 4 * (i.val / 4) + i.val % 4 = i.val from Nat.div_add_mod _ _] at hc
    have e := xChain_end hlt hc rfl (hpre i.val hi)
    have hv : (xSigOf ρ).chainValues i = HashSig.ofLittleEndianBytes 18
        (slotValue (ρ (.cv i.val (xArm ρ (i.val / 4)) 0)) (ρ (.cv i.val (xArm ρ (i.val / 4)) 1))) := by
      show HashSig.ofLittleEndianBytes 18 (xChainValue ρ i) = _
      rw [xChainValue, ite_eq_right h3]
    rw [hv, hd]
    exact e

theorem flatMap_range_ofFn {β : Type} : ∀ {n : ℕ} (G : ℕ → List β) (F : Fin n → List β),
    (∀ i : Fin n, G i.val = F i) → (List.range n).flatMap G = (List.ofFn F).flatten
  | 0, _, _, _ => rfl
  | n + 1, G, F, h => by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.ofFn_succ, List.flatten_cons]
    exact congrArg₂ (· ++ ·) (h 0) (flatMap_range_ofFn (fun k => G (k + 1)) (fun i => F i.succ) fun i => h i.succ)

theorem flatMap_ofFn {α β : Type} {n : ℕ} (f : Fin n → α) (g : α → List β) :
    (List.ofFn f).flatMap g = (List.ofFn fun i => g (f i)).flatten := by
  rw [List.flatMap_def, List.map_ofFn]
  rfl

/-- **The leaf**: the one-time key's rows, its grid's values the chains' ends `tips`, write the
leaf hash of the ends into the leaf's slot. -/
theorem xLeaf (hk : Cmd.SatList rd ρ xKey) (he0 : IsInK (ρ (.edge 0))) (he1 : IsInK (ρ (.edge 1)))
    (h : xCs ρ = Node.LeanXmssClaim.cells (pk, m)) {key : LeanXmss.LeafIndex}
    (hh : ∀ w < 4, ρ (.his w) = eOfNat (key.val / 2 ^ (8 * w))) {tips : LeanXmss.ChainIndex → HashSig.Digest}
    (htips : ∀ i : LeanXmss.ChainIndex, gridAt xGrid ρ i = HashSig.littleEndianBytes 18 (tips i)) :
    slotValue (ρ (.cur 0)) (ρ (.cur 1)) = HashSig.littleEndianBytes 18
      (Id.run (LeanXmss.Verification.leafHash (m := Id) keccakF1600 pk.fields.parameter key tips)) := by
  have hv : xValues ρ = HashSig.digestsPayload tips :=
    (flatMap_range_ofFn _ _ htips).trans (flatMap_ofFn tips _).symm
  rw [xKey_sound hk he1, xTpk_pre h hh key.isLt (xGrid0_limb he0), hv, kHash_th]
  rfl

theorem le18_inj {a b : HashSig.Digest}
    (h : HashSig.littleEndianBytes 18 a = HashSig.littleEndianBytes 18 b) : a = b := by
  rw [← HashSig.ofLittleEndianBytes_littleEndianBytes_digest a, h,
    HashSig.ofLittleEndianBytes_littleEndianBytes_digest]

/-- **`verify_lean_xmss`'s commands establish `XmssOut`**: the claim at the pointer is the digest of
the cells the check hashes, those cells are a claim's and, when they are a key's and a message's cells, on a memory image's reader and
main's window table, the signature read off the names verifies. -/
theorem xmssRef_out (hs : Cmd.SatList rd ρ xmssRef) :
    XmssOut rd (ρ .signer) (ρ .bb) (xCs ρ) (xSigOf ρ) := by
  rw [xmssRef, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append] at hs
  obtain ⟨⟨⟨hp, hg⟩, hkey⟩, hw⟩ := hs
  rw [xPrologue] at hp
  simp only [Cmd.satList_append] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨hcan, hpcs⟩, hcl⟩, hinK, -⟩, hr0⟩, hr1⟩, hdig, -⟩, -⟩ := hp
  refine ⟨xClaim_sound hcl, xCanon_claim hcan hpcs, fun pk m h hr hb => ?_⟩
  obtain ⟨he0, he1⟩ := hinK
  -- the windows and the leaf index
  rw [Cmd.satList_unroll] at hw
  have hwin := fun w (hw4 : w < 4) => xWindow_arm (hw w (Nat.zero_le _) hw4)
  have hk : ∀ w < 4, xWin ρ w < 256 := fun w hw4 => (hwin w hw4).1
  have harm : ∀ w < 4, Cmd.SatList rd ρ (xWindowArm w (xWin ρ w)) := fun w hw4 => (hwin w hw4).2.2
  have hidx : xIdx ρ < 2 ^ 32 := by
    have := hk 0 (by omega); have := hk 1 (by omega); have := hk 2 (by omega); have := hk 3 (by omega)
    unfold xIdx; omega
  have hkv : (xSigOf ρ).leafIndex.val = xIdx ρ := Nat.mod_eq_of_lt hidx
  have hh : ∀ w < 4, ρ (.his w) = eOfNat (xIdx ρ / 2 ^ (8 * w)) :=
    xHis_eq hk fun w hw4 => xWindowArm_his (harm w hw4)
  have hh' : ∀ w < 4, ρ (.his w) = eOfNat ((xSigOf ρ).leafIndex.val / 2 ^ (8 * w)) := by
    rw [hkv]; exact hh
  have hbyte : ∀ w < 4, byteAt (xIdx ρ) w = xWin ρ w := fun w hw4 => idx_window hk hw4
  -- the groups
  rw [xGroups, Cmd.satList_append, Cmd.satList_unroll] at hg
  obtain ⟨hgm, hd0, hd1, hpt, -⟩ := hg
  have hga := fun g (hg18 : g < 18) => group_arm (hgm g (Nat.zero_le _) hg18)
  have hak : ∀ g < 18, xArm ρ g < 256 := fun g hg18 => (hga g hg18).1
  have hgrp : ∀ g < 18, Cmd.SatList rd ρ (lxGroup g (xArm ρ g)) := fun g hg18 => (hga g hg18).2.2
  have hprod := fun g (hg18 : g < 18) => (group_eqs (hgrp g hg18)).2.1
  have henc := fun g (hg18 : g < 18) => (group_eqs (hgrp g hg18)).2.2
  have hdb := digest_bytes henc hak hd0 hd1
  -- the randomizer's bytes
  obtain ⟨hrg0, hrl0, -⟩ := hr0
  obtain ⟨hrg1, hrl1, -⟩ := hr1
  obtain ⟨hb0, hv0⟩ := byte_value_sound (ρ := ρ) (bb := .v .bb) hr hb hrg0 hrl0
  obtain ⟨hb1, hv1⟩ := byte_value_sound (ρ := ρ) (bb := .v .bb) hr hb hrg1 hrl1
  simp only [Tm.eval, Nat.reduceAdd] at hb0 hv0 hb1 hv1
  have hd1v : xD1.eval ρ = xC2.eval ρ +
      word (logG (ρ (.rand 1)) 256 + 256 * logG (ρ (.rand 2)) 256) 0 := by
    simp only [xD1, Tm.eval, hv0, hv1]
    rw [word_mul_two_pow (s := 8) (by omega), add_assoc, word_eOfNat, word_eOfNat, word_eOfNat,
      add_comm (eOfNat _), eOfNat_add_of_lt (by omega), show 2 ^ 8 * logG (ρ (.rand 2)) 256 +
        logG (ρ (.rand 1)) 256 = logG (ρ (.rand 1)) 256 + 256 * logG (ρ (.rand 2)) 256 by omega]
  have hlb : xLeafBytes.eval ρ = word (2 ^ 56 * xWin ρ 2 + 2 ^ 48 * xWin ρ 3) (2 ^ 8 * xWin ρ 0 + xWin ρ 1) := by
    rw [xLeafBytes_eval hh hidx, hbyte 0 (by omega), hbyte 1 (by omega), hbyte 2 (by omega),
      hbyte 3 (by omega)]
  -- the digest's row
  have hK := hdig.2.2
  simp only [List.map_append, List.map_cons, List.map_nil, Tm.eval, zeroRun, hd1v, hlb] at hK
  obtain ⟨hc2, hc3, hc4, hc5, hc6, hc7⟩ := xCells_lanes h
  have hrow := xmssDigest_row pk.fields m hb0 hb1 (hk 0 (by omega)) (hk 1 (by omega)) (hk 2 (by omega))
    (hk 3 (by omega)) hc2 hc3 hc4 (xmss_frame pk.fields m) hc5 hc6 hc7 hK
  have hfin : (⟨idxOf (xWin ρ 0) (xWin ρ 1) (xWin ρ 2) (xWin ρ 3),
      idxOf_lt (hk 0 (by omega)) (hk 1 (by omega)) (hk 2 (by omega)) (hk 3 (by omega))⟩ :
      LeanXmss.LeafIndex) = (xSigOf ρ).leafIndex := by
    apply Fin.ext
    rw [hkv]
    simp only [idxOf, xIdx]
    ring
  set D := xmssDigest pk.fields.parameter pk.fields.root (xSigOf ρ) m with hDdef
  have hD : HashSig.littleEndianBytes 18 D = (List.range 18).map fun g => UInt8.ofNat (xArm ρ g) := by
    rw [← hdb, hrow, hfin]
    rfl
  have hDg : ∀ g < 18, D.toNat / 2 ^ (8 * g) % 256 = xArm ρ g := by
    intro g hg18
    rw [← le18_byte D hg18, hD]
    simp [List.getD_eq_getElem?_getD, hg18, Nat.mod_eq_of_lt (hak g hg18)]
  -- the codeword
  have hvalid : LeanXmss.Codeword.Valid D := by
    unfold LeanXmss.Codeword.Valid
    rw [digitSum_bytes, Finset.sum_congr rfl fun g hg18 => by rw [hDg g (Finset.mem_range.mp hg18)]]
    exact digit_sum hprod hpt
  -- the chains, the leaf and the path
  have hpre : ∀ i < 72, ∀ j < 3, chainPre (ρ (.c 0)) (xTc.eval ρ) i j =
      HashSig.littleEndianBytes 18 pk.fields.parameter ++
        LeanXmss.addressBytes (LeanXmss.addressFields 0 (xSigOf ρ).leafIndex.val i j) := by
    intro i hi j hj
    rw [hkv]
    exact xTc_pre h hh hidx (by omega) (by omega)
  have hleaf := xLeaf hkey he0 he1 h hh' (xGrid_tip hgrp hDg hpre)
  have hroot := xPath_sound h hk harm (key := (xSigOf ρ).leafIndex) hkv.symm hleaf
  rw [xCells_root h] at hroot
  have hroot' := le18_inj hroot
  refine (xmss_verify_fields_iff pk m (xSigOf ρ)).mpr ⟨hvalid, ?_⟩
  rw [xmssRoot, xmssLeaf, ← hDdef, show (xSigOf ρ).authenticationPath = xPathOf ρ from rfl,
    show LeanXmss.logLifetime = 32 from rfl]
  exact hroot'.symm

end
end LeanVM.Guest.B1.Sig
