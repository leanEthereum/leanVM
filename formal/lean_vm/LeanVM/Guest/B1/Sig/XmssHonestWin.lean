/-
  LeanVM.Guest.B1.Sig.XmssHonestWin

  `verify_lean_xmss`'s four windows at the honest words: the range checks, the dispatches, the
  nodes' rows, the address cells, the `q` pins and the `his` writes.
-/

module

public import LeanVM.Guest.B1.Sig.XmssHonestG
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Value.Tower
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The windows, honestly

`xWindows_holds`: at `xHonest`, with every `g^i` below `256` defined and a signature that verifies,
the four windows' commands hold. Window `w`'s dispatch takes the arm of `e / 2^(8 w) % 256`; its
eight nodes' rows read node `z - 1`'s cells and sibling `z - 1`'s and write node `z`'s, the root's
placed write at byte `8` into the digest input's cells `dg[2]`, `dg[3]`; its address cells are the
arm's constants plus the hinted `q` cells of the windows above (`xh_lxQ`: entry `z` of window `u`'s
part of the leaf index, `indexWord`, is the arm's `be_word`); `his[w]` is as the arm writes it.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Prover
  LeanVM.Guest.Ref LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Verifier
open HashSig LeanXmss

@[expose] public section

/-! ## The `q` cells -/

theorem xh_cellOfBytes_padN (c : List UInt8) : cellOfBytes (padN c 16) = cellOfBytes c := by
  have h := xh_cellOfBytes_cellBytes (cellOfBytes c) (cellOfBytes_limb2 c) []
  rw [List.append_nil, cellBytes_cellOfBytes] at h
  exact h

theorem xh_wordN_beW (v : ℕ) : wordN (beW v) = cellOfBytes (leBytes (beW v) 16) := by
  have h := xh_cellOfBytes_cellBytes (wordN (beW v)) (limb2_wordN _) []
  rw [List.append_nil, cellBytes_wordN (by have := beW_lt v; omega)] at h
  exact h.symm

theorem xh_be_byte (v i : ℕ) (hi : i < 16) :
    ((List.replicate 6 (0 : UInt8) ++ HashSig.bigEndian 4 v).getD i 0).toNat = beW v / 256 ^ i % 256 := by
  have hA : v / 16777216 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have hB : v / 65536 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have hC : v / 256 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have hD : v % 256 < 256 := Nat.mod_lt _ (by norm_num)
  interval_cases i <;> simp [HashSig.bigEndian, Nat.toUInt8, UInt8.toNat_ofNat', beW] <;>
    generalize v / 16777216 % 256 = A at * <;> generalize v / 65536 % 256 = B at * <;>
    generalize v / 256 % 256 = C at * <;> generalize v % 256 = D at * <;> omega

/-- **`indexWord v` is the address word `be_word(v)`**: `BE32(v)` at bits `48` to `80`. -/
theorem xh_indexWord (v : ℕ) : indexWord v = wordN (beW v) := by
  rw [xh_wordN_beW, indexWord, ← xh_cellOfBytes_padN]
  congr 1
  apply List.ext_getElem
  · simp [length_padN]
  · intro i h1 h2
    have hi : i < 16 := by simpa [length_padN] using h1
    simp only [padN, List.getElem_map, List.getElem_range, getElem_leBytes]
    apply UInt8.toNat_inj.mp
    rw [xh_be_byte v i hi, UInt8.toNat_ofNat']

/-- A mask of `k` bits from bit `lo` keeps the number's bits `lo` to `lo + k - 1`. -/
theorem xh_and_mask (n k lo : ℕ) : n &&& (2 ^ k - 1) * 2 ^ lo = n / 2 ^ lo % 2 ^ k * 2 ^ lo := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : lo ≤ i
  · simp only [ge_iff_le, h, decide_true, Bool.true_and, Nat.sub_add_cancel h]
    cases n.testBit i <;> simp
  · simp [h]

/-- The chunks `f u`, for `u` from `1`, each `8 u` long: their length, and the entry `z` of chunk
`u` at `4 u (u - 1) + z - 1`. -/
theorem xh_chunks {α : Type} (f : ℕ → ℕ → α) (d : α) :
    ∀ n : ℕ, (((List.range' 1 n).flatMap fun u ↦ (List.range' 1 (8 * u)).map (f u)).length = 4 * n * (n + 1)) ∧
      ∀ u z : ℕ, 1 ≤ u → u ≤ n → 1 ≤ z → z ≤ 8 * u →
        ((List.range' 1 n).flatMap fun u ↦ (List.range' 1 (8 * u)).map (f u)).getD (4 * u * (u - 1) + z - 1) d =
          f u z
  | 0 => ⟨by simp, fun u z h1 h2 _ _ ↦ by omega⟩
  | n + 1 => by
    obtain ⟨ihl, ihg⟩ := xh_chunks f d n
    have hs : List.range' 1 (n + 1) = List.range' 1 n ++ [n + 1] := by
      rw [List.range'_concat, Nat.one_mul, Nat.add_comm]
    rw [hs, List.flatMap_append, List.flatMap_singleton]
    refine ⟨?_, fun u z h1 h2 hz1 hz2 ↦ ?_⟩
    · simp only [List.length_append, ihl, List.length_map, List.length_range']
      ring
    · by_cases hu : u ≤ n
      · have hlt : 4 * u * (u - 1) + z - 1 <
            ((List.range' 1 n).flatMap fun u ↦ (List.range' 1 (8 * u)).map (f u)).length := by
          rw [ihl]
          obtain ⟨a, rfl⟩ : ∃ a, u = a + 1 := ⟨u - 1, by omega⟩
          have han : a + 1 ≤ n := hu
          have hm : 4 * (a + 1) * (a + 2) ≤ 4 * n * (n + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 han) (by omega)
          have e1 : 4 * (a + 1) * (a + 2) = 4 * (a + 1) * a + 8 * (a + 1) := by ring
          simp only [Nat.add_sub_cancel]
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
        exact ihg u z h1 hu hz1 hz2
      · have hu' : u = n + 1 := by omega
        subst hu'
        have hlen := ihl
        have hge : ((List.range' 1 n).flatMap fun u ↦ (List.range' 1 (8 * u)).map (f u)).length ≤
            4 * (n + 1) * (n + 1 - 1) + z - 1 := by
          rw [ihl]
          have e1 : 4 * (n + 1) * n = 4 * n * (n + 1) := by ring
          simp only [Nat.add_sub_cancel]
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, ihl]
        have : 4 * (n + 1) * (n + 1 - 1) + z - 1 - 4 * n * (n + 1) = z - 1 := by
          simp only [Nat.add_sub_cancel]
          have : 4 * (n + 1) * n = 4 * n * (n + 1) := by ring
          omega
        rw [this]
        simp only [List.getElem?_map]
        rw [List.getElem?_range' (by omega)]
        simp only [Option.map_some, Option.getD_some]
        congr 1
        omega

/-- `b 2^k >> z` for `z ≤ k`. -/
theorem xh_shift {b k z : ℕ} (hz : z ≤ k) : b * 2 ^ k / 2 ^ z = b * 2 ^ (k - z) := by
  rw [show k = (k - z) + z by omega, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity),
    Nat.add_sub_cancel]

section Q

variable {rd : Reader} {p : E} {pk : PublicKey} {e : LeafIndex} {m : Message} {sig : Signature}

/-- **The `q` cells**: window `u`'s cell for node `z`, `1 ≤ z ≤ 8 u`, is the `be_word` its arm
pins. -/
theorem xh_lxQ {u z : ℕ} (hu1 : 1 ≤ u) (hu : u < 4) (hz1 : 1 ≤ z) (hz : z ≤ 8 * u) :
    xHonest rd p pk e m sig (.q (4 * u * (u - 1) + z - 1)) =
      wordN (beW (e.val / 2 ^ (8 * u) % 256 * 2 ^ (8 * u - z))) := by
  have h := (xh_chunks (fun u z ↦ indexWord ((e.val &&& (2 ^ 8 - 1) * 2 ^ (8 * u)) / 2 ^ z)) 0 3).2 u z hu1
    (by omega) hz1 hz
  show (lxQ e.val).getD _ 0 = _
  rw [show lxQ e.val = (List.range' 1 3).flatMap (fun u ↦ (List.range' 1 (8 * u)).map
    fun z ↦ indexWord ((e.val &&& (2 ^ 8 - 1) * 2 ^ (8 * u)) / 2 ^ z)) from rfl, h, xh_indexWord, xh_and_mask]
  rw [xh_shift (by omega)]
  rfl

end Q

/-! ## The index -/

/-- **The index pins**: `his[w]` as arm `e / 2^(8 w) % 256` of window `w` writes it. -/
theorem xh_hisTerm_eval {ρ : XName → E} {idx : ℕ} (hi : idx < 2 ^ 32)
    (hhis : ∀ k, ρ (.his k) = eOfNat (idx / 2 ^ (8 * k))) {w : ℕ} (hw : w < 4) :
    (hisTerm w (idx / 2 ^ (8 * w) % 256)).eval ρ = ρ (.his w) := by
  have hk : idx / 2 ^ (8 * w) % 256 < 256 := Nat.mod_lt _ (by norm_num)
  rw [hhis]
  unfold hisTerm
  split
  · rename_i h3
    subst h3
    simp only [Tm.eval, word_eOfNat]
    rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by norm_num; omega))]
  · have hd : idx / 2 ^ (8 * w) = 2 ^ 8 * (idx / 2 ^ (8 * (w + 1))) + idx / 2 ^ (8 * w) % 256 := by
      rw [show 8 * (w + 1) = 8 * w + 8 by ring, pow_add, ← Nat.div_div_eq_div_mul]
      omega
    have hq : idx / 2 ^ (8 * (w + 1)) < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) hi
    have hmul : eOfNat (idx / 2 ^ (8 * (w + 1))) * word (2 ^ 8) 0 = eOfNat (2 ^ 8 * (idx / 2 ^ (8 * (w + 1)))) := by
      rw [word_eOfNat, mul_comm, eOfNat_two_pow_mul (by omega)]
    split
    · rename_i h0
      simp only [Tm.eval, hhis]
      rw [hmul, hd, h0]
      rfl
    · simp only [Tm.eval, hhis]
      rw [hmul, word_eOfNat, eOfNat_add_of_lt (by omega), ← hd]

/-- **Bit `8 w + j` of the index** is bit `j` of window `w`'s byte. -/
theorem xh_testBit_idx {e b w j : ℕ} (hb : e / 2 ^ (8 * w) % 256 = b) (hj : j < 8) :
    e.testBit (8 * w + j) = true ↔ b / 2 ^ j % 2 = 1 := by
  have h1 : e.testBit (8 * w + j) = (e / 2 ^ (8 * w)).testBit j := by
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  have h2 : (e / 2 ^ (8 * w)).testBit j = b.testBit j := by
    rw [← hb, show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
    simp [hj]
  rw [h1, h2, Nat.testBit_eq_decide_div_mod_eq]
  simp

/-! ## A node's address cell -/

theorem xh_eval_foldl {ρ : XName → E} (f : ℕ → Tm XName) (c : Tm XName) :
    ∀ l : List ℕ, (l.foldl (fun a u ↦ Tm.add a (f u)) c).eval ρ =
      c.eval ρ + (l.map fun u ↦ (f u).eval ρ).sum
  | [] => by simp
  | a :: l => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [xh_eval_foldl f (.add c (f a)) l]
    simp only [Tm.eval]
    ring

theorem xh_sum_range' {M : Type} [AddCommMonoid M] (g : ℕ → M) :
    ∀ n s : ℕ, ((List.range' s n).map g).sum = ∑ u ∈ Finset.Ico s (s + n), g u
  | 0, s => by simp
  | n + 1, s => by
    rw [List.range'_succ, List.map_cons, List.sum_cons, xh_sum_range' g n (s + 1),
      show s + (n + 1) = s + 1 + n by omega,
      Finset.sum_eq_sum_Ico_succ_bot (show s < s + 1 + n by omega)]

theorem xh_node_const_sum {z : ℕ} (hz : z < 256) (v : ℕ) :
    wordN (z * 2 ^ 40 + beW v) = wordN (z * 2 ^ 40) + wordN (beW v) := by
  rw [node_const_xor hz, ← wordN_add, add_comm]

section Path

variable {rd : Reader} {p : E} {pk : PublicKey} {e : LeafIndex} {m : Message} {sig : Signature}

/-- **A node's address cell** in the arm its window takes: the word of `z x^40 + be_word(e >> z)`. -/
theorem xh_nodeAddr {w s : ℕ} (hw : w < 4) (h1 : 1 ≤ s) (h8 : s ≤ 8) :
    (xNodeAddr w (e.val / 2 ^ (8 * w) % 256) s).eval (xHonest rd p pk e m sig) =
      wordN ((8 * w + s) * 2 ^ 40 + beW (e.val / 2 ^ (8 * w + s))) := by
  have hk : ∀ u < 4, e.val / 2 ^ (8 * u) % 256 < 256 := fun _ _ ↦ Nat.mod_lt _ (by norm_num)
  have hz : 8 * w + s < 256 := by omega
  have he : e.val = e.val / 2 ^ (8 * 0) % 256 + 2 ^ 8 * (e.val / 2 ^ (8 * 1) % 256) +
      2 ^ 16 * (e.val / 2 ^ (8 * 2) % 256) + 2 ^ 24 * (e.val / 2 ^ (8 * 3) % 256) := by
    have : e.val < 2 ^ 32 := e.isLt
    omega
  rw [xNodeAddr, xh_eval_foldl (fun u ↦ .v (.q (4 * u * (u - 1) + (8 * w + s) - 1)))
    (.add (cn ((8 * w + s) * 2 ^ 40)) (cn (beW3 (e.val / 2 ^ (8 * w) % 256 / 2 ^ s))))
    (List.range' (w + 1) (4 - (w + 1)))]
  rw [xh_sum_range', show w + 1 + (4 - (w + 1)) = 4 by omega]
  have := nodeAddr_word (b := fun u ↦ e.val / 2 ^ (8 * u) % 256) hk hw h8
    (q := fun u ↦ xHonest rd p pk e m sig (.q (4 * u * (u - 1) + (8 * w + s) - 1)))
    (fun u hu1 hu2 ↦ xh_lxQ (by omega) hu2 (by omega) (by omega))
  rw [← he] at this
  simp only [Tm.eval, show beW3 = beW from rfl]
  rw [xh_node_const_sum hz]
  rw [xh_node_const_sum hz] at this
  exact this

end Path

/-! ## The hint's cells -/

section Hint

variable {ρ : XName → E} {h : Hint} {rn : ℕ}

/-- **The digest input's cells `dg[2]`, `dg[3]`** hold the key's `P[12..20]` and the root. -/
theorem xh_dg23 (hw : h.Words (fun i ↦ ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok) :
    (xDg2).eval ρ = cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0 ∧
      (xDg3).eval ρ = cellOf h.l1 (h.rt + 2 ^ 32 * 1701581312) := by
  have e34 : ρ (.h 3) + word (2 ^ 32) 0 * ρ (.h 4) = word (h.p 3 + 2 ^ 32 * h.p 4) 0 :=
    hw.pack_p ho (i := 3) (j := 4) (by decide) (by decide)
  have hf : wordN (guest_const% LX_FRAME0) = word (2 ^ 32 * 1701581312) 0 := by
    rw [← word_eq_wordN (by norm_num)]
    norm_num
  have h5 : ρ (.h 5) + word (2 ^ 32 * 1701581312) 0 = word (h.rt + 2 ^ 32 * 1701581312) 0 := by
    rw [show ρ (.h 5) = word h.rt 0 from hw.rt, word_add_word, Nat.xor_comm h.rt,
      two_pow_mul_xor ho.rt, Nat.xor_self, Nat.add_comm]
  constructor
  · simp only [xDg2, xQ, xh, xPow, kn, Tm.eval]
    rw [e34, show ρ (.h 6) = word h.l0 0 from hw.l0, ← y_word, pack_y]
  · simp only [xDg3, xh, Tm.eval]
    rw [hf, h5, show ρ (.h 7) = word h.l1 0 from hw.l1, ← y_word, pack_y]

theorem xh_cellOf_limb2 (a b : ℕ) : (cellOf a b).limb 2 = 0 := rfl

/-- **The root**: the placed write at byte `8` of `dg[2]`, `dg[3]` holds the claim's root. -/
theorem xh_root (hw : h.Words (fun i ↦ ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok) :
    placedBytes 4 [(xDg2).eval ρ, (xDg3).eval ρ] = h.rootBytes := by
  have p : ∀ i < 5, h.p i < 2 ^ 32 := ho.p
  obtain ⟨d2, d3⟩ := xh_dg23 hw ho
  have hrt := ho.rt
  have hb : h.rt + 2 ^ 32 * 1701581312 < 2 ^ 64 := by omega
  have hb0 : h.p 3 + 2 ^ 32 * h.p 4 < 2 ^ 64 := by
    have := p 3 (by decide); have := p 4 (by decide); omega
  have hc : cellsBytes [cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0, cellOf h.l1 (h.rt + 2 ^ 32 * 1701581312)] =
      leBytes (h.p 3 + 2 ^ 32 * h.p 4) 8 ++ (h.rootBytes ++ leBytes 1701581312 4) := by
    simp only [cellsBytes_cons, cellsBytes_nil, cellBytes_cellOf hb0 ho.l0, cellBytes_cellOf ho.l1 hb,
      leBytes_pack32 hrt, List.append_nil, Hint.rootBytes, List.append_assoc]
  rw [d2, d3, placedBytes_cellBytes, hc, show 2 * (4 : Fin 8).val = 8 from rfl,
    List.drop_left' (by simp)]
  exact List.take_left' (by simp [Hint.rootBytes, keccakValueBytes])

end Hint

/-! ## A node's row -/

section Node

variable {rd : Reader} {p : E} {pk : PublicKey} {e : LeafIndex} {m : Message} {sig : Signature}

theorem xh_cur_pair (z : ℕ) :
    [xHonest rd p pk e m sig (.cur (2 * z)), xHonest rd p pk e m sig (.cur (2 * z + 1))] =
      bytesCells (xdNode pk e m sig z) := by
  show [(bytesCells (xdNode pk e m sig (2 * z / 2))).getD (2 * z % 2) 0,
    (bytesCells (xdNode pk e m sig ((2 * z + 1) / 2))).getD ((2 * z + 1) % 2) 0] = _
  rw [show 2 * z / 2 = z by omega, show (2 * z + 1) / 2 = z by omega, show 2 * z % 2 = 0 by omega,
    show (2 * z + 1) % 2 = 1 by omega]
  rfl

theorem xh_sib_pair (z : ℕ) :
    [xHonest rd p pk e m sig (.sib (2 * z)), xHonest rd p pk e m sig (.sib (2 * z + 1))] =
      bytesCells (xdSib sig z) := by
  show [(bytesCells (xdSib sig (2 * z / 2))).getD (2 * z % 2) 0,
    (bytesCells (xdSib sig ((2 * z + 1) / 2))).getD ((2 * z + 1) % 2) 0] = _
  rw [show 2 * z / 2 = z by omega, show (2 * z + 1) / 2 = z by omega, show 2 * z % 2 = 0 by omega,
    show (2 * z + 1) % 2 = 1 by omega]
  rfl

theorem length_xdNode (z : ℕ) : (xdNode pk e m sig z).length = 20 := by
  cases z with
  | zero => exact length_kHash _
  | succ z => exact length_kstep _ _

/-- **Node `z + 1`** is the step over its prefix of node `z` and sibling `z`, in the order bit `z`
of the index gives. -/
theorem xdNode_succ (z : ℕ) :
    xdNode pk e m sig (z + 1) = kstep (xNodePre (xdP pk) e.val (z + 1))
      (if e.val.testBit z then xdSib sig z ++ xdNode pk e m sig z else xdNode pk e m sig z ++ xdSib sig z) := rfl

/-- A pair of cells, the cells of a value of twenty bytes: its slot. -/
theorem xh_pair_slot {x0 x1 : E} {X : List UInt8} (h : [x0, x1] = bytesCells X) (hX : X.length = 20) :
    SlotTail x1 ∧ slotValue x0 x1 = X ∧ x0.limb 2 = 0 ∧ x1.limb 2 = 0 := by
  have h1 : x1 = (bytesCells X).getD 1 0 := by
    have := congrArg (fun l ↦ l.getD 1 0) h
    simpa using this
  have h0 : x0 = (bytesCells X).getD 0 0 := by
    have := congrArg (fun l ↦ l.getD 0 0) h
    simpa using this
  refine ⟨h1 ▸ slotTail_bytesCells X, ?_, h0 ▸ bytesCells_limb2' X 0, h1 ▸ bytesCells_limb2' X 1⟩
  rw [slotValue, h, placedBytes_bytesCells hX]

/-- **A node's row holds** at the cells of its two values and the cells its output is placed in. -/
theorem xh_thNode {a x0 x1 y0 y1 : Tm XName} {outs : List (Tm XName)} {pl z : ℕ} {X Y : List UInt8}
    (hz : z < 256)
    (ha : a.eval (xHonest rd p pk e m sig) = wordN (z * 2 ^ 40 + beW (e.val / 2 ^ z)))
    (hl : [x0.eval (xHonest rd p pk e m sig), x1.eval (xHonest rd p pk e m sig)] = bytesCells X)
    (hr : [y0.eval (xHonest rd p pk e m sig), y1.eval (xHonest rd p pk e m sig)] = bytesCells Y)
    (hX : X.length = 20) (hY : Y.length = 20) (hlen : outs.length = placedCells (placeAt pl))
    (hlimb : ∀ x ∈ outs.map (Tm.eval (xHonest rd p pk e m sig)), x.limb 2 = 0)
    (hout : placedBytes (placeAt pl) (outs.map (Tm.eval (xHonest rd p pk e m sig))) =
      kstep (xNodePre (xdP pk) e.val z) (X ++ Y)) :
    (thNode xC0 xTt a [x0, x1] [y0, y1] outs pl).Sat rd (xHonest rd p pk e m sig) := by
  obtain ⟨tx, vx, lx0, lx1⟩ := xh_pair_slot hl hX
  obtain ⟨ty, vy, ly0, ly1⟩ := xh_pair_slot hr hY
  have hw := xdHint_words (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig)
  have ho := xdHint_ok (pk := pk) (m := m)
  have hpre := xh_node_pre hw ho hz ha
  rw [xdHint_pBytes] at hpre
  have hn : ((wordN (z * 2 ^ 40 + beW (e.val / 2 ^ z))).limb 1).lane >>> 16 = 0 :=
    wordN_limb1_shr16 (node_lt hz _)
  have hxc0 : ((xC0 : Tm XName).eval (xHonest rd p pk e m sig)).limb 2 = 0 := by
    rw [xh_xC0_cell hw ho]; rfl
  have hxt : ((xTt : Tm XName).eval (xHonest rd p pk e m sig)).limb 2 = 0 := by
    rw [xh_xTt_word hw ho]; rfl
  refine thNode_sat_of (by rw [ha]; exact hn) (by exact tx) ty hlen ?_ ?_ hlimb
  · rw [vx, vy, hpre]
    exact hout
  · refine thWords_tops hxc0 hxt (by rw [ha]; exact limb2_wordN _) rfl rfl rfl lx0 lx1 ly0 ly1

theorem placeAt_zero' : placeAt 0 = 0 := rfl

theorem placeAt_eight' : placeAt 8 = 4 := rfl

/-- **Node `8 w + s`'s row holds** in the arm window `w` takes. -/
theorem xh_node_cmd (hv : verifyWithKeccak pk e m sig = true) {w s : ℕ} (hw : w < 4) (h1 : 1 ≤ s)
    (h8 : s ≤ 8) :
    Cmd.Sat rd (xHonest rd p pk e m sig) (xNodeCmd w (e.val / 2 ^ (8 * w) % 256) s) := by
  obtain ⟨u, hu⟩ : ∃ u, 8 * w + s = u + 1 := ⟨8 * w + s - 1, by omega⟩
  have hu32 : u < 32 := by omega
  have haddr := xh_nodeAddr (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig) hw h1 h8
  rw [hu] at haddr
  have hbit : e.val.testBit u = true ↔ e.val / 2 ^ (8 * w) % 256 / 2 ^ (s - 1) % 2 = 1 := by
    have := xh_testBit_idx (e := e.val) (b := e.val / 2 ^ (8 * w) % 256) (w := w) (j := s - 1) rfl
      (by omega)
    rw [show 8 * w + (s - 1) = u by omega] at this
    exact this
  have hw4 := xdHint_words (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig)
  have ho := xdHint_ok (pk := pk) (m := m)
  have hX : (xdNode pk e m sig u).length = 20 := length_xdNode u
  have hS := length_xdSib sig hu32
  have hout : u + 1 < 32 → placedBytes (placeAt 0)
      (([.v (.cur (2 * (u + 1))), .v (.cur (2 * (u + 1) + 1))] : List (Tm XName)).map
        (Tm.eval (xHonest rd p pk e m sig))) = xdNode pk e m sig (u + 1) := fun _ ↦ by
    simp only [List.map, Tm.eval]
    rw [xh_cur_pair, placeAt_zero']
    exact placedBytes_bytesCells (length_xdNode _)
  have hroot : u + 1 = 32 → placedBytes (placeAt 8)
      (([xDg2, xDg3] : List (Tm XName)).map (Tm.eval (xHonest rd p pk e m sig))) =
        xdNode pk e m sig (u + 1) := fun h32 ↦ by
    simp only [List.map]
    rw [placeAt_eight', xh_root hw4 ho, xdHint_rootBytes, h32, (xd_check pk e m sig hv).2]
  have hlimb : u + 1 = 32 → ∀ x ∈ ([xDg2, xDg3] : List (Tm XName)).map
      (Tm.eval (xHonest rd p pk e m sig)), x.limb 2 = 0 := fun _ x hx ↦ by
    obtain ⟨d2, d3⟩ := xh_dg23 hw4 ho
    simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [d2]; rfl
    · rw [d3]; rfl
  have hlimb' : ∀ x ∈ ([.v (.cur (2 * (u + 1))), .v (.cur (2 * (u + 1) + 1))] : List (Tm XName)).map
      (Tm.eval (xHonest rd p pk e m sig)), x.limb 2 = 0 := fun x hx ↦ by
    simp only [List.map, List.mem_cons, List.not_mem_nil, or_false, Tm.eval] at hx
    rcases hx with rfl | rfl
    · exact bytesCells_limb2' (xdNode pk e m sig (2 * (u + 1) / 2)) (2 * (u + 1) % 2)
    · exact bytesCells_limb2' (xdNode pk e m sig ((2 * (u + 1) + 1) / 2)) ((2 * (u + 1) + 1) % 2)
  have hlen0 : ([.v (.cur (2 * (u + 1))), .v (.cur (2 * (u + 1) + 1))] : List (Tm XName)).length =
      placedCells (placeAt 0) := by
    simp [placedCells, placeAt, keccakValueBytes]
  have hlen8 : ([xDg2, xDg3] : List (Tm XName)).length = placedCells (placeAt 8) := by
    simp [placedCells, placeAt, keccakValueBytes]
  have hn1 := xdNode_succ (pk := pk) (e := e) (m := m) (sig := sig) u
  have hz : u + 1 < 256 := by omega
  simp only [xNodeCmd]
  rw [hu]
  simp only [show 2 * (u + 1) - 2 = 2 * u by omega, show 2 * (u + 1) - 1 = 2 * u + 1 by omega]
  by_cases h32 : u + 1 = 32
  · by_cases hb : e.val / 2 ^ (8 * w) % 256 / 2 ^ (s - 1) % 2 = 0
    · have hnb : ¬ e.val.testBit u = true := fun t ↦ by have := hbit.mp t; omega
      simp only [h32, hb, ↓reduceIte]
      exact xh_thNode hz haddr (xh_cur_pair u) (xh_sib_pair u) hX hS hlen8 (hlimb h32)
        ((hroot h32).trans (by rw [hn1]; simp [hnb]))
    · have hnb : e.val.testBit u = true := hbit.mpr (by omega)
      simp only [h32, hb, ↓reduceIte]
      exact xh_thNode hz haddr (xh_sib_pair u) (xh_cur_pair u) hS hX hlen8 (hlimb h32)
        ((hroot h32).trans (by rw [hn1]; simp [hnb]))
  · by_cases hb : e.val / 2 ^ (8 * w) % 256 / 2 ^ (s - 1) % 2 = 0
    · have hnb : ¬ e.val.testBit u = true := fun t ↦ by have := hbit.mp t; omega
      simp only [h32, hb, ↓reduceIte]
      exact xh_thNode hz haddr (xh_cur_pair u) (xh_sib_pair u) hX hS hlen0 hlimb'
        ((hout (by omega)).trans (by rw [hn1]; simp [hnb]))
    · have hnb : e.val.testBit u = true := hbit.mpr (by omega)
      simp only [h32, hb, ↓reduceIte]
      exact xh_thNode hz haddr (xh_sib_pair u) (xh_cur_pair u) hS hX hlen0 hlimb'
        ((hout (by omega)).trans (by rw [hn1]; simp [hnb]))

end Node

/-! ## The windows -/

section Windows

variable {rd : Reader} {p : E} {pk : PublicKey} {e : LeafIndex} {m : Message} {sig : Signature}

/-- **Arm `e / 2^(8 w) % 256` of window `w` holds**: its eight nodes, its `q` pins, its `his` write. -/
theorem xh_arm (hv : verifyWithKeccak pk e m sig = true) {w : ℕ} (hw : w < 4) :
    Cmd.SatList rd (xHonest rd p pk e m sig) (xWindowArm w (e.val / 2 ^ (8 * w) % 256)) := by
  rw [xWindowArm, Cmd.satList_append, lxLevels, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨⟨fun s h1 h9 ↦ ⟨xh_node_cmd hv hw h1 (by omega), trivial⟩, ?_⟩, ?_⟩
  · by_cases h0 : w = 0
    · simp only [h0, ↓reduceIte]
      trivial
    · simp only [h0, ↓reduceIte, Cmd.satList_unroll]
      intro z hz1 hz2
      exact ⟨xh_lxQ (by omega) hw (by omega) (by omega), trivial⟩
  · refine ⟨?_, trivial⟩
    exact (xh_hisTerm_eval e.isLt (fun k ↦ by rw [← word_eOfNat]; rfl) hw).symm

/-- **The four windows hold at the honest words**: each window's range check and dispatch. -/
theorem xWindows_holds (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true)
    (hv : verifyWithKeccak pk e m sig = true) :
    Cmd.SatList rd (xHonest rd p pk e m sig) (unroll 0 4 xWindow) := by
  rw [Cmd.satList_unroll]
  intro w _ hw
  refine ⟨xh_windowRange hm w, ?_, trivial⟩
  have hb : e.val / 2 ^ (8 * w) % 256 < 256 := Nat.mod_lt _ (by norm_num)
  refine (Cmd.satArms_iff 0 _).mpr ⟨e.val / 2 ^ (8 * w) % 256, by simpa using hb, ?_, ?_⟩
  · show gen ^ (e.val / 2 ^ (8 * w) % 256) = ofK (addressOfIndex (0 + e.val / 2 ^ (8 * w) % 256))
    rw [Nat.zero_add, gen_pow_eq_ofK]
  · simpa using xh_arm hv hw

end Windows

end
end LeanVM.Guest.B1.Sig
