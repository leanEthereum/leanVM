/-
  LeanVM.Guest.B1.Sig.XmssSoundK

  leanXMSS's one-time key: the thirteen blocks of `stream_hash` leave, in `cur[0..2]`, the leaf
  `kHash (P ‖ address 0 0 1 e ‖ chain ends)`.
-/

module

public import LeanVM.Guest.B1.Sig.XmssRef
public import LeanVM.Guest.B1.Sig.Addr
public import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Value.Tower
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The one-time key

`xKey` is `stream_hash` over the claim's cell `EP0` (`P[0..16]`), the key's T cell `tpk` and the key
pair's cell `kp`. Its input is `P ‖ address 0 0 1 e` (`xKey_pre`: the cells are `P`'s sixteen
bytes, `P`'s last four with the type and the index's high bytes, and the index's low bytes) and the
eighty chain ends: the first two in the value slots (`ρ (.vals _)`), the rest in the grid, whose
last cell holds the padding's `0x01` in its high limb (`xGrid_last`). `xKey_sound`: the output
cells hold the `kHash` of that input.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.Verifier
open LeanVM.Guest.Core LeanVM.Guest.Ref HashSig

@[expose] public section

/-! ## The cells -/

variable {ρ : XName → E} {h : Hint} {r : E} {rn e : ℕ}

/-- `x^s` as a word, `s < 64`. -/
private theorem word_two_pow_eq_gen {s : ℕ} (hs : s < 64) : word (2 ^ s) 0 = gen ^ s := by
  rw [word_eq_eOfNat, gen_pow_eq_eOfNat hs]

/-- The prefix `P`'s first sixteen bytes are `EP0`'s. -/
theorem xKeyC0_bytes (ho : h.Ok) (hw : h.Words (fun i ↦ ρ (.h i)) r rn) :
    cellBytes ((xC0 : Tm XName).eval ρ) = h.pBytes.take 16 := by
  have e1 : ρ (.h 0) + word (2 ^ 32) 0 * ρ (.h 1) = word (h.p 0 + 2 ^ 32 * h.p 1) 0 :=
    hw.pack_p ho (i := 0) (j := 1) (by decide) (by decide)
  have e2 : ρ (.h 2) + word (2 ^ 32) 0 * ρ (.h 3) = word (h.p 2 + 2 ^ 32 * h.p 3) 0 :=
    hw.pack_p ho (i := 2) (j := 3) (by decide) (by decide)
  have p : ∀ i < 5, h.p i < 2 ^ 32 := ho.p
  have hc : (xC0 : Tm XName).eval ρ = cellOf (h.p 0 + 2 ^ 32 * h.p 1) (h.p 2 + 2 ^ 32 * h.p 3) := by
    simp only [xC0, xh, xPow, kn, Tm.eval]
    rw [e1, e2, ← y_word, pack_y]
  have b1 : h.p 0 + 2 ^ 32 * h.p 1 < 2 ^ 64 := by have := p 0 (by decide); have := p 1 (by decide); omega
  have b2 : h.p 2 + 2 ^ 32 * h.p 3 < 2 ^ 64 := by have := p 2 (by decide); have := p 3 (by decide); omega
  rw [hc, cellBytes_cellOf b1 b2, leBytes_pack32 (p 0 (by decide)), leBytes_pack32 (p 2 (by decide)),
    Hint.pBytes, show ∀ A B C D E : List UInt8, A ++ B ++ C ++ D ++ E = (A ++ B ++ C ++ D) ++ E from
      fun _ _ _ _ _ ↦ rfl, List.take_left' (by simp)]
  simp only [List.append_assoc]

/-- `P`'s last four bytes. -/
private theorem pBytes_drop (h : Hint) : h.pBytes.drop 16 = leBytes (h.p 4) 4 := by
  rw [Hint.pBytes, List.drop_left' (by simp)]

/-- The index's bytes as the guest's `his` cells give them: `b3 = his[3]`, `b2 = his[2] + x^8 his[3]`. -/
theorem xB_eval {he : e < 2 ^ 32} (hhis : ∀ k < 4, ρ (.his k) = word (e / 2 ^ (8 * k)) 0) :
    (xB 3 : Tm XName).eval ρ = word (e / 2 ^ 24 % 256) 0 ∧
      (xB 2 : Tm XName).eval ρ = word (e / 2 ^ 16 % 256) 0 := by
  have h3 : ρ (.his 3) = word (e / 2 ^ 24) 0 := hhis 3 (by decide)
  have h2 : ρ (.his 2) = word (e / 2 ^ 16) 0 := hhis 2 (by decide)
  have hlt : e / 2 ^ 24 < 256 := by omega
  constructor
  · simp only [xB, ↓reduceIte, xHis, Tm.eval, h3, Nat.mod_eq_of_lt hlt]
  · simp only [xB, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, xHis, xPow, kn, Tm.eval, h2, h3,
      word_two_pow_eq_gen (s := 8) (by norm_num)]
    have := byte_word (x := e / 2 ^ 16) (by omega)
    rw [Nat.div_div_eq_div_mul] at this
    exact this

/-- **The key's T cell**: `tpk = tc + LX_LEAF_TYPE` is the word of `P`'s last four bytes, the leaf
type (`1`) and the index's second and third bytes. -/
theorem xTpk_word (ho : h.Ok) (hw : h.Words (fun i ↦ ρ (.h i)) r rn) (he : e < 2 ^ 32)
    (hhis : ∀ k < 4, ρ (.his k) = word (e / 2 ^ (8 * k)) 0) :
    (xTpk : Tm XName).eval ρ =
      wordN (h.p 4 + 2 ^ 104 * 1 + 2 ^ 112 * (e / 2 ^ 24 % 256) + 2 ^ 120 * (e / 2 ^ 16 % 256)) := by
  obtain ⟨hb3, hb2⟩ := xB_eval (he := he) hhis
  have p4 : h.p 4 < 2 ^ 32 := ho.p 4 (by decide)
  have hp4 : ρ (.h 4) = word (h.p 4) 0 := hw.p 4 (by decide)
  have htc : (xTc : Tm XName).eval ρ =
      wordN (h.p 4 + 2 ^ 112 * (e / 2 ^ 24 % 256) + 2 ^ 120 * (e / 2 ^ 16 % 256)) := by
    simp only [xTc, xh, yT, Tm.eval, hb3, hb2, hp4, xPow, kn,
      word_two_pow_eq_gen (s := 48) (by norm_num), word_two_pow_eq_gen (s := 8) (by norm_num)]
    rw [← y_word, ← tc_word (by omega) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)),
      show gen ^ 56 = gen ^ 8 * gen ^ 48 by rw [← pow_add]]
    refine congrArg _ (congrArg _ ?_)
    ring
  have hty : (cn (guest_const% LX_LEAF_TYPE) : Tm XName).eval ρ = tType 1 := by
    simp only [Tm.eval, tType, word_two_eq_wordN (a := 0) (b := 1 * 2 ^ 40) (by norm_num)]
    norm_num
  show (xTc : Tm XName).eval ρ + (cn (guest_const% LX_LEAF_TYPE) : Tm XName).eval ρ = _
  rw [htc, hty]
  exact tpk_word p4 (by norm_num)

/-- **The key pair's cell**: `kp` is the word of the index's low two bytes. -/
theorem xKeyKp_word (he : e < 2 ^ 32) (hhis : ∀ k < 4, ρ (.his k) = word (e / 2 ^ (8 * k)) 0) :
    (xKp : Tm XName).eval ρ = wordN (kpNum e) := by
  have := kp_word he (his := fun k ↦ word (e / 2 ^ (8 * k)) 0) fun k ↦ rfl
  rw [← this]
  simp only [xKp, xB, show (1 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 3 by decide, ↓reduceIte, xHis, xPow, kn,
    Tm.eval, hhis 0 (by decide), hhis 1 (by decide), hhis 2 (by decide), word_two_pow_eq_gen (s := 8) (by norm_num)]
  exact congrArg _ (mul_comm _ _)

/-- **The key's row prefix**: `P ‖ address 0 0 1 e`. -/
theorem xKey_pre (ho : h.Ok) (hw : h.Words (fun i ↦ ρ (.h i)) r rn) (he : e < 2 ^ 32)
    (hhis : ∀ k < 4, ρ (.his k) = word (e / 2 ^ (8 * k)) 0) :
    thPre ((xC0 : Tm XName).eval ρ) ((xTpk : Tm XName).eval ρ) ((xKp : Tm XName).eval ρ) =
      h.pBytes ++ address 0 0 1 e := by
  have p4 : h.p 4 < 2 ^ 32 := ho.p 4 (by decide)
  exact thPre_address (xKeyC0_bytes ho hw)
    (tcell_thPre (pBytes_drop h) p4 (by norm_num) (xTpk_word ho hw he hhis))
    (kpAddr_bytes (xKeyKp_word he hhis))

/-! ## The grid -/

/-- **The grid's last cell**: `edge[0] + y (edge[1] + x^16)` holds `edge[0]` and `edge[1]` with the
padding's `0x01` at byte `2` of its high limb. -/
theorem xGrid_last {g0 g1 : ℕ} (hg1 : g1 < 2 ^ 16) (h0 : ρ (.edge 0) = word g0 0)
    (h1 : ρ (.edge 1) = word g1 0) :
    (xGrid 98 : Tm XName).eval ρ = cellOf g0 (g1 + 2 ^ 16) := by
  have hx : (xGrid 98 : Tm XName) = .add (xEdge 0) (.mul yT (.add (xEdge 1) (xPow 16))) := by
    simp only [xGrid, gridStart]
    rfl
  rw [hx]
  simp only [Tm.eval, h0, h1, word_add_word, Nat.xor_zero]
  have hxor : g1 ^^^ 2 ^ 16 = g1 + 2 ^ 16 := by
    rw [Nat.xor_comm, show (2 : ℕ) ^ 16 = 2 ^ 16 * 1 by norm_num, two_pow_mul_xor hg1, Nat.add_comm]
  rw [← y_word, hxor, pack_y]

/-- `gridValue` reads only the cells it holds. -/
theorem gridValue_congr {st st' : ℕ → E} {i : ℕ}
    (h : ∀ k < (42 + 20 * i) / 16 - gridStart + placedCells (gridPlace i), st k = st' k) :
    gridValue st i = gridValue st' i := by
  unfold gridValue
  congr 1
  refine List.map_congr_left fun k hk ↦ h _ ?_
  have := List.mem_range.mp hk
  omega

/-- **The grid's trailing bytes**: the last cell's bytes from byte `10` are `0x01` and zeros. -/
theorem xGrid_tail {g0 g1 : ℕ} (hg0 : g0 < 2 ^ 64) (hg1 : g1 < 2 ^ 16) (h0 : ρ (.edge 0) = word g0 0)
    (h1 : ρ (.edge 1) = word g1 0) :
    (cellBytes ((xGrid 98 : Tm XName).eval ρ)).drop 10 = 1 :: List.replicate 5 0 := by
  have hl : leBytes (g1 + 2 ^ 16) 8 = leBytes g1 2 ++ leBytes 1 6 := by
    have := leBytes_add_mul g1 1 2 6 (by norm_num; omega)
    simpa using this
  rw [xGrid_last hg1 h0 h1, cellBytes_cellOf hg0 (by omega), hl,
    List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append, length_leBytes,
    show 10 - 8 = 2 from rfl, List.drop_left' (by simp)]
  decide

/-! ## The key's value -/

/-- The first two of `n + 2` pieces, then the rest. -/
theorem flatten_ofFn_split (f : ℕ → List UInt8) (n : ℕ) :
    (List.ofFn fun i : Fin (n + 2) ↦ f i).flatten =
      f 0 ++ f 1 ++ (List.range n).flatMap fun j ↦ f (j + 2) := by
  rw [List.ofFn_succ, List.ofFn_succ]
  have : (List.ofFn fun i : Fin n ↦ f (i.val + 2)) = (List.range n).map fun j ↦ f (j + 2) := by
    apply List.ext_getElem <;> simp
  simp only [Fin.val_zero, Fin.val_succ, List.flatten_cons, Nat.zero_add, List.append_assoc]
  rw [this]
  rfl

/-- **The one-time key**: when the commands of `xKey` hold, the leaf (`cur[0..2]`, at byte `0`) is
the `kHash` of `P ‖ address 0 0 1 e` and the eighty chain ends `ends`, the first two in the value
slots, the others the grid's values, `xLeafPre P e` being `P ‖ address 0 0 1 e`. -/
theorem xKey_sound {rd : Reader} {g0 g1 : ℕ} (ho : h.Ok) (hw : h.Words (fun i ↦ ρ (.h i)) r rn)
    (he : e < 2 ^ 32) (hhis : ∀ k < 4, ρ (.his k) = word (e / 2 ^ (8 * k)) 0) (hg0 : g0 < 2 ^ 64)
    (hg1 : g1 < 2 ^ 16) (h0 : ρ (.edge 0) = word g0 0) (h1 : ρ (.edge 1) = word g1 0)
    {ends : ℕ → List UInt8}
    (hends0 : ∀ i < 2, ends i = slotValue (ρ (.vals (2 * i))) (ρ (.vals (2 * i + 1))))
    (hends : ∀ i, 2 ≤ i → i < 80 → ends i = gridValue (fun k ↦ (xGrid k : Tm XName).eval ρ) i)
    (hk : Cmd.SatList rd ρ xKey) :
    slotValue (ρ (.cur 0)) (ρ (.cur 1)) =
      kHash (h.pBytes ++ address 0 0 1 e ++ (List.ofFn fun i : Fin 80 ↦ ends i).flatten) := by
  have hk' : Cmd.SatList rd ρ (streamHash xC0 xTpk xKp xVals xGrid (fun j ↦ .v (.state j))
      [.v (.cur 0), .v (.cur 1)] 102 13) := hk
  set G := streamGrid ρ xGrid 102 with hGdef
  have hlen : G.length = 99 := length_streamGrid (by norm_num)
  have hGe : ∀ k < 99, G.getD k 0 = (xGrid k : Tm XName).eval ρ := fun k hk ↦ by
    simp [hGdef, streamGrid, gridStart, List.getD_eq_getElem?_getD, hk]
  have hvbE : (List.range 78).flatMap (fun j ↦ gridValue (fun k ↦ G.getD k 0) (j + 2)) =
      ((cellsBytes G).drop 18).take (20 * 78) := gridValues_bytes G (n := 80) (by omega)
  have hvbG : (List.range 78).flatMap (fun j ↦ gridValue (fun k ↦ (xGrid k : Tm XName).eval ρ) (j + 2)) =
      ((cellsBytes G).drop 18).take 1560 := by
    rw [← hvbE]
    refine List.flatMap_congr fun j hj ↦ gridValue_congr fun k hk ↦ ?_
    have hj := List.mem_range.mp hj
    have hcnt : placedCells (gridPlace (j + 2)) = (2 * ((42 + 20 * (j + 2)) % 16 / 2) + 20 + 15) / 16 :=
      rfl
    rw [hcnt] at hk
    simp only [gridStart] at hk
    rw [hGe k (by omega)]
  have hGs : G = ((List.range 98).map fun k ↦ (xGrid k : Tm XName).eval ρ) ++
      [(xGrid 98 : Tm XName).eval ρ] := by
    simp only [hGdef, streamGrid]
    rw [show 102 + 1 - gridStart = 98 + 1 by rfl, List.range_succ, List.map_append]
    rfl
  have hGb : (cellsBytes G).drop 1578 = 1 :: List.replicate 5 0 := by
    rw [hGs, cellsBytes_append, cellsBytes_cons, cellsBytes_nil, List.append_nil,
      List.drop_append, List.drop_eq_nil_of_le (by simp [length_cellsBytes]), List.nil_append,
      length_cellsBytes]
    simp only [List.length_map, List.length_range]
    rw [show 1578 - 16 * 98 = 10 by norm_num]
    exact xGrid_tail hg0 hg1 h0 h1
  have hG : (cellsBytes G).drop 18 = (List.range 78).flatMap
      (fun j ↦ gridValue (fun k ↦ (xGrid k : Tm XName).eval ρ) (j + 2)) ++ 1 :: List.replicate 5 0 := by
    rw [hvbG]
    conv_lhs => rw [← List.take_append_drop 1560 ((cellsBytes G).drop 18)]
    rw [List.drop_drop, show 1560 + 18 = 1578 from rfl, hGb]
  have hvb : ((List.range 78).flatMap
      (fun j ↦ gridValue (fun k ↦ (xGrid k : Tm XName).eval ρ) (j + 2))).length + 40 = 20 * 80 := by
    rw [hvbG]
    simp [length_cellsBytes, hlen]
  have hv := streamHash_value (by norm_num) (by norm_num) (by norm_num) hG hvb (by norm_num) (by norm_num) rfl hk'
  rw [show thPre ((xC0 : Tm XName).eval ρ) ((xTpk : Tm XName).eval ρ) ((xKp : Tm XName).eval ρ) =
      h.pBytes ++ address 0 0 1 e from xKey_pre ho hw he hhis] at hv
  have hf : (List.ofFn fun i : Fin 80 ↦ ends i).flatten = ends 0 ++ ends 1 ++ (List.range 78).flatMap
      (fun j ↦ ends (j + 2)) := flatten_ofFn_split ends 78
  have hrest : (List.range 78).flatMap (fun j ↦ ends (j + 2)) = (List.range 78).flatMap
      (fun j ↦ gridValue (fun k ↦ (xGrid k : Tm XName).eval ρ) (j + 2)) :=
    List.flatMap_congr fun j hj ↦ hends (j + 2) (by omega) (by have := List.mem_range.mp hj; omega)
  rw [hf, hrest, hends0 0 (by norm_num), hends0 1 (by norm_num)]
  exact hv

end
end LeanVM.Guest.B1.Sig
