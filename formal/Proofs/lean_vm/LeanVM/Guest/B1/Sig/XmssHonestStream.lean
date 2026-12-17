/-
  LeanVM.Guest.B1.Sig.XmssHonestStream

  The one-time key's stream at the honest words: the grid's cells hold the key's input, and its
  values are the chains' ends.
-/

module

public import LeanVM.Guest.B1.Sig.XmssHonestWords
public import LeanVM.Guest.B1.Sig.XmssHonestPre
public import LeanVM.Guest.B1.Sig.KeyStream
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Value.Tower
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The honest stream

The hint `lx_stream` is the cells `5` to `101` of the one-time key's input (`keyStream`), the
grid's cells `1` to `97`: grid cell `0` is zero and the last cell `98` (stream cell `102`) is made
from the two edges `lx_stream_edge` and the padding's `0x01` (`xGrid_last`). The grid's bytes from
byte `18` are the key's values from the third, `0x01` and five zeros (`xh_grid_bytes`), so grid
value `i` is chain `i`'s end (`xh_gridValue`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Prover
  LeanVM.Guest.Ref LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Verifier
open HashSig LeanXmss

@[expose] public section

/-- The stream's input: zeros where the prefix and the first two values read from slots, then the
values from the third's. -/
def xdIn (v : List UInt8) : List UInt8 := List.replicate 82 0 ++ v.drop 40

theorem length_xdIn {v : List UInt8} (hv : v.length = 1600) : (xdIn v).length = 1642 := by
  simp [xdIn, hv]

theorem keyStream_cells {v : List UInt8} (hv : v.length = 1600) :
    (keyStream v).1 = (List.range 97).map fun k ↦ cellOfBytes ((xdIn v).drop (16 * (5 + k))) := by
  simp only [keyStream, hv, grid0, xdIn]
  rw [show (42 + 1600 - 1) / 16 - 5 = 97 by norm_num, List.range'_eq_map_range, List.map_map]
  rfl

theorem keyStream_edges {v : List UInt8} (hv : v.length = 1600) :
    (keyStream v).2 = [lowBytesWord (((xdIn v).drop 1632).take 8), lowBytesWord (((xdIn v).drop 1640).take 8)] := by
  simp only [keyStream, hv, xdIn]

/-- Consecutive cells of bytes are their bytes. -/
theorem cellsBytes_range_cellOfBytes (b : List UInt8) (s : ℕ) :
    ∀ n, 16 * (s + n) ≤ b.length →
      cellsBytes ((List.range n).map fun k ↦ cellOfBytes (b.drop (16 * (s + k)))) =
        (b.drop (16 * s)).take (16 * n)
  | 0, _ => by simp [cellsBytes]
  | n + 1, h => by
    rw [List.range_succ, List.map_append, cellsBytes_append, cellsBytes_range_cellOfBytes b s n (by omega)]
    simp only [List.map_cons, List.map_nil, cellsBytes_cons, cellsBytes_nil, List.append_nil,
      cellBytes_cellOfBytes]
    rw [padN_eq_take (by simp; omega), show 16 * (n + 1) = 16 * n + 16 by ring, List.take_add,
      List.drop_drop, show 16 * s + 16 * n = 16 * (s + n) by ring]

section Honest

variable {rd : Reader} {p : E} {pk : PublicKey} {e : LeafIndex} {m : Message} {sig : Signature}

/-- The one-time key's values. -/
abbrev xdE (pk : PublicKey) (e : LeafIndex) (m : Message) (sig : Signature) : List UInt8 := xdEnds pk e m sig

theorem xh_st {k : ℕ} (hk1 : 1 ≤ k) (hk : k < 98) : xHonestAt rd p pk e m sig (.st k) =
    cellOfBytes ((xdIn (xdE pk e m sig)).drop (16 * (4 + k))) := by
  show (keyStream (xdE pk e m sig)).1.getD (k - 1) 0 = _
  rw [keyStream_cells (length_xdEnds pk e m sig), List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range, show 5 + (k - 1) = 4 + k by omega]

theorem xh_edge0 : xHonestAt rd p pk e m sig (.edge 0) =
    lowBytesWord (((xdIn (xdE pk e m sig)).drop 1632).take 8) := by
  show (keyStream (xdE pk e m sig)).2.getD 0 0 = _
  rw [keyStream_edges (length_xdEnds pk e m sig)]
  rfl

theorem xh_edge1 : xHonestAt rd p pk e m sig (.edge 1) =
    lowBytesWord (((xdIn (xdE pk e m sig)).drop 1640).take 8) := by
  show (keyStream (xdE pk e m sig)).2.getD 1 0 = _
  rw [keyStream_edges (length_xdEnds pk e m sig)]
  rfl

/-- **The grid's last cell**: `edge[0] + y (edge[1] + x^16)`. -/
theorem xh_xGrid_last {ρ : XName → E} {g0 g1 : ℕ} (hg1 : g1 < 2 ^ 16) (h0 : ρ (.edge 0) = word g0 0)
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

theorem xh_xGrid_lt {ρ : XName → E} {k : ℕ} (hk1 : 1 ≤ k) (hk : k < 98) :
    (xGrid k : Tm XName).eval ρ = ρ (.st k) := by
  have : k ≠ guest_const% LX_LAST - gridStart := by
    show k ≠ 102 - 4
    omega
  simp [xGrid, this, show k ≠ 0 by omega, Tm.eval]

theorem xh_grid_bytes : (cellsBytes (streamGrid (xHonestAt rd p pk e m sig) xGrid 102)).drop 18 =
    (xdE pk e m sig).drop 40 ++ 1 :: List.replicate 5 0 := by
  set E := xdE pk e m sig with hEdef
  have hE : E.length = 1600 := length_xdEnds pk e m sig
  have hI : (xdIn E).length = 1642 := length_xdIn hE
  set I := xdIn E with hIdef
  have hc0 : (((I.drop 1632).take 8)).length = 8 := by simp [hI]
  have hc1 : (((I.drop 1640).take 8)).length = 2 := by simp [hI]
  obtain ⟨hw0, hn0, hb0⟩ := lowBytesWord_eq (c := (I.drop 1632).take 8) (by omega)
  obtain ⟨hw1, hn1, hb1⟩ := lowBytesWord_eq (c := (I.drop 1640).take 8) (by omega)
  rw [hc0] at hn0 hb0
  rw [hc1] at hn1 hb1
  have e0 : xHonestAt rd p pk e m sig (.edge 0) = word (lowNum ((I.drop 1632).take 8)) 0 :=
    xh_edge0.trans hw0
  have e1 : xHonestAt rd p pk e m sig (.edge 1) = word (lowNum ((I.drop 1640).take 8)) 0 :=
    xh_edge1.trans hw1
  have hn1' : lowNum ((I.drop 1640).take 8) < 2 ^ 16 := by norm_num at hn1; exact hn1
  have hn0' : lowNum ((I.drop 1632).take 8) < 2 ^ 64 := by norm_num at hn0; exact hn0
  have hlast := xh_xGrid_last (ρ := xHonestAt rd p pk e m sig) hn1' e0 e1
  have hlb : leBytes (lowNum ((I.drop 1640).take 8) + 2 ^ 16) 8 =
      (I.drop 1640).take 8 ++ leBytes 1 6 := by
    have := leBytes_add_mul (lowNum ((I.drop 1640).take 8)) 1 2 6 (by norm_num at hn1 ⊢; omega)
    rw [hb1] at this
    simpa using this
  have hlcell : cellBytes ((xGrid 98 : Tm XName).eval (xHonestAt rd p pk e m sig)) = I.drop 1632 ++ 1 :: List.replicate 5 0 := by
    rw [hlast, cellBytes_cellOf hn0' (by omega), hb0, hlb]
    have h8 : (I.drop 1632).take 8 ++ (I.drop 1640).take 8 = I.drop 1632 := by
      rw [List.take_of_length_le (l := I.drop 1640) (by simp [hI]), show I.drop 1640 = (I.drop 1632).drop 8 by
        rw [List.drop_drop], List.take_append_drop]
    rw [← List.append_assoc, h8]
    rfl
  have hfirst : (List.range 97).map (fun k ↦ (xGrid (k + 1) : Tm XName).eval (xHonestAt rd p pk e m sig)) =
      (List.range 97).map fun k ↦ cellOfBytes (I.drop (16 * (5 + k))) :=
    List.map_congr_left fun k hk ↦ by
      have hk := List.mem_range.mp hk
      rw [xh_xGrid_lt (by omega) (by omega)]
      rw [xh_st (by omega) (by omega), show 4 + (k + 1) = 5 + k by omega]
  have hG : streamGrid (xHonestAt rd p pk e m sig) xGrid 102 =
      (xGrid 0 : Tm XName).eval (xHonestAt rd p pk e m sig) ::
        ((List.range 97).map (fun k ↦ cellOfBytes (I.drop (16 * (5 + k)))) ++
          [(xGrid 98 : Tm XName).eval (xHonestAt rd p pk e m sig)]) := by
    unfold streamGrid
    rw [show 102 + 1 - gridStart = 97 + 1 + 1 by rfl, List.range_succ, List.map_append,
      List.range_succ_eq_map, List.map_cons, List.map_map, ← hfirst]
    rfl
  have hc0 : cellBytes ((xGrid 0 : Tm XName).eval (xHonestAt rd p pk e m sig)) = (I.drop 64).take 16 := by
    have : (xGrid 0 : Tm XName).eval (xHonestAt rd p pk e m sig) = 0 := rfl
    rw [this, show cellBytes _ = List.replicate 16 0 from rfl, hIdef, xdIn, List.drop_append_of_le_length (by simp),
      List.take_append_of_le_length (by simp)]
    simp
  rw [hG, cellsBytes_cons, cellsBytes_append, cellsBytes_range_cellOfBytes I 5 97 (by omega)]
  simp only [cellsBytes_cons, cellsBytes_nil, List.append_nil, hlcell, hc0]
  have hJ : (I.drop 64).take 16 ++ (I.drop 80).take (16 * 97) ++ I.drop 1632 = I.drop 64 := by
    rw [List.append_assoc, show I.drop 1632 = (I.drop 80).drop (16 * 97) by rw [List.drop_drop], List.take_append_drop,
      show I.drop 80 = (I.drop 64).drop 16 by rw [List.drop_drop], List.take_append_drop]
  simp only [← List.append_assoc]
  rw [hJ]
  have : (I.drop 64).drop 18 = (xdE pk e m sig).drop 40 := by
    rw [List.drop_drop, hIdef, xdIn, show 64 + 18 = 82 from rfl]
    exact List.drop_left' (by simp)
  rw [List.drop_append_of_le_length (by simp [hI]), this]

theorem xh_flatten_chunk : ∀ (L : List (List UInt8)), (∀ l ∈ L, l.length = 20) →
    ∀ (i : ℕ) (hi : i < L.length), ((L.flatten.drop (20 * i)).take 20) = L[i]
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: L, h, 0, _ => by
    simp [h a (by simp)]
  | a :: L, h, i + 1, hi => by
    have ha := h a (by simp)
    rw [List.flatten_cons, show 20 * (i + 1) = a.length + 20 * i by omega, ← List.drop_drop,
      List.drop_left' rfl]
    exact xh_flatten_chunk L (fun l hl => h l (List.mem_cons_of_mem _ hl)) i (by simpa using hi)

/-- The chunks of `f 0 .. f (n - 1)`. -/
theorem xh_flatMap_chunk {f : ℕ → List UInt8} {n i : ℕ} (hf : ∀ j < n, (f j).length = 20) (hi : i < n) :
    (((List.range n).flatMap f).drop (20 * i)).take 20 = f i := by
  have := xh_flatten_chunk ((List.range n).map f) (by simpa using hf) i (by simpa using hi)
  simpa [List.flatMap_def] using this

/-- **The grid's value `i`** is chain `i`'s end. -/
theorem xh_gridValue {i : ℕ} (hi2 : 2 ≤ i) (hi : i < 80) :
    gridValue (fun k ↦ (xGrid k : Tm XName).eval (xHonestAt rd p pk e m sig)) i = xdEnd pk e m sig i := by
  have hG : ∀ k < 99, (streamGrid (xHonestAt rd p pk e m sig) xGrid 102).getD k 0 =
      (xGrid k : Tm XName).eval (xHonestAt rd p pk e m sig) := fun k hk ↦ by
    simp [streamGrid, gridStart, List.getD_eq_getElem?_getD, hk]
  have hcnt : placedCells (gridPlace i) = (2 * ((42 + 20 * i) % 16 / 2) + 20 + 15) / 16 := rfl
  have hlen : (streamGrid (xHonestAt rd p pk e m sig) xGrid 102).length = 99 :=
    length_streamGrid (by norm_num)
  have h1 : gridValue (fun k ↦ (xGrid k : Tm XName).eval (xHonestAt rd p pk e m sig)) i =
      gridValue (fun k ↦ (streamGrid (xHonestAt rd p pk e m sig) xGrid 102).getD k 0) i := by
    unfold gridValue
    congr 1
    refine List.map_congr_left fun k hk ↦ ?_
    have := List.mem_range.mp hk
    exact (hG _ (by rw [hcnt] at this; simp only [gridStart]; omega)).symm
  rw [h1, gridValue_bytes _ hi2 (by rw [hcnt, hlen]; simp only [gridStart]; omega)]
  have hb := xh_grid_bytes (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig)
  have e1 : (cellsBytes (streamGrid (xHonestAt rd p pk e m sig) xGrid 102)).drop (42 + 20 * i - 64) =
      ((xdE pk e m sig).drop 40 ++ 1 :: List.replicate 5 0).drop (20 * i - 40) := by
    rw [← hb, List.drop_drop]
    congr 1
    omega
  rw [e1, List.drop_append_of_le_length (by simp [length_xdEnds]; omega),
    List.take_append_of_le_length (by simp [length_xdEnds]; omega), List.drop_drop,
    show 40 + (20 * i - 40) = 20 * i by omega]
  exact xh_flatMap_chunk (fun j hj ↦ length_xdEnd pk e m sig hj) hi

end Honest

end
end LeanVM.Guest.B1.Sig
