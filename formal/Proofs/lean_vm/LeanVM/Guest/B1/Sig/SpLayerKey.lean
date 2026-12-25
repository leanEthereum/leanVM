/-
  LeanVM.Guest.B1.Sig.SpLayerKey

  `sp_layer`'s key: its blocks hash the prefix and the chain ends.
-/

module

public import LeanVM.Guest.B1.Sig.SharedSpl
public import LeanVM.Guest.B1.Sig.KeyStream
import LeanVM.Core.Value.Tower
import LeanVM.Parameters.Field
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD
import LeanVM.ToMathlib.List

/-!
# `sp_layer`'s key

The key hashes `P ‖ ADRS ‖ values` (`values` the 40 chain ends, 20 bytes each) in seven blocks of
one `KECCAK` each, the shared `stream_hash` (`slKey`, `streamHash_value`). The grid's cells from
its cell `4` hold the values from the third; its last cell `last_lo + y (last_w + x^16)` ends with
the padding's `0x01` after the last value's last two bytes (`sl_lastCell`). So the leaf slot holds
the truncated hash of the input (`sl_key`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Core.Value.Keccak LeanVM.Core LeanVM.Guest.Ref

@[expose] public section

/-! ## The key -/

variable {rd : Reader} {ρ : LName → E}

/-- `gridValue` reads only the cells it holds. -/
theorem spl_gridValue_congr {st st' : ℕ → E} {i : ℕ}
    (h : ∀ k < (42 + 20 * i) / 16 - gridStart + placedCells (gridPlace i), st k = st' k) :
    gridValue st i = gridValue st' i := by
  unfold gridValue
  congr 1
  refine List.map_congr_left fun k hk => h _ ?_
  have := List.mem_range.mp hk
  omega

/-- **The key's rows are sound**: the leaf slot holds the truncated hash of the prefix and the chain
ends, when the grid's last cell ends with the padding's `0x01`. -/
theorem sl_key (hs : Cmd.SatList rd ρ slKey)
    (hlast : (cellBytes ((slSt (spLast - gridStart)).eval ρ)).drop 10 = [1, 0, 0, 0, 0, 0]) :
    slotValue (ρ (.leaf 0)) (ρ (.leaf 1)) =
      kHash (thPre (ρ .c0) ((slT spPkType).eval ρ) (ρ .kp) ++ (List.range spV).flatMap (slEnd ρ)) := by
  have hk' : Cmd.SatList rd ρ (streamHash (lv .c0) (slT spPkType) (lv .kp) (fun k => lv (.vals k)) slSt
      (fun j => lv (.state j)) [lv (.leaf 0), lv (.leaf 1)] 52 7) := hs
  set G := streamGrid ρ slSt 52 with hGdef
  have hlen : G.length = 49 := length_streamGrid (by norm_num)
  have hGe : ∀ k < 49, G.getD k 0 = (slSt k).eval ρ := fun k hk => by
    simp [hGdef, streamGrid, gridStart, List.getD_eq_getElem?_getD, hk]
  have hvbE : (List.range 38).flatMap (fun j => gridValue (fun k => G.getD k 0) (j + 2)) =
      ((cellsBytes G).drop 18).take (20 * 38) := gridValues_bytes G (n := 40) (by omega)
  have hvbG : (List.range 38).flatMap (fun j => gridValue (fun k => (slSt k).eval ρ) (j + 2)) =
      ((cellsBytes G).drop 18).take 760 := by
    rw [← hvbE]
    refine List.flatMap_congr fun j hj => spl_gridValue_congr fun k hk => ?_
    have hj := List.mem_range.mp hj
    have hcnt : placedCells (gridPlace (j + 2)) = (2 * ((42 + 20 * (j + 2)) % 16 / 2) + 20 + 15) / 16 :=
      rfl
    rw [hcnt] at hk
    simp only [gridStart] at hk
    rw [hGe k (by omega)]
  have hGs : G = ((List.range 48).map fun k => (slSt k).eval ρ) ++ [(slSt 48).eval ρ] := by
    simp only [hGdef, streamGrid]
    rw [show 52 + 1 - gridStart = 48 + 1 by rfl, List.range_succ, List.map_append]
    rfl
  have hGb : (cellsBytes G).drop 778 = 1 :: List.replicate 5 0 := by
    rw [hGs, cellsBytes_append, cellsBytes_cons, cellsBytes_nil, List.append_nil,
      List.drop_append, List.drop_eq_nil_of_le (by simp [length_cellsBytes]), List.nil_append,
      length_cellsBytes]
    simp only [List.length_map, List.length_range]
    rw [show 778 - 16 * 48 = 10 by norm_num]
    exact hlast
  have hG : (cellsBytes G).drop 18 = (List.range 38).flatMap
      (fun j => gridValue (fun k => (slSt k).eval ρ) (j + 2)) ++ 1 :: List.replicate 5 0 := by
    rw [hvbG]
    conv_lhs => rw [← List.take_append_drop 760 ((cellsBytes G).drop 18)]
    rw [List.drop_drop, show 760 + 18 = 778 from rfl, hGb]
  have hvb : ((List.range 38).flatMap
      (fun j => gridValue (fun k => (slSt k).eval ρ) (j + 2))).length + 40 = 20 * 40 := by
    rw [hvbG]
    simp [length_cellsBytes, hlen]
  have hv := streamHash_value (by norm_num) (by norm_num) (by norm_num) hG hvb (by norm_num) (by norm_num)
    rfl hk'
  have hends : (List.range spV).flatMap (slEnd ρ) = slotValue (ρ (.vals 0)) (ρ (.vals 1)) ++
      (slotValue (ρ (.vals 2)) (ρ (.vals 3)) ++
        (List.range 38).flatMap fun j => gridValue (fun k => (slSt k).eval ρ) (j + 2)) := by
    show (List.range (38 + 2)).flatMap (slEnd ρ) = _
    simp [List.range_succ_eq_map, slEnd]
  rw [hends, ← List.append_assoc, ← List.append_assoc]
  exact hv

/-- **The grid's last cell** `last_lo + y (last_w + x^16)`, with both words in `K` and `last_w` below
`2^16`: its bytes from byte `10` are the padding's `0x01` and zeros. -/
theorem sl_lastCell (hlo : IsInK (ρ .lo)) (hlw : IsInK (ρ .lw)) (h : ((ρ .lw).limb 0).lane >>> 16 = 0) :
    (cellBytes ((slSt 48).eval ρ)).drop 10 = [1, 0, 0, 0, 0, 0] := by
  have e : (slSt 48).eval ρ = ρ .lo + word 0 1 * (ρ .lw + word (2 ^ 16) 0) := by
    simp only [slSt, show (48 : ℕ) = spLast - gridStart from rfl, ↓reduceIte]
    rfl
  have hK : ∀ {x : E}, IsInK x → x = E.ofLimbs (x.limb 0) 0 0 := fun {x} hx => by
    have := Value.eq_ofLimbs x
    rwa [hx.1, hx.2] at this
  have hl : word 0 1 * (ρ .lw + word (2 ^ 16) 0) =
      E.ofLimbs 0 ((ρ .lw).limb 0 + K.ofBits (2 ^ 16)) 0 := by
    rw [hK hlw, show word (2 ^ 16) 0 = E.ofLimbs (K.ofBits (2 ^ 16)) 0 0 from rfl, add_limbs,
      show word 0 1 = y from rfl, mul_comm, Value.ofLimbs_mul_y]
    simp only [Value.ofLimbs_limb0, add_zero]
  have hz : (K.toBytes ((ρ .lw).limb 0)).drop 2 = List.replicate 6 0 := by
    apply List.ext_getElem (by simp [K.toBytes])
    intro k h1 h2
    simp only [List.length_drop, K.toBytes, length_wordBytes] at h1
    simp only [List.getElem_drop, List.getElem_replicate, K.toBytes, wordBytes_eq_map, List.getElem_map,
      List.getElem_range]
    exact byteOf_of_shr16 h (by omega) (by omega)
  rw [e, hl]
  unfold cellBytes
  rw [show 10 = (K.toBytes ((ρ .lo + E.ofLimbs 0 ((ρ .lw).limb 0 + K.ofBits (2 ^ 16)) 0).limb 0)).length + 2 by
    simp [K.toBytes], List.drop_length_add_append, limb_add, hlo.1, Value.ofLimbs_limb1, zero_add, spl_toBytes_add,
    List.drop_zipWith, hz]
  decide +kernel

end
end LeanVM.Guest.B1.Sig
