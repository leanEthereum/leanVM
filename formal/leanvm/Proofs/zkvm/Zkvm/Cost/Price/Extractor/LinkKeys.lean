module

public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
import Zkvm.Cost.Price.Extractor.LinkKit
public import Zkvm.Cost.Price.Extractor.AsmKit
public import Zkvm.Cost.Extractor.CompiledTranscript

/-!
# Compiled prices within the models: keys and bytes

What the sponge's links (`LinkAsmSponge.lean`) and the transcript's (`LinkTranscript.lean`) share:
a packed state's bound (`packState_lt`), the lanes' packing (`packLanes_price_le`) and a word's
bytes (`wordBytes_price_le`).
-/

namespace LeanVM.Ram.Price.Ext

open Cost.Ram.Price Cost.Ram.Price.Ext

set_option exponentiation.threshold 2048

open LeanVM.Ram.Price Cost.Ram.Auto Cost.Ram.Auto.LeanVM.Extraction.AgreementSet.Direct
open LeanVM.Extraction.AgreementSet.Direct _root_.LeanVM.Protocol Cost.Ram.Auto.LeanVM.Protocol
  LeanVM.Semantics _root_.LeanVM.Parameters Common

@[expose] public section

theorem packState_lt (s : KeccakState) : packState s < 2 ^ (64 * 25) := by
  have := packLanes_lt s.toList
  rwa [Vector.length_toList] at this

/-- `packLanes l`, at most `25` lanes. -/
theorem packLanes_price_le : ∀ l : List UInt64, l.length ≤ 25 →
    packLanes.c0.price l ≤ 250 * l.length + 54
  | [], _ => by rw [packLanes.c0.price_eq]; dsimp only; price_omega
  | a :: l, hl => by
    simp only [List.length_cons] at hl
    have ih := packLanes_price_le l (by omega)
    have hP : packLanes l < 2 ^ (64 * (l.length + 1)) := lt_pow (packLanes_lt l) (by omega)
    have hs := packLanes_lt (a :: l)
    simp only [packLanes, List.length_cons] at hs
    have e1 := op_le_lin (o := .shiftLeft) (a := 1) (b := 64) (k := 2) (by omega) (by norm_num)
      (by norm_num) (.inr (.inl ⟨rfl, by decide⟩))
    have e2 := op_mul_le_limbs (a := 2 ^ 64) (b := packLanes l) (ka := 2) (kb := l.length + 1)
      (kr := l.length + 1) (limbs_le (by omega) (by norm_num)) (limbs_le (by omega) hP)
      (limbs_le (by omega) (lt_of_le_of_lt (Nat.le_add_left _ _) hs))
    have e3 := op_le_lin (o := .add) (a := a.toNat) (b := 2 ^ 64 * packLanes l)
      (k := l.length + 1) (by omega) (lt_pow a.toNat_lt (by omega))
      (lt_of_le_of_lt (Nat.le_add_left _ _) hs) (.inl ⟨rfl, hs⟩)
    rw [packLanes.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    price_omega

/-- `wordBytes w`: eight bytes. -/
theorem wordBytes_price_le (w : UInt64) :
    Cost.Ram.Auto.Common.KeccakHash.wordBytes.c0.price w ≤ 7797 := by
  rw [Cost.Ram.Auto.Common.KeccakHash.wordBytes.c0.price_eq]
  refine le_trans (b := Cost.Ram.Price.closure 1 + loop 8 0 + call 2 + loop 8 16 + call 2 + body) ?_
    (by simp only [loop_eq]; price_omega)
  gcongr
  · exact rangeLoop_le 8 [] (by norm_num)
  · refine (map_le _ _ (List.range 8) fun k hk ↦ ?_).trans_eq (by rw [List.length_range])
    have hk := List.mem_range.1 hk
    have := op_le_word (o := .multiply) (a := 8) (b := k) (by norm_num)
      (lt_of_lt_of_le hk (by norm_num))
    have := op_le_word (o := .bitwiseAnd) (a := 8 * k) (b := 18446744073709551615)
      (lt_of_lt_of_le (show 8 * k < 64 by omega) (by norm_num)) (by norm_num)
    rw [Cost.Ram.Auto.Common.KeccakHash.wordBytes.c0.lam0.price_eq]
    price_omega

end

end LeanVM.Ram.Price.Ext
