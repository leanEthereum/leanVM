module

public import LeanVM.Ram.Price.Decoder.Replay
public import LeanVM.Ram.Price.Extractor.LinkKit
public import LeanVM.Ram.Price.Extractor.LinkAsmKit
public import LeanVM.Ram.Decoder.CompiledEntry
public meta import Lean.Elab.Tactic

/-!
# The decoder compiled: the lane table's reads

The compiled reads of the lane table (`Guest/DecodeR/Tables.lean`), on a dictionary whose lane
values are words (`LanesSmall`, from a lane table of at most `2^64 − 1` powers): a lane's key
`85` (`tagKey_c0_le`), the index `465` (`indexRC_le`), the memory's word `902` as an option
(`rdR_c0_le`) and `1074` with its default (`wordRC_le`), the fetch `909` (`fetchRC_le`), the
logarithm `306` and the fallback's price `Dl` (`dlRC_le`).
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder LeanVM.Ram.Auto
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located

@[expose] public section

/-- `1 <<< k`, `k < 127`: at most `wide`. -/
theorem op_shl_one_le_wide {k : ℕ} (hk : k < 127) :
    op .shiftLeft 1 k ≤ LeanVM.Ram.Glue.wide := by
  have h1 : 1 <<< k < 2 ^ 127 := by
    rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) hk
  have := limbs_le_two (show 1 <<< k < 2 ^ 128 by omega)
  have := limbs_eq_one (show 1 < 2 ^ 64 by omega)
  have := limbs_le_two (show k < 2 ^ 128 by omega)
  simp only [op, opBody, LeanVM.Machine.Op.price, LeanVM.Machine.Op.eval, Glue.wide, fetch, put,
    A] at *
  omega

/-- `x = y` or `x - y` on numbers below `2^128`: at most `wide`. -/
theorem op_eqsub_le_wide {o : LeanVM.Cost.PrimitiveOperation} {a b : ℕ} (ha : a < 2 ^ 128)
    (hb : b < 2 ^ 128) (ho : o = .equal ∨ o = .truncatedSubtract) :
    op o a b ≤ LeanVM.Ram.Glue.wide := by
  have := limbs_le_two ha
  have := limbs_le_two hb
  have := limbs_le_two (Nat.xor_lt_two_pow (n := 128) ha hb)
  have := limbs_le_two (show a - b < 2 ^ 128 by omega)
  rcases ho with rfl | rfl <;>
    simp only [op, opBody, LeanVM.Machine.Op.price, LeanVM.Machine.Op.eval, Glue.wide, fetch,
      put, A] <;> omega

end

open Lean in
/-- The scalar primitives `op o a b` of `e` with no bound variable. -/
meta partial def opsIn (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := if e.isAppOfArity ``LeanVM.Ram.Price.op 3 && !e.hasLooseBVars && !acc.contains e
    then acc.push e else acc
  match e with
  | .app f a => opsIn a (opsIn f acc)
  | .lam _ t b _ | .forallE _ t b _ => opsIn b (opsIn t acc)
  | .letE _ t v b _ => opsIn b (opsIn v (opsIn t acc))
  | .mdata _ b | .proj _ _ b => opsIn b acc
  | _ => acc

open Lean Meta Elab Tactic in
/-- `dl_ops`: for every scalar primitive `op o a b` of the goal, `op o a b ≤ word` (its operands
below `2^64`, a shift's result too) or `op o a b ≤ wide` (operands below `2^127`, not a product
nor a shift; `1 <<< k`, `k < 127`; `=` and `-` below `2^128`), each by `omega` from the
context, then `op o a b` generalized; a primitive with neither is left. -/
elab "dl_ops" : tactic => withMainContext do
  let ops := opsIn (← instantiateMVars (← getMainTarget)) #[]
  for e in ops do
    let ex ← Term.exprToSyntax e
    let tyW ← Term.exprToSyntax (← mkAppM ``LE.le #[e, mkConst ``LeanVM.Ram.Price.word])
    let tyN ← Term.exprToSyntax (← mkAppM ``LE.le #[e, mkConst ``LeanVM.Ram.Glue.wide])
    let ok ← (do
        Term.withoutErrToSorry <| evalTactic (← `(tactic| have : $tyW := by
          first
          | (apply LeanVM.Ram.Price.Ext.op_le_word' <;> first | omega | decide)
          | (apply LeanVM.Ram.Price.Ext.op_shl_one_le_word; omega)
          | (apply LeanVM.Ram.Price.Ext.op_shl_le_word' <;> omega)))
        pure true) <|> (do
        Term.withoutErrToSorry <| evalTactic (← `(tactic| have : $tyN := by
          first
          | (apply LeanVM.Ram.Glue.op_le_wide <;> first | omega | decide)
          | (apply LeanVM.Ram.Price.Dec.op_shl_one_le_wide; omega)
          | (apply LeanVM.Ram.Price.Dec.op_eqsub_le_wide <;> first | omega | decide)))
        pure true) <|> pure false
    if ok then evalTactic (← `(tactic| generalize $ex = _x at *))

/-- **`omega` on a price bound**: any `if` split, the constructs' prices as numerals. -/
macro "dl_omega" : tactic =>
  `(tactic| ((try split_ifs) <;> first | omega | (link_norm; omega) |
    (simp only [LeanVM.Ram.Glue.wide] at *; link_norm; omega) | link_norm))

@[expose] public section

/-- **The lane table's values are words**: an index plus one, below `2^64`. -/
def LanesSmall (d : Dict) : Prop := ∀ x : K, d.get (tagKey tagLanes (laneCode x)) < 2 ^ 64

theorem lanesSmall_of_powsOK {d : Dict} {N : ℕ} (hd : PowsOK d tagLanes N)
    (hN : N ≤ 2 ^ 64 - 1) : LanesSmall d := fun x ↦ by
  rcases h : d.get (tagKey tagLanes (laneCode x)) with _ | c
  · omega
  · have := ((hd x c).mp h).1
    omega

theorem laneCode_lt64 (x : K) : laneCode x < 2 ^ 64 := UInt64.toNat_lt_size _

theorem tagKey_c0_eq (t k : ℕ) : LeanVM.Ram.tagKey.c0.price t k = tagKey.priceModel t k := by
  rw [LeanVM.Ram.tagKey.c0.price_eq]; rfl

/-- **A lane's key**: `85`. -/
theorem tagKey_c0_le {t : ℕ} (ht : t < 256) (x : K) :
    LeanVM.Ram.tagKey.c0.price t (laneCode x) ≤ 85 := by
  have := tagKey_lane_le ht (laneCode_lt64 x)
  rw [tagKey_c0_eq]
  simp only [Glue.values] at this
  omega

/-- **The index**: `465`. -/
theorem indexRC_le {d : Dict} (hd : LanesSmall d) {n : ℕ} (hn : n < 64) (a : K) :
    indexRC.price d n a ≤ 465 := by
  have h1 := tagKey_c0_le (t := tagLanes) (by decide) a
  have h2 := (dict_lane_le (t := tagLanes) (by decide) (laneCode_lt64 a)).1
  have hv := hd a
  have hp : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hn
  rw [indexRC.price_eq]
  generalize d.get (tagKey tagLanes (laneCode a)) = v at *
  generalize LeanVM.Ram.tagKey.c0.price tagLanes (laneCode a) = u at *
  cases v with
  | zero => simp only [Nat.rec_zero]; bound_ops; dl_omega
  | succ k =>
    simp only []
    bound_ops
    dl_omega

/-- **The memory's word, as an option**: `902`. -/
theorem rdR_c0_le {d : Dict} (hd : LanesSmall d) {κ : ℕ} (hκ : κ < 64) (L : MemoryImage κ)
    (a : K) : LeanVM.Guest.DecodeR.rdR.c0.price d L a ≤ 902 := by
  have := indexRC_le hd hκ a
  rw [LeanVM.Guest.DecodeR.rdR.c0.price_eq, Option.map.c0.price_eq]
  generalize indexRC.price d κ a = u at *
  rcases indexR d κ a with _ | i
  · dl_omega
  · simp only [LeanVM.Guest.DecodeR.rdR.c0.lam0.price_eq]; dl_omega

/-- **The memory's word**: `1074`. -/
theorem wordRC_le {d : Dict} (hd : LanesSmall d) {κ : ℕ} (hκ : κ < 64) (L : MemoryImage κ)
    (a : K) : wordRC.price d L a ≤ 1074 := by
  have := rdR_c0_le hd hκ L a
  rw [wordRC.price_eq]
  generalize LeanVM.Guest.DecodeR.rdR.c0.price d L a = u at *
  rcases rdR d L a with _ | w <;> dl_omega

/-- **The fetch**: `909`. -/
theorem fetchRC_le {d : Dict} (hd : LanesSmall d) (prog : LeanIsaProgram)
    (hℓ : prog.logSize < 64) (pc : K) : fetchRC.price d prog pc ≤ 909 := by
  have := indexRC_le hd hℓ pc
  rw [fetchRC.price_eq, Option.map.c0.price_eq]
  generalize indexRC.price d prog.logSize pc = u at *
  rcases indexR d prog.logSize pc with _ | i
  · dl_omega
  · simp only [fetchRC.lam0.price_eq]; dl_omega

/-- **The logarithm**: `306` and the fallback's price. -/
theorem dlRC_le {d : Dict} (hd : LanesSmall d) (dl₀ : K → Option ℕ) {pdl₀ : K → ℕ} {Dl : ℕ}
    (hdl : ∀ x, pdl₀ x ≤ Dl) (x : K) : dlRC.price d dl₀ pdl₀ x ≤ 306 + Dl := by
  have h1 := tagKey_c0_le (t := tagLanes) (by decide) x
  have h2 := (dict_lane_le (t := tagLanes) (by decide) (laneCode_lt64 x)).1
  have hv := hd x
  have h3 := hdl x
  rw [dlRC.price_eq]
  generalize d.get (tagKey tagLanes (laneCode x)) = v at *
  generalize LeanVM.Ram.tagKey.c0.price tagLanes (laneCode x) = u at *
  generalize pdl₀ x = p at *
  cases v with
  | zero => simp only [Nat.rec_zero]; bound_ops; dl_omega
  | succ k => simp only []; bound_ops; dl_omega

end

end LeanVM.Ram.Price.Dec
