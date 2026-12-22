module

public import ProverX64V3Clmul.Mle.EqEval.Exec
public import ProverAsm.Runtime.LibcWitness.Heap
public import ProverAsm.FieldE.Equiv
public import ProverAsm.FieldLanes64.SeqE

/-!
# What `eq_eval`'s proof reads off its walks and its words (x86-64)

- The model's accumulator after `i` coordinates, `eqEvalM (r.take i) (x.take i)`, one product more
  per coordinate (`eqEvalM_take_succ`), the model's value at `min |r| |x|` (`eqEvalM_take_min`).
- An element's words: its 24 bytes mapped (`EAt.mapped`), its limbs read by an environment's loads
  (`EAt.load0` …), the factor `1 + r_i + x_i` of the loaded limbs (`toE_factor`).
- XMM registers by their two low lanes (`get_xmm`), the three stores of the result
  (`resultWrites`) as the result's words (`eAt_of_writes`).
-/

namespace ProverX64V3Clmul.Mle.EqEval

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime (WordAt wordOf)
open ProverAsm.FieldE (F192 pair kOf)

public section

/-! ## The model -/

theorem eqEvalM_take_succ (r x : List E) {i : Nat} (hr : i < r.length) (hx : i < x.length) :
    ProverAsm.Mle.eqEvalM (r.take (i + 1)) (x.take (i + 1)) =
      ProverAsm.Mle.eqEvalM (r.take i) (x.take i) * (1 + r[i] + x[i]) := by
  simp only [ProverAsm.Mle.eqEvalM]
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hx,
    Option.toList_some, Option.toList_some,
    List.zipWith_append (by simp [List.length_take]; omega), List.foldl_append]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons, List.foldl_nil,
    ProverAsm.Mle.mulE_eq]

theorem eqEvalM_take_min (r x : List E) :
    ProverAsm.Mle.eqEvalM (r.take (min r.length x.length)) (x.take (min r.length x.length)) =
      ProverAsm.Mle.eqEvalM r x := by
  simp only [ProverAsm.Mle.eqEvalM]
  rw [← List.take_zipWith, List.take_of_length_le (by simp)]

theorem eqEvalM_zero (r x : List E) : ProverAsm.Mle.eqEvalM (r.take 0) (x.take 0) = 1 := by
  simp [ProverAsm.Mle.eqEvalM]

/-! ## Words -/

theorem ofE_toE (a : F192) : ProverAsm.Mle.F192.ofE a.toE = a := rfl

theorem ofNat_toNat_eq (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

/-- `n` bytes of an environment's region, as the runtime's word. -/
theorem load_eq_wordOf' [Kraken.Labels] (env : Env) (r off n : Nat) :
    env.load r off n =
      BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) n) := by
  have ha : ∀ i, env.base r + BitVec.ofNat 64 (off + i) =
      env.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i := fun i ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [Env.load, ofBytes_natCast, ProverX64V3Clmul.Pool.natOfBytes_map_range, BitVec.ofInt_natCast,
    wordOf]
  simp only [ha]

theorem load_of_wordAt' [Kraken.Labels] {env : Env} {r off n v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) n v) :
    env.load r off n = BitVec.ofNat 64 v := by
  rw [load_eq_wordOf', h.2]

theorem EAt.mapped {d : DataMem} {a : BitVec 64} {e : E} (h : EAt d a e) : Mapped d a 24 := by
  intro i hi
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ 16 ≤ i) with h0 | h0 | h0
  · exact h.1.1 i h0
  · have := h.2.1.1 (i - 8) (by omega)
    rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add,
      show 8 + (i - 8) = i by omega] at this
  · have := h.2.2.1 (i - 16) (by omega)
    rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add,
      show 16 + (i - 16) = i by omega] at this

/-- An element's limbs, as an environment whose region `q` is at it loads them. -/
theorem EAt.loads [Kraken.Labels] {env : Env} {q : Nat} {e : E}
    (h : EAt env.mem0 (env.base q) e) :
    env.load q 0 8 = (ProverAsm.Mle.F192.ofE e).c0 ∧ env.load q 8 8 = (ProverAsm.Mle.F192.ofE e).c1 ∧
      env.load q 16 8 = (ProverAsm.Mle.F192.ofE e).c2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [load_of_wordAt' (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h.1),
      ofNat_toNat_eq]
  · rw [load_of_wordAt' h.2.1, ofNat_toNat_eq]
  · rw [load_of_wordAt' h.2.2, ofNat_toNat_eq]

theorem toE_mk_ofE (e : E) :
    F192.toE ⟨(ProverAsm.Mle.F192.ofE e).c0, (ProverAsm.Mle.F192.ofE e).c1,
      (ProverAsm.Mle.F192.ofE e).c2⟩ = e := rfl

/-- **The coordinate's factor**: the limbs `r_k ^ x_k`, `1` added to the low one, are
`1 + r + x`. -/
theorem toE_factor (a b : E) :
    F192.toE ⟨(ProverAsm.Mle.F192.ofE a).c0 ^^^ (ProverAsm.Mle.F192.ofE b).c0 ^^^ 1#64,
      (ProverAsm.Mle.F192.ofE b).c1 ^^^ (ProverAsm.Mle.F192.ofE a).c1,
      (ProverAsm.Mle.F192.ofE b).c2 ^^^ (ProverAsm.Mle.F192.ofE a).c2⟩ = 1 + a + b := by
  simp only [F192.toE, ProverAsm.FieldE.kOf_xor]
  refine E.ext_c ?_ ?_ ?_ <;> simp only [E.add_def, E.one_def]
  · change a.c0 + b.c0 + 1 = 1 + a.c0 + b.c0
    ring
  · change b.c1 + a.c1 = 0 + a.c1 + b.c1
    ring
  · change b.c2 + a.c2 = 0 + a.c2 + b.c2
    ring

/-! ## Registers -/

/-- An XMM register is its two low lanes. -/
theorem get_xmm (z : RegZmms) (q : RegMm) :
    z.get (AvxReg.xmm q) = pair (lane64 (z.get512 q) 0) (lane64 (z.get512 q) 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [RegZmms.get, AvxReg.base, AvxWidth.bits, ProverAsm.FieldE.pair, lane64,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb'] at hi ⊢
  by_cases h : i < 64
  · simp [BitVec.take, h, hi]
  · have hi' : i < 128 := hi
    simp [BitVec.take, h, hi', show 64 * 1 + (i - 64) = i by omega, show i - 64 < 64 by omega]

/-- A general register read at 64 bits is `reg`. -/
theorem regs_get_low (rs : Reg64s) (q : Reg64) : rs.get (Reg.low q .W64) = rs.get64 q := by
  simp only [Reg64s.get, Reg.base, Reg.offset, Width.bits]
  exact ProverAsm.FieldLanes64.SeqE.take_drop_zero _

/-- An XMM register's two lanes, read as `lane`. -/
theorem lane_get_xmm (z : RegZmms) (q : RegMm) (j : Nat) (hj : j < 2) :
    (z.get (AvxReg.xmm q)).lane 64 j = lane64 (z.get512 q) j := by
  rw [get_xmm]
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact ProverAsm.FieldE.lane_pair_zero _ _
  · exact ProverAsm.FieldE.lane_pair_one _ _


end

end ProverX64V3Clmul.Mle.EqEval
