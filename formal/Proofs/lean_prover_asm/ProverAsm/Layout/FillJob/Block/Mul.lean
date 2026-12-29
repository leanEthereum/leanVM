module

public import ProverAsm.Commit.X64.StandardMul

/-!
# The fills' block closures: the inlined product with its lookup in a region

`JUMP`'s block closure multiplies two words as `standard`'s rows do (`Commit.X64.Standard.mulT`), but reads the
lookup's 16 bytes (`.LCPI426_0`, `nibbleReduceBytes`) from a label region `r` instead of literals: `mulR r a b`.
`eval_mulR`: given the region's two words, its value is `mul64`.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.FieldE ProverX64V3Clmul.Pool.GPowers
open ProverAsm.Commit.X64.Standard

@[expose] public section

/-- The lookup's two words, loaded from region `r`. -/
def lutR (r : Nat) : List Sym := [.load r 0 8, .load r 8 8]

/-- **The product** of `a` and `b` as the executor writes it, its lookup in region `r`. -/
def mulR (r : Nat) (a b : Sym) : Sym :=
  .bin .xor .W64
    (.bin .xor .W64 (.bin .clmul .W64 a b) (.bin .clmul .W64 (.bin .clmulhi .W64 a b) (.lit 27)))
    (shufLaneSym (lutR r) [maskT (idxT a b), maskT (idxT a b)] 0)

end

public section
variable [Kraken.Labels] (env : Env)

/-- **The product's value** is `mul64`, region `r` holding the lookup's two words. -/
theorem eval_mulR {r : Nat} (h0 : (Sym.load r 0 8).eval env = BitVec.ofNat 64 lutLo)
    (h8 : (Sym.load r 8 8).eval env = BitVec.ofNat 64 lutHi) (a b : Sym) :
    (mulR r a b).eval env = mul64 (a.eval env) (b.eval env) := by
  have hX : VecOk env (lutR r) (n := 128) lutVec := by
    intro j hj
    match j, hj with
    | 0, _ => show _ = (Sym.load r 0 8).eval env; rw [h0]; rfl
    | 1, _ => show _ = (Sym.load r 8 8).eval env; rw [h8]; rfl
    | j + 2, hj => omega
  have hT : VecOk env lutLanes (n := 128) lutVec := by
    intro j hj
    match j, hj with
    | 0, _ => rfl
    | 1, _ => rfl
    | j + 2, hj => omega
  have e : (shufLaneSym (lutR r) [maskT (idxT a b), maskT (idxT a b)] 0).eval env =
      (shufLaneSym lutLanes [maskT (idxT a b), maskT (idxT a b)] 0).eval env := by
    set e := (idxT a b).eval env
    have hM : VecOk env [maskT (idxT a b), maskT (idxT a b)] (n := 128) (e ++ e) := by
      intro j hj
      match j, hj with
      | 0, _ =>
        simp only [vlaneAt, List.getD_cons_zero, eval_maskT, lane64]
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
        simp [hi, e]
      | 1, _ =>
        simp only [vlaneAt, List.getD_cons_succ, List.getD_cons_zero, eval_maskT, lane64]
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
        simp [hi, e]
      | j + 2, hj => omega
    have h1 := vecOk_shuffleBytesSym (w := .W128) hX hM 0 (by decide)
    have h2 := vecOk_shuffleBytesSym (w := .W128) hT hM 0 (by decide)
    rw [vlaneAt_mkLanes, ite_eq_left (by decide)] at h1 h2
    rw [← h1, ← h2]
  rw [← eval_mulT env a b]
  simp only [mulR, mulT, Sym.eval]
  rw [e]

end

end ProverAsm.Layout.FillJob.Block
