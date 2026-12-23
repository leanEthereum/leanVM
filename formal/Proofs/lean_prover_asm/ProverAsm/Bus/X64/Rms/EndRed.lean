module

public import ProverAsm.Bus.X64.Rms.Acc

/-!
# `round_message_scalar`'s window: the block's sums reduced

At a block's end the code reduces each accumulator coefficient's two words (`red`) into a lane of
YMM0 to YMM5 (`x802`'s ghosts 150 to 161, `redAt`). `isRedAcc`: a value is the code's reduction
(`redV`: `redM` with `z << 3` also as `z · 8` and `z`'s XOR in either order; its XORs in any order,
its nibbles `shr60` or `mask32`, its high word rejoined or not) of an accumulator coefficient's words; `redOk`: an edge gives each of `redAt`'s ghosts such a value;
`redOk_lanes`: then, by `AccInv`, they are the block's sums' limbs.
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Field.Lanes LeanVM.Parameters
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk shr60 shr64 shl64 xor64 add64 zS xo)

@[expose] public section

/-- The block's sums reduced: ghost `j` is limb `c` of sum `k`, `(j, k, c)`. -/
def redAt : List (Nat × Nat × Nat) :=
  [(150, 2, 2), (151, 3, 2), (152, 2, 0), (153, 2, 1), (154, 0, 2), (155, 1, 2), (156, 3, 0),
    (157, 3, 1), (158, 0, 0), (159, 0, 1), (160, 1, 0), (161, 1, 1)]

/-- `z << 3` as the code computes it: `z = 2h ^ h` its XOR in either order, shifted or times `8`. -/
def shVars (h : Sym) : List Sym :=
  [zS h, .bin .xor .W64 h (.bin .add .W64 h h)].flatMap fun z =>
    [.bin .shl .W64 z (.lit 3), .bin .mul .W64 z (.lit 8)]

/-- A lane reduced (`redM`), `z << 3` the value `sh`. -/
def redV (mk : Sym → Sym) (lo h : Sym) (j : Nat) (sh : Sym) : Sym :=
  xo (xo (xo lo (shufLaneSym tabV4 ([h, h, h, h].map mk) j)) sh) (zS h)

/-- `T` is the code's reduction of coefficient `c` of accumulator `k`'s two words. -/
def isRedAcc {A : Type} [DecidableEq A] (F : List (Nat × Fact A)) (T : Sym) (k c : Nat) : Bool :=
  match ghostOf F (.acc k c 0), ghostOf F (.acc k c 1) with
  | some lo, some hi => [Sym.var hi, jn (.var hi)].any fun hh => [shr60, mask32].any fun mk =>
    (List.range 4).any fun j => (shVars hh).any fun sh => sameXor T (redV mk (.var lo) hh j sh)
  | _, _ => false

/-- Each of `redAt`'s ghosts is given a reduction of its coefficient's words. -/
def redOk {A : Type} [DecidableEq A] (σ : List (Nat × Sym)) (F : List (Nat × Fact A)) : Bool :=
  redAt.all fun q => match σ.lookup q.1 with
    | some T => isRedAcc F T q.2.1 q.2.2
    | none => false

end

public section

variable [Kraken.Labels] {A : Type} [DecidableEq A] {env : Env}

omit [Kraken.Labels] in
theorem mul8 (x : BitVec 64) : BinOp.apply .mul .W64 x (BitVec.ofNat 64 8) = x <<< 3 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 3 = BitVec.ofNat 64 8 by decide]
  simp [BinOp.apply, ext, low]

/-- Each of `shVars`' values is `z << 3`. -/
theorem shVars_eval {h sh : Sym} (hs : sh ∈ shVars h) :
    sh.eval env = (Sym.bin .shl .W64 (zS h) (.lit 3)).eval env := by
  simp only [shVars, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · rfl
  · simp only [Sym.eval, zS, mul8, shl64 _ (show 3 < 64 by decide)]
  · simp only [Sym.eval, zS, xor64, BitVec.xor_comm]
  · simp only [Sym.eval, zS, mul8, shl64 _ (show 3 < 64 by decide), xor64, BitVec.xor_comm]

/-- **A reduction's value**: the reduction of its coefficient's words. -/
theorem isRedAcc_eval {F : List (Nat × Fact A)} {T : Sym} {k c : Nat} (h : isRedAcc F T k c = true) :
    ∃ lo hi, ghostOf F (.acc k c 0) = some lo ∧ ghostOf F (.acc k c 1) = some hi ∧
      T.eval env = red (env.vars lo) (env.vars hi) := by
  unfold isRedAcc at h
  split at h
  · rename_i lo hi elo ehi
    refine ⟨lo, hi, elo, ehi, ?_⟩
    simp only [List.any_eq_true, List.mem_range] at h
    obtain ⟨x, hx, mk, hmk, j, hj, sh, hsh, hs⟩ := h
    have hmk' : ∀ y, (mk y).eval env = y.eval env >>> 60 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmk
      rcases hmk with rfl | rfl
      · exact fun y => shr64 _ (by decide)
      · exact eval_mask32
    have hvl : vlaneAt [x, x, x, x] j = x := by
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    have hred : (redV mk (.var lo) x j sh).eval env = (redM mk (.var lo) [x, x, x, x] j).eval env := by
      simp only [redV, redM, xo, Sym.eval, hvl, shVars_eval hsh]
    rw [sameXor_eval hs, hred, redM_eval hmk' _ (by rfl) hj, hvl]
    have hxv : x.eval env = env.vars hi := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rfl
      · exact eval_jn _
    rw [hxv]
    rfl
  · cases h

/-- **The block's sums reduced**: each of `redAt`'s ghosts is its sum's limb. -/
theorem redOk_lanes {σ : List (Nat × Sym)} {F : List (Nat × Fact RD)} {S : Nat → E}
    (hI : AccInv F env.vars S) (h : redOk σ F = true) :
    ∀ q ∈ redAt, gOf σ env q.1 = lwk q.2.2 (S q.2.1) := by
  intro q hq
  have h1 := List.all_eq_true.mp h q hq
  split at h1
  · rename_i T hT
    rw [gOf_some hT]
    obtain ⟨lo, hi, elo, ehi, hv⟩ := isRedAcc_eval (env := env) h1
    have hk : q.2.1 < 4 ∧ q.2.2 < 3 := by
      simp only [redAt, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide
    obtain ⟨j0, j1, e0, e1, hr⟩ := hI q.2.1 hk.1 q.2.2 hk.2
    rw [elo] at e0; rw [ehi] at e1
    cases e0; cases e1
    rw [hv, hr]
  · cases h1

end

end ProverAsm.Bus.X64.Rms
