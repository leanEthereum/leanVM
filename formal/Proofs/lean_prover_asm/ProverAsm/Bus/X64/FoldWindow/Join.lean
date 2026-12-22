module

public import Elf.X64.Sym.Basic

/-!
# `fold_scalar`'s window: rebuilt words

The row's fold moves 64-bit words between vector lanes by 32-bit blends and shuffles
(`vpblendd`, `vpshufd`), which the executor records as the word rebuilt from its halves:
`trunc32 x | ((x >> 32) << 32)`, which is `x` (`join_eq`). `unjoin` reads every such word as `x`, its
value unchanged (`unjoin_eval`), so that a network over the code's values reads its leaves
(`Products.Closure.termsD`, `isZeroD`, `redS`) as the words they rebuild.
-/

namespace ProverAsm.Bus.X64.FoldWindow

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `x` rebuilt from its halves, as the executor records a 32-bit blend of it. -/
def joinS (x : Sym) : Sym :=
  .bin .or .W64 (.un .trunc .W32 x) (.bin .shl .W64 (.bin .shr .W64 x (.lit 32)) (.lit 32))

/-- `op w a b`, a rebuilt word read as the word. -/
def unjoinB (op : BinOp) (w : Width) (a b : Sym) : Sym :=
  match op, w, a, b with
  | .or, .W64, .un .trunc .W32 x, .bin .shl .W64 (.bin .shr .W64 x' (.lit 32)) (.lit 32) =>
    if x == x' then x else .bin op w a b
  | _, _, _, _ => .bin op w a b

/-- The rebuilt words read as the words: `joinS x` as `x`, in every `bin` and `un`. -/
def unjoin : Sym → Sym
  | .bin op w a b => unjoinB op w (unjoin a) (unjoin b)
  | .un op w a => .un op w (unjoin a)
  | s => s

end

public section

/-- **A word rebuilt from its halves is the word.** -/
theorem join_bv (x : BitVec 64) :
    BinOp.apply .or .W64 (UnOp.apply .trunc .W32 x)
      (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 x (BitVec.ofNat 64 32)) (BitVec.ofNat 64 32)) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BinOp.apply, UnOp.apply, low, ext, shiftCount, shiftMask, Width.bits]
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi]
    rw [show 32 + (i - 32) = i by omega, BitVec.getLsbD_eq_getElem hi]

theorem join_eq [Kraken.Labels] (env : Env) (x : Sym) : (joinS x).eval env = x.eval env := join_bv _

theorem unjoinB_eval [Kraken.Labels] (env : Env) (op : BinOp) (w : Width) (a b : Sym) :
    (unjoinB op w a b).eval env = BinOp.apply op w (a.eval env) (b.eval env) := by
  unfold unjoinB
  split
  · split
    · rename_i h
      rw [beq_iff_eq] at h
      subst h
      exact (join_bv _).symm
    · rfl
  · rfl

/-- **`unjoin` keeps the value.** -/
theorem unjoin_eval [Kraken.Labels] (env : Env) : ∀ s : Sym, (unjoin s).eval env = s.eval env
  | .bin op w a b => by
    rw [unjoin, unjoinB_eval, unjoin_eval env a, unjoin_eval env b]; rfl
  | .un op w a => by
    rw [unjoin]; simp only [Sym.eval, unjoin_eval env a]
  | .lit _ | .reg _ | .var _ | .ptr _ _ | .label _ | .load _ _ _ | .loadx _ _ _ _ | .retAddr | .vreg _ _
  | .tern _ _ _ _ _ | .ite _ _ _ => rfl

end

end ProverAsm.Bus.X64.FoldWindow
