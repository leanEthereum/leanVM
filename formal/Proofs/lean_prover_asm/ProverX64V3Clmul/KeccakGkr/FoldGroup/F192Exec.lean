module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.TrBlock

/-!
# `fold_group`'s `F192` assembly loop, run by the symbolic executor (x86-64)

The last loop of `fold_columns` (`.LBB<f>_11`, `.LBB<f>_13` for `N = 16`) turns the three limbs'
words into `F192`s: each pass reads rows `4 j` to `4 j + 3` of the three limbs (`vmovdqu`,
`vpbroadcastq`), interleaves them by `vpermq`, `vpunpckhqdq`, `vpblendd` and `vpshufd`, and stores
the four elements' 96 bytes at `outR` (`F192::new(c0, c1, c2)`: limb `k` of row `r` at `24 r + 8 k`).

**The model** (`f192Word`): word `t < 12` of a pass's output is word `t / 3` of limb `t % 3`.

The blends and dword shuffles build each qword from two dwords (`join32` of `halfLane`s); `qnorm`
folds such a join of the two halves of one qword back into it (`eval_qnorm`). `f192Ok` checks a run
of the loop's body: its twelve stores, normalized, are the model's words.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- A qword rebuilt from its two dwords, `trunc32 a ||| (b >>> 32) <<< 32` with `a` and `b` the same
value, is that value. -/
def joinFold : Sym → Sym
  | .bin .or .W64 (.un .trunc .W32 a) (.bin .shl .W64 (.bin .shr .W64 b (.lit 32)) (.lit 32)) =>
    if a == b then a
    else .bin .or .W64 (.un .trunc .W32 a) (.bin .shl .W64 (.bin .shr .W64 b (.lit 32)) (.lit 32))
  | s => s

/-- `joinFold` bottom up. -/
def qnorm : Sym → Sym
  | .bin op w a b => joinFold (.bin op w (qnorm a) (qnorm b))
  | .un op w a => .un op w (qnorm a)
  | s => s

/-- **The model's word** `t < 12` of a pass, at `8 t` of its 96 bytes: word `t / 3` of limb `t % 3`,
which lies at `512 (t % 3) + 8 (t / 3)` of the words' window. -/
def f192Off (t : Nat) : Nat := 512 * (t % 3) + 8 * (t / 3)

/-- The window of the words read by a pass: `RSP + RAX` with displacement `fOff` (the limbs'
buffer, `wordsOff + 512` for the pass at RAX `-512`); the output at `outR`. -/
def f192S0 (fOff : Nat) (outR : Reg64) : SState :=
  ((initRo [0] [1056, 96]).withAlias (.bin .add .W64 (.reg .rsp) (.reg .rax)) 0 (-(fOff : Int))).withAlias
    (.reg outR) 1 0

/-- The loop's condition: RAX `+ 32` not `0`. -/
def f192Cond : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit 32) (.reg .rax)) (.lit 0))

/-- The checks of a pass: it branches to `lbl` on `f192Cond`, RAX advanced by 32 and `outR` by 96,
the other registers kept; its stores of 8 bytes into the output, word `t` the model's. -/
def f192EndOk (outR : Reg64) (lbl : Label) : Option (SState × Exit) → Bool
  | some (S, x) =>
    x == .cond f192Cond lbl &&
    S.reg .rax == some (.bin .add .W64 (.lit 32) (.reg .rax)) &&
    S.reg outR == some (.bin .add .W64 (.lit 96) (.reg outR)) &&
    allRegs.all (fun r ↦ r == .rax || r == outR || S.reg r == some (.reg r)) &&
    S.mem.all (fun w ↦ w.r == 1 && w.n == 8 && w.off % 8 == 0 && decide (w.off + 8 ≤ 96)) &&
    (List.range 12).all fun t ↦ match findWrite 1 (8 * t) S.mem with
      | some (v, 0) => qnorm v == .load 0 (f192Off t) 8
      | _ => false
  | none => false

/-- **The check of the `F192` loop's body** `blk`. -/
def f192Ok (blk : List Directive) (fOff : Nat) (outR : Reg64) (lbl : Label) : Bool :=
  f192EndOk outR lbl (exec blk (f192S0 fOff outR))

end

public section

theorem join_halves (x : BitVec 64) :
    BinOp.apply .or .W64 (UnOp.apply .trunc .W32 x)
      (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 x (BitVec.ofNat 64 32)) (BitVec.ofNat 64 32)) = x := by
  simp only [BinOp.apply, UnOp.apply, ext, low, Width.bits]
  rw [shiftCount_lit .W64 32 (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi, show i - 32 < 64 by omega, show 32 + (i - 32) = i by omega]

variable [Kraken.Labels] {env : Env}

theorem eval_joinFold (s : Sym) : (joinFold s).eval env = s.eval env := by
  unfold joinFold
  split
  · split_ifs with h
    · rw [beq_iff_eq] at h
      subst h
      exact (join_halves _).symm
    · rfl
  · rfl

theorem eval_qnorm : ∀ s : Sym, (qnorm s).eval env = s.eval env
  | .bin op w a b => by
    rw [qnorm, eval_joinFold]
    simp only [Sym.eval, eval_qnorm a, eval_qnorm b]
  | .un op w a => by
    simp only [qnorm, Sym.eval, eval_qnorm a]
  | .lit _ | .var _ | .ptr _ _ | .label _ | .load _ _ _ | .loadx _ _ _ _ | .retAddr | .vreg _ _
  | .reg _ | .tern _ _ _ _ _ | .ite _ _ _ => rfl

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
