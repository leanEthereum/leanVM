module

public import ProverAsm.Bus.X64.LayoutTables.Clmul.Rev
public import ProverAsm.Bus.X64.LayoutTables.Clmul.Fuse
public import ProverAsm.Bus.X64.LayoutTables.EMul.Arith
public import Elf.X64.Sym.LinSpec

/-!
# `KECCAK`'s rows: the inlined carry-less product

The 30 counts' `g_at`s inline `clmul` and its reduction. At a cut `rRq` the operands are the ghosts 102 and 115, their
reversals 301 and 300. `prodOk`: a value over those ghosts passes the linear check (`Lin.check`) against the product's
formula, its ghosts renamed (`lowV`) to variables the check reads. `prod_eval`: then it is `kmul` of the operands.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Bus.X64.LayoutTables.Clmul (fuse eval_fuse)

@[expose] public section

/-- The product's ghosts, renamed: the operands 4 and 5, their reversals 34 and 33. -/
def lowV : Sym → Sym
  | .var x => .var (if x = 102 then 4 else if x = 115 then 5 else if x = 300 then 33 else if x = 301 then 34 else x)
  | .bin op w a b => .bin op w (lowV a) (lowV b)
  | .un op w a => .un op w (lowV a)
  | s => s

/-- A value over the product's ghosts alone. -/
def onlyV : Sym → Bool
  | .var x => Nat.beq x 102 || Nat.beq x 115 || Nat.beq x 300 || Nat.beq x 301
  | .lit _ => true
  | .bin _ _ a b => onlyV a && onlyV b
  | .un _ _ a => onlyV a
  | _ => false

/-- The reduced product: the low word of the operands, the high word of their reversals. -/
def prodF : Sym := Lin.reduceShortS (Lin.clmulLowS (.var 4) (.var 5))
  (.bin .shr .W64 (Lin.revS (Lin.clmulLowS (.var 34) (.var 33))) (.lit 1))

/-- **A value is the inlined product.** -/
def prodOk (v : Sym) : Bool := onlyV v && Lin.check 64 (fuse (lowV v)) prodF

end

public section
variable [Kraken.Labels]

/-- The renamed ghosts. -/
def lowR (f : Nat → BitVec 64) (x : Nat) : BitVec 64 :=
  if x = 4 then f 102 else if x = 5 then f 115 else if x = 33 then f 300 else if x = 34 then f 301 else f x

/-- The environment of the renamed ghosts. -/
def lowE (env : Env) : Env := { env with vars := lowR env.vars }

theorem lowV_eval (env : Env) : ∀ v : Sym, onlyV v = true → (lowV v).eval (lowE env) = v.eval env
  | .var x, h => by
    simp only [onlyV, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with ((rfl | rfl) | rfl) | rfl <;> rfl
  | .lit _, _ => rfl
  | .bin op w a b, h => by
    simp only [onlyV, Bool.and_eq_true] at h
    simp only [lowV, Sym.eval, lowV_eval env a h.1, lowV_eval env b h.2]
  | .un op w a, h => by
    simp only [onlyV] at h
    simp only [lowV, Sym.eval, lowV_eval env a h]
  | .reg _, h | .ptr _ _, h | .label _, h | .load _ _ _, h | .loadx _ _ _ _, h | .retAddr, h | .vreg _ _, h
  | .tern _ _ _ _ _, h | .ite _ _ _, h => by simp [onlyV] at h

/-- **The inlined product's value** is `kmul` of the operands. -/
theorem prod_eval {env : Env} {v : Sym} (h : prodOk v = true) {a b : BitVec 64} (ha : env.vars 102 = a)
    (hb : env.vars 115 = b) (hrb : env.vars 300 = b.reverse) (hra : env.vars 301 = a.reverse) :
    v.eval env = NativeRustcVm.Field.kmul a b := by
  simp only [prodOk, Bool.and_eq_true] at h
  rw [← lowV_eval env v h.1, ← eval_fuse, Lin.eval_eq_of_check h.2]
  have hhi : (Sym.bin .shr .W64 (Lin.revS (Lin.clmulLowS (.var 34) (.var 33))) (.lit 1)).eval (lowE env) =
      (NativeRustcVm.Field.clmul a b).2 := by
    show BinOp.apply .shr .W64 ((Lin.revS _).eval _) (BitVec.ofNat 64 1) = _
    rw [Lin.shr_apply _ (show 1 < 64 by decide), Lin.eval_revS, Lin.eval_clmulLowS]
    show (NativeRustcVm.Field.clmulLow (env.vars 301) (env.vars 300)).reverse >>> 1 = _
    rw [hra, hrb]
    rfl
  have hlo : (Lin.clmulLowS (.var 4) (.var 5)).eval (lowE env) = (NativeRustcVm.Field.clmul a b).1 := by
    rw [Lin.eval_clmulLowS]
    show NativeRustcVm.Field.clmulLow (env.vars 102) (env.vars 115) = _
    rw [ha, hb]
    rfl
  rw [prodF, Lin.eval_reduceShortS _ _ _ (by
    rw [hhi]; exact ProverAsm.Bus.X64.LayoutTables.EMul.clmul_high63 a b), Lin.eval_reduceS, hlo, hhi]
  simp only [NativeRustcVm.Field.kmul, NativeRustcVm.Field.reduce]

end

end ProverAsm.Layout.FillJob.Keccak
