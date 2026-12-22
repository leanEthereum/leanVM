module

public import Elf.X64.Sym.LinNorm
public import Common.Clmul.Rust

/-!
# The verifier's field words as symbolic values

What `Lin.check` compares the verifier's field code with: `reduce` without the high word's top bit
(`redS`, `eval_redS`), which a carry-less product of words leaves clear, and `spread` (`spreadS`,
`eval_spreadS`). The walk's loads of an `E` at region `r` as the variables `v` to `v + 2`
(`ldVars`, `ldEnv`), which `Lin.lin` reads as keys: `eval_ldVars`.
-/

namespace ProverAsm.Bus.X64.LayoutTables

open NativeRustcX64 NativeRustcX64.Sym
open NativeRustcVm.Field (reduce spread spreadStep)

@[expose] public section

/-- `a ^^^ b`. -/
def xorS (a b : Sym) : Sym := .bin .xor .W64 a b

/-- `reduce lo hi` for `hi` with its top bit clear: `v = hi + (hi >> 61) + (hi >> 60)`, then
`lo + v + (v << 1) + (v << 3) + (v << 4)`. -/
def redS (lo hi : Sym) : Sym :=
  let v := xorS hi (xorS (.bin .shr .W64 hi (.lit 61)) (.bin .shr .W64 hi (.lit 60)))
  xorS (xorS (xorS (xorS lo v) (.bin .shl .W64 v (.lit 1))) (.bin .shl .W64 v (.lit 3)))
    (.bin .shl .W64 v (.lit 4))

/-- A step of `spread`: `(x | x << s) & m`. -/
def spreadStepS (s m : Nat) (x : Sym) : Sym :=
  .bin .and .W64 (.bin .or .W64 x (.bin .shl .W64 x (.lit s))) (.lit m)

/-- `spread a`. -/
def spreadS (a : Sym) : Sym :=
  spreadStepS 1 0x5555555555555555 <| spreadStepS 2 0x3333333333333333 <|
    spreadStepS 4 0x0F0F0F0F0F0F0F0F <| spreadStepS 8 0x00FF00FF00FF00FF <|
    spreadStepS 16 0x0000FFFF0000FFFF <| .bin .and .W64 a (.lit 0xFFFFFFFF)

/-- The loads of 8 bytes at offsets `0`, `8`, `16` of region `r` as the variables `v` to `v + 2`;
`none` on a term whose value reads the variables otherwise. -/
def ldVars (r v : Nat) : Sym → Option Sym
  | .lit n => some (.lit n)
  | .load r' o n => if r' = r ∧ n = 8 ∧ o % 8 = 0 then some (.var (v + o / 8)) else none
  | .bin op w a b =>
    match ldVars r v a, ldVars r v b with
    | some a', some b' => some (.bin op w a' b')
    | _, _ => none
  | .un op w a => (ldVars r v a).map (.un op w)
  | .tern op w a b c =>
    match ldVars r v a, ldVars r v b, ldVars r v c with
    | some a', some b', some c' => some (.tern op w a' b' c')
    | _, _, _ => none
  | _ => none

/-- The environment whose variable `v + j` is the load of 8 bytes at offset `8j` of region `r`. -/
def ldEnv (env : Env) (r v : Nat) : Env := { env with vars := fun i => env.load r (8 * (i - v)) 8 }

end

public section

variable [Kraken.Labels] (env : Env)

/-- `redS` is `reduce` when the high word's top bit is clear. -/
theorem eval_redS (lo hi : Sym) (h : hi.eval env >>> 63 = 0#64) :
    (redS lo hi).eval env = reduce (lo.eval env) (hi.eval env) := by
  simp only [redS, xorS, Sym.eval, Lin.xor_apply, Lin.shr_apply _ (show 61 < 64 by decide),
    Lin.shr_apply _ (show 60 < 64 by decide), Lin.shl_apply _ (show 1 < 64 by decide),
    Lin.shl_apply _ (show 3 < 64 by decide), Lin.shl_apply _ (show 4 < 64 by decide), reduce, h,
    BitVec.zero_xor]

theorem eval_spreadStepS (s m : Nat) (x : Sym) (hs : s < 64) :
    (spreadStepS s m x).eval env = spreadStep s (BitVec.ofNat 64 m) (x.eval env) := by
  simp only [spreadStepS, Sym.eval, Lin.and_apply, Lin.or_apply, Lin.shl_apply _ hs, spreadStep]

theorem eval_spreadS (a : Sym) : (spreadS a).eval env = spread (a.eval env) := by
  simp only [spreadS, eval_spreadStepS env _ _ _ (show 1 < 64 by decide),
    eval_spreadStepS env _ _ _ (show 2 < 64 by decide), eval_spreadStepS env _ _ _ (show 4 < 64 by decide),
    eval_spreadStepS env _ _ _ (show 8 < 64 by decide), eval_spreadStepS env _ _ _ (show 16 < 64 by decide),
    Sym.eval, Lin.and_apply, spread]

omit [Kraken.Labels] in
theorem ldEnv_var (r v j : Nat) : (ldEnv env r v).vars (v + j) = env.load r (8 * j) 8 := by
  simp only [ldEnv, Nat.add_sub_cancel_left]

/-- **The loads as variables** keep the value. -/
theorem eval_ldVars {r v : Nat} : ∀ {s t : Sym}, ldVars r v s = some t →
    t.eval (ldEnv env r v) = s.eval env
  | .lit n, t, h => by simp only [ldVars, Option.some.injEq] at h; subst h; rfl
  | .load r' o n, t, h => by
    simp only [ldVars] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, ho⟩ := hc
      cases h
      show env.load r' (8 * (v + o / 8 - v)) 8 = env.load r' o 8
      rw [show 8 * (v + o / 8 - v) = o by omega]
    · cases h
  | .bin op w a b, t, h => by
    simp only [ldVars] at h
    split at h
    · rename_i a' b' ha hb
      cases h
      simp only [Sym.eval, eval_ldVars ha, eval_ldVars hb]
    · cases h
  | .un op w a, t, h => by
    simp only [ldVars, Option.map_eq_some_iff] at h
    obtain ⟨a', ha, rfl⟩ := h
    simp only [Sym.eval, eval_ldVars ha]
  | .tern op w a b c, t, h => by
    simp only [ldVars] at h
    split at h
    · rename_i a' b' c' ha hb hc
      cases h
      simp only [Sym.eval, eval_ldVars ha, eval_ldVars hb, eval_ldVars hc]
    · cases h
  | .reg _, _, h | .var _, _, h | .ptr _ _, _, h | .label _, _, h | .loadx _ _ _ _, _, h | .retAddr, _, h
  | .vreg _ _, _, h | .ite _ _ _, _, h => by simp only [ldVars] at h; cases h

end

end ProverAsm.Bus.X64.LayoutTables
