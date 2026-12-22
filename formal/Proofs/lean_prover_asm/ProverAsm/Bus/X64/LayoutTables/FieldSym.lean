module

public import Elf.X64.Sym.LinNorm
public import Elf.X64.Sym.LinSpec
public import Common.Clmul.Rust

/-!
# The verifier's field words as symbolic values

What `Lin.check` compares the verifier's field code with, besides `xorS`: `Lin.reduceShortS`, `reduce` without
the high word's top bit, which a carry-less product of words leaves clear, and `Lin.spreadS`, valued as
`Common.Clmul.Rust`'s `reduce` and `spread` (`eval_redS`, `eval_spreadS`). The walk's loads of an `E` at region
`r` as the variables `v` to `v + 2` (`ldVars`, `ldEnv`), which `Lin.lin` reads as keys: `eval_ldVars`. A walk's
word over an earlier cut's values: its variables replaced by them (`substV`, `eval_substV`).
-/

namespace ProverAsm.Bus.X64.LayoutTables

open NativeRustcX64 NativeRustcX64.Sym
open NativeRustcVm.Field (reduce spread)

@[expose] public section

/-- `a ^^^ b`. -/
def xorS (a b : Sym) : Sym := .bin .xor .W64 a b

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

/-- The variables replaced by their values `σ` (the variable itself where `σ` has none); `none` on a term
that reads anything but variables and literals. -/
def substV (σ : List (Nat × Sym)) : Sym → Option Sym
  | .lit n => some (.lit n)
  | .var j => some ((σ.lookup j).getD (.var j))
  | .bin op w a b =>
    match substV σ a, substV σ b with
    | some a', some b' => some (.bin op w a' b')
    | _, _ => none
  | .un op w a => (substV σ a).map (.un op w)
  | .tern op w a b c =>
    match substV σ a, substV σ b, substV σ c with
    | some a', some b', some c' => some (.tern op w a' b' c')
    | _, _, _ => none
  | _ => none

/-- The environment whose variable `v + j` is the load of 8 bytes at offset `8j` of region `r`. -/
def ldEnv (env : Env) (r v : Nat) : Env := { env with vars := fun i => env.load r (8 * (i - v)) 8 }

end

public section

variable [Kraken.Labels] (env : Env)

/-- `Lin.reduceShortS` is `reduce` when the high word's top bit is clear. -/
theorem eval_redS (lo hi : Sym) (h : hi.eval env >>> 63 = 0#64) :
    (Lin.reduceShortS lo hi).eval env = reduce (lo.eval env) (hi.eval env) :=
  (Lin.eval_reduceShortS env lo hi h).trans (Lin.eval_reduceS env lo hi)

theorem eval_spreadS (a : Sym) : (Lin.spreadS a).eval env = spread (a.eval env) := Lin.eval_spreadS env a

omit [Kraken.Labels] in
theorem ldEnv_var (r v j : Nat) : (ldEnv env r v).vars (v + j) = env.load r (8 * j) 8 := by
  simp only [ldEnv, Nat.add_sub_cancel_left]

/-- **The variables replaced by their values** keep the value. -/
theorem eval_substV {σ : List (Nat × Sym)} {env' : Env}
    (hv : ∀ j, env'.vars j = ((σ.lookup j).getD (.var j)).eval env) :
    ∀ {s t : Sym}, substV σ s = some t → s.eval env' = t.eval env
  | .lit n, t, h => by simp only [substV, Option.some.injEq] at h; subst h; rfl
  | .var j, t, h => by simp only [substV, Option.some.injEq] at h; subst h; exact hv j
  | .bin op w a b, t, h => by
    simp only [substV] at h
    split at h
    · rename_i a' b' ha hb
      cases h
      simp only [Sym.eval, eval_substV hv ha, eval_substV hv hb]
    · cases h
  | .un op w a, t, h => by
    simp only [substV, Option.map_eq_some_iff] at h
    obtain ⟨a', ha, rfl⟩ := h
    simp only [Sym.eval, eval_substV hv ha]
  | .tern op w a b c, t, h => by
    simp only [substV] at h
    split at h
    · rename_i a' b' c' ha hb hc
      cases h
      simp only [Sym.eval, eval_substV hv ha, eval_substV hv hb, eval_substV hv hc]
    · cases h
  | .reg _, _, h | .ptr _ _, _, h | .label _, _, h | .load _ _ _, _, h | .loadx _ _ _ _, _, h | .retAddr, _, h
  | .vreg _ _, _, h | .ite _ _ _, _, h => by simp only [substV] at h; cases h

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
