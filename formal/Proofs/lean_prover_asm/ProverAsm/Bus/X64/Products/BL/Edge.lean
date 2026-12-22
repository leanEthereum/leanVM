module

public import ProverAsm.Bus.X64.Products.BL.Cuts
public import ProverAsm.Bus.X64.Products.R.Cuts
public import ProverAsm.Bus.X64.Products.WalkOk

/-!
# `BL`'s edges: the check of a walk's leaves

A walk from a cut of tree `t` ends at a cut of `cuts t`, at the next tree's head (`next t`: `hd 1`,
`hd 2`, then `R`'s `rt`), at a call returning to a cut, at a call of a stop entry (`stopSites`), or
at one of the stops a cut's facts refute (`refuted`: 403, a fourth group of sixteen headers,
`D ≥ 64`; 536, a capacity of `2^64 - 1`; the `infeasible` calls). `walkB A Bs` is `Products.walkOk`
with `BL`'s callees (`callee`: `malloc`'s block in RAX) and stops, and every call returning to `A`'s
`ret` (`retsOk`, which gives the walk's `RetOk`: `walkB_retOk`).
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The head after tree `t`: tree `t + 1`'s, or `R`'s `rt` after tree 2. -/
def next (t : Nat) : Cut2 := if t < 2 then hd (t + 1) else rt

/-- The cuts a walk of tree `t` ends at. -/
def tgts (t : Nat) : List Cut2 := cuts t ++ [next t]

/-- The stops a cut's facts refute: 403 (`D ≥ 64`), 536 (a capacity of `2^64 - 1`), the
infeasible calls. -/
def refuted : List Nat := [403, 536] ++ infeasible

/-- The callees, by their return directive: `malloc`'s block in RAX (`layers`' 44, `next`'s 60, the
root's 77); the others' results unused, their ranges none of the cut's. -/
def callee : Nat → Callee
  | 339 => { res := [(.rax, 44)] }
  | 670 => { res := [(.rax, 60)] }
  | 616 => { res := [(.rax, 77)] }
  | 1130 => { res := [(.rax, 77)] }
  | _ => {}

/-- A walk's calls return to `A`'s `ret`. -/
def retsOk (A : Cut2) : Option (List Leaf) → Bool
  | some lv => lv.all fun l => match l.stop with
    | .call _ n => n == A.ret
    | .callAt _ n => n == A.ret
    | _ => true
  | none => false

/-- A walk of `BL` from `A`: its leaves checked (`walkOk`), its calls returning to `A`'s `ret`. -/
def walkB (A : Cut2) (Bs : List Cut2) (w : Option (List Leaf)) : Bool :=
  walkOk callee (refuted ++ stopSites) A Bs w && retsOk A w

theorem walkB_walkOk {A : Cut2} {Bs : List Cut2} {w : Option (List Leaf)} (h : walkB A Bs w = true) :
    walkOk callee (refuted ++ stopSites) A Bs w = true :=
  (Bool.and_eq_true _ _ ▸ h).1

/-- **A `walkB` walk's calls return to `A`'s `ret`.** -/
theorem walkB_retOk [Host] {A : Cut2} {Bs : List Cut2} {lv : List Leaf} (h : walkB A Bs (some lv) = true)
    {k : Nat} {g : Nat → BitVec 64} {d : MachineData} :
    AllOf (fun lf => lf.stop.RetOk (A.envAt k g d) k) lv := by
  have h2 : retsOk A (some lv) = true := (Bool.and_eq_true _ _ ▸ h).2
  have hall : ∀ l ∈ lv, l.stop.RetOk (A.envAt k g d) k := fun l hl => by
    have h' := List.all_eq_true.mp h2 l hl
    revert h'
    cases l.stop with
    | call f n => intro h'; simp only [beq_iff_eq] at h'; simp only [Stop.RetOk, h']; rfl
    | callAt t n => intro h'; simp only [beq_iff_eq] at h'; simp only [Stop.RetOk, h']; rfl
    | _ => intro _; trivial
  clear h h2
  induction lv with
  | nil => trivial
  | cons l lv ih =>
    exact ⟨hall l (List.mem_cons_self ..), ih fun l' hl' => hall l' (List.mem_cons_of_mem _ hl')⟩

/-! ## The refuted stops -/

/-- `D`'s bits `112` are `48`: the walk from `c389` reaches 403 when this is false. -/
def d112eq : SBool := .cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 26)) (.lit 112)) (.lit 48)

/-- The `fours`' capacity (ghost 93) is `2^64 - 1`: the walk from `c505` reaches 536 when this is
true. -/
def capMax : SBool := .cmp .eq .W64 (.var 93) (.lit 18446744073709551615)

section
variable [Kraken.Labels]

/-- A leaf's first condition holds. -/
theorem condsOk_head {env : Env} {cs : List (SBool × Bool)} {c : SBool × Bool} (h : cs.head? = some c)
    (hc : CondsOk env cs) : c.1.eval env = c.2 := by
  cases cs with
  | nil => cases h
  | cons c' cs => cases h; exact hc.1

/-- **403 is refuted**: with `48 ≤ D < 64`, `D`'s bits `112` are `48`. -/
theorem stop403 {env : Env} {l : Leaf} (h : l.conds.head? = some (d112eq, false)) (hc : CondsOk env l.conds)
    (h48 : 48 ≤ (env.vars 26).toNat) (h64 : (env.vars 26).toNat < 64) : False := by
  have h1 := condsOk_head h hc
  obtain ⟨n, hn, hD⟩ : ∃ n, n = (env.vars 26).toNat ∧ env.vars 26 = BitVec.ofNat 64 n :=
    ⟨_, rfl, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
  rw [← hn] at h48 h64
  simp only [d112eq, SBool.eval, Sym.eval, hD] at h1
  revert h1
  interval_cases n <;> decide

/-- **536 is refuted**: a capacity below `2^63` is not `2^64 - 1`. -/
theorem stop536 {env : Env} {l : Leaf} (h : l.conds.head? = some (capMax, true)) (hc : CondsOk env l.conds)
    (hcap : (env.vars 93).toNat < 2 ^ 63) : False := by
  have h1 := condsOk_head h hc
  have h2 : env.vars 93 = BitVec.ofNat 64 18446744073709551615 := by
    simp only [capMax, SBool.eval, Sym.eval, CmpOp.apply, low, beq_iff_eq, Width.bits, BitVec.setWidth_eq] at h1
    exact h1
  rw [h2] at hcap
  exact absurd hcap (by decide)

end

end

end ProverAsm.Bus.X64.Products.BL
