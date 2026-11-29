module

public import X86.Spec.CallFrame
public import X86.Spec.Kit

/-!
# An environment's kit

A walk's environment is a list of regions; its well-formedness is each region mapped and not wrapping, and the regions
pairwise apart. Pilots used to prove each fact by hand and each alias of a computed address by the same
`BinOp.apply`/`toNat`/`omega` block. Here: a part of a range the caller maps (`part_ok`), a well-formed environment from
the facts in context (`env_wf`), pairwise apartness of a literal list by `omega` (`pairwise_apart`), and an alias or an
alignment from its address as a number (`alias_nat`, `alias_omega`, `align_nat`, `align_omega`).
-/

namespace X86

open X86.Sym

@[expose] public section

/-- A part `(b, n)` of a range `(B, N)` mapped in `d0`, kept into `d`: mapped and not wrapping. -/
theorem part_ok {d0 d : DataMem} {B b : BitVec 64} {N n : Nat} (hm : Mapped d0 B N) (hn : NoWrap B N)
    (hk : Kept d0 d) (h1 : B.toNat ≤ b.toNat) (h2 : b.toNat + n ≤ B.toNat + N) : Mapped d b n ∧ NoWrap b n := by
  refine ⟨(mapped_sub hm hn h1 h2).of_kept hk, ?_⟩
  unfold NoWrap at hn ⊢
  omega

/-- **An alias from its address as a number**: a term evaluating to region `r`'s base plus `o`. -/
theorem alias_nat [Labels] {env : Env} {r : Nat} {b : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n))
    {x : Sym} {o : Nat} (h : (x.eval env).toNat = (b.toNat + o) % 2 ^ 64) :
    x.eval env = env.base r + BitVec.ofInt 64 (o : Int) := by
  rw [Env.base_eq hb, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [h, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]

/-- **An alignment from the base as a number.** -/
theorem align_nat {env : Env} {r : Nat} {b : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n)) {k : Nat}
    (h : b.toNat % 2 ^ k = 0) : (env.base r).toNat % 2 ^ k = 0 := by
  rw [Env.base_eq hb]
  exact h

end

/-- Closes `List.Pairwise (Apart …)` over a literal list of regions (an environment's), each pair by `omega` on the
regions' places as numbers in context. -/
macro "pairwise_apart" : tactic => `(tactic| (
  simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true, List.forall_mem_cons]
  repeat' apply And.intro
  all_goals first | trivial | (unfold Apart; omega)))

/-- Closes an environment's `WF`: each region mapped by a fact in context (`part_ok` gives them), its no-wrap and the
pairwise apartness by `omega` on the places as numbers in context. -/
macro "env_wf" : tactic => `(tactic| (
  refine Env.wf_of ?_ (by pairwise_apart)
  simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf, and_true]
  repeat' apply And.intro
  all_goals first | assumption | (unfold NoWrap; omega)))

/-- Closes an alias's obligation: the term's value as a number by `simp` with the given facts (registers, loads,
places), then `omega`. -/
macro "alias_omega" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  apply alias_nat rfl
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_ofNat, Width.bits, $ts,*]
  omega))

/-- Closes an alignment's obligation by `omega` on the base's place as a number in context. -/
macro "align_omega" : tactic => `(tactic| (apply align_nat rfl; omega))

end X86
