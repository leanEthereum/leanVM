module

public import X86.Auto.DedupByCuts
public import X86.Auto.DedupByDefs
public import X86.Auto.ViewLoad
public meta import X86.Sym

/-!
# `dedup_by_key`: generic kit and the entry

`sepEntry`: the block cell, owned in the contract, read-only in the entry's views.
-/

namespace X86.Auto.DedupBy

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Auto.V
  X86.Code.F.Dedup_by_afb84cc7

@[expose] public section

section
variable [AllocModel] {d : DataMem} {a b c e : Rng}

theorem sepEntry (h : Sep d [a, b, c] [e]) : Sep d [a, b] [c, e] := by
  have hp := h.pw
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
    false_imp_iff, implies_true, and_true, List.Pairwise.nil] at hp
  obtain ⟨⟨hab, hac⟩, hbc⟩ := hp
  refine ⟨fun x hx => h.map x ?_, fun x hx => h.nw x ?_, fun x hx => h.reg x ?_, ?_, ?_⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; exact hx
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; exact hx
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; exact hx
  · exact .cons (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact hab)
      (.cons (fun _ h => nomatch h) .nil)
  · intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hac
    · exact h.ro _ (by simp) _ (by simp)
    · exact hbc
    · exact h.ro _ (by simp) _ (by simp)

end

end

end X86.Auto.DedupBy
