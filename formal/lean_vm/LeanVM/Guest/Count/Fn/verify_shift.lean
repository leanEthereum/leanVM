/-
  LeanVM.Guest.Count.Fn.verify_shift

  `verify_shift`'s words at the deployed frame sizes on a table of height `2^τ`, `0 < τ ≤ 28`
  (`vsh_totalLeOn_fs`), from its words certificate.
-/

module

public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Memory.GuestWords
public import LeanVM.Guest.Memory.Static
public import LeanVM.Guest.Memory.SizeTotal
public import LeanVM.Guest.Value.Bits
public import LeanVM.Guest.Data.NameStrings

/-!
# `verify_shift`'s words

Its words certificate bounds a tree on `args[2] = g^τ`, `0 < τ`, by `633 + 87τ`: its frame, its buffers
(`rounds` of `6(τ + 1)` words), its loop's run of `τ` iterations and its loop's frame, charged once as the run's
phantom frame and once as the untaken call's tail. At `τ ≤ 28`, at most `3069` (`vsh_totalLeOn_fs`), the words
`verify_sub`'s count takes it within (`Budget.vsBs0`).
-/

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest LeanVM.Guest.Value
open LeanVM.Protocol.Verifier

@[expose] public section

/-- `verify_shift`'s words certificate: under `args[2] = g^τ`, `0 < τ`, at most `633 + 87τ`. -/
theorem vsh_cert : ∃ ks, wcertOf fn_idx% «verify_shift» = .stat [(2, gT), (2, 0)]
    ⟨633, [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 81)]⟩ ks :=
  ⟨_, by rw [wcertOf_of_idx (j := idx% «verify_shift») (by decide +kernel)]; rfl⟩

/-- **`verify_shift` within `3069` words** on a table of height `2^τ`, `0 < τ ≤ 28`. -/
theorem vsh_totalLeOn_fs : TotalLeOn coreProgram B2C.fs fn_idx% «verify_shift»
    (fun a => ∃ τ, 0 < τ ∧ τ ≤ 28 ∧ a.getD 2 0 = gen ^ τ) fun _ => 3069 := by
  intro rd t args rets hn ⟨τ, h0, h28, ha⟩ hv hb
  obtain ⟨ks, hcf⟩ := vsh_cert
  rw [gen_pow_eq_ofK] at ha
  have hlt : τ < 2 ^ 64 - 1 := by omega
  have hpre : ArgsPre [(2, gT), (2, 0)] args := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨τ, by simp [preLt], hlt, ha⟩
    · exact ⟨τ, by simp [preLt, gT, Nat.blt_eq, h0], hlt, ha⟩
  have h := fs_total_le_of_stat hcf hn hv hb hpre
  have he : argExp args 2 = τ := by rw [argExp, ha, logG_spec hlt]
  simp only [Aff.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, he] at h
  show t.total B2C.fs ≤ 3069
  omega

end
end LeanVM.Guest.Count
