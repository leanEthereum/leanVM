module

public import X86.Cfg.PoolSegImage
public import X86.Cfg.PoolEndA

/-!
# A worker's depth is a function of its pc, in the binary

`wDepthFun_bin`: `WDepthFun` for the ingested program with `start` and `worker_main` at their offsets. `start`'s three
directives and `worker_main`'s follow each other (`poolDir`); the depth at each (`depAt`) changes only after an
instruction (`depAt_step`, by `decide`), and two directives at one address have no instruction between them, so they
have one depth (`depAt_eq`). The other pcs of `wDepth` (the `syscall` trap, pcs outside the pool's code) have depth 80
and are no pool pc.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Code

@[expose] public section

variable [Host]

/-- Whether a directive is an instruction. -/
def isInstrD : Option Directive → Bool
  | some (.instr _) => true
  | _ => false

omit [Host] in
theorem isInstrD_spec {o : Option Directive} (h : isInstrD o = true) : ∃ ins, o = some (.instr ins) := by
  unfold isInstrD at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

/-- The directive `i` from `start`'s entry: `start`'s three, then `worker_main`'s. -/
def poolDir (i : Nat) : Option Directive :=
  if i < 3 then F.Spawn_start_32824ac5.code[i]? else F.Stable_parallel_worker_main_b52f9916.code[i - 3]?

/-- A worker's depth at the directive `i` from `start`'s entry. -/
def depAt (i : Nat) : Nat := if i ≤ 1 then 0 else if i = 2 then 8 else wDepthQ (i - 3)

omit [Host] in
/-- **The depth changes only after an instruction.** -/
theorem depAt_step : ∀ i < 107, isInstrD (poolDir i) = true ∨ depAt i = depAt (i + 1) := by decide +kernel

omit [Host] in
theorem depAt_add3 (q : Nat) : depAt (q + 3) = wDepthQ q := by
  unfold depAt
  split
  · omega
  · split
    · omega
    · rw [Nat.add_sub_cancel]

section
variable (h : Host.prog = X86.Code.prog)
include h

theorem prog_poolDir {i : Nat} (hi : isInstrD (poolDir i) = true) :
    ∃ ins, Host.prog[F.Spawn_start_32824ac5.offset + i]? = some (.instr ins) := by
  have o2 : F.Spawn_start_32824ac5.offset = 36617 := rfl
  have o3 : F.Stable_parallel_worker_main_b52f9916.offset = 36620 := rfl
  unfold poolDir at hi
  split at hi
  · obtain ⟨ins, hins⟩ := isInstrD_spec hi
    exact ⟨ins, (F.Spawn_start_32824ac5.placed h).1.getElem? hins⟩
  · obtain ⟨ins, hins⟩ := isInstrD_spec hi
    refine ⟨ins, ?_⟩
    have := (F.Stable_parallel_worker_main_b52f9916.placed h).1.getElem? hins
    rw [o3] at this
    rw [o2, show 36617 + i = 36620 + (i - 3) by omega]
    exact this

/-- **Two directives at one address have one depth.** -/
theorem depAt_eq {i k : Nat} (hik : i ≤ k) (hk : k ≤ 107)
    (he : Host.addrOf (F.Spawn_start_32824ac5.offset + i) = Host.addrOf (F.Spawn_start_32824ac5.offset + k)) :
    depAt i = depAt k := by
  by_cases hm : ∃ m, i ≤ m ∧ m < k ∧ isInstrD (poolDir m) = true
  · obtain ⟨m, h1, h2, h3⟩ := hm
    obtain ⟨ins, hins⟩ := prog_poolDir h h3
    exact absurd he (addr_ne_of_pos (Nat.add_le_add_left h1 _) (Nat.add_lt_add_left h2 _) hins
      (Host.layout.instrSize_pos _))
  · have hc : ∀ d, i + d ≤ k → depAt i = depAt (i + d) := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        rw [ih (by omega)]
        exact (depAt_step (i + d) (by omega)).resolve_left fun hc ↦ hm ⟨i + d, by omega, by omega, hc⟩
    have := hc (k - i) (by omega)
    rwa [Nat.add_sub_cancel' hik] at this

/-- **`wDepth` by directive**: a pool pc at the directive `i` from `start`'s entry with its depth, the `syscall` trap,
or no pool pc, at 80. -/
theorem wDepth_idx {e : Env} (hkw : e.kw = F.Stable_parallel_worker_main_b52f9916.offset)
    (hks : e.ks = F.Spawn_start_32824ac5.offset) {pc : Int64} {o : Nat} (hd : wDepth e pc o) :
    (∃ i, i ≤ 107 ∧ pc = Host.addrOf (F.Spawn_start_32824ac5.offset + i) ∧ o = depAt i) ∨
      (pc = lab "syscall" ∧ o = 80) ∨ (¬ poolPc e pc ∧ o = 80) := by
  have o2 : F.Spawn_start_32824ac5.offset = 36617 := rfl
  have o3 : F.Stable_parallel_worker_main_b52f9916.offset = 36620 := rfl
  have hs : Labels.label startL = Host.addrOf (F.Spawn_start_32824ac5.offset + 0) :=
    (F.Spawn_start_32824ac5.placed h).label (j := 0) (by decide +kernel)
  have hw : Labels.label wmL = Host.addrOf (F.Stable_parallel_worker_main_b52f9916.offset + 0) :=
    (F.Stable_parallel_worker_main_b52f9916.placed h).label (j := 0) (by decide +kernel)
  rcases hd with ⟨rfl, rfl⟩ | ⟨q, hq, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨q, hq, rfl, rfl⟩ | ⟨rfl, rfl⟩ | hn
  · exact .inl ⟨0, by omega, hs, rfl⟩
  · exact .inl ⟨q, by omega, by rw [hks], by simp only [depAt, hq, ite_true]⟩
  · exact .inl ⟨2, by omega, by rw [hks], rfl⟩
  · refine .inl ⟨3, by omega, ?_, rfl⟩
    show Labels.label wmL = _
    rw [hw, o2, o3]
  · refine .inl ⟨q + 3, by omega, ?_, (depAt_add3 q).symm⟩
    rw [hkw, o2, o3, show 36617 + (q + 3) = 36620 + q by omega]
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr hn)

/-- **A worker's depth is a function of its pc** in the binary. -/
theorem wDepthFun_bin {e : Env} (hkw : e.kw = F.Stable_parallel_worker_main_b52f9916.offset)
    (hks : e.ks = F.Spawn_start_32824ac5.offset) : WDepthFun e := by
  have o2 : F.Spawn_start_32824ac5.offset = 36617 := rfl
  have o3 : F.Stable_parallel_worker_main_b52f9916.offset = 36620 := rfl
  have hpool : ∀ i, i ≤ 107 → poolPc e (Host.addrOf (F.Spawn_start_32824ac5.offset + i)) := fun i hi ↦ by
    by_cases h3 : i < 4
    · exact .inr (.inr ⟨i, h3, by rw [hks]⟩)
    · refine .inr (.inl ⟨i - 3, by omega, ?_⟩)
      rw [hkw, o2, o3, show 36617 + i = 36620 + (i - 3) by omega]
  have hsys : ∀ i, i ≤ 107 → Host.addrOf (F.Spawn_start_32824ac5.offset + i) ≠ lab "syscall" := fun i hi ↦
    pool_ne_trap h (Trap.syscall.placed h) (by decide) (by rw [o2, o3]; omega)
  intro pc o o' h1 h2
  rcases wDepth_idx h hkw hks h1 with ⟨i, hi, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hn, rfl⟩ <;>
    rcases wDepth_idx h hkw hks h2 with ⟨k, hk, he, rfl⟩ | ⟨he, rfl⟩ | ⟨hn', rfl⟩
  · rcases Nat.le_total i k with hik | hki
    · exact depAt_eq h hik hk he
    · exact (depAt_eq h hki hi he.symm).symm
  · exact absurd he (hsys i hi)
  · exact absurd (hpool i hi) hn'
  · exact absurd he.symm (hsys k hk)
  · rfl
  · rfl
  · rw [he] at hn
    exact absurd (hpool k hk) hn
  · rfl
  · rfl

end

end

end X86.Conc.Rel
