module

public import X86.Cfg.SpecWWalk

/-!
# Blocks whose every step's writes are confined

`exec_thenW` is `exec_then` for `wstep W`: where the block's final state's writes lie in `W`, every step of the block
writes only in `W`, since the executor's writes only grow (`exec_le`) and each directive is at most one step
(`stepD_okW`).
-/

namespace X86

namespace Sym

@[expose] public section

/-- A block's writes only grow. -/
theorem exec_le : ∀ {ds : List Directive} {S S' : SState} {x : Exit}, exec ds S = some (S', x) → MemLe S.mem S'.mem
  | [], S, S', x, h => by
    cases h
    exact MemLe.refl _
  | d :: ds, S, S', x, h => by
    cases hd : stepD d S with
    | none => simp [exec, hd] at h
    | some r =>
      obtain ⟨S₁, x₁⟩ := r
      cases x₁ with
      | fall =>
        simp only [exec, hd] at h
        exact (stepD_le hd).trans (exec_le h)
      | _ =>
        cases ds with
        | cons _ _ => simp [exec, hd] at h
        | nil =>
          simp only [exec, hd, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact stepD_le hd

section
variable [XHostV] {env : Env}

/-- **A block, its steps confined** to `W`, which holds its final state's writes (`exec_sound`). -/
theorem exec_soundW {W : BitVec 64 → Prop} {ds : List Directive} {k : Nat} (hk : ds.IsInfixAt Host.prog k)
    {S S' : SState} {x : Exit} (hx : exec ds S = some (S', x)) (hwf : env.WF)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    (hcov : ∀ a, Written env S' a → W a) {m : MachineData} (hm : Match env S m) :
    Eventually (wstep W) (fun st => Match env S' st.data ∧ PcOk env x (Host.addrOf (k + ds.length)) st)
      ⟨m, Host.addrOf k⟩ := by
  induction ds generalizing k S m with
  | nil =>
    cases hx
    exact .done _ ⟨hm, rfl⟩
  | cons d ds ih =>
    have hd' := hk.cons
    cases hd : stepD d S with
    | none => simp [exec, hd] at hx
    | some r =>
      obtain ⟨S₁, x₁⟩ := r
      cases x₁ with
      | fall =>
        simp only [exec, hd] at hx
        have hlen : k + 1 + ds.length = k + (d :: ds).length := by
          simp [Nat.add_assoc, Nat.add_comm 1]
        have h1 : ∀ a, Written env S₁ a → W a := fun a ha => hcov a (ha.of_le (exec_le hx))
        refine Eventually.bindW (stepD_okW hk hwf hm hd nofun (fun a ha => h1 a (ha.of_le (stepD_le hd))) h1)
          fun st ⟨hm₁, hpc⟩ => ?_
        obtain ⟨m₁, pc⟩ := st
        simp only [PcOk] at hpc
        subst hpc
        have := ih hd'.2 hx (by rw [hlen]; exact hret) hm₁
        rwa [hlen] at this
      | _ =>
        cases ds with
        | cons _ _ => simp [exec, hd] at hx
        | nil =>
          simp only [exec, hd, Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx
          exact stepD_okW hk hwf hm hd hret (fun a ha => hcov a (ha.of_le (stepD_le hd))) hcov

/-- **A block run from `m` at its address, its steps confined**, then `cont` from where it ends (`exec_then`). -/
theorem exec_thenW {W : BitVec 64 → Prop} {ds : List Directive} {k : Nat} {S S' : SState} {x : Exit}
    {m : MachineData} {R : MachineState → Prop} (hk : ds.IsInfixAt Host.prog k) (hx : exec ds S = some (S', x))
    (hwf : env.WF) (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    (hcov : ∀ a, Written env S' a → W a) (hm : Match env S m)
    (cont : ∀ st, Match env S' st.data → PcOk env x (Host.addrOf (k + ds.length)) st →
      Eventually (wstep W) R st) :
    Eventually (wstep W) R ⟨m, Host.addrOf k⟩ :=
  Eventually.bindW (exec_soundW hk hx hwf hret hcov hm) fun st h => cont st h.1 h.2

/-- `exec_thenW` from a machine state at the block's address. -/
theorem exec_atW {W : BitVec 64 → Prop} {ds : List Directive} {k : Nat} {S S' : SState} {x : Exit}
    {st : MachineState} {R : MachineState → Prop} (hk : ds.IsInfixAt Host.prog k) (hx : exec ds S = some (S', x))
    (hwf : env.WF) (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    (hcov : ∀ a, Written env S' a → W a) (hpc : st.pc = Host.addrOf k) (hm : Match env S st.data)
    (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (k + ds.length)) st' →
      Eventually (wstep W) R st') :
    Eventually (wstep W) R st := by
  obtain ⟨m, pc⟩ := st
  cases hpc
  exact exec_thenW hk hx hwf hret hcov hm cont

end

end

end Sym

end X86
