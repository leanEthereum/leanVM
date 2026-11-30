module

public import X86.Cfg.ConcLiftR
public import X86.Cfg.ConcLiftOx
public import X86.Cfg.ConcLiftTraps

/-!
# The pool's obligations are unsatisfiable for the ingested program

In `X86.Code.prog`, `stable_parallel::dispatch` is a trap (`X86.Code.trap4`: its label, then `ud2` as data), where
Kraken's step faults (`dispatch_stuck`). The pool's code (`dispatch`, its drain, the worker loop) is not ingested.
So for an oracle that does not implement `dispatch` (`binOracle` does not) and a task other than `dispatch`, each of
the pool's obligations holds only where no state meets `DispatchPre` (`poolCode2_dead`, `poolCode2I_dead`,
`poolCode2D_dead`, `poolCode2DA_dead`, `poolCode2R_dead`): a run from `dispatch`'s entry can neither return there at
once (RSP would be 8 above itself) nor take a step. Every lift theorem taking one of them as a hypothesis
(`ConcLift*`, `MTLift*`) is therefore vacuous for this program. It says something only once the pool's code is
ingested, which needs Kraken's `lock xadd`, `lock inc` and `lock dec`.
-/

namespace X86.Conc

open X86.End

@[expose] public section

variable [Host]

/-- `dispatch`'s trap in the program. -/
theorem dispatch_placed (h : Host.prog = X86.Code.prog) : Placed X86.Code.trap4 X86.Code.p312Offset :=
  Placed.of_labelsAt (by rw [h]; exact X86.Code.labels_ok) (by rw [h]; exact X86.Code.p312_in)

/-- **Kraken's step faults at `dispatch`** in the program. -/
theorem dispatch_stuck (h : Host.prog = X86.Code.prog) (s : MachineState) (Q : MachineState → Prop)
    (hs : s.pc = Labels.label dispatchLabel) : ¬ step1 Host.exe s Q := by
  obtain ⟨d, pc⟩ := s
  cases hs
  exact trap_stuck (l := dispatchLabel) (bs := ByteArray.mk #[15, 11]) (dispatch_placed h) rfl d Q

omit [Host] in
theorem rsp_ne_add8 (c : MachineData) : rspOf c ≠ rspOf c + 8#64 := by
  intro hrsp
  have h8 : rspOf c + 8#64 - rspOf c = (8#64 : BitVec 64) := by
    bv_omega
  have h0 : rspOf c + 8#64 - rspOf c = (0#64 : BitVec 64) := by rw [← hrsp, BitVec.sub_self]
  exact absurd (h8.symm.trans h0) (by decide)

/-- The disciplined step of a thread at `dispatch`, not an external entry, has no outcome. -/
theorem not_dexec_at_dispatch (h : Host.prog = X86.Code.prog) {O : Oracle} {σ : CState} {g : Ghost} {i : Nat}
    {t : Thread} (ht : σ.threads i = some t) (hr : t.status = .run) (hpc : t.pc = Labels.label dispatchLabel)
    (hext : ¬ O.isExt (Labels.label dispatchLabel)) {Q : CState × Ghost → Prop} : ¬ dexec O σ g i Q := by
  intro hd
  have hnx : ¬ O.isExt t.pc := by rw [hpc]; exact hext
  have hA := hd t ht hr
  cases hl : lockedAt t.pc
  · exact dispatch_stuck h _ _ hpc (hA.2.2 hnx hl)
  · exact dispatch_stuck h _ _ hpc (hA.2.1 hnx hl)

variable {P : PoolModel} {O : Oracle} {D : Nat} {F : TaskFamily}

/-- **`PoolCode2` holds for no `dispatch` entry** of the program. -/
theorem poolCode2_dead (hprog : Host.prog = X86.Code.prog) (hext : ¬ O.isExt (Labels.label dispatchLabel))
    (hfn : F.fn ≠ Labels.label dispatchLabel) (h : PoolCode2 P O D F) : ∀ σ i t, ¬ DispatchPre P F D σ i t := by
  intro σ i t hpre
  have hE := h σ i t hpre
  generalize hx : ((σ, fun _ ↦ false) : AState) = x at hE
  cases hE with
  | done _ hq =>
    subst hx
    obtain ⟨⟨t', ht', -, -, hrsp, -⟩, -⟩ := hq
    rw [hpre.thread] at ht'
    cases ht'
    exact rsp_ne_add8 _ hrsp
  | step _ mid hstep _ =>
    subst hx
    have hA := (hstep.2 i ⟨t, hpre.thread, hpre.run⟩) t hpre.thread hpre.run
    have hne : t.pc ≠ F.fn := by rw [hpre.pc]; exact fun e ↦ hfn e.symm
    have hnx : ¬ O.isExt t.pc := by rw [hpre.pc]; exact hext
    exact dispatch_stuck hprog _ _ hpre.pc (hA.2.2.2 rfl hne hnx)

/-- **`PoolCode2I` holds for no `dispatch` entry** of the program. -/
theorem poolCode2I_dead {idle : Int64 → Prop} (hprog : Host.prog = X86.Code.prog)
    (hext : ¬ O.isExt (Labels.label dispatchLabel)) (hfn : F.fn ≠ Labels.label dispatchLabel)
    (h : PoolCode2I P O idle D F) : ∀ σ i t, ¬ DispatchPre P F D σ i t :=
  poolCode2_dead hprog hext hfn h.toPoolCode2

/-- **`PoolCode2D` holds for no `dispatch` entry** of the program with an entry ghost. -/
theorem poolCode2D_dead {G : CState → Thread → Ghost → Prop} (hprog : Host.prog = X86.Code.prog)
    (hext : ¬ O.isExt (Labels.label dispatchLabel)) (hfn : F.fn ≠ Labels.label dispatchLabel)
    (h : PoolCode2D P O D F G) : ∀ σ i t g, DispatchPre P F D σ i t → ¬ G σ t g := by
  intro σ i t g hpre hg
  have hE := (h σ i t g hpre hg).2
  generalize hx : (((σ, g), fun _ ↦ false) : DState) = x at hE
  cases hE with
  | done _ hq =>
    subst hx
    obtain ⟨⟨t', ht', -, -, hrsp, -⟩, -⟩ := hq
    rw [hpre.thread] at ht'
    cases ht'
    exact rsp_ne_add8 _ hrsp
  | step _ mid hstep _ =>
    subst hx
    have hA := (hstep.2 i ⟨t, hpre.thread, hpre.run⟩) t hpre.thread hpre.run
    have hne : t.pc ≠ F.fn := by rw [hpre.pc]; exact fun e ↦ hfn e.symm
    exact not_dexec_at_dispatch hprog hpre.thread hpre.run hpre.pc hext (hA.2.2 rfl hne).2

/-- **`PoolCode2DA` holds for no `dispatch` entry** of the program with an entry ghost. -/
theorem poolCode2DA_dead {G : CState → Thread → Ghost → Prop} (hprog : Host.prog = X86.Code.prog)
    (hext : ¬ O.isExt (Labels.label dispatchLabel)) (hfn : F.fn ≠ Labels.label dispatchLabel)
    (h : PoolCode2DA P O D F G) : ∀ σ i t g, DispatchPre P F D σ i t → ¬ G σ t g := by
  intro σ i t g hpre hg
  have hE := (h σ i t g hpre hg).2
  generalize hx : (((σ, g), fun _ ↦ false) : DState) = x at hE
  cases hE with
  | done _ hq =>
    subst hx
    obtain ⟨⟨t', ht', -, -, hrsp, -⟩, -⟩ := hq
    rw [hpre.thread] at ht'
    cases ht'
    exact rsp_ne_add8 _ hrsp
  | step _ mid hstep _ =>
    subst hx
    have hA := (hstep.2 i ⟨t, hpre.thread, hpre.run⟩) t hpre.thread hpre.run
    have hne : t.pc ≠ F.fn := by rw [hpre.pc]; exact fun e ↦ hfn e.symm
    exact not_dexec_at_dispatch hprog hpre.thread hpre.run hpre.pc hext (hA.2.2 rfl hne).2

/-- **`PoolCode2R` holds for no `dispatch` entry** of the program with an entry ghost. -/
theorem poolCode2R_dead {G : CState → Thread → Ghost → Prop} (hprog : Host.prog = X86.Code.prog)
    (hext : ¬ O.isExt (Labels.label dispatchLabel)) (hfn : F.fn ≠ Labels.label dispatchLabel)
    (h : PoolCode2R P O D F G) : ∀ σ i t g, DispatchPre P F D σ i t → ¬ G σ t g := by
  intro σ i t g hpre hg
  have hE := (h σ i t g hpre hg).2
  generalize hx : (((σ, g), fun _ ↦ false) : DState) = x at hE
  cases hE with
  | done _ hq =>
    subst hx
    obtain ⟨⟨t', ht', -, -, hrsp, -⟩, -⟩ := hq
    rw [hpre.thread] at ht'
    cases ht'
    exact rsp_ne_add8 _ hrsp
  | step _ mid hstep _ =>
    subst hx
    have hA := (hstep.2 i ⟨t, hpre.thread, hpre.run⟩) t hpre.thread hpre.run
    have hne : t.pc ≠ F.fn := by rw [hpre.pc]; exact fun e ↦ hfn e.symm
    exact not_dexec_at_dispatch hprog hpre.thread hpre.run hpre.pc hext (hA.2.2 rfl hne).2

end

end X86.Conc
