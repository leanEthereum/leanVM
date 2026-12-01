module

public import X86.Pilot.MTGate
public import X86.Cfg.PoolCtxOk

/-!
# The idle pool at the multithreaded statement's entry

`idleP_preMT`: at the entry of the multithreaded end statement (`PreMT`, the main thread alone), the pool is idle
(`IdleP`, no worker).
-/

namespace X86.Pilot.PoolGate

open X86 X86.Conc X86.Conc.Rel X86.Conc.SitesW X86.End X86.EndMT X86.NonVacuity X86.Pilot.EndGate X86.Pilot.MTGate

@[expose] public section

section
variable [Host]

/-- `POOL`'s word at `o` plus `i`, from `POOL`'s address. -/
theorem poolA_add (o i : Nat) : poolA (Int64.ofNat o) + BitVec.ofNat 64 i = poolAddr + BitVec.ofNat 64 (o + i) := by
  unfold poolA poolAddr
  rw [Int64.toBitVec_add, show poolL = poolLabel from rfl]
  have : (Int64.ofNat o).toBitVec = BitVec.ofNat 64 o := rfl
  rw [this, BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Host] in
/-- A load of `n ≤ 8` mapped bytes reads a natural number below `2^64`. -/
theorem loadInt_nat {d : DataMem} {a : BitVec 64} {n : Nat} (hn : n ≤ 8)
    (h : ∀ i < n, (d.get? (a + BitVec.ofNat 64 i)).isSome) :
    ∃ v : Nat, v < 2 ^ 64 ∧ Mem.loadInt d a n = some (v : Int) := by
  rw [X86.Sym.loadInt_of_get? d a n (fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi ↦ by
    have := h i hi
    revert this
    cases d.get? (a + BitVec.ofNat 64 i) <;> simp]
  obtain ⟨h0, h1⟩ := X86.Sym.ofBytes_nonneg_lt ((List.range n).map fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0)
  simp only [List.length_map, List.length_range] at h1
  refine ⟨(Int.ofBytes ((List.range n).map fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0)).toNat, ?_, ?_⟩
  · generalize Int.ofBytes ((List.range n).map fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0) = X at h0 h1
    have h2 : X.toNat < 2 ^ (8 * n) := by
      rw [Int.toNat_lt h0, Int.natCast_pow]
      exact_mod_cast h1
    exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [Int.toNat_of_nonneg h0]

variable [AllocModel]

/-- **The idle pool at the multithreaded statement's entry**, the main thread `t` alone. -/
theorem idleP_preMT {T : Target} {errno : BitVec 64 → BitVec 64 → Prop} {σ : CState} {t : Thread} {e : Env}
    (hpre : PreMT T errno σ t) (ht : σ.threads e.i0 = some t) (hrun : t.status = .run)
    (hnone : ∀ j, j ≠ e.i0 → σ.threads j = none) (qw : Nat → Nat) :
    IdleP e σ [] [] 0 qw := by
  have ha := hpre.pre.1
  have hpm : Mapped σ.mem poolAddr 72 := (ha.statics _ _ (by simp [staticsOf])).1
  have hnm : Mapped σ.mem numThreadsAddr 8 := (ha.statics _ _ (by simp [staticsOf])).1
  obtain ⟨v, hv, hvl⟩ := loadInt_nat (d := σ.mem) (a := poolA (Int64.ofNat 32)) (n := 8) (by decide) fun i hi ↦ by
    rw [poolA_add]; exact hpm _ (by omega)
  obtain ⟨T', hT', hTl⟩ := loadInt_nat (d := σ.mem) (a := numThreadsAddr) (n := 8) (by decide) fun i hi ↦ hnm i hi
  have hT : T' ≤ 2 ^ 32 := by
    have h := hpre.threads
    unfold numThreads word at h
    have e1 : (tdata t σ.mem).dmem = σ.mem := rfl
    rw [e1, hTl, Option.getD_some, BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)] at h
    simpa using h
  exact idleP_start ht hrun ha.inTask hnone ha.poolIdle ⟨v, hv, hvl⟩ hT hTl qw

end

end

end X86.Pilot.PoolGate
