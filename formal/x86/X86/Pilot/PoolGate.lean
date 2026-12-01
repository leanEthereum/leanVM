module

public import X86.Pilot.MTGate
public import X86.Cfg.PoolCtxOk

/-!
# The idle pool at the multithreaded statement's entry

`idleP_preMT`: at the entry of the multithreaded end statement (`PreMT`, the main thread alone), the pool is idle
(`IdleP`, no worker), given `published` zero (`hpub`: the trusted precondition's `poolIdleOff` leaves `published`
out). `gate_pub`: the gate's machine (`MTGate.gateMachine`) has `published` zero, so the hypothesis is satisfiable
together with every hypothesis of the statement (`MTGate.mt_hyps`'s witness).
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

/-- **The idle pool at the multithreaded statement's entry**, the main thread `t` alone, `published` zero. -/
theorem idleP_preMT {T : Target} {errno : BitVec 64 → BitVec 64 → Prop} {σ : CState} {t : Thread} {e : Env}
    (hpre : PreMT T errno σ t) (ht : σ.threads e.i0 = some t) (hrun : t.status = .run)
    (hnone : ∀ j, j ≠ e.i0 → σ.threads j = none)
    (hpub : ∀ i < 4, σ.mem.get? (poolAddr + BitVec.ofNat 64 (0x34 + i)) = some 0) (qw : Nat → Nat) :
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
  exact idleP_start ht hrun ha.inTask hnone ha.poolIdle hpub ⟨v, hv, hvl⟩ hT hTl qw

end

/-- **The gate's machine has `published` zero**: `POOL`'s 72 bytes are zero in the gate's state. -/
theorem gate_pub (gb input : List UInt8) (cap : Nat) (entry : Int64) (b : Nat) :
    letI := codeXHost; letI := pool;
    ∀ i < 4, (gateMachine gb input cap entry b).mem.get? (poolAddr + BitVec.ofNat 64 (0x34 + i)) = some 0 := by
  letI := codeXHost
  letI := pool
  intro i hi
  obtain ⟨p1, p2, n1, n2, ap⟩ := statics_low
  unfold Apart at ap
  have hd := data_low
  have ht := tlsA_eq
  have a0 : errA ≠ poolAddr + BitVec.ofNat 64 (0x34 + i) := by unfold errA; bv_omega
  have a1 : numThreadsAddr ≠ poolAddr + BitVec.ofNat 64 (0x34 + i) := by bv_omega
  show (gateMem2 gb input cap).get? _ = _
  unfold gateMem2
  rw [EndGate.get?_insert_ne a0, EndGate.get?_insert_ne a1]
  have b1 : ¬ InRange (BitVec.ofNat 64 tlsA) 1 (poolAddr + BitVec.ofNat 64 (0x34 + i)) := by
    unfold InRange; bv_omega
  have b2 : ¬ InRange numThreadsAddr 8 (poolAddr + BitVec.ofNat 64 (0x34 + i)) := by unfold InRange; bv_omega
  have b3 : InRange poolAddr 72 (poolAddr + BitVec.ofNat 64 (0x34 + i)) := by unfold InRange; bv_omega
  show (statW _).get? _ = _
  unfold statW
  rw [fill_get _ _ _ 1 (by decide), ite_eq_right b1, fill_get _ _ _ 8 (by decide), ite_eq_right b2,
    fill_get _ _ _ 72 (by decide), ite_eq_left b3]

end

end X86.Pilot.PoolGate
