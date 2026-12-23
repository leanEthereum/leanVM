module

public import ProverAsm.Layout.X64.Build.D4Cuts

/-!
# D4's panics are unreachable

A walk of D4 reaches a panic only by a leaf whose conditions are one of `panicsD4`'s (`stopPanic`). Each is false:

- `bzhi_false`: `bzhi(i, 16)` is below `2^16`, never above `65535`;
- `workers_false`: `n & n = 0` makes `n = 0`, below `2`, where `n` is the workers' count `g 84 + g 85`;
- `count_false`: the cell's count (its `u32` at `24`) is below `g_powers`' length (ghost 26), as `BuildPre`'s
  `CountsBelowSpan` gives.

`stop_panic` turns an accepted stop leaf into a panic's conditions holding.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

section
variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
/-- A 64-bit value's low 64 bits are itself. -/
theorem low64 (x : BitVec 64) : low .W64 x = x := BitVec.setWidth_eq x

omit [Kraken.Labels] in
/-- A 64-bit value zero-extended is itself. -/
theorem ext64 (x : BitVec 64) : ext .W64 x = x := BitVec.setWidth_eq x

/-- **`bzhi(i, 16)` is never above `65535`.** -/
theorem bzhi_false : ¬ (∀ c ∈ pBzhi, c.1.eval env = c.2) := fun h => by
  have h1 := h _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low64, Bool.and_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne] at h1
  obtain ⟨h1, h2⟩ := h1
  have h16 : (low .W8 (BitVec.ofNat 64 16)).toNat = 16 := by decide
  rw [h16] at h1 h2
  generalize BitVec.setWidth 16 (env.vars 233) = z at h1 h2
  have hz : (ext .W64 (BitVec.setWidth Width.W64.bits z)).toNat = z.toNat := by
    have hz64 : z.toNat < 2 ^ 64 := Nat.lt_trans z.isLt (by decide)
    simp only [ext, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (a := z.toNat) (by exact hz64), Nat.mod_eq_of_lt hz64]
  generalize ext .W64 (BitVec.setWidth Width.W64.bits z) = v at h1 h2 hz
  have hlt : v.toNat < 65536 := hz ▸ z.isLt
  rw [BitVec.ult, decide_eq_false_iff_not] at h1
  have h65 : (BitVec.ofNat 64 65535).toNat = 65535 := by decide
  rw [h65] at h1
  exact h2 (BitVec.eq_of_toNat_eq (by rw [h65]; omega))

/-- **A worker exists**: `n & n = 0` and `n` not below `2` contradict, `n` the workers' count. -/
theorem workers_false : ¬ (∀ c ∈ pWorkers, c.1.eval env = c.2) := fun h => by
  have h1 := h _ List.mem_cons_self
  have h2 := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [nW4, SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low64, ext64, beq_iff_eq,
    BitVec.and_self] at h1 h2
  rw [BitVec.add_comm, h1] at h2
  exact absurd h2 (by decide)

/-- **The cell's count is below `g_powers`' length**: the count read (`u32` at `24` of region `rN`) below the value
of ghost 26. -/
theorem count_false (h : (env.load rN 24 4).toNat < (env.vars 26).toNat) :
    ¬ (∀ c ∈ pCount, c.1.eval env = c.2) := fun hc => by
  have h1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low64, Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with h1 | h1
  · rw [BitVec.ult, decide_eq_true_eq] at h1
    omega
  · rw [← h1] at h
    omega

end

section
variable [Kraken.Labels]

/-- **A stop leaf `stopPanic` accepts, its conditions holding**, holds a panic's conditions. -/
theorem stop_panic {ps : List (List (SBool × Bool))} {lf : Leaf} (h : stopPanic ps lf = true) {j : Nat}
    (hs : lf.stop = .at j) (hj : j ∈ stopSites) {env : Env} (hc : CondsOk env lf.conds) :
    ∃ p ∈ ps, ∀ c ∈ p, c.1.eval env = c.2 := by
  unfold stopPanic at h
  rw [hs] at h
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem, List.any_eq_true,
    List.all_eq_true] at h
  rcases h with h | ⟨p, hp, hall⟩
  · have h' : stopSites.contains j = true := List.contains_iff_mem.mpr hj
    rw [h] at h'
    cases h'
  · refine ⟨p, hp, fun c hcp => ?_⟩
    exact mem_of_allOf hc (hall c hcp)

end

end

end ProverAsm.Layout.X64.Build
