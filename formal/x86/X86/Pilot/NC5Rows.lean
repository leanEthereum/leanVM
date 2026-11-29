module

public import X86.Pilot.NC5Walks

/-! `keccak_gkr::open::slices`' pool task: the 64 row walks decided. -/

namespace X86.Pilot.NC5Walks

open X86.Sym

@[expose] public section

theorem wR_ok : ∀ r < 64, rOk r = true := by decide +kernel

theorem wR_some {r : Nat} (hr : r < 64) : ∃ lf, wR r = some [lf] ∧ rLeaf r lf = true := by
  have h := wR_ok r hr
  unfold rOk at h
  split at h
  next lf hl => exact ⟨lf, hl, h⟩
  next => exact absurd h Bool.false_ne_true

end

end X86.Pilot.NC5Walks
