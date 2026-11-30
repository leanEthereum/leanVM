module

public import X86.Pilot.ExecScalarsLinkWr

/-!
# `cpu::execute::execute_scalars`: the link's writes, decoded

The cells after a change that keeps the pages (`cellW_keep`) or writes one cell's state byte (`cellW_st`); a vector
of pairs after its slot `i` is written, pushed when `i` is its length (`pairAt_upd`).
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsRead

@[expose] public section

variable [AllocModel] {d d' : DataMem} {M : BitVec 64}

omit [AllocModel] in
/-- **The cells, the pages kept.** -/
theorem cellW_keep (h : ∀ j < lenAt d M, Agree d d' (pptr d M j) 1572864) : cellW d' d M = (memOf d M).cell := by
  funext c
  unfold cellW
  show _ = if c / 65536 < lenAt d M then cellOf d (cellAddr d M c) else CellW.unw
  by_cases hj : c / 65536 < lenAt d M
  · simp only [hj, ↓reduceIte]
    exact cellOf_congr fun i hi => by
      rw [cell_add]
      exact h _ hj _ (by omega)
  · simp only [hj, ↓reduceIte]

omit [AllocModel] in
/-- **The cells, cell `x`'s state byte written `v`** and the pages' other bytes kept. -/
theorem cellW_st {x v : Nat} (hx : x / 65536 < lenAt d M)
    (hk : ∀ j < lenAt d M, ∀ i < 1572864, ¬(j = x / 65536 ∧ i = 24 * (x % 65536) + 20) →
      d'.get? (pptr d M j + BitVec.ofNat 64 i) = d.get? (pptr d M j + BitVec.ofNat 64 i))
    (hv : wordN d' (at' (cellAddr d M x) 20) 1 = BitVec.ofNat 64 v) (hv8 : v < 256) :
    cellW d' d M = upd (memOf d M).cell x { (memOf d M).cell x with st := v } := by
  funext c
  unfold cellW upd
  have hmx : (memOf d M).cell x = cellOf d (cellAddr d M x) := by
    show (if x / 65536 < lenAt d M then cellOf d (cellAddr d M x) else CellW.unw) = _
    simp only [hx, ↓reduceIte]
  by_cases e : c = x
  · subst e
    simp only [hx, ↓reduceIte, hmx]
    have hA : Agree d d' (cellAddr d M c) 20 := fun i hi => by
      rw [cell_add]
      exact hk _ hx _ (by omega) (by omega)
    unfold cellOf
    rw [Agree.wd hA (by decide), Agree.at hA (o := 8) (by decide), Agree.u4 hA (o := 16) (by decide), hv,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · simp only [e, ↓reduceIte]
    show _ = if c / 65536 < lenAt d M then cellOf d (cellAddr d M c) else CellW.unw
    by_cases hj : c / 65536 < lenAt d M
    · simp only [hj, ↓reduceIte]
      exact cellOf_congr fun i hi => by
        rw [cell_add]
        refine hk _ hj _ (by omega) fun ⟨h1, h2⟩ => e ?_
        have := Nat.div_add_mod c 65536
        have := Nat.div_add_mod x 65536
        omega
    · simp only [hj, ↓reduceIte]

omit [AllocModel] in
/-- **A vector of pairs after slot `i`** (`i` at most its length `n`, the length then `max n (i + 1)`) is written
`v`, its other slots kept. -/
theorem pairAt_upd {p : BitVec 64} {n n' i : Nat} {v : Nat × Nat} (hn : n' = max n (i + 1)) (hi : i ≤ n)
    (hk : ∀ j < n, j ≠ i → Agree d d' (at' p (8 * j)) 8)
    (hv : (u32 d' (at' p (8 * i)), u32 d' (at' p (8 * i + 4))) = v) :
    pairAt d' p n' = upd (pairAt d p n) i v := by
  funext j
  unfold upd pairAt
  by_cases e : j = i
  · subst e
    simp only [show j < n' by omega, ↓reduceIte]
    exact hv
  · simp only [e, ↓reduceIte]
    by_cases hj : j < n
    · simp only [show j < n' by omega, hj, ↓reduceIte]
      have hA := hk j hj e
      have e0 := hA.u4 (o := 0) (by decide)
      have e4 := hA.u4 (o := 4) (by decide)
      rw [at0] at e0
      rw [at_add] at e4
      rw [e0, e4]
    · simp only [show ¬j < n' by omega, hj, ↓reduceIte]

end

end X86.Pilot.ExecScalarsLink
