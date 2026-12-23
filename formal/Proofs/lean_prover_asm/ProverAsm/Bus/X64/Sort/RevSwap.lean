module

public import ProverAsm.Bus.X64.Sort.Move
public import ProverAsm.Bus.X64.Sort.Kit
public import ProverAsm.Model.Sort.Run

/-!
# A step of an in-place reverse

The reverse of a slice of `n` elements after `k` steps holds `revK xs k` (`Model.Sort.Run`). A step of the compiled
loop exchanges the `m` elements from `k` (region 1) with the `m` before `n - k` (region 2), in mirror order: element
`k + e` with element `n - 1 - k - e`.

- `ElemsAt.revK_step`: positions `[k, k')` and `[n - k', n - k)` holding the mirrored elements' bytes, the others
  kept, the slice holds `revK xs k'`.
- `swapOk sz m`: the check, on a leaf's writes, that each byte of region 1's `m` elements is the mirrored element's in
  region 2, and back. `swap_leaf`: such a leaf, the slice holding `revK xs k` before, holds `revK xs (k + m)` after,
  and writes only the two regions.
-/

namespace ProverAsm.Bus.X64.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit ProverAsm.Contract.Sort ProverAsm.Model.Sort

set_option Elab.async false

@[expose] public section

/-- **A step of the reverse in memory**: the positions `[k, k')` and `[n - k', n - k)` take the bytes of their
mirrors, every other position keeps its own. -/
theorem ElemsAt.revK_step {α : Type} {At : DataMem → BitVec 64 → α → Prop} {sz : Nat} (hm : Moves At sz)
    {d d' : DataMem} {v : BitVec 64} {xs : List α} {k k' : Nat} (hkk : k ≤ k') (hk' : k' ≤ xs.length / 2)
    (h : ElemsAt At sz d v (revK xs k))
    (hsw : ∀ r < xs.length, (k ≤ r ∧ r < k' ∨ xs.length - k' ≤ r ∧ r < xs.length - k) → ∀ t < sz,
      d'.get? (v + BitVec.ofNat 64 (sz * r + t)) = d.get? (v + BitVec.ofNat 64 (sz * (xs.length - 1 - r) + t)))
    (hrest : ∀ r < xs.length, ¬(k ≤ r ∧ r < k' ∨ xs.length - k' ≤ r ∧ r < xs.length - k) → ∀ t < sz,
      d'.get? (v + BitVec.ofNat 64 (sz * r + t)) = d.get? (v + BitVec.ofNat 64 (sz * r + t))) :
    ElemsAt At sz d' v (revK xs k') := fun r hr => by
  have hr' : r < xs.length := by rw [revK_length] at hr; exact hr
  by_cases hc : k ≤ r ∧ r < k' ∨ xs.length - k' ≤ r ∧ r < xs.length - k
  · have e : (revK xs k')[r] = (revK xs k)[xs.length - 1 - r]'(by rw [revK_length]; omega) := by
      rw [getElem_revK, getElem_revK]
      split_ifs <;> first | rfl | omega
    rw [e]
    exact hm _ _ _ _ _ (h _ _) fun t ht => by simp only [off, addr_add]; exact hsw r hr' hc t ht
  · have e : (revK xs k')[r] = (revK xs k)[r]'(by rw [revK_length]; exact hr') := by
      rw [getElem_revK, getElem_revK]
      split_ifs <;> first | rfl | omega
    rw [e]
    exact hm _ _ _ _ _ (h _ _) fun t ht => by simp only [off, addr_add]; exact hrest r hr' hc t ht

/-- The offset, in the other region, of the 8-byte word that byte `u` of a region takes: the mirrored element's. -/
def mirrorOff (sz m u : Nat) : Nat := sz * (m - 1 - u / sz) + 8 * (u % sz / 8)

/-- Each byte of region 1's `m` elements of `sz` bytes is its mirror's in region 2, and back. -/
def swapOk (sz m : Nat) (ws : List Write) : Bool :=
  (List.range (sz * m)).all fun u =>
    findWrite 1 u ws == some (.load 2 (mirrorOff sz m u) 8, u % 8) &&
      findWrite 2 u ws == some (.load 1 (mirrorOff sz m u) 8, u % 8)

/-- The swap's writes: the two regions. -/
def swapLim (sz m : Nat) : List (Nat × Nat × Nat) := [(1, 0, sz * m), (2, 0, sz * m)]

section
variable [Kraken.Labels] {α : Type} {At : DataMem → BitVec 64 → α → Prop} {sz m : Nat}

/-- **A swap leaf**: from `revK xs k` to `revK xs (k + m)`, the writes inside the slice. -/
theorem swap_leaf (h8 : sz % 8 = 0) (hmv : Moves At sz) {E : Env} {Sy : SState} {d' : DataMem}
    (hmem : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) → ∀ i < n,
      d'.get? (b + BitVec.ofNat 64 i) = memByte E Sy.mem r b i)
    (hso : SameOutside E.mem0 d' (InLim E (swapLim sz m))) (hok : swapOk sz m Sy.mem = true)
    {v : BitVec 64} {xs : List α} {k : Nat} (hk : k + m ≤ xs.length / 2) (hnw : v.toNat + sz * xs.length < 2 ^ 64)
    (hb1 : E.regions[1]? = some (v + BitVec.ofNat 64 (sz * k), sz * m))
    (hb2 : E.regions[2]? = some (v + BitVec.ofNat 64 (sz * (xs.length - k - m)), sz * m))
    (hmap : Mapped E.mem0 v (sz * xs.length)) (hv : ElemsAt At sz E.mem0 v (revK xs k)) :
    ElemsAt At sz d' v (revK xs (k + m)) ∧ ∀ a, InLim E (swapLim sz m) a → InRange v (sz * xs.length) a := by
  have ad : ∀ o, o ≤ sz * xs.length → (v + BitVec.ofNat 64 o).toNat = v.toNat + o :=
    fun o ho => toNat_add_ofNat _ _ (by omega)
  have hAB : sz * k + sz * m ≤ sz * (xs.length - k - m) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have hCN : sz * (xs.length - k - m) + sz * m ≤ sz * xs.length := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  -- the bytes the leaf may write
  have hin : ∀ a, InLim E (swapLim sz m) a → (∃ u < sz * m, a = v + BitVec.ofNat 64 (sz * k + u)) ∨
      ∃ u < sz * m, a = v + BitVec.ofNat 64 (sz * (xs.length - k - m) + u) := fun a ⟨q, hq, b, n, hb, h1, h2⟩ => by
    simp only [swapLim, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      obtain ⟨u, hu, rfl⟩ := addr_of_range (by omega) h2
      exact .inl ⟨u, hu, by rw [addr_add]⟩
    · rw [hb2, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      obtain ⟨u, hu, rfl⟩ := addr_of_range (by omega) h2
      exact .inr ⟨u, hu, by rw [addr_add]⟩
  have hmul : ∀ {u}, u < sz * m → u / sz < m ∧ sz * (u / sz) + u % sz = u ∧ u % sz < sz := fun {u} hu => by
    have hsz : 0 < sz := Nat.pos_of_ne_zero fun h => by subst h; simp at hu
    exact ⟨Nat.div_lt_of_lt_mul hu, Nat.div_add_mod u sz, Nat.mod_lt _ hsz⟩
  have hlim : ∀ a, InLim E (swapLim sz m) a → InRange v (sz * xs.length) a := fun a ha => by
    rw [inRange_iff (by omega)]
    rcases hin a ha with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> rw [ad _ (by omega)] <;> omega
  -- a swapped byte: the mirror's
  have hx : ∀ {r r' : Nat} {o o' : Nat}, E.regions[r]? = some (v + BitVec.ofNat 64 o, sz * m) →
      E.regions[r']? = some (v + BitVec.ofNat 64 o', sz * m) → o' + sz * m ≤ sz * xs.length →
      (∀ u < sz * m, findWrite r u Sy.mem = some (.load r' (mirrorOff sz m u) 8, u % 8)) →
      ∀ u < sz * m, d'.get? (v + BitVec.ofNat 64 (o + u)) =
        E.mem0.get? (v + BitVec.ofNat 64 (o' + (sz * (m - 1 - u / sz) + u % sz))) :=
    fun {r r'} {o o'} hr hr' ho' hf u hu => by
      obtain ⟨hq, -, hrm⟩ := hmul hu
      rw [← addr_add, hmem _ _ _ hr u hu]
      unfold memByte
      rw [hf u hu]
      dsimp only
      rw [show (Sym.load r' (mirrorOff sz m u) 8).eval E = E.load r' (mirrorOff sz m u) 8 from rfl,
        byteOf_load (Nat.mod_lt _ (by decide)) (by decide), Env.base_eq hr', addr_add,
        show mirrorOff sz m u + u % 8 = sz * (m - 1 - u / sz) + u % sz by
          unfold mirrorOff; have := Nat.mod_mod_of_dvd u (Nat.dvd_of_mod_eq_zero h8); omega]
      have hle : o' + (sz * (m - 1 - u / sz) + u % sz) < sz * xs.length := by
        have := Nat.mul_le_mul_left sz (show m - 1 - u / sz + 1 ≤ m by generalize u / sz = w at hq ⊢; omega)
        rw [Nat.mul_succ] at this; omega
      have := hmap _ hle
      revert this; cases E.mem0.get? (v + BitVec.ofNat 64 (o' + (sz * (m - 1 - u / sz) + u % sz))) <;> simp
  have hf : ∀ u < sz * m, findWrite 1 u Sy.mem = some (.load 2 (mirrorOff sz m u) 8, u % 8) ∧
      findWrite 2 u Sy.mem = some (.load 1 (mirrorOff sz m u) 8, u % 8) := fun u hu => by
    have := List.all_eq_true.mp hok u (List.mem_range.2 hu)
    simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this
  have h1 := hx hb1 hb2 (by omega) fun u hu => (hf u hu).1
  have h2 := hx hb2 hb1 (by omega) fun u hu => (hf u hu).2
  refine ⟨ElemsAt.revK_step hmv (Nat.le_add_right k m) hk hv (fun r hr hc t ht => ?_) (fun r hr hc t ht => hso _ fun ha => ?_), hlim⟩
  · rcases hc with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
    · have := h1 (sz * (r - k) + t) (by
        have := Nat.mul_le_mul_left sz (show r - k + 1 ≤ m by omega); rw [Nat.mul_succ] at this; omega)
      rw [show sz * k + (sz * (r - k) + t) = sz * r + t by rw [← Nat.add_assoc, ← Nat.mul_add,
        Nat.add_sub_cancel' hc1]] at this
      rw [this]
      have hd : (sz * (r - k) + t) / sz = r - k := by
        rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]
      have hmd : (sz * (r - k) + t) % sz = t := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
      rw [hd, hmd, ← Nat.add_assoc, ← Nat.mul_add, show xs.length - k - m + (m - 1 - (r - k)) = xs.length - 1 - r by
        omega]
    · have := h2 (sz * (r - (xs.length - k - m)) + t) (by
        have := Nat.mul_le_mul_left sz (show r - (xs.length - k - m) + 1 ≤ m by omega); rw [Nat.mul_succ] at this
        omega)
      rw [show sz * (xs.length - k - m) + (sz * (r - (xs.length - k - m)) + t) = sz * r + t by
        rw [← Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' (by omega)]] at this
      rw [this]
      have hd : (sz * (r - (xs.length - k - m)) + t) / sz = r - (xs.length - k - m) := by
        rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]
      have hmd : (sz * (r - (xs.length - k - m)) + t) % sz = t := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
      rw [hd, hmd, ← Nat.add_assoc, ← Nat.mul_add, show k + (m - 1 - (r - (xs.length - k - m))) = xs.length - 1 - r by
        omega]
  · have hrt : sz * r + t < sz * xs.length := by
      have := Nat.mul_le_mul_left sz (show r + 1 ≤ xs.length by omega); rw [Nat.mul_succ] at this; omega
    have hr1 : sz * k ≤ sz * r + t → sz * r + t < sz * k + sz * m → k ≤ r ∧ r < k + m := fun a b => by
      constructor
      · by_contra hn
        have := Nat.mul_le_mul_left sz (show r + 1 ≤ k by omega); rw [Nat.mul_succ] at this; omega
      · by_contra hn
        have := Nat.mul_le_mul_left sz (show k + m ≤ r by omega); rw [Nat.mul_add] at this
        omega
    have hr2 : sz * (xs.length - k - m) ≤ sz * r + t → sz * r + t < sz * (xs.length - k - m) + sz * m →
        xs.length - (k + m) ≤ r ∧ r < xs.length - k := fun a b => by
      constructor
      · by_contra hn
        have := Nat.mul_le_mul_left sz (show r + 1 ≤ xs.length - k - m by omega); rw [Nat.mul_succ] at this
        omega
      · by_contra hn
        have := Nat.mul_le_mul_left sz (show xs.length - k - m + m ≤ r by omega)
        rw [Nat.mul_add] at this
        omega
    rcases hin _ ha with ⟨u, hu, he⟩ | ⟨u, hu, he⟩
    · have := congrArg BitVec.toNat he
      rw [ad _ (by omega), ad _ (by omega)] at this
      exact hc (.inl (hr1 (by omega) (by omega)))
    · have := congrArg BitVec.toNat he
      rw [ad _ (by omega), ad _ (by omega)] at this
      exact hc (.inr (hr2 (by omega) (by omega)))

end

end

end ProverAsm.Bus.X64.Sort
