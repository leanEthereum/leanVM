/-
  LeanVM.Guest.Emit.SelOk

  The selector-bound test of the verified emitter at a `match` or a dispatch, and its soundness.
-/

module

public import LeanVM.Guest.Emit.Emit
public import LeanVM.Guest.CheckSound
import LeanVM.Guest.CoreLemmas
public import LeanVM.Guest.Local.Step
import LeanVM.Parameters.Generator
import LeanVM.Parameters.Field

/-!
# A selector's bound

A `match` or a dispatch on the cell `xc` reads slot `first + e` of the jump tables, `fp[xc] = g^e`.
The core relation holds only for `e` below the arms' number `n`, so each needs a bound on its
selector. The window checks use `Check.boundOk` on facts the certificate names at the anchor. The emitter tests
the three kinds most of the guest's selectors take (`selOk`, `Emit.lean`):

* **a precondition bound**: `(xc, m)` among the function's bounds `X.pre`, `m ≤ n`. The function's
  precondition holds of the final memory (`BndHolds`), on every path.
* **a dominating range check** `DEREF xc 0 t1`, `MUL y xc k`, `DEREF y 0 t2` against `k` holding
  `g^K`, `K < n` (`assert log(x) < N`, core `rangeCheck`): both `DEREF`s among the scope's loads
  (`availLoad`), the `MUL` filed under `t2`, `k` a dominating `SET` of `g^K` (`holdsGp`). The
  site names the witness cells `[t1, y, t2, k, K]`. Both words are addresses of a memory of at most
  `2^32` words, so their exponents add up to `K` (`range_bound`).
* **a known bound on memory** (`selMem`): the selector loaded from `fp[p]·g^o`, or through a pointer
  itself loaded, where a bound the certificate or a passed cut knows holds (`memsAt`, `MemIf`).

`selOk_sound`: the test passing, the precondition's bounds, the bounds on memory known at its offset
and the scope's filed instructions holding, the selector is `g^e`, `e < n`. The fourth kind, a bound
the scope gives (`bndOf`: a selector bounded by booleanity, products of such), is proved on the
scope (`ScopeHolds.sel`). A `match` a chain enters tests the first three kinds, the memory's
bound known at the last instruction before it (`selChain`).
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

variable {κ : ℕ} {L : MemoryImage κ} {fp : K}

/-- **A range check's bound**: two words of `K` dereferenced at offset `0` whose product is
`g^K`, on a memory of at most `2^32` words: the first is `g^e`, `e ≤ K`. -/
theorem range_bound (hκ : κ ≤ 32) {x y t1 t2 : E} {K : ℕ} (hK : K < 2 ^ 32)
    (h1 : Core.LoadHolds L.read x 0 t1) (hk : ofK (addressOfIndex K) = x * y)
    (h2 : Core.LoadHolds L.read y 0 t2) : ∃ e ≤ K, x = ofK (addressOfIndex e) := by
  have hκ64 : κ < 64 := by omega
  have h32 : 2 ^ κ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by native_decide) hκ
  obtain ⟨hx, h1⟩ := h1
  obtain ⟨hy, h2⟩ := h2
  rw [addressOfIndex, pow_zero, mul_one] at h1 h2
  obtain ⟨i, hi, -⟩ := (Core.read_some_iff hκ64 L _ _).mp h1
  obtain ⟨j, hj, -⟩ := (Core.read_some_iff hκ64 L _ _).mp h2
  have ex : x = ofK (addressOfIndex i) := by rw [Core.eq_ofK_limb hx, hi]
  have ey : y = ofK (addressOfIndex j) := by rw [Core.eq_ofK_limb hy, hj]
  rw [ex, ey, ← ofK_mul, addressOfIndex, addressOfIndex, ← pow_add] at hk
  have hij := gpow_injOn (by have := i.isLt; have := j.isLt; simp only [Set.mem_Iio]; omega)
    (by simp only [Set.mem_Iio]; omega) (ofK_injective hk).symm
  exact ⟨i, by omega, ex⟩

/-- `gpOk`: the bits are `g^e`. -/
theorem gpOk_imm {X : Ctx} (hp : X.pows.Ok) {k0 e : ℕ} (h : gpOk X k0 e = true) :
    OffsetInstruction.immediateWord k0 0 0 = ofK (addressOfIndex e) := by
  unfold gpOk at h
  cases hb : Nat.beq k0 1
  · rw [hb] at h
    cases hf : X.pows.find k0 with
    | none => rw [hf] at h; cases h
    | some x =>
      rw [hf] at h
      obtain rfl := Nat.eq_of_beq_eq_true h
      exact imm_of_ofBits (PowTree.find_ok hp hf)
  · rw [hb] at h
    obtain rfl := Nat.eq_of_beq_eq_true hb
    obtain rfl := Nat.eq_of_beq_eq_true h
    rw [gpow_zero', ofK_one]
    exact (imm_of_ofBits rfl).trans ofK_one

/-- What the scope's filed `SET`s say: each held. -/
def SetsHold (L : MemoryImage κ) (fp : K) (sc : Scope) : Prop :=
  ∀ c o k, getF sc.avail c = some (.set o k) →
    (∀ e, k = .gp e → wd L fp o = ofK (addressOfIndex e)) ∧
    (∀ k0 k1 k2, k = .lit k0 k1 k2 → wd L fp o = OffsetInstruction.immediateWord k0 k1 k2)

/-- **`holdsGp`**: the cell holds `g^e`. -/
theorem holdsGp_wd {X : Ctx} (hp : X.pows.Ok) {sc : Scope} (hs : SetsHold L fp sc) {c e : ℕ}
    (h : holdsGp X sc c e = true) : wd L fp c = ofK (addressOfIndex e) := by
  unfold holdsGp at h
  split at h
  · rename_i o e' hg
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact (hs _ _ _ hg).1 _ rfl
  · rename_i o k0 k1 k2 hg
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hk⟩ := h
    rw [(hs _ _ _ hg).2 _ _ _ rfl]
    exact gpOk_imm hp hk
  · cases h

/-- A cell whose word is a power of `g` is known to hold it. -/
theorem cellIs_of_wd {o e : ℕ} (h : wd L fp o = ofK (addressOfIndex e)) : Local.CellIs L fp o (.gp e) := by
  unfold wd at h
  show L.read _ = _
  cases hr : L.read (fp * addressOfIndex o) with
  | none =>
    rw [hr, Option.getD_none] at h
    exact absurd (ofK_injective (h.symm.trans ofK_zero.symm)) (gpow_ne_zero e)
  | some v => rw [hr, Option.getD_some] at h; rw [h]; rfl

/-- A load the scope files holds. -/
theorem availLoad_of_mem {sc : Scope} {d : ℕ} {l : List (ℕ × ℕ)} (hl : getF sc.loads d = some l) {q : ℕ × ℕ}
    (hq : q ∈ l) : availLoad sc d q.1 q.2 = true := by
  unfold availLoad
  rw [hl]
  exact List.any_eq_true.mpr ⟨q, hq, by simp⟩

/-- **A bound from memory** (`selMem`): the bounds on memory known at `pc` holding, and the scope's
loads, the selector is `g^e`, `e < n`. -/
theorem selMem_sound {X : Ctx} {sc : Scope} {pc xc n : ℕ} (hmem : MemIf L fp (memsAt X pc))
    (hld : ∀ d p off, availLoad sc d p off = true → Core.LoadHolds L.read (wd L fp p) off (wd L fp d))
    (h : selMem X sc pc xc n = true) : ∃ e < n, Local.CellIs L fp xc (.gp e) := by
  unfold selMem at h
  split at h
  · rename_i l hl
    obtain ⟨q, hq, hqe⟩ := List.any_eq_true.mp h
    rw [Bool.and_eq_true, Nat.blt_eq, Bool.or_eq_true] at hqe
    obtain ⟨hq32, hqe | hqe⟩ := hqe
    · obtain ⟨m, hm, hme⟩ := List.any_eq_true.mp hqe
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hme
      obtain ⟨⟨h1, h2⟩, h3⟩ := hme
      have hv := hld _ _ _ (availLoad_of_mem hl hq)
      rw [← h1, ← h2] at hv
      obtain ⟨e, he, hx⟩ := hmem.once hm (h2 ▸ hq32) hv
      exact ⟨e, by omega, cellIs_of_wd hx⟩
    · split at hqe
      · rename_i l' hl'
        obtain ⟨r, hr, hre⟩ := List.any_eq_true.mp hqe
        rw [Bool.and_eq_true, Nat.blt_eq] at hre
        obtain ⟨hr32, hre⟩ := hre
        obtain ⟨m, hm, hme⟩ := List.any_eq_true.mp hre
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hme
        obtain ⟨⟨h1, h2⟩, h3⟩ := hme
        have hm' : (r.1, memTwice r.2 q.2, m.2.2) ∈ memsAt X pc := by
          rw [← h1, ← h2]
          exact hm
        obtain ⟨e, he, hx⟩ := hmem.twice hm' hr32 (hld _ _ _ (availLoad_of_mem hl' hr))
          (hld _ _ _ (availLoad_of_mem hl hq))
        exact ⟨e, by omega, cellIs_of_wd hx⟩
      · cases hqe
  · cases h

/-- **A bound from memory on a loaded word** (`memBndOf`): the bounds on memory known at `pc`
holding, and the scope's loads. -/
theorem memBndOf_sound {X : Ctx} {sc : Scope} {pc c m : ℕ} (hmem : MemIf L fp (memsAt X pc))
    (hld : ∀ d p off, availLoad sc d p off = true → Core.LoadHolds L.read (wd L fp p) off (wd L fp d))
    (h : memBndOf X sc pc c = some m) : ∃ e < m, wd L fp c = ofK (addressOfIndex e) := by
  unfold memBndOf at h
  split at h
  · rename_i l hl
    obtain ⟨q, hq, hqe⟩ := List.exists_of_findSome?_eq_some h
    simp only [Bool.cond_eq_ite, Nat.blt_eq] at hqe
    split_ifs at hqe with hq32
    obtain ⟨m', hm, hme⟩ := List.exists_of_findSome?_eq_some hqe
    simp only [Bool.and_eq_true, Nat.beq_eq] at hme
    split_ifs at hme with h12
    obtain rfl := Option.some.inj hme
    obtain ⟨h1, h2⟩ := h12
    have hv := hld _ _ _ (availLoad_of_mem hl hq)
    rw [← h1, ← h2] at hv
    exact hmem.once hm (h2 ▸ hq32) hv
  · cases h

/-- **The base selector-bound test is sound**: the function's bounds holding, and the scope's
loads, products and `SET`s, the selector is `g^e`, `e < n`. -/
theorem selBase_sound (hκ : κ ≤ 32) {X : Ctx} (hp : X.pows.Ok) {sc : Scope}
    {xc n : ℕ} {w : List ℕ} (hpre : BndHolds L fp X.pre)
    (hld : ∀ d p off, availLoad sc d p off = true → Core.LoadHolds L.read (wd L fp p) off (wd L fp d))
    (hmul : ∀ c a b d, getF sc.avail c = some (.mul a b d) → wd L fp d = wd L fp a * wd L fp b)
    (hset : SetsHold L fp sc) (h : selBase X sc xc n w = true) :
    ∃ e < n, Local.CellIs L fp xc (.gp e) := by
  unfold selBase at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨p, hp', hpq⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hpq
    obtain ⟨e, he, hr⟩ := hpre p hp'
    rw [hpq.1] at hr
    exact ⟨e, by omega, hr⟩
  · unfold selRange at h
    generalize w.getD 0 0 = t1 at h
    generalize w.getD 1 0 = y at h
    generalize w.getD 2 0 = t2 at h
    generalize w.getD 3 0 = k at h
    generalize w.getD 4 0 = e0 at h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨-, h1⟩, h2⟩, hm⟩, hg⟩, hKn⟩, hK⟩ := h
    have hkK := holdsGp_wd hp hset hg
    split at hm
    · rename_i a b c hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hm
      obtain ⟨rfl, hab⟩ := hm
      have hprod := hmul _ _ _ _ hc
      have hxy : ofK (addressOfIndex e0) = wd L fp xc * wd L fp y := by
        rw [← hkK, hprod]
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact mul_comm _ _
        · rfl
      obtain ⟨e, he, hx⟩ := range_bound hκ hK (hld _ _ _ h1) hxy (hld _ _ _ h2)
      exact ⟨e, by omega, cellIs_of_wd hx⟩
    · cases hm

/-- **The selector-bound test's first kinds are sound** (`selBase`, `selMem`): the function's bounds
and the bounds on memory known at `pc` holding, and the scope's loads, products and `SET`s, the
selector is `g^e`, `e < n`. -/
theorem selOk_sound (hκ : κ ≤ 32) {X : Ctx} (hp : X.pows.Ok) {sc : Scope}
    {pc xc n : ℕ} {w : List ℕ} (hpre : BndHolds L fp X.pre) (hmem : MemIf L fp (memsAt X pc))
    (hld : ∀ d p off, availLoad sc d p off = true → Core.LoadHolds L.read (wd L fp p) off (wd L fp d))
    (hmul : ∀ c a b d, getF sc.avail c = some (.mul a b d) → wd L fp d = wd L fp a * wd L fp b)
    (hset : SetsHold L fp sc) (h : (selBase X sc xc n w || selMem X sc pc xc n) = true) :
    ∃ e < n, Local.CellIs L fp xc (.gp e) := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact selBase_sound hκ hp hpre hld hmul hset h
  · exact selMem_sound hmem hld h

end
end LeanVM.Guest.Emit
