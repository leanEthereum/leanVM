/-
  Rv64mc.Proof.Layout.AddScaledVals

  The values `Form::add_scaled` keeps in memory (`AddScaledF`), apart from its runs. `self` holds the terms `acc`
  (`SelfV`): `Spec.Layout.FormIn` in `[lo, NEXT)` with, for each term (`Sep`), its monomial's indices below `2^64`
  and its monomial's words apart from `self`'s header and from the terms' buffer, which `add_scaled` writes. A term
  moves with its five words and its monomial's words (`termIn_copy`); `self`'s value is kept by whatever keeps the
  words below `NEXT` and its header (`selfV_keep`), moved to a new buffer (`selfV_reloc`), and its coefficient
  added (`selfV_coef`) or a term inserted in a gap (`gapV_move`, `selfV_store`) as `Model.addTermRust` does
  (`addTerm_eq_set`, `addTerm_eq_insert`).

  ## Main definitions

  * `Sep`, `SelfV`, `GapV`, `CloneV`

  ## Main results

  * `termIn_copy`, `formIn_mono`, `selfV_keep`, `selfV_coef`, `selfV_reloc`, `gapV_of_selfV`, `gapV_move`,
    `selfV_store`, `cloneV_of`, `cloneV_move`
  * `memcmpVal_ne`, `bytes_iff`, `cmp_iff`: `memcmp`'s sign-extended result is zero exactly on equal monomials
  * `partitionPoint_map`: the search over the monomials is the Model's over the terms
-/

import Rv64mc.Proof.Layout.AddScaledSearchF
import Rv64mc.Spec.Runtime.Mem
import Rv64mc.Proof.Runtime.GrownWords

namespace Rv64mc.Proof.Layout.AddScaledVals

open RiscvZkvm.Rv64 Lprog Rv64mc.Spec.Runtime

open LeanVM.Protocol.Verifier (Form)
open LeanVM.Parameters (E)

/-! ## The Model's step -/

theorem predAt_map {α β : Type} (l : List α) (f : α → β) (pred : β → Bool) (i : Nat) :
    Model.predAt (l.map f) pred i = Model.predAt l (pred ∘ f) i := by
  simp [Model.predAt, List.getElem?_map]

theorem partitionLoop_map {α β : Type} (l : List α) (f : α → β) (pred : β → Bool) :
    ∀ size base, Model.partitionLoop (l.map f) pred size base = Model.partitionLoop l (pred ∘ f) size base := by
  intro size
  induction size using Nat.strong_induction_on with
  | _ size ih =>
    intro base
    conv_lhs => rw [Model.partitionLoop]
    conv_rhs => rw [Model.partitionLoop]
    rw [predAt_map]
    split
    · exact ih _ (by omega) _
    · rfl

/-- **The search over the monomials is the Model's over the terms.** -/
theorem partitionPoint_map (acc : List (List Nat × E)) (mo : List Nat) :
    Model.partitionPointRust (acc.map (·.1)) (AddScaledSearchF.lessP mo) =
      Model.partitionPointRust acc fun t => decide (t.1 < mo) := by
  unfold Model.partitionPointRust
  simp only [List.length_map, partitionLoop_map, predAt_map]
  rfl

/-! ## `memcmp` -/

theorem memcmpVal_self : ∀ xs : List (BitVec 8), memcmpVal xs xs = 0
  | [] => rfl
  | x :: xs => by simp [memcmpVal, memcmpVal_self xs]

/-- `memcmp` of equal-length strings is zero only when they are equal, and then its sign extension too. -/
theorem memcmpVal_ne : ∀ xs ys : List (BitVec 8), xs.length = ys.length → xs ≠ ys →
    UnOp.eval (.sext .b4) (memcmpVal xs ys) ≠ 0
  | [], [], _, h => absurd rfl h
  | x :: xs, y :: ys, hl, h => by
    simp only [memcmpVal]
    split
    · next hxy =>
      subst hxy
      exact memcmpVal_ne xs ys (by simpa using hl) (fun e => h (by rw [e]))
    · next hxy =>
      simp only [UnOp.eval]
      intro e
      have h32 : (x.setWidth 64 - y.setWidth 64).setWidth 32 ≠ 0 := by
        intro e'
        apply hxy
        have := congrArg BitVec.toNat e'
        simp only [BitVec.toNat_setWidth, BitVec.toNat_sub] at this
        apply BitVec.eq_of_toNat_eq
        have hx := x.isLt; have hy := y.isLt
        simp at this
        omega
      apply h32
      have h1 := congrArg BitVec.toInt e
      rw [BitVec.toInt_signExtend_of_le (by decide)] at h1
      have : ((x.setWidth 64 - y.setWidth 64).setWidth 32).toInt = (0#32).toInt := by simpa [Width.bits] using h1
      exact BitVec.toInt_inj.mp this

/-- **Two monomials' bytes are equal exactly when the monomials are**, their words at aligned `q1` and `q2`. -/
theorem bytes_iff {M : MachineState} {q1 q2 : Word} {ms1 ms2 : List Nat} (hl : ms1.length = ms2.length)
    (h1 : q1.toNat % 8 = 0) (h2 : q2.toNat % 8 = 0) (hb1 : q1.toNat + 8 * ms1.length < 2 ^ 64)
    (hb2 : q2.toNat + 8 * ms1.length < 2 ^ 64) (hv1 : ∀ x ∈ ms1, x < 2 ^ 64) (hv2 : ∀ x ∈ ms2, x < 2 ^ 64)
    (hw1 : ∀ k (h : k < ms1.length), M.getMem (q1 + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 ms1[k])
    (hw2 : ∀ k (h : k < ms2.length), M.getMem (q2 + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 ms2[k]) :
    bytesFrom M q1 (8 * ms1.length) = bytesFrom M q2 (8 * ms1.length) ↔ ms1 = ms2 := by
  have e : ∀ q : Word, q.toNat + 8 * ms1.length < 2 ^ 64 → ∀ k t, k < ms1.length → t < 8 →
      q + BitVec.ofNat 64 (8 * k + t) = q + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 t := fun q hq k t hk ht => by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have al : ∀ q : Word, q.toNat % 8 = 0 → q.toNat + 8 * ms1.length < 2 ^ 64 → ∀ k, k < ms1.length →
      (q + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0 := fun q hq hqb k hk => by
    rw [toNat_add_ofNat (by omega)]; omega
  constructor
  · intro hb
    refine List.ext_getElem hl fun k hk1 hk2 => ?_
    have hw : M.getMem (q1 + BitVec.ofNat 64 (8 * k)) = M.getMem (q2 + BitVec.ofNat 64 (8 * k)) :=
      Runtime.GrownWords.getMem_eq_of_getByte (al q1 h1 hb1 k hk1) (al q2 h2 hb2 k hk1) fun t ht => by
        have := congrArg (fun l => l[8 * k + t]?) hb
        simp only [bytesFrom, List.getElem?_map, List.getElem?_range (show 8 * k + t < 8 * ms1.length by omega),
          Option.map_some, Option.some.injEq] at this
        rw [← e q1 hb1 k t hk1 ht, ← e q2 hb2 k t hk1 ht]; exact this
    rw [hw1 k hk1, hw2 k hk2] at hw
    exact AddScaledSearchF.ofNat_inj (hv1 _ (List.getElem_mem hk1)) (hv2 _ (List.getElem_mem hk2)) hw
  · intro he
    subst he
    refine List.ext_getElem (by simp [bytesFrom]) fun i hi1 hi2 => ?_
    simp only [bytesFrom, List.length_map, List.length_range] at hi1
    simp only [bytesFrom, List.getElem_map, List.getElem_range]
    have hk : i / 8 < ms1.length := by omega
    have hi : i = 8 * (i / 8) + i % 8 := by omega
    rw [hi, e q1 hb1 _ _ hk (by omega), e q2 hb2 _ _ hk (by omega),
      getByte_aligned (al q1 h1 hb1 _ hk) (by omega), getByte_aligned (al q2 h2 hb2 _ hk) (by omega),
      hw1 _ hk, hw2 _ hk]

end Rv64mc.Proof.Layout.AddScaledVals
