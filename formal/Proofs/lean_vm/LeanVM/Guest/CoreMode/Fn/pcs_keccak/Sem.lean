/-
  LeanVM.Guest.CoreMode.Fn.pcs_keccak.Sem

  The semantic contracts' obligations (`CoreMode.SemF`) of `pcs_keccak`, `pcs_shake` and their
  tails.
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fam.HashSemDefs
public import LeanVM.Guest.CoreMode.Fn.pcs_shape.SiteX
import LeanVM.Guest.CoreMode.CoreFacts
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.CoreMode.Fam.FoldDefs
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD

/-!
# The leanPCS hashes: the message's cells

A hash (`pcs_keccak`, `pcs_shake`) calls `pcs_absorb` on the message and the pairs' count, range
checks `sel` and dispatches on it over its tails, on the record and the cells `pcs_absorb` returned.
Its contract needs the message's cells at entry (`hashMsg`); a tail's needs the cells it reads after
the pairs (`tailMsg`).

* `hashSiteB`: a call site of a hash's body, decided on the body by the kernel (`sitesXB`).
* `hash_semF`: a hash's obligations. The runs exempt at entry are the pairs' cells `pcs_absorb`
  reads, cells of the message. At the dispatch the callee is the tail at `sel`'s exponent, and the
  cells it reads at `blk`, the message's cells past the pairs, are the message's.
* `tail_semF`: a tail's obligations. It calls nothing, and its run exempt at entry is its entry set.
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_keccak

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Pcs (hashLast pcsTails pairCells tailOff tailOdd tailJ)
open LeanVM.Guest.EndExec (sitesXB AtSite calls_sitesX)
open LeanVM.Guest.Value (gen_pow_eq_ofK gen_pow_inj)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **A call site of a hash's body**: `absorb`'s, on the message and the pairs' count, returning the
record `st` and the cells `blk`; or the dispatch on `sel` over `tails`, in their order, on `st`,
`blk` and `pads` more words, returning three. -/
noncomputable def hashSiteB (absorb : FnId) (tails : List FnId) (st blk : V) (pads : ℕ)
    (o : Option (V × ℕ)) (g : FnId) (args rets : List V) : Bool :=
  match o, args, rets with
  | none, [m, p], [r0, r1] =>
      Nat.beq g absorb && vBeq m (.n 0) && vBeq p (.n 1) && vBeq r0 st && vBeq r1 blk
  | some (x, j), a0 :: a1 :: ps, [_, _, _] =>
      vBeq x (.n 2) && vBeq a0 st && vBeq a1 blk && Nat.beq ps.length pads &&
      match tails[j]? with
      | some t => Nat.beq t g
      | none => false
  | _, _, _ => false

end

public section

variable {σ : Val}

/-- **A call at a hash's site**: `absorb`'s, or the tail at `sel`'s exponent on the record, the
cells and the pads. -/
theorem hashSite_spec {absorb : FnId} {tails : List FnId} {st blk : V} {pads : ℕ} {g : FnId}
    {args rets : List V} (h : AtSite σ (hashSiteB absorb tails st blk pads) ⟨g, args, rets, true⟩) :
    (g = absorb ∧ args = [.n 0, .n 1] ∧ rets = [st, blk]) ∨
      ∃ j, ∃ hj :
          j < tails.length, tails[j] = g ∧ σ (.n 2) = ofK (addressOfIndex j) ∧ rets.length = 3 ∧
        ∃ ps, args = st :: blk :: ps ∧ ps.length = pads := by
  obtain ⟨o, ho, hx⟩ := h
  dsimp only at ho
  unfold hashSiteB at ho
  split at ho
  · simp only [Bool.and_eq_true, Nat.beq_eq, vBeq_iff] at ho
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := ho
    exact .inl ⟨rfl, rfl, rfl⟩
  · rename_i x j a0 a1 ps _ _ _
    simp only [Bool.and_eq_true, Nat.beq_eq, vBeq_iff] at ho
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hps⟩, ht⟩ := ho
    cases hj : tails[j]? with
    | none => rw [hj] at ht; cases ht
    | some t =>
      rw [hj] at ht
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hj
      exact .inr ⟨j, hlt, Nat.eq_of_beq_eq_true ht, hx _ _ rfl, rfl, ps, rfl, hps⟩
  · cases ho

/-- **A run over one slot from `0`**: its cells are `w b · g^(off + S j)`, `j` below its bound's
exponent. -/
theorem runSet_slot {w : ℕ → E} {b off S : ℕ} {hi : CIdx} {y : K}
    (h : (⟨⟨[(b, 1)], off⟩, S, .num 0, hi⟩ : CRun).Set w y) :
    ∃ yhi j, rep ((idxC hi).valW w) = some yhi ∧ j < yhi ∧ y = (w b).limb 0 *
        addressOfIndex (off + S * j) := by
  obtain ⟨ylo, yhi, j, -, hhi, -, hj, rfl⟩ := h
  refine ⟨yhi, j, hhi, hj, ?_⟩
  simp only [CCell.valW, prodW, pow_one, mul_one]
  rw [B1.limb0_mul_ofK, B1.limb0_mul_ofK, mul_assoc, addressOfIndex, addressOfIndex,
      addressOfIndex, ← pow_add]

theorem tailCells_le (s : ℕ) : tailCells s ≤ 17 := by
  have hj : tailJ s < 9 := Nat.mod_lt _ (by decide)
  unfold tailCells tailOff
  split_ifs <;> omega

/-- **A hash's obligations**, for core data whose body's call sites are a hash's (`hashSiteB`),
returning three words, whose contract `S` needs the message's cells, `absorb` with none, each tail's
`T` needing no more than the cells it reads (`tailMsg`); its runs exempt at entry the pairs' cells
(`hashXpre`), none at return; at a valuation where `sel` is a tail's power of `g` and `blk` is the
message's cells past the `g^m` pairs. -/
theorem hash_semF {rd : Reader} {Cf : CFun} {absorb : FnId} {tails : List FnId}
    {st blk : V} {pads : ℕ}
    {S : SemC} {tl : List E}
    (hsites : sitesXB (hashSiteB absorb tails st blk pads) Cf.fn.body = true)
    (hret : stmtsAll (retIs 3) Cf.fn.body = true)
    (hps : Cf.fn.params.map σ = σ (.n 0) :: σ (.n 1) :: σ (.n 2) :: tl)
    (hsm : Cf.sm Cf.fn.id = some S) (hnp : S.np = Cf.fn.params.length) (hnr : S.nr = 3)
    (hpre : ∀ rd' ws y, hashMsg (ws.getD 0 0) (ws.getD 1 0) (ws.getD 2 0) y → S.pre rd' ws y)
    (hpost : ∀ rd' ws y, ¬ S.post rd' ws y)
    (hab : Cf.sm absorb = none)
    (htl : ∀ j (hj : j < tails.length), ∃ T, Cf.sm tails[j] = some T ∧ T.np = 2 + pads ∧ T.nr = 3 ∧
      ∀ rd' ws y, T.pre rd' ws y → tailMsg j (ws.getD 1 0) y)
    (hlen : tails.length = pcsTails)
    (hxpre : ∀ q ∈ Cf.xpre, hashXpre q = true) (hxpost : Cf.xpost = [])
    (hsel : ∃ s < pcsTails, σ (.n 2) = gen ^ s)
    (hblk : ∃ m < 2 ^ 62, σ (.n 1) = gen ^ m ∧ σ blk = σ (.n 0) * gen ^ (pairCells * m)) :
    SemF Cf rd σ := by
  have hsite :
      ∀ {pre es vs g args rets}, walk σ Cf.fn.body = .ret (pre ++ Ev.call g args rets :: es) vs →
      AtSite σ (hashSiteB absorb tails st blk pads) ⟨g, args, rets, true⟩ := fun h ↦
    calls_sitesX hsites h _ (mem_calls_of_call (List.mem_append_right _ List.mem_cons_self))
  -- the message's cells are the own entry set
  have hin : ∀ (pre : List Ev) y, hashMsg (σ (.n 0)) (σ (.n 1)) (σ (.n 2)) y → SemW Cf rd σ pre y :=
    fun pre y hy ↦ .inl ⟨S, hsm, hpre _ _ _ (by rw [hps]; exact hy)⟩
  have h17 : pairCells = 17 := rfl
  refine
    { own := fun S' hS' ↦ ?_
      call := fun t g _ _ pre args rets es vs T hwk hT ↦ ?_
      tail := fun pre args es vs T hwk _ ↦ ?_
      ret := fun es vs T _ hT y hy ↦ ?_
      xpre := fun q hq y hy ↦ ?_
      xpost := fun es vs _ q hq ↦ (by rw [hxpost] at hq; cases hq) }
  · -- the slot counts
    rw [hsm, Option.some.injEq] at hS'
    subst hS'
    exact ⟨hnp, fun es vs hw ↦ by rw [hnr]; exact (retIs_len hret hw).symm⟩
  · rcases hashSite_spec (hsite hwk) with ⟨rfl, -, -⟩ | ⟨j, hj, rfl, hx, hr3, ps, rfl, hpl⟩
    · -- `pcs_absorb` has no contract
      rw [hab] at hT
      cases hT
    · -- the tail at `sel`'s exponent: its cells at `blk` are the message's past the pairs
      obtain ⟨T', hT', hnp', hnr', hpre'⟩ := htl j hj
      rw [hT', Option.some.injEq] at hT
      subst hT
      refine ⟨by rw [hnp', List.length_cons, List.length_cons, hpl]; omega, by rw [hnr', hr3],
          fun y hy ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := hpre' _ _ _ hy
      obtain ⟨m, hm, hp1, hb⟩ := hblk
      refine .inr (hin pre _ ⟨m, j, pairCells * m + i, hm, by rw [← hlen]; exact hj, hp1,
        by rw [hx, gen_pow_eq_ofK], ?_, ?_⟩)
      · unfold tailCells at hi
        unfold hashLast
        omega
      · show (σ blk).limb 0 * addressOfIndex i = _
        rw [hb, limb_mul_gen_pow]
  · -- no call of itself: a call of the body returns words
    rcases hashSite_spec (hsite hwk) with ⟨-, -, hr⟩ | ⟨j, hj, -, -, hr3, -⟩
    · cases hr
    · cases hr3
  · -- no return set
    rw [hsm, Option.some.injEq] at hT
    subst hT
    exact (hpost _ _ _ hy).elim
  · -- the exempt runs: the pairs' cells, cells of the message
    have hq' := hxpre q hq
    obtain ⟨⟨bs, off⟩, st', lo, hi⟩ := q
    simp only [hashXpre, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, CIdx.eqK_iff,
        basesEqK_iff] at hq'
    obtain ⟨⟨⟨⟨rfl, hoff⟩, rfl⟩, rfl⟩, rfl⟩ := hq'
    obtain ⟨yhi, j, hhi, hj, rfl⟩ := runSet_slot hy
    obtain ⟨hcap, hv⟩ := rep_spec hhi
    have h0 : slotW (Cf.fn.params.map σ ++ ownG Cf.H.sig σ) 0 = σ (.n 0) := by rw [hps]; rfl
    have h1 : slotW (Cf.fn.params.map σ ++ ownG Cf.H.sig σ) 1 = σ (.n 1) := by rw [hps]; rfl
    simp only [idxC, baseC, CCell.valW, prodW, pow_one, mul_one] at hv
    rw [show addressOfIndex 0 = 1 from pow_zero _, ofK_one, mul_one, h1] at hv
    obtain ⟨s, hs, hsel'⟩ := hsel
    refine hin [] _ ⟨yhi, s, off + pairCells * j, by unfold capE at hcap; omega, hs,
      by rw [hv, gen_pow_eq_ofK], hsel', ?_, by rw [h0]⟩
    unfold hashLast
    rw [h17] at hoff ⊢
    omega

/-- **A tail's obligations**, for core data whose body has no call and returns three words, of two
parameters or more, whose contract `S` needs no more than the cells the tail `s` reads at its second
parameter (`tailMsg`), its run exempt at entry those cells (`tailXpre`), none at return. -/
theorem tail_semF {rd : Reader} {Cf : CFun} {s : ℕ} {S : SemC}
    (hsites : sitesXB (fun _ _ _ _ ↦ false) Cf.fn.body = true)
    (hret : stmtsAll (retIs 3) Cf.fn.body = true) (hlen : 2 ≤ Cf.fn.params.length)
    (hsm : Cf.sm Cf.fn.id = some S) (hnp : S.np = Cf.fn.params.length) (hnr : S.nr = 3)
    (hpre : ∀ rd' ws y, tailMsg s (ws.getD 1 0) y → S.pre rd' ws y)
    (hpost : ∀ rd' ws y, ¬ S.post rd' ws y)
    (hxpre : ∀ q ∈ Cf.xpre, tailXpre s q = true) (hxpost : Cf.xpost = []) : SemF Cf rd σ := by
  -- the body calls nothing
  have hno : ∀ {pre es vs g args rets}, walk σ Cf.fn.body =
      .ret (pre ++ Ev.call g args rets :: es) vs → False :=
    fun h ↦ by
      obtain ⟨o, ho, -⟩ := calls_sitesX hsites h _
        (mem_calls_of_call (List.mem_append_right _ List.mem_cons_self))
      cases ho
  refine
    { own := fun S' hS' ↦ ?_
      call := fun t g _ _ pre args rets es vs T hwk _ ↦ (hno hwk).elim
      tail := fun pre args es vs T hwk _ ↦ (hno hwk).elim
      ret := fun es vs T _ hT y hy ↦ ?_
      xpre := fun q hq y hy ↦ ?_
      xpost := fun es vs _ q hq ↦ (by rw [hxpost] at hq; cases hq) }
  · rw [hsm, Option.some.injEq] at hS'
    subst hS'
    exact ⟨hnp, fun es vs hw ↦ by rw [hnr]; exact (retIs_len hret hw).symm⟩
  · rw [hsm, Option.some.injEq] at hT
    subst hT
    exact (hpost _ _ _ hy).elim
  · -- the exempt run: the cells read at `blk`
    have hq' := hxpre q hq
    obtain ⟨⟨bs, off⟩, st', lo, hi⟩ := q
    simp only [tailXpre, Bool.and_eq_true, Nat.beq_eq, CIdx.eqK_iff, basesEqK_iff] at hq'
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hq'
    obtain ⟨yhi, j, hhi, hj, rfl⟩ := runSet_slot hy
    obtain ⟨hcap, hv⟩ := rep_spec hhi
    simp only [idxC, CCell.valW, prodW, one_mul] at hv
    rw [← gen_pow_eq_ofK, ← gen_pow_eq_ofK] at hv
    have hc := tailCells_le s
    obtain rfl : tailCells s = yhi := gen_pow_inj (by omega) (by unfold capE at hcap; omega) hv
    have h1 : slotW (Cf.fn.params.map σ ++ ownG Cf.H.sig σ) 1 = (Cf.fn.params.map σ).getD 1 0 :=
      List.getD_append _ _ _ _ (by rw [List.length_map]; omega)
    refine .inl ⟨S, hsm, hpre _ _ _ ⟨j, hj, ?_⟩⟩
    rw [h1, Nat.zero_add, Nat.one_mul]

end

end LeanVM.Guest.CoreMode.Own.pcs_keccak
