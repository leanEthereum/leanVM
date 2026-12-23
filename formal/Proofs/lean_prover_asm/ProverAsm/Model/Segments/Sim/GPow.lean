module

public import ProverAsm.Model.Segments.SegSim

/-!
# The g-power operations of a segment against the serial run (C7)

`gNote`, `gGrow` (each paired with the `gPow` that follows it) and `gLogBelow`. A segment reads
the shared table, which it never grows: an index it does not cover gives up. Where it covers the
index, the serial table (good, `tableU`) grows to cover it too (`covers_lt` keeps the index below
`MAX_INDEX`), and the power is `g^k` on both sides. Logarithms are unique below `2^64 - 1`
(`Hints.gpow_inj`), so the shared table's answer, the cache's and the serial `dlogBelow` agree.
-/

namespace ProverAsm.Model.Segments

set_option linter.unusedSectionVars false

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (Mem GPowTable LawfulGPowTable Machine maxIndex dlogBelow eq_dlogBelow)
open ProverAsm.Model.Hints (gpow_inj)

@[expose] public section

variable {T : Type} [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T]
  [LawfulSharedGPowTable T] {ctx : SegCtx T} {u : Mem T} {y : SegMem T}

/-- The serial table replaced by a good one. -/
theorem SegSim.withG (h : SegSim ctx u y) {g' : T} (hg : LawfulGPowTable.Inv g') :
    SegSim ctx { u with g := g' } y :=
  { h with
    spec := by
      obtain ⟨σ, s, hm, hs⟩ := h.spec
      exact ⟨σ, s, ⟨hm.used, hm.pages, hm.wf, hm.state, hm.word, hm.above, hm.links, hm.conn,
        hm.reads⟩, hs⟩
    tableU := hg }

/-- The segment's cache replaced by a sound one. -/
theorem SegSim.withCache (h : SegSim ctx u y) {c : K → Option Nat}
    (hc : ∀ x k, c x = some k → g ^ k = x ∧ k < maxIndex) :
    SegSim ctx u { y with seg.cache := c } :=
  { h with
    cleanY := ⟨fun c hc ↦ h.cleanY.above c hc, fun c p hp ↦ h.cleanY.links c p hp⟩
    cache := hc }

omit [LawfulSharedGPowTable T] in
private theorem covers_ctx (h : SegSim ctx u y) {k : Nat}
    (hc : SharedGPowTable.covers y.mem.g k = true) :
    SharedGPowTable.covers ctx.shared k = true := h.shared ▸ hc

private theorem pow_y (h : SegSim ctx u y) {k : Nat}
    (hc : SharedGPowTable.covers y.mem.g k = true) : GPowTable.pow y.mem.g k = g ^ k := by
  rw [h.shared]
  exact LawfulSharedGPowTable.pow_covers h.sharedInv (covers_ctx h hc)

private theorem lt_y (h : SegSim ctx u y) {k : Nat}
    (hc : SharedGPowTable.covers y.mem.g k = true) : k < maxIndex :=
  LawfulSharedGPowTable.covers_lt h.sharedInv (covers_ctx h hc)

/-- `gNote` where the shared table covers `k`: the cache learns `k`, the serial table notes it. -/
private theorem gNote_mem (y : SegMem T) (k : Nat) : (y.gNote k).mem = y.mem := by
  unfold SegMem.gNote; split <;> rfl

private theorem gGrow_mem (y : SegMem T) (k : Nat) : (y.gGrow k).mem = y.mem := by
  unfold SegMem.gGrow; split <;> rfl

theorem SegSim.gNote_covered (h : SegSim ctx u y) {k : Nat}
    (hc : SharedGPowTable.covers y.mem.g k = true) :
    SegSim ctx (u.gNote k) (y.gNote k) := by
  have hlt := lt_y h hc
  have hu : SegSim ctx { u with g := GPowTable.note u.g k } y :=
    h.withG (LawfulGPowTable.inv_note h.tableU hlt)
  unfold SegMem.gNote
  simp [hc, pow_y h hc]
  refine hu.withCache fun x k' hx ↦ ?_
  by_cases hxe : x = g ^ k
  · simp [hxe] at hx
    cases hx
    exact ⟨hxe.symm, hlt⟩
  · simp [hxe] at hx
    exact h.cache x k' hx

theorem sim_gNote (h : SegSim ctx u y) (k : Nat) :
    SegEsc ctx (Machine.gNote y k) ∨ SegSim ctx (Machine.gNote u k) (Machine.gNote y k) := by
  show SegEsc ctx (y.gNote k) ∨ SegSim ctx (u.gNote k) (y.gNote k)
  by_cases hc : SharedGPowTable.covers y.mem.g k = true
  · exact .inr (h.gNote_covered hc)
  · left
    unfold SegMem.gNote
    simp [hc]
    exact .inl rfl

/-- `gGrow` where the shared table covers `k`: the segment is unchanged. -/
theorem SegSim.gGrow_covered (h : SegSim ctx u y) {k : Nat}
    (hc : SharedGPowTable.covers y.mem.g k = true) :
    SegSim ctx (u.gGrow k) y :=
  h.withG (LawfulGPowTable.inv_growTo h.tableU (lt_y h hc))

theorem sim_gGrow (h : SegSim ctx u y) (k : Nat) :
    SegEsc ctx (Machine.gGrow y k) ∨ SegSim ctx (Machine.gGrow u k) (Machine.gGrow y k) := by
  show SegEsc ctx (y.gGrow k) ∨ SegSim ctx (u.gGrow k) (y.gGrow k)
  by_cases hc : SharedGPowTable.covers y.mem.g k = true
  · unfold SegMem.gGrow
    simp [hc]
    exact .inr (h.gGrow_covered hc)
  · left
    unfold SegMem.gGrow
    simp [hc]
    exact .inl rfl

theorem sim_gNotePow (h : SegSim ctx u y) (k : Nat) :
    SegEsc ctx (Machine.gPow (Machine.gNote y k) k).2 ∨
      (Machine.gPow (Machine.gNote u k) k).1 = (Machine.gPow (Machine.gNote y k) k).1 ∧
        SegSim ctx (Machine.gPow (Machine.gNote u k) k).2 (Machine.gPow (Machine.gNote y k) k).2 := by
  show SegEsc ctx (SegMem.gPow (y.gNote k) k).2 ∨
    (u.gNote k).gPow k = (SegMem.gPow (y.gNote k) k).1 ∧
      SegSim ctx (u.gNote k) (SegMem.gPow (y.gNote k) k).2
  by_cases hc : SharedGPowTable.covers y.mem.g k = true
  · right
    have hn := h.gNote_covered hc
    have hlt := lt_y h hc
    have hyc : SharedGPowTable.covers (y.gNote k).mem.g k = true := by rw [gNote_mem]; exact hc
    unfold SegMem.gPow
    simp [hyc]
    refine ⟨?_, hn⟩
    show GPowTable.pow (GPowTable.note u.g k) k = GPowTable.pow (y.gNote k).mem.g k
    rw [gNote_mem, pow_y h hc]
    exact LawfulGPowTable.pow_note h.tableU hlt
  · left
    have hn : y.gNote k = y.abandon := by unfold SegMem.gNote; simp [hc]
    have hyc : ¬ SharedGPowTable.covers (y.gNote k).mem.g k = true := by rw [gNote_mem]; exact hc
    unfold SegMem.gPow
    simp [hyc]
    exact .inl rfl

theorem sim_gGrowPow (h : SegSim ctx u y) (k : Nat) :
    SegEsc ctx (Machine.gPow (Machine.gGrow y k) k).2 ∨
      (Machine.gPow (Machine.gGrow u k) k).1 = (Machine.gPow (Machine.gGrow y k) k).1 ∧
        SegSim ctx (Machine.gPow (Machine.gGrow u k) k).2 (Machine.gPow (Machine.gGrow y k) k).2 := by
  show SegEsc ctx (SegMem.gPow (y.gGrow k) k).2 ∨
    (u.gGrow k).gPow k = (SegMem.gPow (y.gGrow k) k).1 ∧
      SegSim ctx (u.gGrow k) (SegMem.gPow (y.gGrow k) k).2
  by_cases hc : SharedGPowTable.covers y.mem.g k = true
  · right
    have hlt := lt_y h hc
    have hg : y.gGrow k = y := by unfold SegMem.gGrow; simp [hc]
    rw [hg]
    unfold SegMem.gPow
    simp [hc]
    refine ⟨?_, h.gGrow_covered hc⟩
    show GPowTable.pow (GPowTable.growTo u.g k) k = _
    rw [pow_y h hc]
    exact LawfulGPowTable.pow_growTo h.tableU hlt
  · left
    have hn : y.gGrow k = y.abandon := by unfold SegMem.gGrow; simp [hc]
    have hyc : ¬ SharedGPowTable.covers (y.gGrow k).mem.g k = true := by rw [gGrow_mem]; exact hc
    unfold SegMem.gPow
    simp [hyc]
    exact .inl rfl

/-- A logarithm of `x` below `MAX_INDEX` answers `dlogBelow x b` below the bound `b`. -/
private theorem dlog_of_log {x : K} {b k : Nat} (hb : b ≤ maxIndex) (hk : g ^ k = x)
    (hkm : k < maxIndex) :
    (if k < b then some k else none) = dlogBelow x b := by
  have hmax : maxIndex < 2 ^ 64 - 1 := by decide
  refine eq_dlogBelow fun k' ↦ ?_
  by_cases hkb : k < b
  · have e : (if k < b then some k else none) = some k := by simp [hkb]
    rw [e]
    constructor
    · intro e
      cases e
      exact ⟨hkb, hk⟩
    · rintro ⟨h1, h2⟩
      rw [gpow_inj (by omega) (by omega) (h2.trans hk.symm)]
  · have e : (if k < b then some k else none) = none := by simp [hkb]
    rw [e]
    constructor
    · intro e; cases e
    · rintro ⟨h1, h2⟩
      exact absurd (gpow_inj (by omega) (by omega) (h2.trans hk.symm) ▸ h1) hkb

theorem sim_gLogBelow (h : SegSim ctx u y) (x : K) {b : Nat} (hb : b ≤ maxIndex) :
    SegEsc ctx (Machine.gLogBelow y x b).2 ∨
      (Machine.gLogBelow u x b).1 = (Machine.gLogBelow y x b).1 ∧
        SegSim ctx (Machine.gLogBelow u x b).2 (Machine.gLogBelow y x b).2 := by
  right
  -- The serial side.
  rcases hl : GPowTable.logBelow u.g x b with ⟨r, g'⟩
  have hu : Machine.gLogBelow u x b = (r, { u with g := g' }) := by
    simp only [Machine.gLogBelow_mem, Mem.gLogBelow, hl]
  have hinv : LawfulGPowTable.Inv g' := by
    have := LawfulGPowTable.inv_logBelow (x := x) h.tableU hb
    rwa [hl] at this
  have hr : r = dlogBelow x b := by
    have := LawfulGPowTable.logBelow_fst (x := x) h.tableU hb
    rwa [hl] at this
  rw [hu]
  have hsu := h.withG hinv
  show r = (SegMem.gLogBelow y x b).1 ∧ SegSim ctx { u with g := g' } (SegMem.gLogBelow y x b).2
  unfold SegMem.gLogBelow
  rcases hk : (SharedGPowTable.lookup y.mem.g x).or (y.seg.cache x) with _ | k
  · -- Not announced: the table's logarithm below `b`.
    rcases hf : SharedGPowTable.find y.mem.g x b with _ | k
    ·
      refine ⟨?_, hsu⟩
      rw [hr]
      refine (eq_dlogBelow fun k' ↦ ?_).symm
      have := (LawfulSharedGPowTable.find_iff (t := y.mem.g) (x := x) (bound := b) (k := k')
        (h.shared ▸ h.sharedInv) hb)
      rw [hf] at this
      simpa using this
    ·
      have hkb := (LawfulSharedGPowTable.find_iff (t := y.mem.g) (x := x) (bound := b) (k := k)
        (h.shared ▸ h.sharedInv) hb).1 hf
      simp [hkb.1]
      refine ⟨?_, hsu.withCache fun x' k' hx' ↦ ?_⟩
      · rw [hr, ← dlog_of_log hb hkb.2 (by omega)]
        simp [hkb.1]
      · by_cases hxe : x' = x
        · simp [hxe] at hx'
          cases hx'
          exact ⟨hxe ▸ hkb.2, by omega⟩
        · simp [hxe] at hx'
          exact h.cache x' k' hx'
  · -- Announced or cached.
    have hkk : g ^ k = x ∧ k < maxIndex := by
      cases hlk : SharedGPowTable.lookup y.mem.g x with
      | some k' =>
        rw [hlk] at hk
        cases hk
        exact LawfulSharedGPowTable.lookup_sound (h.shared ▸ h.sharedInv) hlk
      | none =>
        rw [hlk] at hk
        exact h.cache x k hk
    exact ⟨by rw [hr, ← dlog_of_log hb hkk.1 hkk.2], hsu⟩

end

end ProverAsm.Model.Segments
