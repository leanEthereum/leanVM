module

public import X86.Pilot.WhirCommitPCDefs
public import X86.Pilot.MallocKit

/-!
# `stable_pcs::whir::commit_words`: what the outer loop's steps keep

`NFix.keep`: `NFix` through a change off its frame words (`nfO`) and the leaves; `RowsAt.keep`: the rows written
so far through a change off the rows' block; `regEq_eval`: the loops' register comparisons.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

/-- `NFix`'s frame words. -/
def nfO (o : Nat) : Prop :=
  o = 1064 ∨ o = 1072 ∨ o = 176 ∨ o = 184 ∨ o = 64 ∨ o = 272 ∨ o = 288 ∨ o = 16 ∨ o = 24 ∨ o = 32 ∨
    (864 ≤ o ∧ o < 1064)

section
variable [AllocModel]

omit [AllocModel] in
/-- A frame word through a change off its bytes. -/
theorem fw_keep {m : MachineData} {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {o : Nat}
    (h : ∀ j < 8, ¬X (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) : fw m d' o = fw m d o :=
  hf.word h

/-- **`NFix` through a change** off its frame words and the leaves, the data memory and the registry kept. -/
theorem NFix.keep {m : MachineData} {d d' : DataMem} (h : NFix m d) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hk : Kept d d') (hlv : ∀ q, live d' q = live d q)
    (hw : ∀ o, nfO o → ∀ j < 8, ¬X (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j))
    (hb : ∀ i < 32 * 2 ^ (argsOf m).ld, ¬X (fw m d 176 + BitVec.ofNat 64 i)) : NFix m d' := by
  have e : ∀ o, nfO o → fw m d' o = fw m d o := fun o ho => fw_keep hf (hw o ho)
  have hbk := h.lb
  have bnw := hbk.nw
  unfold NoWrap at bnw
  have e176 := e 176 (by unfold nfO; omega)
  have e24 := e 24 (by unfold nfO; omega)
  have e16 := e 16 (by unfold nfO; omega)
  refine ⟨fun l hl => ?_, ?_, ?_, ?_, fun t ht j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h0 => ?_,
    fun h0 => ?_⟩
  · rw [e _ (by unfold nfO; omega)]; exact h.hs l hl
  · rw [e _ (by unfold nfO; omega)]; exact h.rb
  · rw [e _ (by unfold nfO; omega)]; exact h.im
  · rw [e176]
    exact ⟨hbk.ne, hbk.nw, hbk.map.of_kept hk, hbk.rg, hbk.fresh, (hlv _).trans hbk.lv⟩
  · rw [e176, ← h.lz t ht j hj]
    refine hf.word fun i hi hx => hb (32 * t + 8 * j + i) ?_ ?_
    · have : 32 * t + 32 ≤ 32 * 2 ^ (argsOf m).ld := by omega
      omega
    · simpa only [add_ofNat_add] using hx
  · rw [e _ (by unfold nfO; omega)]; exact h.ln
  · rw [e _ (by unfold nfO; omega)]; exact h.ld
  · rw [e _ (by unfold nfO; omega)]; exact h.lw
  · rw [e _ (by unfold nfO; omega)]; exact h.ha
  · rw [e16]; exact h.rc
  · rw [e16]; exact h.cb
  · rw [e _ (by unfold nfO; omega)]; exact h.rl
  · rw [e24, e16]
    have hr := h.rbk (by rwa [e16] at h0)
    exact ⟨hr.ne, hr.nw, hr.map.of_kept hk, hr.rg, hr.fresh, (hlv _).trans hr.lv⟩
  · rw [e24, e176, e16]; exact h.ap (by rwa [e16] at h0)

/-- The rows' block when there are rows: its capacity covers them. -/
theorem NFix.rows {m : MachineData} {d : DataMem} (h : NFix m d) (h0 : nRows (argsOf m).ld ≠ 0) :
    Blk m.dmem d (fw m d 24) (8 * (fw m d 16).toNat) ∧ 8 * nRows (argsOf m).ld ≤ 8 * (fw m d 16).toNat ∧
      Apart (fw m d 24) (8 * (fw m d 16).toNat) (fw m d 176) (32 * 2 ^ (argsOf m).ld) := by
  have := h.rc
  exact ⟨h.rbk (by omega), by omega, h.ap (by omega)⟩

omit [AllocModel] in
/-- **The rows written** through a change off the rows' block. -/
theorem RowsAt.keep {dim : Nat} {d d' : DataMem} {p : BitVec 64} {i : Nat} (h : RowsAt dim d p i)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hb : ∀ o, o + 8 ≤ 8 * nRows dim → ∀ j < 8, ¬X (p + BitVec.ofNat 64 o + BitVec.ofNat 64 j))
    (hi : i < dim) : RowsAt dim d' p i := by
  intro j h1 h2
  rw [← h j h1 h2]
  refine hf.word (hb _ ?_)
  have := rowAt_succ (dim := dim) (i := i) hi
  have := rowAt_mono (dim := dim) (i := i + 1) (by omega)
  omega

end

/-- An equality test of two registers holding numbers. -/
theorem regEq_eval [Labels] (E : Env) {a b : Reg64} {x y : Nat} (ha : E.regs a = BitVec.ofNat 64 x)
    (hb : E.regs b = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.reg a) (.reg b)).eval E = decide (x = y) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, ha, hb]
  by_cases h : x = y
  · subst h; simp
  · have hne : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := fun he => by
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
      exact h this
    simp [hne, h]

end

end X86.Pilot.WhirCommit
