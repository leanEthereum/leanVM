module

public import ProverAsm.Bus.X64.Coarsen.Exit

/-!
# `gkr::coarsen`: the `Vec` in its block

The runs in memory across writes elsewhere, a copy and a push (`RangesAt.move`, `RangesAt.push`); a
block the function allocated apart from the bytes it owns at the entry (`apart_newBlk`); the frame
of an edge whose writes are on the frame or in a block (`cov_blk`).
-/

namespace ProverAsm.Bus.X64.Coarsen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

/-! ## Runs in memory -/

/-- A `usize` moved: its bytes at `a'` in `d'` are those at `a` in `d`. -/
theorem UsizeAt.move {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (h : UsizeAt d a n)
    (he : ∀ i < 8, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    UsizeAt d' a' n := by
  have hb := bytes_of_usizeAt h
  have hl : n = (BitVec.ofNat 64 n).toNat := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1]
  rw [hl]
  exact usizeAt_of_bytes fun i hi => (he i hi).trans (hb i hi)

/-- **Runs moved**: their bytes at `q'` in `d'` are those at `q` in `d`. -/
theorem RangesAt.move {d d' : DataMem} {q q' : BitVec 64} {rs : List (Nat × Nat)}
    (h : RangesAt d q rs) (hnw : NoWrap q' (16 * rs.length))
    (he : ∀ i < 16 * rs.length, d'.get? (q' + BitVec.ofNat 64 i) = d.get? (q + BitVec.ofNat 64 i)) :
    RangesAt d' q' rs := by
  refine ⟨hnw, fun i hi => ⟨(h.2 i hi).1.move fun t ht => ?_, (h.2 i hi).2.move fun t ht => ?_⟩⟩
  · rw [off, off, addr_add, addr_add]; exact he _ (by omega)
  · rw [off, off, addr_add, addr_add]; exact he _ (by omega)

/-- **A run pushed**: the runs and one more after them. -/
theorem RangesAt.push {d : DataMem} {q : BitVec 64} {rs : List (Nat × Nat)} {x : Nat × Nat}
    (h : RangesAt d q rs) (hnw : NoWrap q (16 * (rs.length + 1)))
    (h1 : UsizeAt d (q + BitVec.ofNat 64 (16 * rs.length)) x.1)
    (h2 : UsizeAt d (q + BitVec.ofNat 64 (16 * rs.length) + BitVec.ofNat 64 8) x.2) :
    RangesAt d q (rs ++ [x]) := by
  refine ⟨by simpa using hnw, fun i hi => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < rs.length
  · rw [List.getElem_append_left hlt]; exact h.2 i hlt
  · have hi' : i = rs.length := by omega
    subst hi'
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    refine ⟨h1, ?_⟩
    rw [off, ← addr_add]; exact h2

/-! ## Blocks -/

section
variable {σ0 : RtState} {m0 : MachineData}

/-- **A block the runtime handed out** (each byte the runtime's or not data memory at the entry) is
apart from bytes that were data memory and not the runtime's. -/
theorem apart_newBlk {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n)
    (hb : ∀ i < n, σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i))
    (hn2 : 0 < n2)
    (he : ∀ i < n2, (m0.dmem.get? (b2 + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (b2 + BitVec.ofNat 64 i)) :
    Apart b n b2 n2 := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  obtain ⟨hm, ho⟩ := he j hj
  rw [← hj'] at hm ho
  rcases hb i hi with h | h
  · exact ho h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

variable [Kraken.Labels] {σ : List (Nat × Sym)} {ex : List Nat} {A B : Cut2}
  {g g' : Nat → BitVec 64} {d d' : MachineData} {ret ret' : BitVec 64}

/-- **An edge's frame** whose ranges off region `r` are covered and whose ranges on region `r`, a
block, lie in it: a byte of them is in `B`'s dirty ranges or in the block. -/
theorem cov_blk (hv : GOk σ ex (A.env g d ret) g') {l : List (Nat × Nat × Nat)} {r : Nat}
    (hc : (l.filter (·.1 != r)).all (covered σ ex A B) = true)
    (hr : (l.filter (·.1 == r)).all (fun q => decide (q.2.2 ≤ sizeAt A.toCut r)) = true)
    {b : BitVec 64} {n : Nat} (hb : (A.regions g)[r]? = some (b, n)) (hnw : NoWrap b n)
    {Hb : BitVec 64 → Prop} (hblk : ∀ i < n, Hb (b + BitVec.ofNat 64 i)) {a : BitVec 64}
    (h : InLim (A.env g d ret) l a) : InLim (B.env g' d' ret') B.dirty a ∨ Hb a := by
  obtain ⟨q, hq, b', sz, hb', h1, h2⟩ := h
  by_cases hqr : q.1 = r
  · have hb'' : (A.regions g)[q.1]? = some (b', sz) := hb'
    rw [hqr, hb, Option.some.injEq, Prod.mk.injEq] at hb''
    obtain ⟨rfl, rfl⟩ := hb''
    have hle := List.all_eq_true.mp hr q (List.mem_filter.mpr ⟨hq, by simpa using hqr⟩)
    rw [sizeAt_of hb] at hle
    simp only [decide_eq_true_eq] at hle
    unfold NoWrap at hnw
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b') (a := a) (n := sz) (by omega) (by omega)
    exact .inr (hblk i hi)
  · exact .inl (covered_spec hv (List.all_eq_true.mp hc q (List.mem_filter.mpr ⟨hq, by simpa using hqr⟩))
      ⟨q, List.mem_singleton_self _, b', sz, hb', h1, h2⟩)

end

end

end ProverAsm.Bus.X64.Coarsen
