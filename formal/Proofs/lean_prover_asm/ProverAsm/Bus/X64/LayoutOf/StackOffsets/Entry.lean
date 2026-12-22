module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Inv

/-!
# `stack_offsets`: the entry

The entry cut (`Cut2.entry`: the frame, the result, the GOT slots and the constant pools) from
`StackOffsetsPre` (`entry_at`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

set_option Elab.async false

@[expose] public section

/-- The GOT slots' regions: the function's own. -/
def gotRs [Kraken.Labels] : List (BitVec 64 × Nat) := syms.map fun l => (gotAddr l, 8)

/-- The function's own GOT slots are among the contract's. -/
theorem syms_sub : syms.Sublist stackOffsetsGot := by decide

/-- The constant pools' regions. -/
def poolRs [Kraken.Labels] : List (BitVec 64 × Nat) :=
  poolWords.map fun p => (labelAddr p.1, 8 * p.2.length)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {sizes : List Nat}
  {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 80 labs

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 80 := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 80 r

theorem g0_lab {j : Nat} (hj : j < labs.length) :
    g0 m0 (18 + j) = (Kraken.Labels.label! labs[j].1).toBitVec := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by omega, by omega⟩]
  simp only [show 18 + j - 18 = j by omega]

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      (rspOf m0 - BitVec.ofNat 64 80, 88) :: (reg m0 .rdi, 32) :: (gotRs ++ poolRs) := by
  show [(g0 m0 17, 88), (g0 m0 5, 32), (g0 m0 18, 8), (g0 m0 19, 8), (g0 m0 20, 8),
    (g0 m0 21, 32), (g0 m0 22, 8), (g0 m0 23, 8), (g0 m0 24, 8), (g0 m0 25, 8)] = _
  rw [g0_17, show (5 : Nat) = Reg64.rdi.idx from rfl, g0_reg, g0_lab (j := 0) (by decide),
    g0_lab (j := 1) (by decide), g0_lab (j := 2) (by decide), g0_lab (j := 3) (by decide),
    g0_lab (j := 4) (by decide), g0_lab (j := 5) (by decide), g0_lab (j := 6) (by decide),
    g0_lab (j := 7) (by decide)]
  rfl

omit [Host] in
theorem apart_symm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at *; omega

/-- The regions the function only reads: the result, the GOT slots, the pools. -/
theorem rest_facts (hpre : StackOffsetsPre rt S σ0 sizes m0) :
    let rs : List (BitVec 64 × Nat) := (reg m0 .rdi, 32) :: (gotRs ++ poolRs)
    (∀ x ∈ rs, NoWrap x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 ∧ ∀ i < x.2, Mine σ0 S m0 (x.1 + BitVec.ofNat 64 i)) ∧
      rs.Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  intro rs
  obtain ⟨-, hmap, -, -, -, -, -, ⟨hall, -⟩, ⟨hgot, -⟩, ⟨hpools, hpp, -⟩, -⟩ := pre_parts hpre
  obtain ⟨⟨hnwr, -⟩, -⟩ := hall (reg m0 .rdi, 32) (by simp)
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [rs, List.mem_cons, List.mem_append, gotRs, poolRs, List.mem_map] at hx
    rcases hx with rfl | ⟨l, hl, rfl⟩ | ⟨p, hp, rfl⟩
    · exact ⟨hnwr, hmap, fun i hi => res_mine hpre hi⟩
    · exact ⟨(hgot.1 l (syms_sub.subset hl)).2.1, GotAt.mapped hgot (syms_sub.subset hl),
        fun i hi => got_mine hpre (syms_sub.subset hl) hi⟩
    · obtain ⟨hw, ⟨hnw, -⟩, -⟩ := hpools p hp
      exact ⟨hnw, usizes_mapped hw, fun i hi => pool_mine hpre hp hi⟩
  · simp only [rs, List.pairwise_cons, List.pairwise_append, gotRs, poolRs, List.pairwise_map,
      List.mem_append, List.mem_map]
    refine ⟨fun y hy => ?_, ⟨hgot.2.sublist syms_sub, hpp, fun a ha b hb => ?_⟩⟩
    · rcases hy with ⟨l, hl, rfl⟩ | ⟨p, hp, rfl⟩
      · exact apart_symm ((hgot.1 l (syms_sub.subset hl)).2.2.2 (reg m0 .rdi, 32) (by simp))
      · exact apart_symm ((hpools p hp).2.2.1 (reg m0 .rdi, 32) (by simp))
    · obtain ⟨l, hl, rfl⟩ := ha
      obtain ⟨p, hp, rfl⟩ := hb
      exact apart_symm ((hpools p hp).2.2.2.1 l (syms_sub.subset hl))

omit [Host] in
/-- Bytes the function only reads are apart from the frame. -/
theorem apart_frame_of_mine (hS0 : S ≤ (rspOf m0).toNat) (hS : 80 ≤ S)
    (hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64) {b : BitVec 64} {n : Nat} (hn : 0 < n)
    (hm : ∀ i < n, Mine σ0 S m0 (b + BitVec.ofNat 64 i)) :
    Apart (rspOf m0 - BitVec.ofNat 64 80) 88 b n := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (by decide) hn hap
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  have := (hm j hj).2.2
  rw [← hj'] at this
  apply this
  unfold scratchRet
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)] at h1 h2
  omega

/-- Each region of the entry: not wrapping, data memory, not outer memory; pairwise apart. -/
theorem entry_facts (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S) :
    let rs : List (BitVec 64 × Nat) :=
      (rspOf m0 - BitVec.ofNat 64 80, 88) :: (reg m0 .rdi, 32) :: (gotRs ++ poolRs)
    (∀ x ∈ rs, NoWrap x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 ∧ ∀ i < x.2,
      ¬Out σ0 S m0 (x.1 + BitVec.ofNat 64 i)) ∧ rs.Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  intro rs
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h80 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 80) (by omega)
  obtain ⟨hr1, hr2⟩ := rest_facts hpre
  have hfr : ∀ i < 88, (rspOf m0 - BitVec.ofNat 64 80 + BitVec.ofNat 64 i).toNat =
      (rspOf m0).toNat - 80 + i := fun i hi => by rw [toNat_add_ofNat _ _ (by omega), h80]
  refine ⟨fun x hx => ?_, List.pairwise_cons.mpr ⟨fun y hy => ?_, hr2⟩⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨by unfold NoWrap; rw [h80]; omega, fun i hi => ?_, fun i hi => ?_⟩
      · exact (frame_ok hpre hS (by rw [hfr i hi]; omega) (by rw [hfr i hi]; omega)).1
      · exact (frame_ok hpre hS (by rw [hfr i hi]; omega) (by rw [hfr i hi]; omega)).2.2
    · obtain ⟨h1, h2, h3⟩ := hr1 x hx
      exact ⟨h1, h2, fun i hi => (h3 i hi).not_out hpre⟩
  · obtain ⟨-, -, h3⟩ := hr1 y hy
    have hpos : 0 < y.2 := by
      simp only [List.mem_cons, List.mem_append, gotRs, poolRs, List.mem_map] at hy
      rcases hy with rfl | ⟨l, -, rfl⟩ | ⟨p, hp, rfl⟩
      · exact Nat.lt_of_sub_eq_succ rfl
      · exact Nat.lt_of_sub_eq_succ rfl
      · simp only [poolWords, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact Nat.lt_of_sub_eq_succ rfl
    exact apart_frame_of_mine hS0 hS hS1 hpos h3

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨h1, h2⟩ := entry_facts hpre hS
  rw [← entry_regions (k := k) (d := m0)] at h1 h2
  exact ProverAsm.Bus.X64.wfro_of (fun x hx => (h1 x hx).1) (fun x hx => (h1 x hx).2.1) h2

/-- The base of label region `2 + j` of the entry. -/
theorem entry_base_lab {j : Nat} (hj : j < labs.length) :
    (entry.envAt k (g0 m0) m0).base (2 + j) = (Kraken.Labels.label! labs[j].1).toBitVec :=
  entry_label_base (rest := [(5, 32)]) hj

/-- A pool's word: its bytes. -/
theorem pool_byte (hpre : StackOffsetsPre rt S σ0 sizes m0) {p : Label × List Nat}
    (hp : p ∈ poolWords) {t : Nat} (ht : t < p.2.length) {i : Nat} (hi : i < 8) :
    m0.dmem.get? (labelAddr p.1 + BitVec.ofNat 64 (8 * t + i)) =
      some (byteOf (BitVec.ofNat 64 p.2[t]) i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨hpools, -⟩, -⟩ := pre_parts hpre
  have := ProverAsm.Bus.X64.bytes_of_usizeAt ((hpools p hp).1.2 t ht) i hi
  rwa [off, addr_add] at this

/-- **The entry's words**: the GOT slots' and the pools'. -/
theorem entry_words (hpre : StackOffsetsPre rt S σ0 sizes m0) :
    ∀ w ∈ gotW ++ poolW, ∀ i < w.n,
      m0.dmem.get? ((entry.envAt k (g0 m0) m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (entry.envAt k (g0 m0) m0)) i) := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨hgot, -⟩, -⟩ := pre_parts hpre
  intro w hw i hi
  rcases List.mem_append.mp hw with hw | hw
  · simp only [gotW, gotWords, List.mem_mapIdx] at hw
    obtain ⟨j, hj, rfl⟩ := hw
    have hj' : j < labs.length := by
      simp only [syms, List.length_cons, List.length_nil] at hj
      simp only [labs, gotLabs, syms, pools, List.length_append, List.length_map, List.length_cons,
        List.length_nil]
      omega
    rw [show 1 + 1 + j = 2 + j by omega, entry_base_lab hj']
    have hl : labs[j].1 = gotLabel syms[j] := by
      simp only [labs, gotLabs]
      rw [List.getElem_append_left (by simpa using hj)]
      simp
    rw [hl]
    simp only [Nat.zero_add] at hi ⊢
    exact hgot.byte (syms_sub.subset (List.getElem_mem hj)) hi
  · have hp0 : (".LCPI1167_0", [0, 1, 2, 3]) ∈ poolWords := by simp [poolWords]
    have hp1 : (".LCPI1167_1", [4]) ∈ poolWords := by simp [poolWords]
    have hp2 : (".LCPI1167_2", [8]) ∈ poolWords := by simp [poolWords]
    have hp3 : (".LCPI1167_3", [12]) ∈ poolWords := by simp [poolWords]
    have hp4 : (".LCPI1167_4", [16]) ∈ poolWords := by simp [poolWords]
    simp only [poolW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (5 : Nat) = 2 + 3 from rfl, entry_base_lab (by decide)]
      exact pool_byte hpre hp0 (t := 0) (by decide) hi
    · rw [show (5 : Nat) = 2 + 3 from rfl, entry_base_lab (by decide)]
      exact pool_byte hpre hp0 (t := 1) (by decide) hi
    · rw [show (5 : Nat) = 2 + 3 from rfl, entry_base_lab (by decide)]
      exact pool_byte hpre hp0 (t := 2) (by decide) hi
    · rw [show (5 : Nat) = 2 + 3 from rfl, entry_base_lab (by decide)]
      exact pool_byte hpre hp0 (t := 3) (by decide) hi
    · rw [show (6 : Nat) = 2 + 4 from rfl, entry_base_lab (by decide)]
      exact pool_byte hpre hp1 (t := 0) (by decide) hi
    · rw [show (7 : Nat) = 2 + 5 from rfl, entry_base_lab (by decide)]
      exact pool_byte hpre hp2 (t := 0) (by decide) hi
    · rw [show (8 : Nat) = 2 + 6 from rfl, entry_base_lab (by decide)]
      exact pool_byte hpre hp3 (t := 0) (by decide) hi
    · rw [show (9 : Nat) = 2 + 7 from rfl, entry_base_lab (by decide)]
      exact pool_byte hpre hp4 (t := 0) (by decide) hi

/-- **At the entry.** -/
theorem entry_at (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S) :
    At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) entry (fun _ d => d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ :=
  At2.entry2 (entry_wf hpre hS) (entry_words hpre)
    (fun r b n hr i hi => by
      obtain ⟨h1, -⟩ := entry_facts hpre hS
      have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
      rw [entry_regions] at hr'
      exact (h1 _ (List.mem_of_getElem? hr')).2.2 i hi) (pre_parts hpre).2.2.2.2.2.2.2.2.2.2

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
