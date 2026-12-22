module

public import ProverAsm.Bus.X64.LeafLayout.Inv
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Entry

/-!
# `leaf::layout`: the entry

The entry cut (`Cut2.entryGot`: the frame, the result, the GOT slots of `malloc` and `free`) from `LeafLayoutPre`
(`entry_at`).
-/

namespace ProverAsm.Bus.X64.LeafLayout

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Bus.LeafLayout ProverAsm.Model.Bus.Balance
open ProverAsm.Bus.X64.LayoutOf.StackOffsets (Out Hp Mine apart_symm apart_frame_of_mine)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-- The GOT slots' regions. -/
def gotRs [Kraken.Labels] : List (BitVec 64 × Nat) := syms.map fun l => (gotAddr l, 8)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {bs : List Block} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 80 (gotLabs syms)

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 80 := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 80 r

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions = (rspOf m0 - BitVec.ofNat 64 80, 88) :: (reg m0 .rdi, 32) :: gotRs := by
  show [(g0 m0 17, 88), (g0 m0 5, 32), (g0 m0 18, 8), (g0 m0 19, 8)] = _
  rw [g0_17, show (5 : Nat) = Reg64.rdi.idx from rfl, g0_reg]
  rfl

/-- The regions the function only reads: the result, the GOT slots. -/
theorem rest_facts (hpre : LeafLayoutPre rt S σ0 bs m0) :
    let rs : List (BitVec 64 × Nat) := (reg m0 .rdi, 32) :: gotRs
    (∀ x ∈ rs, NoWrap x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 ∧ ∀ i < x.2, Mine σ0 S m0 (x.1 + BitVec.ofNat 64 i)) ∧
      rs.Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  intro rs
  obtain ⟨-, hmap, -⟩ := pre_parts hpre
  obtain ⟨hgot, -⟩ := pre_got hpre
  obtain ⟨⟨hnwr, -⟩, -⟩ := (pre_regions hpre).1 (reg m0 .rdi, 32) (by simp [leafAreas])
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [rs, List.mem_cons, gotRs, List.mem_map] at hx
    rcases hx with rfl | ⟨l, hl, rfl⟩
    · exact ⟨hnwr, hmap, fun i hi => res_mine hpre hi⟩
    · exact ⟨(hgot.1 l hl).2.1, GotAt.mapped hgot hl, fun i hi => got_mine hpre hl hi⟩
  · simp only [rs, List.pairwise_cons, gotRs, List.pairwise_map, List.mem_map]
    refine ⟨fun y hy => ?_, hgot.2⟩
    obtain ⟨l, hl, rfl⟩ := hy
    exact apart_symm ((hgot.1 l hl).2.2.2 (reg m0 .rdi, 32) (by simp [leafAreas]))

/-- Each region of the entry: not wrapping, data memory, not outer memory; pairwise apart. -/
theorem entry_facts (hpre : LeafLayoutPre rt S σ0 bs m0) (hS : 80 ≤ S) :
    let rs : List (BitVec 64 × Nat) := (rspOf m0 - BitVec.ofNat 64 80, 88) :: (reg m0 .rdi, 32) :: gotRs
    (∀ x ∈ rs, NoWrap x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 ∧ ∀ i < x.2,
      ¬Out σ0 S m0 (x.1 + BitVec.ofNat 64 i)) ∧ rs.Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  intro rs
  have hrt := pre_rt hpre
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have h80 := toNat_sub_ofNat (x := rspOf m0) (n := 80) (by omega)
  obtain ⟨hr1, hr2⟩ := rest_facts hpre
  have hfr : ∀ i < 88, (rspOf m0 - BitVec.ofNat 64 80 + BitVec.ofNat 64 i).toNat =
      (rspOf m0).toNat - 80 + i := fun i hi => by rw [toNat_add_ofNat _ _ (by omega), h80]
  refine ⟨fun x hx => ?_, List.pairwise_cons.mpr ⟨fun y hy => ?_, hr2⟩⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨by unfold NoWrap; rw [h80]; omega, fun i hi => ?_, fun i hi => ?_⟩
      · exact (frame_ok hrt hS (by rw [hfr i hi]; omega) (by rw [hfr i hi]; omega)).1
      · exact (frame_ok hrt hS (by rw [hfr i hi]; omega) (by rw [hfr i hi]; omega)).2.2
    · obtain ⟨h1, h2, h3⟩ := hr1 x hx
      exact ⟨h1, h2, fun i hi => mine_not_out hrt (h3 i hi)⟩
  · obtain ⟨-, -, h3⟩ := hr1 y hy
    have hpos : 0 < y.2 := by
      simp only [List.mem_cons, gotRs, List.mem_map] at hy
      rcases hy with rfl | ⟨l, -, rfl⟩ <;> exact Nat.lt_of_sub_eq_succ rfl
    exact apart_frame_of_mine hS0 hS hS1 hpos h3

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hpre : LeafLayoutPre rt S σ0 bs m0) (hS : 80 ≤ S) : (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨h1, h2⟩ := entry_facts hpre hS
  rw [← entry_regions (k := k) (d := m0)] at h1 h2
  exact ProverAsm.Bus.X64.wfro_of (fun x hx => (h1 x hx).1) (fun x hx => (h1 x hx).2.1) h2

/-- **At the entry.** -/
theorem entry_at (hpre : LeafLayoutPre rt S σ0 bs m0) (hS : 80 ≤ S) :
    At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) entry (fun _ d => d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩ :=
  At2.entry2 (entry_wf hpre hS)
    (entryGot_words fun l hl i hi => (pre_got hpre).1.byte hl hi)
    (fun r b n hr i hi => by
      obtain ⟨h1, -⟩ := entry_facts hpre hS
      have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
      rw [entry_regions] at hr'
      exact (h1 _ (List.mem_of_getElem? hr')).2.2 i hi) (pre_parts hpre).2.2.2.2.2.2.2.2

end

end

end ProverAsm.Bus.X64.LeafLayout
