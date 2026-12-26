module

public import ProverAsm.Bus.X64.Coarsen.Facts

/-!
# `gkr::coarsen`: the entry

The entry cut (`Cut2.entryGot`: the frame, the result, `malloc`'s GOT slot) from `CoarsenPre`
(`entry_at`), and its walk to the first loop's head (`entry_step`).
-/

namespace ProverAsm.Bus.X64.Coarsen

open ProverAsm.Commit.X64 (toNat_sub_ofNat wfro_of)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverX64V3Clmul.Bus.GkrCoarsen

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {ones : List (Nat × Nat)}
  {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 96 (gotLabs ["malloc"])

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 96 := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 96 r

theorem g0_18 : g0 m0 18 = gotAddr "malloc" := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]
  rfl

/-- `16 · n` fits in a word: the runs are off the stack. -/
theorem len16 (hpre : CoarsenPre rt S σ0 ones m0) : 16 * ones.length < 2 ^ 64 := by
  by_cases h0 : ones.length = 0
  · rw [h0]; decide
  obtain ⟨⟨hnw, hap⟩, -⟩ := (pre_runs hpre h0).1 (reg m0 .rsi, 16 * ones.length) (by simp)
  obtain ⟨hS0, hS1⟩ := stack_facts hpre.base
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [toNat_sub_ofNat hS0] at hap
  simp only at hnw hap
  omega

/-- A frame byte: data memory at the entry, not the runtime's, not outer memory. -/
theorem frame_ok (hB : Base rt S σ0 m0) (hS : 96 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 96 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬Out σ0 S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hB
  obtain ⟨hm, ho⟩ := stack_ok hB (frame_stack hB hS h1 h2)
  refine ⟨hm, ho, fun h => h.elim ho fun h => ?_⟩
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at h
  omega

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 96, 104), (reg m0 .rdi, 24), (gotAddr "malloc", 8)] := by
  show [(g0 m0 17, 104), (g0 m0 5, 24), (g0 m0 18, 8)] = _
  rw [g0_17, g0_18, show (5 : Nat) = Reg64.rdi.idx from rfl, g0_reg]

/-- Each region of the entry: not wrapping, data memory, not outer memory; pairwise apart. -/
theorem entry_facts (hpre : CoarsenPre rt S σ0 ones m0) (hS : 96 ≤ S) :
    let rs : List (BitVec 64 × Nat) :=
      [(rspOf m0 - BitVec.ofNat 64 96, 104), (reg m0 .rdi, 24), (gotAddr "malloc", 8)]
    (∀ x ∈ rs, NoWrap x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 ∧ ∀ i < x.2,
      ¬Out σ0 S m0 (x.1 + BitVec.ofNat 64 i)) ∧ rs.Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  intro rs
  obtain ⟨hS0, hS1⟩ := stack_facts hpre.base
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  have hlo96 := toNat_sub_ofNat (x := rspOf m0) (n := 96) (by omega)
  obtain ⟨-, -, hmap, -, -, ⟨hall, hpw⟩, hgot, -⟩ := pre_parts hpre
  obtain ⟨⟨hnwr, hapr⟩, -⟩ := hall (reg m0 .rdi, 24) (by simp)
  have hml : "malloc" ∈ coarsenGot := by simp [coarsenGot]
  obtain ⟨-, hnwg, hapg, hareas⟩ := hgot.1 "malloc" hml
  have hgr := hareas (reg m0 .rdi, 24) (by simp)
  unfold Apart at hapr hapg hgr
  unfold NoWrap at hnwr hnwg
  rw [hlo] at hapr hapg
  simp only at hapr hgr
  have hfr : ∀ i < 104, (rspOf m0 - BitVec.ofNat 64 96 + BitVec.ofNat 64 i).toNat =
      (rspOf m0).toNat - 96 + i := fun i hi => by rw [toNat_add_ofNat _ _ (by omega), hlo96]
  refine ⟨?_, ?_⟩
  · simp only [rs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by unfold NoWrap; rw [hlo96]; omega, fun i hi => ?_, fun i hi => ?_⟩,
      ⟨hnwr, hmap, fun i hi => (res_mine hpre.base hi).not_out hpre.base⟩,
      ⟨hnwg, GotAt.mapped hgot hml, fun i hi => (got_mine hpre.base (by decide) hi).1.not_out hpre.base⟩⟩
    · exact (frame_ok hpre.base hS (by rw [hfr i hi]; omega) (by rw [hfr i hi]; omega)).1
    · exact (frame_ok hpre.base hS (by rw [hfr i hi]; omega) (by rw [hfr i hi]; omega)).2.2
  · simp only [rs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Apart, List.Pairwise.nil, and_true]
    rw [hlo96]
    exact ⟨⟨by omega, by omega⟩, by omega, fun _ h => h.elim⟩

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hpre : CoarsenPre rt S σ0 ones m0) (hS : 96 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨h1, h2⟩ := entry_facts hpre hS
  rw [← entry_regions (k := k) (d := m0)] at h1 h2
  exact wfro_of (fun x hx => (h1 x hx).1) (fun x hx => (h1 x hx).2.1) h2

/-- **At the entry.** -/
theorem entry_at (hpre : CoarsenPre rt S σ0 ones m0) (hS : 96 ≤ S) :
    At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) entry (fun _ d => d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hdf, -, -, -, -, -, hgot, -⟩ := pre_parts hpre
  have hgot' : GotAt m0 S [(reg m0 .rdi, 24)] ["malloc"] := hgot
  exact At2.entry2 (entry_wf hpre hS)
    (entryGot_words (rest := [(5, 24)]) (syms := ["malloc"]) (ret := 0)
      (fun _ hl _ hi => hgot'.byte hl hi))
    (fun r b n hr i hi => by
      obtain ⟨h1, -⟩ := entry_facts hpre hS
      have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
      rw [entry_regions] at hr'
      exact (h1 _ (List.mem_of_getElem? hr')).2.2 i hi) hdf

end

end

end ProverAsm.Bus.X64.Coarsen
