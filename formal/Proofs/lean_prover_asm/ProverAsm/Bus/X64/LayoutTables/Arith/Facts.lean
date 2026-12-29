module

public import ProverAsm.Bus.X64.LayoutTables.Arith.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Recs.Callee
public import ProverAsm.Bus.X64.LayoutTables.ContractBuild

/-!
# `flushes_arith`: the entry state

What `FlushesArithPre` gives, unpacked: the frame's context (`ctx`), the label regions the function's to read
(`LabOk`, `lab_ok`), the regions every cut has (`Std`, `std_cut`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs

set_option Elab.async false

@[expose] public section

/-- The label regions, as addresses and sizes. -/
def labRegs [Kraken.Labels] : List (BitVec 64 × Nat) := labs.map fun q => ((Kraken.Labels.label! q.1).toBitVec, q.2)

/-- A cut whose first regions are `rs0` and whose label regions are `labsAt`. -/
def Std (c : Cut2) : Bool := c.rs.take 9 == rs0 && c.labels == labsAt

/-- A range the function only reads: data memory at the entry, off the stack, none of it the runtime's. -/
def LabOk [Kraken.Labels] (σ0 : RtState) (S : Nat) (m0 : MachineData) (r : BitVec 64 × Nat) : Prop :=
  Mapped m0.dmem r.1 r.2 ∧ OffStack m0 S r.1 r.2 ∧ ∀ i < r.2, ¬σ0.own (off r.1 i)

theorem labs_pos : ∀ t ∈ flushesArithRodata ++ stateDerivedRodata ++ flushesRodata, 0 < t.2.length := by decide

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {mul : Bool} {m0 : MachineData}

theorem pre_rt (h : FlushesArithPre rt S σ0 mul m0) : RtPre rt S σ0 m0 := h.1.1

/-- **The frame's context.** -/
theorem ctx (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) : Ctx 688 S [] σ0 m0 :=
  Ctx.of_pre (pre_rt h) hS fun _ ha => (not_inRegions_nil ha).elim

/-- A table of the entry's read-only data. -/
theorem tab_ok (h : FlushesArithPre rt S σ0 mul m0) {t : Label × List UInt8}
    (ht : t ∈ flushesArithRodata ++ stateDerivedRodata ++ flushesRodata) :
    Statement.TableAt m0 S t ∧ ∀ i < t.2.length, ¬σ0.own (off (Kraken.label! t.1).toBitVec i) := by
  rcases List.mem_append.mp ht with ht | ht
  · rcases List.mem_append.mp ht with ht | ht
    · exact ⟨h.2.2.2.2.2.1 t ht, h.2.2.2.2.2.2.2.1 t ht⟩
    · obtain ⟨hT, -, ho⟩ := h.2.2.2.2.1.2 stateDerivedRodata (by simp)
      exact ⟨hT t ht, ho t ht⟩
  · obtain ⟨hT, -, ho⟩ := h.2.2.2.2.1.2 flushesRodata (by simp)
    exact ⟨hT t ht, ho t ht⟩

/-- **The label regions are the function's to read.** -/
theorem lab_ok (h : FlushesArithPre rt S σ0 mul m0) : ∀ r ∈ labRegs, LabOk σ0 S m0 r := by
  have hS0 := (pre_rt h).1.1
  have hS1 := (pre_rt h).1.2.1
  have hgs := (pre_rt h).2.2.2.2.1
  have hgo := (pre_rt h).2.2.2.2.2
  have hgot : ∀ l ∈ runtimeSyms, LabOk σ0 S m0 (gotAddr l, 8) := fun l hl => by
    obtain ⟨hw, hnw, hown⟩ := hgs.1 l hl
    refine ⟨fun i hi => by rw [GotSlots.byte hgs hl hi]; rfl, ⟨hnw, ?_⟩, fun i hi => hown i hi⟩
    exact apart_of_pt (n := 8) (by decide) (by omega) fun i hi j hj he => hgo _ hl i hi (by
      rw [he]; unfold scratchRet InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hj)
  have htab : ∀ t ∈ flushesArithRodata ++ stateDerivedRodata ++ flushesRodata,
      LabOk σ0 S m0 ((Kraken.label! t.1).toBitVec, t.2.length) := fun t ht => by
    obtain ⟨⟨-, hmap, hnw, hap⟩, hown⟩ := tab_ok h ht
    exact ⟨hmap, ⟨hnw, hap⟩, hown⟩
  intro r hr
  simp only [labRegs, labs, gotLabs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hgot "malloc" (by simp [runtimeSyms])
  · exact hgot "free" (by simp [runtimeSyms])
  · obtain ⟨hes, hoff, -, hown⟩ := h.2.2.2.2.1.1 (oneLabel, eNew 1 0 0) (by simp)
    exact ⟨esAt_mapped hes, hoff, hown⟩
  · exact htab (lcpi, wordsLE [0, 0, 8, 0]) (by decide)
  · obtain ⟨⟨hmap, hnw, hap⟩, -, hown, -⟩ := h.2.2.2.2.2.2.2.2.2
    exact ⟨hmap, ⟨hnw, hap⟩, hown⟩
  · exact htab (lane0, wordsLE [0, 0, 1, 2, 2, 1]) (by decide)
  · exact htab (lane1, wordsLE [0, 1, 1, 0, 1, 2, 2, 1, 2, 2]) (by decide)
  · exact htab (lane2, wordsLE [0, 2, 1, 1, 2, 0, 2, 2]) (by decide)

/-- A label region's byte is the function's to read. -/
theorem lab_mine (h : FlushesArithPre rt S σ0 mul m0) (hC : Ctx 688 S [] σ0 m0) {r : BitVec 64 × Nat}
    (hr : r ∈ labRegs) {i : Nat} (hi : i < r.2) : Mine [] σ0 S m0 (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hmap, hoff, hown⟩ := lab_ok h r hr
  exact mine_of_region hC hmap hoff hown (fun _ _ => not_inRegions_nil) hi

omit [Host] in
set_option linter.deprecated false in
theorem rs_get {c : Cut2} (hc : Std c = true) {i : Nat} (hi : i < 9) : c.rs[i]? = rs0[i]? := by
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1, List.getElem?_take, if_pos hi]

omit [Host] in
theorem region_get {c : Cut2} (hc : Std c = true) {g : Nat → BitVec 64} {i : Nat} (hi : i < 9) :
    (c.regions g)[i]? = (rs0[i]?).map fun p => (g p.1, p.2) := by
  rw [Cut.regions_get, rs_get hc hi]

/-- **The bases of the label regions** at a cut: their labels' addresses. -/
theorem base_lab {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 688 (Out 688 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std c = true) {j : Nat}
        (hj : j < 8) :
    g (18 + j) = (Kraken.Labels.label! (labs[j]'(by simp [labs, gotLabs]; omega)).1).toBitVec := by
  have hl : c.labels = labsAt := by simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2
  have hlk : labsAt.lookup (labs[j]'(by simp [labs, gotLabs]; omega)).1 = some (1 + j) := by
    interval_cases j <;> rfl
  have h1 := hA.m.labels _ (1 + j) (by show c.S.labels.lookup _ = _; simp only [Cut2.S, init]; rw [hl]; exact hlk)
  rw [Env.base_eq (env := c.envAt k g st.data) (b := g (18 + j)) (n := (labs[j]'(by simp [labs, gotLabs]; omega)).2)
    (by show (c.regions g)[1 + j]? = _
        rw [region_get hc (by omega)]
        interval_cases j <;> rfl)] at h1
  exact h1

/-- **A `Std` cut is standard**: `N = 9`, no region writable but the frame and the blocks. -/
theorem std_cut (h : FlushesArithPre rt S σ0 mul m0) (hC : Ctx 688 S [] σ0 m0) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 688 (Out 688 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std c = true) :
    StdCut 688 9 [] [] σ0 S m0 c g := by
  refine ⟨(by rw [region_get hc (by decide), ← base17 hA]; rfl), fun i b n hi0 hi hb => ?_, (fun i hi => nomatch hi),
    (fun i hi => nomatch hi)⟩
  rw [region_get hc hi] at hb
  obtain ⟨j, rfl⟩ : ∃ j, i = 1 + j := ⟨i - 1, by omega⟩
  have hj : j < 8 := by omega
  have hbase := base_lab hA hc hj
  have hmem : ((Kraken.Labels.label! (labs[j]'(by simp [labs, gotLabs]; omega)).1).toBitVec,
      (labs[j]'(by simp [labs, gotLabs]; omega)).2) ∈ labRegs :=
    List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
  have hbn : b = g (18 + j) ∧ n = (labs[j]'(by simp [labs, gotLabs]; omega)).2 := by
    interval_cases j <;> simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb <;> exact ⟨hb.1.symm, hb.2.symm⟩
  obtain ⟨rfl, rfl⟩ := hbn
  rw [hbase]
  obtain ⟨hmap, ⟨hnw, -⟩, -⟩ := lab_ok h _ hmem
  exact ⟨by interval_cases j <;> simp [labs, gotLabs], hnw, fun i hi => lab_mine h hC hmem hi⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Arith
